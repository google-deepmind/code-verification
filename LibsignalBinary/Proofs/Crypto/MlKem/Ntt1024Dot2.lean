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
import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdStep

/-!
# Kyber-1024 Decaps Re-Encrypt `u'` NEON Dot Product (`Ntt1024Dot2`)

Proves `kyber_decaps_dot_u_ok` for the 4-iteration `ntt_multiply + polyAdd16` memory-accumulator
dot-product loop in `neon::kyber_decapsulate` (`+0xa1dc..+0xa528`), connected to
`neonVecDotNtt4_spec` (`PolyBounded16 8704` and `PolyRepresentsMontInv · (vecDotNtt 4 fa fb)`)
for `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Dot2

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
  poly32Bytes poly32Bytes_length poly32Bytes_polyVec128_bytesToPoly16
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
  ptsTo_zetaQ0_slots ptsTo_zetaQ1_slots ptsTo_zetaQ2_slots ptsTo_zetaQ3_slots finish_mul_q
  nttMulPair_step polyQ0Bytes_eq polyQ1Bytes_eq polyQ2Bytes_eq polyQ3Bytes_eq
  poly32Bytes_add_eq neonDot4Poly16 zeroPoly16 replicate512_eq_poly32Bytes_zeroPoly16
  dot4_accum_from_zero bytesToPoly16_poly32Bytes_dot4
)

/-! ## 1. Sub-Atoms (`3004..3007`) & Register Preservation (`+0xa1dc..+0xa528`) -/

@[expose] def dotDecUZeroAtom : Carbon.ObjLink.CodeAtom :=
  subAtom 3004 (slice_atom_bytes% kyberDecapsNeonAtom 0xa1dc 0x90)
theorem dotDecUZeroAtom_len : dotDecUZeroAtom.bytes.length = 0x90 := by decide +kernel
theorem dotDecUZeroAtom_norel : dotDecUZeroAtom.relocs = [] := rfl
theorem dotDecUZeroAtom_align : Nat.max dotDecUZeroAtom.align 4 % 4 = 0 := rfl

@[expose] def dotDecUMulAtom : Carbon.ObjLink.CodeAtom :=
  subAtom 3005 (slice_atom_bytes% kyberDecapsNeonAtom 0xa26c 0x130)
theorem dotDecUMulAtom_len : dotDecUMulAtom.bytes.length = 0x130 := by decide +kernel
theorem dotDecUMulAtom_norel : dotDecUMulAtom.relocs = [] := rfl
theorem dotDecUMulAtom_align : Nat.max dotDecUMulAtom.align 4 % 4 = 0 := rfl

@[expose] def dotDecUAddAtom : Carbon.ObjLink.CodeAtom :=
  subAtom 3006 (slice_atom_bytes% kyberDecapsNeonAtom 0xa39c 0x188)
theorem dotDecUAddAtom_len : dotDecUAddAtom.bytes.length = 0x188 := by decide +kernel
theorem dotDecUAddAtom_norel : dotDecUAddAtom.relocs = [] := rfl
theorem dotDecUAddAtom_align : Nat.max dotDecUAddAtom.align 4 % 4 = 0 := rfl

@[expose] def dotDecUBrAtom : Carbon.ObjLink.CodeAtom :=
  subAtom 3007 (slice_atom_bytes% kyberDecapsNeonAtom 0xa524 4)

/-- Exact GPR and SIMD register relation across `dot_dec_u` (`+0xa1dc..+0xa528`). -/
@[expose] def DotDecUPost (rb : MachineRegs) (bEnd mEnd : BitVec 64) (rb' : MachineRegs) : Prop :=
  rb'.x0 = rb.x0 ∧ rb'.x1 = mEnd ∧ rb'.x2 = rb.x2 ∧
  rb'.x5 = rb.x5 ∧ rb'.x8 = rb.x8 ∧ rb'.x9 = bEnd ∧
  rb'.x10 = rb.x10 ∧ rb'.x11 = rb.x11 ∧ rb'.x12 = rb.x12 ∧ rb'.x13 = rb.x13 ∧ rb'.x14 = rb.x14 ∧
  rb'.x16 = rb.x16 ∧ rb'.x17 = rb.x17 ∧ rb'.x18 = rb.x18 ∧ rb'.x19 = rb.x19 ∧
  rb'.x20 = rb.x20 ∧ rb'.x25 = rb.x25 ∧ rb'.x26 = rb.x26 ∧ rb'.x27 = rb.x27 ∧ rb'.x28 = rb.x28 ∧
  rb'.x29 = rb.x29 ∧ rb'.x30 = rb.x30 ∧ rb'.sp = rb.sp ∧
  rb'.simd.v0 = rb.simd.v0 ∧
  rb'.simd.v8 = rb.simd.v8 ∧ rb'.simd.v9 = rb.simd.v9 ∧ rb'.simd.v10 = rb.simd.v10 ∧
  rb'.simd.v11 = rb.simd.v11 ∧ rb'.simd.v12 = rb.simd.v12 ∧ rb'.simd.v13 = rb.simd.v13 ∧
  rb'.simd.v14 = rb.simd.v14 ∧ rb'.simd.v15 = rb.simd.v15 ∧
  rb'.simd.v22 = rb.simd.v22 ∧ rb'.simd.v23 = rb.simd.v23 ∧ rb'.simd.v24 = rb.simd.v24 ∧
  rb'.simd.v25 = rb.simd.v25 ∧ rb'.simd.v26 = rb.simd.v26 ∧ rb'.simd.v27 = rb.simd.v27 ∧
  rb'.simd.v28 = rb.simd.v28 ∧ rb'.simd.v29 = rb.simd.v29 ∧ rb'.simd.v30 = rb.simd.v30 ∧
  rb'.simd.v31 = rb.simd.v31

theorem DotDecUPost.trans {rb rb1 rb2 : MachineRegs} {b1 m1 b2 m2 : BitVec 64}
    (h1 : DotDecUPost rb b1 m1 rb1) (h2 : DotDecUPost rb1 b2 m2 rb2) :
    DotDecUPost rb b2 m2 rb2 := by
  unfold DotDecUPost at h1 h2 ⊢
  rcases h1 with ⟨a0, _, a2, a3, a4, _, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
    a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35, a36,
    a37, a38, a39, a40, a41⟩
  rcases h2 with ⟨b0, hm1, b2, b3, b4, hb9, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17,
    b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35,
    b36, b37, b38, b39, b40, b41⟩
  exact ⟨b0.trans a0, hm1, b2.trans a2, b3.trans a3, b4.trans a4, hb9, b6.trans a6, b7.trans a7,
    b8.trans a8, b9.trans a9, b10.trans a10, b11.trans a11, b12.trans a12, b13.trans a13,
    b14.trans a14, b15.trans a15, b16.trans a16, b17.trans a17, b18.trans a18, b19.trans a19,
    b20.trans a20, b21.trans a21, b22.trans a22, b23.trans a23, b24.trans a24, b25.trans a25,
    b26.trans a26, b27.trans a27, b28.trans a28, b29.trans a29, b30.trans a30, b31.trans a31,
    b32.trans a32, b33.trans a33, b34.trans a34, b35.trans a35, b36.trans a36, b37.trans a37,
    b38.trans a38, b39.trans a39, b40.trans a40, b41.trans a41⟩

/-! ## 2. Phase Helpers (`+0xa1dc..+0xa26c`, 4 Quarters of `+0xa26c..+0xa39c`, `+0xa39c..+0xa524`) -/

private theorem dot_dec_u_zero_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {zetaBase aBase bCur mOff : BitVec 64} {sInit : Fin 32 → BitVec 128}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp.toNat % 16 = 0) (hx1 : rb.x1 = mOff) (hx5 : rb.x5 = zetaBase + 134#64)
    (hx9 : rb.x9 = bCur) (hx14 : rb.x14 = aBase) (hv0 : rb.simd.v0 = 0#128)
    (hcont : ∀ rb1 : MachineRegs,
      DotDecUPost rb bCur (mOff + 0x200#64) rb1 →
      rb1.x3 = 0#64 → rb1.x4 = aBase + mOff → rb1.x15 = zetaBase + 134#64 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xa26c#64)
        (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb1 ∗
         ptsTo (rb1.sp + 0x38e0#64) .full (poly32Bytes (fun _ => 0#128)) ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xa1dc#64)
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb ∗
       ptsTo (rb.sp + 0x38e0#64) .full (poly32Bytes sInit) ∗ R) post := by
  refine reaches_enter_named_subAtom dotDecUZeroAtom rfl (start := 0xa1dc) (len := 0x90)
    kyberDecapsNeonAtom_bytes_len (by decide +kernel) fun pl' hlink => ?_
  have hsp_al : ((rb.sp &&& 0b1111#64) == 0#64) = true :=
    (bv64_aligned16_iff_mod16 rb.sp).mpr hsp
  cases rb; rename_i simd; cases simd
  dsimp only at hsp hsp_al hx1 hx5 hx9 hx14 hv0 ⊢
  subst hx1; subst hx5; subst hx9; subst hx14; subst hv0
  rw [ptsTo_poly32_slots]
  sym_ntt_seg dotDecUZeroAtom dotDecUZeroAtom_len dotDecUZeroAtom_norel dotDecUZeroAtom_align
    to 0x90
  rw [ptsTo_poly32_slots_tail (f := fun _ => 0#128)]
  refine reaches_exit_named_subAtom dotDecUZeroAtom rfl hlink (endOff := 0xa26c) (by decide)
    (hcont _ ?_ rfl rfl rfl)
  unfold DotDecUPost; dsimp only
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl⟩

private theorem dot_dec_u_mul_q0_ok {onExit : ProcessOutcome → Prop}
    {pl' : LinkPlacement} {zetaBase aCur bCur sBase mCur : BitVec 64}
    {dA dB : Dfrac} {a b : Poly16}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hx1 : rb.x1 = mCur) (hx3 : rb.x3 = 0#64) (hx4 : rb.x4 = aCur) (hx9 : rb.x9 = bCur)
    (hx15 : rb.x15 = zetaBase + 134#64)
    (hx16 : rb.x16 = 0xf301#64) (hx17 : rb.x17 = 0x0d01#64) (hx18 : rb.x18 = sBase)
    (hcont : ∀ rb' : MachineRegs,
      DotDecUPost rb bCur mCur rb' →
      rb'.x3 = 0x80#64 → rb'.x4 = aCur → rb'.x15 = zetaBase + 166#64 →
      Reaches onExit (pl'.atomAddr dotDecUMulAtom.id + 0#64)
        (CodeAtomLoaded dotDecUMulAtom pl' ∗ regsOwn rb' ∗
         ptsTo (zetaBase + 0x80#64) .discarded zetaQ0Bytes ∗
         ptsTo aCur dA (polyQ0Bytes (PolyVec128 a)) ∗
         ptsTo bCur dB (polyQ0Bytes (PolyVec128 b)) ∗
         ptsTo sBase .full (polyQ0Bytes (PolyVec128 (neonPolyNttMul16 a b))) ∗ R) post) :
    Reaches onExit (pl'.atomAddr dotDecUMulAtom.id + 0#64)
      (CodeAtomLoaded dotDecUMulAtom pl' ∗ regsOwn rb ∗
       ptsTo (zetaBase + 0x80#64) .discarded zetaQ0Bytes ∗
       ptsTo aCur dA (polyQ0Bytes (PolyVec128 a)) ∗
       ptsTo bCur dB (polyQ0Bytes (PolyVec128 b)) ∗
       ptsTo sBase .full (polyQ0Bytes (fun _ => 0#128)) ∗ R) post := by
  cases rb; rename_i simd; cases simd
  dsimp only at hx1 hx3 hx4 hx9 hx15 hx16 hx17 hx18 ⊢
  subst hx1; subst hx3; subst hx4; subst hx9; subst hx15; subst hx16; subst hx17; subst hx18
  rw [ptsTo_zetaQ0_slots, ptsTo_polyQ0_slots, ptsTo_polyQ0_slots, ptsTo_polyQ0_slots]
  iterate 4 (
    sym_ntt_seg dotDecUMulAtom dotDecUMulAtom_len dotDecUMulAtom_norel dotDecUMulAtom_align to 0x0
  )
  rw [← ptsTo_zetaQ0_slots, ← ptsTo_polyQ0_slots, ← ptsTo_polyQ0_slots]
  refine finish_mul_q (polyQ0Bytes_eq (PolyVec128 (neonPolyNttMul16 a b))
    (nttMulPair_step (c := 0) (by decide) ?_ ?_ a b)
    (nttMulPair_step (c := 1) (by decide) ?_ ?_ a b)
    (nttMulPair_step (c := 2) (by decide) ?_ ?_ a b)
    (nttMulPair_step (c := 3) (by decide) ?_ ?_ a b)) ?_
  any_goals decide +kernel
  refine hcont _ ?_ rfl rfl rfl
  unfold DotDecUPost; dsimp only
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl⟩

private theorem dot_dec_u_mul_q1_ok {onExit : ProcessOutcome → Prop}
    {pl' : LinkPlacement} {zetaBase aCur bCur sBase mCur : BitVec 64}
    {dA dB : Dfrac} {a b : Poly16}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hx1 : rb.x1 = mCur) (hx3 : rb.x3 = 0x80#64) (hx4 : rb.x4 = aCur) (hx9 : rb.x9 = bCur)
    (hx15 : rb.x15 = zetaBase + 166#64)
    (hx16 : rb.x16 = 0xf301#64) (hx17 : rb.x17 = 0x0d01#64) (hx18 : rb.x18 = sBase)
    (hcont : ∀ rb' : MachineRegs,
      DotDecUPost rb bCur mCur rb' →
      rb'.x3 = 0x100#64 → rb'.x4 = aCur → rb'.x15 = zetaBase + 198#64 →
      Reaches onExit (pl'.atomAddr dotDecUMulAtom.id + 0#64)
        (CodeAtomLoaded dotDecUMulAtom pl' ∗ regsOwn rb' ∗
         ptsTo (zetaBase + 0xa0#64) .discarded zetaQ1Bytes ∗
         ptsTo (aCur + 0x80#64) dA (polyQ1Bytes (PolyVec128 a)) ∗
         ptsTo (bCur + 0x80#64) dB (polyQ1Bytes (PolyVec128 b)) ∗
         ptsTo (sBase + 0x80#64) .full (polyQ1Bytes (PolyVec128 (neonPolyNttMul16 a b))) ∗ R)
        post) :
    Reaches onExit (pl'.atomAddr dotDecUMulAtom.id + 0#64)
      (CodeAtomLoaded dotDecUMulAtom pl' ∗ regsOwn rb ∗
       ptsTo (zetaBase + 0xa0#64) .discarded zetaQ1Bytes ∗
       ptsTo (aCur + 0x80#64) dA (polyQ1Bytes (PolyVec128 a)) ∗
       ptsTo (bCur + 0x80#64) dB (polyQ1Bytes (PolyVec128 b)) ∗
       ptsTo (sBase + 0x80#64) .full (polyQ1Bytes (fun _ => 0#128)) ∗ R) post := by
  cases rb; rename_i simd; cases simd
  dsimp only at hx1 hx3 hx4 hx9 hx15 hx16 hx17 hx18 ⊢
  subst hx1; subst hx3; subst hx4; subst hx9; subst hx15; subst hx16; subst hx17; subst hx18
  rw [ptsTo_zetaQ1_slots, ptsTo_polyQ1_slots, ptsTo_polyQ1_slots, ptsTo_polyQ1_slots]
  iterate 4 (
    sym_ntt_seg dotDecUMulAtom dotDecUMulAtom_len dotDecUMulAtom_norel dotDecUMulAtom_align to 0x0
  )
  rw [← ptsTo_zetaQ1_slots, ← ptsTo_polyQ1_slots, ← ptsTo_polyQ1_slots]
  refine finish_mul_q (polyQ1Bytes_eq (PolyVec128 (neonPolyNttMul16 a b))
    (nttMulPair_step (c := 4) (by decide) ?_ ?_ a b)
    (nttMulPair_step (c := 5) (by decide) ?_ ?_ a b)
    (nttMulPair_step (c := 6) (by decide) ?_ ?_ a b)
    (nttMulPair_step (c := 7) (by decide) ?_ ?_ a b)) ?_
  any_goals decide +kernel
  refine hcont _ ?_ rfl rfl rfl
  unfold DotDecUPost; dsimp only
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl⟩

private theorem dot_dec_u_mul_q2_ok {onExit : ProcessOutcome → Prop}
    {pl' : LinkPlacement} {zetaBase aCur bCur sBase mCur : BitVec 64}
    {dA dB : Dfrac} {a b : Poly16}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hx1 : rb.x1 = mCur) (hx3 : rb.x3 = 0x100#64) (hx4 : rb.x4 = aCur) (hx9 : rb.x9 = bCur)
    (hx15 : rb.x15 = zetaBase + 198#64)
    (hx16 : rb.x16 = 0xf301#64) (hx17 : rb.x17 = 0x0d01#64) (hx18 : rb.x18 = sBase)
    (hcont : ∀ rb' : MachineRegs,
      DotDecUPost rb bCur mCur rb' →
      rb'.x3 = 0x180#64 → rb'.x4 = aCur → rb'.x15 = zetaBase + 230#64 →
      Reaches onExit (pl'.atomAddr dotDecUMulAtom.id + 0#64)
        (CodeAtomLoaded dotDecUMulAtom pl' ∗ regsOwn rb' ∗
         ptsTo (zetaBase + 0xc0#64) .discarded zetaQ2Bytes ∗
         ptsTo (aCur + 0x100#64) dA (polyQ2Bytes (PolyVec128 a)) ∗
         ptsTo (bCur + 0x100#64) dB (polyQ2Bytes (PolyVec128 b)) ∗
         ptsTo (sBase + 0x100#64) .full (polyQ2Bytes (PolyVec128 (neonPolyNttMul16 a b))) ∗ R)
        post) :
    Reaches onExit (pl'.atomAddr dotDecUMulAtom.id + 0#64)
      (CodeAtomLoaded dotDecUMulAtom pl' ∗ regsOwn rb ∗
       ptsTo (zetaBase + 0xc0#64) .discarded zetaQ2Bytes ∗
       ptsTo (aCur + 0x100#64) dA (polyQ2Bytes (PolyVec128 a)) ∗
       ptsTo (bCur + 0x100#64) dB (polyQ2Bytes (PolyVec128 b)) ∗
       ptsTo (sBase + 0x100#64) .full (polyQ2Bytes (fun _ => 0#128)) ∗ R) post := by
  cases rb; rename_i simd; cases simd
  dsimp only at hx1 hx3 hx4 hx9 hx15 hx16 hx17 hx18 ⊢
  subst hx1; subst hx3; subst hx4; subst hx9; subst hx15; subst hx16; subst hx17; subst hx18
  rw [ptsTo_zetaQ2_slots, ptsTo_polyQ2_slots, ptsTo_polyQ2_slots, ptsTo_polyQ2_slots]
  iterate 4 (
    sym_ntt_seg dotDecUMulAtom dotDecUMulAtom_len dotDecUMulAtom_norel dotDecUMulAtom_align to 0x0
  )
  rw [← ptsTo_zetaQ2_slots, ← ptsTo_polyQ2_slots, ← ptsTo_polyQ2_slots]
  refine finish_mul_q (polyQ2Bytes_eq (PolyVec128 (neonPolyNttMul16 a b))
    (nttMulPair_step (c := 8) (by decide) ?_ ?_ a b)
    (nttMulPair_step (c := 9) (by decide) ?_ ?_ a b)
    (nttMulPair_step (c := 10) (by decide) ?_ ?_ a b)
    (nttMulPair_step (c := 11) (by decide) ?_ ?_ a b)) ?_
  any_goals decide +kernel
  refine hcont _ ?_ rfl rfl rfl
  unfold DotDecUPost; dsimp only
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl⟩

private theorem dot_dec_u_mul_q3_ok {onExit : ProcessOutcome → Prop}
    {pl' : LinkPlacement} {zetaBase aCur bCur sBase mCur : BitVec 64}
    {dA dB : Dfrac} {a b : Poly16}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hx1 : rb.x1 = mCur) (hx3 : rb.x3 = 0x180#64) (hx4 : rb.x4 = aCur) (hx9 : rb.x9 = bCur)
    (hx15 : rb.x15 = zetaBase + 230#64)
    (hx16 : rb.x16 = 0xf301#64) (hx17 : rb.x17 = 0x0d01#64) (hx18 : rb.x18 = sBase)
    (hcont : ∀ rb' : MachineRegs,
      DotDecUPost rb bCur mCur rb' →
      Reaches onExit (pl'.atomAddr dotDecUMulAtom.id + 0x130#64)
        (CodeAtomLoaded dotDecUMulAtom pl' ∗ regsOwn rb' ∗
         ptsTo (zetaBase + 0xe0#64) .discarded zetaQ3Bytes ∗
         ptsTo (aCur + 0x180#64) dA (polyQ3Bytes (PolyVec128 a)) ∗
         ptsTo (bCur + 0x180#64) dB (polyQ3Bytes (PolyVec128 b)) ∗
         ptsTo (sBase + 0x180#64) .full (polyQ3Bytes (PolyVec128 (neonPolyNttMul16 a b))) ∗
         R) post) :
    Reaches onExit (pl'.atomAddr dotDecUMulAtom.id + 0#64)
      (CodeAtomLoaded dotDecUMulAtom pl' ∗ regsOwn rb ∗
       ptsTo (zetaBase + 0xe0#64) .discarded zetaQ3Bytes ∗
       ptsTo (aCur + 0x180#64) dA (polyQ3Bytes (PolyVec128 a)) ∗
       ptsTo (bCur + 0x180#64) dB (polyQ3Bytes (PolyVec128 b)) ∗
       ptsTo (sBase + 0x180#64) .full (polyQ3Bytes (fun _ => 0#128)) ∗ R) post := by
  cases rb; rename_i simd; cases simd
  dsimp only at hx1 hx3 hx4 hx9 hx15 hx16 hx17 hx18 ⊢
  subst hx1; subst hx3; subst hx4; subst hx9; subst hx15; subst hx16; subst hx17; subst hx18
  rw [ptsTo_zetaQ3_slots, ptsTo_polyQ3_slots, ptsTo_polyQ3_slots, ptsTo_polyQ3_slots]
  sym_ntt_seg dotDecUMulAtom dotDecUMulAtom_len dotDecUMulAtom_norel dotDecUMulAtom_align to 0x130
  rw [← ptsTo_zetaQ3_slots, ← ptsTo_polyQ3_slots, ← ptsTo_polyQ3_slots]
  refine finish_mul_q (polyQ3Bytes_eq (PolyVec128 (neonPolyNttMul16 a b))
    (nttMulPair_step (c := 12) (by decide) ?_ ?_ a b)
    (nttMulPair_step (c := 13) (by decide) ?_ ?_ a b)
    (nttMulPair_step (c := 14) (by decide) ?_ ?_ a b)
    (nttMulPair_step (c := 15) (by decide) ?_ ?_ a b)) ?_
  any_goals decide +kernel
  refine hcont _ ?_
  unfold DotDecUPost; dsimp only
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl⟩

private theorem dot_dec_u_add_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {bCur accPtr mNext : BitVec 64} {prod acc : Poly16}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp.toNat % 16 = 0)
    (hx1 : rb.x1 = mNext) (hx9 : rb.x9 = bCur) (hx30 : rb.x30 = accPtr)
    (hcont : ∀ rb' : MachineRegs,
      DotDecUPost rb (bCur + 0x200#64) mNext rb' →
      rb'.pstate = subPState mNext 0x800#64 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xa524#64)
        (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb' ∗
         ptsTo accPtr .full (poly32Bytes (PolyVec128 (polyAdd16 prod acc))) ∗
         ptsTo (rb'.sp + 0x38e0#64) .full (poly32Bytes (PolyVec128 prod)) ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xa39c#64)
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb ∗
       ptsTo accPtr .full (poly32Bytes (PolyVec128 acc)) ∗
       ptsTo (rb.sp + 0x38e0#64) .full (poly32Bytes (PolyVec128 prod)) ∗ R) post := by
  refine reaches_enter_named_subAtom dotDecUAddAtom rfl (start := 0xa39c) (len := 0x188)
    kyberDecapsNeonAtom_bytes_len (by decide +kernel) fun pl' hlink => ?_
  have hsp_al : ((rb.sp &&& 0b1111#64) == 0#64) = true :=
    (bv64_aligned16_iff_mod16 rb.sp).mpr hsp
  cases rb; rename_i simd; cases simd
  dsimp only at hsp hsp_al hx1 hx9 hx30 ⊢
  subst hx1; subst hx9; subst hx30
  rw [ptsTo_poly32_slots, ptsTo_poly32_slots]
  sym_ntt_seg dotDecUAddAtom dotDecUAddAtom_len dotDecUAddAtom_norel dotDecUAddAtom_align to 0x08
  generalize hpst : Arm64.PState.mk _ _ _ _ = pst
  sym_ntt_seg dotDecUAddAtom dotDecUAddAtom_len dotDecUAddAtom_norel dotDecUAddAtom_align to 0x188
  subst hpst
  rw [ptsTo_fold_poly32_tail, ptsTo_poly32_slots_tail, poly32Bytes_add_eq prod acc]
  refine reaches_exit_named_subAtom dotDecUAddAtom rfl hlink (endOff := 0xa524) (by decide)
    (hcont _ ?_ rfl)
  unfold DotDecUPost; dsimp only
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl⟩

/-! ## 3. Single Outer Iteration & 4-Iteration `kyber_decaps_dot_u_ok` -/

private theorem dot_dec_u_iter_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {aBase bCur accPtr mOff : BitVec 64}
    {dA dB : Dfrac} {a b acc : Poly16} {sInit : Fin 32 → BitVec 128}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp.toNat % 16 = 0)
    (hx1 : rb.x1 = mOff) (hx5 : rb.x5 = pl.atomAddr zetaAtom.id + 134#64)
    (hx9 : rb.x9 = bCur) (hx14 : rb.x14 = aBase)
    (hx16 : rb.x16 = 0xf301#64) (hx17 : rb.x17 = 0x0d01#64)
    (hx18 : rb.x18 = rb.sp + 0x38e0#64) (hx30 : rb.x30 = accPtr) (hv0 : rb.simd.v0 = 0#128)
    (hcont : ∀ rb' : MachineRegs,
      DotDecUPost rb (bCur + 0x200#64) (mOff + 0x200#64) rb' →
      rb'.pstate = subPState (mOff + 0x200#64) 0x800#64 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xa524#64)
        (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb' ∗
         ptsTo (aBase + mOff) dA (poly32Bytes (PolyVec128 a)) ∗
         ptsTo bCur dB (poly32Bytes (PolyVec128 b)) ∗
         ptsTo accPtr .full (poly32Bytes (PolyVec128 (polyAdd16 (neonPolyNttMul16 a b) acc))) ∗
         ptsTo (rb'.sp + 0x38e0#64) .full (poly32Bytes (PolyVec128 (neonPolyNttMul16 a b))) ∗
         R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xa1dc#64)
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb ∗
       ptsTo (aBase + mOff) dA (poly32Bytes (PolyVec128 a)) ∗
       ptsTo bCur dB (poly32Bytes (PolyVec128 b)) ∗
       ptsTo accPtr .full (poly32Bytes (PolyVec128 acc)) ∗
       ptsTo (rb.sp + 0x38e0#64) .full (poly32Bytes sInit) ∗ R) post := by
  let aCur := aBase + mOff
  let pA := ptsTo aCur dA (poly32Bytes (PolyVec128 a))
  let pB := ptsTo bCur dB (poly32Bytes (PolyVec128 b))
  let pAcc := ptsTo accPtr .full (poly32Bytes (PolyVec128 acc))
  rw [show (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb ∗
       pA ∗ pB ∗ pAcc ∗ ptsTo (rb.sp + 0x38e0#64) .full (poly32Bytes sInit) ∗ R) =
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb ∗
       ptsTo (rb.sp + 0x38e0#64) .full (poly32Bytes sInit) ∗
       (RODataAtomLoaded zetaAtom pl ∗ pA ∗ pB ∗ pAcc ∗ R)) by sep_perm]
  refine dot_dec_u_zero_ok hsp hx1 hx5 hx9 hx14 hv0 fun rb0 h0 hx3_0 hx4_0 hx15_0 => ?_
  have hsp0 : rb0.sp = rb.sp := h0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let sBase := rb0.sp + 0x38e0#64
  rw [show (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb0 ∗
       ptsTo sBase .full (poly32Bytes (fun _ => 0#128)) ∗
       (RODataAtomLoaded zetaAtom pl ∗ pA ∗ pB ∗ pAcc ∗ R)) =
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb0 ∗
       (pA ∗ pB ∗ ptsTo sBase .full (poly32Bytes (fun _ => 0#128)) ∗ pAcc ∗ R)) by sep_perm]
  refine reaches_enter_named_subAtom_zetaQ dotDecUMulAtom rfl (start := 0xa26c) (len := 0x130)
    kyberDecapsNeonAtom_bytes_len (by decide +kernel) fun plMul hlinkMul => ?_
  let cMul := CodeAtomLoaded dotDecUMulAtom plMul
  let zb := pl.atomAddr zetaAtom.id
  let z0 := ptsTo (zb + 0x80#64) .discarded zetaQ0Bytes
  let z1 := ptsTo (zb + 0xa0#64) .discarded zetaQ1Bytes
  let z2 := ptsTo (zb + 0xc0#64) .discarded zetaQ2Bytes
  let z3 := ptsTo (zb + 0xe0#64) .discarded zetaQ3Bytes
  let aQ0 := ptsTo aCur dA (polyQ0Bytes (PolyVec128 a))
  let aQ1 := ptsTo (aCur + 0x80#64) dA (polyQ1Bytes (PolyVec128 a))
  let aQ2 := ptsTo (aCur + 0x100#64) dA (polyQ2Bytes (PolyVec128 a))
  let aQ3 := ptsTo (aCur + 0x180#64) dA (polyQ3Bytes (PolyVec128 a))
  let bQ0 := ptsTo bCur dB (polyQ0Bytes (PolyVec128 b))
  let bQ1 := ptsTo (bCur + 0x80#64) dB (polyQ1Bytes (PolyVec128 b))
  let bQ2 := ptsTo (bCur + 0x100#64) dB (polyQ2Bytes (PolyVec128 b))
  let bQ3 := ptsTo (bCur + 0x180#64) dB (polyQ3Bytes (PolyVec128 b))
  let sZ0 := ptsTo sBase .full (polyQ0Bytes (fun _ => 0#128))
  let sZ1 := ptsTo (sBase + 0x80#64) .full (polyQ1Bytes (fun _ => 0#128))
  let sZ2 := ptsTo (sBase + 0x100#64) .full (polyQ2Bytes (fun _ => 0#128))
  let sZ3 := ptsTo (sBase + 0x180#64) .full (polyQ3Bytes (fun _ => 0#128))
  let prod := neonPolyNttMul16 a b
  let sP0 := ptsTo sBase .full (polyQ0Bytes (PolyVec128 prod))
  let sP1 := ptsTo (sBase + 0x80#64) .full (polyQ1Bytes (PolyVec128 prod))
  let sP2 := ptsTo (sBase + 0x100#64) .full (polyQ2Bytes (PolyVec128 prod))
  let sP3 := ptsTo (sBase + 0x180#64) .full (polyQ3Bytes (PolyVec128 prod))
  let tail := CodeAtomLoaded kyberDecapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ pAcc ∗ R
  dsimp only [zetaQuartersSep, pA, pB]
  rw [ptsTo_poly32Bytes_quarters aCur, ptsTo_poly32Bytes_quarters bCur,
      ptsTo_poly32Bytes_quarters sBase]
  rw [show (cMul ∗ regsOwn rb0 ∗ (z0 ∗ z1 ∗ z2 ∗ z3) ∗
       CodeAtomLoaded kyberDecapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗
       ((aQ0 ∗ aQ1 ∗ aQ2 ∗ aQ3) ∗ (bQ0 ∗ bQ1 ∗ bQ2 ∗ bQ3) ∗ (sZ0 ∗ sZ1 ∗ sZ2 ∗ sZ3) ∗
        pAcc ∗ R)) =
      (cMul ∗ regsOwn rb0 ∗ z0 ∗ aQ0 ∗ bQ0 ∗ sZ0 ∗
       (z1 ∗ z2 ∗ z3 ∗ aQ1 ∗ aQ2 ∗ aQ3 ∗ bQ1 ∗ bQ2 ∗ bQ3 ∗ sZ1 ∗ sZ2 ∗ sZ3 ∗ tail)) by
      dsimp only [tail]; sep_perm]
  refine dot_dec_u_mul_q0_ok h0.2.1 hx3_0 hx4_0 h0.2.2.2.2.2.1 hx15_0
    (h0.2.2.2.2.2.2.2.2.2.2.2.1.trans hx16) (h0.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hx17)
    ((h0.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hx18).trans (by rw [← hsp0]))
    fun rb1 h1 hx3_1 hx4_1 hx15_1 => ?_
  have h01 := h0.trans h1
  rw [show (cMul ∗ regsOwn rb1 ∗ z0 ∗ aQ0 ∗ bQ0 ∗ sP0 ∗
       (z1 ∗ z2 ∗ z3 ∗ aQ1 ∗ aQ2 ∗ aQ3 ∗ bQ1 ∗ bQ2 ∗ bQ3 ∗ sZ1 ∗ sZ2 ∗ sZ3 ∗ tail)) =
      (cMul ∗ regsOwn rb1 ∗ z1 ∗ aQ1 ∗ bQ1 ∗ sZ1 ∗
       (z0 ∗ z2 ∗ z3 ∗ aQ0 ∗ aQ2 ∗ aQ3 ∗ bQ0 ∗ bQ2 ∗ bQ3 ∗ sP0 ∗ sZ2 ∗ sZ3 ∗ tail)) by sep_perm]
  refine dot_dec_u_mul_q1_ok h01.2.1 hx3_1 hx4_1 h01.2.2.2.2.2.1 hx15_1
    (h01.2.2.2.2.2.2.2.2.2.2.2.1.trans hx16) (h01.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hx17)
    ((h01.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hx18).trans (by rw [← hsp0]))
    fun rb2 h2 hx3_2 hx4_2 hx15_2 => ?_
  have h02 := h01.trans h2
  rw [show (cMul ∗ regsOwn rb2 ∗ z1 ∗ aQ1 ∗ bQ1 ∗ sP1 ∗
       (z0 ∗ z2 ∗ z3 ∗ aQ0 ∗ aQ2 ∗ aQ3 ∗ bQ0 ∗ bQ2 ∗ bQ3 ∗ sP0 ∗ sZ2 ∗ sZ3 ∗ tail)) =
      (cMul ∗ regsOwn rb2 ∗ z2 ∗ aQ2 ∗ bQ2 ∗ sZ2 ∗
       (z0 ∗ z1 ∗ z3 ∗ aQ0 ∗ aQ1 ∗ aQ3 ∗ bQ0 ∗ bQ1 ∗ bQ3 ∗ sP0 ∗ sP1 ∗ sZ3 ∗ tail)) by sep_perm]
  refine dot_dec_u_mul_q2_ok h02.2.1 hx3_2 hx4_2 h02.2.2.2.2.2.1 hx15_2
    (h02.2.2.2.2.2.2.2.2.2.2.2.1.trans hx16) (h02.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hx17)
    ((h02.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hx18).trans (by rw [← hsp0]))
    fun rb3 h3 hx3_3 hx4_3 hx15_3 => ?_
  have h03 := h02.trans h3
  rw [show (cMul ∗ regsOwn rb3 ∗ z2 ∗ aQ2 ∗ bQ2 ∗ sP2 ∗
       (z0 ∗ z1 ∗ z3 ∗ aQ0 ∗ aQ1 ∗ aQ3 ∗ bQ0 ∗ bQ1 ∗ bQ3 ∗ sP0 ∗ sP1 ∗ sZ3 ∗ tail)) =
      (cMul ∗ regsOwn rb3 ∗ z3 ∗ aQ3 ∗ bQ3 ∗ sZ3 ∗
       (z0 ∗ z1 ∗ z2 ∗ aQ0 ∗ aQ1 ∗ aQ2 ∗ bQ0 ∗ bQ1 ∗ bQ2 ∗ sP0 ∗ sP1 ∗ sP2 ∗ tail)) by sep_perm]
  refine dot_dec_u_mul_q3_ok h03.2.1 hx3_3 hx4_3 h03.2.2.2.2.2.1 hx15_3
    (h03.2.2.2.2.2.2.2.2.2.2.2.1.trans hx16) (h03.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hx17)
    ((h03.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hx18).trans (by rw [← hsp0]))
    fun rb4 h4 => ?_
  have h04 := h03.trans h4
  have hsp4 : rb4.sp = rb.sp := h04.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [show (cMul ∗ regsOwn rb4 ∗ z3 ∗ aQ3 ∗ bQ3 ∗ sP3 ∗
       (z0 ∗ z1 ∗ z2 ∗ aQ0 ∗ aQ1 ∗ aQ2 ∗ bQ0 ∗ bQ1 ∗ bQ2 ∗ sP0 ∗ sP1 ∗ sP2 ∗ tail)) =
      (cMul ∗ regsOwn rb4 ∗ zetaQuartersSep zb ∗
       (aQ0 ∗ aQ1 ∗ aQ2 ∗ aQ3) ∗ (bQ0 ∗ bQ1 ∗ bQ2 ∗ bQ3) ∗ (sP0 ∗ sP1 ∗ sP2 ∗ sP3) ∗ tail) by
      unfold zetaQuartersSep; sep_perm]
  dsimp only [aQ0, aQ1, aQ2, aQ3, bQ0, bQ1, bQ2, bQ3, sP0, sP1, sP2, sP3, tail]
  rw [← ptsTo_poly32Bytes_quarters aCur, ← ptsTo_poly32Bytes_quarters bCur,
      ← ptsTo_poly32Bytes_quarters sBase]
  have hsBase4 : sBase = rb4.sp + 0x38e0#64 := by dsimp [sBase]; rw [hsp0, hsp4]
  rw [hsBase4]
  let pProd := ptsTo (rb4.sp + 0x38e0#64) .full (poly32Bytes (PolyVec128 prod))
  refine reaches_exit_named_subAtom_zetaQ dotDecUMulAtom rfl hlinkMul
    (endOff := 0xa39c) (by decide)
    (P' := pAcc ∗ pProd ∗ pA ∗ pB ∗ R) ?_
  rw [show (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb4 ∗
       (pAcc ∗ pProd ∗ pA ∗ pB ∗ R)) =
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb4 ∗ pAcc ∗ pProd ∗
       (RODataAtomLoaded zetaAtom pl ∗ pA ∗ pB ∗ R)) by sep_perm]
  refine dot_dec_u_add_ok (hsp4 ▸ hsp) h04.2.1 h04.2.2.2.2.2.1
    (h04.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hx30) fun rb5 h5 hpst => ?_
  let pAcc' := ptsTo accPtr .full (poly32Bytes (PolyVec128 (polyAdd16 prod acc)))
  let pProd' := ptsTo (rb5.sp + 0x38e0#64) .full (poly32Bytes (PolyVec128 prod))
  rw [show (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb5 ∗ pAcc' ∗ pProd' ∗
       (RODataAtomLoaded zetaAtom pl ∗ pA ∗ pB ∗ R)) =
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb5 ∗
       pA ∗ pB ∗ pAcc' ∗ pProd' ∗ R) by sep_perm]
  exact hcont rb5 (h04.trans h5) hpst

private theorem dot_dec_u_backedge {onExit : ProcessOutcome → Prop}
    {pl plBr : LinkPlacement} {mNext : BitVec 64} {rb : MachineRegs} {P : SepProp}
    {post : BitVec 64 → SepProp}
    (hlink : SubLink kyberDecapsNeonAtom pl 0xa524 plBr)
    (hpst : rb.pstate = subPState mNext 0x800#64)
    (hne : mNext = 0x200#64 ∨ mNext = 0x400#64 ∨ mNext = 0x600#64)
    (hcont : Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xa1dc#64)
      (CodeAtomLoaded dotDecUBrAtom plBr ∗ regsOwn rb ∗ P) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xa524#64)
      (CodeAtomLoaded dotDecUBrAtom plBr ∗ regsOwn rb ∗ P) post := by
  rw [hlink.pc_zero dotDecUBrAtom]
  have hstep := hlink.pc_sub dotDecUBrAtom (back := 0x348#64) (target := 0xa1dc#64)
  cases rb; rename_i simd; cases simd
  dsimp only at hpst ⊢; subst hpst
  rcases hne with rfl | rfl | rfl <;> (mlkem_step; rw [hstep]; exact hcont)

private theorem dot_dec_u_fallthrough {onExit : ProcessOutcome → Prop}
    {pl plBr : LinkPlacement} {rb : MachineRegs} {P : SepProp}
    {post : BitVec 64 → SepProp}
    (hlink : SubLink kyberDecapsNeonAtom pl 0xa524 plBr)
    (hpst : rb.pstate = subPState 0x800#64 0x800#64)
    (hcont : Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xa528#64)
      (regsOwn rb ∗ P) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xa524#64)
      (CodeAtomLoaded dotDecUBrAtom plBr ∗ regsOwn rb ∗ P) post := by
  rw [hlink.pc_zero dotDecUBrAtom]
  have hstep := hlink.pc_step dotDecUBrAtom (delta := 4#64) (target := 0xa528#64)
  cases rb; rename_i simd; cases simd
  dsimp only at hpst ⊢; subst hpst
  mlkem_step
  rw [hstep]
  exact Reaches.mono_pre (sepConj_elim_right _ _) hcont

/-- 4-iteration NEON dot-product loop in `neon::kyber_decapsulate` (`u'` row at `+0xa1dc..+0xa528`)
    connected to `neonVecDotNtt4_spec`. -/
theorem kyber_decaps_dot_u_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {aBase bBase accPtr : BitVec 64}
    {dA dB : Dfrac} {a0Bs a1Bs a2Bs a3Bs b0Bs b1Bs b2Bs b3Bs : List (BitVec 8)}
    {fa fb : Array Poly} {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp.toNat % 16 = 0)
    (hx1 : rb.x1 = 0#64) (hx5 : rb.x5 = pl.atomAddr zetaAtom.id + 134#64)
    (hx9 : rb.x9 = bBase) (hx14 : rb.x14 = aBase)
    (hx16 : rb.x16 = 0xf301#64) (hx17 : rb.x17 = 0x0d01#64)
    (hx18 : rb.x18 = rb.sp + 0x38e0#64) (hx30 : rb.x30 = accPtr) (hv0 : rb.simd.v0 = 0#128)
    (ha0 : a0Bs.length = 512) (ha1 : a1Bs.length = 512)
    (ha2 : a2Bs.length = 512) (ha3 : a3Bs.length = 512)
    (hb0 : b0Bs.length = 512) (hb1 : b1Bs.length = 512)
    (hb2 : b2Bs.length = 512) (hb3 : b3Bs.length = 512)
    (ha0_b : PolyBounded16 4095 (bytesToPoly16 a0Bs))
    (ha1_b : PolyBounded16 4095 (bytesToPoly16 a1Bs))
    (ha2_b : PolyBounded16 4095 (bytesToPoly16 a2Bs))
    (ha3_b : PolyBounded16 4095 (bytesToPoly16 a3Bs))
    (hb0_b : PolyBounded16 4095 (bytesToPoly16 b0Bs))
    (hb1_b : PolyBounded16 4095 (bytesToPoly16 b1Bs))
    (hb2_b : PolyBounded16 4095 (bytesToPoly16 b2Bs))
    (hb3_b : PolyBounded16 4095 (bytesToPoly16 b3Bs))
    (ha0_r : PolyRepresents (bytesToPoly16 a0Bs) (fa.getD 0 zeroPoly))
    (ha1_r : PolyRepresents (bytesToPoly16 a1Bs) (fa.getD 1 zeroPoly))
    (ha2_r : PolyRepresents (bytesToPoly16 a2Bs) (fa.getD 2 zeroPoly))
    (ha3_r : PolyRepresents (bytesToPoly16 a3Bs) (fa.getD 3 zeroPoly))
    (hb0_r : PolyRepresents (bytesToPoly16 b0Bs) (fb.getD 0 zeroPoly))
    (hb1_r : PolyRepresents (bytesToPoly16 b1Bs) (fb.getD 1 zeroPoly))
    (hb2_r : PolyRepresents (bytesToPoly16 b2Bs) (fb.getD 2 zeroPoly))
    (hb3_r : PolyRepresents (bytesToPoly16 b3Bs) (fb.getD 3 zeroPoly))
    (hpost : ∀ (rb' : MachineRegs) (outBs : List (BitVec 8)),
      DotDecUPost rb (bBase + 0x800#64) 0x800#64 rb' →
      outBs.length = 512 →
      bytesToPoly16 outBs =
        neonDot4Poly16 (bytesToPoly16 a0Bs) (bytesToPoly16 a1Bs)
          (bytesToPoly16 a2Bs) (bytesToPoly16 a3Bs)
          (bytesToPoly16 b0Bs) (bytesToPoly16 b1Bs)
          (bytesToPoly16 b2Bs) (bytesToPoly16 b3Bs) →
      PolyBounded16 8704 (bytesToPoly16 outBs) →
      PolyRepresentsMontInv (bytesToPoly16 outBs) (vecDotNtt 4 fa fb) →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xa528#64)
        (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb' ∗
         ptsTo aBase dA a0Bs ∗ ptsTo (aBase + 0x200#64) dA a1Bs ∗
         ptsTo (aBase + 0x400#64) dA a2Bs ∗ ptsTo (aBase + 0x600#64) dA a3Bs ∗
         ptsTo bBase dB b0Bs ∗ ptsTo (bBase + 0x200#64) dB b1Bs ∗
         ptsTo (bBase + 0x400#64) dB b2Bs ∗ ptsTo (bBase + 0x600#64) dB b3Bs ∗
         ptsTo accPtr .full outBs ∗ ptsToUninit (rb'.sp + 0x38e0#64) 512 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xa1dc#64)
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb ∗
       ptsTo aBase dA a0Bs ∗ ptsTo (aBase + 0x200#64) dA a1Bs ∗
       ptsTo (aBase + 0x400#64) dA a2Bs ∗ ptsTo (aBase + 0x600#64) dA a3Bs ∗
       ptsTo bBase dB b0Bs ∗ ptsTo (bBase + 0x200#64) dB b1Bs ∗
       ptsTo (bBase + 0x400#64) dB b2Bs ∗ ptsTo (bBase + 0x600#64) dB b3Bs ∗
       ptsTo accPtr .full (List.replicate 512 0#8) ∗ ptsToUninit (rb.sp + 0x38e0#64) 512 ∗ R)
      post := by
  refine reaches_dupl_br_subAtom dotDecUBrAtom rfl (brOff := 0xa524)
    kyberDecapsNeonAtom_bytes_len (by decide +kernel) fun plBr hlinkBr => ?_
  let cOuter := CodeAtomLoaded dotDecUBrAtom plBr
  let cMain := CodeAtomLoaded kyberDecapsNeonAtom pl
  let rZeta := RODataAtomLoaded zetaAtom pl
  rw [show (cOuter ∗ cMain ∗ rZeta ∗ regsOwn rb ∗
       ptsTo aBase dA a0Bs ∗ ptsTo (aBase + 0x200#64) dA a1Bs ∗
       ptsTo (aBase + 0x400#64) dA a2Bs ∗ ptsTo (aBase + 0x600#64) dA a3Bs ∗
       ptsTo bBase dB b0Bs ∗ ptsTo (bBase + 0x200#64) dB b1Bs ∗
       ptsTo (bBase + 0x400#64) dB b2Bs ∗ ptsTo (bBase + 0x600#64) dB b3Bs ∗
       ptsTo accPtr .full (List.replicate 512 0#8) ∗ ptsToUninit (rb.sp + 0x38e0#64) 512 ∗ R) =
      (ptsToUninit (rb.sp + 0x38e0#64) 512 ∗
       (cMain ∗ rZeta ∗ regsOwn rb ∗
        ptsTo aBase dA a0Bs ∗ ptsTo (aBase + 0x200#64) dA a1Bs ∗
        ptsTo (aBase + 0x400#64) dA a2Bs ∗ ptsTo (aBase + 0x600#64) dA a3Bs ∗
        ptsTo bBase dB b0Bs ∗ ptsTo (bBase + 0x200#64) dB b1Bs ∗
        ptsTo (bBase + 0x400#64) dB b2Bs ∗ ptsTo (bBase + 0x600#64) dB b3Bs ∗
        ptsTo accPtr .full (List.replicate 512 0#8) ∗ cOuter ∗ R)) by sep_perm]
  refine reaches_with_scratch512 fun sInit => ?_
  have ha0_eq := (poly32Bytes_polyVec128_bytesToPoly16 ha0).symm
  have ha1_eq := (poly32Bytes_polyVec128_bytesToPoly16 ha1).symm
  have ha2_eq := (poly32Bytes_polyVec128_bytesToPoly16 ha2).symm
  have ha3_eq := (poly32Bytes_polyVec128_bytesToPoly16 ha3).symm
  have hb0_eq := (poly32Bytes_polyVec128_bytesToPoly16 hb0).symm
  have hb1_eq := (poly32Bytes_polyVec128_bytesToPoly16 hb1).symm
  have hb2_eq := (poly32Bytes_polyVec128_bytesToPoly16 hb2).symm
  have hb3_eq := (poly32Bytes_polyVec128_bytesToPoly16 hb3).symm
  rw [ha0_eq, ha1_eq, ha2_eq, ha3_eq, hb0_eq, hb1_eq, hb2_eq, hb3_eq,
      replicate512_eq_poly32Bytes_zeroPoly16]
  let a0 := bytesToPoly16 a0Bs; let a1 := bytesToPoly16 a1Bs
  let a2 := bytesToPoly16 a2Bs; let a3 := bytesToPoly16 a3Bs
  let b0 := bytesToPoly16 b0Bs; let b1 := bytesToPoly16 b1Bs
  let b2 := bytesToPoly16 b2Bs; let b3 := bytesToPoly16 b3Bs
  let pA0 := ptsTo (aBase + 0#64) dA (poly32Bytes (PolyVec128 a0))
  let pA1 := ptsTo (aBase + 0x200#64) dA (poly32Bytes (PolyVec128 a1))
  let pA2 := ptsTo (aBase + 0x400#64) dA (poly32Bytes (PolyVec128 a2))
  let pA3 := ptsTo (aBase + 0x600#64) dA (poly32Bytes (PolyVec128 a3))
  let pB0 := ptsTo bBase dB (poly32Bytes (PolyVec128 b0))
  let pB1 := ptsTo (bBase + 0x200#64) dB (poly32Bytes (PolyVec128 b1))
  let pB2 := ptsTo (bBase + 0x400#64) dB (poly32Bytes (PolyVec128 b2))
  let pB3 := ptsTo (bBase + 0x600#64) dB (poly32Bytes (PolyVec128 b3))
  have haBase0 : aBase = aBase + 0#64 := by simp
  let acc0 := zeroPoly16
  let acc1 := polyAdd16 (neonPolyNttMul16 a0 b0) acc0
  let acc2 := polyAdd16 (neonPolyNttMul16 a1 b1) acc1
  let acc3 := polyAdd16 (neonPolyNttMul16 a2 b2) acc2
  let acc4 := polyAdd16 (neonPolyNttMul16 a3 b3) acc3
  rw [show (ptsTo (rb.sp + 0x38e0#64) .full (poly32Bytes sInit) ∗
       (cMain ∗ rZeta ∗ regsOwn rb ∗
        ptsTo aBase dA (poly32Bytes (PolyVec128 a0)) ∗ pA1 ∗ pA2 ∗ pA3 ∗
        pB0 ∗ pB1 ∗ pB2 ∗ pB3 ∗ ptsTo accPtr .full (poly32Bytes (PolyVec128 acc0)) ∗ cOuter ∗ R)) =
      (cMain ∗ rZeta ∗ regsOwn rb ∗ pA0 ∗ pB0 ∗
       ptsTo accPtr .full (poly32Bytes (PolyVec128 acc0)) ∗
       ptsTo (rb.sp + 0x38e0#64) .full (poly32Bytes sInit) ∗
       (pA1 ∗ pA2 ∗ pA3 ∗ pB1 ∗ pB2 ∗ pB3 ∗ cOuter ∗ R)) by (conv_lhs => rw [haBase0]); sep_perm]
  refine dot_dec_u_iter_ok hsp hx1 hx5 hx9 hx14 hx16 hx17 hx18 hx30 hv0 fun rb1 h1 hpst1 => ?_
  have hm1 : (0#64 : BitVec 64) + 0x200#64 = 0x200#64 := rfl
  rw [hm1] at h1 hpst1
  let pS1 := ptsTo (rb1.sp + 0x38e0#64) .full (poly32Bytes (PolyVec128 (neonPolyNttMul16 a0 b0)))
  rw [show (cMain ∗ rZeta ∗ regsOwn rb1 ∗ pA0 ∗ pB0 ∗
       ptsTo accPtr .full (poly32Bytes (PolyVec128 acc1)) ∗ pS1 ∗
       (pA1 ∗ pA2 ∗ pA3 ∗ pB1 ∗ pB2 ∗ pB3 ∗ cOuter ∗ R)) =
      (cOuter ∗ regsOwn rb1 ∗
       (cMain ∗ rZeta ∗ pA1 ∗ pB1 ∗ ptsTo accPtr .full (poly32Bytes (PolyVec128 acc1)) ∗ pS1 ∗
        pA0 ∗ pA2 ∗ pA3 ∗ pB0 ∗ pB2 ∗ pB3 ∗ R)) by sep_perm]
  refine dot_dec_u_backedge hlinkBr hpst1 (Or.inl rfl) ?_
  have hsp1 : rb1.sp = rb.sp := h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [show (cOuter ∗ regsOwn rb1 ∗
       (cMain ∗ rZeta ∗ pA1 ∗ pB1 ∗ ptsTo accPtr .full (poly32Bytes (PolyVec128 acc1)) ∗ pS1 ∗
        pA0 ∗ pA2 ∗ pA3 ∗ pB0 ∗ pB2 ∗ pB3 ∗ R)) =
      (cMain ∗ rZeta ∗ regsOwn rb1 ∗ pA1 ∗ pB1 ∗
       ptsTo accPtr .full (poly32Bytes (PolyVec128 acc1)) ∗ pS1 ∗
       (pA0 ∗ pA2 ∗ pA3 ∗ pB0 ∗ pB2 ∗ pB3 ∗ cOuter ∗ R)) by sep_perm]
  refine dot_dec_u_iter_ok (hsp1 ▸ hsp) h1.2.1 (h1.2.2.2.1.trans hx5)
    h1.2.2.2.2.2.1 (h1.2.2.2.2.2.2.2.2.2.2.1.trans hx14)
    (h1.2.2.2.2.2.2.2.2.2.2.2.1.trans hx16) (h1.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hx17)
    ((h1.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hx18).trans (by rw [hsp1]))
    (h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hx30)
    (h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hv0) fun rb2 h2 hpst2 => ?_
  have h12 := h1.trans h2
  have hb2_off : (bBase + 0x200#64) + 0x200#64 = bBase + 0x400#64 := by rw [BitVec.add_assoc]; rfl
  have hm2 : (0x200#64 : BitVec 64) + 0x200#64 = 0x400#64 := rfl
  rw [hb2_off, hm2] at h12; rw [hm2] at hpst2
  let pS2 := ptsTo (rb2.sp + 0x38e0#64) .full (poly32Bytes (PolyVec128 (neonPolyNttMul16 a1 b1)))
  rw [show (cMain ∗ rZeta ∗ regsOwn rb2 ∗ pA1 ∗ pB1 ∗
       ptsTo accPtr .full (poly32Bytes (PolyVec128 acc2)) ∗ pS2 ∗
       (pA0 ∗ pA2 ∗ pA3 ∗ pB0 ∗ pB2 ∗ pB3 ∗ cOuter ∗ R)) =
      (cOuter ∗ regsOwn rb2 ∗
       (cMain ∗ rZeta ∗ pA2 ∗ pB2 ∗ ptsTo accPtr .full (poly32Bytes (PolyVec128 acc2)) ∗ pS2 ∗
        pA0 ∗ pA1 ∗ pA3 ∗ pB0 ∗ pB1 ∗ pB3 ∗ R)) by sep_perm]
  refine dot_dec_u_backedge hlinkBr hpst2 (Or.inr (Or.inl rfl)) ?_
  have hsp2 : rb2.sp = rb.sp := h12.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [show (cOuter ∗ regsOwn rb2 ∗
       (cMain ∗ rZeta ∗ pA2 ∗ pB2 ∗ ptsTo accPtr .full (poly32Bytes (PolyVec128 acc2)) ∗ pS2 ∗
        pA0 ∗ pA1 ∗ pA3 ∗ pB0 ∗ pB1 ∗ pB3 ∗ R)) =
      (cMain ∗ rZeta ∗ regsOwn rb2 ∗ pA2 ∗ pB2 ∗
       ptsTo accPtr .full (poly32Bytes (PolyVec128 acc2)) ∗ pS2 ∗
       (pA0 ∗ pA1 ∗ pA3 ∗ pB0 ∗ pB1 ∗ pB3 ∗ cOuter ∗ R)) by sep_perm]
  refine dot_dec_u_iter_ok (hsp2 ▸ hsp) h12.2.1 (h12.2.2.2.1.trans hx5)
    h12.2.2.2.2.2.1 (h12.2.2.2.2.2.2.2.2.2.2.1.trans hx14)
    (h12.2.2.2.2.2.2.2.2.2.2.2.1.trans hx16) (h12.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hx17)
    ((h12.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hx18).trans (by rw [hsp2]))
    (h12.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hx30)
    (h12.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hv0) fun rb3 h3 hpst3 => ?_
  have h13 := h12.trans h3
  have hb3_off : (bBase + 0x400#64) + 0x200#64 = bBase + 0x600#64 := by rw [BitVec.add_assoc]; rfl
  have hm3 : (0x400#64 : BitVec 64) + 0x200#64 = 0x600#64 := rfl
  rw [hb3_off, hm3] at h13; rw [hm3] at hpst3
  let pS3 := ptsTo (rb3.sp + 0x38e0#64) .full (poly32Bytes (PolyVec128 (neonPolyNttMul16 a2 b2)))
  rw [show (cMain ∗ rZeta ∗ regsOwn rb3 ∗ pA2 ∗ pB2 ∗
       ptsTo accPtr .full (poly32Bytes (PolyVec128 acc3)) ∗ pS3 ∗
       (pA0 ∗ pA1 ∗ pA3 ∗ pB0 ∗ pB1 ∗ pB3 ∗ cOuter ∗ R)) =
      (cOuter ∗ regsOwn rb3 ∗
       (cMain ∗ rZeta ∗ pA3 ∗ pB3 ∗ ptsTo accPtr .full (poly32Bytes (PolyVec128 acc3)) ∗ pS3 ∗
        pA0 ∗ pA1 ∗ pA2 ∗ pB0 ∗ pB1 ∗ pB2 ∗ R)) by sep_perm]
  refine dot_dec_u_backedge hlinkBr hpst3 (Or.inr (Or.inr rfl)) ?_
  have hsp3 : rb3.sp = rb.sp := h13.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [show (cOuter ∗ regsOwn rb3 ∗
       (cMain ∗ rZeta ∗ pA3 ∗ pB3 ∗ ptsTo accPtr .full (poly32Bytes (PolyVec128 acc3)) ∗ pS3 ∗
        pA0 ∗ pA1 ∗ pA2 ∗ pB0 ∗ pB1 ∗ pB2 ∗ R)) =
      (cMain ∗ rZeta ∗ regsOwn rb3 ∗ pA3 ∗ pB3 ∗
       ptsTo accPtr .full (poly32Bytes (PolyVec128 acc3)) ∗ pS3 ∗
       (pA0 ∗ pA1 ∗ pA2 ∗ pB0 ∗ pB1 ∗ pB2 ∗ cOuter ∗ R)) by sep_perm]
  refine dot_dec_u_iter_ok (hsp3 ▸ hsp) h13.2.1 (h13.2.2.2.1.trans hx5)
    h13.2.2.2.2.2.1 (h13.2.2.2.2.2.2.2.2.2.2.1.trans hx14)
    (h13.2.2.2.2.2.2.2.2.2.2.2.1.trans hx16) (h13.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hx17)
    ((h13.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hx18).trans (by rw [hsp3]))
    (h13.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hx30)
    (h13.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hv0) fun rb4 h4 hpst4 => ?_
  have h14 := h13.trans h4
  have hb4_off : (bBase + 0x600#64) + 0x200#64 = bBase + 0x800#64 := by rw [BitVec.add_assoc]; rfl
  have hm4 : (0x600#64 : BitVec 64) + 0x200#64 = 0x800#64 := rfl
  rw [hb4_off, hm4] at h14; rw [hm4] at hpst4
  let pS4 := ptsTo (rb4.sp + 0x38e0#64) .full (poly32Bytes (PolyVec128 (neonPolyNttMul16 a3 b3)))
  rw [show (cMain ∗ rZeta ∗ regsOwn rb4 ∗ pA3 ∗ pB3 ∗
       ptsTo accPtr .full (poly32Bytes (PolyVec128 acc4)) ∗ pS4 ∗
       (pA0 ∗ pA1 ∗ pA2 ∗ pB0 ∗ pB1 ∗ pB2 ∗ cOuter ∗ R)) =
      (cOuter ∗ regsOwn rb4 ∗
       (pS4 ∗ cMain ∗ rZeta ∗ pA0 ∗ pA1 ∗ pA2 ∗ pA3 ∗ pB0 ∗ pB1 ∗ pB2 ∗ pB3 ∗
        ptsTo accPtr .full (poly32Bytes (PolyVec128 acc4)) ∗ R)) by sep_perm]
  refine dot_dec_u_fallthrough hlinkBr hpst4 ?_
  rw [show (regsOwn rb4 ∗
       (pS4 ∗ cMain ∗ rZeta ∗ pA0 ∗ pA1 ∗ pA2 ∗ pA3 ∗ pB0 ∗ pB1 ∗ pB2 ∗ pB3 ∗
        ptsTo accPtr .full (poly32Bytes (PolyVec128 acc4)) ∗ R)) =
      (pS4 ∗
       (cMain ∗ rZeta ∗ regsOwn rb4 ∗ pA0 ∗ pA1 ∗ pA2 ∗ pA3 ∗ pB0 ∗ pB1 ∗ pB2 ∗ pB3 ∗
        ptsTo accPtr .full (poly32Bytes (PolyVec128 acc4)) ∗ R)) by sep_perm]
  refine reaches_restore_scratch512 ?_
  dsimp only [pA0, pA1, pA2, pA3, pB0, pB1, pB2, pB3, acc4, acc3, acc2, acc1, acc0,
    a0, a1, a2, a3, b0, b1, b2, b3, cMain, rZeta]
  rw [← haBase0, dot4_accum_from_zero, ← ha0_eq, ← ha1_eq, ← ha2_eq, ← ha3_eq,
      ← hb0_eq, ← hb1_eq, ← hb2_eq, ← hb3_eq]
  rw [show (ptsToUninit (rb4.sp + 0x38e0#64) 512 ∗
       (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb4 ∗
        ptsTo aBase dA a0Bs ∗ ptsTo (aBase + 0x200#64) dA a1Bs ∗
        ptsTo (aBase + 0x400#64) dA a2Bs ∗ ptsTo (aBase + 0x600#64) dA a3Bs ∗
        ptsTo bBase dB b0Bs ∗ ptsTo (bBase + 0x200#64) dB b1Bs ∗
        ptsTo (bBase + 0x400#64) dB b2Bs ∗ ptsTo (bBase + 0x600#64) dB b3Bs ∗
        ptsTo accPtr .full (poly32Bytes (PolyVec128 (neonDot4Poly16
          (bytesToPoly16 a0Bs) (bytesToPoly16 a1Bs) (bytesToPoly16 a2Bs) (bytesToPoly16 a3Bs)
          (bytesToPoly16 b0Bs) (bytesToPoly16 b1Bs) (bytesToPoly16 b2Bs) (bytesToPoly16 b3Bs)))) ∗
        R)) =
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb4 ∗
       ptsTo aBase dA a0Bs ∗ ptsTo (aBase + 0x200#64) dA a1Bs ∗
       ptsTo (aBase + 0x400#64) dA a2Bs ∗ ptsTo (aBase + 0x600#64) dA a3Bs ∗
       ptsTo bBase dB b0Bs ∗ ptsTo (bBase + 0x200#64) dB b1Bs ∗
       ptsTo (bBase + 0x400#64) dB b2Bs ∗ ptsTo (bBase + 0x600#64) dB b3Bs ∗
       ptsTo accPtr .full (poly32Bytes (PolyVec128 (neonDot4Poly16
         (bytesToPoly16 a0Bs) (bytesToPoly16 a1Bs) (bytesToPoly16 a2Bs) (bytesToPoly16 a3Bs)
         (bytesToPoly16 b0Bs) (bytesToPoly16 b1Bs) (bytesToPoly16 b2Bs) (bytesToPoly16 b3Bs)))) ∗
       ptsToUninit (rb4.sp + 0x38e0#64) 512 ∗ R) by sep_perm]
  have hspec := neonVecDotNtt4_spec
    ha0_b ha1_b ha2_b ha3_b hb0_b hb1_b hb2_b hb3_b
    ha0_r ha1_r ha2_r ha3_r hb0_r hb1_r hb2_r hb3_r
  have hout_eq := bytesToPoly16_poly32Bytes_dot4
    (bytesToPoly16 a0Bs) (bytesToPoly16 a1Bs) (bytesToPoly16 a2Bs) (bytesToPoly16 a3Bs)
    (bytesToPoly16 b0Bs) (bytesToPoly16 b1Bs) (bytesToPoly16 b2Bs) (bytesToPoly16 b3Bs)
  exact hpost rb4 _ h14 (poly32Bytes_length _) hout_eq
    (hout_eq.symm ▸ hspec.1) (hout_eq.symm ▸ hspec.2)

end LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Dot2
