/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedMulBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedThatMul01 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedStepTac -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedThatMul2
import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step

/-!
# Track C Inner `ntt_multiply` Quarter 3 & Full Loop (`FromSeedThatMul`)

Proves quarter `3` (`c = 12..15`) and assembles the full 16-iteration basecase
multiplication theorem `step_ntt_mul_all` on `nttMulSubAtom` (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 200000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.FromSeedThatMul

open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp MachineRegs Reaches regsOwn ptsTo)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase (poly32Bytes)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedMulBase (
  polyQ3Bytes ptsTo_poly32Bytes_quarters polyQ3Bytes_eq
  zetaQ3Bytes zetaQuartersSep nttMulZLoLit nttMulZHiLit nttMulPair_swap_step
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedThatMul01 (
  readReg64_gpr5 bv64_add_eq mono_ptsTo_bytes with_goal_regs step_mul_q0 step_mul_q1
  readReg64_zr13 readReg64_zr14 readReg64_zr20 readReg64_zr21 readReg64_zr22 readReg64_zr23
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedThatMul2 (step_mul_q2)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (Poly16 neonPolyNttMul16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128 dup8x16)

export LibsignalBinary.Proofs.Crypto.MlKem.FromSeedThatMul01 (nttMulSubAtom ThatConsts)

private theorem step_mul_q3 {onExit : ProcessOutcome → Prop}
    {pl' : LinkPlacement} {sp zetaBase aCur bCur : BitVec 64}
    {x1v x2v x3v x4v x8v x9v x10v : BitVec 64} {a b : Poly16}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hc : ThatConsts sp zetaBase rb)
    (hx1 : rb.x1 = x1v) (hx2 : rb.x2 = x2v) (hx3 : rb.x3 = x3v) (hx4 : rb.x4 = x4v)
    (hx5 : rb.x5 = 0x180#64) (hx6 : rb.x6 = bCur - 0x1840#64) (hx7 : rb.x7 = aCur)
    (hx8 : rb.x8 = x8v) (hx9 : rb.x9 = x9v) (hx10 : rb.x10 = x10v)
    (hx19 : rb.x19 = zetaBase + 230#64)
    (hcont : ∀ rb' : MachineRegs,
      ThatConsts sp zetaBase rb' →
      rb'.x1 = x1v → rb'.x2 = x2v → rb'.x3 = x3v → rb'.x4 = x4v →
      rb'.simd.v3 = dup8x16 0x0d01#16 →
      rb'.x8 = x8v → rb'.x9 = x9v → rb'.x10 = x10v →
      Reaches onExit (pl'.atomAddr nttMulSubAtom.id + 0x138#64)
        (CodeAtomLoaded nttMulSubAtom pl' ∗ regsOwn rb' ∗
         ptsTo (zetaBase + 0xe0#64) .discarded zetaQ3Bytes ∗
         ptsTo (aCur + 0x180#64) .full (polyQ3Bytes (PolyVec128 a)) ∗
         ptsTo (bCur + 0x180#64) .full (polyQ3Bytes (PolyVec128 b)) ∗
         ptsTo (sp + 0x28b0#64) .full (polyQ3Bytes (PolyVec128 (neonPolyNttMul16 a b))) ∗ R) post) :
    Reaches onExit (pl'.atomAddr nttMulSubAtom.id + 0#64)
      (CodeAtomLoaded nttMulSubAtom pl' ∗ regsOwn rb ∗
       ptsTo (zetaBase + 0xe0#64) .discarded zetaQ3Bytes ∗
       ptsTo (aCur + 0x180#64) .full (polyQ3Bytes (PolyVec128 a)) ∗
       ptsTo (bCur + 0x180#64) .full (polyQ3Bytes (PolyVec128 b)) ∗
       ptsTo (sp + 0x28b0#64) .full (polyQ3Bytes (fun _ => 0#128)) ∗ R) post := by
  rcases hc with ⟨hsp, hfp, hx0, hx11, hx12, hx13, hx14, hx15, hx16, hx17, hx18, hv0, hv1, hv2⟩
  cases rb; rename_i simd; cases simd
  dsimp only at hsp hfp hx0 hx1 hx2 hx3 hx4 hx5 hx6 hx7 hx8 hx9 hx10 hx11 hx12
  dsimp only at hx13 hx14 hx15 hx16 hx17 hx18 hx19 hv0 hv1 hv2 ⊢
  cases hsp.symm; cases hx1.symm; cases hx2.symm; cases hx3.symm; cases hx4.symm
  cases hx7.symm; cases hx8.symm; cases hx9.symm; cases hx10.symm
  subst hfp hx0 hx5 hx6 hx11 hx12 hx13 hx14 hx15 hx16 hx17 hx18 hx19 hv0 hv1 hv2
  dsimp only [polyQ3Bytes, zetaQ3Bytes]
  iterate 3 (
    ntt768_chunk_steps (chunk := 16, latch := false) to 0x0b4
    simp only [readReg64_zr13, readReg64_zr14, readReg64_zr20, readReg64_zr21,
      readReg64_zr22, readReg64_zr23]
    ntt768_chunk_steps (chunk := 16, latch := true) to 0x130
    detach_let_vals
    ntt768_step
    sym_branch hbr
    swap
    · simp only [readReg64_gpr5, bv64_add_eq] at hbr; exact absurd hbr (by decide))
  ntt768_chunk_steps (chunk := 16, latch := false) to 0x0b4
  simp only [readReg64_zr13, readReg64_zr14, readReg64_zr20, readReg64_zr21,
    readReg64_zr22, readReg64_zr23]
  ntt768_chunk_steps (chunk := 16, latch := true) to 0x130
  detach_let_vals
  ntt768_step
  sym_branch hbr
  · simp only [readReg64_gpr5, bv64_add_eq] at hbr; exact absurd hbr (by decide)
  refine mono_ptsTo_bytes (ptr := sp + 0x28b0#64) (dq := .full)
    (bs2 := polyQ3Bytes (PolyVec128 (neonPolyNttMul16 a b))) ?_ ?_
  · subst_detached_lets
    exact polyQ3Bytes_eq (PolyVec128 (neonPolyNttMul16 a b))
      (nttMulPair_swap_step (c := 12) (by decide) (zLo := nttMulZLoLit 12) (zHi := nttMulZHiLit 12) rfl rfl a b)
      (nttMulPair_swap_step (c := 13) (by decide) (zLo := nttMulZLoLit 13) (zHi := nttMulZHiLit 13) rfl rfl a b)
      (nttMulPair_swap_step (c := 14) (by decide) (zLo := nttMulZLoLit 14) (zHi := nttMulZHiLit 14) rfl rfl a b)
      (nttMulPair_swap_step (c := 15) (by decide) (zLo := nttMulZLoLit 15) (zHi := nttMulZHiLit 15) rfl rfl a b)
  · refine with_goal_regs ?_; intro rb'
    exact Reaches.mono_pre (by sep_perm) (hcont rb'
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      rfl rfl rfl rfl rfl rfl rfl rfl)

/-- Complete 16-iteration `ntt_multiply` loop on `nttMulSubAtom` (`0x000 .. 0x138`). -/
theorem step_ntt_mul_all {onExit : ProcessOutcome → Prop}
    {pl' : LinkPlacement} {sp zetaBase aCur bCur : BitVec 64}
    {x1v x2v x3v x4v x8v x9v x10v : BitVec 64} {a b : Poly16}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hc : ThatConsts sp zetaBase rb)
    (hx1 : rb.x1 = x1v) (hx2 : rb.x2 = x2v) (hx3 : rb.x3 = x3v) (hx4 : rb.x4 = x4v)
    (hx5 : rb.x5 = 0#64) (hx6 : rb.x6 = bCur - 0x1840#64) (hx7 : rb.x7 = aCur)
    (hx8 : rb.x8 = x8v) (hx9 : rb.x9 = x9v) (hx10 : rb.x10 = x10v)
    (hx19 : rb.x19 = zetaBase + 134#64)
    (hcont : ∀ rb' : MachineRegs,
      ThatConsts sp zetaBase rb' →
      rb'.x1 = x1v → rb'.x2 = x2v → rb'.x3 = x3v → rb'.x4 = x4v →
      rb'.simd.v3 = dup8x16 0x0d01#16 →
      rb'.x8 = x8v → rb'.x9 = x9v → rb'.x10 = x10v →
      Reaches onExit (pl'.atomAddr nttMulSubAtom.id + 0x138#64)
        (CodeAtomLoaded nttMulSubAtom pl' ∗ regsOwn rb' ∗
         zetaQuartersSep zetaBase ∗
         ptsTo aCur .full (poly32Bytes (PolyVec128 a)) ∗
         ptsTo bCur .full (poly32Bytes (PolyVec128 b)) ∗
         ptsTo (sp + 0x2730#64) .full (poly32Bytes (PolyVec128 (neonPolyNttMul16 a b))) ∗ R) post) :
    Reaches onExit (pl'.atomAddr nttMulSubAtom.id + 0#64)
      (CodeAtomLoaded nttMulSubAtom pl' ∗ regsOwn rb ∗
       zetaQuartersSep zetaBase ∗
       ptsTo aCur .full (poly32Bytes (PolyVec128 a)) ∗
       ptsTo bCur .full (poly32Bytes (PolyVec128 b)) ∗
       ptsTo (sp + 0x2730#64) .full (poly32Bytes (fun _ => 0#128)) ∗ R) post := by
  unfold zetaQuartersSep
  rw [ptsTo_poly32Bytes_quarters aCur .full (PolyVec128 a),
      ptsTo_poly32Bytes_quarters bCur .full (PolyVec128 b),
      ptsTo_poly32Bytes_quarters (sp + 0x2730#64) .full (fun _ => 0#128)]
  have hs1 : (sp + 0x2730#64) + 0x80#64 = sp + 0x27b0#64 := by rw [BitVec.add_assoc]; rfl
  have hs2 : (sp + 0x2730#64) + 0x100#64 = sp + 0x2830#64 := by rw [BitVec.add_assoc]; rfl
  have hs3 : (sp + 0x2730#64) + 0x180#64 = sp + 0x28b0#64 := by rw [BitVec.add_assoc]; rfl
  rw [hs1, hs2, hs3]
  refine Reaches.mono_pre (by sep_cancel; exact AtomSep.Entails.refl _)
    (step_mul_q0 (a := a) (b := b) hc hx1 hx2 hx3 hx4 hx5 hx6 hx7 hx8 hx9 hx10 hx19
      fun rb1 hc1 h1_1 h2_1 h3_1 h4_1 h5_1 h6_1 h7_1 h8_1 h9_1 h10_1 h19_1 _ => ?_)
  refine Reaches.mono_pre (by sep_cancel; exact AtomSep.Entails.refl _)
    (step_mul_q1 (a := a) (b := b) hc1 h1_1 h2_1 h3_1 h4_1 h5_1 h6_1 h7_1 h8_1 h9_1 h10_1 h19_1
      fun rb2 hc2 h1_2 h2_2 h3_2 h4_2 h5_2 h6_2 h7_2 h8_2 h9_2 h10_2 h19_2 _ => ?_)
  refine Reaches.mono_pre (by sep_cancel; exact AtomSep.Entails.refl _)
    (step_mul_q2 (a := a) (b := b) hc2 h1_2 h2_2 h3_2 h4_2 h5_2 h6_2 h7_2 h8_2 h9_2 h10_2 h19_2
      fun rb3 hc3 h1_3 h2_3 h3_3 h4_3 h5_3 h6_3 h7_3 h8_3 h9_3 h10_3 h19_3 _ => ?_)
  refine Reaches.mono_pre (by sep_cancel; exact AtomSep.Entails.refl _)
    (step_mul_q3 (a := a) (b := b) hc3 h1_3 h2_3 h3_3 h4_3 h5_3 h6_3 h7_3 h8_3 h9_3 h10_3 h19_3
      fun rb4 hc4 h1_4 h2_4 h3_4 h4_4 hv3_4 h8_4 h9_4 h10_4 => ?_)
  have hgoal := hcont rb4 hc4 h1_4 h2_4 h3_4 h4_4 hv3_4 h8_4 h9_4 h10_4
  unfold zetaQuartersSep at hgoal
  rw [ptsTo_poly32Bytes_quarters aCur .full (PolyVec128 a),
      ptsTo_poly32Bytes_quarters bCur .full (PolyVec128 b),
      ptsTo_poly32Bytes_quarters (sp + 0x2730#64) .full (PolyVec128 (neonPolyNttMul16 a b)),
      hs1, hs2, hs3] at hgoal
  exact Reaches.mono_pre (by sep_perm) hgoal

end LibsignalBinary.Proofs.Crypto.MlKem.FromSeedThatMul
