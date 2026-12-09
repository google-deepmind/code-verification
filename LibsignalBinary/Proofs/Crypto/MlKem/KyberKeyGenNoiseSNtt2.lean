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
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNtt8hBase
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNtt42BS
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdPerm
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdShifts
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper
meta import LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper
import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps

/-!
# `sHat` Stage 4, Stage 2, & Barrett (`KyberKeyGenNoiseSNtt2`)

Proves `kg_noiseS_ntt2_ok : KgNoiseSNtt2Spec` (`+0x4db0 .. +0x5110` of `kyberKeyGenNeonAtom`) using
the shared `FromSeedNtt42BS` loop and pipeline combinators (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenNoiseSNtt2

open Arm64 (PState leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  Entails SepProp MachineRegs SimdRegs Reaches
  ptsTo regsOwn subPState pers_dup sepConj_mono sepConj_mono_left sepConj_elim_right
)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon22kyber_generate_keypairKj4_Kj600_Kjc60_Kj620_Kj2_Kj80_EB8Atom
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs (zetaAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase (
  bind_regs reaches_enter_named_subAtom reaches_exit_named_subAtom
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedPolyBase (vecStage4 vecStage2 vecBarrett simdBarrett_mla_eq)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNtt42BS (
  bne_0x40_true_of_lt bne_0x80_true_of_lt stage4_step_pair_eq stage2_step_pair_eq
  bv64_add_def trunc16_f301 readReg64_gpr3 readReg64_gpr10 bv_step4 bv_step8 pair_ptr_step32
  step_poly16_loop stage4_enter_pair stage4_exit_pair stage2_enter_pair stage2_exit_pair
  step_ntt42B_pipeline
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (subAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step (ntt768ChunkStepsTac)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNtt8hBase (outPoly32Slots)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs (
  kyberKeyGenNeonAtom KyberKeyGenLoadedCtx ctx_kyberKeyGenNeon ctx_zeta kgCbd2CstSlots
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenNoiseSBase (
  kgNoiseSMidNttOff kgNoiseSLoopBackOff KgSLoopInv KgNoiseSNtt2Spec
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16)

/-! ## 1. Tight Region, Sub-Atom Slices, & Register Map (`+0x4db0 .. +0x5110`) -/

private theorem kyberKeyGenNeonAtom_len : kyberKeyGenNeonAtom.bytes.length = 29396 := by decide +kernel
private def subNtt2Region : CodeAtom := subAtom 99330 (slice_atom_bytes%
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon22kyber_generate_keypairKj4_Kj600_Kjc60_Kj620_Kj2_Kj80_EB8Atom 0x4db0 0x360)
private theorem subNtt2Region_len : subNtt2Region.bytes.length = 0x360 := by decide +kernel
private def subStage4 : CodeAtom := subAtom 99331 (slice_atom_bytes%
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon22kyber_generate_keypairKj4_Kj600_Kjc60_Kj620_Kj2_Kj80_EB8Atom 0x4db0 0x060)
private def subStage2Setup : CodeAtom := subAtom 99332 (slice_atom_bytes%
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon22kyber_generate_keypairKj4_Kj600_Kjc60_Kj620_Kj2_Kj80_EB8Atom 0x4e10 0x00c)
private def subStage2 : CodeAtom := subAtom 99333 (slice_atom_bytes%
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon22kyber_generate_keypairKj4_Kj600_Kjc60_Kj620_Kj2_Kj80_EB8Atom 0x4e1c 0x058)
private def subBarrett : CodeAtom := subAtom 99334 (slice_atom_bytes%
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon22kyber_generate_keypairKj4_Kj600_Kjc60_Kj620_Kj2_Kj80_EB8Atom 0x4e74 0x29c)

private def kgSRegs (rb0 : MachineRegs) (sp zetaAddr x3v x5v x10v : BitVec 64)
    (pst : PState) (fp : BitVec 32) (sr : SimdRegs) : MachineRegs :=
  ⟨0x4ebf#64, rb0.x1, rb0.x2, x3v, rb0.x4, x5v, 0xf9be#64, 0x53be#64,
   0x2260#64, rb0.x9, x10v, 0xf9fa#64, 0x47fa#64, 0x019b#64, 0x229b#64, 0x6833#64,
   0xf9dd#64, 0xc0dd#64, 0xf301#64, zetaAddr, sp + 0x0950#64, 0x997e#64, 0xfd57#64,
   0x9257#64, sp + 0x61d0#64, 0x03f9#64, 0x5ef9#64, 0x02dc#64, 0xd6dc#64,
   sp + 0x63a0#64, 0x0260#64, sp, pst, fp, sr⟩

private theorem rzr18 (rb : MachineRegs) :
    rb.readReg64 (.fromZRBits 18#5) = rb.x18 := rfl

private theorem kgCbd2CstSlots_head (sp : BitVec 64) :
    ∃ rest : SepProp, kgCbd2CstSlots sp =
      (ptsTo (sp + 0x660#64) .full (leBytes128 0x07060706030203020504050401000100#128) ∗ rest) :=
  ⟨_, rfl⟩

/-! ## 2. Stage 4 & Stage 2 Bodies and `kg_noiseS_ntt2_ok` -/

set_option maxHeartbeats 400000 in
set_option maxRecDepth 400000 in
private theorem step_stage4_body {onExit : ProcessOutcome → Prop} {pl pl' : LinkPlacement}
    (rb0 : MachineRegs) {sp outPtr x5v : BitVec 64} {pst0 : PState} {fp0 : BitVec 32} {sr0 : SimdRegs}
    (u : Fin 32 → BitVec 128) {b : Nat} {R : SepProp} {post : BitVec 64 → SepProp}
    (hb : b < 16) (hout16 : outPtr.toNat % 16 = 0)
    (hz_bnd : (pl.atomAddr zetaAtom.id).toNat + 256 ≤ 2 ^ 64) (hout_bnd : outPtr.toNat + 512 ≤ 2 ^ 64)
    (hv6 : sr0.v6 = 0x03020302030203020100010001000100#128) (hv17 : sr0.v17 = dup8x16 0x0d01#16)
    (hNext : ∀ (x5' : BitVec 64) (fp1 : BitVec 32) (sr1 : SimdRegs),
      sr1.v0 = dup8x16 0xf301#16 → sr1.v6 = sr0.v6 → sr1.v17 = sr0.v17 →
      Reaches onExit (pl'.atomAddr subStage4.id + 0x05c#64)
        (CodeAtomLoaded subStage4 pl' ∗
         regsOwn (kgSRegs rb0 sp (pl.atomAddr zetaAtom.id) (BitVec.ofNat 64 (4 * (b + 1))) x5'
           ((outPtr + BitVec.ofNat 64 (32 * (b + 1))) + 16#64)
           (subPState (BitVec.ofNat 64 (4 * b) + 4#64) 0x40#64) fp1 sr1) ∗
         RODataAtomLoaded zetaAtom pl ∗
         ptsTo (outPtr + BitVec.ofNat 64 (32 * b)) .full (leBytes128 (vecStage4 u ⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩)) ∗
         ptsTo (outPtr + BitVec.ofNat 64 (32 * b + 16)) .full (leBytes128 (vecStage4 u ⟨(2 * b + 1) % 32, Nat.mod_lt _ (by decide)⟩)) ∗ R) post) :
    Reaches onExit (pl'.atomAddr subStage4.id + 0#64)
      (CodeAtomLoaded subStage4 pl' ∗
       regsOwn (kgSRegs rb0 sp (pl.atomAddr zetaAtom.id) (BitVec.ofNat 64 (4 * b)) x5v
         ((outPtr + BitVec.ofNat 64 (32 * b)) + 16#64) pst0 fp0 sr0) ∗
       RODataAtomLoaded zetaAtom pl ∗
       ptsTo (outPtr + BitVec.ofNat 64 (32 * b)) .full (leBytes128 (u ⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩)) ∗
       ptsTo (outPtr + BitVec.ofNat 64 (32 * b + 16)) .full (leBytes128 (u ⟨(2 * b + 1) % 32, Nat.mod_lt _ (by decide)⟩)) ∗ R) post := by
  refine stage4_enter_pair hb hout16 hz_bnd hout_bnd fun hpa_al hpa_bnd hza_bnd _hzLen => ?_
  generalize hpa_def : outPtr + BitVec.ofNat 64 (32 * b) = pairAddr at hpa_al hpa_bnd ⊢
  generalize hzOff_def : BitVec.ofNat 64 (4 * b) = zOff at hza_bnd ⊢
  rcases sr0 with ⟨_, _, _, _, _, _, rv6, _, _, _, _, _, _, _, _, _, _, rv17, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  dsimp only [kgSRegs] at hv6 hv17 ⊢
  ntt768_chunk_steps (chunk := 32, maxChunks := 2, latch := false) to 0x05c
  subst hpa_def hzOff_def; simp only [rzr18, readReg64_gpr3, trunc16_f301]
  have ⟨hLo, hHi⟩ := stage4_step_pair_eq u hb hv6 hv17
  apply bind_regs; intro rbCur hrbCur
  have hrb : rbCur = kgSRegs rb0 sp (pl.atomAddr zetaAtom.id) (BitVec.ofNat 64 (4 * (b + 1))) rbCur.x5
      ((outPtr + BitVec.ofNat 64 (32 * (b + 1))) + 16#64)
      (subPState (BitVec.ofNat 64 (4 * b) + 4#64) 0x40#64) rbCur.fpsr rbCur.simd := by
    rw [hrbCur]; dsimp only [kgSRegs]; simp only [bv64_add_def, bv_step4, pair_ptr_step32]
  rw [hrb]
  exact stage4_exit_pair hLo hHi (hNext rbCur.x5 rbCur.fpsr rbCur.simd (by rw [hrbCur]) (by rw [hrbCur]) (by rw [hrbCur]))

set_option maxHeartbeats 400000 in
set_option maxRecDepth 400000 in
private theorem step_stage2_body {onExit : ProcessOutcome → Prop} {pl pl' : LinkPlacement}
    (rb0 : MachineRegs) {sp outPtr x5v : BitVec 64} {pst0 : PState} {fp0 : BitVec 32} {sr0 : SimdRegs}
    (v : Fin 32 → BitVec 128) {b : Nat} {R : SepProp} {post : BitVec 64 → SepProp}
    (hb : b < 16) (hout16 : outPtr.toNat % 16 = 0)
    (hz_bnd : (pl.atomAddr zetaAtom.id).toNat + 256 ≤ 2 ^ 64) (hout_bnd : outPtr.toNat + 512 ≤ 2 ^ 64)
    (hv0 : sr0.v0 = dup8x16 0xf301#16) (hv6 : sr0.v6 = 0x07060706030203020504050401000100#128)
    (hv17 : sr0.v17 = dup8x16 0x0d01#16)
    (hNext : ∀ (x5' : BitVec 64) (fp1 : BitVec 32) (sr1 : SimdRegs),
      sr1.v0 = sr0.v0 → sr1.v6 = sr0.v6 → sr1.v17 = sr0.v17 →
      Reaches onExit (pl'.atomAddr subStage2.id + 0x054#64)
        (CodeAtomLoaded subStage2 pl' ∗
         regsOwn (kgSRegs rb0 sp (pl.atomAddr zetaAtom.id)
           ((outPtr + BitVec.ofNat 64 (32 * (b + 1))) + 16#64) x5' (BitVec.ofNat 64 (8 * (b + 1)))
           (subPState (BitVec.ofNat 64 (8 * b) + 8#64) 0x80#64) fp1 sr1) ∗
         RODataAtomLoaded zetaAtom pl ∗
         ptsTo (outPtr + BitVec.ofNat 64 (32 * b)) .full (leBytes128 (vecStage2 v ⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩)) ∗
         ptsTo (outPtr + BitVec.ofNat 64 (32 * b + 16)) .full (leBytes128 (vecStage2 v ⟨(2 * b + 1) % 32, Nat.mod_lt _ (by decide)⟩)) ∗ R) post) :
    Reaches onExit (pl'.atomAddr subStage2.id + 0#64)
      (CodeAtomLoaded subStage2 pl' ∗
       regsOwn (kgSRegs rb0 sp (pl.atomAddr zetaAtom.id)
         ((outPtr + BitVec.ofNat 64 (32 * b)) + 16#64) x5v (BitVec.ofNat 64 (8 * b)) pst0 fp0 sr0) ∗
       RODataAtomLoaded zetaAtom pl ∗
       ptsTo (outPtr + BitVec.ofNat 64 (32 * b)) .full (leBytes128 (v ⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩)) ∗
       ptsTo (outPtr + BitVec.ofNat 64 (32 * b + 16)) .full (leBytes128 (v ⟨(2 * b + 1) % 32, Nat.mod_lt _ (by decide)⟩)) ∗ R) post := by
  refine stage2_enter_pair hb hout16 hz_bnd hout_bnd fun hpa_al hpa_bnd hza_bnd _hzLen => ?_
  generalize hpa_def : outPtr + BitVec.ofNat 64 (32 * b) = pairAddr at hpa_al hpa_bnd ⊢
  generalize hzOff_def : BitVec.ofNat 64 (8 * b) = zOff at hza_bnd ⊢
  rcases sr0 with ⟨rv0, _, _, _, _, _, rv6, _, _, _, _, _, _, _, _, _, _, rv17, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  dsimp only [kgSRegs] at hv0 hv6 hv17 ⊢
  ntt768_chunk_steps (chunk := 32, maxChunks := 2, latch := false) to 0x054
  subst hpa_def hzOff_def; simp only [readReg64_gpr10]
  have ⟨hLo, hHi⟩ := stage2_step_pair_eq v hb hv0 hv6 hv17
  apply bind_regs; intro rbCur hrbCur
  have hrb : rbCur = kgSRegs rb0 sp (pl.atomAddr zetaAtom.id)
      ((outPtr + BitVec.ofNat 64 (32 * (b + 1))) + 16#64) rbCur.x5 (BitVec.ofNat 64 (8 * (b + 1)))
      (subPState (BitVec.ofNat 64 (8 * b) + 8#64) 0x80#64) rbCur.fpsr rbCur.simd := by
    rw [hrbCur]; dsimp only [kgSRegs]; simp only [bv64_add_def, bv_step8, pair_ptr_step32]
  rw [hrb]
  exact stage2_exit_pair hLo hHi (hNext rbCur.x5 rbCur.fpsr rbCur.simd (by rw [hrbCur]) (by rw [hrbCur]) (by rw [hrbCur]))

set_option maxHeartbeats 400000 in
set_option maxRecDepth 400000 in
/-- Discharges `KgNoiseSNtt2Spec` (`+0x4db0 → +0x5110`). -/
theorem kg_noiseS_ntt2_ok : KgNoiseSNtt2Spec := by
  constructor
  intro onExit pl hpl sp prfPtr outPtr idx1 u rb R post
    hsp16 _hsp_bnd hout16 hout_bnd hinv hx1 hx2 hx3 hx4 hx9 hx10 hv6 hv17 hcont
  have hz_bnd : (pl.atomAddr zetaAtom.id).toNat + 256 ≤ 2 ^ 64 := hpl.zeta_bound
  have hrbS : rb = kgSRegs rb sp (pl.atomAddr zetaAtom.id) (BitVec.ofNat 64 (4 * 0)) rb.x5
      ((outPtr + BitVec.ofNat 64 (32 * 0)) + 16#64) rb.pstate rb.fpsr rb.simd := by
    rcases hinv with ⟨hsp, hx29, hx0, hx6, hx7, hx8, hx11, hx12, hx13, hx14, hx15,
      hx16, hx17, hx18, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28, hx30⟩
    cases rb; dsimp only [kgSRegs] at *; simp_all [BitVec.add_zero]
  rcases kgCbd2CstSlots_head sp with ⟨cstRest, hcst⟩
  have hDupCtx : KyberKeyGenLoadedCtx pl ⊢
      CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ KyberKeyGenLoadedCtx pl := by
    have h1 : KyberKeyGenLoadedCtx pl ⊢ KyberKeyGenLoadedCtx pl ∗ KyberKeyGenLoadedCtx pl := by
      rw [← pers_dup (KyberKeyGenLoadedCtx pl)]; exact Entails.rfl
    exact (h1.trans (sepConj_mono (h1.trans (sepConj_mono (ctx_kyberKeyGenNeon pl) (ctx_zeta pl))) (Entails.refl _))).trans (by sep_perm)
  rw [hrbS, hcst]
  dsimp only [kgNoiseSMidNttOff]
  refine Reaches.mono_pre (sepConj_mono_left _ hDupCtx) ?_
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (reaches_enter_named_subAtom (start := 0x4db0) (len := 0x360) subNtt2Region rfl kyberKeyGenNeonAtom_len
      (by decide +kernel) fun plReg hlinkReg => ?_)
  refine Reaches.mono_pre (by sep_perm)
    (step_ntt42B_pipeline (parent := subNtt2Region) (pl := plReg) (plZ := pl)
      (sub4 := subStage4) (sub2Setup := subStage2Setup) (sub2 := subStage2) (subBar := subBarrett)
      (off4 := 0x000) (off2S := 0x060) (off2 := 0x06c) (offBar := 0x0c4) (barLen := 0x29c) (offEnd := 0x360)
      (Cst := ptsTo (sp + 0x660#64) .full (leBytes128 0x07060706030203020504050401000100#128))
      (P1 := fun r => ∃ x5' pst' fp' sr', r = kgSRegs rb sp (pl.atomAddr zetaAtom.id) 0x40#64 x5' ((outPtr + 512#64) + 16#64) pst' fp' sr' ∧
        sr'.v0 = dup8x16 0xf301#16 ∧ sr'.v17 = dup8x16 0x0d01#16)
      (P2 := fun r => ∃ x5' pst' fp' sr', r = kgSRegs rb sp (pl.atomAddr zetaAtom.id) ((outPtr + 0#64) + 16#64) x5' 0#64 pst' fp' sr' ∧
        sr'.v0 = dup8x16 0xf301#16 ∧ sr'.v6 = 0x07060706030203020504050401000100#128 ∧ sr'.v17 = dup8x16 0x0d01#16)
      (P3 := fun r => ∃ x5' pst' fp' sr', r = kgSRegs rb sp (pl.atomAddr zetaAtom.id) ((outPtr + 512#64) + 16#64) x5' 0x80#64 pst' fp' sr')
      (P4 := fun r => ∃ x5' pst2 fp2 sr2 fp3 sr3, r =
        { kgSRegs rb sp (pl.atomAddr zetaAtom.id) ((outPtr + 512#64) + 16#64) x5' 0x80#64 pst2 fp2 sr2 with
          x1 := rb.x2, x4 := rb.x4 + 128#64, x9 := rb.x9 + 512#64, pstate := subPState rb.x2 4#64, fpsr := fp3, simd := sr3 })
      subNtt2Region_len rfl (by decide +kernel) rfl rfl (by decide +kernel) rfl
      rfl (by decide +kernel) rfl rfl (by decide +kernel) rfl
      (hS4 := fun pl1 R' hDone =>
        step_poly16_loop (St := BitVec 64 × PState × BitVec 32 × SimdRegs)
          (RegsOf := fun b st => kgSRegs rb sp (pl.atomAddr zetaAtom.id) (BitVec.ofNat 64 (4 * b)) st.1
            ((outPtr + BitVec.ofNat 64 (32 * b)) + 16#64) st.2.1 st.2.2.1 st.2.2.2)
          (MidRegsOf := fun b st => kgSRegs rb sp (pl.atomAddr zetaAtom.id) (BitVec.ofNat 64 (4 * (b + 1))) st.1
            ((outPtr + BitVec.ofNat 64 (32 * (b + 1))) + 16#64)
            (subPState (BitVec.ofNat 64 (4 * b) + 4#64) 0x40#64) st.2.2.1 st.2.2.2)
          (Inv := fun st => st.2.2.2.v6 = 0x03020302030203020100010001000100#128 ∧ st.2.2.2.v17 = dup8x16 0x0d01#16)
          (MidInv := fun st => st.2.2.2.v0 = dup8x16 0xf301#16 ∧
            st.2.2.2.v6 = 0x03020302030203020100010001000100#128 ∧ st.2.2.2.v17 = dup8x16 0x0d01#16)
          (Post := fun st => st.2.2.2.v0 = dup8x16 0xf301#16 ∧ st.2.2.2.v17 = dup8x16 0x0d01#16)
          (st0 := (rb.x5, rb.pstate, rb.fpsr, rb.simd)) ⟨hv6, hv17⟩
          (fun b hb ⟨x5v, pst0, fp0, sr0⟩ R'' hI hCont =>
            step_stage4_body rb u hb hout16 hz_bnd hout_bnd hI.1 hI.2 fun x5' fp1 sr1 hv0' hv6' hv17' =>
              hCont (x5', pst0, fp1, sr1) ⟨hv0', hv6'.trans hI.1, hv17'.trans hI.2⟩)
          (fun b hlt ⟨x5', _, fp1, sr1⟩ R'' hM hCont => by
            dsimp only [kgSRegs]; sym_branch hbr
            · exact hCont (x5', subPState (BitVec.ofNat 64 (4 * b) + 4#64) 0x40#64, fp1, sr1) ⟨hM.2.1, hM.2.2⟩
            · rw [bne_0x40_true_of_lt hlt] at hbr; cases hbr)
          (fun ⟨x5', _, fp1, sr1⟩ R'' hM hCont => by
            dsimp only [kgSRegs]; sym_branch _hbr
            exact hCont (x5', subPState 0x40#64 0x40#64, fp1, sr1) ⟨hM.1, hM.2.2⟩)
          (fun ⟨x5', pst', fp', sr'⟩ hP => hDone _ ⟨x5', pst', fp', sr', rfl, hP.1, hP.2⟩))
      (hS2S := fun pl2 rb1 R' hP1 hDone => by
        rcases hP1 with ⟨x5', pst', fp', sr', rfl, hv0', hv17'⟩
        rcases sr' with ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
          v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩
        dsimp only [subStage2Setup, kgSRegs] at *; rw [BitVec.add_zero]
        fast_raw_steps to 0x00c
        have hx90 : rb.x9 = (outPtr + 0#64) + 16#64 := by rw [hx9, BitVec.add_zero]
        apply bind_regs; intro rb2 hrb2
        have hc := hDone rb2 ⟨x5', pst', fp', rb2.simd,
          by rw [hrb2]; dsimp only [kgSRegs]; rw [← hx90],
          by rw [hrb2]; exact hv0', by rw [hrb2], by rw [hrb2]; exact hv17'⟩
        exact Reaches.mono_pre (by sep_perm) hc)
      (hS2 := fun pl3 rb2 R' hP2 hDone => by
        rcases hP2 with ⟨x5', pst', fp', sr', rfl, hv0', hv6', hv17'⟩
        refine Reaches.mono_pre (by dsimp only [Nat.mul_zero]; sep_perm)
          (step_poly16_loop (St := BitVec 64 × PState × BitVec 32 × SimdRegs)
            (RegsOf := fun b st => kgSRegs rb sp (pl.atomAddr zetaAtom.id)
              ((outPtr + BitVec.ofNat 64 (32 * b)) + 16#64) st.1 (BitVec.ofNat 64 (8 * b)) st.2.1 st.2.2.1 st.2.2.2)
            (MidRegsOf := fun b st => kgSRegs rb sp (pl.atomAddr zetaAtom.id)
              ((outPtr + BitVec.ofNat 64 (32 * (b + 1))) + 16#64) st.1 (BitVec.ofNat 64 (8 * (b + 1)))
              (subPState (BitVec.ofNat 64 (8 * b) + 8#64) 0x80#64) st.2.2.1 st.2.2.2)
            (Inv := fun st => st.2.2.2.v0 = dup8x16 0xf301#16 ∧
              st.2.2.2.v6 = 0x07060706030203020504050401000100#128 ∧ st.2.2.2.v17 = dup8x16 0x0d01#16)
            (MidInv := fun st => st.2.2.2.v0 = dup8x16 0xf301#16 ∧
              st.2.2.2.v6 = 0x07060706030203020504050401000100#128 ∧ st.2.2.2.v17 = dup8x16 0x0d01#16)
            (Post := fun _ => True)
            (st0 := (x5', pst', fp', sr')) ⟨hv0', hv6', hv17'⟩
            (fun b hb ⟨x5v, pst0, fp0, sr0⟩ R'' hI hCont =>
              step_stage2_body rb (vecStage4 u) hb hout16 hz_bnd hout_bnd hI.1 hI.2.1 hI.2.2 fun x5'' fp1 sr1 h0 h6 h17 =>
                hCont (x5'', pst0, fp1, sr1) ⟨h0.trans hI.1, h6.trans hI.2.1, h17.trans hI.2.2⟩)
            (fun b hlt ⟨x5'', _, fp1, sr1⟩ R'' hM hCont => by
              dsimp only [kgSRegs]; sym_branch hbr
              · exact hCont (x5'', subPState (BitVec.ofNat 64 (8 * b) + 8#64) 0x80#64, fp1, sr1) hM
              · rw [bne_0x80_true_of_lt hlt] at hbr; cases hbr)
            (fun ⟨x5'', _, fp1, sr1⟩ R'' _ hCont => by
              dsimp only [kgSRegs]; sym_branch _hbr; exact hCont (x5'', subPState 0x80#64 0x80#64, fp1, sr1) trivial)
            (fun ⟨x5'', pst2, fp2, sr2⟩ _ => hDone _ ⟨x5'', pst2, fp2, sr2, rfl⟩)))
      (hBar := fun pl4 rb3 R' hP3 hDone => by
        rcases hP3 with ⟨x5', pst2, fp2, sr2, rfl⟩
        rcases sr2 with ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
          v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩
        dsimp only [subBarrett, kgSRegs, outPoly32Slots]; rw [hx1, BitVec.add_zero]
        fast_raw_steps to 0x020
        ntt768_chunk_steps (chunk := 1, maxChunks := 1, latch := false) to 0x024
        fast_raw_steps to 0x29c
        apply bind_regs; intro rb4 hrb4
        have hregs : rb4 = { kgSRegs rb sp (pl.atomAddr zetaAtom.id) ((outPtr + 512#64) + 16#64) x5' 0x80#64 pst2 fp2
              rb4.simd with
            x1 := rb.x2, x4 := rb.x4 + 128#64, x9 := rb.x9 + 512#64,
            pstate := subPState rb.x2 4#64, fpsr := rb4.fpsr, simd := rb4.simd } := by
          rw [hrb4]; dsimp only [kgSRegs]; rfl
        rw [hregs]; have hc := hDone _ ⟨x5', pst2, fp2, rb4.simd, rb4.fpsr, rb4.simd, rfl⟩
        dsimp only [subBarrett, outPoly32Slots, vecBarrett] at hc
        exact Reaches.mono_pre (by simp only [simdBarrett_mla_eq]; sep_cancel) hc)
      (hDone := fun rb4 hP4 => by
        rcases hP4 with ⟨x5', pst2, fp2, sr2, fp3, sr3, hrb4⟩
        let Pexit : SepProp :=
          RODataAtomLoaded zetaAtom pl ∗ KyberKeyGenLoadedCtx pl ∗
            ptsTo (sp + 0x660#64) .full (leBytes128 0x07060706030203020504050401000100#128) ∗
            cstRest ∗ ptsTo outPtr .full (FromSeedSubBase.poly32Bytes (vecBarrett (vecStage2 (vecStage4 u)))) ∗ R
        refine Reaches.mono_pre (by dsimp only [Pexit]; sep_cancel)
          (reaches_exit_named_subAtom (stopOff := 0x360) (endOff := 0x5110)
            (rb' := rb4) (Q := CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ Pexit) (P' := Pexit)
            subNtt2Region rfl hlinkReg (by decide) ?_ (hperm := rfl))
        have hx9_end : rb.x9 + 512#64 = (outPtr + 512#64) + 16#64 := by
          rw [hx9, BitVec.add_assoc, BitVec.add_comm 16#64 512#64, ← BitVec.add_assoc]
        have hc := hcont rb4
          (by rw [hrb4]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
          (by rw [hrb4]; exact hx2) (by rw [hrb4, hx4]) (by rw [hrb4]; exact hx9_end) (by rw [hrb4, hx2])
        dsimp only [kgNoiseSLoopBackOff] at hc; rw [hcst] at hc
        exact Reaches.mono_pre (by dsimp only [Pexit]; sep_cancel) hc))

end LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenNoiseSNtt2
