/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedPolyBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedCbdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNtt8hBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNtt42BS -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdPerm
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdShifts
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper
meta import LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps

/-!
# `eHat` Forward Binomial NTT Stage 4, Stage 2, & Barrett (`FromSeedNtt42B`)

Proves `step_ntt42BE` (`+0x626c .. +0x65cc`) for `eHat` in `generate_keypair_compressed` using the
shared engine in `FromSeedNtt42BS` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNtt42B

open Arm64 (PState leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (Entails SepProp MachineRegs SimdRegs Reaches ptsTo regsOwn subPState)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs (generateKeypairAtom zetaAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase (generateKeypairAtom_len bind_regs poly32Bytes)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedPolyBase (vecStage4 vecStage2 vecBarrett simdBarrett_mla_eq)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedCbdBase (cbdCstNtt)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNtt8hBase (ELoopInv rzr15 outPoly32Slots)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNtt42BS (
  bne_0x40_true_of_lt bne_0x80_true_of_lt stage4_step_pair_eq stage2_step_pair_eq
  bv64_add_def trunc16_f301 readReg64_gpr9 readReg64_gpr18 bv_step4 bv_step8 pair_ptr_step32
  step_poly16_loop stage4_enter_pair stage4_exit_pair stage2_enter_pair stage2_exit_pair
  step_ntt42B_pipeline
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (subAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step (ntt768ChunkStepsTac)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16)

/-! ## 1. `eHat` Sub-Atoms & Register Map (`+0x626c .. +0x65cc`) -/

def subStage4E : CodeAtom := subAtom 99241 (slice_atom_bytes%
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x626c 0x060)
def subStage2SetupE : CodeAtom := subAtom 99242 (slice_atom_bytes%
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x62cc 0x00c)
def subStage2E : CodeAtom := subAtom 99243 (slice_atom_bytes%
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x62d8 0x058)
def subBarrettE : CodeAtom := subAtom 99244 (slice_atom_bytes%
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x6330 0x29c)

@[expose] def eRegs (rb0 : MachineRegs) (sp zetaAddr x2v x9v x18v : BitVec 64)
    (pst : PState) (fp : BitVec 32) (sr : SimdRegs) : MachineRegs :=
  ⟨rb0.x0, rb0.x1, x2v, 0xfbb2#64, 0xf9be#64, 0x53be#64, 0x997e#64, 0xfd57#64,
   rb0.x8, x9v, 0x019b#64, 0x229b#64, 0x6833#64, 0xf9dd#64, 0xc0dd#64, 0xf301#64,
   0x4ebf#64, rb0.x17, x18v, 0x47fa#64, sp + 0x2730#64, 0x9257#64, zetaAddr,
   0x03f9#64, 0x5ef9#64, 0x02dc#64, 0xd6dc#64, 0x0260#64, 0x2260#64, sp + 0x7550#64,
   0xf9fa#64, sp, pst, fp, sr⟩

/-! ## 2. Stage 4 & Stage 2 Bodies and Combined `step_ntt42BE` -/

set_option maxHeartbeats 400000 in
set_option maxRecDepth 400000 in
private theorem step_stage4E_body {onExit : ProcessOutcome → Prop} {pl pl' : LinkPlacement}
    (rb0 : MachineRegs) {sp outPtr x2v : BitVec 64} {pst0 : PState} {fp0 : BitVec 32} {sr0 : SimdRegs}
    (u : Fin 32 → BitVec 128) {b : Nat} {R : SepProp} {post : BitVec 64 → SepProp}
    (hb : b < 16) (hout16 : outPtr.toNat % 16 = 0)
    (hz_bnd : (pl.atomAddr zetaAtom.id).toNat + 256 ≤ 2 ^ 64) (hout_bnd : outPtr.toNat + 512 ≤ 2 ^ 64)
    (hv6 : sr0.v6 = 0x03020302030203020100010001000100#128) (hv17 : sr0.v17 = dup8x16 0x0d01#16)
    (hNext : ∀ (x2' : BitVec 64) (fp1 : BitVec 32) (sr1 : SimdRegs),
      sr1.v0 = dup8x16 0xf301#16 → sr1.v6 = sr0.v6 → sr1.v17 = sr0.v17 →
      Reaches onExit (pl'.atomAddr subStage4E.id + 0x05c#64)
        (CodeAtomLoaded subStage4E pl' ∗
         regsOwn (eRegs rb0 sp (pl.atomAddr zetaAtom.id) x2'
           ((outPtr + BitVec.ofNat 64 (32 * (b + 1))) + 16#64) (BitVec.ofNat 64 (4 * (b + 1)))
           (subPState (BitVec.ofNat 64 (4 * b) + 4#64) 0x40#64) fp1 sr1) ∗
         RODataAtomLoaded zetaAtom pl ∗
         ptsTo (outPtr + BitVec.ofNat 64 (32 * b)) .full (leBytes128 (vecStage4 u ⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩)) ∗
         ptsTo (outPtr + BitVec.ofNat 64 (32 * b + 16)) .full (leBytes128 (vecStage4 u ⟨(2 * b + 1) % 32, Nat.mod_lt _ (by decide)⟩)) ∗ R) post) :
    Reaches onExit (pl'.atomAddr subStage4E.id + 0#64)
      (CodeAtomLoaded subStage4E pl' ∗
       regsOwn (eRegs rb0 sp (pl.atomAddr zetaAtom.id) x2v
         ((outPtr + BitVec.ofNat 64 (32 * b)) + 16#64) (BitVec.ofNat 64 (4 * b)) pst0 fp0 sr0) ∗
       RODataAtomLoaded zetaAtom pl ∗
       ptsTo (outPtr + BitVec.ofNat 64 (32 * b)) .full (leBytes128 (u ⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩)) ∗
       ptsTo (outPtr + BitVec.ofNat 64 (32 * b + 16)) .full (leBytes128 (u ⟨(2 * b + 1) % 32, Nat.mod_lt _ (by decide)⟩)) ∗ R) post := by
  refine stage4_enter_pair hb hout16 hz_bnd hout_bnd fun hpa_al hpa_bnd hza_bnd _hzLen => ?_
  generalize hpa_def : outPtr + BitVec.ofNat 64 (32 * b) = pairAddr at hpa_al hpa_bnd ⊢
  generalize hzOff_def : BitVec.ofNat 64 (4 * b) = zOff at hza_bnd ⊢
  rcases sr0 with ⟨_, _, _, _, _, _, rv6, _, _, _, _, _, _, _, _, _, _, rv17, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  dsimp only [eRegs] at hv6 hv17 ⊢
  ntt768_chunk_steps (chunk := 32, maxChunks := 2, latch := false) to 0x05c
  subst hpa_def hzOff_def; simp only [rzr15, readReg64_gpr18, trunc16_f301]
  have ⟨hLo, hHi⟩ := stage4_step_pair_eq u hb hv6 hv17
  apply bind_regs; intro rbCur hrbCur
  have hrb : rbCur = eRegs rb0 sp (pl.atomAddr zetaAtom.id) rbCur.x2
      ((outPtr + BitVec.ofNat 64 (32 * (b + 1))) + 16#64) (BitVec.ofNat 64 (4 * (b + 1)))
      (subPState (BitVec.ofNat 64 (4 * b) + 4#64) 0x40#64) rbCur.fpsr rbCur.simd := by
    rw [hrbCur]; dsimp only [eRegs]; simp only [bv64_add_def, bv_step4, pair_ptr_step32]
  rw [hrb]
  exact stage4_exit_pair hLo hHi (hNext rbCur.x2 rbCur.fpsr rbCur.simd (by rw [hrbCur]) (by rw [hrbCur]) (by rw [hrbCur]))

set_option maxHeartbeats 400000 in
set_option maxRecDepth 400000 in
private theorem step_stage2E_body {onExit : ProcessOutcome → Prop} {pl pl' : LinkPlacement}
    (rb0 : MachineRegs) {sp outPtr x2v : BitVec 64} {pst0 : PState} {fp0 : BitVec 32} {sr0 : SimdRegs}
    (v : Fin 32 → BitVec 128) {b : Nat} {R : SepProp} {post : BitVec 64 → SepProp}
    (hb : b < 16) (hout16 : outPtr.toNat % 16 = 0)
    (hz_bnd : (pl.atomAddr zetaAtom.id).toNat + 256 ≤ 2 ^ 64) (hout_bnd : outPtr.toNat + 512 ≤ 2 ^ 64)
    (hv0 : sr0.v0 = dup8x16 0xf301#16) (hv6 : sr0.v6 = 0x07060706030203020504050401000100#128)
    (hv17 : sr0.v17 = dup8x16 0x0d01#16)
    (hNext : ∀ (x2' : BitVec 64) (fp1 : BitVec 32) (sr1 : SimdRegs),
      sr1.v0 = sr0.v0 → sr1.v6 = sr0.v6 → sr1.v17 = sr0.v17 →
      Reaches onExit (pl'.atomAddr subStage2E.id + 0x054#64)
        (CodeAtomLoaded subStage2E pl' ∗
         regsOwn (eRegs rb0 sp (pl.atomAddr zetaAtom.id) x2' (BitVec.ofNat 64 (8 * (b + 1)))
           ((outPtr + BitVec.ofNat 64 (32 * (b + 1))) + 16#64)
           (subPState (BitVec.ofNat 64 (8 * b) + 8#64) 0x80#64) fp1 sr1) ∗
         RODataAtomLoaded zetaAtom pl ∗
         ptsTo (outPtr + BitVec.ofNat 64 (32 * b)) .full (leBytes128 (vecStage2 v ⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩)) ∗
         ptsTo (outPtr + BitVec.ofNat 64 (32 * b + 16)) .full (leBytes128 (vecStage2 v ⟨(2 * b + 1) % 32, Nat.mod_lt _ (by decide)⟩)) ∗ R) post) :
    Reaches onExit (pl'.atomAddr subStage2E.id + 0#64)
      (CodeAtomLoaded subStage2E pl' ∗
       regsOwn (eRegs rb0 sp (pl.atomAddr zetaAtom.id) x2v (BitVec.ofNat 64 (8 * b))
         ((outPtr + BitVec.ofNat 64 (32 * b)) + 16#64) pst0 fp0 sr0) ∗
       RODataAtomLoaded zetaAtom pl ∗
       ptsTo (outPtr + BitVec.ofNat 64 (32 * b)) .full (leBytes128 (v ⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩)) ∗
       ptsTo (outPtr + BitVec.ofNat 64 (32 * b + 16)) .full (leBytes128 (v ⟨(2 * b + 1) % 32, Nat.mod_lt _ (by decide)⟩)) ∗ R) post := by
  refine stage2_enter_pair hb hout16 hz_bnd hout_bnd fun hpa_al hpa_bnd hza_bnd _hzLen => ?_
  generalize hpa_def : outPtr + BitVec.ofNat 64 (32 * b) = pairAddr at hpa_al hpa_bnd ⊢
  generalize hzOff_def : BitVec.ofNat 64 (8 * b) = zOff at hza_bnd ⊢
  rcases sr0 with ⟨rv0, _, _, _, _, _, rv6, _, _, _, _, _, _, _, _, _, _, rv17, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  dsimp only [eRegs] at hv0 hv6 hv17 ⊢
  ntt768_chunk_steps (chunk := 32, maxChunks := 2, latch := false) to 0x054
  subst hpa_def hzOff_def; simp only [readReg64_gpr9]
  have ⟨hLo, hHi⟩ := stage2_step_pair_eq v hb hv0 hv6 hv17
  apply bind_regs; intro rbCur hrbCur
  have hrb : rbCur = eRegs rb0 sp (pl.atomAddr zetaAtom.id) rbCur.x2 (BitVec.ofNat 64 (8 * (b + 1)))
      ((outPtr + BitVec.ofNat 64 (32 * (b + 1))) + 16#64)
      (subPState (BitVec.ofNat 64 (8 * b) + 8#64) 0x80#64) rbCur.fpsr rbCur.simd := by
    rw [hrbCur]; dsimp only [eRegs]; simp only [bv64_add_def, bv_step8, pair_ptr_step32]
  rw [hrb]
  exact stage2_exit_pair hLo hHi (hNext rbCur.x2 rbCur.fpsr rbCur.simd (by rw [hrbCur]) (by rw [hrbCur]) (by rw [hrbCur]))

set_option maxHeartbeats 400000 in
set_option maxRecDepth 400000 in
/-- Combined `eHat` Stage 4 + Stage 2 + Barrett (`+0x626c .. +0x65cc`). -/
theorem step_ntt42BE {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) {sp outPtr : BitVec 64}
    {u : Fin 32 → BitVec 128} {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hsp16 : sp.toNat % 16 = 0)
    (hout16 : outPtr.toNat % 16 = 0)
    (hz_bnd : (pl.atomAddr zetaAtom.id).toNat + 256 ≤ 2 ^ 64)
    (hout_bnd : outPtr.toNat + 512 ≤ 2 ^ 64)
    (hinv : ELoopInv sp (pl.atomAddr zetaAtom.id) rb)
    (hx17 : rb.x17 = outPtr)
    (hx18 : rb.x18 = 0#64)
    (hx8 : rb.x8 = outPtr + 16#64)
    (hx9 : rb.x9 = outPtr + 16#64)
    (hv6 : rb.simd.v6 = 0x03020302030203020100010001000100#128)
    (hv17 : rb.simd.v17 = dup8x16 0x0d01#16)
    (hcont : ∀ (x2End x18End : BitVec 64) (fpEnd : BitVec 32) (simdEnd : SimdRegs),
      Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x65cc#64)
        (CodeAtomLoaded generateKeypairAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗
         regsOwn { rb with x1 := rb.x1 + 128#64, x2 := x2End, x8 := rb.x8 + 512#64,
                           x9 := 0x80#64, x17 := rb.x0, x18 := x18End,
                           pstate := subPState rb.x0 3#64, fpsr := fpEnd, simd := simdEnd } ∗
         cbdCstNtt sp ∗
         ptsTo outPtr .full (poly32Bytes (vecBarrett (vecStage2 (vecStage4 u)))) ∗ Frame) post) :
    Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x626c#64)
      (CodeAtomLoaded generateKeypairAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb ∗
       cbdCstNtt sp ∗ ptsTo outPtr .full (poly32Bytes u) ∗ Frame) post := by
  have hrbE : rb = eRegs rb sp (pl.atomAddr zetaAtom.id) rb.x2
      ((outPtr + BitVec.ofNat 64 (32 * 0)) + 16#64) (BitVec.ofNat 64 (4 * 0)) rb.pstate rb.fpsr rb.simd := by
    rcases hinv with ⟨hsp, hx29, hx3, hx4, hx5, hx6, hx7, hx10, hx11, hx12, hx13, hx14, hx15,
      hx16, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28, hx30⟩
    cases rb; dsimp only [eRegs] at *; simp_all [BitVec.add_zero]
  rw [hrbE]
  refine step_ntt42B_pipeline (parent := generateKeypairAtom)
    (sub4 := subStage4E) (sub2Setup := subStage2SetupE) (sub2 := subStage2E) (subBar := subBarrettE)
    (off4 := 0x626c) (off2S := 0x62cc) (off2 := 0x62d8) (offBar := 0x6330) (barLen := 0x29c) (offEnd := 0x65cc)
    (P1 := fun r => ∃ x2' pst' fp' sr', r = eRegs rb sp (pl.atomAddr zetaAtom.id) x2' ((outPtr + 512#64) + 16#64) 0x40#64 pst' fp' sr' ∧
      sr'.v0 = dup8x16 0xf301#16 ∧ sr'.v17 = dup8x16 0x0d01#16)
    (P2 := fun r => ∃ x2' pst' fp' sr', r = eRegs rb sp (pl.atomAddr zetaAtom.id) x2' 0#64 ((outPtr + 0#64) + 16#64) pst' fp' sr' ∧
      sr'.v0 = dup8x16 0xf301#16 ∧ sr'.v6 = 0x07060706030203020504050401000100#128 ∧ sr'.v17 = dup8x16 0x0d01#16)
    (P3 := fun r => ∃ x2' pst' fp' sr', r = eRegs rb sp (pl.atomAddr zetaAtom.id) x2' 0x80#64 ((outPtr + 512#64) + 16#64) pst' fp' sr')
    (P4 := fun r => ∃ x2' fp' sr', r = { rb with
      x1 := rb.x1 + 128#64, x2 := x2', x8 := rb.x8 + 512#64,
      x9 := 0x80#64, x17 := rb.x0, x18 := (outPtr + 512#64) + 16#64,
      pstate := subPState rb.x0 3#64, fpsr := fp', simd := sr' })
    generateKeypairAtom_len rfl (by decide +kernel) rfl rfl (by decide +kernel) rfl
    rfl (by decide +kernel) rfl rfl (by decide +kernel) rfl
    (hS4 := fun pl1 R' hDone =>
      step_poly16_loop (St := BitVec 64 × PState × BitVec 32 × SimdRegs)
        (RegsOf := fun b st => eRegs rb sp (pl.atomAddr zetaAtom.id) st.1
          ((outPtr + BitVec.ofNat 64 (32 * b)) + 16#64) (BitVec.ofNat 64 (4 * b)) st.2.1 st.2.2.1 st.2.2.2)
        (MidRegsOf := fun b st => eRegs rb sp (pl.atomAddr zetaAtom.id) st.1
          ((outPtr + BitVec.ofNat 64 (32 * (b + 1))) + 16#64) (BitVec.ofNat 64 (4 * (b + 1)))
          (subPState (BitVec.ofNat 64 (4 * b) + 4#64) 0x40#64) st.2.2.1 st.2.2.2)
        (Inv := fun st => st.2.2.2.v6 = 0x03020302030203020100010001000100#128 ∧ st.2.2.2.v17 = dup8x16 0x0d01#16)
        (MidInv := fun st => st.2.2.2.v0 = dup8x16 0xf301#16 ∧
          st.2.2.2.v6 = 0x03020302030203020100010001000100#128 ∧ st.2.2.2.v17 = dup8x16 0x0d01#16)
        (Post := fun st => st.2.2.2.v0 = dup8x16 0xf301#16 ∧ st.2.2.2.v17 = dup8x16 0x0d01#16)
        (st0 := (rb.x2, rb.pstate, rb.fpsr, rb.simd)) ⟨hv6, hv17⟩
        (fun b hb ⟨x2v, pst0, fp0, sr0⟩ R'' hI hCont =>
          step_stage4E_body rb u hb hout16 hz_bnd hout_bnd hI.1 hI.2 fun x2' fp1 sr1 hv0' hv6' hv17' =>
            hCont (x2', pst0, fp1, sr1) ⟨hv0', hv6'.trans hI.1, hv17'.trans hI.2⟩)
        (fun b hlt ⟨x2', _, fp1, sr1⟩ R'' hM hCont => by
          dsimp only [eRegs]; sym_branch hbr
          · exact hCont (x2', subPState (BitVec.ofNat 64 (4 * b) + 4#64) 0x40#64, fp1, sr1) ⟨hM.2.1, hM.2.2⟩
          · rw [bne_0x40_true_of_lt hlt] at hbr; cases hbr)
        (fun ⟨x2', _, fp1, sr1⟩ R'' hM hCont => by
          dsimp only [eRegs]; sym_branch _hbr
          exact hCont (x2', subPState 0x40#64 0x40#64, fp1, sr1) ⟨hM.1, hM.2.2⟩)
        (fun ⟨x2', pst', fp', sr'⟩ hP => hDone _ ⟨x2', pst', fp', sr', rfl, hP.1, hP.2⟩))
    (hS2S := fun pl2 rb1 R' hP1 hDone => by
      rcases hP1 with ⟨x2', pst', fp', sr', rfl, hv0', hv17'⟩
      rcases sr' with ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
        v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩
      dsimp only [subStage2SetupE, cbdCstNtt, eRegs] at *; rw [BitVec.add_zero]
      fast_raw_steps to 0x00c
      have hx80 : rb.x8 = (outPtr + 0#64) + 16#64 := by rw [hx8, BitVec.add_zero]
      apply bind_regs; intro rb2 hrb2
      have hc := hDone rb2 ⟨x2', pst', fp', rb2.simd,
        by rw [hrb2]; dsimp only [eRegs]; rw [← hx80],
        by rw [hrb2]; exact hv0', by rw [hrb2], by rw [hrb2]; exact hv17'⟩
      exact Reaches.mono_pre (by sep_perm) hc)
    (hS2 := fun pl3 rb2 R' hP2 hDone => by
      rcases hP2 with ⟨x2', pst', fp', sr', rfl, hv0', hv6', hv17'⟩
      refine Reaches.mono_pre (by dsimp only [Nat.mul_zero]; sep_perm)
        (step_poly16_loop (St := BitVec 64 × PState × BitVec 32 × SimdRegs)
          (RegsOf := fun b st => eRegs rb sp (pl.atomAddr zetaAtom.id) st.1 (BitVec.ofNat 64 (8 * b))
            ((outPtr + BitVec.ofNat 64 (32 * b)) + 16#64) st.2.1 st.2.2.1 st.2.2.2)
          (MidRegsOf := fun b st => eRegs rb sp (pl.atomAddr zetaAtom.id) st.1 (BitVec.ofNat 64 (8 * (b + 1)))
            ((outPtr + BitVec.ofNat 64 (32 * (b + 1))) + 16#64)
            (subPState (BitVec.ofNat 64 (8 * b) + 8#64) 0x80#64) st.2.2.1 st.2.2.2)
          (Inv := fun st => st.2.2.2.v0 = dup8x16 0xf301#16 ∧
            st.2.2.2.v6 = 0x07060706030203020504050401000100#128 ∧ st.2.2.2.v17 = dup8x16 0x0d01#16)
          (MidInv := fun st => st.2.2.2.v0 = dup8x16 0xf301#16 ∧
            st.2.2.2.v6 = 0x07060706030203020504050401000100#128 ∧ st.2.2.2.v17 = dup8x16 0x0d01#16)
          (Post := fun _ => True)
          (st0 := (x2', pst', fp', sr')) ⟨hv0', hv6', hv17'⟩
          (fun b hb ⟨x2v, pst0, fp0, sr0⟩ R'' hI hCont =>
            step_stage2E_body rb (vecStage4 u) hb hout16 hz_bnd hout_bnd hI.1 hI.2.1 hI.2.2 fun x2'' fp1 sr1 h0 h6 h17 =>
              hCont (x2'', pst0, fp1, sr1) ⟨h0.trans hI.1, h6.trans hI.2.1, h17.trans hI.2.2⟩)
          (fun b hlt ⟨x2'', _, fp1, sr1⟩ R'' hM hCont => by
            dsimp only [eRegs]; sym_branch hbr
            · exact hCont (x2'', subPState (BitVec.ofNat 64 (8 * b) + 8#64) 0x80#64, fp1, sr1) hM
            · rw [bne_0x80_true_of_lt hlt] at hbr; cases hbr)
          (fun ⟨x2'', _, fp1, sr1⟩ R'' _ hCont => by
            dsimp only [eRegs]; sym_branch _hbr; exact hCont (x2'', subPState 0x80#64 0x80#64, fp1, sr1) trivial)
          (fun ⟨x2'', pst2, fp2, sr2⟩ _ => hDone _ ⟨x2'', pst2, fp2, sr2, rfl⟩)))
    (hBar := fun pl4 rb3 R' hP3 hDone => by
      rcases hP3 with ⟨x2', pst2, fp2, sr2, rfl⟩
      rcases sr2 with ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
        v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩
      dsimp only [subBarrettE, eRegs, outPoly32Slots]; rw [hx17, BitVec.add_zero]
      fast_raw_steps to 0x020
      ntt768_chunk_steps (chunk := 1, maxChunks := 1, latch := false) to 0x024
      fast_raw_steps to 0x29c
      apply bind_regs; intro rb4 hrb4
      have hrbEnd : rb4 =
          { rb with
            x1 := rb.x1 + 128#64, x2 := x2', x8 := rb.x8 + 512#64,
            x9 := 0x80#64, x17 := rb.x0, x18 := (outPtr + 512#64) + 16#64,
            pstate := subPState rb.x0 3#64, fpsr := rb4.fpsr, simd := rb4.simd } := by
        rcases hinv with ⟨hsp, hx29, hx3, hx4, hx5, hx6, hx7, hx10, hx11, hx12, hx13, hx14, hx15,
          hx16, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28, hx30⟩
        rw [hrb4]; cases rb; dsimp only [eRegs] at *; simp_all; try rfl
      rw [hrbEnd]; have hc := hDone _ ⟨x2', rb4.fpsr, rb4.simd, rfl⟩
      dsimp only [subBarrettE, outPoly32Slots, vecBarrett] at hc
      exact Reaches.mono_pre (by simp only [simdBarrett_mla_eq]; sep_cancel) hc)
    (hDone := fun rb4 hP4 => by
      rcases hP4 with ⟨x2', fp', sr', rfl⟩
      exact hcont x2' ((outPtr + 512#64) + 16#64) fp' sr')

end LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNtt42B
