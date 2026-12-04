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
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNttPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNtt8hBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdPerm
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdShifts
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNttStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNttStep
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps

/-!
# `sHat` Binomial NTT Layer 7 & Stages `8h` Stepper (`FromSeedNtt8h`)

4-chunk `subAtom` stepper for `sHat` (`+0x3dd0 .. +0x4a60`) autovectorized binomial NTT Layer 7 +
Stages `8h` (`vCnt = 8, 4, 2, 1`) in `generate_keypair_compressed` (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 400000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNtt8h

open Arm64 (leBytes64 leBytes128)
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp MachineRegs SimdRegs Reaches ptsTo regsOwn)
open Carbon.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs (
  generateKeypairAtom vecSlotsFrom
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase (
  generateKeypairAtom_len bind_regs
  reaches_enter_named_subAtom reaches_exit_named_subAtom
  poly32Bytes
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedPolyBase (vecStage8h vecBinomAfter8)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedCbdBase (cbdCstNtt vecSlots32_sp_eq_poly32)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNttPure (
  add_montMul_comm
  mont_02 mont_03 mont_04 mont_05 mont_06 mont_07 mont_08 mont_09 mont_10 mont_11
  mont_12 mont_13 mont_14 mont_15 mont_16 mont_17 mont_18 mont_19 mont_20 mont_21
  mont_22 mont_23 mont_24 mont_25 mont_26 mont_27 mont_28 mont_29 mont_30 mont_31
  nttS1 nttS2 nttS3 nttS4
  s1_f00 s1_f01 s1_f02 s1_f03 s1_f04 s1_f05 s1_f06 s1_f07
  s1_f08 s1_f09 s1_f10 s1_f11 s1_f12 s1_f13 s1_f14 s1_f15
  s1_f16 s1_f17 s1_f18 s1_f19 s1_f20 s1_f21 s1_f22 s1_f23
  s1_f24 s1_f25 s1_f26 s1_f27 s1_f28 s1_f29 s1_f30 s1_f31
  s2_f00 s2_f01 s2_f02 s2_f03 s2_f04 s2_f05 s2_f06 s2_f07
  s2_f08 s2_f09 s2_f10 s2_f11 s2_f12 s2_f13 s2_f14 s2_f15
  s2_f16 s2_f17 s2_f18 s2_f19 s2_f20 s2_f21 s2_f22 s2_f23
  s2_f24 s2_f25 s2_f26 s2_f27 s2_f28 s2_f29 s2_f30 s2_f31
  s3_f00 s3_f01 s3_f02 s3_f03 s3_f04 s3_f05 s3_f06 s3_f07
  s3_f08 s3_f09 s3_f10 s3_f11 s3_f12 s3_f13 s3_f14 s3_f15
  s3_f16 s3_f17 s3_f18 s3_f19 s3_f20 s3_f21 s3_f22 s3_f23
  s3_f24 s3_f25 s3_f26 s3_f27 s3_f28 s3_f29 s3_f30 s3_f31
  s4_f00 s4_f01 s4_f02 s4_f03 s4_f04 s4_f05 s4_f06 s4_f07
  s4_f08 s4_f09 s4_f10 s4_f11 s4_f12 s4_f13 s4_f14 s4_f15
  s4_f16 s4_f17 s4_f18 s4_f19 s4_f20 s4_f21 s4_f22 s4_f23
  s4_f24 s4_f25 s4_f26 s4_f27 s4_f28 s4_f29 s4_f30 s4_f31
  s5_f00 s5_f01 s5_f02 s5_f03 s5_f04 s5_f05 s5_f06 s5_f07
  s5_f08 s5_f09 s5_f10 s5_f11 s5_f12 s5_f13 s5_f14 s5_f15
  s5_f16 s5_f17 s5_f18 s5_f19 s5_f20 s5_f21 s5_f22 s5_f23
  s5_f24 s5_f25 s5_f26 s5_f27 s5_f28 s5_f29 s5_f30 s5_f31
  cut4334Simd
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNtt8hBase (
  SLoopInv NttSc15 nttScratch15 nttUnused8 initSc15 packSc15
  vecSlots23_split_ntt15 vecSlots23_unsplit_ntt15
  cut1aSimd cut1aSc15 cut1bSc15 cut2aSimdS cut2aSc15 cut2aOut
  fm00 fm01 fm02 fm03 fm04 fm05 fm06 fm07 fm08 fm09 fm10 fm11 fm12 fm13 fm14 fm15
  fm16 fm17 fm18 fm19 fm20 fm21 fm22 fm23 fm24 fm25 fm26 fm27 fm28 fm29 fm30 fm31
  rzr09
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (subAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step (ntt768ChunkStepsTac)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNttStep (
  outPoly32Slots outPoly32Slots_eq_poly32 fromseedNttStepsTac
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16)

def subNtt8hS1a : CodeAtom :=
  subAtom 99211
    (slice_atom_bytes%
      rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom
      0x3dd0 0x26c)

def subNtt8hS1b : CodeAtom :=
  subAtom 99212
    (slice_atom_bytes%
      rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom
      0x403c 0x2f8)

def subNtt8hS2a : CodeAtom :=
  subAtom 99213
    (slice_atom_bytes%
      rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom
      0x4334 0x39c)

def subNtt8hS2b : CodeAtom :=
  subAtom 99214
    (slice_atom_bytes%
      rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom
      0x46d0 0x390)

private theorem outPoly32Slots_cut2aOut (base : BitVec 64) (out0 s4 : Fin 32 → BitVec 128) :
    outPoly32Slots base (cut2aOut out0 s4) =
      (ptsTo (base + 0x000#64) .full (leBytes128 (s4 0)) ∗
       ptsTo (base + 0x010#64) .full (leBytes128 (s4 1)) ∗
       ptsTo (base + 0x020#64) .full (leBytes128 (s4 2)) ∗
       ptsTo (base + 0x030#64) .full (leBytes128 (s4 3)) ∗
       ptsTo (base + 0x040#64) .full (leBytes128 (s4 4)) ∗
       ptsTo (base + 0x050#64) .full (leBytes128 (s4 5)) ∗
       ptsTo (base + 0x060#64) .full (leBytes128 (s4 6)) ∗
       ptsTo (base + 0x070#64) .full (leBytes128 (s4 7)) ∗
       ptsTo (base + 0x080#64) .full (leBytes128 (s4 8)) ∗
       ptsTo (base + 0x090#64) .full (leBytes128 (s4 9)) ∗
       ptsTo (base + 0x0a0#64) .full (leBytes128 (s4 10)) ∗
       ptsTo (base + 0x0b0#64) .full (leBytes128 (s4 11)) ∗
       ptsTo (base + 0x0c0#64) .full (leBytes128 (s4 12)) ∗
       ptsTo (base + 0x0d0#64) .full (leBytes128 (s4 13)) ∗
       ptsTo (base + 0x0e0#64) .full (leBytes128 (s4 14)) ∗
       ptsTo (base + 0x0f0#64) .full (leBytes128 (s4 15)) ∗
       ptsTo (base + 0x100#64) .full (leBytes128 (s4 16)) ∗
       ptsTo (base + 0x110#64) .full (leBytes128 (s4 17)) ∗
       ptsTo (base + 0x120#64) .full (leBytes128 (s4 18)) ∗
       ptsTo (base + 0x130#64) .full (leBytes128 (s4 19)) ∗
       ptsTo (base + 0x140#64) .full (leBytes128 (s4 20)) ∗
       ptsTo (base + 0x150#64) .full (leBytes128 (s4 21)) ∗
       ptsTo (base + 0x160#64) .full (leBytes128 (s4 22)) ∗
       ptsTo (base + 0x170#64) .full (leBytes128 (s4 23)) ∗
       ptsTo (base + 0x180#64) .full (leBytes128 (out0 24)) ∗
       ptsTo (base + 0x190#64) .full (leBytes128 (out0 25)) ∗
       ptsTo (base + 0x1a0#64) .full (leBytes128 (out0 26)) ∗
       ptsTo (base + 0x1b0#64) .full (leBytes128 (out0 27)) ∗
       ptsTo (base + 0x1c0#64) .full (leBytes128 (out0 28)) ∗
       ptsTo (base + 0x1d0#64) .full (leBytes128 (out0 29)) ∗
       ptsTo (base + 0x1e0#64) .full (leBytes128 (out0 30)) ∗
       ptsTo (base + 0x1f0#64) .full (leBytes128 (out0 31))) := rfl

/-- Chunk 1a (`+0x3dd0 .. +0x403c`, `155` instrs): Layer 7 + first half of Stage 8h (`vCnt = 8`). -/
theorem step_ntt8hS_1a {onExit : ProcessOutcome → Prop} {pl' : LinkPlacement}
    (rb : MachineRegs) {sp : BitVec 64} {v : Fin 32 → BitVec 128} {sc : NttSc15}
    {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hsp16 : sp.toNat % 16 = 0)
    (hrb_sp : rb.sp = sp)
    (hcont : ∀ fp1 : BitVec 32,
      Reaches onExit (pl'.atomAddr subNtt8hS1a.id + 0x26c#64)
        (CodeAtomLoaded subNtt8hS1a pl' ∗
         regsOwn { rb with x3 := 0#64, x9 := 0x0313#64, fpsr := fp1,
                           simd := cut1aSimd (nttS1 v) (nttS2 v) } ∗
         vecSlotsFrom sp .full v 0x4410 0 32 ∗
         nttScratch15 sp (cut1aSc15 sc (nttS1 v) (nttS2 v)) ∗ Frame) post) :
    Reaches onExit (pl'.atomAddr subNtt8hS1a.id + 0#64)
      (CodeAtomLoaded subNtt8hS1a pl' ∗ regsOwn rb ∗
       vecSlotsFrom sp .full v 0x4410 0 32 ∗
       nttScratch15 sp sc ∗ Frame) post := by
  let sr := rb.simd
  have hrb : rb =
      ⟨rb.x0, rb.x1, rb.x2, rb.x3, rb.x4, rb.x5, rb.x6, rb.x7,
       rb.x8, rb.x9, rb.x10, rb.x11, rb.x12, rb.x13, rb.x14, rb.x15,
       rb.x16, rb.x17, rb.x18, rb.x19, rb.x20, rb.x21, rb.x22, rb.x23,
       rb.x24, rb.x25, rb.x26, rb.x27, rb.x28, rb.x29, rb.x30, sp,
       rb.pstate, rb.fpsr,
       ⟨sr.v0, sr.v1, sr.v2, sr.v3, sr.v4, sr.v5, sr.v6, sr.v7,
        sr.v8, sr.v9, sr.v10, sr.v11, sr.v12, sr.v13, sr.v14, sr.v15,
        sr.v16, sr.v17, sr.v18, sr.v19, sr.v20, sr.v21, sr.v22, sr.v23,
        sr.v24, sr.v25, sr.v26, sr.v27, sr.v28, sr.v29, sr.v30, sr.v31⟩⟩ := by
    cases rb; dsimp only [sr] at hrb_sp ⊢; rw [hrb_sp]
  rw [hrb]
  simp only [vecSlotsFrom, Nat.reduceAdd,
    fm00, fm01, fm02, fm03, fm04, fm05, fm06, fm07, fm08, fm09, fm10, fm11, fm12, fm13, fm14, fm15,
    fm16, fm17, fm18, fm19, fm20, fm21, fm22, fm23, fm24, fm25, fm26, fm27, fm28, fm29, fm30, fm31]
  unfold nttScratch15
  ntt768_chunk_steps to 0x26c
  apply bind_regs; intro rb1 hrb1
  have hregs : rb1 = { rb with x3 := 0#64, x9 := 0x0313#64, fpsr := rb1.fpsr,
                               simd := cut1aSimd (nttS1 v) (nttS2 v) } := by
    rw [hrb1]
    cases rb
    dsimp only [cut1aSimd, nttS1, nttS2] at hrb_sp ⊢
    rw [hrb_sp]
    simp +zetaDelta only [
      ↓rzr09, BitVec.zeroExtend_eq_setWidth, BitVec.reduceSetWidth,
      mont_02, add_montMul_comm,
      s1_f00, s1_f01, s1_f02, s1_f03, s1_f04, s1_f05, s1_f08, s1_f09,
      s1_f10, s1_f11, s1_f12, s1_f13, s1_f14, s1_f15, s1_f24, s1_f25,
      s1_f26, s1_f27, s1_f28, s1_f29, s1_f30, s1_f31,
      s2_f00, s2_f01, s2_f02, s2_f03, s2_f09, s2_f11]
  rw [hregs]
  have hc := hcont rb1.fpsr
  dsimp only [nttScratch15, cut1aSc15, nttS1, nttS2] at hc
  simp only [vecSlotsFrom, Nat.reduceAdd,
    fm00, fm01, fm02, fm03, fm04, fm05, fm06, fm07, fm08, fm09, fm10, fm11, fm12, fm13, fm14, fm15,
    fm16, fm17, fm18, fm19, fm20, fm21, fm22, fm23, fm24, fm25, fm26, fm27, fm28, fm29, fm30, fm31] at hc
  refine Reaches.mono_pre ?_ hc
  simp +zetaDelta only [
    ↓rzr09, BitVec.zeroExtend_eq_setWidth, BitVec.reduceSetWidth,
    mont_02, add_montMul_comm,
    s1_f00, s1_f01, s1_f02, s1_f06, s1_f07, s1_f08, s1_f09, s1_f10,
    s1_f16, s1_f17, s1_f18, s1_f19, s1_f20, s1_f21, s1_f22, s1_f23,
    s2_f02, s2_f08, s2_f09, s2_f10]
  sep_cancel

/-- Chunk 1b (`+0x403c .. +0x4334`, `190` instrs): second half of Stage 8h (`vCnt = 8`) + first half
of Stage 8h (`vCnt = 4`). -/
theorem step_ntt8hS_1b {onExit : ProcessOutcome → Prop} {pl' : LinkPlacement}
    (rb : MachineRegs) {sp : BitVec 64} {s1 s2 : Fin 32 → BitVec 128} {sc : NttSc15}
    {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hsp16 : sp.toNat % 16 = 0)
    (hrb_sp : rb.sp = sp)
    (hrb_x9 : rb.x9 = 0x0313#64)
    (hs2 : vecStage8h 8 2 s1 = s2)
    (hsimd : rb.simd = cut1aSimd s1 s2)
    (hcont : ∀ fp1 : BitVec 32,
      Reaches onExit (pl'.atomAddr subNtt8hS1b.id + 0x2f8#64)
        (CodeAtomLoaded subNtt8hS1b pl' ∗
         regsOwn { rb with x9 := 0xae55#64, fpsr := fp1,
                           simd := cut4334Simd s2 (vecStage8h 4 4 s2) } ∗
         nttScratch15 sp (cut1bSc15 s1 s2 (vecStage8h 4 4 s2)) ∗ Frame) post) :
    Reaches onExit (pl'.atomAddr subNtt8hS1b.id + 0#64)
      (CodeAtomLoaded subNtt8hS1b pl' ∗ regsOwn rb ∗
       nttScratch15 sp (cut1aSc15 sc s1 s2) ∗ Frame) post := by
  have hrb : rb =
      ⟨rb.x0, rb.x1, rb.x2, rb.x3, rb.x4, rb.x5, rb.x6, rb.x7,
       rb.x8, 0x0313#64, rb.x10, rb.x11, rb.x12, rb.x13, rb.x14, rb.x15,
       rb.x16, rb.x17, rb.x18, rb.x19, rb.x20, rb.x21, rb.x22, rb.x23,
       rb.x24, rb.x25, rb.x26, rb.x27, rb.x28, rb.x29, rb.x30, sp,
       rb.pstate, rb.fpsr, cut1aSimd s1 s2⟩ := by
    cases rb; dsimp only at hrb_sp hrb_x9 hsimd ⊢; rw [hrb_sp, hrb_x9, hsimd]
  rw [hrb]
  dsimp only [cut1aSimd, nttScratch15, cut1aSc15]
  fromseed_ntt_steps to 0x2f8
  apply bind_regs; intro rb1 hrb1
  have hregs : rb1 = { rb with x9 := 0xae55#64, fpsr := rb1.fpsr,
                               simd := cut4334Simd s2 (vecStage8h 4 4 s2) } := by
    rw [hrb1]
    cases rb
    dsimp only [cut4334Simd] at hrb_sp ⊢
    rw [hrb_sp]
    simp only [
      mont_02, mont_03, mont_04, mont_05, add_montMul_comm,
      s2_f04, s2_f05, s2_f06, s2_f07, s2_f12, s2_f13, s2_f14, s2_f15,
      s2_f16, s2_f17, s2_f19, s2_f20, s2_f21, s2_f22, s2_f23, s2_f28, s2_f29,
      hs2,
      s3_f00, s3_f01, s3_f02, s3_f03, s3_f04, s3_f05, s3_f06, s3_f07,
      s3_f08, s3_f09, s3_f13]
  rw [hregs]
  have hc := hcont rb1.fpsr
  dsimp only [nttScratch15, cut1bSc15] at hc
  refine Reaches.mono_pre ?_ hc
  simp only [
    mont_02, mont_03, mont_05, add_montMul_comm,
    s2_f12, s2_f18, s2_f24, s2_f25, s2_f26, s2_f27, s2_f30, s2_f31,
    hs2,
    s3_f12]
  sep_cancel

/-- Chunk 2a (`+0x4334 .. +0x46d0`, `231` instrs): second half of Stage 8h (`vCnt = 4`) + first `24`
outputs of Stage 8h (`vCnt = 2`). -/
theorem step_ntt8hS_2a {onExit : ProcessOutcome → Prop} {pl' : LinkPlacement}
    (rb : MachineRegs) {sp zetaAddr outPtr : BitVec 64}
    {s1 s2 s3 out0 : Fin 32 → BitVec 128} {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hsp16 : sp.toNat % 16 = 0)
    (hinv : SLoopInv sp zetaAddr rb)
    (hs3 : vecStage8h 4 4 s2 = s3)
    (hsimd : rb.simd = cut4334Simd s2 s3)
    (hout : (sp + 0x2110#64) + (rb.x1 <<< 9) = outPtr)
    (hcont : ∀ fp1 : BitVec 32,
      Reaches onExit (pl'.atomAddr subNtt8hS2a.id + 0x39c#64)
        (CodeAtomLoaded subNtt8hS2a pl' ∗
         regsOwn { rb with x1 := outPtr, x9 := 0xe93d#64, fpsr := fp1,
                           simd := cut2aSimdS s2 s3 (vecStage8h 2 8 s3) } ∗
         ptsTo (sp + 0x00a8#64) .full (leBytes64 (sp + 0x2110#64)) ∗
         nttScratch15 sp (cut2aSc15 s2 s3) ∗
         ptsTo outPtr .full (poly32Bytes (cut2aOut out0 (vecStage8h 2 8 s3))) ∗ Frame) post) :
    Reaches onExit (pl'.atomAddr subNtt8hS2a.id + 0#64)
      (CodeAtomLoaded subNtt8hS2a pl' ∗ regsOwn rb ∗
       ptsTo (sp + 0x00a8#64) .full (leBytes64 (sp + 0x2110#64)) ∗
       nttScratch15 sp (cut1bSc15 s1 s2 s3) ∗
       ptsTo outPtr .full (poly32Bytes out0) ∗ Frame) post := by
  rcases hinv with ⟨hsp, hx29, hx0, hx6, hx7, hx10, hx11, hx12, hx13, hx14, hx15,
    hx16, hx17, hx18, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx27, hx28, hx30⟩
  have hrb : rb =
      ⟨0x4ebf#64, rb.x1, rb.x2, rb.x3, rb.x4, rb.x5, 0x53be#64, 0x997e#64,
       rb.x8, rb.x9, 0xf9fa#64, 0x47fa#64, 0x019b#64, 0x229b#64, 0x6833#64, 0xf9dd#64,
       0xc0dd#64, 0xf301#64, zetaAddr + 0x80#64, sp + 0x4410#64, 0xfd57#64, 0x9257#64,
       zetaAddr, 0x03f9#64, 0x5ef9#64, 0x02dc#64, rb.x26, 0xd6dc#64,
       0x0260#64, sp + 0x7550#64, 0x2260#64, sp,
       rb.pstate, rb.fpsr, cut4334Simd s2 s3⟩ := by
    cases rb; simp_all
  rw [hrb]
  dsimp only [cut4334Simd, nttScratch15, cut1bSc15]
  ntt768_chunk_steps to 0x01c
  apply bind_regs; intro rbM hrbM
  have hrbM' : rbM =
      ⟨0x4ebf#64, outPtr, rb.x2, rb.x3, rb.x4, rb.x5, 0x53be#64, 0x997e#64,
       rb.x8, 0x6c6e#64, 0xf9fa#64, 0x47fa#64, 0x019b#64, 0x229b#64, 0x6833#64, 0xf9dd#64,
       0xc0dd#64, 0xf301#64, zetaAddr + 0x80#64, sp + 0x4410#64, 0xfd57#64, 0x9257#64,
       zetaAddr, 0x03f9#64, 0x5ef9#64, 0x02dc#64, rb.x26, 0xd6dc#64,
       0x0260#64, sp + 0x7550#64, 0x2260#64, sp,
       rb.pstate, rbM.fpsr,
       ⟨rbM.simd.v0, rbM.simd.v1, rbM.simd.v2, rbM.simd.v3, rbM.simd.v4, rbM.simd.v5,
        rbM.simd.v6, rbM.simd.v7, rbM.simd.v8, rbM.simd.v9, rbM.simd.v10, rbM.simd.v11,
        rbM.simd.v12, rbM.simd.v13, rbM.simd.v14, rbM.simd.v15, rbM.simd.v16, rbM.simd.v17,
        rbM.simd.v18, rbM.simd.v19, rbM.simd.v20, rbM.simd.v21, rbM.simd.v22, rbM.simd.v23,
        rbM.simd.v24, rbM.simd.v25, rbM.simd.v26, rbM.simd.v27, rbM.simd.v28, rbM.simd.v29,
        rbM.simd.v30, rbM.simd.v31⟩⟩ := by
    rw [hrbM]
    dsimp only
    simp +zetaDelta only [BitVec.zeroExtend_eq_setWidth, BitVec.reduceSetWidth]
    rw [hout]
  rw [hrbM']
  rw [hrbM]
  dsimp only
  rw [← outPoly32Slots_eq_poly32 outPtr out0]
  unfold outPoly32Slots
  fromseed_ntt_steps to 0x39c
  apply bind_regs; intro rb1 hrb1
  have hregs : rb1 =
      { rb with x1 := outPtr, x9 := 0xe93d#64, fpsr := rb1.fpsr,
                simd := cut2aSimdS s2 s3 (vecStage8h 2 8 s3) } := by
    rw [hrb1]
    cases rb
    dsimp only [cut2aSimdS] at *
    rw [hsp, hx29, hx0, hx6, hx7, hx10, hx11, hx12, hx13, hx14, hx15,
        hx16, hx17, hx18, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx27, hx28, hx30]
    simp +zetaDelta only [
      mont_06, mont_07, mont_08, mont_09, mont_11, mont_12, mont_13, mont_14,
      add_montMul_comm,
      s3_f14, s3_f17, s3_f19, s3_f20, s3_f21, s3_f22, s3_f23, s3_f24,
      s3_f26, s3_f27, s3_f28, s3_f29, s3_f30, s3_f31,
      hs3,
      s4_f01, s4_f04, s4_f14, s4_f17, s4_f22, s4_f23, s4_f24]
  rw [hregs]
  have hc := hcont rb1.fpsr
  rw [← outPoly32Slots_eq_poly32 outPtr (cut2aOut out0 (vecStage8h 2 8 s3)),
      outPoly32Slots_cut2aOut] at hc
  dsimp only [nttScratch15, cut2aSc15] at hc
  refine Reaches.mono_pre ?_ hc
  simp +zetaDelta only [
    mont_06, mont_08, mont_09, mont_10, mont_11, mont_12, mont_13,
    add_montMul_comm,
    s3_f10, s3_f11, s3_f14, s3_f15, s3_f16, s3_f17, s3_f18, s3_f19,
    s3_f20, s3_f21, s3_f22, s3_f23,
    hs3,
    s4_f00, s4_f01, s4_f02, s4_f03, s4_f04, s4_f05, s4_f06, s4_f07,
    s4_f08, s4_f09, s4_f10, s4_f11, s4_f12, s4_f13, s4_f14, s4_f15,
    s4_f16, s4_f17, s4_f18, s4_f19, s4_f20, s4_f21, s4_f22, s4_f23]
  sep_cancel

/-- Chunk 2b (`+0x46d0 .. +0x4a60`, `228` instrs): remaining Stage 8h (`vCnt = 2`) + full Stage 8h
(`vCnt = 1`), producing `poly32Bytes (vecStage8h 1 16 s4)`. -/
theorem step_ntt8hS_2b {onExit : ProcessOutcome → Prop} {pl' : LinkPlacement}
    (rb : MachineRegs) {sp zetaAddr outPtr : BitVec 64}
    {s2 s3 s4 out0 : Fin 32 → BitVec 128} {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hsp16 : sp.toNat % 16 = 0)
    (hinv : SLoopInv sp zetaAddr rb)
    (hrb_x1 : rb.x1 = outPtr)
    (hrb_x9 : rb.x9 = 0xe93d#64)
    (hs3 : vecStage8h 4 4 s2 = s3)
    (hs4 : vecStage8h 2 8 s3 = s4)
    (hsimd : rb.simd = cut2aSimdS s2 s3 s4)
    (hcont : ∀ (fp1 : BitVec 32) (simdEnd : SimdRegs),
      simdEnd.v6 = 0x03020302030203020100010001000100#128 →
      simdEnd.v17 = dup8x16 0x0d01#16 →
      Reaches onExit (pl'.atomAddr subNtt8hS2b.id + 0x390#64)
        (CodeAtomLoaded subNtt8hS2b pl' ∗
         regsOwn { rb with x9 := rb.x8, fpsr := fp1, simd := simdEnd } ∗
         cbdCstNtt sp ∗
         ptsTo outPtr .full (poly32Bytes (vecStage8h 1 16 s4)) ∗ Frame) post) :
    Reaches onExit (pl'.atomAddr subNtt8hS2b.id + 0#64)
      (CodeAtomLoaded subNtt8hS2b pl' ∗ regsOwn rb ∗
       cbdCstNtt sp ∗
       ptsTo outPtr .full (poly32Bytes (cut2aOut out0 s4)) ∗ Frame) post := by
  rcases hinv with ⟨hsp, hx29, hx0, hx6, hx7, hx10, hx11, hx12, hx13, hx14, hx15,
    hx16, hx17, hx18, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx27, hx28, hx30⟩
  have hrb : rb =
      ⟨0x4ebf#64, outPtr, rb.x2, rb.x3, rb.x4, rb.x5, 0x53be#64, 0x997e#64,
       rb.x8, 0xe93d#64, 0xf9fa#64, 0x47fa#64, 0x019b#64, 0x229b#64, 0x6833#64, 0xf9dd#64,
       0xc0dd#64, 0xf301#64, zetaAddr + 0x80#64, sp + 0x4410#64, 0xfd57#64, 0x9257#64,
       zetaAddr, 0x03f9#64, 0x5ef9#64, 0x02dc#64, rb.x26, 0xd6dc#64,
       0x0260#64, sp + 0x7550#64, 0x2260#64, sp,
       rb.pstate, rb.fpsr, cut2aSimdS s2 s3 s4⟩ := by
    cases rb; simp_all
  rw [hrb]
  rw [← outPoly32Slots_eq_poly32 outPtr (cut2aOut out0 s4), outPoly32Slots_cut2aOut]
  unfold cbdCstNtt
  dsimp only [cut2aSimdS]
  fromseed_ntt_steps to 0x390
  apply bind_regs; intro rb1 hrb1
  have hregs : rb1 = { rb with x9 := rb.x8, fpsr := rb1.fpsr, simd := rb1.simd } := by
    rw [hrb1]
    cases rb
    dsimp only at *
    rw [hsp, hx29, hx0, hx6, hx7, hx10, hx11, hx12, hx13, hx14, hx15,
        hx16, hx17, hx18, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx27, hx28, hx30, hrb_x1]
  have hv6 : rb1.simd.v6 = 0x03020302030203020100010001000100#128 := by rw [hrb1]
  have hv17 : rb1.simd.v17 = dup8x16 0x0d01#16 := by rw [hrb1]
  rw [hregs]
  have hc := hcont rb1.fpsr rb1.simd hv6 hv17
  rw [← outPoly32Slots_eq_poly32 outPtr (vecStage8h 1 16 s4)] at hc
  unfold cbdCstNtt outPoly32Slots at hc
  refine Reaches.mono_pre ?_ hc
  simp only [
    mont_14, mont_15, mont_16, mont_17, mont_18, mont_19, mont_20, mont_21,
    mont_22, mont_23, mont_24, mont_25, mont_26, mont_27, mont_28, mont_29,
    mont_30, mont_31, add_montMul_comm,
    s3_f25, hs3,
    s4_f25, s4_f26, s4_f27, s4_f28, s4_f29, s4_f30, s4_f31, hs4,
    s5_f00, s5_f01, s5_f02, s5_f03, s5_f04, s5_f05, s5_f06, s5_f07,
    s5_f08, s5_f09, s5_f10, s5_f11, s5_f12, s5_f13, s5_f14, s5_f15,
    s5_f16, s5_f17, s5_f18, s5_f19, s5_f20, s5_f21, s5_f22, s5_f23,
    s5_f24, s5_f25, s5_f26, s5_f27, s5_f28, s5_f29, s5_f30, s5_f31]
  sep_cancel

/-- Combined `sHat` Layer 7 + Stages `8h` (`+0x3dd0 .. +0x4a60`). -/
theorem step_ntt8hS {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) {sp zetaAddr outPtr : BitVec 64}
    {v s23 out0 : Fin 32 → BitVec 128} {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hsp16 : sp.toNat % 16 = 0)
    (hinv : SLoopInv sp zetaAddr rb)
    (hout : (sp + 0x2110#64) + (rb.x1 <<< 9) = outPtr)
    (hcont : ∀ (s23' : Fin 32 → BitVec 128) (fpEnd : BitVec 32) (simdEnd : SimdRegs),
      simdEnd.v6 = 0x03020302030203020100010001000100#128 →
      simdEnd.v17 = dup8x16 0x0d01#16 →
      Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x4a60#64)
        (CodeAtomLoaded generateKeypairAtom pl ∗
         regsOwn { rb with x1 := outPtr, x3 := 0#64, x9 := rb.x8, fpsr := fpEnd, simd := simdEnd } ∗
         ptsTo (sp + 0x00a8#64) .full (leBytes64 (sp + 0x2110#64)) ∗
         cbdCstNtt sp ∗
         ptsTo (sp + 0x4410#64) .full (poly32Bytes v) ∗
         vecSlotsFrom sp .full s23' 0x600 0 23 ∗
         ptsTo outPtr .full (poly32Bytes (vecBinomAfter8 v)) ∗ Frame) post) :
    Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x3dd0#64)
      (CodeAtomLoaded generateKeypairAtom pl ∗ regsOwn rb ∗
       ptsTo (sp + 0x00a8#64) .full (leBytes64 (sp + 0x2110#64)) ∗
       cbdCstNtt sp ∗
       ptsTo (sp + 0x4410#64) .full (poly32Bytes v) ∗
       vecSlotsFrom sp .full s23 0x600 0 23 ∗
       ptsTo outPtr .full (poly32Bytes out0) ∗ Frame) post := by
  rw [← vecSlots32_sp_eq_poly32 sp 0x4410 v (by decide +kernel),
      vecSlots23_split_ntt15 sp s23]
  refine reaches_enter_named_subAtom (len := 0x26c) subNtt8hS1a rfl generateKeypairAtom_len
    (by decide +kernel) fun pl1 hlink1 => ?_
  rw [show (CodeAtomLoaded subNtt8hS1a pl1 ∗ regsOwn rb ∗ CodeAtomLoaded generateKeypairAtom pl ∗
        ptsTo (sp + 0x00a8#64) .full (leBytes64 (sp + 0x2110#64)) ∗ cbdCstNtt sp ∗
        vecSlotsFrom sp .full v 0x4410 0 32 ∗
        (nttScratch15 sp (initSc15 s23) ∗ nttUnused8 sp s23) ∗
        ptsTo outPtr .full (poly32Bytes out0) ∗ Frame) =
      (CodeAtomLoaded subNtt8hS1a pl1 ∗ regsOwn rb ∗
        vecSlotsFrom sp .full v 0x4410 0 32 ∗ nttScratch15 sp (initSc15 s23) ∗
        (CodeAtomLoaded generateKeypairAtom pl ∗
         ptsTo (sp + 0x00a8#64) .full (leBytes64 (sp + 0x2110#64)) ∗ cbdCstNtt sp ∗
         nttUnused8 sp s23 ∗ ptsTo outPtr .full (poly32Bytes out0) ∗ Frame)) by sep_perm]
  refine step_ntt8hS_1a rb hsp16 hinv.hsp fun fp1 => ?_
  refine reaches_exit_named_subAtom subNtt8hS1a rfl hlink1 (endOff := 0x403c) (by decide) ?_
  refine reaches_enter_named_subAtom (len := 0x2f8) subNtt8hS1b rfl generateKeypairAtom_len
    (by decide +kernel) fun pl2 hlink2 => ?_
  rw [show (CodeAtomLoaded subNtt8hS1b pl2 ∗
        regsOwn { rb with x3 := 0#64, x9 := 0x0313#64, fpsr := fp1,
                          simd := cut1aSimd (nttS1 v) (nttS2 v) } ∗
        CodeAtomLoaded generateKeypairAtom pl ∗
        (vecSlotsFrom sp .full v 0x4410 0 32 ∗
         nttScratch15 sp (cut1aSc15 (initSc15 s23) (nttS1 v) (nttS2 v)) ∗
         ptsTo (sp + 0x00a8#64) .full (leBytes64 (sp + 0x2110#64)) ∗ cbdCstNtt sp ∗
         nttUnused8 sp s23 ∗ ptsTo outPtr .full (poly32Bytes out0) ∗ Frame)) =
      (CodeAtomLoaded subNtt8hS1b pl2 ∗
        regsOwn { rb with x3 := 0#64, x9 := 0x0313#64, fpsr := fp1,
                          simd := cut1aSimd (nttS1 v) (nttS2 v) } ∗
        nttScratch15 sp (cut1aSc15 (initSc15 s23) (nttS1 v) (nttS2 v)) ∗
        (CodeAtomLoaded generateKeypairAtom pl ∗ vecSlotsFrom sp .full v 0x4410 0 32 ∗
         ptsTo (sp + 0x00a8#64) .full (leBytes64 (sp + 0x2110#64)) ∗ cbdCstNtt sp ∗
         nttUnused8 sp s23 ∗ ptsTo outPtr .full (poly32Bytes out0) ∗ Frame)) by sep_perm]
  refine step_ntt8hS_1b _ hsp16 hinv.hsp rfl rfl rfl fun fp2 => ?_
  refine reaches_exit_named_subAtom subNtt8hS1b rfl hlink2 (endOff := 0x4334) (by decide) ?_
  let rb2a : MachineRegs :=
    { rb with x3 := 0#64, x9 := 0xae55#64, fpsr := fp2, simd := cut4334Simd (nttS2 v) (nttS3 v) }
  change Reaches onExit _ (CodeAtomLoaded generateKeypairAtom pl ∗ regsOwn rb2a ∗ _) post
  have hinv2a : SLoopInv sp zetaAddr rb2a :=
    ⟨hinv.hsp, hinv.hx29, hinv.hx0, hinv.hx6, hinv.hx7, hinv.hx10, hinv.hx11, hinv.hx12,
     hinv.hx13, hinv.hx14, hinv.hx15, hinv.hx16, hinv.hx17, hinv.hx18, hinv.hx19, hinv.hx20,
     hinv.hx21, hinv.hx22, hinv.hx23, hinv.hx24, hinv.hx25, hinv.hx27, hinv.hx28, hinv.hx30⟩
  refine reaches_enter_named_subAtom (len := 0x39c) subNtt8hS2a rfl generateKeypairAtom_len
    (by decide +kernel) fun pl3 hlink3 => ?_
  refine Reaches.mono_pre ?_
    (step_ntt8hS_2a rb2a (s1 := nttS1 v) (s2 := nttS2 v) (s3 := nttS3 v) (out0 := out0)
      (Frame := CodeAtomLoaded generateKeypairAtom pl ∗ vecSlotsFrom sp .full v 0x4410 0 32 ∗
        cbdCstNtt sp ∗ nttUnused8 sp s23 ∗ Frame) hsp16 hinv2a rfl rfl hout fun fp3 => ?_)
  · dsimp only [nttS3]; sep_cancel
  refine reaches_exit_named_subAtom subNtt8hS2a rfl hlink3 (endOff := 0x46d0) (by decide) ?_
  let rb2b : MachineRegs :=
    { rb with x1 := outPtr, x3 := 0#64, x9 := 0xe93d#64, fpsr := fp3,
              simd := cut2aSimdS (nttS2 v) (nttS3 v) (nttS4 v) }
  change Reaches onExit _ (CodeAtomLoaded generateKeypairAtom pl ∗ regsOwn rb2b ∗ _) post
  have hinv2b : SLoopInv sp zetaAddr rb2b :=
    ⟨hinv.hsp, hinv.hx29, hinv.hx0, hinv.hx6, hinv.hx7, hinv.hx10, hinv.hx11, hinv.hx12,
     hinv.hx13, hinv.hx14, hinv.hx15, hinv.hx16, hinv.hx17, hinv.hx18, hinv.hx19, hinv.hx20,
     hinv.hx21, hinv.hx22, hinv.hx23, hinv.hx24, hinv.hx25, hinv.hx27, hinv.hx28, hinv.hx30⟩
  refine reaches_enter_named_subAtom (len := 0x390) subNtt8hS2b rfl generateKeypairAtom_len
    (by decide +kernel) fun pl4 hlink4 => ?_
  refine Reaches.mono_pre ?_
    (step_ntt8hS_2b rb2b (s2 := nttS2 v) (s3 := nttS3 v) (s4 := nttS4 v) (out0 := out0)
      (Frame := CodeAtomLoaded generateKeypairAtom pl ∗
        ptsTo (sp + 0x00a8#64) .full (leBytes64 (sp + 0x2110#64)) ∗
        vecSlotsFrom sp .full v 0x4410 0 32 ∗
        (nttScratch15 sp (cut2aSc15 (nttS2 v) (nttS3 v)) ∗ nttUnused8 sp s23) ∗ Frame)
      hsp16 hinv2b rfl rfl rfl rfl rfl fun fp4 simdEnd hv6 hv17 => ?_)
  · dsimp only [nttS4]; sep_cancel
  refine reaches_exit_named_subAtom subNtt8hS2b rfl hlink4 (endOff := 0x4a60) (by decide) ?_
  change Reaches onExit _
    (CodeAtomLoaded generateKeypairAtom pl ∗
     regsOwn { rb with x1 := outPtr, x3 := 0#64, x9 := rb.x8, fpsr := fp4, simd := simdEnd } ∗ _) post
  have hc := hcont (packSc15 s23 (cut2aSc15 (nttS2 v) (nttS3 v))) fp4 simdEnd hv6 hv17
  rw [← vecSlots32_sp_eq_poly32 sp 0x4410 v (by decide +kernel),
      ← vecSlots23_unsplit_ntt15 sp s23 (cut2aSc15 (nttS2 v) (nttS3 v))] at hc
  refine Reaches.mono_pre ?_ hc
  dsimp only [vecBinomAfter8, nttS1, nttS2, nttS3, nttS4]
  sep_cancel

end LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNtt8h
