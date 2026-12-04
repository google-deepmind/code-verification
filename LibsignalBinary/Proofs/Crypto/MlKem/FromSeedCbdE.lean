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
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedCbdPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedCbdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdPerm
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdShifts
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step

/-!
# `eHat` 3-Stage NEON `cbd2` Stepper (`FromSeedCbdE`)

3-stage `subAtom` stepper for `eHat` autovectorized NEON `cbd2` (`+0x500c .. +0x55e4`) in
`generate_keypair_compressed` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.FromSeedCbdE

open Arm64 (leBytes64 leBytes128 word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open Carbon (
  Dfrac SepProp Entails MachineRegs SimdRegs Reaches
  ptsTo regsOwn subPState
)
open Carbon.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs (
  generateKeypairAtom cbd2CstSlots vecSlotsFrom
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase (
  generateKeypairAtom_len bind_regs
  reaches_enter_named_subAtom reaches_exit_named_subAtom
  poly32Bytes
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedCbdPure (
  decodeSimd_q128_0 decodeSimd_q128_step decodeSimd_q128_single
  stageA1_reassemble_eq
  swarLo swarHi coeffRow stageB1_swar_eq stageB2_rows_eq
  transposeRow transposeRow_coeffRow_eq
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedCbdBase (
  stageC_transpose_eq
  cbdCstA cbdCstB cbdCst8b0 cbdCstC cbd2CstSlots_split
  Scratch19Vals cbdScratch19 packScratch23 vecSlots23_unpack vecSlots23_pack
  outHalf8 ptsTo_poly32_eq_two_outHalf8 vecSlots32_sp_eq_poly32 split128_two64
  StageBMid word128_q128_0 word128_q128_step word128_q128_single stageCScratch19
  cbdIterIdx outHalf8_iters_eq_poly32
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (subAtom simdTbl2_16b)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step (ntt768ChunkStepsTac)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdZip1_8h simdZip2_8h simdTrn1_8h
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd (neonCbd2Poly16)

def subCbd2E : CodeAtom :=
  subAtom 99202
    (slice_atom_bytes%
      rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom
      0x500c 0x5d8)

/-- Stage 0 (`+0x500c .. +0x509c`, sub-atom `0x000 .. 0x090`): zeroes `sp + 0x2730 .. 0x2930`. -/
theorem step_cbd2E_zero {onExit : ProcessOutcome → Prop} {pl' : LinkPlacement}
    (rb : MachineRegs) {sp : BitVec 64} {zInit : Fin 32 → BitVec 128}
    {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hsp16 : sp.toNat % 16 = 0)
    (hrb_sp : rb.sp = sp)
    (hcont : ∀ simd0 : SimdRegs,
      Reaches onExit (pl'.atomAddr subCbd2E.id + 0x090#64)
        (CodeAtomLoaded subCbd2E pl' ∗
         regsOwn { rb with x0 := rb.x17 + 1#64, x18 := 0#64, x9 := rb.x1, simd := simd0 } ∗
         vecSlotsFrom sp .full (fun _ => 0#128) 0x2730 0 32 ∗ Frame) post) :
    Reaches onExit (pl'.atomAddr subCbd2E.id + 0#64)
      (CodeAtomLoaded subCbd2E pl' ∗ regsOwn rb ∗
       vecSlotsFrom sp .full zInit 0x2730 0 32 ∗ Frame) post := by
  have hrb : rb = { rb with sp := sp } := by
    rcases rb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    simp_all
  rw [hrb]
  simp only [vecSlotsFrom]
  ntt768_chunk_steps to 0x090
  have hc := hcont { rb.simd with v0 := 0#128 }
  simp only [vecSlotsFrom] at hc
  refine Reaches.mono_pre ?_ hc
  simp only [hrb_sp]
  sep_cancel

/-- Stage A (`+0x509c .. +0x51c0`, sub-atom `0x090 .. 0x1b4`): `ld4` + `tbl` + `shl`/`orr` + SWAR. -/
theorem step_cbd2E_stageA {onExit : ProcessOutcome → Prop} {pl' : LinkPlacement}
    (rb : MachineRegs) {sp prfHalf : BitVec 64} {dq : Dfrac}
    {u0 u1 u2 u3 : BitVec 128} {oldX8 : BitVec 64}
    {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hsp16 : sp.toNat % 16 = 0)
    (hrb_sp : rb.sp = sp)
    (hrb_x29 : rb.x29 = sp + 0x7550#64)
    (hrb_x9 : rb.x9 = prfHalf)
    (hcont : ∀ simdA : SimdRegs,
      simdA.v25 = swarLo u0 u1 →
      simdA.v17 = swarHi u0 u1 →
      simdA.v20 = swarHi u0 u1 →
      simdA.v22 = swarLo u2 u3 →
      simdA.v16 = swarHi u2 u3 →
      simdA.v24 = swarHi u2 u3 →
      Reaches onExit (pl'.atomAddr subCbd2E.id + 0x1b4#64)
        (CodeAtomLoaded subCbd2E pl' ∗
         regsOwn { rb with x2 := sp + 0x720#64, x8 := sp + 0x720#64, x9 := prfHalf + 64#64,
                           simd := simdA } ∗
         ptsTo prfHalf dq (leBytes128 u0 ++ (leBytes128 u1 ++ (leBytes128 u2 ++ leBytes128 u3))) ∗
         cbdCstA sp ∗
         ptsTo (sp + 0x7508#64) .full (leBytes64 rb.x8) ∗ Frame) post) :
    Reaches onExit (pl'.atomAddr subCbd2E.id + 0x090#64)
      (CodeAtomLoaded subCbd2E pl' ∗ regsOwn rb ∗
       ptsTo prfHalf dq (leBytes128 u0 ++ (leBytes128 u1 ++ (leBytes128 u2 ++ leBytes128 u3))) ∗
       cbdCstA sp ∗
       ptsTo (sp + 0x7508#64) .full (leBytes64 oldX8) ∗ Frame) post := by
  let savedX8 := rb.x8
  have hrb : rb = { rb with sp := sp, x29 := sp + 0x7550#64, x9 := prfHalf, x8 := savedX8 } := by
    rcases rb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    simp_all [savedX8]
  rw [hrb]
  unfold cbdCstA
  ntt768_chunk_steps to 0x1b4
  obtain ⟨hr0, hr1, hr2, hr3⟩ := stageA1_reassemble_eq u0 u1 u2 u3
  obtain ⟨hL0, hH0, hN0⟩ := stageB1_swar_eq u0 u1
  obtain ⟨hL1, hH1, hN1⟩ := stageB1_swar_eq u2 u3
  have hd32 : (32 : Nat) = 16 + (16 + 0) := rfl
  have hd48 : (48 : Nat) = 16 + (16 + (16 + 0)) := rfl
  apply bind_regs; intro rb1 hrb1
  have hregs : rb1 = { rb with x2 := sp + 0x720#64, x8 := sp + 0x720#64,
                               x9 := prfHalf + 64#64, simd := rb1.simd } := by
    rw [hrb1]
    cases rb
    dsimp +zetaDelta only at hrb_sp hrb_x29 ⊢
    rw [hrb_sp, hrb_x29]
    rfl
  rw [hregs]
  refine Reaches.mono_pre ?_ (hcont rb1.simd ?_ ?_ ?_ ?_ ?_ ?_)
  · unfold cbdCstA
    dsimp +zetaDelta only
    sep_cancel
  · subst hrb1; dsimp +zetaDelta only
    rw [hd32, hd48]
    repeat rw [word128_q128_step]
    repeat rw [word128_q128_0]
    repeat rw [word128_q128_single]
    rw [hr0, hr1, hL0]
  · subst hrb1; dsimp +zetaDelta only
    rw [hd32, hd48]
    repeat rw [word128_q128_step]
    repeat rw [word128_q128_0]
    repeat rw [word128_q128_single]
    rw [hr0, hr1, hH0]
  · subst hrb1; dsimp +zetaDelta only
    rw [hd32, hd48]
    repeat rw [word128_q128_step]
    repeat rw [word128_q128_0]
    repeat rw [word128_q128_single]
    rw [hr0, hr1, hN0]
  · subst hrb1; dsimp +zetaDelta only
    rw [hd32, hd48]
    repeat rw [word128_q128_step]
    repeat rw [word128_q128_0]
    repeat rw [word128_q128_single]
    rw [hr2, hr3, hL1]
  · subst hrb1; dsimp +zetaDelta only
    rw [hd32, hd48]
    repeat rw [word128_q128_step]
    repeat rw [word128_q128_0]
    repeat rw [word128_q128_single]
    rw [hr2, hr3, hH1]
  · subst hrb1; dsimp +zetaDelta only
    rw [hd32, hd48]
    repeat rw [word128_q128_step]
    repeat rw [word128_q128_0]
    repeat rw [word128_q128_single]
    rw [hr2, hr3, hN1]

/-- Stage B (`+0x51c0 .. +0x5340`, sub-atom `0x1b4 .. 0x334`): computes all `16` `coeffRow`s,
executes `st1 { v6.2d, v7.2d }, [sp+0x720]`, and sets `cmp x18, #0x200`. -/
theorem step_cbd2E_stageB {onExit : ProcessOutcome → Prop} {pl' : LinkPlacement}
    (rb : MachineRegs) {sp x18Val : BitVec 64}
    {u0 u1 u2 u3 q710 q720a q720b q760 : BitVec 128}
    {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hsp16 : sp.toNat % 16 = 0)
    (hrb_sp : rb.sp = sp)
    (hrb_x2 : rb.x2 = sp + 0x720#64)
    (hrb_x20 : rb.x20 = sp + 0x2730#64)
    (hrb_x18 : rb.x18 = x18Val)
    (hv25 : rb.simd.v25 = swarLo u0 u1)
    (hv17 : rb.simd.v17 = swarHi u0 u1)
    (hv20 : rb.simd.v20 = swarHi u0 u1)
    (hv22 : rb.simd.v22 = swarLo u2 u3)
    (hv16 : rb.simd.v16 = swarHi u2 u3)
    (hv24 : rb.simd.v24 = swarHi u2 u3)
    (hcont : ∀ simdB : SimdRegs,
      StageBMid simdB
        (coeffRow u0 u1 0) (coeffRow u0 u1 1) (coeffRow u0 u1 2) (coeffRow u0 u1 3)
        (coeffRow u0 u1 6) (coeffRow u0 u1 7)
        (coeffRow u2 u3 0) (coeffRow u2 u3 1) (coeffRow u2 u3 2) (coeffRow u2 u3 3)
        (coeffRow u2 u3 4) (coeffRow u2 u3 5) (coeffRow u2 u3 6) (coeffRow u2 u3 7) →
      Reaches onExit (pl'.atomAddr subCbd2E.id + 0x334#64)
        (CodeAtomLoaded subCbd2E pl' ∗
         regsOwn { rb with x2 := (sp + 0x2730#64) + x18Val, x18 := x18Val + 0x100#64,
                           pstate := subPState (x18Val + 0x100#64) 0x200#64, simd := simdB } ∗
         cbdCstB sp ∗ cbdCst8b0 sp ∗
         ptsTo (sp + 0x710#64) .full
           (leBytes128 (simdZip1_8h (coeffRow u0 u1 0) (coeffRow u0 u1 1))) ∗
         ptsTo (sp + 0x720#64) .full
           (leBytes128 (coeffRow u0 u1 4) ++ leBytes128 (coeffRow u0 u1 5)) ∗
         ptsTo (sp + 0x760#64) .full
           (leBytes128 (simdTbl2_16b (coeffRow u0 u1 2) (coeffRow u0 u1 3)
             0xfffefffefffefffe11100100fffefffe#128)) ∗
         Frame) post) :
    Reaches onExit (pl'.atomAddr subCbd2E.id + 0x1b4#64)
      (CodeAtomLoaded subCbd2E pl' ∗ regsOwn rb ∗
       cbdCstB sp ∗ cbdCst8b0 sp ∗
       ptsTo (sp + 0x710#64) .full (leBytes128 q710) ∗
       ptsTo (sp + 0x720#64) .full (leBytes128 q720a ++ leBytes128 q720b) ∗
       ptsTo (sp + 0x760#64) .full (leBytes128 q760) ∗ Frame) post := by
  let simdInB : SimdRegs :=
    { rb.simd with
      v25 := swarLo u0 u1
      v17 := swarHi u0 u1
      v20 := swarHi u0 u1
      v22 := swarLo u2 u3
      v16 := swarHi u2 u3
      v24 := swarHi u2 u3 }
  have hrb : rb = { rb with sp := sp, x2 := sp + 0x720#64, x20 := sp + 0x2730#64, x18 := x18Val,
                            simd := simdInB } := by
    rcases rb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩⟩
    simp_all [simdInB]
  rw [hrb]
  unfold cbdCstB cbdCst8b0
  ntt768_chunk_steps to 0x334
  obtain ⟨ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7⟩ := stageB2_rows_eq u0 u1
  obtain ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩ := stageB2_rows_eq u2 u3
  apply bind_regs; intro rb1 hrb1
  have hregs : rb1 = { rb with x2 := (sp + 0x2730#64) + x18Val, x18 := x18Val + 0x100#64,
                               pstate := subPState (x18Val + 0x100#64) 0x200#64,
                               simd := rb1.simd } := by
    rw [hrb1]
    cases rb
    dsimp +zetaDelta only at hrb_sp hrb_x20 ⊢
    rw [hrb_sp, hrb_x20]
    rfl
  rw [hregs]
  refine Reaches.mono_pre ?_ (hcont rb1.simd ?_)
  · unfold cbdCstB cbdCst8b0
    dsimp +zetaDelta only
    rw [ha0, ha1, ha2, ha3, ha4, ha5]
    sep_cancel
  · subst hrb1
    dsimp +zetaDelta only
    rw [ha0, ha1, ha2, ha3, ha6, ha7, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Stage C (`+0x5340 .. +0x55e0`, sub-atom `0x334 .. 0x5d4`): `8 × 8` `i16` transpose, `ld1`,
`ldur x8`, and `8 × stp q` into `outHalf8 outHalf`. -/
theorem step_cbd2E_stageC {onExit : ProcessOutcome → Prop} {pl' : LinkPlacement}
    (rb : MachineRegs) {sp outHalf savedX8 : BitVec 64}
    {a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 128}
    {s19 : Scratch19Vals} {gOld : Fin 16 → BitVec 128}
    {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hsp16 : sp.toNat % 16 = 0)
    (hrb_sp : rb.sp = sp)
    (hrb_x29 : rb.x29 = sp + 0x7550#64)
    (hrb_x8 : rb.x8 = sp + 0x720#64)
    (hrb_x2 : rb.x2 = outHalf)
    (hmid : StageBMid rb.simd a0 a1 a2 a3 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7)
    (hcont : ∀ (simdC : SimdRegs) (s19' : Scratch19Vals) (q760' : BitVec 128),
      Reaches onExit (pl'.atomAddr subCbd2E.id + 0x5d4#64)
        (CodeAtomLoaded subCbd2E pl' ∗
         regsOwn { rb with x8 := savedX8, simd := simdC } ∗
         cbdCst8b0 sp ∗ cbdCstC sp ∗ cbdScratch19 sp s19' ∗
         ptsTo (sp + 0x710#64) .full (leBytes128 (simdZip1_8h a0 a1)) ∗
         ptsTo (sp + 0x720#64) .full (leBytes128 a4 ++ leBytes128 a5) ∗
         ptsTo (sp + 0x760#64) .full (leBytes128 q760') ∗
         ptsTo (sp + 0x7508#64) .full (leBytes64 savedX8) ∗
         outHalf8 outHalf (fun k =>
           if hk : k.val < 8 then transposeRow a0 a1 a2 a3 a4 a5 a6 a7 ⟨k.val, hk⟩
           else transposeRow b0 b1 b2 b3 b4 b5 b6 b7 ⟨k.val - 8, by omega⟩) ∗
         Frame) post) :
    Reaches onExit (pl'.atomAddr subCbd2E.id + 0x334#64)
      (CodeAtomLoaded subCbd2E pl' ∗ regsOwn rb ∗
       cbdCst8b0 sp ∗ cbdCstC sp ∗ cbdScratch19 sp s19 ∗
       ptsTo (sp + 0x710#64) .full (leBytes128 (simdZip1_8h a0 a1)) ∗
       ptsTo (sp + 0x720#64) .full (leBytes128 a4 ++ leBytes128 a5) ∗
       ptsTo (sp + 0x760#64) .full
         (leBytes128 (simdTbl2_16b a2 a3 0xfffefffefffefffe11100100fffefffe#128)) ∗
       ptsTo (sp + 0x7508#64) .full (leBytes64 savedX8) ∗
       outHalf8 outHalf gOld ∗ Frame) post := by
  rcases hmid with ⟨hv0, hv1, hv3, hv4, hv5, hv6, hv8, hv9, hv10, hv11, hv12, hv13, hv14,
    hv16, hv19, hv20, hv21, hv22, hv24, hv25, hv26, hv27, hv28, hv29, hv30, hv31⟩
  let simdInC : SimdRegs :=
    { rb.simd with
      v0  := 0xfffefffefffefffe11100100fffefffe#128
      v1  := simdZip1_8h a2 a3
      v3  := b2
      v4  := b3
      v5  := simdZip2_8h a2 a3
      v6  := simdTrn1_8h a2 a3
      v8  := 0xfffefffe1f1e0f0efffefffefffefffe#128
      v9  := simdZip1_8h b0 b1
      v10 := 0xfffefffe17160706fffefffefffefffe#128
      v11 := a2
      v12 := a3
      v13 := a6
      v14 := a7
      v16 := 0xfffefffefffefffefffefffe1b1a0b0a#128
      v19 := 0xfffefffefffefffefffefffe1d1c0d0c#128
      v20 := simdTbl2_16b a0 a1 0xfffefffefffefffefffefffe1d1c0d0c#128
      v21 := b0
      v22 := b1
      v24 := simdTbl2_16b b4 b5 0xfffefffe11100100fffefffefffefffe#128
      v25 := 0x1b1a0b0afffefffefffefffefffefffe#128
      v26 := b4
      v27 := b5
      v28 := b6
      v29 := b7
      v30 := a0
      v31 := a1 }
  have hrb : rb = { rb with sp := sp, x29 := sp + 0x7550#64, x8 := sp + 0x720#64, x2 := outHalf,
                            simd := simdInC } := by
    rcases rb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩⟩
    simp_all [simdInC]
  rw [hrb]
  unfold cbdCst8b0 cbdCstC cbdScratch19 outHalf8
  ntt768_chunk_steps to 0x5d4
  obtain ⟨htA0, htA1, htA2, htA3, htA4, htA5, htA6, htA7⟩ :=
    stageC_transpose_eq a0 a1 a2 a3 a4 a5 a6 a7
  obtain ⟨htB0, htB1, htB2, htB3, htB4, htB5, htB6, htB7⟩ :=
    stageC_transpose_eq b0 b1 b2 b3 b4 b5 b6 b7
  have hd16 : (16 : Nat) = 16 + 0 := rfl
  apply bind_regs; intro rb1 hrb1
  have hregs : rb1 = { rb with x8 := savedX8, simd := rb1.simd } := by
    rw [hrb1]
    cases rb
    dsimp +zetaDelta only at hrb_sp hrb_x29 hrb_x2 ⊢
    rw [hrb_sp, hrb_x29, hrb_x2]
  rw [hregs]
  refine Reaches.mono_pre ?_
    (hcont rb1.simd (stageCScratch19 a0 a1 a2 a3 b2 b3 b4 b5 b6 b7)
      (simdTbl2_16b a2 a3 0xfffefffefffefffe11100100fffefffe#128))
  unfold cbdCst8b0 cbdCstC cbdScratch19 stageCScratch19 outHalf8
  dsimp +zetaDelta only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, ↓reduceDIte]
  try rw [BitVec.add_zero]
  rw [htA0, htA1, htA2, htA3, htA4, htA5, htA6, htA7,
      htB0, htB1, htB2, htB3, htB4, htB5, htB6, htB7]
  sep_cancel

/-- One 64-byte half-iteration (`iter = 0` or `1`) of `eHat` `cbd2` (`0x090 .. 0x5d4`). -/
theorem step_cbd2E_iter {onExit : ProcessOutcome → Prop} {pl' : LinkPlacement}
    (rb : MachineRegs) {sp prfHalf outHalf : BitVec 64} {dq : Dfrac}
    {bs : List (BitVec 8)} (hbs : bs.length = 128)
    (iter : Nat) (hiter : iter < 2)
    {x18Val old7508 : BitVec 64}
    {s19 : Scratch19Vals} {q710 q720a q720b q760 : BitVec 128}
    {gOld : Fin 16 → BitVec 128}
    {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hsp16 : sp.toNat % 16 = 0)
    (hrb_sp : rb.sp = sp)
    (hrb_x29 : rb.x29 = sp + 0x7550#64)
    (hrb_x20 : rb.x20 = sp + 0x2730#64)
    (hrb_x9 : rb.x9 = prfHalf)
    (hrb_x18 : rb.x18 = x18Val)
    (hout : (sp + 0x2730#64) + x18Val = outHalf)
    (hcont : ∀ (simdC : SimdRegs) (s19' : Scratch19Vals) (q710' q720a' q720b' q760' : BitVec 128),
      Reaches onExit (pl'.atomAddr subCbd2E.id + 0x5d4#64)
        (CodeAtomLoaded subCbd2E pl' ∗
         regsOwn { rb with x2 := outHalf, x18 := x18Val + 0x100#64, x9 := prfHalf + 64#64,
                           pstate := subPState (x18Val + 0x100#64) 0x200#64, simd := simdC } ∗
         cbdCstA sp ∗ cbdCstB sp ∗ cbdCst8b0 sp ∗ cbdCstC sp ∗
         cbdScratch19 sp s19' ∗
         ptsTo (sp + 0x710#64) .full (leBytes128 q710') ∗
         ptsTo (sp + 0x720#64) .full (leBytes128 q720a' ++ leBytes128 q720b') ∗
         ptsTo (sp + 0x760#64) .full (leBytes128 q760') ∗
         ptsTo (sp + 0x7508#64) .full (leBytes64 rb.x8) ∗
         ptsTo prfHalf dq
           (leBytes128 (word128OfBytesLE bs (64 * iter)) ++
            (leBytes128 (word128OfBytesLE bs (64 * iter + 16)) ++
             (leBytes128 (word128OfBytesLE bs (64 * iter + 32)) ++
              leBytes128 (word128OfBytesLE bs (64 * iter + 48))))) ∗
         outHalf8 outHalf (fun k => PolyVec128 (neonCbd2Poly16 bs) (cbdIterIdx hiter k)) ∗
         Frame) post) :
    Reaches onExit (pl'.atomAddr subCbd2E.id + 0x090#64)
      (CodeAtomLoaded subCbd2E pl' ∗ regsOwn rb ∗
       cbdCstA sp ∗ cbdCstB sp ∗ cbdCst8b0 sp ∗ cbdCstC sp ∗
       cbdScratch19 sp s19 ∗
       ptsTo (sp + 0x710#64) .full (leBytes128 q710) ∗
       ptsTo (sp + 0x720#64) .full (leBytes128 q720a ++ leBytes128 q720b) ∗
       ptsTo (sp + 0x760#64) .full (leBytes128 q760) ∗
       ptsTo (sp + 0x7508#64) .full (leBytes64 old7508) ∗
       ptsTo prfHalf dq
         (leBytes128 (word128OfBytesLE bs (64 * iter)) ++
          (leBytes128 (word128OfBytesLE bs (64 * iter + 16)) ++
           (leBytes128 (word128OfBytesLE bs (64 * iter + 32)) ++
            leBytes128 (word128OfBytesLE bs (64 * iter + 48))))) ∗
       outHalf8 outHalf gOld ∗ Frame) post := by
  let u0 := word128OfBytesLE bs (64 * iter)
  let u1 := word128OfBytesLE bs (64 * iter + 16)
  let u2 := word128OfBytesLE bs (64 * iter + 32)
  let u3 := word128OfBytesLE bs (64 * iter + 48)
  refine Reaches.mono_pre
    (show (CodeAtomLoaded subCbd2E pl' ∗ regsOwn rb ∗
           cbdCstA sp ∗ cbdCstB sp ∗ cbdCst8b0 sp ∗ cbdCstC sp ∗
           cbdScratch19 sp s19 ∗
           ptsTo (sp + 0x710#64) .full (leBytes128 q710) ∗
           ptsTo (sp + 0x720#64) .full (leBytes128 q720a ++ leBytes128 q720b) ∗
           ptsTo (sp + 0x760#64) .full (leBytes128 q760) ∗
           ptsTo (sp + 0x7508#64) .full (leBytes64 old7508) ∗
           ptsTo prfHalf dq (leBytes128 u0 ++ (leBytes128 u1 ++ (leBytes128 u2 ++ leBytes128 u3))) ∗
           outHalf8 outHalf gOld ∗ Frame) ⊢
          (CodeAtomLoaded subCbd2E pl' ∗ regsOwn rb ∗
           ptsTo prfHalf dq (leBytes128 u0 ++ (leBytes128 u1 ++ (leBytes128 u2 ++ leBytes128 u3))) ∗
           cbdCstA sp ∗
           ptsTo (sp + 0x7508#64) .full (leBytes64 old7508) ∗
           (cbdCstB sp ∗ cbdCst8b0 sp ∗ cbdCstC sp ∗ cbdScratch19 sp s19 ∗
            ptsTo (sp + 0x710#64) .full (leBytes128 q710) ∗
            ptsTo (sp + 0x720#64) .full (leBytes128 q720a ++ leBytes128 q720b) ∗
            ptsTo (sp + 0x760#64) .full (leBytes128 q760) ∗
            outHalf8 outHalf gOld ∗ Frame)) by dsimp +zetaDelta only; sep_cancel) ?_
  refine step_cbd2E_stageA rb hsp16 hrb_sp hrb_x29 hrb_x9 fun simdA h25 h17 h20 h22 h16 h24 => ?_
  let rbA : MachineRegs :=
    { rb with x2 := sp + 0x720#64, x8 := sp + 0x720#64, x9 := prfHalf + 64#64, simd := simdA }
  refine Reaches.mono_pre
    (show (CodeAtomLoaded subCbd2E pl' ∗ regsOwn rbA ∗
           ptsTo prfHalf dq (leBytes128 u0 ++ (leBytes128 u1 ++ (leBytes128 u2 ++ leBytes128 u3))) ∗
           cbdCstA sp ∗ ptsTo (sp + 0x7508#64) .full (leBytes64 rb.x8) ∗
           (cbdCstB sp ∗ cbdCst8b0 sp ∗ cbdCstC sp ∗ cbdScratch19 sp s19 ∗
            ptsTo (sp + 0x710#64) .full (leBytes128 q710) ∗
            ptsTo (sp + 0x720#64) .full (leBytes128 q720a ++ leBytes128 q720b) ∗
            ptsTo (sp + 0x760#64) .full (leBytes128 q760) ∗
            outHalf8 outHalf gOld ∗ Frame)) ⊢
          (CodeAtomLoaded subCbd2E pl' ∗ regsOwn rbA ∗
           cbdCstB sp ∗ cbdCst8b0 sp ∗
           ptsTo (sp + 0x710#64) .full (leBytes128 q710) ∗
           ptsTo (sp + 0x720#64) .full (leBytes128 q720a ++ leBytes128 q720b) ∗
           ptsTo (sp + 0x760#64) .full (leBytes128 q760) ∗
           (cbdCstA sp ∗ cbdCstC sp ∗ cbdScratch19 sp s19 ∗
            ptsTo (sp + 0x7508#64) .full (leBytes64 rb.x8) ∗
            ptsTo prfHalf dq (leBytes128 u0 ++ (leBytes128 u1 ++ (leBytes128 u2 ++ leBytes128 u3))) ∗
            outHalf8 outHalf gOld ∗ Frame)) by sep_cancel) ?_
  refine step_cbd2E_stageB rbA hsp16 hrb_sp rfl hrb_x20 hrb_x18 h25 h17 h20 h22 h16 h24
    fun simdB hmid => ?_
  let rbB : MachineRegs :=
    { rbA with x2 := (sp + 0x2730#64) + x18Val, x18 := x18Val + 0x100#64,
               pstate := subPState (x18Val + 0x100#64) 0x200#64, simd := simdB }
  refine Reaches.mono_pre
    (show (CodeAtomLoaded subCbd2E pl' ∗ regsOwn rbB ∗
           cbdCstB sp ∗ cbdCst8b0 sp ∗
           ptsTo (sp + 0x710#64) .full
             (leBytes128 (simdZip1_8h (coeffRow u0 u1 0) (coeffRow u0 u1 1))) ∗
           ptsTo (sp + 0x720#64) .full
             (leBytes128 (coeffRow u0 u1 4) ++ leBytes128 (coeffRow u0 u1 5)) ∗
           ptsTo (sp + 0x760#64) .full
             (leBytes128 (simdTbl2_16b (coeffRow u0 u1 2) (coeffRow u0 u1 3)
               0xfffefffefffefffe11100100fffefffe#128)) ∗
           (cbdCstA sp ∗ cbdCstC sp ∗ cbdScratch19 sp s19 ∗
            ptsTo (sp + 0x7508#64) .full (leBytes64 rb.x8) ∗
            ptsTo prfHalf dq (leBytes128 u0 ++ (leBytes128 u1 ++ (leBytes128 u2 ++ leBytes128 u3))) ∗
            outHalf8 outHalf gOld ∗ Frame)) ⊢
          (CodeAtomLoaded subCbd2E pl' ∗ regsOwn rbB ∗
           cbdCst8b0 sp ∗ cbdCstC sp ∗ cbdScratch19 sp s19 ∗
           ptsTo (sp + 0x710#64) .full
             (leBytes128 (simdZip1_8h (coeffRow u0 u1 0) (coeffRow u0 u1 1))) ∗
           ptsTo (sp + 0x720#64) .full
             (leBytes128 (coeffRow u0 u1 4) ++ leBytes128 (coeffRow u0 u1 5)) ∗
           ptsTo (sp + 0x760#64) .full
             (leBytes128 (simdTbl2_16b (coeffRow u0 u1 2) (coeffRow u0 u1 3)
               0xfffefffefffefffe11100100fffefffe#128)) ∗
           ptsTo (sp + 0x7508#64) .full (leBytes64 rb.x8) ∗
           outHalf8 outHalf gOld ∗
           (cbdCstA sp ∗ cbdCstB sp ∗
            ptsTo prfHalf dq (leBytes128 u0 ++ (leBytes128 u1 ++ (leBytes128 u2 ++ leBytes128 u3))) ∗
            Frame)) by sep_cancel) ?_
  refine step_cbd2E_stageC rbB hsp16 hrb_sp hrb_x29 rfl hout hmid
    fun simdC s19' q760' => ?_
  have houtEq :
      (fun k : Fin 16 =>
        if hk : k.val < 8 then
          transposeRow (coeffRow u0 u1 0) (coeffRow u0 u1 1) (coeffRow u0 u1 2) (coeffRow u0 u1 3)
            (coeffRow u0 u1 4) (coeffRow u0 u1 5) (coeffRow u0 u1 6) (coeffRow u0 u1 7) ⟨k.val, hk⟩
        else
          transposeRow (coeffRow u2 u3 0) (coeffRow u2 u3 1) (coeffRow u2 u3 2) (coeffRow u2 u3 3)
            (coeffRow u2 u3 4) (coeffRow u2 u3 5) (coeffRow u2 u3 6) (coeffRow u2 u3 7)
            ⟨k.val - 8, by omega⟩) =
      (fun k : Fin 16 => PolyVec128 (neonCbd2Poly16 bs) (cbdIterIdx hiter k)) := by
    funext k
    dsimp only [cbdIterIdx]
    by_cases hk : k.val < 8
    · simp only [hk, ↓reduceDIte]
      have ht := transposeRow_coeffRow_eq hbs iter 0 hiter (by decide) ⟨k.val, hk⟩
      dsimp only [Nat.mul_zero, Nat.add_zero] at ht
      exact ht
    · simp only [hk, ↓reduceDIte]
      have ht := transposeRow_coeffRow_eq hbs iter 1 hiter (by decide) ⟨k.val - 8, by omega⟩
      dsimp only [Nat.mul_one] at ht
      have hu2 : word128OfBytesLE bs (64 * iter + 32) = u2 := rfl
      have hu3 : word128OfBytesLE bs (64 * iter + 32 + 16) = u3 := rfl
      rw [hu2, hu3] at ht
      rw [ht]; congr 1; ext; dsimp; omega
  rw [houtEq]
  have hrbEq : { rbB with x8 := rb.x8, simd := simdC } =
      { rb with x2 := outHalf, x18 := x18Val + 0x100#64, x9 := prfHalf + 64#64,
                pstate := subPState (x18Val + 0x100#64) 0x200#64, simd := simdC } := by
    dsimp only [rbB, rbA]
    rcases rb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    simp [hout]
  rw [hrbEq]
  refine Reaches.mono_pre ?_
    (hcont simdC s19' (simdZip1_8h (coeffRow u0 u1 0) (coeffRow u0 u1 1))
      (coeffRow u0 u1 4) (coeffRow u0 u1 5) q760')
  dsimp +zetaDelta only
  sep_cancel

/-- Complete `eHat` `cbd2` (`+0x500c .. +0x55e4`): zeroes `sp + 0x2730 .. 0x2930` and runs both
`64`-byte half-iterations to produce `poly32Bytes (PolyVec128 (neonCbd2Poly16 bs))`. -/
theorem step_cbd2E {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) {sp prfPtr : BitVec 64} {dq : Dfrac}
    {bs : List (BitVec 8)} (hbs : bs.length = 128)
    {s23 zInit : Fin 32 → BitVec 128} {old7508 : BitVec 64}
    {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hsp16 : sp.toNat % 16 = 0)
    (hrb_sp : rb.sp = sp)
    (hrb_x29 : rb.x29 = sp + 0x7550#64)
    (hrb_x20 : rb.x20 = sp + 0x2730#64)
    (hrb_x1 : rb.x1 = prfPtr)
    (hcont : ∀ (simdOut : SimdRegs) (s23' : Fin 32 → BitVec 128),
      Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x55e4#64)
        (CodeAtomLoaded generateKeypairAtom pl ∗
         regsOwn { rb with x0 := rb.x17 + 1#64, x18 := 0x200#64, x2 := sp + 0x2830#64,
                           x9 := prfPtr + 128#64, pstate := subPState 0x200#64 0x200#64,
                           simd := simdOut } ∗
         cbd2CstSlots sp ∗
         ptsTo prfPtr dq bs ∗
         vecSlotsFrom sp .full s23' 0x600 0 23 ∗
         ptsTo (sp + 0x7508#64) .full (leBytes64 rb.x8) ∗
         ptsTo (sp + 0x2730#64) .full (poly32Bytes (PolyVec128 (neonCbd2Poly16 bs))) ∗
         Frame) post) :
    Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x500c#64)
      (CodeAtomLoaded generateKeypairAtom pl ∗ regsOwn rb ∗
       cbd2CstSlots sp ∗
       ptsTo prfPtr dq bs ∗
       vecSlotsFrom sp .full s23 0x600 0 23 ∗
       ptsTo (sp + 0x7508#64) .full (leBytes64 old7508) ∗
       ptsTo (sp + 0x2730#64) .full (poly32Bytes zInit) ∗
       Frame) post := by
  rw [← vecSlots32_sp_eq_poly32 sp 0x2730 zInit (by decide +kernel)]
  refine reaches_enter_named_subAtom (len := 0x5d8) subCbd2E rfl generateKeypairAtom_len
    (by decide +kernel) fun pl' hlink => ?_
  refine Reaches.mono_pre
    (show (CodeAtomLoaded subCbd2E pl' ∗ regsOwn rb ∗ CodeAtomLoaded generateKeypairAtom pl ∗
           cbd2CstSlots sp ∗ ptsTo prfPtr dq bs ∗ vecSlotsFrom sp .full s23 0x600 0 23 ∗
           ptsTo (sp + 0x7508#64) .full (leBytes64 old7508) ∗
           vecSlotsFrom sp .full zInit 0x2730 0 32 ∗ Frame) ⊢
          (CodeAtomLoaded subCbd2E pl' ∗ regsOwn rb ∗
           vecSlotsFrom sp .full zInit 0x2730 0 32 ∗
           (CodeAtomLoaded generateKeypairAtom pl ∗ cbd2CstSlots sp ∗ ptsTo prfPtr dq bs ∗
            vecSlotsFrom sp .full s23 0x600 0 23 ∗
            ptsTo (sp + 0x7508#64) .full (leBytes64 old7508) ∗ Frame)) by
      sep_cancel) ?_
  refine step_cbd2E_zero rb hsp16 hrb_sp fun simd0 => ?_
  rw [vecSlots32_sp_eq_poly32 sp 0x2730 _ (by decide +kernel),
      ptsTo_poly32_eq_two_outHalf8 (sp + 0x2730#64),
      cbd2CstSlots_split sp,
      vecSlots23_unpack sp s23,
      split128_two64 prfPtr dq hbs]
  let rb0 : MachineRegs := { rb with x0 := rb.x17 + 1#64, x18 := 0#64, x9 := rb.x1, simd := simd0 }
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded subCbd2E pl' ∗ regsOwn rb0 ∗
      cbdCstA sp ∗ cbdCstB sp ∗ cbdCst8b0 sp ∗ cbdCstC sp ∗
      cbdScratch19 sp ⟨s23 0, s23 1, s23 2, s23 3, s23 4, s23 5, s23 6, s23 7, s23 8, s23 9,
        s23 10, s23 11, s23 12, s23 13, s23 14, s23 15, s23 16, s23 20, s23 21⟩ ∗
      ptsTo (sp + 0x710#64) .full (leBytes128 (s23 17)) ∗
      ptsTo (sp + 0x720#64) .full (leBytes128 (s23 18) ++ leBytes128 (s23 19)) ∗
      ptsTo (sp + 0x760#64) .full (leBytes128 (s23 22)) ∗
      ptsTo (sp + 0x7508#64) .full (leBytes64 old7508) ∗
      ptsTo prfPtr dq
        (leBytes128 (word128OfBytesLE bs (64 * 0)) ++
         (leBytes128 (word128OfBytesLE bs (64 * 0 + 16)) ++
          (leBytes128 (word128OfBytesLE bs (64 * 0 + 32)) ++
           leBytes128 (word128OfBytesLE bs (64 * 0 + 48))))) ∗
      outHalf8 (sp + 0x2730#64) (fun _ => 0#128) ∗
      (CodeAtomLoaded generateKeypairAtom pl ∗
       FromSeedCbdBase.cbdCstNtt sp ∗
       ptsTo (prfPtr + 64#64) dq
         (leBytes128 (word128OfBytesLE bs (64 * 1)) ++
          (leBytes128 (word128OfBytesLE bs (64 * 1 + 16)) ++
           (leBytes128 (word128OfBytesLE bs (64 * 1 + 32)) ++
            leBytes128 (word128OfBytesLE bs (64 * 1 + 48))))) ∗
       outHalf8 ((sp + 0x2730#64) + 0x100#64) (fun _ => 0#128) ∗ Frame))
    (by dsimp +zetaDelta only; simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_one, Nat.reduceAdd]; sep_cancel) ?_
  have hlt0 : 0 < 2 := by decide
  have hlt1 : 1 < 2 := by decide
  refine step_cbd2E_iter rb0 hbs 0 hlt0 hsp16 hrb_sp hrb_x29 hrb_x20 hrb_x1 rfl
    (BitVec.add_zero _) fun simd1 s19_1 q710_1 q720a_1 q720b_1 q760_1 => ?_
  ntt768_chunk_steps to 0x090
  let rb1 : MachineRegs :=
    { rb0 with x2 := sp + 0x2730#64, x18 := 0x100#64, x9 := prfPtr + 64#64,
               pstate := subPState 0x100#64 0x200#64, simd := simd1 }
  apply bind_regs; intro rb1' hrb1'
  have hrb1Eq : rb1' = rb1 := by
    rw [hrb1']
    dsimp +zetaDelta only
    cases rb
    simp
  rw [hrb1Eq]
  have hout1 : (sp + 0x2730#64) + 0x100#64 = sp + 0x2830#64 := by
    rw [BitVec.add_assoc]; rfl
  rw [hout1]
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded subCbd2E pl' ∗ regsOwn rb1 ∗
      cbdCstA sp ∗ cbdCstB sp ∗ cbdCst8b0 sp ∗ cbdCstC sp ∗
      cbdScratch19 sp s19_1 ∗
      ptsTo (sp + 0x710#64) .full (leBytes128 q710_1) ∗
      ptsTo (sp + 0x720#64) .full (leBytes128 q720a_1 ++ leBytes128 q720b_1) ∗
      ptsTo (sp + 0x760#64) .full (leBytes128 q760_1) ∗
      ptsTo (sp + 0x7508#64) .full (leBytes64 rb0.x8) ∗
      ptsTo (prfPtr + 64#64) dq
        (leBytes128 (word128OfBytesLE bs (64 * 1)) ++
         (leBytes128 (word128OfBytesLE bs (64 * 1 + 16)) ++
          (leBytes128 (word128OfBytesLE bs (64 * 1 + 32)) ++
           leBytes128 (word128OfBytesLE bs (64 * 1 + 48))))) ∗
      outHalf8 (sp + 0x2830#64) (fun _ => 0#128) ∗
      (CodeAtomLoaded generateKeypairAtom pl ∗
       FromSeedCbdBase.cbdCstNtt sp ∗
       ptsTo prfPtr dq
         (leBytes128 (word128OfBytesLE bs (64 * 0)) ++
          (leBytes128 (word128OfBytesLE bs (64 * 0 + 16)) ++
           (leBytes128 (word128OfBytesLE bs (64 * 0 + 32)) ++
            leBytes128 (word128OfBytesLE bs (64 * 0 + 48))))) ∗
       outHalf8 (sp + 0x2730#64)
         (fun k => PolyVec128 (neonCbd2Poly16 bs) (cbdIterIdx hlt0 k)) ∗ Frame))
    (by
      unfold cbdCstA cbdCstB cbdCst8b0 cbdCstC cbdScratch19 FromSeedCbdBase.cbdCstNtt outHalf8
      sep_cancel) ?_
  refine step_cbd2E_iter rb1 hbs 1 hlt1 hsp16 hrb_sp hrb_x29 hrb_x20 rfl rfl
    hout1 fun simd2 s19_2 q710_2 q720a_2 q720b_2 q760_2 => ?_
  ntt768_chunk_steps to 0x5d8
  have h128 : (prfPtr + 64#64) + 64#64 = prfPtr + 128#64 := by
    rw [BitVec.add_assoc]; rfl
  apply bind_regs; intro rb2' hrb2'
  have hrbFin : rb2' =
      { rb with x0 := rb.x17 + 1#64, x18 := 0x200#64, x2 := sp + 0x2830#64,
                x9 := prfPtr + 128#64, pstate := subPState 0x200#64 0x200#64, simd := simd2 } := by
    rw [hrb2']
    try dsimp +zetaDelta only
    cases rb
    simp [h128]
  rw [hrbFin]
  refine reaches_exit_named_subAtom subCbd2E rfl hlink (endOff := 0x55e4) (by decide) ?_
  have hc := hcont simd2 (packScratch23 s19_2 q710_2 q720a_2 q720b_2 q760_2)
  rw [cbd2CstSlots_split sp,
      ← vecSlots23_pack sp s19_2 q710_2 q720a_2 q720b_2 q760_2,
      ← outHalf8_iters_eq_poly32 (h0 := hlt0) (h1 := hlt1)
          (sp + 0x2730#64) (PolyVec128 (neonCbd2Poly16 bs)),
      hout1,
      split128_two64 prfPtr dq hbs] at hc
  have hx8 : rb1.x8 = rb.x8 := rfl
  rw [hx8]
  refine Reaches.mono_pre ?_ hc
  unfold cbdCstA cbdCstB cbdCst8b0 cbdCstC cbdScratch19 FromSeedCbdBase.cbdCstNtt outHalf8
  simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_one, Nat.reduceAdd]
  sep_cancel

end LibsignalBinary.Proofs.Crypto.MlKem.FromSeedCbdE
