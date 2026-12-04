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
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedCbdPure
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedCbdBase
import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdPerm
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdShifts
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd

/-!
# Single-Iteration `sHat` NEON `cbd2` (`KyberKeyGenNoiseSCbd`)

Proves `kg_noiseS_cbd_ok : KgNoiseSCbdSpec` for `+0x3b4c .. +0x4124` (`0x5d8` B, 374 instructions)
of `kyberKeyGenNeonAtom`:
- Slices `+0x3b4c .. +0x4124` as a single relocation-free `CodeAtom` (`subKgCbd2S`, 1,496 B), a
  structural mirror of `FromSeedCbd.subCbd2S` (`+0x37f8 .. +0x3dd0`, shifted `+0x80` on scratch
  and constant slots, `sp + 0x950` polynomial scratch, `sp + 0x6358` `x8` spill, `x10`/`x20` for
  `x9`/`x19`).
- Verifies Stage 0 (zeroing `[sp + 0x950 .. sp + 0xb50)`), Stage A (`ld4` + `tbl` + SWAR), Stage B
  (`16` `coeffRow`s), and Stage C (`8 × 8` `i16` transpose + `8 × stp q`) via `ntt768_chunk_steps`,
  reusing pure math and transpose lemmas from `FromSeedCbdPure` and `FromSeedCbdBase`.
- Composes two 64-byte half-iterations inside `step_kg_cbd2S` and wraps with scratch materialization/
  reclamation in `kg_noiseS_cbd_ok`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenNoiseSCbd

open Arm64 (leBytes64 leBytes128 word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open Carbon (
  Dfrac SepProp Entails MachineRegs SimdRegs Reaches
  ptsTo ptsTo_append ptsToUninit regsOwn subPState
  sepConj_mono sepConj_elim_right pers_dup
)
open Carbon.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon22kyber_generate_keypairKj4_Kj600_Kjc60_Kj620_Kj2_Kj80_EB8Atom
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs (zetaAtom vecSlotsFrom)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase (
  bind_regs reaches_enter_named_subAtom reaches_exit_named_subAtom poly32Bytes
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedCbdPure (
  stageA1_reassemble_eq swarLo swarHi coeffRow stageB1_swar_eq stageB2_rows_eq
  transposeRow transposeRow_coeffRow_eq
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedCbdBase (
  stageC_transpose_eq Scratch19Vals packScratch23 outHalf8
  ptsTo_poly32_eq_two_outHalf8 vecSlots32_sp_eq_poly32 split128_two64
  reaches_with_vecSlots reaches_restore_vecSlots reaches_with_uninit64 reaches_restore_uninit64
  StageBMid word128_q128_0 word128_q128_step word128_q128_single stageCScratch19
  cbdIterIdx outHalf8_iters_eq_poly32
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs (
  kyberKeyGenNeonAtom KyberKeyGenPlacement KyberKeyGenLoadedCtx
  ctx_kyberKeyGenNeon kgCbd2CstSlots
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenNoiseSBase (
  kgNoiseSLoopHdrOff kgNoiseSPostCbdOff KgSLoopInv KgNoiseSCbdSpec
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (subAtom simdTbl2_16b)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step (ntt768ChunkStepsTac)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdZip1_8h simdZip2_8h simdTrn1_8h
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd (neonCbd2Poly16)

/-! ## 1. Sub-Atom & Shifted (`+0x80`) Constant / Scratch Sub-Bundles -/

private theorem kyberKeyGenNeonAtom_len : kyberKeyGenNeonAtom.bytes.length = 29396 := by
  decide +kernel

private def subKgCbd2S : CodeAtom :=
  subAtom 99211
    (slice_atom_bytes%
      rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon22kyber_generate_keypairKj4_Kj600_Kjc60_Kj620_Kj2_Kj80_EB8Atom
      0x3b4c 0x5d8)

private def kgCbdCstNtt (sp : BitVec 64) : SepProp :=
  ptsTo (sp + 0x660#64) .full (leBytes128 0x07060706030203020504050401000100#128) ∗
  ptsTo (sp + 0x670#64) .full (leBytes128 0x03020302030203020100010001000100#128)

private def kgCbdCstA (sp : BitVec 64) : SepProp :=
  ptsTo (sp + 0x8e0#64) .full (leBytes128 0xffffff03ffffff02ffffff01ffffff00#128) ∗
  ptsTo (sp + 0x8f0#64) .full (leBytes128 0xffffff07ffffff06ffffff05ffffff04#128) ∗
  ptsTo (sp + 0x900#64) .full (leBytes128 0xffffff0bffffff0affffff09ffffff08#128) ∗
  ptsTo (sp + 0x910#64) .full (leBytes128 0xffffff0fffffff0effffff0dffffff0c#128)

private def kgCbdCstB (sp : BitVec 64) : SepProp :=
  ptsTo (sp + 0x7f0#64) .full (leBytes128 0xfffefffe1f1e0f0efffefffefffefffe#128) ∗
  ptsTo (sp + 0x820#64) .full (leBytes128 0xfffefffefffefffefffefffe1d1c0d0c#128) ∗
  ptsTo (sp + 0x840#64) .full (leBytes128 0x1b1a0b0afffefffefffefffefffefffe#128) ∗
  ptsTo (sp + 0x850#64) .full (leBytes128 0xfffefffefffefffefffefffe1b1a0b0a#128) ∗
  ptsTo (sp + 0x880#64) .full (leBytes128 0xfffefffe17160706fffefffefffefffe#128) ∗
  ptsTo (sp + 0x8d0#64) .full (leBytes128 0xfffefffefffefffe11100100fffefffe#128)

private def kgCbdCst8b0 (sp : BitVec 64) : SepProp :=
  ptsTo (sp + 0x930#64) .full (leBytes128 0xfffefffe11100100fffefffefffefffe#128)

private def kgCbdCstC (sp : BitVec 64) : SepProp :=
  ptsTo (sp + 0x800#64) .full (leBytes128 0xfffefffefffefffefffefffe1f1e0f0e#128) ∗
  ptsTo (sp + 0x810#64) .full (leBytes128 0xfffefffefffefffe1f1e0f0efffefffe#128) ∗
  ptsTo (sp + 0x830#64) .full (leBytes128 0xfffefffefffefffe1d1c0d0cfffefffe#128) ∗
  ptsTo (sp + 0x860#64) .full (leBytes128 0x19180908fffefffefffefffefffefffe#128) ∗
  ptsTo (sp + 0x870#64) .full (leBytes128 0xfffefffefffefffe19180908fffefffe#128) ∗
  ptsTo (sp + 0x890#64) .full (leBytes128 0xfffefffefffefffefffefffe17160706#128) ∗
  ptsTo (sp + 0x8a0#64) .full (leBytes128 0x15140504fffefffefffefffefffefffe#128) ∗
  ptsTo (sp + 0x8b0#64) .full (leBytes128 0xfffefffefffefffefffefffe15140504#128) ∗
  ptsTo (sp + 0x8c0#64) .full (leBytes128 0x13120302fffefffefffefffefffefffe#128) ∗
  ptsTo (sp + 0x920#64) .full (leBytes128 0xfffefffe13120302fffefffefffefffe#128) ∗
  ptsTo (sp + 0x940#64) .full (leBytes128 0x11100100fffefffefffefffefffefffe#128)

private theorem kgCbd2CstSlots_split (sp : BitVec 64) :
    kgCbd2CstSlots sp =
      (kgCbdCstNtt sp ∗ kgCbdCstA sp ∗ kgCbdCstB sp ∗ kgCbdCst8b0 sp ∗ kgCbdCstC sp) := by
  unfold kgCbd2CstSlots kgCbdCstNtt kgCbdCstA kgCbdCstB kgCbdCst8b0 kgCbdCstC
  sep_perm

private def kgCbdScratch19 (sp : BitVec 64) (s : Scratch19Vals) : SepProp :=
  ptsTo (sp + 0x680#64) .full (leBytes128 s.q00) ∗
  ptsTo (sp + 0x690#64) .full (leBytes128 s.q01) ∗
  ptsTo (sp + 0x6a0#64) .full (leBytes128 s.q02) ∗
  ptsTo (sp + 0x6b0#64) .full (leBytes128 s.q03) ∗
  ptsTo (sp + 0x6c0#64) .full (leBytes128 s.q04) ∗
  ptsTo (sp + 0x6d0#64) .full (leBytes128 s.q05) ∗
  ptsTo (sp + 0x6e0#64) .full (leBytes128 s.q06) ∗
  ptsTo (sp + 0x6f0#64) .full (leBytes128 s.q07) ∗
  ptsTo (sp + 0x700#64) .full (leBytes128 s.q08) ∗
  ptsTo (sp + 0x710#64) .full (leBytes128 s.q09) ∗
  ptsTo (sp + 0x720#64) .full (leBytes128 s.q10) ∗
  ptsTo (sp + 0x730#64) .full (leBytes128 s.q11) ∗
  ptsTo (sp + 0x740#64) .full (leBytes128 s.q12) ∗
  ptsTo (sp + 0x750#64) .full (leBytes128 s.q13) ∗
  ptsTo (sp + 0x760#64) .full (leBytes128 s.q14) ∗
  ptsTo (sp + 0x770#64) .full (leBytes128 s.q15) ∗
  ptsTo (sp + 0x780#64) .full (leBytes128 s.q16) ∗
  ptsTo (sp + 0x7c0#64) .full (leBytes128 s.q20) ∗
  ptsTo (sp + 0x7d0#64) .full (leBytes128 s.q21)

private theorem kgVecSlots23_unpack (sp : BitVec 64) (f : Fin 32 → BitVec 128) :
    vecSlotsFrom sp .full f 0x680 0 23 =
      (kgCbdScratch19 sp ⟨f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8, f 9, f 10, f 11,
          f 12, f 13, f 14, f 15, f 16, f 20, f 21⟩ ∗
       ptsTo (sp + 0x790#64) .full (leBytes128 (f 17)) ∗
       ptsTo (sp + 0x7a0#64) .full (leBytes128 (f 18) ++ leBytes128 (f 19)) ∗
       ptsTo (sp + 0x7e0#64) .full (leBytes128 (f 22))) := by
  have hp : (ptsTo (sp + 0x7a0#64) .full (leBytes128 (f 18)) ∗
      ptsTo (sp + 0x7b0#64) .full (leBytes128 (f 19))) =
      ptsTo (sp + 0x7a0#64) .full (leBytes128 (f 18) ++ leBytes128 (f 19)) := by
    rw [ptsTo_append (by simp), Carbon.length_leBytes128, BitVec.add_assoc]; rfl
  unfold kgCbdScratch19
  simp only [vecSlotsFrom]
  have hf : ∀ (n : Nat) (h : n < 32), (⟨n, h⟩ : Fin 32) = Fin.ofNat 32 n := by
    intro n h; ext; simp [Nat.mod_eq_of_lt h]
  simp only [hf, Fin.ofNat_eq_cast]
  rw [← hp]
  sep_perm

private theorem kgVecSlots23_pack (sp : BitVec 64) (s : Scratch19Vals)
    (q790 q7a0a q7a0b q7e0 : BitVec 128) :
    (kgCbdScratch19 sp s ∗
     ptsTo (sp + 0x790#64) .full (leBytes128 q790) ∗
     ptsTo (sp + 0x7a0#64) .full (leBytes128 q7a0a ++ leBytes128 q7a0b) ∗
     ptsTo (sp + 0x7e0#64) .full (leBytes128 q7e0)) =
    vecSlotsFrom sp .full (packScratch23 s q790 q7a0a q7a0b q7e0) 0x680 0 23 := by
  rw [kgVecSlots23_unpack]
  rfl

/-! ## 2. 4-Stage `subKgCbd2S` Steppers (Stages 0, A, B, C) -/

/-- Stage 0 (`+0x3b4c .. +0x3bdc`, sub-atom `0x000 .. 0x090`): zeroes `sp + 0x950 .. 0xb50`. -/
private theorem step_kg_cbd2S_zero {onExit : ProcessOutcome → Prop} {pl' : LinkPlacement}
    (rb : MachineRegs) {sp : BitVec 64} {zInit : Fin 32 → BitVec 128}
    {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hsp16 : sp.toNat % 16 = 0)
    (hrb_sp : rb.sp = sp)
    (hcont : ∀ simd0 : SimdRegs,
      Reaches onExit (pl'.atomAddr subKgCbd2S.id + 0x090#64)
        (CodeAtomLoaded subKgCbd2S pl' ∗
         regsOwn { rb with x2 := rb.x1 + 1#64, x3 := 0#64, x10 := rb.x4, simd := simd0 } ∗
         vecSlotsFrom sp .full (fun _ => 0#128) 0x950 0 32 ∗ Frame) post) :
    Reaches onExit (pl'.atomAddr subKgCbd2S.id + 0#64)
      (CodeAtomLoaded subKgCbd2S pl' ∗ regsOwn rb ∗
       vecSlotsFrom sp .full zInit 0x950 0 32 ∗ Frame) post := by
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

/-- Stage A (`+0x3bdc .. +0x3d00`, sub-atom `0x090 .. 0x1b4`): `ld4` + `tbl` + `shl`/`orr` + SWAR. -/
private theorem step_kg_cbd2S_stageA {onExit : ProcessOutcome → Prop} {pl' : LinkPlacement}
    (rb : MachineRegs) {sp prfHalf : BitVec 64} {dq : Dfrac}
    {u0 u1 u2 u3 : BitVec 128} {oldX8 : BitVec 64}
    {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hsp16 : sp.toNat % 16 = 0)
    (hrb_sp : rb.sp = sp)
    (hrb_x29 : rb.x29 = sp + 0x63a0#64)
    (hrb_x10 : rb.x10 = prfHalf)
    (hcont : ∀ simdA : SimdRegs,
      simdA.v25 = swarLo u0 u1 →
      simdA.v17 = swarHi u0 u1 →
      simdA.v20 = swarHi u0 u1 →
      simdA.v22 = swarLo u2 u3 →
      simdA.v16 = swarHi u2 u3 →
      simdA.v24 = swarHi u2 u3 →
      Reaches onExit (pl'.atomAddr subKgCbd2S.id + 0x1b4#64)
        (CodeAtomLoaded subKgCbd2S pl' ∗
         regsOwn { rb with x5 := sp + 0x7a0#64, x8 := sp + 0x7a0#64, x10 := prfHalf + 64#64,
                           simd := simdA } ∗
         ptsTo prfHalf dq (leBytes128 u0 ++ (leBytes128 u1 ++ (leBytes128 u2 ++ leBytes128 u3))) ∗
         kgCbdCstA sp ∗
         ptsTo (sp + 0x6358#64) .full (leBytes64 rb.x8) ∗ Frame) post) :
    Reaches onExit (pl'.atomAddr subKgCbd2S.id + 0x090#64)
      (CodeAtomLoaded subKgCbd2S pl' ∗ regsOwn rb ∗
       ptsTo prfHalf dq (leBytes128 u0 ++ (leBytes128 u1 ++ (leBytes128 u2 ++ leBytes128 u3))) ∗
       kgCbdCstA sp ∗
       ptsTo (sp + 0x6358#64) .full (leBytes64 oldX8) ∗ Frame) post := by
  let savedX8 := rb.x8
  have hrb : rb = { rb with sp := sp, x29 := sp + 0x63a0#64, x10 := prfHalf, x8 := savedX8 } := by
    rcases rb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    simp_all [savedX8]
  rw [hrb]
  unfold kgCbdCstA
  ntt768_chunk_steps to 0x1b4
  obtain ⟨hr0, hr1, hr2, hr3⟩ := stageA1_reassemble_eq u0 u1 u2 u3
  obtain ⟨hL0, hH0, hN0⟩ := stageB1_swar_eq u0 u1
  obtain ⟨hL1, hH1, hN1⟩ := stageB1_swar_eq u2 u3
  have hd32 : (32 : Nat) = 16 + (16 + 0) := rfl
  have hd48 : (48 : Nat) = 16 + (16 + (16 + 0)) := rfl
  apply bind_regs; intro rb1 hrb1
  have hregs : rb1 = { rb with x5 := sp + 0x7a0#64, x8 := sp + 0x7a0#64,
                               x10 := prfHalf + 64#64, simd := rb1.simd } := by
    rw [hrb1]
    cases rb
    dsimp +zetaDelta only at hrb_sp hrb_x29 ⊢
    rw [hrb_sp, hrb_x29]
    rfl
  rw [hregs]
  refine Reaches.mono_pre ?_ (hcont rb1.simd ?_ ?_ ?_ ?_ ?_ ?_)
  · unfold kgCbdCstA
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

/-- Stage B (`+0x3d00 .. +0x3e80`, sub-atom `0x1b4 .. 0x334`): computes all `16` `coeffRow`s,
executes `st1 { v6.2d, v7.2d }, [sp+0x7a0]`, and sets `cmp x3, #0x200`. -/
private theorem step_kg_cbd2S_stageB {onExit : ProcessOutcome → Prop} {pl' : LinkPlacement}
    (rb : MachineRegs) {sp x3Val : BitVec 64}
    {u0 u1 u2 u3 q790 q7a0a q7a0b q7e0 : BitVec 128}
    {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hsp16 : sp.toNat % 16 = 0)
    (hrb_sp : rb.sp = sp)
    (hrb_x5 : rb.x5 = sp + 0x7a0#64)
    (hrb_x20 : rb.x20 = sp + 0x0950#64)
    (hrb_x3 : rb.x3 = x3Val)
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
      Reaches onExit (pl'.atomAddr subKgCbd2S.id + 0x334#64)
        (CodeAtomLoaded subKgCbd2S pl' ∗
         regsOwn { rb with x5 := (sp + 0x0950#64) + x3Val, x3 := x3Val + 0x100#64,
                           pstate := subPState (x3Val + 0x100#64) 0x200#64, simd := simdB } ∗
         kgCbdCstB sp ∗ kgCbdCst8b0 sp ∗
         ptsTo (sp + 0x790#64) .full
           (leBytes128 (simdZip1_8h (coeffRow u0 u1 0) (coeffRow u0 u1 1))) ∗
         ptsTo (sp + 0x7a0#64) .full
           (leBytes128 (coeffRow u0 u1 4) ++ leBytes128 (coeffRow u0 u1 5)) ∗
         ptsTo (sp + 0x7e0#64) .full
           (leBytes128 (simdTbl2_16b (coeffRow u0 u1 2) (coeffRow u0 u1 3)
             0xfffefffefffefffe11100100fffefffe#128)) ∗
         Frame) post) :
    Reaches onExit (pl'.atomAddr subKgCbd2S.id + 0x1b4#64)
      (CodeAtomLoaded subKgCbd2S pl' ∗ regsOwn rb ∗
       kgCbdCstB sp ∗ kgCbdCst8b0 sp ∗
       ptsTo (sp + 0x790#64) .full (leBytes128 q790) ∗
       ptsTo (sp + 0x7a0#64) .full (leBytes128 q7a0a ++ leBytes128 q7a0b) ∗
       ptsTo (sp + 0x7e0#64) .full (leBytes128 q7e0) ∗ Frame) post := by
  let simdInB : SimdRegs :=
    { rb.simd with
      v25 := swarLo u0 u1
      v17 := swarHi u0 u1
      v20 := swarHi u0 u1
      v22 := swarLo u2 u3
      v16 := swarHi u2 u3
      v24 := swarHi u2 u3 }
  have hrb : rb = { rb with sp := sp, x5 := sp + 0x7a0#64, x20 := sp + 0x0950#64, x3 := x3Val,
                            simd := simdInB } := by
    rcases rb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩⟩
    simp_all [simdInB]
  rw [hrb]
  unfold kgCbdCstB kgCbdCst8b0
  ntt768_chunk_steps to 0x334
  obtain ⟨ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7⟩ := stageB2_rows_eq u0 u1
  obtain ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩ := stageB2_rows_eq u2 u3
  apply bind_regs; intro rb1 hrb1
  have hregs : rb1 = { rb with x5 := (sp + 0x0950#64) + x3Val, x3 := x3Val + 0x100#64,
                               pstate := subPState (x3Val + 0x100#64) 0x200#64,
                               simd := rb1.simd } := by
    rw [hrb1]
    cases rb
    dsimp +zetaDelta only at hrb_sp hrb_x20 ⊢
    rw [hrb_sp, hrb_x20]
    rfl
  rw [hregs]
  refine Reaches.mono_pre ?_ (hcont rb1.simd ?_)
  · unfold kgCbdCstB kgCbdCst8b0
    dsimp +zetaDelta only
    rw [ha0, ha1, ha2, ha3, ha4, ha5]
    sep_cancel
  · subst hrb1
    dsimp +zetaDelta only
    rw [ha0, ha1, ha2, ha3, ha6, ha7, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Stage C (`+0x3e80 .. +0x4120`, sub-atom `0x334 .. 0x5d4`): `8 × 8` `i16` transpose, `ld1`,
`ldur x8`, and `8 × stp q` into `outHalf8 outHalf`. -/
private theorem step_kg_cbd2S_stageC {onExit : ProcessOutcome → Prop} {pl' : LinkPlacement}
    (rb : MachineRegs) {sp outHalf savedX8 : BitVec 64}
    {a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 128}
    {s19 : Scratch19Vals} {gOld : Fin 16 → BitVec 128}
    {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hsp16 : sp.toNat % 16 = 0)
    (hrb_sp : rb.sp = sp)
    (hrb_x29 : rb.x29 = sp + 0x63a0#64)
    (hrb_x8 : rb.x8 = sp + 0x7a0#64)
    (hrb_x5 : rb.x5 = outHalf)
    (hmid : StageBMid rb.simd a0 a1 a2 a3 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7)
    (hcont : ∀ (simdC : SimdRegs) (s19' : Scratch19Vals) (q7e0' : BitVec 128),
      Reaches onExit (pl'.atomAddr subKgCbd2S.id + 0x5d4#64)
        (CodeAtomLoaded subKgCbd2S pl' ∗
         regsOwn { rb with x8 := savedX8, simd := simdC } ∗
         kgCbdCst8b0 sp ∗ kgCbdCstC sp ∗ kgCbdScratch19 sp s19' ∗
         ptsTo (sp + 0x790#64) .full (leBytes128 (simdZip1_8h a0 a1)) ∗
         ptsTo (sp + 0x7a0#64) .full (leBytes128 a4 ++ leBytes128 a5) ∗
         ptsTo (sp + 0x7e0#64) .full (leBytes128 q7e0') ∗
         ptsTo (sp + 0x6358#64) .full (leBytes64 savedX8) ∗
         outHalf8 outHalf (fun k =>
           if hk : k.val < 8 then transposeRow a0 a1 a2 a3 a4 a5 a6 a7 ⟨k.val, hk⟩
           else transposeRow b0 b1 b2 b3 b4 b5 b6 b7 ⟨k.val - 8, by omega⟩) ∗
         Frame) post) :
    Reaches onExit (pl'.atomAddr subKgCbd2S.id + 0x334#64)
      (CodeAtomLoaded subKgCbd2S pl' ∗ regsOwn rb ∗
       kgCbdCst8b0 sp ∗ kgCbdCstC sp ∗ kgCbdScratch19 sp s19 ∗
       ptsTo (sp + 0x790#64) .full (leBytes128 (simdZip1_8h a0 a1)) ∗
       ptsTo (sp + 0x7a0#64) .full (leBytes128 a4 ++ leBytes128 a5) ∗
       ptsTo (sp + 0x7e0#64) .full
         (leBytes128 (simdTbl2_16b a2 a3 0xfffefffefffefffe11100100fffefffe#128)) ∗
       ptsTo (sp + 0x6358#64) .full (leBytes64 savedX8) ∗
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
  have hrb : rb = { rb with sp := sp, x29 := sp + 0x63a0#64, x8 := sp + 0x7a0#64, x5 := outHalf,
                            simd := simdInC } := by
    rcases rb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩⟩
    simp_all [simdInC]
  rw [hrb]
  unfold kgCbdCst8b0 kgCbdCstC kgCbdScratch19 outHalf8
  ntt768_chunk_steps to 0x5d4
  obtain ⟨htA0, htA1, htA2, htA3, htA4, htA5, htA6, htA7⟩ :=
    stageC_transpose_eq a0 a1 a2 a3 a4 a5 a6 a7
  obtain ⟨htB0, htB1, htB2, htB3, htB4, htB5, htB6, htB7⟩ :=
    stageC_transpose_eq b0 b1 b2 b3 b4 b5 b6 b7
  apply bind_regs; intro rb1 hrb1
  have hregs : rb1 = { rb with x8 := savedX8, simd := rb1.simd } := by
    rw [hrb1]
    cases rb
    dsimp +zetaDelta only at hrb_sp hrb_x29 hrb_x5 ⊢
    rw [hrb_sp, hrb_x29, hrb_x5]
  rw [hregs]
  refine Reaches.mono_pre ?_
    (hcont rb1.simd (stageCScratch19 a0 a1 a2 a3 b2 b3 b4 b5 b6 b7)
      (simdTbl2_16b a2 a3 0xfffefffefffefffe11100100fffefffe#128))
  unfold kgCbdCst8b0 kgCbdCstC kgCbdScratch19 stageCScratch19 outHalf8
  dsimp +zetaDelta only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, ↓reduceDIte]
  rw [htA0, htA1, htA2, htA3, htA4, htA5, htA6, htA7,
      htB0, htB1, htB2, htB3, htB4, htB5, htB6, htB7]
  sep_cancel

/-! ## 3. Half-Iteration & Full 128-Byte `cbd2` Composition -/

/-- One 64-byte half-iteration (`iter = 0` or `1`) of `sHat` `cbd2` (`0x090 .. 0x5d4`). -/
private theorem step_kg_cbd2S_iter {onExit : ProcessOutcome → Prop} {pl' : LinkPlacement}
    (rb : MachineRegs) {sp prfHalf outHalf : BitVec 64} {dq : Dfrac}
    {bs : List (BitVec 8)} (hbs : bs.length = 128)
    (iter : Nat) (hiter : iter < 2)
    {x3Val old6358 : BitVec 64}
    {s19 : Scratch19Vals} {q790 q7a0a q7a0b q7e0 : BitVec 128}
    {gOld : Fin 16 → BitVec 128}
    {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hsp16 : sp.toNat % 16 = 0)
    (hrb_sp : rb.sp = sp)
    (hrb_x29 : rb.x29 = sp + 0x63a0#64)
    (hrb_x20 : rb.x20 = sp + 0x0950#64)
    (hrb_x10 : rb.x10 = prfHalf)
    (hrb_x3 : rb.x3 = x3Val)
    (hout : (sp + 0x0950#64) + x3Val = outHalf)
    (hcont : ∀ (simdC : SimdRegs) (s19' : Scratch19Vals) (q790' q7a0a' q7a0b' q7e0' : BitVec 128),
      Reaches onExit (pl'.atomAddr subKgCbd2S.id + 0x5d4#64)
        (CodeAtomLoaded subKgCbd2S pl' ∗
         regsOwn { rb with x5 := outHalf, x3 := x3Val + 0x100#64, x10 := prfHalf + 64#64,
                           pstate := subPState (x3Val + 0x100#64) 0x200#64, simd := simdC } ∗
         kgCbdCstA sp ∗ kgCbdCstB sp ∗ kgCbdCst8b0 sp ∗ kgCbdCstC sp ∗
         kgCbdScratch19 sp s19' ∗
         ptsTo (sp + 0x790#64) .full (leBytes128 q790') ∗
         ptsTo (sp + 0x7a0#64) .full (leBytes128 q7a0a' ++ leBytes128 q7a0b') ∗
         ptsTo (sp + 0x7e0#64) .full (leBytes128 q7e0') ∗
         ptsTo (sp + 0x6358#64) .full (leBytes64 rb.x8) ∗
         ptsTo prfHalf dq
           (leBytes128 (word128OfBytesLE bs (64 * iter)) ++
            (leBytes128 (word128OfBytesLE bs (64 * iter + 16)) ++
             (leBytes128 (word128OfBytesLE bs (64 * iter + 32)) ++
              leBytes128 (word128OfBytesLE bs (64 * iter + 48))))) ∗
         outHalf8 outHalf (fun k => PolyVec128 (neonCbd2Poly16 bs) (cbdIterIdx hiter k)) ∗
         Frame) post) :
    Reaches onExit (pl'.atomAddr subKgCbd2S.id + 0x090#64)
      (CodeAtomLoaded subKgCbd2S pl' ∗ regsOwn rb ∗
       kgCbdCstA sp ∗ kgCbdCstB sp ∗ kgCbdCst8b0 sp ∗ kgCbdCstC sp ∗
       kgCbdScratch19 sp s19 ∗
       ptsTo (sp + 0x790#64) .full (leBytes128 q790) ∗
       ptsTo (sp + 0x7a0#64) .full (leBytes128 q7a0a ++ leBytes128 q7a0b) ∗
       ptsTo (sp + 0x7e0#64) .full (leBytes128 q7e0) ∗
       ptsTo (sp + 0x6358#64) .full (leBytes64 old6358) ∗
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
    (show (CodeAtomLoaded subKgCbd2S pl' ∗ regsOwn rb ∗
           kgCbdCstA sp ∗ kgCbdCstB sp ∗ kgCbdCst8b0 sp ∗ kgCbdCstC sp ∗
           kgCbdScratch19 sp s19 ∗
           ptsTo (sp + 0x790#64) .full (leBytes128 q790) ∗
           ptsTo (sp + 0x7a0#64) .full (leBytes128 q7a0a ++ leBytes128 q7a0b) ∗
           ptsTo (sp + 0x7e0#64) .full (leBytes128 q7e0) ∗
           ptsTo (sp + 0x6358#64) .full (leBytes64 old6358) ∗
           ptsTo prfHalf dq (leBytes128 u0 ++ (leBytes128 u1 ++ (leBytes128 u2 ++ leBytes128 u3))) ∗
           outHalf8 outHalf gOld ∗ Frame) ⊢
          (CodeAtomLoaded subKgCbd2S pl' ∗ regsOwn rb ∗
           ptsTo prfHalf dq (leBytes128 u0 ++ (leBytes128 u1 ++ (leBytes128 u2 ++ leBytes128 u3))) ∗
           kgCbdCstA sp ∗
           ptsTo (sp + 0x6358#64) .full (leBytes64 old6358) ∗
           (kgCbdCstB sp ∗ kgCbdCst8b0 sp ∗ kgCbdCstC sp ∗ kgCbdScratch19 sp s19 ∗
            ptsTo (sp + 0x790#64) .full (leBytes128 q790) ∗
            ptsTo (sp + 0x7a0#64) .full (leBytes128 q7a0a ++ leBytes128 q7a0b) ∗
            ptsTo (sp + 0x7e0#64) .full (leBytes128 q7e0) ∗
            outHalf8 outHalf gOld ∗ Frame)) by dsimp +zetaDelta only; sep_cancel) ?_
  refine step_kg_cbd2S_stageA rb hsp16 hrb_sp hrb_x29 hrb_x10 fun simdA h25 h17 h20 h22 h16 h24 => ?_
  let rbA : MachineRegs :=
    { rb with x5 := sp + 0x7a0#64, x8 := sp + 0x7a0#64, x10 := prfHalf + 64#64, simd := simdA }
  refine Reaches.mono_pre
    (show (CodeAtomLoaded subKgCbd2S pl' ∗ regsOwn rbA ∗
           ptsTo prfHalf dq (leBytes128 u0 ++ (leBytes128 u1 ++ (leBytes128 u2 ++ leBytes128 u3))) ∗
           kgCbdCstA sp ∗ ptsTo (sp + 0x6358#64) .full (leBytes64 rb.x8) ∗
           (kgCbdCstB sp ∗ kgCbdCst8b0 sp ∗ kgCbdCstC sp ∗ kgCbdScratch19 sp s19 ∗
            ptsTo (sp + 0x790#64) .full (leBytes128 q790) ∗
            ptsTo (sp + 0x7a0#64) .full (leBytes128 q7a0a ++ leBytes128 q7a0b) ∗
            ptsTo (sp + 0x7e0#64) .full (leBytes128 q7e0) ∗
            outHalf8 outHalf gOld ∗ Frame)) ⊢
          (CodeAtomLoaded subKgCbd2S pl' ∗ regsOwn rbA ∗
           kgCbdCstB sp ∗ kgCbdCst8b0 sp ∗
           ptsTo (sp + 0x790#64) .full (leBytes128 q790) ∗
           ptsTo (sp + 0x7a0#64) .full (leBytes128 q7a0a ++ leBytes128 q7a0b) ∗
           ptsTo (sp + 0x7e0#64) .full (leBytes128 q7e0) ∗
           (kgCbdCstA sp ∗ kgCbdCstC sp ∗ kgCbdScratch19 sp s19 ∗
            ptsTo (sp + 0x6358#64) .full (leBytes64 rb.x8) ∗
            ptsTo prfHalf dq (leBytes128 u0 ++ (leBytes128 u1 ++ (leBytes128 u2 ++ leBytes128 u3))) ∗
            outHalf8 outHalf gOld ∗ Frame)) by sep_cancel) ?_
  refine step_kg_cbd2S_stageB rbA hsp16 hrb_sp rfl hrb_x20 hrb_x3 h25 h17 h20 h22 h16 h24
    fun simdB hmid => ?_
  let rbB : MachineRegs :=
    { rbA with x5 := (sp + 0x0950#64) + x3Val, x3 := x3Val + 0x100#64,
               pstate := subPState (x3Val + 0x100#64) 0x200#64, simd := simdB }
  refine Reaches.mono_pre
    (show (CodeAtomLoaded subKgCbd2S pl' ∗ regsOwn rbB ∗
           kgCbdCstB sp ∗ kgCbdCst8b0 sp ∗
           ptsTo (sp + 0x790#64) .full
             (leBytes128 (simdZip1_8h (coeffRow u0 u1 0) (coeffRow u0 u1 1))) ∗
           ptsTo (sp + 0x7a0#64) .full
             (leBytes128 (coeffRow u0 u1 4) ++ leBytes128 (coeffRow u0 u1 5)) ∗
           ptsTo (sp + 0x7e0#64) .full
             (leBytes128 (simdTbl2_16b (coeffRow u0 u1 2) (coeffRow u0 u1 3)
               0xfffefffefffefffe11100100fffefffe#128)) ∗
           (kgCbdCstA sp ∗ kgCbdCstC sp ∗ kgCbdScratch19 sp s19 ∗
            ptsTo (sp + 0x6358#64) .full (leBytes64 rb.x8) ∗
            ptsTo prfHalf dq (leBytes128 u0 ++ (leBytes128 u1 ++ (leBytes128 u2 ++ leBytes128 u3))) ∗
            outHalf8 outHalf gOld ∗ Frame)) ⊢
          (CodeAtomLoaded subKgCbd2S pl' ∗ regsOwn rbB ∗
           kgCbdCst8b0 sp ∗ kgCbdCstC sp ∗ kgCbdScratch19 sp s19 ∗
           ptsTo (sp + 0x790#64) .full
             (leBytes128 (simdZip1_8h (coeffRow u0 u1 0) (coeffRow u0 u1 1))) ∗
           ptsTo (sp + 0x7a0#64) .full
             (leBytes128 (coeffRow u0 u1 4) ++ leBytes128 (coeffRow u0 u1 5)) ∗
           ptsTo (sp + 0x7e0#64) .full
             (leBytes128 (simdTbl2_16b (coeffRow u0 u1 2) (coeffRow u0 u1 3)
               0xfffefffefffefffe11100100fffefffe#128)) ∗
           ptsTo (sp + 0x6358#64) .full (leBytes64 rb.x8) ∗
           outHalf8 outHalf gOld ∗
           (kgCbdCstA sp ∗ kgCbdCstB sp ∗
            ptsTo prfHalf dq (leBytes128 u0 ++ (leBytes128 u1 ++ (leBytes128 u2 ++ leBytes128 u3))) ∗
            Frame)) by sep_cancel) ?_
  refine step_kg_cbd2S_stageC rbB hsp16 hrb_sp hrb_x29 rfl hout hmid
    fun simdC s19' q7e0' => ?_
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
      { rb with x5 := outHalf, x3 := x3Val + 0x100#64, x10 := prfHalf + 64#64,
                pstate := subPState (x3Val + 0x100#64) 0x200#64, simd := simdC } := by
    dsimp only [rbB, rbA]
    rcases rb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    simp [hout]
  rw [hrbEq]
  refine Reaches.mono_pre ?_
    (hcont simdC s19' (simdZip1_8h (coeffRow u0 u1 0) (coeffRow u0 u1 1))
      (coeffRow u0 u1 4) (coeffRow u0 u1 5) q7e0')
  dsimp +zetaDelta only
  sep_cancel

/-- Complete 1-iteration `sHat` `cbd2` (`+0x3b4c .. +0x4124`): zeroes `sp + 0x950 .. 0xb50` and
runs both `64`-byte half-iterations to produce `poly32Bytes (PolyVec128 (neonCbd2Poly16 bs))`. -/
private theorem step_kg_cbd2S {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) {sp prfPtr : BitVec 64} {dq : Dfrac}
    {bs : List (BitVec 8)} (hbs : bs.length = 128)
    {s23 zInit : Fin 32 → BitVec 128} {old6358 : BitVec 64}
    {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hsp16 : sp.toNat % 16 = 0)
    (hrb_sp : rb.sp = sp)
    (hrb_x29 : rb.x29 = sp + 0x63a0#64)
    (hrb_x20 : rb.x20 = sp + 0x0950#64)
    (hrb_x4 : rb.x4 = prfPtr)
    (hcont : ∀ (simdOut : SimdRegs) (s23' : Fin 32 → BitVec 128),
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x4124#64)
        (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗
         regsOwn { rb with x2 := rb.x1 + 1#64, x3 := 0x200#64, x5 := sp + 0x0a50#64,
                           x10 := prfPtr + 128#64, pstate := subPState 0x200#64 0x200#64,
                           simd := simdOut } ∗
         kgCbd2CstSlots sp ∗
         ptsTo prfPtr dq bs ∗
         vecSlotsFrom sp .full s23' 0x680 0 23 ∗
         ptsTo (sp + 0x6358#64) .full (leBytes64 rb.x8) ∗
         ptsTo (sp + 0x0950#64) .full (poly32Bytes (PolyVec128 (neonCbd2Poly16 bs))) ∗
         Frame) post) :
    Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x3b4c#64)
      (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ regsOwn rb ∗
       kgCbd2CstSlots sp ∗
       ptsTo prfPtr dq bs ∗
       vecSlotsFrom sp .full s23 0x680 0 23 ∗
       ptsTo (sp + 0x6358#64) .full (leBytes64 old6358) ∗
       vecSlotsFrom sp .full zInit 0x950 0 32 ∗
       Frame) post := by
  refine reaches_enter_named_subAtom (len := 0x5d8) subKgCbd2S rfl kyberKeyGenNeonAtom_len
    (by decide +kernel) fun pl' hlink => ?_
  refine Reaches.mono_pre
    (show (CodeAtomLoaded subKgCbd2S pl' ∗ regsOwn rb ∗ CodeAtomLoaded kyberKeyGenNeonAtom pl ∗
           kgCbd2CstSlots sp ∗ ptsTo prfPtr dq bs ∗ vecSlotsFrom sp .full s23 0x680 0 23 ∗
           ptsTo (sp + 0x6358#64) .full (leBytes64 old6358) ∗
           vecSlotsFrom sp .full zInit 0x950 0 32 ∗ Frame) ⊢
          (CodeAtomLoaded subKgCbd2S pl' ∗ regsOwn rb ∗
           vecSlotsFrom sp .full zInit 0x950 0 32 ∗
           (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ kgCbd2CstSlots sp ∗ ptsTo prfPtr dq bs ∗
            vecSlotsFrom sp .full s23 0x680 0 23 ∗
            ptsTo (sp + 0x6358#64) .full (leBytes64 old6358) ∗ Frame)) by
      sep_cancel) ?_
  refine step_kg_cbd2S_zero rb hsp16 hrb_sp fun simd0 => ?_
  rw [vecSlots32_sp_eq_poly32 sp 0x950 _ (by decide +kernel),
      ptsTo_poly32_eq_two_outHalf8 (sp + 0x0950#64),
      kgCbd2CstSlots_split sp,
      kgVecSlots23_unpack sp s23,
      split128_two64 prfPtr dq hbs]
  let rb0 : MachineRegs := { rb with x2 := rb.x1 + 1#64, x3 := 0#64, x10 := rb.x4, simd := simd0 }
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded subKgCbd2S pl' ∗ regsOwn rb0 ∗
      kgCbdCstA sp ∗ kgCbdCstB sp ∗ kgCbdCst8b0 sp ∗ kgCbdCstC sp ∗
      kgCbdScratch19 sp ⟨s23 0, s23 1, s23 2, s23 3, s23 4, s23 5, s23 6, s23 7, s23 8, s23 9,
        s23 10, s23 11, s23 12, s23 13, s23 14, s23 15, s23 16, s23 20, s23 21⟩ ∗
      ptsTo (sp + 0x790#64) .full (leBytes128 (s23 17)) ∗
      ptsTo (sp + 0x7a0#64) .full (leBytes128 (s23 18) ++ leBytes128 (s23 19)) ∗
      ptsTo (sp + 0x7e0#64) .full (leBytes128 (s23 22)) ∗
      ptsTo (sp + 0x6358#64) .full (leBytes64 old6358) ∗
      ptsTo prfPtr dq
        (leBytes128 (word128OfBytesLE bs (64 * 0)) ++
         (leBytes128 (word128OfBytesLE bs (64 * 0 + 16)) ++
          (leBytes128 (word128OfBytesLE bs (64 * 0 + 32)) ++
           leBytes128 (word128OfBytesLE bs (64 * 0 + 48))))) ∗
      outHalf8 (sp + 0x0950#64) (fun _ => 0#128) ∗
      (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗
       kgCbdCstNtt sp ∗
       ptsTo (prfPtr + 64#64) dq
         (leBytes128 (word128OfBytesLE bs (64 * 1)) ++
          (leBytes128 (word128OfBytesLE bs (64 * 1 + 16)) ++
           (leBytes128 (word128OfBytesLE bs (64 * 1 + 32)) ++
            leBytes128 (word128OfBytesLE bs (64 * 1 + 48))))) ∗
       outHalf8 ((sp + 0x0950#64) + 0x100#64) (fun _ => 0#128) ∗ Frame))
    (by dsimp +zetaDelta only; simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_one, Nat.reduceAdd]; sep_cancel) ?_
  have hlt0 : 0 < 2 := by decide
  have hlt1 : 1 < 2 := by decide
  refine step_kg_cbd2S_iter rb0 hbs 0 hlt0 hsp16 hrb_sp hrb_x29 hrb_x20 hrb_x4 rfl
    (BitVec.add_zero _) fun simd1 s19_1 q790_1 q7a0a_1 q7a0b_1 q7e0_1 => ?_
  ntt768_chunk_steps to 0x090
  let rb1 : MachineRegs :=
    { rb0 with x5 := sp + 0x0950#64, x3 := 0x100#64, x10 := prfPtr + 64#64,
               pstate := subPState 0x100#64 0x200#64, simd := simd1 }
  apply bind_regs; intro rb1' hrb1'
  have hrb1Eq : rb1' = rb1 := by
    rw [hrb1']
    dsimp +zetaDelta only
    cases rb
    simp
  rw [hrb1Eq]
  have hout1 : (sp + 0x0950#64) + 0x100#64 = sp + 0x0a50#64 := by
    rw [BitVec.add_assoc]; rfl
  rw [hout1]
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded subKgCbd2S pl' ∗ regsOwn rb1 ∗
      kgCbdCstA sp ∗ kgCbdCstB sp ∗ kgCbdCst8b0 sp ∗ kgCbdCstC sp ∗
      kgCbdScratch19 sp s19_1 ∗
      ptsTo (sp + 0x790#64) .full (leBytes128 q790_1) ∗
      ptsTo (sp + 0x7a0#64) .full (leBytes128 q7a0a_1 ++ leBytes128 q7a0b_1) ∗
      ptsTo (sp + 0x7e0#64) .full (leBytes128 q7e0_1) ∗
      ptsTo (sp + 0x6358#64) .full (leBytes64 rb0.x8) ∗
      ptsTo (prfPtr + 64#64) dq
        (leBytes128 (word128OfBytesLE bs (64 * 1)) ++
         (leBytes128 (word128OfBytesLE bs (64 * 1 + 16)) ++
          (leBytes128 (word128OfBytesLE bs (64 * 1 + 32)) ++
           leBytes128 (word128OfBytesLE bs (64 * 1 + 48))))) ∗
      outHalf8 (sp + 0x0a50#64) (fun _ => 0#128) ∗
      (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗
       kgCbdCstNtt sp ∗
       ptsTo prfPtr dq
         (leBytes128 (word128OfBytesLE bs (64 * 0)) ++
          (leBytes128 (word128OfBytesLE bs (64 * 0 + 16)) ++
           (leBytes128 (word128OfBytesLE bs (64 * 0 + 32)) ++
            leBytes128 (word128OfBytesLE bs (64 * 0 + 48))))) ∗
       outHalf8 (sp + 0x0950#64)
         (fun k => PolyVec128 (neonCbd2Poly16 bs) (cbdIterIdx hlt0 k)) ∗ Frame))
    (by
      unfold kgCbdCstA kgCbdCstB kgCbdCst8b0 kgCbdCstC kgCbdScratch19 kgCbdCstNtt outHalf8
      sep_cancel) ?_
  refine step_kg_cbd2S_iter rb1 hbs 1 hlt1 hsp16 hrb_sp hrb_x29 hrb_x20 rfl rfl
    hout1 fun simd2 s19_2 q790_2 q7a0a_2 q7a0b_2 q7e0_2 => ?_
  ntt768_chunk_steps to 0x5d8
  have h128 : (prfPtr + 64#64) + 64#64 = prfPtr + 128#64 := by
    rw [BitVec.add_assoc]; rfl
  apply bind_regs; intro rb2' hrb2'
  have hrbFin : rb2' =
      { rb with x2 := rb.x1 + 1#64, x3 := 0x200#64, x5 := sp + 0x0a50#64,
                x10 := prfPtr + 128#64, pstate := subPState 0x200#64 0x200#64, simd := simd2 } := by
    rw [hrb2']
    cases rb
    simp [h128]
  rw [hrbFin]
  refine reaches_exit_named_subAtom subKgCbd2S rfl hlink (endOff := 0x4124) (by decide) ?_
  have hc := hcont simd2 (packScratch23 s19_2 q790_2 q7a0a_2 q7a0b_2 q7e0_2)
  rw [kgCbd2CstSlots_split sp,
      ← kgVecSlots23_pack sp s19_2 q790_2 q7a0a_2 q7a0b_2 q7e0_2,
      ← outHalf8_iters_eq_poly32 (h0 := hlt0) (h1 := hlt1)
          (sp + 0x0950#64) (PolyVec128 (neonCbd2Poly16 bs)),
      hout1,
      split128_two64 prfPtr dq hbs] at hc
  have hx8 : rb1.x8 = rb.x8 := rfl
  rw [hx8]
  refine Reaches.mono_pre ?_ hc
  unfold kgCbdCstA kgCbdCstB kgCbdCst8b0 kgCbdCstC kgCbdScratch19 kgCbdCstNtt outHalf8
  simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_one, Nat.reduceAdd]
  sep_cancel

/-! ## 4. Exported Contract Discharge (`kg_noiseS_cbd_ok`) -/

/-- Discharges `KgNoiseSCbdSpec` (`+0x3b4c → +0x4124`). -/
theorem kg_noiseS_cbd_ok : KgNoiseSCbdSpec := by
  constructor
  intro onExit pl _hpl sp prfPtr outPtr idx dq bs rb R post
    hbs hsp16 _hsp_bnd _hprf_bnd hinv hx1 hx4 hx9 hcont
  dsimp only [kgNoiseSLoopHdrOff, kgNoiseSPostCbdOff] at hcont ⊢
  refine Reaches.mono_pre
    (show (KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗ kgCbd2CstSlots sp ∗ ptsTo prfPtr dq bs ∗
           ptsToUninit (sp + 0x0680#64) 0x0170 ∗ ptsToUninit (sp + 0x0950#64) 0x0200 ∗
           ptsToUninit (sp + 0x6358#64) 8 ∗ R) ⊢
          (ptsToUninit (sp + BitVec.ofNat 64 0x680) (16 * 23) ∗
           (ptsToUninit (sp + BitVec.ofNat 64 0x950) (16 * 32) ∗
            (ptsToUninit (sp + 0x6358#64) 8 ∗
             (KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗ kgCbd2CstSlots sp ∗
              ptsTo prfPtr dq bs ∗ R)))) by sep_cancel) ?_
  refine reaches_with_vecSlots 0x680 23 (by decide) (by decide) fun s23 => ?_
  refine Reaches.mono_pre
    (P' := ptsToUninit (sp + BitVec.ofNat 64 0x950) (16 * 32) ∗
           (ptsToUninit (sp + 0x6358#64) 8 ∗
            vecSlotsFrom sp .full s23 0x680 0 23 ∗
            KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗ kgCbd2CstSlots sp ∗
            ptsTo prfPtr dq bs ∗ R)) (by sep_cancel) ?_
  refine reaches_with_vecSlots 0x950 32 (by decide) (by decide) fun zInit => ?_
  refine Reaches.mono_pre
    (P' := ptsToUninit (sp + 0x6358#64) 8 ∗
           (vecSlotsFrom sp .full zInit 0x950 0 32 ∗
            vecSlotsFrom sp .full s23 0x680 0 23 ∗
            KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗ kgCbd2CstSlots sp ∗
            ptsTo prfPtr dq bs ∗ R)) (by sep_cancel) ?_
  refine reaches_with_uninit64 fun old6358 => ?_
  have hDup : (ptsTo (sp + 0x6358#64) .full (leBytes64 old6358) ∗
      vecSlotsFrom sp .full zInit 0x950 0 32 ∗
      vecSlotsFrom sp .full s23 0x680 0 23 ∗
      KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗ kgCbd2CstSlots sp ∗
      ptsTo prfPtr dq bs ∗ R) ⊢
      (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ regsOwn rb ∗
       kgCbd2CstSlots sp ∗ ptsTo prfPtr dq bs ∗
       vecSlotsFrom sp .full s23 0x680 0 23 ∗
       ptsTo (sp + 0x6358#64) .full (leBytes64 old6358) ∗
       vecSlotsFrom sp .full zInit 0x950 0 32 ∗
       (KyberKeyGenLoadedCtx pl ∗ R)) := by
    have hctx : KyberKeyGenLoadedCtx pl ⊢
        CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ KyberKeyGenLoadedCtx pl := by
      conv => lhs; rw [pers_dup (KyberKeyGenLoadedCtx pl)]
      exact sepConj_mono (ctx_kyberKeyGenNeon pl) (Entails.refl _)
    have h1 : (ptsTo (sp + 0x6358#64) .full (leBytes64 old6358) ∗
        vecSlotsFrom sp .full zInit 0x950 0 32 ∗
        vecSlotsFrom sp .full s23 0x680 0 23 ∗
        KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗ kgCbd2CstSlots sp ∗
        ptsTo prfPtr dq bs ∗ R) ⊢
        (KyberKeyGenLoadedCtx pl ∗
         (regsOwn rb ∗ kgCbd2CstSlots sp ∗ ptsTo prfPtr dq bs ∗
          vecSlotsFrom sp .full s23 0x680 0 23 ∗
          ptsTo (sp + 0x6358#64) .full (leBytes64 old6358) ∗
          vecSlotsFrom sp .full zInit 0x950 0 32 ∗ R)) := by sep_perm
    exact h1.trans ((sepConj_mono hctx (Entails.refl _)).trans (by sep_perm))
  refine Reaches.mono_pre hDup ?_
  refine step_kg_cbd2S rb hbs hsp16 hinv.hsp hinv.hx29 hinv.hx20 hx4 fun simdOut s23' => ?_
  let rb' : MachineRegs :=
    { rb with x2 := rb.x1 + 1#64, x3 := 0x200#64, x5 := sp + 0x0a50#64,
              x10 := prfPtr + 128#64, pstate := subPState 0x200#64 0x200#64, simd := simdOut }
  have hinv' : KgSLoopInv sp (pl.atomAddr zetaAtom.id) rb' := by
    rcases hinv with ⟨hsp, hx29, hx0, hx6, hx7, hx8, hx11, hx12, hx13, hx14, hx15, hx16, hx17,
      hx18, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28, hx30⟩
    exact ⟨hsp, hx29, hx0, hx6, hx7, hx8, hx11, hx12, hx13, hx14, hx15, hx16, hx17,
      hx18, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28, hx30⟩
  have hDrop : (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ regsOwn rb' ∗
      kgCbd2CstSlots sp ∗ ptsTo prfPtr dq bs ∗
      vecSlotsFrom sp .full s23' 0x680 0 23 ∗
      ptsTo (sp + 0x6358#64) .full (leBytes64 rb.x8) ∗
      ptsTo (sp + 0x0950#64) .full (poly32Bytes (PolyVec128 (neonCbd2Poly16 bs))) ∗
      (KyberKeyGenLoadedCtx pl ∗ R)) ⊢
      (vecSlotsFrom sp .full s23' 0x680 0 23 ∗
       (ptsTo (sp + 0x6358#64) .full (leBytes64 rb.x8) ∗
        (KyberKeyGenLoadedCtx pl ∗ regsOwn rb' ∗ kgCbd2CstSlots sp ∗
         ptsTo prfPtr dq bs ∗
         ptsTo (sp + 0x0950#64) .full (poly32Bytes (PolyVec128 (neonCbd2Poly16 bs))) ∗ R))) :=
    Entails.trans (sepConj_elim_right _ _) (by sep_perm)
  refine Reaches.mono_pre hDrop ?_
  refine reaches_restore_vecSlots 0x680 0 23 (by decide) ?_
  refine Reaches.mono_pre
    (P' := ptsTo (sp + 0x6358#64) .full (leBytes64 rb.x8) ∗
           (ptsToUninit (sp + BitVec.ofNat 64 0x680) (16 * 23) ∗
            KyberKeyGenLoadedCtx pl ∗ regsOwn rb' ∗ kgCbd2CstSlots sp ∗
            ptsTo prfPtr dq bs ∗
            ptsTo (sp + 0x0950#64) .full (poly32Bytes (PolyVec128 (neonCbd2Poly16 bs))) ∗ R))
    (by sep_cancel) ?_
  refine reaches_restore_uninit64 ?_
  refine Reaches.mono_pre (by sep_cancel)
    (hcont rb' hinv' hx1 (by simp [rb', hx1]) hx4 hx9)

end LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenNoiseSCbd
