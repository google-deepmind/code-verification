/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenNoiseEBase -- proof-setup: allow-public-import
import ProofLib
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Specifications.CryptoGames.Hash.Keccak
import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdPerm
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdShifts
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768FastStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768FastStep
import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedPolyBase
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttBase
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedCbdBase
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedCbdPure
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNttPure
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNtt8hBase
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNtt42BS
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNttStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNttStep
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNttSSetup
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs

/-!
# `eHat` `cbd2` & Forward NTT (`KyberKeyGenNoiseECbdNtt`)

Verifies the rolled 4-iteration `cbd2` + binomial forward NTT loop for `eHat` (`+0x527c .. +0x69a4`,
`1,482` instructions) in `kyberKeyGenNeonAtom`:
- Reuses pure NEON `cbd2` and binomial NTT lemmas from `FromSeedCbdPure`, `FromSeedCbdBase`,
  `FromSeedNttPure`, `FromSeedNtt8hBase`, and `FromSeedNtt42BS`.
- Slices `+0x527c .. +0x69a4` into relocation-free `subAtom`s (`step_kgE_copy`, `step_kgCbd2E`,
  4-chunk `step_kgNtt8hE`, `step_kgNtt42BE`, and the loop back-edge), stepping with
  `decaps_fast_steps`, `ntt768_chunk_steps`, and `fromseed_ntt_steps`.
- Composes 4 iterations (`nonces 4..7`) into `polyVec4Sep (sp + 0x0950#64) .full eHat16` and
  reclaims all temporary stack slots.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 400000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenNoiseECbdNtt

open Arm64 (PState leBytes64 leBytes128 word64OfBytesLE word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open Carbon (
  Dfrac Entails MachineRegs Reaches SepProp SimdRegs StackBelow
  ptsTo ptsTo_append ptsToUninit regsOwn subPState
)
open Carbon.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open CryptoGames.SHA3 (shake256List)
open CryptoGames.MLKEM (Poly Poly16 zeroPoly polyNtt samplePolyCbd2 sampleVecCbd2)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon22kyber_generate_keypairKj4_Kj600_Kjc60_Kj620_Kj2_Kj80_EB8Atom
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs (
  kyberKeyGenNeonAtom KyberKeyGenPlacement KyberKeyGenLoadedCtx
  ctx_kyberKeyGenNeon ctx_zeta polyVec4Sep Vec4Represents kgCbd2CstSlots
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenNoiseEBase (
  kgNoiseEPostKeccakOff kgNoiseE4Bufs KgNoiseECbdNttSpec
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs simdTbl2_16b
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs (
  zetaAtom vecSlotsFrom vecSlotsFrom_eq_ptsTo vecs128BytesFrom_length
  uninitSlots16 ptsToUninit_eq_uninitSlots16
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase (
  bind_regs reaches_enter_named_subAtom reaches_exit_named_subAtom
  poly32Bytes reaches_with_scratch512 reaches_restore_scratch512
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedPolyBase (
  vecStage8h vecBinomAfter8 vecStage4 vecStage2 vecBarrett simdBarrett_mla_eq
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttBase (
  genSlots16 reaches_with_genSlots16
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedCbdBase (
  stageC_transpose_eq Scratch19Vals packScratch23
  outHalf8 ptsTo_poly32_eq_two_outHalf8 vecSlots32_sp_eq_poly32 split128_two64
  StageBMid word128_q128_0 word128_q128_step word128_q128_single stageCScratch19
  cbdIterIdx outHalf8_iters_eq_poly32
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedCbdPure (
  stageA1_reassemble_eq swarLo swarHi coeffRow stageB1_swar_eq stageB2_rows_eq
  transposeRow transposeRow_coeffRow_eq binomNtt_cbd2_spec
)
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
  cut4334Simd poly32Bytes_nttBinom_cbd2
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNtt8hBase (
  NttSc15 initSc15 packSc15 cut1aSimd cut1aSc15 cut1bSc15 cut2aSimdS cut2aSc15 cut2aOut rzr15
  fm00 fm01 fm02 fm03 fm04 fm05 fm06 fm07 fm08 fm09 fm10 fm11 fm12 fm13 fm14 fm15
  fm16 fm17 fm18 fm19 fm20 fm21 fm22 fm23 fm24 fm25 fm26 fm27 fm28 fm29 fm30 fm31
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNtt42BS (
  poly16SplitPairs poly16SplitPairs_eq_poly32 ptsTo_pair128_eq dup_zeta_slice
  len_zeta_slice4 len_zeta_slice2 bne_0x40_true_of_lt bne_0x80_true_of_lt
  pair_align_bnd stage4_step_pair_eq stage2_step_pair_eq bv64_add_def
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNttStep (
  outPoly32Slots outPoly32Slots_eq_poly32
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNttSSetup (
  sp_uninit_split oct_128_ptsTo rw_sep_at bind_regs_at forget_ptsTo_at
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128 dup8x16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdZip1_8h simdZip2_8h simdTrn1_8h
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd (neonCbd2Poly16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt (neonPolyNttBinomial16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs (shake256List_length)

/-! ## 1. Atom Length, Loop-Invariant GPR Bundle, & Shifted Constant/Scratch Partitions -/

private theorem kyberKeyGenNeonAtom_len : kyberKeyGenNeonAtom.bytes.length = 29396 := by
  decide +kernel

/-- Loop-invariant GPR constants live throughout the 4-iteration `eHat` loop
(`+0x53e0 .. +0x69a4`). -/
private structure KgELoopInv (sp zetaAddr : BitVec 64) (rb : MachineRegs) : Prop where
  hsp  : rb.sp  = sp
  hx29 : rb.x29 = sp + 0x63a0#64
  hx3  : rb.x3  = 0xfbb2#64
  hx4  : rb.x4  = 0xf9be#64
  hx5  : rb.x5  = 0x53be#64
  hx6  : rb.x6  = 0x997e#64
  hx7  : rb.x7  = 0xfd57#64
  hx10 : rb.x10 = 0x019b#64
  hx11 : rb.x11 = 0x229b#64
  hx12 : rb.x12 = 0x6833#64
  hx13 : rb.x13 = 0xf9dd#64
  hx14 : rb.x14 = 0xc0dd#64
  hx15 : rb.x15 = 0xf301#64
  hx16 : rb.x16 = 0x4ebf#64
  hx19 : rb.x19 = zetaAddr
  hx20 : rb.x20 = 0x47fa#64
  hx21 : rb.x21 = sp + 0x5250#64
  hx22 : rb.x22 = 0x9257#64
  hx23 : rb.x23 = 0x03f9#64
  hx24 : rb.x24 = 0x5ef9#64
  hx25 : rb.x25 = 0x02dc#64
  hx26 : rb.x26 = 0xd6dc#64
  hx27 : rb.x27 = 0x0260#64
  hx28 : rb.x28 = 0x2260#64
  hx30 : rb.x30 = 0xf9fa#64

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

private def kgNttScratch15 (sp : BitVec 64) (sc : NttSc15) : SepProp :=
  ptsTo (sp + 0x6f0#64) .full (leBytes128 sc.q00) ∗
  ptsTo (sp + 0x700#64) .full (leBytes128 sc.q01) ∗
  ptsTo (sp + 0x710#64) .full (leBytes128 sc.q02) ∗
  ptsTo (sp + 0x720#64) .full (leBytes128 sc.q03) ∗
  ptsTo (sp + 0x730#64) .full (leBytes128 sc.q04) ∗
  ptsTo (sp + 0x740#64) .full (leBytes128 sc.q05) ∗
  ptsTo (sp + 0x750#64) .full (leBytes128 sc.q06) ∗
  ptsTo (sp + 0x760#64) .full (leBytes128 sc.q07) ∗
  ptsTo (sp + 0x770#64) .full (leBytes128 sc.q08) ∗
  ptsTo (sp + 0x780#64) .full (leBytes128 sc.q09) ∗
  ptsTo (sp + 0x790#64) .full (leBytes128 sc.q10) ∗
  ptsTo (sp + 0x7a0#64) .full (leBytes128 sc.q11) ∗
  ptsTo (sp + 0x7c0#64) .full (leBytes128 sc.q12) ∗
  ptsTo (sp + 0x7d0#64) .full (leBytes128 sc.q13) ∗
  ptsTo (sp + 0x7e0#64) .full (leBytes128 sc.q14)

private def kgNttUnused8 (sp : BitVec 64) (s23 : Fin 32 → BitVec 128) : SepProp :=
  ptsTo (sp + 0x680#64) .full (leBytes128 (s23 0)) ∗
  ptsTo (sp + 0x690#64) .full (leBytes128 (s23 1)) ∗
  ptsTo (sp + 0x6a0#64) .full (leBytes128 (s23 2)) ∗
  ptsTo (sp + 0x6b0#64) .full (leBytes128 (s23 3)) ∗
  ptsTo (sp + 0x6c0#64) .full (leBytes128 (s23 4)) ∗
  ptsTo (sp + 0x6d0#64) .full (leBytes128 (s23 5)) ∗
  ptsTo (sp + 0x6e0#64) .full (leBytes128 (s23 6)) ∗
  ptsTo (sp + 0x7b0#64) .full (leBytes128 (s23 19))

private theorem kgVecSlots23_split_ntt15 (sp : BitVec 64) (s23 : Fin 32 → BitVec 128) :
    vecSlotsFrom sp .full s23 0x680 0 23 =
      (kgNttScratch15 sp (initSc15 s23) ∗ kgNttUnused8 sp s23) := by
  simp only [vecSlotsFrom, Nat.reduceAdd, Nat.reduceMod]
  unfold kgNttScratch15 kgNttUnused8 initSc15
  sep_perm

private theorem kgVecSlots23_unsplit_ntt15 (sp : BitVec 64) (s23 : Fin 32 → BitVec 128)
    (sc : NttSc15) :
    (kgNttScratch15 sp sc ∗ kgNttUnused8 sp s23) =
      vecSlotsFrom sp .full (packSc15 s23 sc) 0x680 0 23 := by
  simp only [vecSlotsFrom, Nat.reduceAdd, Nat.reduceMod]
  unfold kgNttScratch15 kgNttUnused8 packSc15
  sep_perm

/-! ## 2. PRF Buffer Copy & Constant Setup (`+0x527c .. +0x53e0`) -/

private def subKgECopy : CodeAtom :=
  subAtom 99600
    (slice_atom_bytes%
      rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon22kyber_generate_keypairKj4_Kj600_Kjc60_Kj620_Kj2_Kj80_EB8Atom
      0x527c 0x164)

private theorem step_kgE_copy {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) {sp : BitVec 64} {prf4 prf5 prf6 prf7 : List (BitVec 8)}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (_hsp : sp.toNat % 16 = 0)
    (hrsp : rb.sp = sp) (hr19 : rb.x19 = pl.atomAddr zetaAtom.id)
    (hr21 : rb.x21 = sp + 0x5250#64) (hr23 : rb.x23 = sp + 0x0950#64)
    (hr29 : rb.x29 = sp + 0x63a0#64)
    (hp4 : prf4.length = 128) (hp5 : prf5.length = 128)
    (hp6 : prf6.length = 128) (hp7 : prf7.length = 128)
    (hNext : ∀ rbE : MachineRegs,
      KgELoopInv sp (pl.atomAddr zetaAtom.id) rbE →
      rbE.x1 = sp + 0x5bd0#64 → rbE.x17 = 0#64 → rbE.x8 = (sp + 0x0950#64) + 16#64 →
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x53e0#64)
        (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ regsOwn rbE ∗
         ptsTo (sp + 0x5bd0#64) .full prf4 ∗
         ptsTo (sp + 0x5c50#64) .full prf5 ∗
         ptsTo (sp + 0x5cd0#64) .full prf6 ∗
         ptsTo (sp + 0x5d50#64) .full prf7 ∗
         ptsToUninit (sp + 0x5250#64) 0x0080 ∗
         ptsToUninit (sp + 0x5a30#64) 0x0080 ∗
         ptsToUninit (sp + 0x5ab0#64) 0x0080 ∗
         ptsToUninit (sp + 0x5b30#64) 0x0080 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x527c#64)
      (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ regsOwn rb ∗
       ptsToUninit (sp + 0x5bd0#64) 0x0200 ∗
       ptsTo (sp + 0x5250#64) .full prf7 ∗
       ptsTo (sp + 0x5a30#64) .full prf4 ∗
       ptsTo (sp + 0x5ab0#64) .full prf5 ∗
       ptsTo (sp + 0x5b30#64) .full prf6 ∗ R) post := by
  rw [show rb =
      { rb with sp := sp, x19 := pl.atomAddr zetaAtom.id,
                x21 := sp + 0x5250#64, x23 := sp + 0x0950#64, x29 := sp + 0x63a0#64 } by
      cases rb; simp_all]
  refine reaches_enter_named_subAtom (len := 0x164) subKgECopy rfl kyberKeyGenNeonAtom_len
    (by decide +kernel) fun pl' hlink => ?_
  rw [ptsToUninit_eq_uninitSlots16 sp 0x5bd0 32 (by decide),
      oct_128_ptsTo sp 0x5250 .full hp7,
      oct_128_ptsTo sp 0x5a30 .full hp4,
      oct_128_ptsTo sp 0x5ab0 .full hp5,
      oct_128_ptsTo sp 0x5b30 .full hp6]
  dsimp only [uninitSlots16]
  decaps_fast_steps to 0x164
  refine reaches_exit_named_subAtom subKgECopy rfl hlink (endOff := 0x53e0) (by decide) ?_
  refine rw_sep_at (oct_128_ptsTo sp 0x5bd0 .full hp4).symm ?_
  refine rw_sep_at (oct_128_ptsTo sp 0x5c50 .full hp5).symm ?_
  refine rw_sep_at (oct_128_ptsTo sp 0x5cd0 .full hp6).symm ?_
  refine rw_sep_at (oct_128_ptsTo sp 0x5d50 .full hp7).symm ?_
  refine rw_sep_at (oct_128_ptsTo sp 0x5250 .full hp7).symm ?_
  refine rw_sep_at (oct_128_ptsTo sp 0x5a30 .full hp4).symm ?_
  refine rw_sep_at (oct_128_ptsTo sp 0x5ab0 .full hp5).symm ?_
  refine rw_sep_at (oct_128_ptsTo sp 0x5b30 .full hp6).symm ?_
  refine forget_ptsTo_at (addr := sp + 0x5250#64) (bs := prf7) ?_
  refine forget_ptsTo_at (addr := sp + 0x5a30#64) (bs := prf4) ?_
  refine forget_ptsTo_at (addr := sp + 0x5ab0#64) (bs := prf5) ?_
  refine forget_ptsTo_at (addr := sp + 0x5b30#64) (bs := prf6) ?_
  rw [hp4, hp5, hp6, hp7]
  refine bind_regs_at (by sep_cancel; exact Entails.refl _) fun rbEnd hrEnd => ?_
  have hinv : KgELoopInv sp (pl.atomAddr zetaAtom.id) rbEnd := by
    rw [hrEnd]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hx1 : rbEnd.x1 = sp + 0x5bd0#64 := by
    rw [hrEnd]; change (sp + 20480#64) + 3024#64 = sp + 0x5bd0#64; rw [BitVec.add_assoc]; rfl
  have hx17 : rbEnd.x17 = 0#64 := by rw [hrEnd]
  have hx8 : rbEnd.x8 = (sp + 0x0950#64) + 16#64 := by rw [hrEnd]; rfl
  refine Reaches.mono_pre ?_ (hNext rbEnd hinv hx1 hx17 hx8)
  sep_cancel

/-! ## 3. `eHat` 3-Stage NEON `cbd2` Stepper (`+0x53e0 .. +0x59b8`) -/

private def subKgCbd2E : CodeAtom :=
  subAtom 99601
    (slice_atom_bytes%
      rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon22kyber_generate_keypairKj4_Kj600_Kjc60_Kj620_Kj2_Kj80_EB8Atom
      0x53e0 0x5d8)

private theorem step_kgCbd2E_zero {onExit : ProcessOutcome → Prop} {pl' : LinkPlacement}
    (rb : MachineRegs) {sp : BitVec 64} {zInit : Fin 32 → BitVec 128}
    {Frame : SepProp} {post : BitVec 64 → SepProp}
    (_hsp16 : sp.toNat % 16 = 0)
    (hrb_sp : rb.sp = sp)
    (hcont : ∀ simd0 : SimdRegs,
      Reaches onExit (pl'.atomAddr subKgCbd2E.id + 0x090#64)
        (CodeAtomLoaded subKgCbd2E pl' ∗
         regsOwn { rb with x0 := rb.x17 + 1#64, x18 := 0#64, x9 := rb.x1, simd := simd0 } ∗
         vecSlotsFrom sp .full (fun _ => 0#128) 0x5250 0 32 ∗ Frame) post) :
    Reaches onExit (pl'.atomAddr subKgCbd2E.id + 0#64)
      (CodeAtomLoaded subKgCbd2E pl' ∗ regsOwn rb ∗
       vecSlotsFrom sp .full zInit 0x5250 0 32 ∗ Frame) post := by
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

private theorem step_kgCbd2E_stageA {onExit : ProcessOutcome → Prop} {pl' : LinkPlacement}
    (rb : MachineRegs) {sp prfHalf : BitVec 64} {dq : Dfrac}
    {u0 u1 u2 u3 : BitVec 128} {oldX8 : BitVec 64}
    {Frame : SepProp} {post : BitVec 64 → SepProp}
    (_hsp16 : sp.toNat % 16 = 0)
    (hrb_sp : rb.sp = sp)
    (hrb_x29 : rb.x29 = sp + 0x63a0#64)
    (hrb_x9 : rb.x9 = prfHalf)
    (hcont : ∀ simdA : SimdRegs,
      simdA.v25 = swarLo u0 u1 →
      simdA.v17 = swarHi u0 u1 →
      simdA.v20 = swarHi u0 u1 →
      simdA.v22 = swarLo u2 u3 →
      simdA.v16 = swarHi u2 u3 →
      simdA.v24 = swarHi u2 u3 →
      Reaches onExit (pl'.atomAddr subKgCbd2E.id + 0x1b4#64)
        (CodeAtomLoaded subKgCbd2E pl' ∗
         regsOwn { rb with x2 := sp + 0x7a0#64, x8 := sp + 0x7a0#64, x9 := prfHalf + 64#64,
                           simd := simdA } ∗
         ptsTo prfHalf dq (leBytes128 u0 ++ (leBytes128 u1 ++ (leBytes128 u2 ++ leBytes128 u3))) ∗
         kgCbdCstA sp ∗
         ptsTo (sp + 0x6358#64) .full (leBytes64 rb.x8) ∗ Frame) post) :
    Reaches onExit (pl'.atomAddr subKgCbd2E.id + 0x090#64)
      (CodeAtomLoaded subKgCbd2E pl' ∗ regsOwn rb ∗
       ptsTo prfHalf dq (leBytes128 u0 ++ (leBytes128 u1 ++ (leBytes128 u2 ++ leBytes128 u3))) ∗
       kgCbdCstA sp ∗
       ptsTo (sp + 0x6358#64) .full (leBytes64 oldX8) ∗ Frame) post := by
  let savedX8 := rb.x8
  have hrb : rb = { rb with sp := sp, x29 := sp + 0x63a0#64, x9 := prfHalf, x8 := savedX8 } := by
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
  have hregs : rb1 = { rb with x2 := sp + 0x7a0#64, x8 := sp + 0x7a0#64,
                               x9 := prfHalf + 64#64, simd := rb1.simd } := by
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

private theorem step_kgCbd2E_stageB {onExit : ProcessOutcome → Prop} {pl' : LinkPlacement}
    (rb : MachineRegs) {sp x18Val : BitVec 64}
    {u0 u1 u2 u3 q790 q7a0a q7a0b q7e0 : BitVec 128}
    {Frame : SepProp} {post : BitVec 64 → SepProp}
    (_hsp16 : sp.toNat % 16 = 0)
    (hrb_sp : rb.sp = sp)
    (hrb_x2 : rb.x2 = sp + 0x7a0#64)
    (hrb_x21 : rb.x21 = sp + 0x5250#64)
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
      Reaches onExit (pl'.atomAddr subKgCbd2E.id + 0x334#64)
        (CodeAtomLoaded subKgCbd2E pl' ∗
         regsOwn { rb with x2 := (sp + 0x5250#64) + x18Val, x18 := x18Val + 0x100#64,
                           pstate := subPState (x18Val + 0x100#64) 0x200#64, simd := simdB } ∗
         kgCbdCstB sp ∗ kgCbdCst8b0 sp ∗
         ptsTo (sp + 0x790#64) .full
           (leBytes128 (simdZip1_8h (coeffRow u0 u1 0) (coeffRow u0 u1 1))) ∗
         ptsTo (sp + 0x7a0#64) .full
           (leBytes128 (coeffRow u0 u1 4) ++ leBytes128 (coeffRow u0 u1 5)) ∗
         ptsTo (sp + 0x7e0#64) .full
           (leBytes128 (simdTbl2_16b (coeffRow u0 u1 2) (coeffRow u0 u1 3)
             0xfffefffefffefffe11100100fffefffe#128)) ∗
         Frame) post) :
    Reaches onExit (pl'.atomAddr subKgCbd2E.id + 0x1b4#64)
      (CodeAtomLoaded subKgCbd2E pl' ∗ regsOwn rb ∗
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
  have hrb : rb = { rb with sp := sp, x2 := sp + 0x7a0#64, x21 := sp + 0x5250#64, x18 := x18Val,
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
  have hregs : rb1 = { rb with x2 := (sp + 0x5250#64) + x18Val, x18 := x18Val + 0x100#64,
                               pstate := subPState (x18Val + 0x100#64) 0x200#64,
                               simd := rb1.simd } := by
    rw [hrb1]
    cases rb
    dsimp +zetaDelta only at hrb_sp hrb_x21 ⊢
    rw [hrb_sp, hrb_x21]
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

private theorem step_kgCbd2E_stageC {onExit : ProcessOutcome → Prop} {pl' : LinkPlacement}
    (rb : MachineRegs) {sp outHalf savedX8 : BitVec 64}
    {a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 128}
    {s19 : Scratch19Vals} {gOld : Fin 16 → BitVec 128}
    {Frame : SepProp} {post : BitVec 64 → SepProp}
    (_hsp16 : sp.toNat % 16 = 0)
    (hrb_sp : rb.sp = sp)
    (hrb_x29 : rb.x29 = sp + 0x63a0#64)
    (hrb_x8 : rb.x8 = sp + 0x7a0#64)
    (hrb_x2 : rb.x2 = outHalf)
    (hmid : StageBMid rb.simd a0 a1 a2 a3 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7)
    (hcont : ∀ (simdC : SimdRegs) (s19' : Scratch19Vals) (q7e0' : BitVec 128),
      Reaches onExit (pl'.atomAddr subKgCbd2E.id + 0x5d4#64)
        (CodeAtomLoaded subKgCbd2E pl' ∗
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
    Reaches onExit (pl'.atomAddr subKgCbd2E.id + 0x334#64)
      (CodeAtomLoaded subKgCbd2E pl' ∗ regsOwn rb ∗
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
  have hrb : rb = { rb with sp := sp, x29 := sp + 0x63a0#64, x8 := sp + 0x7a0#64, x2 := outHalf,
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
    dsimp +zetaDelta only at hrb_sp hrb_x29 hrb_x2 ⊢
    rw [hrb_sp, hrb_x29, hrb_x2]
  rw [hregs]
  refine Reaches.mono_pre ?_
    (hcont rb1.simd (stageCScratch19 a0 a1 a2 a3 b2 b3 b4 b5 b6 b7)
      (simdTbl2_16b a2 a3 0xfffefffefffefffe11100100fffefffe#128))
  unfold kgCbdCst8b0 kgCbdCstC kgCbdScratch19 stageCScratch19 outHalf8
  dsimp +zetaDelta only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, ↓reduceDIte]
  rw [htA0, htA1, htA2, htA3, htA4, htA5, htA6, htA7,
      htB0, htB1, htB2, htB3, htB4, htB5, htB6, htB7]
  sep_cancel

private theorem step_kgCbd2E_iter {onExit : ProcessOutcome → Prop} {pl' : LinkPlacement}
    (rb : MachineRegs) {sp prfHalf outHalf : BitVec 64} {dq : Dfrac}
    {bs : List (BitVec 8)} (hbs : bs.length = 128)
    (iter : Nat) (hiter : iter < 2)
    {x18Val old6358 : BitVec 64}
    {s19 : Scratch19Vals} {q790 q7a0a q7a0b q7e0 : BitVec 128}
    {gOld : Fin 16 → BitVec 128}
    {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hsp16 : sp.toNat % 16 = 0)
    (hrb_sp : rb.sp = sp)
    (hrb_x29 : rb.x29 = sp + 0x63a0#64)
    (hrb_x21 : rb.x21 = sp + 0x5250#64)
    (hrb_x9 : rb.x9 = prfHalf)
    (hrb_x18 : rb.x18 = x18Val)
    (hout : (sp + 0x5250#64) + x18Val = outHalf)
    (hcont : ∀ (simdC : SimdRegs) (s19' : Scratch19Vals) (q790' q7a0a' q7a0b' q7e0' : BitVec 128),
      Reaches onExit (pl'.atomAddr subKgCbd2E.id + 0x5d4#64)
        (CodeAtomLoaded subKgCbd2E pl' ∗
         regsOwn { rb with x2 := outHalf, x18 := x18Val + 0x100#64, x9 := prfHalf + 64#64,
                           pstate := subPState (x18Val + 0x100#64) 0x200#64, simd := simdC } ∗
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
    Reaches onExit (pl'.atomAddr subKgCbd2E.id + 0x090#64)
      (CodeAtomLoaded subKgCbd2E pl' ∗ regsOwn rb ∗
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
  refine Reaches.mono_pre (by sep_cancel)
    (step_kgCbd2E_stageA rb (u0 := u0) (u1 := u1) (u2 := u2) (u3 := u3)
      hsp16 hrb_sp hrb_x29 hrb_x9
      (Frame := kgCbdCstB sp ∗ kgCbdCst8b0 sp ∗ kgCbdCstC sp ∗ kgCbdScratch19 sp s19 ∗
        ptsTo (sp + 0x790#64) .full (leBytes128 q790) ∗
        ptsTo (sp + 0x7a0#64) .full (leBytes128 q7a0a ++ leBytes128 q7a0b) ∗
        ptsTo (sp + 0x7e0#64) .full (leBytes128 q7e0) ∗
        outHalf8 outHalf gOld ∗ Frame)
      fun simdA h25 h17 h20 h22 h16 h24 => ?_)
  let rbA : MachineRegs :=
    { rb with x2 := sp + 0x7a0#64, x8 := sp + 0x7a0#64, x9 := prfHalf + 64#64, simd := simdA }
  refine Reaches.mono_pre (by sep_cancel)
    (step_kgCbd2E_stageB rbA hsp16 hrb_sp rfl hrb_x21 hrb_x18 h25 h17 h20 h22 h16 h24
      (Frame := kgCbdCstA sp ∗ kgCbdCstC sp ∗ kgCbdScratch19 sp s19 ∗
        ptsTo (sp + 0x6358#64) .full (leBytes64 rb.x8) ∗
        ptsTo prfHalf dq (leBytes128 u0 ++ (leBytes128 u1 ++ (leBytes128 u2 ++ leBytes128 u3))) ∗
        outHalf8 outHalf gOld ∗ Frame)
      fun simdB hmid => ?_)
  let rbB : MachineRegs :=
    { rbA with x2 := (sp + 0x5250#64) + x18Val, x18 := x18Val + 0x100#64,
               pstate := subPState (x18Val + 0x100#64) 0x200#64, simd := simdB }
  refine Reaches.mono_pre (by sep_cancel)
    (step_kgCbd2E_stageC rbB hsp16 hrb_sp hrb_x29 rfl hout hmid
      (Frame := kgCbdCstA sp ∗ kgCbdCstB sp ∗
        ptsTo prfHalf dq (leBytes128 u0 ++ (leBytes128 u1 ++ (leBytes128 u2 ++ leBytes128 u3))) ∗
        Frame)
      fun simdC s19' q7e0' => ?_)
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
      (coeffRow u0 u1 4) (coeffRow u0 u1 5) q7e0')
  dsimp +zetaDelta only
  sep_cancel

private theorem step_kgCbd2E {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) {sp prfPtr : BitVec 64} {dq : Dfrac}
    {bs : List (BitVec 8)} (hbs : bs.length = 128)
    {s23 zInit : Fin 32 → BitVec 128} {old6358 : BitVec 64}
    {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hsp16 : sp.toNat % 16 = 0)
    (hrb_sp : rb.sp = sp)
    (hrb_x29 : rb.x29 = sp + 0x63a0#64)
    (hrb_x21 : rb.x21 = sp + 0x5250#64)
    (hrb_x1 : rb.x1 = prfPtr)
    (hcont : ∀ (simdOut : SimdRegs) (s23' : Fin 32 → BitVec 128),
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x59b8#64)
        (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗
         regsOwn { rb with x0 := rb.x17 + 1#64, x18 := 0x200#64, x2 := sp + 0x5350#64,
                           x9 := prfPtr + 128#64, pstate := subPState 0x200#64 0x200#64,
                           simd := simdOut } ∗
         kgCbd2CstSlots sp ∗
         ptsTo prfPtr dq bs ∗
         vecSlotsFrom sp .full s23' 0x680 0 23 ∗
         ptsTo (sp + 0x6358#64) .full (leBytes64 rb.x8) ∗
         ptsTo (sp + 0x5250#64) .full (poly32Bytes (PolyVec128 (neonCbd2Poly16 bs))) ∗
         Frame) post) :
    Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x53e0#64)
      (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ regsOwn rb ∗
       kgCbd2CstSlots sp ∗
       ptsTo prfPtr dq bs ∗
       vecSlotsFrom sp .full s23 0x680 0 23 ∗
       ptsTo (sp + 0x6358#64) .full (leBytes64 old6358) ∗
       ptsTo (sp + 0x5250#64) .full (poly32Bytes zInit) ∗
       Frame) post := by
  rw [← vecSlots32_sp_eq_poly32 sp 0x5250 zInit (by decide +kernel)]
  refine reaches_enter_named_subAtom (len := 0x5d8) subKgCbd2E rfl kyberKeyGenNeonAtom_len
    (by decide +kernel) fun pl' hlink => ?_
  refine Reaches.mono_pre (by sep_cancel)
    (step_kgCbd2E_zero rb hsp16 hrb_sp
      (Frame := CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ kgCbd2CstSlots sp ∗ ptsTo prfPtr dq bs ∗
        vecSlotsFrom sp .full s23 0x680 0 23 ∗
        ptsTo (sp + 0x6358#64) .full (leBytes64 old6358) ∗ Frame)
      fun simd0 => ?_)
  rw [vecSlots32_sp_eq_poly32 sp 0x5250 _ (by decide +kernel),
      ptsTo_poly32_eq_two_outHalf8 (sp + 0x5250#64),
      kgCbd2CstSlots_split sp,
      kgVecSlots23_unpack sp s23,
      split128_two64 prfPtr dq hbs]
  let rb0 : MachineRegs := { rb with x0 := rb.x17 + 1#64, x18 := 0#64, x9 := rb.x1, simd := simd0 }
  have hlt0 : 0 < 2 := by decide
  have hlt1 : 1 < 2 := by decide
  refine Reaches.mono_pre
    (by dsimp +zetaDelta only; simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_one, Nat.reduceAdd]; sep_cancel)
    (step_kgCbd2E_iter rb0 hbs 0 hlt0 hsp16 hrb_sp hrb_x29 hrb_x21 hrb_x1 rfl
      (BitVec.add_zero _)
      (s19 := ⟨s23 0, s23 1, s23 2, s23 3, s23 4, s23 5, s23 6, s23 7, s23 8, s23 9,
        s23 10, s23 11, s23 12, s23 13, s23 14, s23 15, s23 16, s23 20, s23 21⟩)
      (q790 := s23 17) (q7a0a := s23 18) (q7a0b := s23 19) (q7e0 := s23 22)
      (old6358 := old6358) (gOld := fun _ => 0#128)
      (Frame := CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ kgCbdCstNtt sp ∗
        ptsTo (prfPtr + 64#64) dq
          (leBytes128 (word128OfBytesLE bs (64 * 1)) ++
           (leBytes128 (word128OfBytesLE bs (64 * 1 + 16)) ++
            (leBytes128 (word128OfBytesLE bs (64 * 1 + 32)) ++
             leBytes128 (word128OfBytesLE bs (64 * 1 + 48))))) ∗
        outHalf8 ((sp + 0x5250#64) + 0x100#64) (fun _ => 0#128) ∗ Frame)
      fun simd1 s19_1 q790_1 q7a0a_1 q7a0b_1 q7e0_1 => ?_)
  ntt768_chunk_steps to 0x090
  let rb1 : MachineRegs :=
    { rb0 with x2 := sp + 0x5250#64, x18 := 0x100#64, x9 := prfPtr + 64#64,
               pstate := subPState 0x100#64 0x200#64, simd := simd1 }
  apply bind_regs; intro rb1' hrb1'
  have hrb1Eq : rb1' = rb1 := by
    rw [hrb1']
    dsimp +zetaDelta only
    cases rb
    simp
  rw [hrb1Eq]
  have hout1 : (sp + 0x5250#64) + 0x100#64 = sp + 0x5350#64 := by
    rw [BitVec.add_assoc]; rfl
  rw [hout1]
  refine Reaches.mono_pre
    (by unfold kgCbdCstA kgCbdCstB kgCbdCst8b0 kgCbdCstC kgCbdScratch19 kgCbdCstNtt outHalf8; sep_cancel)
    (step_kgCbd2E_iter rb1 hbs 1 hlt1 hsp16 hrb_sp hrb_x29 hrb_x21 rfl rfl hout1
      (s19 := s19_1) (q790 := q790_1) (q7a0a := q7a0a_1) (q7a0b := q7a0b_1) (q7e0 := q7e0_1)
      (old6358 := rb0.x8) (gOld := fun _ => 0#128)
      (Frame := CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ kgCbdCstNtt sp ∗
        ptsTo prfPtr dq
          (leBytes128 (word128OfBytesLE bs (64 * 0)) ++
           (leBytes128 (word128OfBytesLE bs (64 * 0 + 16)) ++
            (leBytes128 (word128OfBytesLE bs (64 * 0 + 32)) ++
             leBytes128 (word128OfBytesLE bs (64 * 0 + 48))))) ∗
        outHalf8 (sp + 0x5250#64)
          (fun k => PolyVec128 (neonCbd2Poly16 bs) (cbdIterIdx hlt0 k)) ∗ Frame)
      fun simd2 s19_2 q790_2 q7a0a_2 q7a0b_2 q7e0_2 => ?_)
  ntt768_chunk_steps to 0x5d8
  have h128 : (prfPtr + 64#64) + 64#64 = prfPtr + 128#64 := by
    rw [BitVec.add_assoc]; rfl
  apply bind_regs; intro rb2' hrb2'
  have hrbFin : rb2' =
      { rb with x0 := rb.x17 + 1#64, x18 := 0x200#64, x2 := sp + 0x5350#64,
                x9 := prfPtr + 128#64, pstate := subPState 0x200#64 0x200#64, simd := simd2 } := by
    rw [hrb2']
    cases rb
    simp [h128]
  rw [hrbFin]
  refine reaches_exit_named_subAtom subKgCbd2E rfl hlink (endOff := 0x59b8) (by decide) ?_
  have hc := hcont simd2 (packScratch23 s19_2 q790_2 q7a0a_2 q7a0b_2 q7e0_2)
  rw [kgCbd2CstSlots_split sp,
      ← kgVecSlots23_pack sp s19_2 q790_2 q7a0a_2 q7a0b_2 q7e0_2,
      ← outHalf8_iters_eq_poly32 (h0 := hlt0) (h1 := hlt1)
          (sp + 0x5250#64) (PolyVec128 (neonCbd2Poly16 bs)),
      hout1,
      split128_two64 prfPtr dq hbs] at hc
  have hx8 : rb1.x8 = rb.x8 := rfl
  rw [hx8]
  refine Reaches.mono_pre ?_ hc
  unfold kgCbdCstA kgCbdCstB kgCbdCst8b0 kgCbdCstC kgCbdScratch19 kgCbdCstNtt outHalf8
  simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_one, Nat.reduceAdd]
  sep_cancel

/-! ## 4. `eHat` Binomial NTT Layer 7 & Stages `8h` (`+0x59b8 .. +0x6640`) -/

private def subKgNtt8hE1a : CodeAtom :=
  subAtom 99602
    (slice_atom_bytes%
      rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon22kyber_generate_keypairKj4_Kj600_Kjc60_Kj620_Kj2_Kj80_EB8Atom
      0x59b8 0x26c)

private def subKgNtt8hE1b : CodeAtom :=
  subAtom 99603
    (slice_atom_bytes%
      rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon22kyber_generate_keypairKj4_Kj600_Kjc60_Kj620_Kj2_Kj80_EB8Atom
      0x5c24 0x2f8)

private def subKgNtt8hE2a : CodeAtom :=
  subAtom 99604
    (slice_atom_bytes%
      rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon22kyber_generate_keypairKj4_Kj600_Kjc60_Kj620_Kj2_Kj80_EB8Atom
      0x5f1c 0x39c)

private def subKgNtt8hE2b : CodeAtom :=
  subAtom 99605
    (slice_atom_bytes%
      rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon22kyber_generate_keypairKj4_Kj600_Kjc60_Kj620_Kj2_Kj80_EB8Atom
      0x62b8 0x388)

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

private theorem step_kgNtt8hE_1a {onExit : ProcessOutcome → Prop} {pl' : LinkPlacement}
    (rb : MachineRegs) {sp : BitVec 64} {v : Fin 32 → BitVec 128} {sc : NttSc15}
    {Frame : SepProp} {post : BitVec 64 → SepProp}
    (_hsp16 : sp.toNat % 16 = 0)
    (hrb_sp : rb.sp = sp)
    (hcont : ∀ fp1 : BitVec 32,
      Reaches onExit (pl'.atomAddr subKgNtt8hE1a.id + 0x26c#64)
        (CodeAtomLoaded subKgNtt8hE1a pl' ∗
         regsOwn { rb with x18 := 0#64, x9 := 0x0313#64, fpsr := fp1,
                           simd := cut1aSimd (nttS1 v) (nttS2 v) } ∗
         vecSlotsFrom sp .full v 0x5250 0 32 ∗
         kgNttScratch15 sp (cut1aSc15 sc (nttS1 v) (nttS2 v)) ∗ Frame) post) :
    Reaches onExit (pl'.atomAddr subKgNtt8hE1a.id + 0#64)
      (CodeAtomLoaded subKgNtt8hE1a pl' ∗ regsOwn rb ∗
       vecSlotsFrom sp .full v 0x5250 0 32 ∗
       kgNttScratch15 sp sc ∗ Frame) post := by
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
  unfold kgNttScratch15
  fromseed_ntt_steps to 0x26c
  apply bind_regs; intro rb1 hrb1
  have hregs : rb1 = { rb with x18 := 0#64, x9 := 0x0313#64, fpsr := rb1.fpsr,
                               simd := cut1aSimd (nttS1 v) (nttS2 v) } := by
    rw [hrb1]
    cases rb
    dsimp only [cut1aSimd, nttS1, nttS2] at hrb_sp ⊢
    rw [hrb_sp]
    simp only [
      mont_02, add_montMul_comm,
      s1_f00, s1_f01, s1_f02, s1_f03, s1_f04, s1_f05, s1_f08, s1_f09,
      s1_f10, s1_f11, s1_f12, s1_f13, s1_f14, s1_f15, s1_f24, s1_f25,
      s1_f26, s1_f27, s1_f28, s1_f29, s1_f30, s1_f31,
      s2_f00, s2_f01, s2_f02, s2_f03, s2_f09, s2_f11]
  rw [hregs]
  have hc := hcont rb1.fpsr
  dsimp only [kgNttScratch15, cut1aSc15, nttS1, nttS2] at hc
  simp only [vecSlotsFrom, Nat.reduceAdd,
    fm00, fm01, fm02, fm03, fm04, fm05, fm06, fm07, fm08, fm09, fm10, fm11, fm12, fm13, fm14, fm15,
    fm16, fm17, fm18, fm19, fm20, fm21, fm22, fm23, fm24, fm25, fm26, fm27, fm28, fm29, fm30, fm31] at hc
  refine Reaches.mono_pre ?_ hc
  simp only [
    mont_02, add_montMul_comm,
    s1_f00, s1_f01, s1_f02, s1_f06, s1_f07, s1_f08, s1_f09, s1_f10,
    s1_f16, s1_f17, s1_f18, s1_f19, s1_f20, s1_f21, s1_f22, s1_f23,
    s2_f02, s2_f08, s2_f09, s2_f10]
  sep_cancel

private theorem step_kgNtt8hE_1b {onExit : ProcessOutcome → Prop} {pl' : LinkPlacement}
    (rb : MachineRegs) {sp : BitVec 64} {s1 s2 : Fin 32 → BitVec 128} {sc : NttSc15}
    {Frame : SepProp} {post : BitVec 64 → SepProp}
    (_hsp16 : sp.toNat % 16 = 0)
    (hrb_sp : rb.sp = sp)
    (hrb_x9 : rb.x9 = 0x0313#64)
    (hs2 : vecStage8h 8 2 s1 = s2)
    (hsimd : rb.simd = cut1aSimd s1 s2)
    (hcont : ∀ fp1 : BitVec 32,
      Reaches onExit (pl'.atomAddr subKgNtt8hE1b.id + 0x2f8#64)
        (CodeAtomLoaded subKgNtt8hE1b pl' ∗
         regsOwn { rb with x9 := 0xae55#64, fpsr := fp1,
                           simd := cut4334Simd s2 (vecStage8h 4 4 s2) } ∗
         kgNttScratch15 sp (cut1bSc15 s1 s2 (vecStage8h 4 4 s2)) ∗ Frame) post) :
    Reaches onExit (pl'.atomAddr subKgNtt8hE1b.id + 0#64)
      (CodeAtomLoaded subKgNtt8hE1b pl' ∗ regsOwn rb ∗
       kgNttScratch15 sp (cut1aSc15 sc s1 s2) ∗ Frame) post := by
  have hrb : rb =
      ⟨rb.x0, rb.x1, rb.x2, rb.x3, rb.x4, rb.x5, rb.x6, rb.x7,
       rb.x8, 0x0313#64, rb.x10, rb.x11, rb.x12, rb.x13, rb.x14, rb.x15,
       rb.x16, rb.x17, rb.x18, rb.x19, rb.x20, rb.x21, rb.x22, rb.x23,
       rb.x24, rb.x25, rb.x26, rb.x27, rb.x28, rb.x29, rb.x30, sp,
       rb.pstate, rb.fpsr, cut1aSimd s1 s2⟩ := by
    cases rb; dsimp only at hrb_sp hrb_x9 hsimd ⊢; rw [hrb_sp, hrb_x9, hsimd]
  rw [hrb]
  dsimp only [cut1aSimd, kgNttScratch15, cut1aSc15]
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
  dsimp only [kgNttScratch15, cut1bSc15] at hc
  refine Reaches.mono_pre ?_ hc
  simp only [
    mont_02, mont_03, mont_05, add_montMul_comm,
    s2_f12, s2_f18, s2_f24, s2_f25, s2_f26, s2_f27, s2_f30, s2_f31,
    hs2,
    s3_f12]
  sep_cancel

private theorem step_kgNtt8hE_2a {onExit : ProcessOutcome → Prop} {pl' : LinkPlacement}
    (rb : MachineRegs) {sp zetaAddr outPtr : BitVec 64}
    {s1 s2 s3 out0 : Fin 32 → BitVec 128} {Frame : SepProp} {post : BitVec 64 → SepProp}
    (_hsp16 : sp.toNat % 16 = 0)
    (hinv : KgELoopInv sp zetaAddr rb)
    (hs3 : vecStage8h 4 4 s2 = s3)
    (hsimd : rb.simd = cut4334Simd s2 s3)
    (hout : (sp + 0x0950#64) + (rb.x17 <<< 9) = outPtr)
    (hcont : ∀ fp1 : BitVec 32,
      Reaches onExit (pl'.atomAddr subKgNtt8hE2a.id + 0x39c#64)
        (CodeAtomLoaded subKgNtt8hE2a pl' ∗
         regsOwn { rb with x17 := outPtr, x9 := 0xe93d#64, fpsr := fp1,
                           simd := cut2aSimdS s2 s3 (vecStage8h 2 8 s3) } ∗
         kgNttScratch15 sp (cut2aSc15 s2 s3) ∗
         ptsTo outPtr .full (poly32Bytes (cut2aOut out0 (vecStage8h 2 8 s3))) ∗ Frame) post) :
    Reaches onExit (pl'.atomAddr subKgNtt8hE2a.id + 0#64)
      (CodeAtomLoaded subKgNtt8hE2a pl' ∗ regsOwn rb ∗
       kgNttScratch15 sp (cut1bSc15 s1 s2 s3) ∗
       ptsTo outPtr .full (poly32Bytes out0) ∗ Frame) post := by
  rcases hinv with ⟨hsp, hx29, hx3, hx4, hx5, hx6, hx7, hx10, hx11, hx12, hx13, hx14, hx15,
    hx16, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28, hx30⟩
  have hrb : rb =
      ⟨rb.x0, rb.x1, rb.x2, 0xfbb2#64, 0xf9be#64, 0x53be#64, 0x997e#64, 0xfd57#64,
       rb.x8, rb.x9, 0x019b#64, 0x229b#64, 0x6833#64, 0xf9dd#64, 0xc0dd#64, 0xf301#64,
       0x4ebf#64, rb.x17, rb.x18, zetaAddr, 0x47fa#64, sp + 0x5250#64, 0x9257#64,
       0x03f9#64, 0x5ef9#64, 0x02dc#64, 0xd6dc#64, 0x0260#64, 0x2260#64, sp + 0x63a0#64,
       0xf9fa#64, sp, rb.pstate, rb.fpsr, cut4334Simd s2 s3⟩ := by
    cases rb; simp_all
  rw [hrb]
  dsimp only [cut4334Simd, kgNttScratch15, cut1bSc15]
  ntt768_chunk_steps to 0x010
  apply bind_regs; intro rbM hrbM
  have hrbM' : rbM =
      ⟨rb.x0, rb.x1, rb.x2, 0xfbb2#64, 0xf9be#64, 0x53be#64, 0x997e#64, 0xfd57#64,
       rb.x8, 0x6c6e#64, 0x019b#64, 0x229b#64, 0x6833#64, 0xf9dd#64, 0xc0dd#64, 0xf301#64,
       0x4ebf#64, outPtr, rb.x18, zetaAddr, 0x47fa#64, sp + 0x5250#64, 0x9257#64,
       0x03f9#64, 0x5ef9#64, 0x02dc#64, 0xd6dc#64, 0x0260#64, 0x2260#64, sp + 0x63a0#64,
       0xf9fa#64, sp, rb.pstate, rbM.fpsr,
       ⟨rbM.simd.v0, rbM.simd.v1, rbM.simd.v2, rbM.simd.v3, rbM.simd.v4, rbM.simd.v5,
        rbM.simd.v6, rbM.simd.v7, rbM.simd.v8, rbM.simd.v9, rbM.simd.v10, rbM.simd.v11,
        rbM.simd.v12, rbM.simd.v13, rbM.simd.v14, rbM.simd.v15, rbM.simd.v16, rbM.simd.v17,
        rbM.simd.v18, rbM.simd.v19, rbM.simd.v20, rbM.simd.v21, rbM.simd.v22, rbM.simd.v23,
        rbM.simd.v24, rbM.simd.v25, rbM.simd.v26, rbM.simd.v27, rbM.simd.v28, rbM.simd.v29,
        rbM.simd.v30, rbM.simd.v31⟩⟩ := by
    rw [hrbM]
    dsimp only
    simp +zetaDelta only [BitVec.zeroExtend_eq_setWidth, BitVec.reduceSetWidth]
    have hsp0950 : Add.add sp 0x0950#64 = sp + 0x0950#64 := rfl
    rw [hsp0950, hout]
  rw [hrbM']
  rw [hrbM]
  dsimp only
  rw [← outPoly32Slots_eq_poly32 outPtr out0]
  unfold outPoly32Slots
  fromseed_ntt_steps to 0x39c
  apply bind_regs; intro rb1 hrb1
  have hregs : rb1 =
      { rb with x17 := outPtr, x9 := 0xe93d#64, fpsr := rb1.fpsr,
                simd := cut2aSimdS s2 s3 (vecStage8h 2 8 s3) } := by
    rw [hrb1]
    cases rb
    dsimp only [cut2aSimdS] at *
    rw [hsp, hx29, hx3, hx4, hx5, hx6, hx7, hx10, hx11, hx12, hx13, hx14, hx15,
        hx16, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28, hx30]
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
  dsimp only [kgNttScratch15, cut2aSc15] at hc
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

private theorem step_kgNtt8hE_2b {onExit : ProcessOutcome → Prop} {pl' : LinkPlacement}
    (rb : MachineRegs) {sp zetaAddr outPtr : BitVec 64}
    {s2 s3 s4 out0 : Fin 32 → BitVec 128} {Frame : SepProp} {post : BitVec 64 → SepProp}
    (_hsp16 : sp.toNat % 16 = 0)
    (hinv : KgELoopInv sp zetaAddr rb)
    (hrb_x17 : rb.x17 = outPtr)
    (hrb_x9 : rb.x9 = 0xe93d#64)
    (hs3 : vecStage8h 4 4 s2 = s3)
    (hs4 : vecStage8h 2 8 s3 = s4)
    (hsimd : rb.simd = cut2aSimdS s2 s3 s4)
    (hcont : ∀ (fp1 : BitVec 32) (simdEnd : SimdRegs),
      simdEnd.v6 = 0x03020302030203020100010001000100#128 →
      simdEnd.v17 = dup8x16 0x0d01#16 →
      Reaches onExit (pl'.atomAddr subKgNtt8hE2b.id + 0x388#64)
        (CodeAtomLoaded subKgNtt8hE2b pl' ∗
         regsOwn { rb with x9 := rb.x8, fpsr := fp1, simd := simdEnd } ∗
         kgCbdCstNtt sp ∗
         ptsTo outPtr .full (poly32Bytes (vecStage8h 1 16 s4)) ∗ Frame) post) :
    Reaches onExit (pl'.atomAddr subKgNtt8hE2b.id + 0#64)
      (CodeAtomLoaded subKgNtt8hE2b pl' ∗ regsOwn rb ∗
       kgCbdCstNtt sp ∗
       ptsTo outPtr .full (poly32Bytes (cut2aOut out0 s4)) ∗ Frame) post := by
  rcases hinv with ⟨hsp, hx29, hx3, hx4, hx5, hx6, hx7, hx10, hx11, hx12, hx13, hx14, hx15,
    hx16, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28, hx30⟩
  have hrb : rb =
      ⟨rb.x0, rb.x1, rb.x2, 0xfbb2#64, 0xf9be#64, 0x53be#64, 0x997e#64, 0xfd57#64,
       rb.x8, 0xe93d#64, 0x019b#64, 0x229b#64, 0x6833#64, 0xf9dd#64, 0xc0dd#64, 0xf301#64,
       0x4ebf#64, outPtr, rb.x18, zetaAddr, 0x47fa#64, sp + 0x5250#64, 0x9257#64,
       0x03f9#64, 0x5ef9#64, 0x02dc#64, 0xd6dc#64, 0x0260#64, 0x2260#64, sp + 0x63a0#64,
       0xf9fa#64, sp, rb.pstate, rb.fpsr, cut2aSimdS s2 s3 s4⟩ := by
    cases rb; simp_all
  rw [hrb]
  rw [← outPoly32Slots_eq_poly32 outPtr (cut2aOut out0 s4), outPoly32Slots_cut2aOut]
  unfold kgCbdCstNtt
  dsimp only [cut2aSimdS]
  fromseed_ntt_steps to 0x388
  apply bind_regs; intro rb1 hrb1
  have hregs : rb1 = { rb with x9 := rb.x8, fpsr := rb1.fpsr, simd := rb1.simd } := by
    rw [hrb1]
    cases rb
    dsimp only at *
    rw [hsp, hx29, hx3, hx4, hx5, hx6, hx7, hx10, hx11, hx12, hx13, hx14, hx15,
        hx16, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28, hx30, hrb_x17]
  have hv6 : rb1.simd.v6 = 0x03020302030203020100010001000100#128 := by rw [hrb1]
  have hv17 : rb1.simd.v17 = dup8x16 0x0d01#16 := by rw [hrb1]
  rw [hregs]
  have hc := hcont rb1.fpsr rb1.simd hv6 hv17
  rw [← outPoly32Slots_eq_poly32 outPtr (vecStage8h 1 16 s4)] at hc
  unfold kgCbdCstNtt outPoly32Slots at hc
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

private theorem step_kgNtt8hE {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) {sp zetaAddr outPtr : BitVec 64}
    {v s23 out0 : Fin 32 → BitVec 128} {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hsp16 : sp.toNat % 16 = 0)
    (hinv : KgELoopInv sp zetaAddr rb)
    (hout : (sp + 0x0950#64) + (rb.x17 <<< 9) = outPtr)
    (hcont : ∀ (s23' : Fin 32 → BitVec 128) (fpEnd : BitVec 32) (simdEnd : SimdRegs),
      simdEnd.v6 = 0x03020302030203020100010001000100#128 →
      simdEnd.v17 = dup8x16 0x0d01#16 →
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x6640#64)
        (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗
         regsOwn { rb with x17 := outPtr, x18 := 0#64, x9 := rb.x8, fpsr := fpEnd, simd := simdEnd } ∗
         kgCbdCstNtt sp ∗
         ptsTo (sp + 0x5250#64) .full (poly32Bytes v) ∗
         vecSlotsFrom sp .full s23' 0x680 0 23 ∗
         ptsTo outPtr .full (poly32Bytes (vecBinomAfter8 v)) ∗ Frame) post) :
    Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x59b8#64)
      (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ regsOwn rb ∗
       kgCbdCstNtt sp ∗
       ptsTo (sp + 0x5250#64) .full (poly32Bytes v) ∗
       vecSlotsFrom sp .full s23 0x680 0 23 ∗
       ptsTo outPtr .full (poly32Bytes out0) ∗ Frame) post := by
  rw [← vecSlots32_sp_eq_poly32 sp 0x5250 v (by decide +kernel),
      kgVecSlots23_split_ntt15 sp s23]
  refine reaches_enter_named_subAtom (len := 0x26c) subKgNtt8hE1a rfl kyberKeyGenNeonAtom_len
    (by decide +kernel) fun pl1 hlink1 => ?_
  refine Reaches.mono_pre (by sep_perm)
    (step_kgNtt8hE_1a rb (v := v) (sc := initSc15 s23) hsp16 hinv.hsp
      (Frame := CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ kgCbdCstNtt sp ∗
        kgNttUnused8 sp s23 ∗ ptsTo outPtr .full (poly32Bytes out0) ∗ Frame)
      fun fp1 => ?_)
  refine reaches_exit_named_subAtom subKgNtt8hE1a rfl hlink1 (endOff := 0x5c24) (by decide) ?_
  refine reaches_enter_named_subAtom (len := 0x2f8) subKgNtt8hE1b rfl kyberKeyGenNeonAtom_len
    (by decide +kernel) fun pl2 hlink2 => ?_
  let rb1b : MachineRegs :=
    { rb with x18 := 0#64, x9 := 0x0313#64, fpsr := fp1, simd := cut1aSimd (nttS1 v) (nttS2 v) }
  refine Reaches.mono_pre (by sep_perm)
    (step_kgNtt8hE_1b rb1b (s1 := nttS1 v) (s2 := nttS2 v) (sc := initSc15 s23) hsp16 hinv.hsp rfl rfl rfl
      (Frame := CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ vecSlotsFrom sp .full v 0x5250 0 32 ∗
        kgCbdCstNtt sp ∗ kgNttUnused8 sp s23 ∗ ptsTo outPtr .full (poly32Bytes out0) ∗ Frame)
      fun fp2 => ?_)
  refine reaches_exit_named_subAtom subKgNtt8hE1b rfl hlink2 (endOff := 0x5f1c) (by decide) ?_
  let rb2a : MachineRegs :=
    { rb with x18 := 0#64, x9 := 0xae55#64, fpsr := fp2, simd := cut4334Simd (nttS2 v) (nttS3 v) }
  change Reaches onExit _ (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ regsOwn rb2a ∗ _) post
  have hinv2a : KgELoopInv sp zetaAddr rb2a :=
    ⟨hinv.hsp, hinv.hx29, hinv.hx3, hinv.hx4, hinv.hx5, hinv.hx6, hinv.hx7, hinv.hx10, hinv.hx11,
     hinv.hx12, hinv.hx13, hinv.hx14, hinv.hx15, hinv.hx16, hinv.hx19, hinv.hx20, hinv.hx21,
     hinv.hx22, hinv.hx23, hinv.hx24, hinv.hx25, hinv.hx26, hinv.hx27, hinv.hx28, hinv.hx30⟩
  refine reaches_enter_named_subAtom (len := 0x39c) subKgNtt8hE2a rfl kyberKeyGenNeonAtom_len
    (by decide +kernel) fun pl3 hlink3 => ?_
  refine Reaches.mono_pre ?_
    (step_kgNtt8hE_2a rb2a (s1 := nttS1 v) (s2 := nttS2 v) (s3 := nttS3 v) (out0 := out0)
      (Frame := CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ vecSlotsFrom sp .full v 0x5250 0 32 ∗
        kgCbdCstNtt sp ∗ kgNttUnused8 sp s23 ∗ Frame) hsp16 hinv2a rfl rfl hout fun fp3 => ?_)
  · dsimp only [nttS3]; sep_cancel
  refine reaches_exit_named_subAtom subKgNtt8hE2a rfl hlink3 (endOff := 0x62b8) (by decide) ?_
  let rb2b : MachineRegs :=
    { rb with x17 := outPtr, x18 := 0#64, x9 := 0xe93d#64, fpsr := fp3,
              simd := cut2aSimdS (nttS2 v) (nttS3 v) (nttS4 v) }
  change Reaches onExit _ (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ regsOwn rb2b ∗ _) post
  have hinv2b : KgELoopInv sp zetaAddr rb2b :=
    ⟨hinv.hsp, hinv.hx29, hinv.hx3, hinv.hx4, hinv.hx5, hinv.hx6, hinv.hx7, hinv.hx10, hinv.hx11,
     hinv.hx12, hinv.hx13, hinv.hx14, hinv.hx15, hinv.hx16, hinv.hx19, hinv.hx20, hinv.hx21,
     hinv.hx22, hinv.hx23, hinv.hx24, hinv.hx25, hinv.hx26, hinv.hx27, hinv.hx28, hinv.hx30⟩
  refine reaches_enter_named_subAtom (len := 0x388) subKgNtt8hE2b rfl kyberKeyGenNeonAtom_len
    (by decide +kernel) fun pl4 hlink4 => ?_
  refine Reaches.mono_pre ?_
    (step_kgNtt8hE_2b rb2b (s2 := nttS2 v) (s3 := nttS3 v) (s4 := nttS4 v) (out0 := out0)
      (Frame := CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ vecSlotsFrom sp .full v 0x5250 0 32 ∗
        (kgNttScratch15 sp (cut2aSc15 (nttS2 v) (nttS3 v)) ∗ kgNttUnused8 sp s23) ∗ Frame)
      hsp16 hinv2b rfl rfl rfl rfl rfl fun fp4 simdEnd hv6 hv17 => ?_)
  · dsimp only [nttS4]; sep_cancel
  refine reaches_exit_named_subAtom subKgNtt8hE2b rfl hlink4 (endOff := 0x6640) (by decide) ?_
  change Reaches onExit _
    (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗
     regsOwn { rb with x17 := outPtr, x18 := 0#64, x9 := rb.x8, fpsr := fp4, simd := simdEnd } ∗ _) post
  have hc := hcont (packSc15 s23 (cut2aSc15 (nttS2 v) (nttS3 v))) fp4 simdEnd hv6 hv17
  rw [← vecSlots32_sp_eq_poly32 sp 0x5250 v (by decide +kernel),
      ← kgVecSlots23_unsplit_ntt15 sp s23 (cut2aSc15 (nttS2 v) (nttS3 v))] at hc
  refine Reaches.mono_pre ?_ hc
  dsimp only [vecBinomAfter8, nttS1, nttS2, nttS3, nttS4]
  sep_cancel

/-! ## 5. `eHat` Stage 4, Stage 2, & Barrett (`+0x6640 .. +0x69a0`) -/

private def subKgStage4E : CodeAtom :=
  subAtom 99606
    (slice_atom_bytes%
      rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon22kyber_generate_keypairKj4_Kj600_Kjc60_Kj620_Kj2_Kj80_EB8Atom
      0x6640 0x060)

private def subKgStage2SetupE : CodeAtom :=
  subAtom 99607
    (slice_atom_bytes%
      rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon22kyber_generate_keypairKj4_Kj600_Kjc60_Kj620_Kj2_Kj80_EB8Atom
      0x66a0 0x00c)

private def subKgStage2E : CodeAtom :=
  subAtom 99608
    (slice_atom_bytes%
      rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon22kyber_generate_keypairKj4_Kj600_Kjc60_Kj620_Kj2_Kj80_EB8Atom
      0x66ac 0x058)

private def subKgBarrettE : CodeAtom :=
  subAtom 99609
    (slice_atom_bytes%
      rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon22kyber_generate_keypairKj4_Kj600_Kjc60_Kj620_Kj2_Kj80_EB8Atom
      0x6704 0x29c)

private def kgERegs (rb0 : MachineRegs) (sp zetaAddr x2v x9v x18v : BitVec 64)
    (pst : PState) (fp : BitVec 32) (sr : SimdRegs) : MachineRegs :=
  ⟨rb0.x0, rb0.x1, x2v, 0xfbb2#64, 0xf9be#64, 0x53be#64, 0x997e#64, 0xfd57#64,
   rb0.x8, x9v, 0x019b#64, 0x229b#64, 0x6833#64, 0xf9dd#64, 0xc0dd#64, 0xf301#64,
   0x4ebf#64, rb0.x17, x18v, zetaAddr, 0x47fa#64, sp + 0x5250#64, 0x9257#64,
   0x03f9#64, 0x5ef9#64, 0x02dc#64, 0xd6dc#64, 0x0260#64, 0x2260#64, sp + 0x63a0#64,
   0xf9fa#64, sp, pst, fp, sr⟩

private theorem readReg64_gpr_9 (rb : MachineRegs) : rb.readReg64 (Arm64.Reg.gpr 9#5) = rb.x9 := rfl
private theorem readReg64_gpr_18 (rb : MachineRegs) : rb.readReg64 (Arm64.Reg.gpr 18#5) = rb.x18 := rfl

private theorem step_kgStage4E_body {onExit : ProcessOutcome → Prop} {pl pl' : LinkPlacement}
    (rb0 : MachineRegs) {sp outPtr x2v : BitVec 64}
    {pst0 : PState} {fp0 : BitVec 32} {sr0 : SimdRegs}
    (u : Fin 32 → BitVec 128) {b : Nat} {R : SepProp} {post : BitVec 64 → SepProp}
    (hb : b < 16) (_hsp16 : sp.toNat % 16 = 0) (hout16 : outPtr.toNat % 16 = 0)
    (hz_bnd : (pl.atomAddr zetaAtom.id).toNat + 256 ≤ 2 ^ 64)
    (hout_bnd : outPtr.toNat + 512 ≤ 2 ^ 64)
    (hv6 : sr0.v6 = 0x03020302030203020100010001000100#128)
    (hv17 : sr0.v17 = dup8x16 0x0d01#16)
    (hNext : ∀ (x2' : BitVec 64) (fp1 : BitVec 32) (sr1 : SimdRegs),
      sr1.v0 = dup8x16 0xf301#16 → sr1.v6 = sr0.v6 → sr1.v17 = sr0.v17 →
      Reaches onExit (pl'.atomAddr subKgStage4E.id + 0x05c#64)
        (CodeAtomLoaded subKgStage4E pl' ∗
         regsOwn (kgERegs rb0 sp (pl.atomAddr zetaAtom.id) x2'
           ((outPtr + BitVec.ofNat 64 (32 * (b + 1))) + 16#64)
           (BitVec.ofNat 64 (4 * (b + 1)))
           (subPState (BitVec.ofNat 64 (4 * b) + 4#64) 0x40#64) fp1 sr1) ∗
         RODataAtomLoaded zetaAtom pl ∗
         ptsTo (outPtr + BitVec.ofNat 64 (32 * b)) .full
           (leBytes128 (vecStage4 u ⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩)) ∗
         ptsTo (outPtr + BitVec.ofNat 64 (32 * b + 16)) .full
           (leBytes128 (vecStage4 u ⟨(2 * b + 1) % 32, Nat.mod_lt _ (by decide)⟩)) ∗ R) post) :
    Reaches onExit (pl'.atomAddr subKgStage4E.id + 0#64)
      (CodeAtomLoaded subKgStage4E pl' ∗
       regsOwn (kgERegs rb0 sp (pl.atomAddr zetaAtom.id) x2v
         ((outPtr + BitVec.ofNat 64 (32 * b)) + 16#64)
         (BitVec.ofNat 64 (4 * b)) pst0 fp0 sr0) ∗
       RODataAtomLoaded zetaAtom pl ∗
       ptsTo (outPtr + BitVec.ofNat 64 (32 * b)) .full
         (leBytes128 (u ⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩)) ∗
       ptsTo (outPtr + BitVec.ofNat 64 (32 * b + 16)) .full
         (leBytes128 (u ⟨(2 * b + 1) % 32, Nat.mod_lt _ (by decide)⟩)) ∗ R) post := by
  have hzSub : (64 + 4 * b) + 4 ≤ 256 := by omega
  have hzAddr : pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (64 + 4 * b) =
      (pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (4 * b)) + 64#64 := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hp16 : outPtr + BitVec.ofNat 64 (32 * b + 16) = (outPtr + BitVec.ofNat 64 (32 * b)) + 16#64 := by
    simp only [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
  have hx18_next : BitVec.ofNat 64 (4 * b) + 4#64 = BitVec.ofNat 64 (4 * (b + 1)) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hx9_step : ((outPtr + BitVec.ofNat 64 (32 * b)) + 16#64) + 32#64 =
      (outPtr + BitVec.ofNat 64 (32 * (b + 1))) + 16#64 := by
    simp only [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have _hzLen := len_zeta_slice4 hb
  refine Reaches.mono_pre
    (Carbon.sepConj_mono_right (CodeAtomLoaded subKgStage4E pl')
      (Carbon.sepConj_mono_right _ (Carbon.sepConj_mono_left _ (dup_zeta_slice hzSub)))) ?_
  rw [Carbon.sepConj_assoc (RODataAtomLoaded zetaAtom pl),
      hzAddr, hp16, ← Carbon.sepConj_assoc (ptsTo (outPtr + BitVec.ofNat 64 (32 * b)) _ _),
      ptsTo_pair128_eq]
  have ⟨hpa_align, hpa_bnd⟩ := pair_align_bnd hb hout16 hout_bnd
  have hza_bnd : ((pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (4 * b)) + 64#64).toNat + 4 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add_of_lt (by
          rw [BitVec.toNat_add_of_lt (by simp [BitVec.toNat_ofNat]; omega)]
          simp [BitVec.toNat_ofNat]; omega)]
    rw [BitVec.toNat_add_of_lt (by simp [BitVec.toNat_ofNat]; omega)]
    simp [BitVec.toNat_ofNat]; omega
  generalize hpa_def : outPtr + BitVec.ofNat 64 (32 * b) = pairAddr at hpa_align hpa_bnd ⊢
  generalize hzOff_def : BitVec.ofNat 64 (4 * b) = zOff at hza_bnd ⊢
  rcases sr0 with ⟨v0, v1, v2, v3, v4, v5, rv6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
    v16, rv17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩
  dsimp only [kgERegs] at hv6 hv17 ⊢
  rw [show ∀ a d : BitVec 64, (a + d) + 64#64 = Add.add a d + 64#64 from fun _ _ => rfl]
  ntt768_chunk_steps (chunk := 32, maxChunks := 2, latch := false) to 0x05c
  rw [show ∀ a d : BitVec 64, Add.add a d + 64#64 = (a + d) + 64#64 from fun _ _ => rfl]
  subst hpa_def hzOff_def
  simp only [rzr15, readReg64_gpr_18, show BitVec.truncate 16 0xf301#64 = 0xf301#16 from rfl]
  have ⟨hLo, hHi⟩ := stage4_step_pair_eq u hb hv6 hv17
  apply bind_regs; intro rbCur hrbCur
  have hrb : rbCur = kgERegs rb0 sp (pl.atomAddr zetaAtom.id) rbCur.x2
      ((outPtr + BitVec.ofNat 64 (32 * (b + 1))) + 16#64)
      (BitVec.ofNat 64 (4 * (b + 1)))
      (subPState (BitVec.ofNat 64 (4 * b) + 4#64) 0x40#64) rbCur.fpsr rbCur.simd := by
    rw [hrbCur]; dsimp only [kgERegs]; simp only [bv64_add_def, hx18_next, hx9_step]
  have hv0' : rbCur.simd.v0 = dup8x16 0xf301#16 := by rw [hrbCur]
  have hv6' : rbCur.simd.v6 = rv6 := by rw [hrbCur]
  have hv17' : rbCur.simd.v17 = rv17 := by rw [hrbCur]
  refine Reaches.mono_pre ?_ (hNext rbCur.x2 rbCur.fpsr rbCur.simd hv0' hv6' hv17')
  rw [hrb, hLo, hHi, ← ptsTo_pair128_eq, ← hp16]
  refine Entails.trans ?_ (Carbon.sepConj_elim_right
    (ptsTo ((pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (4 * b)) + 64#64) .discarded
      ((zetaAtom.bytes.drop (64 + 4 * b)).take 4)) _)
  sep_perm

private theorem step_kgStage4E_loop {onExit : ProcessOutcome → Prop} {pl pl' : LinkPlacement}
    (rb0 : MachineRegs) {sp outPtr : BitVec 64} (u : Fin 32 → BitVec 128)
    (hsp16 : sp.toNat % 16 = 0) (hout16 : outPtr.toNat % 16 = 0)
    (hz_bnd : (pl.atomAddr zetaAtom.id).toNat + 256 ≤ 2 ^ 64)
    (hout_bnd : outPtr.toNat + 512 ≤ 2 ^ 64) :
    ∀ (rem b : Nat) {x2v : BitVec 64} {pst0 : PState} {fp0 : BitVec 32} {sr0 : SimdRegs}
      {R : SepProp} {post : BitVec 64 → SepProp},
      b + rem = 16 → rem > 0 →
      sr0.v6 = 0x03020302030203020100010001000100#128 →
      sr0.v17 = dup8x16 0x0d01#16 →
      (∀ (x2' : BitVec 64) (pst' : PState) (fp1 : BitVec 32) (sr1 : SimdRegs),
        sr1.v0 = dup8x16 0xf301#16 → sr1.v17 = dup8x16 0x0d01#16 →
        Reaches onExit (pl'.atomAddr subKgStage4E.id + 0x060#64)
          (CodeAtomLoaded subKgStage4E pl' ∗
           regsOwn (kgERegs rb0 sp (pl.atomAddr zetaAtom.id) x2'
             ((outPtr + 512#64) + 16#64) 0x40#64 pst' fp1 sr1) ∗
           RODataAtomLoaded zetaAtom pl ∗
           poly16SplitPairs outPtr (vecStage4 u) b rem ∗ R) post) →
      Reaches onExit (pl'.atomAddr subKgStage4E.id + 0#64)
        (CodeAtomLoaded subKgStage4E pl' ∗
         regsOwn (kgERegs rb0 sp (pl.atomAddr zetaAtom.id) x2v
           ((outPtr + BitVec.ofNat 64 (32 * b)) + 16#64)
           (BitVec.ofNat 64 (4 * b)) pst0 fp0 sr0) ∗
         RODataAtomLoaded zetaAtom pl ∗
         poly16SplitPairs outPtr u b rem ∗ R) post := by
  intro rem; induction rem with
  | zero => intro _ _ _ _ _ _ _ _ hgt; omega
  | succ rem ih =>
    intro b x2v pst0 fp0 sr0 R post hsum _ hv6 hv17 hDone
    cases rem with
    | zero =>
      have hb15 : b = 15 := by omega
      subst hb15; dsimp only [poly16SplitPairs]; simp only [Carbon.sepConj_emp]
      refine Reaches.mono_pre (by sep_perm)
        (step_kgStage4E_body rb0 u (b := 15) (x2v := x2v) (pst0 := pst0) (fp0 := fp0) (sr0 := sr0)
          (R := R) (by decide) hsp16 hout16 hz_bnd hout_bnd hv6 hv17 fun x2' fp1 sr1 hv0 _ hv17' => ?_)
      dsimp only [kgERegs]; sym_branch _hbr
      refine Reaches.mono_pre ?_ (hDone x2' (subPState 0x40#64 0x40#64) fp1 sr1 hv0 (hv17'.trans hv17))
      dsimp only [kgERegs, poly16SplitPairs]; simp only [Carbon.sepConj_emp]; sep_perm
    | succ rem' =>
      have hb : b < 16 := by omega
      have hlt16 : b + 1 < 16 := by omega
      refine Reaches.mono_pre ?_
        (step_kgStage4E_body rb0 u (b := b) (x2v := x2v) (pst0 := pst0) (fp0 := fp0) (sr0 := sr0)
          (R := poly16SplitPairs outPtr u (b + 1) (rem' + 1) ∗ R)
          hb hsp16 hout16 hz_bnd hout_bnd hv6 hv17 fun x2' fp1 sr1 _ hv6' hv17' => ?_)
      · dsimp only [poly16SplitPairs]; sep_perm
      cases sr1; dsimp only [kgERegs]; sym_branch hbr
      · refine Reaches.mono_pre ?_
          (ih (b + 1) (x2v := x2') (pst0 := subPState (BitVec.ofNat 64 (4 * b) + 4#64) 0x40#64)
            (fp0 := fp1)
            (R := ptsTo (outPtr + BitVec.ofNat 64 (32 * b)) .full
                (leBytes128 (vecStage4 u ⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩)) ∗
              ptsTo (outPtr + BitVec.ofNat 64 (32 * b + 16)) .full
                (leBytes128 (vecStage4 u ⟨(2 * b + 1) % 32, Nat.mod_lt _ (by decide)⟩)) ∗ R)
            (by omega) (by omega) (hv6'.trans hv6) (hv17'.trans hv17) fun x2'' pst'' fp2 sr2 hv0_2 hv17_2 => ?_)
        · dsimp only [kgERegs]; sep_perm
        refine Reaches.mono_pre ?_ (hDone x2'' pst'' fp2 sr2 hv0_2 hv17_2)
        dsimp only [poly16SplitPairs]; sep_perm
      · rw [bne_0x40_true_of_lt hlt16] at hbr; cases hbr

private theorem step_kgStage2SetupE {onExit : ProcessOutcome → Prop} {pl' : LinkPlacement}
    (rb0 : MachineRegs) {sp zetaAddr x2v x9v x18v : BitVec 64}
    {pst0 : PState} {fp0 : BitVec 32} {sr0 : SimdRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (_hsp16 : sp.toNat % 16 = 0)
    (hNext : Reaches onExit (pl'.atomAddr subKgStage2SetupE.id + 0x00c#64)
      (CodeAtomLoaded subKgStage2SetupE pl' ∗
       regsOwn (kgERegs rb0 sp zetaAddr x2v 0#64 rb0.x8 pst0 fp0
         { sr0 with v6 := 0x07060706030203020504050401000100#128 }) ∗
       kgCbdCstNtt sp ∗ R) post) :
    Reaches onExit (pl'.atomAddr subKgStage2SetupE.id + 0#64)
      (CodeAtomLoaded subKgStage2SetupE pl' ∗
       regsOwn (kgERegs rb0 sp zetaAddr x2v x9v x18v pst0 fp0 sr0) ∗
       kgCbdCstNtt sp ∗ R) post := by
  rcases sr0 with ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
    v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩
  unfold kgCbdCstNtt kgERegs
  fromseed_ntt_steps to 0x00c
  unfold kgCbdCstNtt kgERegs at hNext
  refine Reaches.mono_pre (by sep_perm) hNext

private theorem step_kgStage2E_body {onExit : ProcessOutcome → Prop} {pl pl' : LinkPlacement}
    (rb0 : MachineRegs) {sp outPtr x2v : BitVec 64}
    {pst0 : PState} {fp0 : BitVec 32} {sr0 : SimdRegs}
    (v : Fin 32 → BitVec 128) {b : Nat} {R : SepProp} {post : BitVec 64 → SepProp}
    (hb : b < 16) (_hsp16 : sp.toNat % 16 = 0) (hout16 : outPtr.toNat % 16 = 0)
    (hz_bnd : (pl.atomAddr zetaAtom.id).toNat + 256 ≤ 2 ^ 64)
    (hout_bnd : outPtr.toNat + 512 ≤ 2 ^ 64)
    (hv0 : sr0.v0 = dup8x16 0xf301#16)
    (hv6 : sr0.v6 = 0x07060706030203020504050401000100#128)
    (hv17 : sr0.v17 = dup8x16 0x0d01#16)
    (hNext : ∀ (x2' : BitVec 64) (fp1 : BitVec 32) (sr1 : SimdRegs),
      sr1.v0 = sr0.v0 → sr1.v6 = sr0.v6 → sr1.v17 = sr0.v17 →
      Reaches onExit (pl'.atomAddr subKgStage2E.id + 0x054#64)
        (CodeAtomLoaded subKgStage2E pl' ∗
         regsOwn (kgERegs rb0 sp (pl.atomAddr zetaAtom.id) x2'
           (BitVec.ofNat 64 (8 * (b + 1)))
           ((outPtr + BitVec.ofNat 64 (32 * (b + 1))) + 16#64)
           (subPState (BitVec.ofNat 64 (8 * b) + 8#64) 0x80#64) fp1 sr1) ∗
         RODataAtomLoaded zetaAtom pl ∗
         ptsTo (outPtr + BitVec.ofNat 64 (32 * b)) .full
           (leBytes128 (vecStage2 v ⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩)) ∗
         ptsTo (outPtr + BitVec.ofNat 64 (32 * b + 16)) .full
           (leBytes128 (vecStage2 v ⟨(2 * b + 1) % 32, Nat.mod_lt _ (by decide)⟩)) ∗ R) post) :
    Reaches onExit (pl'.atomAddr subKgStage2E.id + 0#64)
      (CodeAtomLoaded subKgStage2E pl' ∗
       regsOwn (kgERegs rb0 sp (pl.atomAddr zetaAtom.id) x2v
         (BitVec.ofNat 64 (8 * b))
         ((outPtr + BitVec.ofNat 64 (32 * b)) + 16#64) pst0 fp0 sr0) ∗
       RODataAtomLoaded zetaAtom pl ∗
       ptsTo (outPtr + BitVec.ofNat 64 (32 * b)) .full
         (leBytes128 (v ⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩)) ∗
       ptsTo (outPtr + BitVec.ofNat 64 (32 * b + 16)) .full
         (leBytes128 (v ⟨(2 * b + 1) % 32, Nat.mod_lt _ (by decide)⟩)) ∗ R) post := by
  have hzSub : (128 + 8 * b) + 8 ≤ 256 := by omega
  have hzAddr : pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (128 + 8 * b) =
      (pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (8 * b)) + 128#64 := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hp16 : outPtr + BitVec.ofNat 64 (32 * b + 16) = (outPtr + BitVec.ofNat 64 (32 * b)) + 16#64 := by
    simp only [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
  have hx9_next : BitVec.ofNat 64 (8 * b) + 8#64 = BitVec.ofNat 64 (8 * (b + 1)) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hx18_step : ((outPtr + BitVec.ofNat 64 (32 * b)) + 16#64) + 32#64 =
      (outPtr + BitVec.ofNat 64 (32 * (b + 1))) + 16#64 := by
    simp only [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have _hzLen := len_zeta_slice2 hb
  refine Reaches.mono_pre
    (Carbon.sepConj_mono_right (CodeAtomLoaded subKgStage2E pl')
      (Carbon.sepConj_mono_right _ (Carbon.sepConj_mono_left _ (dup_zeta_slice hzSub)))) ?_
  rw [Carbon.sepConj_assoc (RODataAtomLoaded zetaAtom pl),
      hzAddr, hp16, ← Carbon.sepConj_assoc (ptsTo (outPtr + BitVec.ofNat 64 (32 * b)) _ _),
      ptsTo_pair128_eq]
  have ⟨hpa_align, hpa_bnd⟩ := pair_align_bnd hb hout16 hout_bnd
  have hza_bnd : ((pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (8 * b)) + 128#64).toNat + 8 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add_of_lt (by
          rw [BitVec.toNat_add_of_lt (by simp [BitVec.toNat_ofNat]; omega)]
          simp [BitVec.toNat_ofNat]; omega)]
    rw [BitVec.toNat_add_of_lt (by simp [BitVec.toNat_ofNat]; omega)]
    simp [BitVec.toNat_ofNat]; omega
  generalize hpa_def : outPtr + BitVec.ofNat 64 (32 * b) = pairAddr at hpa_align hpa_bnd ⊢
  generalize hzOff_def : BitVec.ofNat 64 (8 * b) = zOff at hza_bnd ⊢
  rcases sr0 with ⟨rv0, v1, v2, v3, v4, v5, rv6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
    v16, rv17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩
  dsimp only [kgERegs] at hv0 hv6 hv17 ⊢
  rw [show ∀ a d : BitVec 64, (a + d) + 128#64 = Add.add a d + 128#64 from fun _ _ => rfl]
  ntt768_chunk_steps (chunk := 32, maxChunks := 2, latch := false) to 0x054
  rw [show ∀ a d : BitVec 64, Add.add a d + 128#64 = (a + d) + 128#64 from fun _ _ => rfl]
  subst hpa_def hzOff_def
  simp only [readReg64_gpr_9]
  have ⟨hLo, hHi⟩ := stage2_step_pair_eq v hb hv0 hv6 hv17
  apply bind_regs; intro rbCur hrbCur
  have hrb : rbCur = kgERegs rb0 sp (pl.atomAddr zetaAtom.id) rbCur.x2
      (BitVec.ofNat 64 (8 * (b + 1)))
      ((outPtr + BitVec.ofNat 64 (32 * (b + 1))) + 16#64)
      (subPState (BitVec.ofNat 64 (8 * b) + 8#64) 0x80#64) rbCur.fpsr rbCur.simd := by
    rw [hrbCur]; dsimp only [kgERegs]; simp only [bv64_add_def, hx9_next, hx18_step]
  have hv0' : rbCur.simd.v0 = rv0 := by rw [hrbCur]
  have hv6' : rbCur.simd.v6 = rv6 := by rw [hrbCur]
  have hv17' : rbCur.simd.v17 = rv17 := by rw [hrbCur]
  refine Reaches.mono_pre ?_ (hNext rbCur.x2 rbCur.fpsr rbCur.simd hv0' hv6' hv17')
  rw [hrb, hLo, hHi, ← ptsTo_pair128_eq, ← hp16]
  refine Entails.trans ?_ (Carbon.sepConj_elim_right
    (ptsTo ((pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (8 * b)) + 128#64) .discarded
      ((zetaAtom.bytes.drop (128 + 8 * b)).take 8)) _)
  sep_perm

private theorem step_kgStage2E_loop {onExit : ProcessOutcome → Prop} {pl pl' : LinkPlacement}
    (rb0 : MachineRegs) {sp outPtr : BitVec 64} (v : Fin 32 → BitVec 128)
    (hsp16 : sp.toNat % 16 = 0) (hout16 : outPtr.toNat % 16 = 0)
    (hz_bnd : (pl.atomAddr zetaAtom.id).toNat + 256 ≤ 2 ^ 64)
    (hout_bnd : outPtr.toNat + 512 ≤ 2 ^ 64) :
    ∀ (rem b : Nat) {x2v : BitVec 64} {pst0 : PState} {fp0 : BitVec 32} {sr0 : SimdRegs}
      {R : SepProp} {post : BitVec 64 → SepProp},
      b + rem = 16 → rem > 0 →
      sr0.v0 = dup8x16 0xf301#16 →
      sr0.v6 = 0x07060706030203020504050401000100#128 →
      sr0.v17 = dup8x16 0x0d01#16 →
      (∀ (x2' : BitVec 64) (pst' : PState) (fp1 : BitVec 32) (sr1 : SimdRegs),
        Reaches onExit (pl'.atomAddr subKgStage2E.id + 0x058#64)
          (CodeAtomLoaded subKgStage2E pl' ∗
           regsOwn (kgERegs rb0 sp (pl.atomAddr zetaAtom.id) x2' 0x80#64
             ((outPtr + 512#64) + 16#64) pst' fp1 sr1) ∗
           RODataAtomLoaded zetaAtom pl ∗
           poly16SplitPairs outPtr (vecStage2 v) b rem ∗ R) post) →
      Reaches onExit (pl'.atomAddr subKgStage2E.id + 0#64)
        (CodeAtomLoaded subKgStage2E pl' ∗
         regsOwn (kgERegs rb0 sp (pl.atomAddr zetaAtom.id) x2v
           (BitVec.ofNat 64 (8 * b))
           ((outPtr + BitVec.ofNat 64 (32 * b)) + 16#64) pst0 fp0 sr0) ∗
         RODataAtomLoaded zetaAtom pl ∗
         poly16SplitPairs outPtr v b rem ∗ R) post := by
  intro rem; induction rem with
  | zero => intro _ _ _ _ _ _ _ _ hgt; omega
  | succ rem ih =>
    intro b x2v pst0 fp0 sr0 R post hsum _ hv0 hv6 hv17 hDone
    cases rem with
    | zero =>
      have hb15 : b = 15 := by omega
      subst hb15; dsimp only [poly16SplitPairs]; simp only [Carbon.sepConj_emp]
      refine Reaches.mono_pre (by sep_perm)
        (step_kgStage2E_body rb0 v (b := 15) (x2v := x2v) (pst0 := pst0) (fp0 := fp0) (sr0 := sr0)
          (R := R) (by decide) hsp16 hout16 hz_bnd hout_bnd hv0 hv6 hv17 fun x2' fp1 sr1 _ _ _ => ?_)
      dsimp only [kgERegs]; sym_branch _hbr
      refine Reaches.mono_pre ?_ (hDone x2' (subPState 0x80#64 0x80#64) fp1 sr1)
      dsimp only [kgERegs, poly16SplitPairs]; simp only [Carbon.sepConj_emp]; sep_perm
    | succ rem' =>
      have hb : b < 16 := by omega
      have hlt16 : b + 1 < 16 := by omega
      refine Reaches.mono_pre ?_
        (step_kgStage2E_body rb0 v (b := b) (x2v := x2v) (pst0 := pst0) (fp0 := fp0) (sr0 := sr0)
          (R := poly16SplitPairs outPtr v (b + 1) (rem' + 1) ∗ R)
          hb hsp16 hout16 hz_bnd hout_bnd hv0 hv6 hv17 fun x2' fp1 sr1 hv0' hv6' hv17' => ?_)
      · dsimp only [poly16SplitPairs]; sep_perm
      cases sr1; dsimp only [kgERegs]; sym_branch hbr
      · refine Reaches.mono_pre ?_
          (ih (b + 1) (x2v := x2') (pst0 := subPState (BitVec.ofNat 64 (8 * b) + 8#64) 0x80#64)
            (fp0 := fp1)
            (R := ptsTo (outPtr + BitVec.ofNat 64 (32 * b)) .full
                (leBytes128 (vecStage2 v ⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩)) ∗
              ptsTo (outPtr + BitVec.ofNat 64 (32 * b + 16)) .full
                (leBytes128 (vecStage2 v ⟨(2 * b + 1) % 32, Nat.mod_lt _ (by decide)⟩)) ∗ R)
            (by omega) (by omega) (hv0'.trans hv0) (hv6'.trans hv6) (hv17'.trans hv17) fun x2'' pst'' fp2 sr2 => ?_)
        · dsimp only [kgERegs]; sep_perm
        refine Reaches.mono_pre ?_ (hDone x2'' pst'' fp2 sr2)
        dsimp only [poly16SplitPairs]; sep_perm
      · rw [bne_0x80_true_of_lt hlt16] at hbr; cases hbr

private theorem step_kgBarrettE {onExit : ProcessOutcome → Prop} {pl' : LinkPlacement}
    (rb0 : MachineRegs) {sp zetaAddr outPtr x2v x9v x18v : BitVec 64}
    {pst0 : PState} {fp0 : BitVec 32} {sr0 : SimdRegs}
    (w : Fin 32 → BitVec 128) {R : SepProp} {post : BitVec 64 → SepProp}
    (_hsp16 : sp.toNat % 16 = 0) (hx17 : rb0.x17 = outPtr)
    (hNext : ∀ (fp1 : BitVec 32) (sr1 : SimdRegs),
      Reaches onExit (pl'.atomAddr subKgBarrettE.id + 0x29c#64)
        (CodeAtomLoaded subKgBarrettE pl' ∗
         regsOwn { kgERegs rb0 sp zetaAddr x2v x9v x18v pst0 fp0 sr0 with
           x1 := rb0.x1 + 128#64, x8 := rb0.x8 + 512#64, x17 := rb0.x0,
           pstate := subPState rb0.x0 4#64, fpsr := fp1, simd := sr1 } ∗
         outPoly32Slots outPtr (vecBarrett w) ∗ R) post) :
    Reaches onExit (pl'.atomAddr subKgBarrettE.id + 0#64)
      (CodeAtomLoaded subKgBarrettE pl' ∗
       regsOwn (kgERegs rb0 sp zetaAddr x2v x9v x18v pst0 fp0 sr0) ∗
       outPoly32Slots outPtr w ∗ R) post := by
  rcases sr0 with ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
    v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩
  unfold kgERegs outPoly32Slots
  rw [hx17]
  fromseed_ntt_steps to 0x29c
  apply bind_regs; intro rb1 hrb1
  have hregs : rb1 = { kgERegs rb0 sp zetaAddr x2v x9v x18v pst0 fp0
        ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
         v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩ with
      x1 := rb0.x1 + 128#64, x8 := rb0.x8 + 512#64, x17 := rb0.x0,
      pstate := subPState rb0.x0 4#64, fpsr := rb1.fpsr, simd := rb1.simd } := by
    rw [hrb1]; dsimp only [kgERegs]
  rw [hregs]
  have hc := hNext rb1.fpsr rb1.simd
  unfold outPoly32Slots vecBarrett at hc
  refine Reaches.mono_pre ?_ hc
  simp only [simdBarrett_mla_eq]
  sep_cancel

private theorem step_kgNtt42BE {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) {sp outPtr : BitVec 64}
    {u : Fin 32 → BitVec 128} {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hsp16 : sp.toNat % 16 = 0)
    (hout16 : outPtr.toNat % 16 = 0)
    (hz_bnd : (pl.atomAddr zetaAtom.id).toNat + 256 ≤ 2 ^ 64)
    (hout_bnd : outPtr.toNat + 512 ≤ 2 ^ 64)
    (hinv : KgELoopInv sp (pl.atomAddr zetaAtom.id) rb)
    (hx17 : rb.x17 = outPtr)
    (hx18 : rb.x18 = 0#64)
    (hx8 : rb.x8 = outPtr + 16#64)
    (hx9 : rb.x9 = outPtr + 16#64)
    (hv6 : rb.simd.v6 = 0x03020302030203020100010001000100#128)
    (hv17 : rb.simd.v17 = dup8x16 0x0d01#16)
    (hcont : ∀ (x2End x18End : BitVec 64) (fpEnd : BitVec 32) (simdEnd : SimdRegs),
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x69a0#64)
        (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗
         regsOwn { rb with x1 := rb.x1 + 128#64, x2 := x2End, x8 := rb.x8 + 512#64,
                           x9 := 0x80#64, x17 := rb.x0, x18 := x18End,
                           pstate := subPState rb.x0 4#64, fpsr := fpEnd, simd := simdEnd } ∗
         kgCbdCstNtt sp ∗
         ptsTo outPtr .full (poly32Bytes (vecBarrett (vecStage2 (vecStage4 u)))) ∗ Frame) post) :
    Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x6640#64)
      (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb ∗
       kgCbdCstNtt sp ∗ ptsTo outPtr .full (poly32Bytes u) ∗ Frame) post := by
  have hrbE : rb = kgERegs rb sp (pl.atomAddr zetaAtom.id) rb.x2
      ((outPtr + BitVec.ofNat 64 (32 * 0)) + 16#64) (BitVec.ofNat 64 (4 * 0))
      rb.pstate rb.fpsr rb.simd := by
    rcases hinv with ⟨hsp, hx29, hx3, hx4, hx5, hx6, hx7, hx10, hx11, hx12, hx13, hx14, hx15,
      hx16, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28, hx30⟩
    cases rb; dsimp only [kgERegs] at *; simp_all [BitVec.add_zero]
  rw [hrbE, ← poly16SplitPairs_eq_poly32 outPtr u]
  rw [show (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗
        regsOwn (kgERegs rb sp (pl.atomAddr zetaAtom.id) rb.x2
          ((outPtr + BitVec.ofNat 64 (32 * 0)) + 16#64) (BitVec.ofNat 64 (4 * 0))
          rb.pstate rb.fpsr rb.simd) ∗
        kgCbdCstNtt sp ∗ poly16SplitPairs outPtr u 0 16 ∗ Frame) =
      (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗
        regsOwn (kgERegs rb sp (pl.atomAddr zetaAtom.id) rb.x2
          ((outPtr + BitVec.ofNat 64 (32 * 0)) + 16#64) (BitVec.ofNat 64 (4 * 0))
          rb.pstate rb.fpsr rb.simd) ∗
        (RODataAtomLoaded zetaAtom pl ∗ kgCbdCstNtt sp ∗ poly16SplitPairs outPtr u 0 16 ∗ Frame))
      by sep_perm]
  refine reaches_enter_named_subAtom (len := 0x060) subKgStage4E rfl kyberKeyGenNeonAtom_len
    (by decide +kernel) fun pl1 hlink1 => ?_
  refine Reaches.mono_pre ?_
    (step_kgStage4E_loop rb u hsp16 hout16 hz_bnd hout_bnd 16 0 (x2v := rb.x2) (pst0 := rb.pstate)
      (fp0 := rb.fpsr) (sr0 := rb.simd)
      (R := CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ kgCbdCstNtt sp ∗ Frame)
      rfl (by decide) hv6 hv17 fun x2_1 pst_1 fp_1 sr_1 hv0_1 hv17_1 => ?_)
  · sep_perm
  refine reaches_exit_named_subAtom subKgStage4E rfl hlink1 (endOff := 0x66a0) (by decide) ?_
  refine reaches_enter_named_subAtom (len := 0x00c) subKgStage2SetupE rfl kyberKeyGenNeonAtom_len
    (by decide +kernel) fun pl2 hlink2 => ?_
  refine Reaches.mono_pre ?_
    (step_kgStage2SetupE rb (zetaAddr := pl.atomAddr zetaAtom.id) (x2v := x2_1)
      (x9v := (outPtr + 512#64) + 16#64) (x18v := 0x40#64) (pst0 := pst_1) (fp0 := fp_1) (sr0 := sr_1)
      (R := CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗
        poly16SplitPairs outPtr (vecStage4 u) 0 16 ∗ Frame) hsp16 ?_)
  · sep_perm
  refine reaches_exit_named_subAtom subKgStage2SetupE rfl hlink2 (endOff := 0x66ac) (by decide) ?_
  refine reaches_enter_named_subAtom (len := 0x058) subKgStage2E rfl kyberKeyGenNeonAtom_len
    (by decide +kernel) fun pl3 hlink3 => ?_
  have hx8Eq : rb.x8 = (outPtr + BitVec.ofNat 64 (32 * 0)) + 16#64 := by
    rw [hx8]; simp
  rw [hx8Eq]
  refine Reaches.mono_pre ?_
    (step_kgStage2E_loop rb (vecStage4 u) hsp16 hout16 hz_bnd hout_bnd 16 0 (x2v := x2_1)
      (pst0 := pst_1) (fp0 := fp_1)
      (sr0 := { sr_1 with v6 := 0x07060706030203020504050401000100#128 })
      (R := CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ kgCbdCstNtt sp ∗ Frame)
      rfl (by decide) hv0_1 rfl hv17_1 fun x2_2 pst_2 fp_2 sr_2 => ?_)
  · sep_perm
  refine reaches_exit_named_subAtom subKgStage2E rfl hlink3 (endOff := 0x6704) (by decide) ?_
  rw [poly16SplitPairs_eq_poly32 outPtr (vecStage2 (vecStage4 u)),
      ← outPoly32Slots_eq_poly32 outPtr (vecStage2 (vecStage4 u))]
  refine reaches_enter_named_subAtom (len := 0x29c) subKgBarrettE rfl kyberKeyGenNeonAtom_len
    (by decide +kernel) fun pl4 hlink4 => ?_
  refine Reaches.mono_pre ?_
    (step_kgBarrettE rb (zetaAddr := pl.atomAddr zetaAtom.id) (outPtr := outPtr) (x2v := x2_2)
      (x9v := 0x80#64) (x18v := (outPtr + 512#64) + 16#64) (pst0 := pst_2) (fp0 := fp_2) (sr0 := sr_2)
      (vecStage2 (vecStage4 u))
      (R := CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ kgCbdCstNtt sp ∗ Frame)
      hsp16 hx17 fun fp_3 sr_3 => ?_)
  · sep_perm
  rw [outPoly32Slots_eq_poly32 outPtr (vecBarrett (vecStage2 (vecStage4 u)))]
  refine reaches_exit_named_subAtom subKgBarrettE rfl hlink4 (endOff := 0x69a0) (by decide) ?_
  have hrbEnd : { kgERegs rb sp (pl.atomAddr zetaAtom.id) x2_2 0x80#64
      ((outPtr + 512#64) + 16#64) pst_2 fp_2 sr_2 with
      x1 := rb.x1 + 128#64, x8 := rb.x8 + 512#64, x17 := rb.x0,
      pstate := subPState rb.x0 4#64, fpsr := fp_3, simd := sr_3 } =
      { rb with x1 := rb.x1 + 128#64, x2 := x2_2, x8 := rb.x8 + 512#64,
                x9 := 0x80#64, x17 := rb.x0, x18 := (outPtr + 512#64) + 16#64,
                pstate := subPState rb.x0 4#64, fpsr := fp_3, simd := sr_3 } := by
    rcases hinv with ⟨hsp, hx29, hx3, hx4, hx5, hx6, hx7, hx10, hx11, hx12, hx13, hx14, hx15,
      hx16, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28, hx30⟩
    cases rb; dsimp only [kgERegs] at *; simp_all
  rw [hrbEnd]
  refine Reaches.mono_pre (by sep_perm) (hcont x2_2 ((outPtr + 512#64) + 16#64) fp_3 sr_3)

/-! ## 6. 4-Iteration `eHat` Loop & Full `+0x527c .. +0x69a4` Closure -/

private def subKgELoop : CodeAtom :=
  subAtom 99610
    (slice_atom_bytes%
      rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon22kyber_generate_keypairKj4_Kj600_Kjc60_Kj620_Kj2_Kj80_EB8Atom
      0x53e0 0x15c4)

private theorem kgELoop_sub (pl : LinkPlacement) :
    CodeAtomLoaded kyberKeyGenNeonAtom pl ⊢
      CodeAtomLoaded subKgELoop (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x53e0#64)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x15c4) rfl (by decide) (by decide) (by decide)
    (by rw [kyberKeyGenNeonAtom_len]; omega) (by decide)

private theorem kgELoop_enter {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hBody : Reaches onExit
      ((shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x53e0#64)).atomAddr subKgELoop.id + 0x15c0#64)
      (CodeAtomLoaded subKgELoop (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x53e0#64)) ∗
       regsOwn rb ∗ (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ R)) post) :
    Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x69a0#64)
      (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb ∗ R) post := by
  have hSub := kgELoop_sub pl
  have hDup : (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb ∗ R) ⊢
      CodeAtomLoaded subKgELoop (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x53e0#64)) ∗
      regsOwn rb ∗ (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ R) := by
    conv => lhs; lhs; rw [Carbon.pers_dup (CodeAtomLoaded kyberKeyGenNeonAtom pl)]
    exact Entails.trans
      (Carbon.sepConj_mono (Carbon.sepConj_mono hSub (Entails.refl _)) (Entails.refl _))
      (by sep_perm)
  rw [show pl.atomAddr kyberKeyGenNeonAtom.id + 0x69a0#64 =
      (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x53e0#64)).atomAddr subKgELoop.id + 0x15c0#64 by
        dsimp only [shiftPl]; rw [BitVec.add_assoc]; rfl]
  exact Reaches.mono_pre hDup hBody

private theorem drop_loop_sub (subP mainP zP rP restP : SepProp) :
    (subP ∗ rP ∗ (mainP ∗ zP ∗ restP)) ⊢ mainP ∗ zP ∗ rP ∗ restP :=
  Entails.trans (Carbon.sepConj_elim_right _ _) (by sep_perm)

private theorem step_kgNttE_branch_taken {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {rb : MachineRegs} {idx1 : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (hpst : rb.pstate = subPState idx1 4#64) (_hne : (idx1 != 4#64) = true)
    (hNext : Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x53e0#64)
      (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x69a0#64)
      (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb ∗ R) post := by
  refine kgELoop_enter ?_
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, sp, pst, fpsr, sr⟩
  dsimp only at hpst; subst hpst; sym_branch _hbr
  dsimp only [shiftPl]; rw [BitVec.add_zero]
  exact Reaches.mono_pre (drop_loop_sub _ _ _ _ _) hNext

private theorem step_kgNttE_branch_exit {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hpst : rb.pstate = subPState 4#64 4#64)
    (hNext : Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x69a4#64)
      (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x69a0#64)
      (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb ∗ R) post := by
  refine kgELoop_enter ?_
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, sp, pst, fpsr, sr⟩
  dsimp only at hpst; subst hpst; sym_branch _hbr
  dsimp only [shiftPl]
  rw [show (pl.atomAddr kyberKeyGenNeonAtom.id + 0x53e0#64) + 0x15c4#64 =
      pl.atomAddr kyberKeyGenNeonAtom.id + 0x69a4#64 by rw [BitVec.add_assoc]; rfl]
  exact Reaches.mono_pre (drop_loop_sub _ _ _ _ _) hNext

private theorem kg_sp_poly_align_bnd {sp : BitVec 64} {off : Nat}
    (hsp : sp.toNat % 16 = 0) (hsp_hi : sp.toNat + 0x6400 ≤ 2 ^ 64)
    (hoff16 : off % 16 = 0 := by decide) (hoff_hi : off + 512 ≤ 0x6400 := by decide) :
    (sp + BitVec.ofNat 64 off).toNat % 16 = 0 ∧
      (sp + BitVec.ofNat 64 off).toNat + 512 ≤ 2 ^ 64 := by
  have hoff_v : (BitVec.ofNat 64 off).toNat = off := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_add_of_lt (by omega), hoff_v]
  omega

private def mkVec4Poly16 (p0 p1 p2 p3 : Poly16) : Fin 4 → Poly16 :=
  fun i =>
    match i.val with
    | 0 => p0
    | 1 => p1
    | 2 => p2
    | _ => p3

private theorem mkVec4Poly16_val_0 (p0 p1 p2 p3 : Poly16) (hi : 0 < 4) :
    mkVec4Poly16 p0 p1 p2 p3 ⟨0, hi⟩ = p0 := rfl
private theorem mkVec4Poly16_val_1 (p0 p1 p2 p3 : Poly16) (hi : 1 < 4) :
    mkVec4Poly16 p0 p1 p2 p3 ⟨1, hi⟩ = p1 := rfl
private theorem mkVec4Poly16_val_2 (p0 p1 p2 p3 : Poly16) (hi : 2 < 4) :
    mkVec4Poly16 p0 p1 p2 p3 ⟨2, hi⟩ = p2 := rfl
private theorem mkVec4Poly16_val_3 (p0 p1 p2 p3 : Poly16) (hi : 3 < 4) :
    mkVec4Poly16 p0 p1 p2 p3 ⟨3, hi⟩ = p3 := rfl

private theorem polyVec4Sep_mkVec4 (base : BitVec 64) (dq : Dfrac) (p0 p1 p2 p3 : Poly16) :
    polyVec4Sep base dq (mkVec4Poly16 p0 p1 p2 p3) =
      (ptsTo base dq (poly32Bytes (PolyVec128 p0)) ∗
       ptsTo (base + 0x0200#64) dq (poly32Bytes (PolyVec128 p1)) ∗
       ptsTo (base + 0x0400#64) dq (poly32Bytes (PolyVec128 p2)) ∗
       ptsTo (base + 0x0600#64) dq (poly32Bytes (PolyVec128 p3))) := by
  unfold polyVec4Sep
  exact congrArg₂ Carbon.sepConj
    (congrArg (ptsTo base dq) (congrArg poly32Bytes (congrArg PolyVec128 rfl)))
    (congrArg₂ Carbon.sepConj
      (congrArg (ptsTo (base + 0x0200#64) dq) (congrArg poly32Bytes (congrArg PolyVec128 rfl)))
      (congrArg₂ Carbon.sepConj
        (congrArg (ptsTo (base + 0x0400#64) dq) (congrArg poly32Bytes (congrArg PolyVec128 rfl)))
        (congrArg (ptsTo (base + 0x0600#64) dq) (congrArg poly32Bytes (congrArg PolyVec128 rfl)))))

private theorem map_ofFn_getD_4 (f : Fin 4 → Poly) (g : Poly → Poly) :
    ((Array.ofFn f).map g).getD 0 zeroPoly = g (f 0) ∧
    ((Array.ofFn f).map g).getD 1 zeroPoly = g (f 1) ∧
    ((Array.ofFn f).map g).getD 2 zeroPoly = g (f 2) ∧
    ((Array.ofFn f).map g).getD 3 zeroPoly = g (f 3) := by
  rw [Array.map_ofFn]
  unfold Array.getD
  have hsz : (Array.ofFn (g ∘ f)).size = 4 := Array.size_ofFn
  refine ⟨?_, ?_, ?_, ?_⟩ <;> {
    simp only [hsz, Nat.reduceLT, ↓reduceDIte]
    exact Array.getElem_ofFn (h := by simp)
  }

private theorem sampleVecCbd2_eHat4_getD {sigma : List (BitVec 8)} (hsig : sigma.length = 32) :
    ((sampleVecCbd2 4 sigma 4).map polyNtt).getD 0 zeroPoly =
      polyNtt (samplePolyCbd2 (shake256List 128 (sigma ++ [4#8]))) ∧
    ((sampleVecCbd2 4 sigma 4).map polyNtt).getD 1 zeroPoly =
      polyNtt (samplePolyCbd2 (shake256List 128 (sigma ++ [5#8]))) ∧
    ((sampleVecCbd2 4 sigma 4).map polyNtt).getD 2 zeroPoly =
      polyNtt (samplePolyCbd2 (shake256List 128 (sigma ++ [6#8]))) ∧
    ((sampleVecCbd2 4 sigma 4).map polyNtt).getD 3 zeroPoly =
      polyNtt (samplePolyCbd2 (shake256List 128 (sigma ++ [7#8]))) := by
  have htake : sigma.take 32 = sigma := by rw [← hsig, List.take_length]
  unfold sampleVecCbd2; rw [htake]
  exact map_ofFn_getD_4 _ polyNtt

section LoopIrreducible
attribute [local irreducible] neonPolyNttBinomial16 neonCbd2Poly16 polyNtt samplePolyCbd2
  sampleVecCbd2 zeroPoly shake256List poly32Bytes PolyVec128 vecBinomAfter8 vecSlotsFrom
  kgCbd2CstSlots kgCbdCstNtt kgCbdCstA kgCbdCstB kgCbdCst8b0 kgCbdCstC
  CodeAtomLoaded RODataAtomLoaded

private theorem step_kgNttE_one_iter {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) {sp prfPtr outPtr : BitVec 64} {dq : Dfrac}
    {bs : List (BitVec 8)} (hbs : bs.length = 128)
    {s23 zInit out0 : Fin 32 → BitVec 128} {old6358 : BitVec 64}
    {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hsp16 : sp.toNat % 16 = 0)
    (hout16 : outPtr.toNat % 16 = 0)
    (hz_bnd : (pl.atomAddr zetaAtom.id).toNat + 256 ≤ 2 ^ 64)
    (hout_bnd : outPtr.toNat + 512 ≤ 2 ^ 64)
    (hinv : KgELoopInv sp (pl.atomAddr zetaAtom.id) rb)
    (hx1 : rb.x1 = prfPtr)
    (hx8 : rb.x8 = outPtr + 16#64)
    (hout_shift : (sp + 0x0950#64) + (rb.x17 <<< 9) = outPtr)
    (hcont : ∀ (rb' : MachineRegs) (s23' zAfter : Fin 32 → BitVec 128),
      let eHatI := neonPolyNttBinomial16 (neonCbd2Poly16 bs)
      KgELoopInv sp (pl.atomAddr zetaAtom.id) rb' →
      rb'.x1 = prfPtr + 128#64 →
      rb'.x8 = (outPtr + 512#64) + 16#64 →
      rb'.x17 = rb.x17 + 1#64 →
      rb'.pstate = subPState (rb.x17 + 1#64) 4#64 →
      PolyBounded16 1664 eHatI →
      PolyRepresents eHatI (polyNtt (samplePolyCbd2 bs)) →
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x69a0#64)
        (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗
         regsOwn rb' ∗
         kgCbd2CstSlots sp ∗
         ptsTo prfPtr dq bs ∗
         vecSlotsFrom sp .full s23' 0x680 0 23 ∗
         ptsTo (sp + 0x6358#64) .full (leBytes64 rb.x8) ∗
         ptsTo (sp + 0x5250#64) .full (poly32Bytes zAfter) ∗
         ptsTo outPtr .full (poly32Bytes (PolyVec128 eHatI)) ∗ Frame) post) :
    Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x53e0#64)
      (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗
       regsOwn rb ∗
       kgCbd2CstSlots sp ∗
       ptsTo prfPtr dq bs ∗
       vecSlotsFrom sp .full s23 0x680 0 23 ∗
       ptsTo (sp + 0x6358#64) .full (leBytes64 old6358) ∗
       ptsTo (sp + 0x5250#64) .full (poly32Bytes zInit) ∗
       ptsTo outPtr .full (poly32Bytes out0) ∗ Frame) post := by
  refine Reaches.mono_pre (by sep_perm)
    (step_kgCbd2E rb (dq := dq) hbs hsp16 hinv.hsp hinv.hx29 hinv.hx21 hx1
      (s23 := s23) (zInit := zInit) (old6358 := old6358)
      (Frame := RODataAtomLoaded zetaAtom pl ∗ ptsTo outPtr .full (poly32Bytes out0) ∗ Frame)
      fun simd1 s23_1 => ?_)
  let rb1 : MachineRegs :=
    { rb with x0 := rb.x17 + 1#64, x18 := 0x200#64, x2 := sp + 0x5350#64,
              x9 := prfPtr + 128#64, pstate := subPState 0x200#64 0x200#64, simd := simd1 }
  have hinv1 : KgELoopInv sp (pl.atomAddr zetaAtom.id) rb1 :=
    ⟨hinv.hsp, hinv.hx29, hinv.hx3, hinv.hx4, hinv.hx5, hinv.hx6, hinv.hx7, hinv.hx10,
     hinv.hx11, hinv.hx12, hinv.hx13, hinv.hx14, hinv.hx15, hinv.hx16, hinv.hx19, hinv.hx20,
     hinv.hx21, hinv.hx22, hinv.hx23, hinv.hx24, hinv.hx25, hinv.hx26, hinv.hx27, hinv.hx28, hinv.hx30⟩
  rw [kgCbd2CstSlots_split sp]
  refine Reaches.mono_pre (by sep_perm)
    (step_kgNtt8hE rb1 hsp16 hinv1 hout_shift
      (v := PolyVec128 (neonCbd2Poly16 bs)) (s23 := s23_1) (out0 := out0)
      (Frame := RODataAtomLoaded zetaAtom pl ∗
        (kgCbdCstA sp ∗ kgCbdCstB sp ∗ kgCbdCst8b0 sp ∗ kgCbdCstC sp) ∗
        ptsTo prfPtr dq bs ∗ ptsTo (sp + 0x6358#64) .full (leBytes64 rb.x8) ∗ Frame)
      fun s23_2 fp2 simd2 hv6 hv17 => ?_)
  let rb2 : MachineRegs :=
    { rb1 with x17 := outPtr, x18 := 0#64, x9 := rb1.x8, fpsr := fp2, simd := simd2 }
  have hinv2 : KgELoopInv sp (pl.atomAddr zetaAtom.id) rb2 :=
    ⟨hinv.hsp, hinv.hx29, hinv.hx3, hinv.hx4, hinv.hx5, hinv.hx6, hinv.hx7, hinv.hx10,
     hinv.hx11, hinv.hx12, hinv.hx13, hinv.hx14, hinv.hx15, hinv.hx16, hinv.hx19, hinv.hx20,
     hinv.hx21, hinv.hx22, hinv.hx23, hinv.hx24, hinv.hx25, hinv.hx26, hinv.hx27, hinv.hx28, hinv.hx30⟩
  refine Reaches.mono_pre (by sep_perm)
    (step_kgNtt42BE rb2 hsp16 hout16 hz_bnd hout_bnd hinv2 rfl rfl hx8 hx8 hv6 hv17
      (u := vecBinomAfter8 (PolyVec128 (neonCbd2Poly16 bs)))
      (Frame := (kgCbdCstA sp ∗ kgCbdCstB sp ∗ kgCbdCst8b0 sp ∗ kgCbdCstC sp) ∗
        ptsTo prfPtr dq bs ∗
        ptsTo (sp + 0x5250#64) .full (poly32Bytes (PolyVec128 (neonCbd2Poly16 bs))) ∗
        vecSlotsFrom sp .full s23_2 0x680 0 23 ∗
        ptsTo (sp + 0x6358#64) .full (leBytes64 rb.x8) ∗ Frame)
      fun x2End x18End fp3 simd3 => ?_)
  rw [poly32Bytes_nttBinom_cbd2 bs]
  obtain ⟨hbnd, hrep⟩ := binomNtt_cbd2_spec hbs
  let rb3 : MachineRegs :=
    { rb2 with x1 := rb2.x1 + 128#64, x2 := x2End, x8 := rb2.x8 + 512#64,
               x9 := 0x80#64, x17 := rb2.x0, x18 := x18End,
               pstate := subPState rb2.x0 4#64, fpsr := fp3, simd := simd3 }
  have hinv3 : KgELoopInv sp (pl.atomAddr zetaAtom.id) rb3 :=
    ⟨hinv.hsp, hinv.hx29, hinv.hx3, hinv.hx4, hinv.hx5, hinv.hx6, hinv.hx7, hinv.hx10,
     hinv.hx11, hinv.hx12, hinv.hx13, hinv.hx14, hinv.hx15, hinv.hx16, hinv.hx19, hinv.hx20,
     hinv.hx21, hinv.hx22, hinv.hx23, hinv.hx24, hinv.hx25, hinv.hx26, hinv.hx27, hinv.hx28, hinv.hx30⟩
  have hx1_3 : rb3.x1 = prfPtr + 128#64 := by dsimp only [rb3, rb2, rb1]; rw [hx1]
  have hx8_3 : rb3.x8 = (outPtr + 512#64) + 16#64 := by
    dsimp only [rb3, rb2, rb1]; rw [hx8, BitVec.add_assoc, BitVec.add_assoc]; congr 1
  have hc := hcont rb3 s23_2 (PolyVec128 (neonCbd2Poly16 bs))
    hinv3 hx1_3 hx8_3 rfl rfl hbnd hrep
  rw [kgCbd2CstSlots_split sp] at hc
  refine Reaches.mono_pre ?_ hc
  dsimp only [rb3]
  sep_perm

private theorem step_kgNttE_loop_prf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) {sp : BitVec 64} {prf4 prf5 prf6 prf7 : List (BitVec 8)}
    {s23 zInit out0 out1 out2 out3 : Fin 32 → BitVec 128} {old6358 : BitVec 64}
    {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hp4 : prf4.length = 128) (hp5 : prf5.length = 128)
    (hp6 : prf6.length = 128) (hp7 : prf7.length = 128)
    (hsp16 : sp.toNat % 16 = 0) (hsp_hi : sp.toNat + 0x6400 ≤ 2 ^ 64)
    (hz_bnd : (pl.atomAddr zetaAtom.id).toNat + 256 ≤ 2 ^ 64)
    (hinv : KgELoopInv sp (pl.atomAddr zetaAtom.id) rb)
    (hx1 : rb.x1 = sp + 0x5bd0#64) (hx17 : rb.x17 = 0#64) (hx8 : rb.x8 = (sp + 0x0950#64) + 16#64)
    (hcont : ∀ (rbOut : MachineRegs) (s23Out zOut : Fin 32 → BitVec 128) (last6358 : BitVec 64),
      let p4 := neonPolyNttBinomial16 (neonCbd2Poly16 prf4)
      let p5 := neonPolyNttBinomial16 (neonCbd2Poly16 prf5)
      let p6 := neonPolyNttBinomial16 (neonCbd2Poly16 prf6)
      let p7 := neonPolyNttBinomial16 (neonCbd2Poly16 prf7)
      rbOut.sp = sp → rbOut.x29 = sp + 0x63a0#64 →
      PolyBounded16 1664 p4 → PolyRepresents p4 (polyNtt (samplePolyCbd2 prf4)) →
      PolyBounded16 1664 p5 → PolyRepresents p5 (polyNtt (samplePolyCbd2 prf5)) →
      PolyBounded16 1664 p6 → PolyRepresents p6 (polyNtt (samplePolyCbd2 prf6)) →
      PolyBounded16 1664 p7 → PolyRepresents p7 (polyNtt (samplePolyCbd2 prf7)) →
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x69a4#64)
        (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗
         regsOwn rbOut ∗
         kgCbd2CstSlots sp ∗
         ptsTo (sp + 0x5bd0#64) .full prf4 ∗
         ptsTo (sp + 0x5c50#64) .full prf5 ∗
         ptsTo (sp + 0x5cd0#64) .full prf6 ∗
         ptsTo (sp + 0x5d50#64) .full prf7 ∗
         vecSlotsFrom sp .full s23Out 0x680 0 23 ∗
         ptsTo (sp + 0x6358#64) .full (leBytes64 last6358) ∗
         ptsTo (sp + 0x5250#64) .full (poly32Bytes zOut) ∗
         polyVec4Sep (sp + 0x0950#64) .full (mkVec4Poly16 p4 p5 p6 p7) ∗ Frame) post) :
    Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x53e0#64)
      (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗
       regsOwn rb ∗
       kgCbd2CstSlots sp ∗
       ptsTo (sp + 0x5bd0#64) .full prf4 ∗
       ptsTo (sp + 0x5c50#64) .full prf5 ∗
       ptsTo (sp + 0x5cd0#64) .full prf6 ∗
       ptsTo (sp + 0x5d50#64) .full prf7 ∗
       vecSlotsFrom sp .full s23 0x680 0 23 ∗
       ptsTo (sp + 0x6358#64) .full (leBytes64 old6358) ∗
       ptsTo (sp + 0x5250#64) .full (poly32Bytes zInit) ∗
       ptsTo (sp + 0x0950#64) .full (poly32Bytes out0) ∗
       ptsTo (sp + 0x0b50#64) .full (poly32Bytes out1) ∗
       ptsTo (sp + 0x0d50#64) .full (poly32Bytes out2) ∗
       ptsTo (sp + 0x0f50#64) .full (poly32Bytes out3) ∗ Frame) post := by
  have ⟨ha0, hb0⟩ := kg_sp_poly_align_bnd (off := 0x0950) hsp16 hsp_hi
  have ⟨ha1, hb1⟩ := kg_sp_poly_align_bnd (off := 0x0b50) hsp16 hsp_hi
  have ⟨ha2, hb2⟩ := kg_sp_poly_align_bnd (off := 0x0d50) hsp16 hsp_hi
  have ⟨ha3, hb3⟩ := kg_sp_poly_align_bnd (off := 0x0f50) hsp16 hsp_hi
  refine Reaches.mono_pre (by sep_perm)
    (step_kgNttE_one_iter rb (dq := .full) hp4 hsp16 ha0 hz_bnd hb0 hinv hx1 hx8
      (by rw [hx17]; change (sp + 0x0950#64) + 0#64 = _; exact BitVec.add_zero _)
      (s23 := s23) (zInit := zInit) (out0 := out0) (old6358 := old6358)
      (Frame := ptsTo (sp + 0x5c50#64) .full prf5 ∗ ptsTo (sp + 0x5cd0#64) .full prf6 ∗
        ptsTo (sp + 0x5d50#64) .full prf7 ∗
        ptsTo (sp + 0x0b50#64) .full (poly32Bytes out1) ∗
        ptsTo (sp + 0x0d50#64) .full (poly32Bytes out2) ∗
        ptsTo (sp + 0x0f50#64) .full (poly32Bytes out3) ∗ Frame)
      fun rb_1 s23_1 z_1 hinv_1 hx1_1 hx8_1 hx17_1 hpst_1 hB0 hR0 => ?_)
  have hx17_1' : rb_1.x17 = 1#64 := by rw [hx17_1, hx17]; rfl
  have hpst_1' : rb_1.pstate = subPState 1#64 4#64 := by rw [hpst_1, hx17]; rfl
  have hx1_1' : rb_1.x1 = sp + 0x5c50#64 := by rw [hx1_1, BitVec.add_assoc]; congr 1
  have hx8_1' : rb_1.x8 = (sp + 0x0b50#64) + 16#64 := by
    rw [hx8_1, show (sp + 0x0950#64) + 512#64 = sp + 0x0b50#64 by rw [BitVec.add_assoc]; congr 1]
  refine step_kgNttE_branch_taken hpst_1' (by decide) ?_
  refine Reaches.mono_pre (by sep_perm)
    (step_kgNttE_one_iter rb_1 (dq := .full) hp5 hsp16 ha1 hz_bnd hb1 hinv_1 hx1_1' hx8_1'
      (by rw [hx17_1']; change (sp + 0x0950#64) + 0x200#64 = sp + 0x0b50#64; rw [BitVec.add_assoc]; congr 1)
      (s23 := s23_1) (zInit := z_1) (out0 := out1) (old6358 := rb.x8)
      (Frame := ptsTo (sp + 0x5bd0#64) .full prf4 ∗ ptsTo (sp + 0x5cd0#64) .full prf6 ∗
        ptsTo (sp + 0x5d50#64) .full prf7 ∗
        ptsTo (sp + 0x0950#64) .full (poly32Bytes (PolyVec128 (neonPolyNttBinomial16 (neonCbd2Poly16 prf4)))) ∗
        ptsTo (sp + 0x0d50#64) .full (poly32Bytes out2) ∗
        ptsTo (sp + 0x0f50#64) .full (poly32Bytes out3) ∗ Frame)
      fun rb_2 s23_2 z_2 hinv_2 hx1_2 hx8_2 hx17_2 hpst_2 hB1 hR1 => ?_)
  have hx17_2' : rb_2.x17 = 2#64 := by rw [hx17_2, hx17_1']; rfl
  have hpst_2' : rb_2.pstate = subPState 2#64 4#64 := by rw [hpst_2, hx17_1']; rfl
  have hx1_2' : rb_2.x1 = sp + 0x5cd0#64 := by rw [hx1_2, BitVec.add_assoc]; congr 1
  have hx8_2' : rb_2.x8 = (sp + 0x0d50#64) + 16#64 := by
    rw [hx8_2, show (sp + 0x0b50#64) + 512#64 = sp + 0x0d50#64 by rw [BitVec.add_assoc]; congr 1]
  refine step_kgNttE_branch_taken hpst_2' (by decide) ?_
  refine Reaches.mono_pre (by sep_perm)
    (step_kgNttE_one_iter rb_2 (dq := .full) hp6 hsp16 ha2 hz_bnd hb2 hinv_2 hx1_2' hx8_2'
      (by rw [hx17_2']; change (sp + 0x0950#64) + 0x400#64 = sp + 0x0d50#64; rw [BitVec.add_assoc]; congr 1)
      (s23 := s23_2) (zInit := z_2) (out0 := out2) (old6358 := rb_1.x8)
      (Frame := ptsTo (sp + 0x5bd0#64) .full prf4 ∗ ptsTo (sp + 0x5c50#64) .full prf5 ∗
        ptsTo (sp + 0x5d50#64) .full prf7 ∗
        ptsTo (sp + 0x0950#64) .full (poly32Bytes (PolyVec128 (neonPolyNttBinomial16 (neonCbd2Poly16 prf4)))) ∗
        ptsTo (sp + 0x0b50#64) .full (poly32Bytes (PolyVec128 (neonPolyNttBinomial16 (neonCbd2Poly16 prf5)))) ∗
        ptsTo (sp + 0x0f50#64) .full (poly32Bytes out3) ∗ Frame)
      fun rb_3 s23_3 z_3 hinv_3 hx1_3 hx8_3 hx17_3 hpst_3 hB2 hR2 => ?_)
  have hx17_3' : rb_3.x17 = 3#64 := by rw [hx17_3, hx17_2']; rfl
  have hpst_3' : rb_3.pstate = subPState 3#64 4#64 := by rw [hpst_3, hx17_2']; rfl
  have hx1_3' : rb_3.x1 = sp + 0x5d50#64 := by rw [hx1_3, BitVec.add_assoc]; congr 1
  have hx8_3' : rb_3.x8 = (sp + 0x0f50#64) + 16#64 := by
    rw [hx8_3, show (sp + 0x0d50#64) + 512#64 = sp + 0x0f50#64 by rw [BitVec.add_assoc]; congr 1]
  refine step_kgNttE_branch_taken hpst_3' (by decide) ?_
  refine Reaches.mono_pre (by sep_perm)
    (step_kgNttE_one_iter rb_3 (dq := .full) hp7 hsp16 ha3 hz_bnd hb3 hinv_3 hx1_3' hx8_3'
      (by rw [hx17_3']; change (sp + 0x0950#64) + 0x600#64 = sp + 0x0f50#64; rw [BitVec.add_assoc]; congr 1)
      (s23 := s23_3) (zInit := z_3) (out0 := out3) (old6358 := rb_2.x8)
      (Frame := ptsTo (sp + 0x5bd0#64) .full prf4 ∗ ptsTo (sp + 0x5c50#64) .full prf5 ∗
        ptsTo (sp + 0x5cd0#64) .full prf6 ∗
        ptsTo (sp + 0x0950#64) .full (poly32Bytes (PolyVec128 (neonPolyNttBinomial16 (neonCbd2Poly16 prf4)))) ∗
        ptsTo (sp + 0x0b50#64) .full (poly32Bytes (PolyVec128 (neonPolyNttBinomial16 (neonCbd2Poly16 prf5)))) ∗
        ptsTo (sp + 0x0d50#64) .full (poly32Bytes (PolyVec128 (neonPolyNttBinomial16 (neonCbd2Poly16 prf6)))) ∗ Frame)
      fun rb_4 s23_4 z_4 hinv_4 _ _ _ hpst_4 hB3 hR3 => ?_)
  have hpst_4' : rb_4.pstate = subPState 4#64 4#64 := by rw [hpst_4, hx17_3']; rfl
  refine step_kgNttE_branch_exit hpst_4' ?_
  refine Reaches.mono_pre ?_
    (hcont rb_4 s23_4 z_4 rb_3.x8 hinv_4.hsp hinv_4.hx29 hB0 hR0 hB1 hR1 hB2 hR2 hB3 hR3)
  rw [polyVec4Sep_mkVec4,
      show (sp + 0x0950#64) + 0x0200#64 = sp + 0x0b50#64 by rw [BitVec.add_assoc]; congr 1,
      show (sp + 0x0950#64) + 0x0400#64 = sp + 0x0d50#64 by rw [BitVec.add_assoc]; congr 1,
      show (sp + 0x0950#64) + 0x0600#64 = sp + 0x0f50#64 by rw [BitVec.add_assoc]; congr 1]
  sep_perm

private theorem step_kgNttE_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) {sp : BitVec 64} {sigma : List (BitVec 8)}
    {s23 zInit out0 out1 out2 out3 : Fin 32 → BitVec 128} {old6358 : BitVec 64}
    {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hsig : sigma.length = 32)
    (hsp16 : sp.toNat % 16 = 0)
    (hsp_hi : sp.toNat + 0x6400 ≤ 2 ^ 64)
    (hz_bnd : (pl.atomAddr zetaAtom.id).toNat + 256 ≤ 2 ^ 64)
    (hinv : KgELoopInv sp (pl.atomAddr zetaAtom.id) rb)
    (hx1 : rb.x1 = sp + 0x5bd0#64)
    (hx17 : rb.x17 = 0#64)
    (hx8 : rb.x8 = (sp + 0x0950#64) + 16#64)
    (hcont : ∀ (rbOut : MachineRegs) (eHat16 : Fin 4 → Poly16)
        (s23Out zOut : Fin 32 → BitVec 128) (last6358 : BitVec 64),
      rbOut.sp = sp →
      rbOut.x29 = sp + 0x63a0#64 →
      Vec4Represents 1664 eHat16 ((sampleVecCbd2 4 sigma 4).map polyNtt) →
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x69a4#64)
        (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗
         regsOwn rbOut ∗
         kgCbd2CstSlots sp ∗
         ptsTo (sp + 0x5bd0#64) .full (shake256List 128 (sigma ++ [4#8])) ∗
         ptsTo (sp + 0x5c50#64) .full (shake256List 128 (sigma ++ [5#8])) ∗
         ptsTo (sp + 0x5cd0#64) .full (shake256List 128 (sigma ++ [6#8])) ∗
         ptsTo (sp + 0x5d50#64) .full (shake256List 128 (sigma ++ [7#8])) ∗
         vecSlotsFrom sp .full s23Out 0x680 0 23 ∗
         ptsTo (sp + 0x6358#64) .full (leBytes64 last6358) ∗
         ptsTo (sp + 0x5250#64) .full (poly32Bytes zOut) ∗
         polyVec4Sep (sp + 0x0950#64) .full eHat16 ∗ Frame) post) :
    Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x53e0#64)
      (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗
       regsOwn rb ∗
       kgCbd2CstSlots sp ∗
       ptsTo (sp + 0x5bd0#64) .full (shake256List 128 (sigma ++ [4#8])) ∗
       ptsTo (sp + 0x5c50#64) .full (shake256List 128 (sigma ++ [5#8])) ∗
       ptsTo (sp + 0x5cd0#64) .full (shake256List 128 (sigma ++ [6#8])) ∗
       ptsTo (sp + 0x5d50#64) .full (shake256List 128 (sigma ++ [7#8])) ∗
       vecSlotsFrom sp .full s23 0x680 0 23 ∗
       ptsTo (sp + 0x6358#64) .full (leBytes64 old6358) ∗
       ptsTo (sp + 0x5250#64) .full (poly32Bytes zInit) ∗
       ptsTo (sp + 0x0950#64) .full (poly32Bytes out0) ∗
       ptsTo (sp + 0x0b50#64) .full (poly32Bytes out1) ∗
       ptsTo (sp + 0x0d50#64) .full (poly32Bytes out2) ∗
       ptsTo (sp + 0x0f50#64) .full (poly32Bytes out3) ∗ Frame) post := by
  refine step_kgNttE_loop_prf rb
    (shake256List_length 128 (sigma ++ [4#8]))
    (shake256List_length 128 (sigma ++ [5#8]))
    (shake256List_length 128 (sigma ++ [6#8]))
    (shake256List_length 128 (sigma ++ [7#8]))
    hsp16 hsp_hi hz_bnd hinv hx1 hx17 hx8
    fun rbOut s23Out zOut last6358 hsp h29 hB0 hR0 hB1 hR1 hB2 hR2 hB3 hR3 => ?_
  obtain ⟨hE0, hE1, hE2, hE3⟩ := sampleVecCbd2_eHat4_getD hsig
  refine hcont rbOut _ s23Out zOut last6358 hsp h29 ?_
  intro ⟨i, hi⟩
  match i with
  | 0 => change PolyBounded16 _ _ ∧ PolyRepresents _ (((sampleVecCbd2 4 sigma 4).map polyNtt).getD 0 zeroPoly)
         rw [mkVec4Poly16_val_0, hE0]; exact ⟨hB0, hR0⟩
  | 1 => change PolyBounded16 _ _ ∧ PolyRepresents _ (((sampleVecCbd2 4 sigma 4).map polyNtt).getD 1 zeroPoly)
         rw [mkVec4Poly16_val_1, hE1]; exact ⟨hB1, hR1⟩
  | 2 => change PolyBounded16 _ _ ∧ PolyRepresents _ (((sampleVecCbd2 4 sigma 4).map polyNtt).getD 2 zeroPoly)
         rw [mkVec4Poly16_val_2, hE2]; exact ⟨hB2, hR2⟩
  | 3 => change PolyBounded16 _ _ ∧ PolyRepresents _ (((sampleVecCbd2 4 sigma 4).map polyNtt).getD 3 zeroPoly)
         rw [mkVec4Poly16_val_3, hE3]; exact ⟨hB3, hR3⟩
  | n + 4 => omega

end LoopIrreducible

private theorem kg_genSlots16_23_eq (sp : BitVec 64) (f : Nat → BitVec 128) :
    genSlots16 sp 0x0680 f 23 =
      vecSlotsFrom sp .full (fun i => f i.val) 0x0680 0 23 := by
  simp only [genSlots16, vecSlotsFrom, Nat.reduceAdd, Carbon.sepConj_emp]

private theorem with_scratch512_at {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (scratchPtr : BitVec 64) {post : BitVec 64 → SepProp}
    (hp : P ⊢ ptsToUninit scratchPtr 512 ∗ R)
    (hcont : ∀ z : Fin 32 → BitVec 128,
      Reaches onExit pc (ptsTo scratchPtr .full (poly32Bytes z) ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre hp (reaches_with_scratch512 hcont)

private theorem restore_scratch512_at {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (scratchPtr : BitVec 64) {z : Fin 32 → BitVec 128} {post : BitVec 64 → SepProp}
    (hp : P ⊢ ptsTo scratchPtr .full (poly32Bytes z) ∗ R)
    (hcont : Reaches onExit pc (ptsToUninit scratchPtr 512 ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre hp (reaches_restore_scratch512 hcont)

private theorem with_kg_s23_at {onExit : ProcessOutcome → Prop} {pc sp : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (hp : P ⊢ ptsToUninit (sp + 0x0680#64) 0x0170 ∗ R)
    (h : ∀ s23 : Fin 32 → BitVec 128,
      Reaches onExit pc (vecSlotsFrom sp .full s23 0x0680 0 23 ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hp ?_
  change Reaches onExit pc (ptsToUninit (sp + BitVec.ofNat 64 0x0680) (16 * 23) ∗ R) post
  refine reaches_with_genSlots16 0x0680 23 (by decide) fun f => ?_
  rw [kg_genSlots16_23_eq sp f]
  exact h (fun i => f i.val)

private theorem restore_kg_s23_at {onExit : ProcessOutcome → Prop} {pc sp : BitVec 64}
    {s23 : Fin 32 → BitVec 128} {P R : SepProp} {post : BitVec 64 → SepProp}
    (hp : P ⊢ vecSlotsFrom sp .full s23 0x0680 0 23 ∗ R)
    (h : Reaches onExit pc (ptsToUninit (sp + 0x0680#64) 0x0170 ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hp ?_
  rw [vecSlotsFrom_eq_ptsTo sp .full s23 0x0680 0 23 (by decide)]
  refine forget_ptsTo_at (addr := sp + BitVec.ofNat 64 (0x0680 + 16 * 0)) ?_
  rw [vecs128BytesFrom_length]
  exact h

private theorem with_cell8_at {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (addr : BitVec 64) {post : BitVec 64 → SepProp}
    (hp : P ⊢ ptsToUninit addr 8 ∗ R)
    (h : ∀ w : BitVec 64, Reaches onExit pc (ptsTo addr .full (leBytes64 w) ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hp ?_
  refine Reaches.materialize_uninit addr 8 fun bs hbs => ?_
  have hbs64 : bs = leBytes64 (word64OfBytesLE bs 0) := by
    rw [Carbon.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := 0) (by omega),
        List.drop_zero, List.take_of_length_le (by omega)]
  rw [hbs64]
  exact h (word64OfBytesLE bs 0)

private theorem forget_kgCbd2CstSlots {onExit : ProcessOutcome → Prop} {pc sp : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (hcont : Reaches onExit pc
      ((ptsToUninit (sp + 0x0660#64) 0x0020 ∗ ptsToUninit (sp + 0x07f0#64) 0x0160) ∗ R) post)
    (hp : P ⊢ kgCbd2CstSlots sp ∗ R := by sep_cancel; exact Entails.refl _) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hp ?_
  unfold kgCbd2CstSlots
  refine forget_ptsTo_at (addr := sp + 0x0660#64) ?_
  refine forget_ptsTo_at (addr := sp + 0x0670#64) ?_
  refine forget_ptsTo_at (addr := sp + 0x07f0#64) ?_
  refine forget_ptsTo_at (addr := sp + 0x0800#64) ?_
  refine forget_ptsTo_at (addr := sp + 0x0810#64) ?_
  refine forget_ptsTo_at (addr := sp + 0x0820#64) ?_
  refine forget_ptsTo_at (addr := sp + 0x0830#64) ?_
  refine forget_ptsTo_at (addr := sp + 0x0840#64) ?_
  refine forget_ptsTo_at (addr := sp + 0x0850#64) ?_
  refine forget_ptsTo_at (addr := sp + 0x0860#64) ?_
  refine forget_ptsTo_at (addr := sp + 0x0870#64) ?_
  refine forget_ptsTo_at (addr := sp + 0x0880#64) ?_
  refine forget_ptsTo_at (addr := sp + 0x0890#64) ?_
  refine forget_ptsTo_at (addr := sp + 0x08a0#64) ?_
  refine forget_ptsTo_at (addr := sp + 0x08b0#64) ?_
  refine forget_ptsTo_at (addr := sp + 0x08c0#64) ?_
  refine forget_ptsTo_at (addr := sp + 0x08d0#64) ?_
  refine forget_ptsTo_at (addr := sp + 0x08e0#64) ?_
  refine forget_ptsTo_at (addr := sp + 0x08f0#64) ?_
  refine forget_ptsTo_at (addr := sp + 0x0900#64) ?_
  refine forget_ptsTo_at (addr := sp + 0x0910#64) ?_
  refine forget_ptsTo_at (addr := sp + 0x0920#64) ?_
  refine forget_ptsTo_at (addr := sp + 0x0930#64) ?_
  refine forget_ptsTo_at (addr := sp + 0x0940#64) ?_
  simp only [Carbon.length_leBytes128]
  refine rw_sep_at (sp_uninit_split sp 0x0660 16 16).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x0930 16 16).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x0920 16 32).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x0910 16 48).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x0900 16 64).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x08f0 16 80).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x08e0 16 96).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x08d0 16 112).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x08c0 16 128).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x08b0 16 144).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x08a0 16 160).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x0890 16 176).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x0880 16 192).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x0870 16 208).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x0860 16 224).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x0850 16 240).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x0840 16 256).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x0830 16 272).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x0820 16 288).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x0810 16 304).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x0800 16 320).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x07f0 16 336).symm ?_
  exact Reaches.mono_pre (by sep_perm) hcont

private theorem with_kg_code_zeta {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {pl : LinkPlacement} {P R : SepProp} {post : BitVec 64 → SepProp}
    (hcont : Reaches onExit pc
      (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗
       KyberKeyGenLoadedCtx pl ∗ R) post)
    (hp : P ⊢ KyberKeyGenLoadedCtx pl ∗ R := by sep_cancel; exact Entails.refl _) :
    Reaches onExit pc P post := by
  have hcz : KyberKeyGenLoadedCtx pl ⊢
      CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗
        KyberKeyGenLoadedCtx pl := by
    have h1 : KyberKeyGenLoadedCtx pl ⊢ KyberKeyGenLoadedCtx pl ∗ KyberKeyGenLoadedCtx pl := by
      rw [← Carbon.pers_dup (KyberKeyGenLoadedCtx pl)]; exact Entails.refl _
    have h2 : KyberKeyGenLoadedCtx pl ⊢
        (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl) ∗
          KyberKeyGenLoadedCtx pl :=
      h1.trans (Carbon.sepConj_mono_left _
        (h1.trans (Carbon.sepConj_mono (ctx_kyberKeyGenNeon pl) (ctx_zeta pl))))
    exact h2.trans (by rw [Carbon.sepConj_assoc]; exact Entails.refl _)
  refine Reaches.mono_pre (hp.trans (Carbon.sepConj_mono_left R hcz)) ?_
  refine Reaches.mono_pre (by sep_perm) hcont

section FullClosure
attribute [local irreducible] KyberKeyGenLoadedCtx shake256List kgCbd2CstSlots polyVec4Sep
  poly32Bytes PolyVec128 vecSlotsFrom CodeAtomLoaded RODataAtomLoaded

/-- Complete `eHat` `cbd2` + forward NTT proof (`+0x527c → +0x69a4`): buffer copy, 4-iteration
`cbd2` + forward NTT, and full scratch reclamation. -/
private theorem step_kgNoiseE_cbd_ntt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : KyberKeyGenPlacement pl)
    {sp : BitVec 64} {remCap : Nat} {sigma : List (BitVec 8)}
    {rbK : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsig : sigma.length = 32)
    (hsp16 : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 0x6400 ≤ 2 ^ 64)
    (hrb_sp : rbK.sp = sp) (hrb_fp : rbK.x29 = sp + 0x63a0#64)
    (hrb_x19 : rbK.x19 = pl.atomAddr zetaAtom.id)
    (hrb_x21 : rbK.x21 = sp + 0x5250#64)
    (hrb_x23 : rbK.x23 = sp + 0x0950#64)
    (hcont :
      let eHat := (sampleVecCbd2 4 sigma 4).map polyNtt
      ∀ (rb3 : MachineRegs) (eHat16 : Fin 4 → Poly16),
        rb3.sp = sp →
        rb3.x29 = sp + 0x63a0#64 →
        Vec4Represents 1664 eHat16 eHat →
        Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x69a4#64)
          (KyberKeyGenLoadedCtx pl ∗ regsOwn rb3 ∗ StackBelow sp remCap ∗
           ptsToUninit (sp + 0x0040#64) 0x0910 ∗
           polyVec4Sep (sp + 0x0950#64) .full eHat16 ∗
           ptsToUninit (sp + 0x1150#64) 0x1080 ∗
           ptsToUninit (sp + 0x51d0#64) 0x1190 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x527c#64)
      (KyberKeyGenLoadedCtx pl ∗ regsOwn rbK ∗ StackBelow sp remCap ∗
       ptsToUninit (sp + 0x0040#64) 0x0620 ∗
       ptsToUninit (sp + 0x0680#64) 0x0170 ∗
       kgCbd2CstSlots sp ∗
       ptsToUninit (sp + 0x0950#64) 0x1880 ∗
       ptsToUninit (sp + 0x51d0#64) 0x0080 ∗
       (let s32 := sigma.take 32
        ptsTo (sp + 0x5250#64) .full (shake256List 128 (s32 ++ [7#8])) ∗
        ptsToUninit (sp + 0x52d0#64) 0x0760 ∗
        ptsTo (sp + 0x5a30#64) .full (shake256List 128 (s32 ++ [4#8])) ∗
        ptsTo (sp + 0x5ab0#64) .full (shake256List 128 (s32 ++ [5#8])) ∗
        ptsTo (sp + 0x5b30#64) .full (shake256List 128 (s32 ++ [6#8]))) ∗
       ptsToUninit (sp + 0x5bb0#64) 0x07b0 ∗ R) post := by
  have htake : sigma.take 32 = sigma := by rw [← hsig, List.take_length]
  dsimp only
  rw [htake]
  have hu_0950 : ptsToUninit (sp + 0x0950#64) 0x1880 =
      (ptsToUninit (sp + 0x0950#64) 512 ∗ ptsToUninit (sp + 0x0b50#64) 512 ∗
       ptsToUninit (sp + 0x0d50#64) 512 ∗ ptsToUninit (sp + 0x0f50#64) 512 ∗
       ptsToUninit (sp + 0x1150#64) 0x1080) := by
    rw [sp_uninit_split sp 0x0950 512 0x1680, sp_uninit_split sp 0x0b50 512 0x1480,
        sp_uninit_split sp 0x0d50 512 0x1280, sp_uninit_split sp 0x0f50 512 0x1080]
  have hu_52d0 : ptsToUninit (sp + 0x52d0#64) 0x0760 =
      (ptsToUninit (sp + 0x52d0#64) 0x0180 ∗ ptsToUninit (sp + 0x5450#64) 0x05e0) := by
    rw [sp_uninit_split sp 0x52d0 0x0180 0x05e0]
  have hu_5bb0 : ptsToUninit (sp + 0x5bb0#64) 0x07b0 =
      (ptsToUninit (sp + 0x5bb0#64) 0x0020 ∗ ptsToUninit (sp + 0x5bd0#64) 0x0200 ∗
       ptsToUninit (sp + 0x5dd0#64) 0x0588 ∗ ptsToUninit (sp + 0x6358#64) 8) := by
    rw [sp_uninit_split sp 0x5bb0 0x0020 0x0790, sp_uninit_split sp 0x5bd0 0x0200 0x0590,
        sp_uninit_split sp 0x5dd0 0x0588 8]
  rw [hu_0950, hu_52d0, hu_5bb0]
  refine with_kg_code_zeta (pl := pl) ?_
  refine Reaches.mono_pre (by sep_perm)
    (step_kgE_copy rbK hsp16 hrb_sp hrb_x19 hrb_x21 hrb_x23 hrb_fp
      (shake256List_length 128 (sigma ++ [4#8]))
      (shake256List_length 128 (sigma ++ [5#8]))
      (shake256List_length 128 (sigma ++ [6#8]))
      (shake256List_length 128 (sigma ++ [7#8]))
      (R := RODataAtomLoaded zetaAtom pl ∗ KyberKeyGenLoadedCtx pl ∗ StackBelow sp remCap ∗
        ptsToUninit (sp + 0x0040#64) 0x0620 ∗ ptsToUninit (sp + 0x0680#64) 0x0170 ∗
        kgCbd2CstSlots sp ∗
        ptsToUninit (sp + 0x0950#64) 512 ∗ ptsToUninit (sp + 0x0b50#64) 512 ∗
        ptsToUninit (sp + 0x0d50#64) 512 ∗ ptsToUninit (sp + 0x0f50#64) 512 ∗
        ptsToUninit (sp + 0x1150#64) 0x1080 ∗
        ptsToUninit (sp + 0x51d0#64) 0x0080 ∗ ptsToUninit (sp + 0x52d0#64) 0x0180 ∗
        ptsToUninit (sp + 0x5450#64) 0x05e0 ∗ ptsToUninit (sp + 0x5bb0#64) 0x0020 ∗
        ptsToUninit (sp + 0x5dd0#64) 0x0588 ∗ ptsToUninit (sp + 0x6358#64) 8 ∗ R)
      fun rbE hinvE hx1E hx17E hx8E => ?_)
  refine rw_sep_at (sp_uninit_split sp 0x5250 0x0080 0x0180).symm ?_
  refine with_scratch512_at (sp + 0x5250#64) (by sep_cancel; exact Entails.refl _) fun zInit => ?_
  refine with_scratch512_at (sp + 0x0950#64) (by sep_cancel; exact Entails.refl _) fun out0 => ?_
  refine with_scratch512_at (sp + 0x0b50#64) (by sep_cancel; exact Entails.refl _) fun out1 => ?_
  refine with_scratch512_at (sp + 0x0d50#64) (by sep_cancel; exact Entails.refl _) fun out2 => ?_
  refine with_scratch512_at (sp + 0x0f50#64) (by sep_cancel; exact Entails.refl _) fun out3 => ?_
  refine with_kg_s23_at (sp := sp) (by sep_cancel; exact Entails.refl _) fun s23_0 => ?_
  refine with_cell8_at (sp + 0x6358#64) (by sep_cancel; exact Entails.refl _) fun old6358 => ?_
  refine Reaches.mono_pre (by sep_perm)
    (step_kgNttE_loop rbE hsig hsp16 hsp_bnd hpl.zeta_bound hinvE hx1E hx17E hx8E
      (s23 := s23_0) (zInit := zInit)
      (out0 := out0) (out1 := out1) (out2 := out2) (out3 := out3) (old6358 := old6358)
      (Frame := KyberKeyGenLoadedCtx pl ∗ StackBelow sp remCap ∗
        ptsToUninit (sp + 0x0040#64) 0x0620 ∗ ptsToUninit (sp + 0x1150#64) 0x1080 ∗
        ptsToUninit (sp + 0x51d0#64) 0x0080 ∗ ptsToUninit (sp + 0x5450#64) 0x05e0 ∗
        ptsToUninit (sp + 0x5a30#64) 0x0080 ∗ ptsToUninit (sp + 0x5ab0#64) 0x0080 ∗
        ptsToUninit (sp + 0x5b30#64) 0x0080 ∗ ptsToUninit (sp + 0x5bb0#64) 0x0020 ∗
        ptsToUninit (sp + 0x5dd0#64) 0x0588 ∗ R)
      fun rb3 eHat16 s23Out zOut last6358 hsp3 hfp3 hRepE => ?_)
  refine Reaches.mono_pre
    (Entails.trans (Carbon.sepConj_elim_right _ _) (Carbon.sepConj_elim_right _ _)) ?_
  refine restore_scratch512_at (sp + 0x5250#64) (by sep_cancel; exact Entails.refl _) ?_
  refine restore_kg_s23_at (sp := sp) (by sep_cancel; exact Entails.refl _) ?_
  refine forget_kgCbd2CstSlots (sp := sp) ?_
  refine forget_ptsTo_at (addr := sp + 0x6358#64) (bs := leBytes64 last6358) ?_
  refine forget_ptsTo_at (addr := sp + 0x5bd0#64) (bs := shake256List 128 (sigma ++ [4#8])) ?_
  refine forget_ptsTo_at (addr := sp + 0x5c50#64) (bs := shake256List 128 (sigma ++ [5#8])) ?_
  refine forget_ptsTo_at (addr := sp + 0x5cd0#64) (bs := shake256List 128 (sigma ++ [6#8])) ?_
  refine forget_ptsTo_at (addr := sp + 0x5d50#64) (bs := shake256List 128 (sigma ++ [7#8])) ?_
  rw [Carbon.length_leBytes64,
      shake256List_length, shake256List_length, shake256List_length, shake256List_length]
  have hm_0040 :
      (ptsToUninit (sp + 0x0040#64) 0x0620 ∗ ptsToUninit (sp + 0x0660#64) 0x0020 ∗
       ptsToUninit (sp + 0x0680#64) 0x0170 ∗ ptsToUninit (sp + 0x07f0#64) 0x0160) =
      ptsToUninit (sp + 0x0040#64) 0x0910 := by
    rw [sp_uninit_split sp 0x0040 0x0620 0x02f0, sp_uninit_split sp 0x0660 0x0020 0x02d0,
        sp_uninit_split sp 0x0680 0x0170 0x0160]
  have hm_51d0 :
      (ptsToUninit (sp + 0x51d0#64) 0x0080 ∗ ptsToUninit (sp + 0x5250#64) 512 ∗
       ptsToUninit (sp + 0x5450#64) 0x05e0 ∗ ptsToUninit (sp + 0x5a30#64) 0x0080 ∗
       ptsToUninit (sp + 0x5ab0#64) 0x0080 ∗ ptsToUninit (sp + 0x5b30#64) 0x0080 ∗
       ptsToUninit (sp + 0x5bb0#64) 0x0020 ∗ ptsToUninit (sp + 0x5bd0#64) 128 ∗
       ptsToUninit (sp + 0x5c50#64) 128 ∗ ptsToUninit (sp + 0x5cd0#64) 128 ∗
       ptsToUninit (sp + 0x5d50#64) 128 ∗ ptsToUninit (sp + 0x5dd0#64) 0x0588 ∗
       ptsToUninit (sp + 0x6358#64) 8) =
      ptsToUninit (sp + 0x51d0#64) 0x1190 := by
    rw [sp_uninit_split sp 0x51d0 0x0080 0x1110, sp_uninit_split sp 0x5250 512 0x0f10,
        sp_uninit_split sp 0x5450 0x05e0 0x0930, sp_uninit_split sp 0x5a30 0x0080 0x08b0,
        sp_uninit_split sp 0x5ab0 0x0080 0x0830, sp_uninit_split sp 0x5b30 0x0080 0x07b0,
        sp_uninit_split sp 0x5bb0 0x0020 0x0790, sp_uninit_split sp 0x5bd0 128 0x0710,
        sp_uninit_split sp 0x5c50 128 0x0690, sp_uninit_split sp 0x5cd0 128 0x0610,
        sp_uninit_split sp 0x5d50 128 0x0590, sp_uninit_split sp 0x5dd0 0x0588 8]
  refine rw_sep_at hm_0040 ?_
  refine rw_sep_at hm_51d0 ?_
  refine Reaches.mono_pre ?_ (hcont rb3 eHat16 hsp3 hfp3 hRepE)
  sep_perm

/-- Discharges `KgNoiseECbdNttSpec` (`+0x527c → +0x69a4`). -/
theorem kg_noiseE_cbd_ntt_ok : KgNoiseECbdNttSpec := by
  constructor
  intro onExit pl hpl sp remCap sigma rbK R post hsig hsp16 hsp_bnd hrb_sp hrb_fp hrb_x19
    hrb_x21 hrb_x23 hcont
  unfold kgNoiseEPostKeccakOff kgNoiseE4Bufs
  refine forget_ptsTo_at (addr := sp + 0x0950#64) (bs := List.replicate 0x0800 0#8) ?_
  rw [List.length_replicate]
  refine rw_sep_at (sp_uninit_split sp 0x0950 0x0800 0x1080).symm ?_
  refine Reaches.mono_pre ?_
    (step_kgNoiseE_cbd_ntt hpl hsig hsp16 hsp_bnd hrb_sp hrb_fp hrb_x19 hrb_x21 hrb_x23 hcont)
  dsimp only
  sep_perm

end FullClosure

end LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenNoiseECbdNtt
