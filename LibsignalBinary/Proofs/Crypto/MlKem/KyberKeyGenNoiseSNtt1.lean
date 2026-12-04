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
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedCbdBase
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNttPure
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNtt8hBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs
import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdPerm
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdShifts
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNttStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNttStep
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt

/-!
# `sHat` Forward Binomial NTT Layers 1–5 (`KyberKeyGenNoiseSNtt1`)

Proves `kg_noiseS_ntt1_ok : KgNoiseSNtt1Spec` (`+0x4124 .. +0x4db0` of `kyberKeyGenNeonAtom`):
single-iteration forward binomial NTT layers 1–5 (`803` instructions) reading `v` from
`[sp + 0x0950 .. sp + 0x0b50)` and writing `vecBinomAfter8 v` into
`outPtr = (sp + 0x21d0#64) + (idx <<< 9)`:
- Carves one `0xc8c`-byte region slice (`+0x4124 .. +0x4db0`) once and factors all four
  relocation-free sub-atoms (`1a` `0x26c` B, `1b` `0x2f8` B, `2a` `0x398` B, `2b` `0x390` B)
  through it so `decide +kernel` avoids scanning the full 29 KB atom repeatedly.
- Steps each chunk with `FromSeedNttStep.fromseed_ntt_steps` (plus 6-insn `ntt768_chunk_steps`
  at chunk `2a` entry for `outPtr = (sp + 0x21d0) + (idx <<< 9)`), reusing `FromSeedNtt8hBase`
  cut states (`cut1aSimd`, `cut1aSc15`, `cut1bSc15`, `cut2aSimdE`, `cut2aSc15`, `cut2aOut`)
  and `FromSeedNttPure` (`nttS1..nttS4`, `cut4334Simd`, `mont_02..mont_31`, `s1_f00..s5_f31`).
- Materializes `ptsToUninit (sp + 0x0680#64) 0x0170` and `ptsToUninit outPtr 512` via
  `FromSeedCbdBase.reaches_with_vecSlots` and restores the scratch region to `ptsToUninit` on exit.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 400000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenNoiseSNtt1

open Arm64 (leBytes128)
open Arm64.Process (ProcessOutcome)
open Carbon (
  Entails MachineRegs Reaches SepProp SimdRegs
  ptsTo ptsToUninit regsOwn pers_dup sepConj_mono sepConj_elim_right
)
open Carbon.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon22kyber_generate_keypairKj4_Kj600_Kjc60_Kj620_Kj2_Kj80_EB8Atom
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs (zetaAtom vecSlotsFrom)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase (
  bind_regs reaches_enter_named_subAtom reaches_exit_named_subAtom poly32Bytes
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedPolyBase (vecStage8h vecBinomAfter8)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedCbdBase (
  vecSlots32_sp_eq_poly32 reaches_with_vecSlots reaches_restore_vecSlots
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
  cut4334Simd
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNtt8hBase (
  NttSc15 initSc15 packSc15
  cut1aSimd cut1aSc15 cut1bSc15 cut2aSimdE cut2aSc15 cut2aOut
  fm00 fm01 fm02 fm03 fm04 fm05 fm06 fm07 fm08 fm09 fm10 fm11 fm12 fm13 fm14 fm15
  fm16 fm17 fm18 fm19 fm20 fm21 fm22 fm23 fm24 fm25 fm26 fm27 fm28 fm29 fm30 fm31
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (subAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs (
  kyberKeyGenNeonAtom KyberKeyGenLoadedCtx ctx_kyberKeyGenNeon kgCbd2CstSlots
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenNoiseSBase (
  kgNoiseSPostCbdOff kgNoiseSMidNttOff KgSLoopInv KgNoiseSNtt1Spec
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step (ntt768ChunkStepsTac)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNttStep (
  outPoly32Slots outPoly32Slots_eq_poly32 fromseedNttStepsTac
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16)

/-! ## 1. Tight Region Slice & Four Relocation-Free Sub-Atoms (`+0x4124 .. +0x4db0`) -/

private theorem kyberKeyGenNeonAtom_len : kyberKeyGenNeonAtom.bytes.length = 29396 := by
  decide +kernel

private def ntt1RegionBytes : List (BitVec 8) :=
  slice_atom_bytes%
    rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon22kyber_generate_keypairKj4_Kj600_Kjc60_Kj620_Kj2_Kj80_EB8Atom
    0x4124 0xc8c

private theorem ntt1RegionBytes_eq :
    ntt1RegionBytes = (kyberKeyGenNeonAtom.bytes.drop 0x4124).take 0xc8c := by
  decide +kernel

private theorem kg_drop_take_of_region (rel len : Nat) (h : rel + len ≤ 0xc8c := by decide) :
    (kyberKeyGenNeonAtom.bytes.drop (0x4124 + rel)).take len =
      (ntt1RegionBytes.drop rel).take len := by
  rw [ntt1RegionBytes_eq, List.drop_take, List.drop_drop, List.take_take,
      Nat.min_eq_left (by omega)]

private def subKgNtt1aBytes : List (BitVec 8) :=
  slice_atom_bytes%
    rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon22kyber_generate_keypairKj4_Kj600_Kjc60_Kj620_Kj2_Kj80_EB8Atom
    0x4124 0x26c

private def subKgNtt1bBytes : List (BitVec 8) :=
  slice_atom_bytes%
    rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon22kyber_generate_keypairKj4_Kj600_Kjc60_Kj620_Kj2_Kj80_EB8Atom
    0x4390 0x2f8

private def subKgNtt2aBytes : List (BitVec 8) :=
  slice_atom_bytes%
    rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon22kyber_generate_keypairKj4_Kj600_Kjc60_Kj620_Kj2_Kj80_EB8Atom
    0x4688 0x398

private def subKgNtt2bBytes : List (BitVec 8) :=
  slice_atom_bytes%
    rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon22kyber_generate_keypairKj4_Kj600_Kjc60_Kj620_Kj2_Kj80_EB8Atom
    0x4a20 0x390

private def subKgNtt1a : CodeAtom := subAtom 99511 subKgNtt1aBytes
private def subKgNtt1b : CodeAtom := subAtom 99512 subKgNtt1bBytes
private def subKgNtt2a : CodeAtom := subAtom 99513 subKgNtt2aBytes
private def subKgNtt2b : CodeAtom := subAtom 99514 subKgNtt2bBytes

private theorem subKgNtt1aBytes_eq :
    subKgNtt1aBytes = (kyberKeyGenNeonAtom.bytes.drop 0x4124).take 0x26c := by
  rw [show (0x4124 : Nat) = 0x4124 + 0 from rfl, kg_drop_take_of_region 0 0x26c]
  decide +kernel

private theorem subKgNtt1bBytes_eq :
    subKgNtt1bBytes = (kyberKeyGenNeonAtom.bytes.drop 0x4390).take 0x2f8 := by
  rw [show (0x4390 : Nat) = 0x4124 + 0x26c from rfl, kg_drop_take_of_region 0x26c 0x2f8]
  decide +kernel

private theorem subKgNtt2aBytes_eq :
    subKgNtt2aBytes = (kyberKeyGenNeonAtom.bytes.drop 0x4688).take 0x398 := by
  rw [show (0x4688 : Nat) = 0x4124 + 0x564 from rfl, kg_drop_take_of_region 0x564 0x398]
  decide +kernel

private theorem subKgNtt2bBytes_eq :
    subKgNtt2bBytes = (kyberKeyGenNeonAtom.bytes.drop 0x4a20).take 0x390 := by
  rw [show (0x4a20 : Nat) = 0x4124 + 0x8fc from rfl, kg_drop_take_of_region 0x8fc 0x390]
  decide +kernel

/-! ## 2. `15`-Slot Stack Scratch Bundle (`[sp + 0x6f0 .. sp + 0x7e0]`) & Output Helpers -/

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

private theorem kg_vecSlots23_split (sp : BitVec 64) (s23 : Fin 32 → BitVec 128) :
    vecSlotsFrom sp .full s23 0x680 0 23 =
      (kgNttScratch15 sp (initSc15 s23) ∗ kgNttUnused8 sp s23) := by
  simp only [vecSlotsFrom, Nat.reduceAdd, Nat.reduceMod]
  unfold kgNttScratch15 kgNttUnused8 initSc15
  sep_perm

private theorem kg_vecSlots23_unsplit (sp : BitVec 64) (s23 : Fin 32 → BitVec 128)
    (sc : NttSc15) :
    (kgNttScratch15 sp sc ∗ kgNttUnused8 sp s23) =
      vecSlotsFrom sp .full (packSc15 s23 sc) 0x680 0 23 := by
  simp only [vecSlotsFrom, Nat.reduceAdd, Nat.reduceMod]
  unfold kgNttScratch15 kgNttUnused8 packSc15
  sep_perm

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

/-! ## 3. Four-Chunk Symbolic Execution (`1a`, `1b`, `2a`, `2b`) -/

/-- Chunk 1a (`+0x4124 .. +0x4390`, `155` instrs): Layer 7 + first half of Stage `8h` (`vCnt = 8`). -/
private theorem step_kg_ntt1_1a {onExit : ProcessOutcome → Prop} {pl' : LinkPlacement}
    (rb : MachineRegs) {sp : BitVec 64} {v : Fin 32 → BitVec 128} {sc : NttSc15}
    {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hsp16 : sp.toNat % 16 = 0)
    (hrb_sp : rb.sp = sp)
    (hcont : ∀ fp1 : BitVec 32,
      Reaches onExit (pl'.atomAddr subKgNtt1a.id + 0x26c#64)
        (CodeAtomLoaded subKgNtt1a pl' ∗
         regsOwn { rb with x3 := 0#64, x10 := 0x0313#64, fpsr := fp1,
                           simd := cut1aSimd (nttS1 v) (nttS2 v) } ∗
         vecSlotsFrom sp .full v 0x950 0 32 ∗
         kgNttScratch15 sp (cut1aSc15 sc (nttS1 v) (nttS2 v)) ∗ Frame) post) :
    Reaches onExit (pl'.atomAddr subKgNtt1a.id + 0#64)
      (CodeAtomLoaded subKgNtt1a pl' ∗ regsOwn rb ∗
       vecSlotsFrom sp .full v 0x950 0 32 ∗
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
  have hregs : rb1 = { rb with x3 := 0#64, x10 := 0x0313#64, fpsr := rb1.fpsr,
                               simd := cut1aSimd (nttS1 v) (nttS2 v) } := by
    rw [hrb1]
    cases rb
    dsimp only [cut1aSimd, nttS1, nttS2] at hrb_sp ⊢
    rw [hrb_sp]
    simp +zetaDelta only [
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
  simp +zetaDelta only [
    mont_02, add_montMul_comm,
    s1_f00, s1_f01, s1_f02, s1_f06, s1_f07, s1_f08, s1_f09, s1_f10,
    s1_f16, s1_f17, s1_f18, s1_f19, s1_f20, s1_f21, s1_f22, s1_f23,
    s2_f02, s2_f08, s2_f09, s2_f10]
  sep_cancel

/-- Chunk 1b (`+0x4390 .. +0x4688`, `190` instrs): second half of Stage `8h` (`vCnt = 8`) + first half
of Stage `8h` (`vCnt = 4`). -/
private theorem step_kg_ntt1_1b {onExit : ProcessOutcome → Prop} {pl' : LinkPlacement}
    (rb : MachineRegs) {sp : BitVec 64} {s1 s2 : Fin 32 → BitVec 128} {sc : NttSc15}
    {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hsp16 : sp.toNat % 16 = 0)
    (hrb_sp : rb.sp = sp)
    (hrb_x10 : rb.x10 = 0x0313#64)
    (hs2 : vecStage8h 8 2 s1 = s2)
    (hsimd : rb.simd = cut1aSimd s1 s2)
    (hcont : ∀ fp1 : BitVec 32,
      Reaches onExit (pl'.atomAddr subKgNtt1b.id + 0x2f8#64)
        (CodeAtomLoaded subKgNtt1b pl' ∗
         regsOwn { rb with x10 := 0xae55#64, fpsr := fp1,
                           simd := cut4334Simd s2 (vecStage8h 4 4 s2) } ∗
         kgNttScratch15 sp (cut1bSc15 s1 s2 (vecStage8h 4 4 s2)) ∗ Frame) post) :
    Reaches onExit (pl'.atomAddr subKgNtt1b.id + 0#64)
      (CodeAtomLoaded subKgNtt1b pl' ∗ regsOwn rb ∗
       kgNttScratch15 sp (cut1aSc15 sc s1 s2) ∗ Frame) post := by
  have hrb : rb =
      ⟨rb.x0, rb.x1, rb.x2, rb.x3, rb.x4, rb.x5, rb.x6, rb.x7,
       rb.x8, rb.x9, 0x0313#64, rb.x11, rb.x12, rb.x13, rb.x14, rb.x15,
       rb.x16, rb.x17, rb.x18, rb.x19, rb.x20, rb.x21, rb.x22, rb.x23,
       rb.x24, rb.x25, rb.x26, rb.x27, rb.x28, rb.x29, rb.x30, sp,
       rb.pstate, rb.fpsr, cut1aSimd s1 s2⟩ := by
    cases rb; dsimp only at hrb_sp hrb_x10 hsimd ⊢; rw [hrb_sp, hrb_x10, hsimd]
  rw [hrb]
  dsimp only [cut1aSimd, kgNttScratch15, cut1aSc15]
  fromseed_ntt_steps to 0x2f8
  apply bind_regs; intro rb1 hrb1
  have hregs : rb1 = { rb with x10 := 0xae55#64, fpsr := rb1.fpsr,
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

/-- Chunk 2a (`+0x4688 .. +0x4a20`, `230` instrs): second half of Stage `8h` (`vCnt = 4`) + first `24`
outputs of Stage `8h` (`vCnt = 2`). -/
private theorem step_kg_ntt1_2a {onExit : ProcessOutcome → Prop} {pl' : LinkPlacement}
    (rb : MachineRegs) {sp zetaAddr outPtr : BitVec 64}
    {s1 s2 s3 out0 : Fin 32 → BitVec 128} {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hsp16 : sp.toNat % 16 = 0)
    (hinv : KgSLoopInv sp zetaAddr rb)
    (hs3 : vecStage8h 4 4 s2 = s3)
    (hsimd : rb.simd = cut4334Simd s2 s3)
    (hout : (sp + 0x21d0#64) + (rb.x1 <<< 9) = outPtr)
    (hcont : ∀ fp1 : BitVec 32,
      Reaches onExit (pl'.atomAddr subKgNtt2a.id + 0x398#64)
        (CodeAtomLoaded subKgNtt2a pl' ∗
         regsOwn { rb with x1 := outPtr, x10 := 0xe93d#64, fpsr := fp1,
                           simd := cut2aSimdE s2 s3 (vecStage8h 2 8 s3) } ∗
         kgNttScratch15 sp (cut2aSc15 s2 s3) ∗
         ptsTo outPtr .full (poly32Bytes (cut2aOut out0 (vecStage8h 2 8 s3))) ∗ Frame) post) :
    Reaches onExit (pl'.atomAddr subKgNtt2a.id + 0#64)
      (CodeAtomLoaded subKgNtt2a pl' ∗ regsOwn rb ∗
       kgNttScratch15 sp (cut1bSc15 s1 s2 s3) ∗
       ptsTo outPtr .full (poly32Bytes out0) ∗ Frame) post := by
  rcases hinv with ⟨hsp, hx29, hx0, hx6, hx7, hx8, hx11, hx12, hx13, hx14, hx15,
    hx16, hx17, hx18, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28, hx30⟩
  have hrb : rb =
      ⟨0x4ebf#64, rb.x1, rb.x2, rb.x3, rb.x4, rb.x5, 0xf9be#64, 0x53be#64,
       0x2260#64, rb.x9, rb.x10, 0xf9fa#64, 0x47fa#64, 0x019b#64, 0x229b#64, 0x6833#64,
       0xf9dd#64, 0xc0dd#64, 0xf301#64, zetaAddr, sp + 0x0950#64, 0x997e#64, 0xfd57#64,
       0x9257#64, sp + 0x61d0#64, 0x03f9#64, 0x5ef9#64, 0x02dc#64, 0xd6dc#64,
       sp + 0x63a0#64, 0x0260#64, sp,
       rb.pstate, rb.fpsr, cut4334Simd s2 s3⟩ := by
    cases rb; simp_all
  rw [hrb]
  dsimp only [cut4334Simd, kgNttScratch15, cut1bSc15]
  ntt768_chunk_steps to 0x018
  apply bind_regs; intro rbM hrbM
  have hsp21d0 : Add.add (sp + 0x2000#64) 0x1d0#64 = sp + 0x21d0#64 := by
    change (sp + 0x2000#64) + 0x1d0#64 = _
    rw [BitVec.add_assoc]; rfl
  have hrbM' : rbM =
      ⟨0x4ebf#64, outPtr, rb.x2, rb.x3, rb.x4, rb.x5, 0xf9be#64, 0x53be#64,
       0x2260#64, rb.x9, 0x6c6e#64, 0xf9fa#64, 0x47fa#64, 0x019b#64, 0x229b#64, 0x6833#64,
       0xf9dd#64, 0xc0dd#64, 0xf301#64, zetaAddr, sp + 0x0950#64, 0x997e#64, 0xfd57#64,
       0x9257#64, sp + 0x61d0#64, 0x03f9#64, 0x5ef9#64, 0x02dc#64, 0xd6dc#64,
       sp + 0x63a0#64, 0x0260#64, sp,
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
    rw [hsp21d0, hout]
  rw [hrbM']
  rw [hrbM]
  dsimp only
  rw [← outPoly32Slots_eq_poly32 outPtr out0]
  unfold outPoly32Slots
  fromseed_ntt_steps to 0x398
  apply bind_regs; intro rb1 hrb1
  have hregs : rb1 =
      { rb with x1 := outPtr, x10 := 0xe93d#64, fpsr := rb1.fpsr,
                simd := cut2aSimdE s2 s3 (vecStage8h 2 8 s3) } := by
    rw [hrb1]
    cases rb
    dsimp only [cut2aSimdE] at *
    rw [hsp, hx29, hx0, hx6, hx7, hx8, hx11, hx12, hx13, hx14, hx15,
        hx16, hx17, hx18, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28, hx30]
    simp +zetaDelta only [
      mont_06, mont_07, mont_08, mont_09, mont_11, mont_12, mont_13, mont_14,
      add_montMul_comm,
      s3_f14, s3_f16, s3_f17, s3_f18, s3_f19,
      s3_f20, s3_f21, s3_f22, s3_f23, s3_f24, s3_f26, s3_f27, s3_f28, s3_f30, s3_f31,
      hs3,
      s4_f01, s4_f04, s4_f14, s4_f17, s4_f18, s4_f22, s4_f23, s4_f24]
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

/-- Chunk 2b (`+0x4a20 .. +0x4db0`, `228` instrs): remaining Stage `8h` (`vCnt = 2`) + full Stage `8h`
(`vCnt = 1`), producing `poly32Bytes (vecStage8h 1 16 s4)`. -/
private theorem step_kg_ntt1_2b {onExit : ProcessOutcome → Prop} {pl' : LinkPlacement}
    (rb : MachineRegs) {sp zetaAddr outPtr : BitVec 64}
    {s2 s3 s4 out0 : Fin 32 → BitVec 128} {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hsp16 : sp.toNat % 16 = 0)
    (hinv : KgSLoopInv sp zetaAddr rb)
    (hrb_x1 : rb.x1 = outPtr)
    (hrb_x10 : rb.x10 = 0xe93d#64)
    (hs3 : vecStage8h 4 4 s2 = s3)
    (hs4 : vecStage8h 2 8 s3 = s4)
    (hsimd : rb.simd = cut2aSimdE s2 s3 s4)
    (hcont : ∀ (fp1 : BitVec 32) (simdEnd : SimdRegs),
      simdEnd.v6 = 0x03020302030203020100010001000100#128 →
      simdEnd.v17 = dup8x16 0x0d01#16 →
      Reaches onExit (pl'.atomAddr subKgNtt2b.id + 0x390#64)
        (CodeAtomLoaded subKgNtt2b pl' ∗
         regsOwn { rb with x10 := rb.x9, fpsr := fp1, simd := simdEnd } ∗
         ptsTo (sp + 0x670#64) .full (leBytes128 0x03020302030203020100010001000100#128) ∗
         ptsTo outPtr .full (poly32Bytes (vecStage8h 1 16 s4)) ∗ Frame) post) :
    Reaches onExit (pl'.atomAddr subKgNtt2b.id + 0#64)
      (CodeAtomLoaded subKgNtt2b pl' ∗ regsOwn rb ∗
       ptsTo (sp + 0x670#64) .full (leBytes128 0x03020302030203020100010001000100#128) ∗
       ptsTo outPtr .full (poly32Bytes (cut2aOut out0 s4)) ∗ Frame) post := by
  rcases hinv with ⟨hsp, hx29, hx0, hx6, hx7, hx8, hx11, hx12, hx13, hx14, hx15,
    hx16, hx17, hx18, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28, hx30⟩
  have hrb : rb =
      ⟨0x4ebf#64, outPtr, rb.x2, rb.x3, rb.x4, rb.x5, 0xf9be#64, 0x53be#64,
       0x2260#64, rb.x9, 0xe93d#64, 0xf9fa#64, 0x47fa#64, 0x019b#64, 0x229b#64, 0x6833#64,
       0xf9dd#64, 0xc0dd#64, 0xf301#64, zetaAddr, sp + 0x0950#64, 0x997e#64, 0xfd57#64,
       0x9257#64, sp + 0x61d0#64, 0x03f9#64, 0x5ef9#64, 0x02dc#64, 0xd6dc#64,
       sp + 0x63a0#64, 0x0260#64, sp,
       rb.pstate, rb.fpsr, cut2aSimdE s2 s3 s4⟩ := by
    cases rb; simp_all
  rw [hrb]
  rw [← outPoly32Slots_eq_poly32 outPtr (cut2aOut out0 s4), outPoly32Slots_cut2aOut]
  dsimp only [cut2aSimdE]
  fromseed_ntt_steps to 0x390
  apply bind_regs; intro rb1 hrb1
  have hregs : rb1 = { rb with x10 := rb.x9, fpsr := rb1.fpsr, simd := rb1.simd } := by
    rw [hrb1]
    cases rb
    dsimp only at *
    rw [hsp, hx29, hx0, hx6, hx7, hx8, hx11, hx12, hx13, hx14, hx15,
        hx16, hx17, hx18, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28, hx30, hrb_x1]
  have hv6 : rb1.simd.v6 = 0x03020302030203020100010001000100#128 := by rw [hrb1]
  have hv17 : rb1.simd.v17 = dup8x16 0x0d01#16 := by rw [hrb1]
  rw [hregs]
  have hc := hcont rb1.fpsr rb1.simd hv6 hv17
  rw [← outPoly32Slots_eq_poly32 outPtr (vecStage8h 1 16 s4)] at hc
  unfold outPoly32Slots at hc
  refine Reaches.mono_pre ?_ hc
  simp only [
    mont_14, mont_15, mont_16, mont_17, mont_18, mont_19, mont_20, mont_21,
    mont_22, mont_23, mont_24, mont_25, mont_26, mont_27, mont_28, mont_29,
    mont_30, mont_31, add_montMul_comm,
    s3_f25, s3_f29, hs3,
    s4_f25, s4_f26, s4_f27, s4_f28, s4_f29, s4_f30, s4_f31, hs4,
    s5_f00, s5_f01, s5_f02, s5_f03, s5_f04, s5_f05, s5_f06, s5_f07,
    s5_f08, s5_f09, s5_f10, s5_f11, s5_f12, s5_f13, s5_f14, s5_f15,
    s5_f16, s5_f17, s5_f18, s5_f19, s5_f20, s5_f21, s5_f22, s5_f23,
    s5_f24, s5_f25, s5_f26, s5_f27, s5_f28, s5_f29, s5_f30, s5_f31]
  sep_cancel

/-! ## 4. Segment Assembly (`kg_noiseS_ntt1_ok : KgNoiseSNtt1Spec`) -/

private theorem kg_ntt1_core {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) {sp zetaAddr outPtr : BitVec 64}
    {v s23 out0 : Fin 32 → BitVec 128} {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hsp16 : sp.toNat % 16 = 0)
    (hinv : KgSLoopInv sp zetaAddr rb)
    (hout : (sp + 0x21d0#64) + (rb.x1 <<< 9) = outPtr)
    (hcont : ∀ (s23' : Fin 32 → BitVec 128) (fpEnd : BitVec 32) (simdEnd : SimdRegs),
      simdEnd.v6 = 0x03020302030203020100010001000100#128 →
      simdEnd.v17 = dup8x16 0x0d01#16 →
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x4db0#64)
        (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗
         regsOwn { rb with x1 := outPtr, x3 := 0#64, x10 := rb.x9, fpsr := fpEnd, simd := simdEnd } ∗
         ptsTo (sp + 0x670#64) .full (leBytes128 0x03020302030203020100010001000100#128) ∗
         ptsTo (sp + 0x0950#64) .full (poly32Bytes v) ∗
         vecSlotsFrom sp .full s23' 0x680 0 23 ∗
         ptsTo outPtr .full (poly32Bytes (vecBinomAfter8 v)) ∗ Frame) post) :
    Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x4124#64)
      (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ regsOwn rb ∗
       ptsTo (sp + 0x670#64) .full (leBytes128 0x03020302030203020100010001000100#128) ∗
       ptsTo (sp + 0x0950#64) .full (poly32Bytes v) ∗
       vecSlotsFrom sp .full s23 0x680 0 23 ∗
       ptsTo outPtr .full (poly32Bytes out0) ∗ Frame) post := by
  rw [← vecSlots32_sp_eq_poly32 sp 0x950 v (by decide +kernel),
      kg_vecSlots23_split sp s23]
  refine reaches_enter_named_subAtom (len := 0x26c) subKgNtt1a rfl kyberKeyGenNeonAtom_len
    subKgNtt1aBytes_eq fun pl1 hlink1 => ?_
  rw [show (CodeAtomLoaded subKgNtt1a pl1 ∗ regsOwn rb ∗ CodeAtomLoaded kyberKeyGenNeonAtom pl ∗
        ptsTo (sp + 0x670#64) .full (leBytes128 0x03020302030203020100010001000100#128) ∗
        vecSlotsFrom sp .full v 0x950 0 32 ∗
        (kgNttScratch15 sp (initSc15 s23) ∗ kgNttUnused8 sp s23) ∗
        ptsTo outPtr .full (poly32Bytes out0) ∗ Frame) =
      (CodeAtomLoaded subKgNtt1a pl1 ∗ regsOwn rb ∗
        vecSlotsFrom sp .full v 0x950 0 32 ∗ kgNttScratch15 sp (initSc15 s23) ∗
        (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗
         ptsTo (sp + 0x670#64) .full (leBytes128 0x03020302030203020100010001000100#128) ∗
         kgNttUnused8 sp s23 ∗ ptsTo outPtr .full (poly32Bytes out0) ∗ Frame)) by sep_perm]
  refine step_kg_ntt1_1a rb hsp16 hinv.hsp fun fp1 => ?_
  refine reaches_exit_named_subAtom subKgNtt1a rfl hlink1 (endOff := 0x4390) (by decide) ?_
  refine reaches_enter_named_subAtom (len := 0x2f8) subKgNtt1b rfl kyberKeyGenNeonAtom_len
    subKgNtt1bBytes_eq fun pl2 hlink2 => ?_
  rw [show (CodeAtomLoaded subKgNtt1b pl2 ∗
        regsOwn { rb with x3 := 0#64, x10 := 0x0313#64, fpsr := fp1,
                          simd := cut1aSimd (nttS1 v) (nttS2 v) } ∗
        CodeAtomLoaded kyberKeyGenNeonAtom pl ∗
        (vecSlotsFrom sp .full v 0x950 0 32 ∗
         kgNttScratch15 sp (cut1aSc15 (initSc15 s23) (nttS1 v) (nttS2 v)) ∗
         ptsTo (sp + 0x670#64) .full (leBytes128 0x03020302030203020100010001000100#128) ∗
         kgNttUnused8 sp s23 ∗ ptsTo outPtr .full (poly32Bytes out0) ∗ Frame)) =
      (CodeAtomLoaded subKgNtt1b pl2 ∗
        regsOwn { rb with x3 := 0#64, x10 := 0x0313#64, fpsr := fp1,
                          simd := cut1aSimd (nttS1 v) (nttS2 v) } ∗
        kgNttScratch15 sp (cut1aSc15 (initSc15 s23) (nttS1 v) (nttS2 v)) ∗
        (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ vecSlotsFrom sp .full v 0x950 0 32 ∗
         ptsTo (sp + 0x670#64) .full (leBytes128 0x03020302030203020100010001000100#128) ∗
         kgNttUnused8 sp s23 ∗ ptsTo outPtr .full (poly32Bytes out0) ∗ Frame)) by sep_perm]
  refine step_kg_ntt1_1b _ hsp16 hinv.hsp rfl rfl rfl fun fp2 => ?_
  refine reaches_exit_named_subAtom subKgNtt1b rfl hlink2 (endOff := 0x4688) (by decide) ?_
  let rb2a : MachineRegs :=
    { rb with x3 := 0#64, x10 := 0xae55#64, fpsr := fp2, simd := cut4334Simd (nttS2 v) (nttS3 v) }
  change Reaches onExit _ (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ regsOwn rb2a ∗ _) post
  have hinv2a : KgSLoopInv sp zetaAddr rb2a :=
    ⟨hinv.hsp, hinv.hx29, hinv.hx0, hinv.hx6, hinv.hx7, hinv.hx8, hinv.hx11, hinv.hx12,
     hinv.hx13, hinv.hx14, hinv.hx15, hinv.hx16, hinv.hx17, hinv.hx18, hinv.hx19, hinv.hx20,
     hinv.hx21, hinv.hx22, hinv.hx23, hinv.hx24, hinv.hx25, hinv.hx26, hinv.hx27, hinv.hx28,
     hinv.hx30⟩
  refine reaches_enter_named_subAtom (len := 0x398) subKgNtt2a rfl kyberKeyGenNeonAtom_len
    subKgNtt2aBytes_eq fun pl3 hlink3 => ?_
  refine Reaches.mono_pre ?_
    (step_kg_ntt1_2a rb2a (s1 := nttS1 v) (s2 := nttS2 v) (s3 := nttS3 v) (out0 := out0)
      (Frame := CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ vecSlotsFrom sp .full v 0x950 0 32 ∗
        ptsTo (sp + 0x670#64) .full (leBytes128 0x03020302030203020100010001000100#128) ∗
        kgNttUnused8 sp s23 ∗ Frame) hsp16 hinv2a rfl rfl hout fun fp3 => ?_)
  · dsimp only [nttS3]; sep_cancel
  refine reaches_exit_named_subAtom subKgNtt2a rfl hlink3 (endOff := 0x4a20) (by decide) ?_
  let rb2b : MachineRegs :=
    { rb with x1 := outPtr, x3 := 0#64, x10 := 0xe93d#64, fpsr := fp3,
              simd := cut2aSimdE (nttS2 v) (nttS3 v) (nttS4 v) }
  change Reaches onExit _ (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ regsOwn rb2b ∗ _) post
  have hinv2b : KgSLoopInv sp zetaAddr rb2b :=
    ⟨hinv.hsp, hinv.hx29, hinv.hx0, hinv.hx6, hinv.hx7, hinv.hx8, hinv.hx11, hinv.hx12,
     hinv.hx13, hinv.hx14, hinv.hx15, hinv.hx16, hinv.hx17, hinv.hx18, hinv.hx19, hinv.hx20,
     hinv.hx21, hinv.hx22, hinv.hx23, hinv.hx24, hinv.hx25, hinv.hx26, hinv.hx27, hinv.hx28,
     hinv.hx30⟩
  refine reaches_enter_named_subAtom (len := 0x390) subKgNtt2b rfl kyberKeyGenNeonAtom_len
    subKgNtt2bBytes_eq fun pl4 hlink4 => ?_
  refine Reaches.mono_pre ?_
    (step_kg_ntt1_2b rb2b (s2 := nttS2 v) (s3 := nttS3 v) (s4 := nttS4 v) (out0 := out0)
      (Frame := CodeAtomLoaded kyberKeyGenNeonAtom pl ∗
        vecSlotsFrom sp .full v 0x950 0 32 ∗
        (kgNttScratch15 sp (cut2aSc15 (nttS2 v) (nttS3 v)) ∗ kgNttUnused8 sp s23) ∗ Frame)
      hsp16 hinv2b rfl rfl rfl rfl rfl fun fp4 simdEnd hv6 hv17 => ?_)
  · dsimp only [nttS4]; sep_cancel
  refine reaches_exit_named_subAtom subKgNtt2b rfl hlink4 (endOff := 0x4db0) (by decide) ?_
  change Reaches onExit _
    (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗
     regsOwn { rb with x1 := outPtr, x3 := 0#64, x10 := rb.x9, fpsr := fp4, simd := simdEnd } ∗ _) post
  have hc := hcont (packSc15 s23 (cut2aSc15 (nttS2 v) (nttS3 v))) fp4 simdEnd hv6 hv17
  rw [← vecSlots32_sp_eq_poly32 sp 0x950 v (by decide +kernel),
      ← kg_vecSlots23_unsplit sp s23 (cut2aSc15 (nttS2 v) (nttS3 v))] at hc
  refine Reaches.mono_pre ?_ hc
  dsimp only [vecBinomAfter8, nttS1, nttS2, nttS3, nttS4]
  sep_cancel

/-- Discharges `KgNoiseSNtt1Spec` (`+0x4124 → +0x4db0`). -/
theorem kg_noiseS_ntt1_ok : KgNoiseSNtt1Spec := by
  constructor
  intro onExit pl _hpl sp prfPtr outPtr idx v rb R post hsp16 _hsp_bnd _hout16 _hout_bnd
    hout_shift hinv hx1 hx2 hx4 hx9 hcont
  have hUninit170 : ptsToUninit (sp + 0x0680#64) 0x0170 =
      ptsToUninit (sp + BitVec.ofNat 64 0x680) (16 * 23) := rfl
  have hUninitOut : ptsToUninit outPtr 512 =
      ptsToUninit (outPtr + BitVec.ofNat 64 0) (16 * 32) := by
    change ptsToUninit outPtr 512 = ptsToUninit (outPtr + 0#64) 512
    simp
  rw [hUninit170, hUninitOut]
  rw [show (KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗ kgCbd2CstSlots sp ∗
        ptsToUninit (sp + BitVec.ofNat 64 0x680) (16 * 23) ∗
        ptsTo (sp + 0x0950#64) .full (poly32Bytes v) ∗
        ptsToUninit (outPtr + BitVec.ofNat 64 0) (16 * 32) ∗ R) =
      (ptsToUninit (sp + BitVec.ofNat 64 0x680) (16 * 23) ∗
        (ptsToUninit (outPtr + BitVec.ofNat 64 0) (16 * 32) ∗
         KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗ kgCbd2CstSlots sp ∗
         ptsTo (sp + 0x0950#64) .full (poly32Bytes v) ∗ R)) by sep_perm]
  refine reaches_with_vecSlots 0x680 23 (by decide) (by decide) fun s23 => ?_
  rw [show (vecSlotsFrom sp .full s23 0x680 0 23 ∗
        (ptsToUninit (outPtr + BitVec.ofNat 64 0) (16 * 32) ∗
         KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗ kgCbd2CstSlots sp ∗
         ptsTo (sp + 0x0950#64) .full (poly32Bytes v) ∗ R)) =
      (ptsToUninit (outPtr + BitVec.ofNat 64 0) (16 * 32) ∗
        (vecSlotsFrom sp .full s23 0x680 0 23 ∗
         KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗ kgCbd2CstSlots sp ∗
         ptsTo (sp + 0x0950#64) .full (poly32Bytes v) ∗ R)) by sep_perm]
  refine reaches_with_vecSlots (sp := outPtr) 0 32 (by decide) (by decide) fun out0 => ?_
  have hOutEq : vecSlotsFrom outPtr .full out0 0 0 32 = ptsTo outPtr .full (poly32Bytes out0) := by
    rw [vecSlots32_sp_eq_poly32 outPtr 0 out0 (by decide +kernel)]
    simp
  rw [hOutEq]
  have ⟨cstRest, hCstEq⟩ :
      ∃ cstRest : SepProp,
        kgCbd2CstSlots sp =
          (ptsTo (sp + 0x670#64) .full (leBytes128 0x03020302030203020100010001000100#128) ∗
           cstRest) :=
    ⟨_, by unfold kgCbd2CstSlots; sep_perm⟩
  rw [hCstEq]
  have hDupCode :
      (ptsTo outPtr .full (poly32Bytes out0) ∗
       vecSlotsFrom sp .full s23 0x680 0 23 ∗
       KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗
       (ptsTo (sp + 0x670#64) .full (leBytes128 0x03020302030203020100010001000100#128) ∗
        cstRest) ∗
       ptsTo (sp + 0x0950#64) .full (poly32Bytes v) ∗ R) ⊢
      (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ regsOwn rb ∗
       ptsTo (sp + 0x670#64) .full (leBytes128 0x03020302030203020100010001000100#128) ∗
       ptsTo (sp + 0x0950#64) .full (poly32Bytes v) ∗
       vecSlotsFrom sp .full s23 0x680 0 23 ∗
       ptsTo outPtr .full (poly32Bytes out0) ∗
       (KyberKeyGenLoadedCtx pl ∗ cstRest ∗ R)) := by
    have h1 :
        (ptsTo outPtr .full (poly32Bytes out0) ∗
         vecSlotsFrom sp .full s23 0x680 0 23 ∗
         KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗
         (ptsTo (sp + 0x670#64) .full (leBytes128 0x03020302030203020100010001000100#128) ∗
          cstRest) ∗
         ptsTo (sp + 0x0950#64) .full (poly32Bytes v) ∗ R) =
        (KyberKeyGenLoadedCtx pl ∗
         (regsOwn rb ∗
          ptsTo (sp + 0x670#64) .full (leBytes128 0x03020302030203020100010001000100#128) ∗
          ptsTo (sp + 0x0950#64) .full (poly32Bytes v) ∗
          vecSlotsFrom sp .full s23 0x680 0 23 ∗
          ptsTo outPtr .full (poly32Bytes out0) ∗ cstRest ∗ R)) := by sep_perm
    rw [h1]
    conv => lhs; lhs; rw [pers_dup (KyberKeyGenLoadedCtx pl)]
    exact Entails.trans
      (sepConj_mono (sepConj_mono (ctx_kyberKeyGenNeon pl) (Entails.refl _)) (Entails.refl _))
      (by sep_perm)
  refine Reaches.mono_pre hDupCode ?_
  change Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x4124#64) _ post
  refine kg_ntt1_core rb hsp16 hinv (by rw [hx1]; exact hout_shift)
    fun s23' fpEnd simdEnd hv6 hv17 => ?_
  let rb' : MachineRegs :=
    { rb with x1 := outPtr, x3 := 0#64, x10 := rb.x9, fpsr := fpEnd, simd := simdEnd }
  have hinv' : KgSLoopInv sp (pl.atomAddr zetaAtom.id) rb' :=
    ⟨hinv.hsp, hinv.hx29, hinv.hx0, hinv.hx6, hinv.hx7, hinv.hx8, hinv.hx11, hinv.hx12,
     hinv.hx13, hinv.hx14, hinv.hx15, hinv.hx16, hinv.hx17, hinv.hx18, hinv.hx19, hinv.hx20,
     hinv.hx21, hinv.hx22, hinv.hx23, hinv.hx24, hinv.hx25, hinv.hx26, hinv.hx27, hinv.hx28,
     hinv.hx30⟩
  have hDrop :
      (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ regsOwn rb' ∗
       ptsTo (sp + 0x670#64) .full (leBytes128 0x03020302030203020100010001000100#128) ∗
       ptsTo (sp + 0x0950#64) .full (poly32Bytes v) ∗
       vecSlotsFrom sp .full s23' 0x680 0 23 ∗
       ptsTo outPtr .full (poly32Bytes (vecBinomAfter8 v)) ∗
       (KyberKeyGenLoadedCtx pl ∗ cstRest ∗ R)) ⊢
      (vecSlotsFrom sp .full s23' 0x680 0 23 ∗
       (KyberKeyGenLoadedCtx pl ∗ regsOwn rb' ∗
        (ptsTo (sp + 0x670#64) .full (leBytes128 0x03020302030203020100010001000100#128) ∗
         cstRest) ∗
        ptsTo (sp + 0x0950#64) .full (poly32Bytes v) ∗
        ptsTo outPtr .full (poly32Bytes (vecBinomAfter8 v)) ∗ R)) :=
    Entails.trans (sepConj_elim_right _ _) (by sep_perm)
  refine Reaches.mono_pre hDrop ?_
  refine reaches_restore_vecSlots 0x680 0 23 (by decide) ?_
  have hc := hcont rb' hinv' rfl hx2 rfl hx4 hx9 hx9 hv6 hv17
  rw [hUninit170, hCstEq] at hc
  change Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x4db0#64) _ post at hc
  exact Reaches.mono_pre (by sep_perm) hc

end LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenNoiseSNtt1
