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
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps -- proof-setup: allow-public-import

/-!
# Shared `cbd2` Transpose, Constant Sub-Bundles, & Scratch Bridges (`FromSeedCbdBase`)

Shared `stageC_transpose_eq` identity, `.rodata` stack-slot sub-bundles, `23`-slot scratch
decomposition, and `256`-byte output-half pair lemmas reused across `sHat` (`FromSeedCbd`) and
`eHat` (`FromSeedCbdE`) in `generate_keypair_compressed` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.FromSeedCbdBase

open Arm64 (leBytes64 leBytes128 word64OfBytesLE word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open Carbon (
  Dfrac SepProp Entails SimdRegs Reaches
  ptsTo ptsToUninit
  ptsTo_append ptsTo_uninit_of_full
  sepConj_mono_left bupd_frame_r
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs (
  cbd2CstSlots
  vecs128Bytes vecs128BytesFrom vecs128BytesFrom_length vecSlotsFrom vecSlotsFrom_eq_ptsTo
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase (
  poly32Bytes poly32Bytes_eq_vecs128Bytes poly32Bytes_of_pairs
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedCbdPure (
  decodeSimd_q128_0 decodeSimd_q128_step decodeSimd_q128_single
  tbl2Byte lane16_simdTbl2_16b lane8_pair_eq_lane16
  lane16_simdIns32_lane32 lane16_simdIns64_lane64
  transposeRow
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  simdIns32 simdIns64 simdTbl2_16b
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  lane8 lane16 lane32 lane64 fin8_cases ext_lane16
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdZip1_8h simdZip2_8h simdTrn1_8h simdTrn2_8h
  lane16_simdZip1_8h lane16_simdZip2_8h lane16_simdTrn1_8h lane16_simdTrn2_8h
)

/-! ## 1. Stage C `8 × 8` `i16` Transpose Identity (`stageC_transpose_eq`) -/

private theorem toNat_lane8 (v : BitVec 128) (i : Fin 16) :
    (lane8 v i).toNat = (v.toNat >>> (8 * i.val)) % 256 := by
  simp [lane8]

theorem stageC_transpose_eq (a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 128) :
    simdIns64 (simdIns32 (simdZip1_8h a0 a1) 1
        (lane32 (simdTbl2_16b a2 a3 0xfffefffefffefffe11100100fffefffe#128) 1)) 1
      (lane64 (simdIns32 (simdTbl2_16b a4 a5 0xfffefffe11100100fffefffefffefffe#128) 3
        (lane32 (simdTbl2_16b a6 a7 0x11100100fffefffefffefffefffefffe#128) 3)) 1) =
      transposeRow a0 a1 a2 a3 a4 a5 a6 a7 0 ∧
    simdIns64 (simdIns32 (simdTrn2_8h a0 a1) 1 (lane32 (simdZip1_8h a2 a3) 1)) 1
      (lane64 (simdIns32 (simdTbl2_16b a4 a5 0xfffefffe13120302fffefffefffefffe#128) 3
        (lane32 (simdTbl2_16b a6 a7 0x13120302fffefffefffefffefffefffe#128) 3)) 1) =
      transposeRow a0 a1 a2 a3 a4 a5 a6 a7 1 ∧
    simdIns64 (simdIns32 (simdTbl2_16b a0 a1 0xfffefffefffefffefffefffe15140504#128) 1
        (lane32 (simdTrn1_8h a2 a3) 1)) 1
      (lane64 (simdIns32 (simdZip1_8h a4 a5) 3
        (lane32 (simdTbl2_16b a6 a7 0x15140504fffefffefffefffefffefffe#128) 3)) 1) =
      transposeRow a0 a1 a2 a3 a4 a5 a6 a7 2 ∧
    simdIns64 (simdIns32 (simdTbl2_16b a0 a1 0xfffefffefffefffefffefffe17160706#128) 1
        (lane32 (simdTrn2_8h a2 a3) 1)) 1
      (lane64 (simdIns32 (simdTbl2_16b a4 a5 0xfffefffe17160706fffefffefffefffe#128) 3
        (lane32 (simdZip1_8h a6 a7) 3)) 1) =
      transposeRow a0 a1 a2 a3 a4 a5 a6 a7 3 ∧
    simdIns64 (simdIns32 (simdZip2_8h a0 a1) 1
        (lane32 (simdTbl2_16b a2 a3 0xfffefffefffefffe19180908fffefffe#128) 1)) 1
      (lane64 (simdIns32 (simdTrn1_8h a4 a5) 3
        (lane32 (simdTbl2_16b a6 a7 0x19180908fffefffefffefffefffefffe#128) 3)) 1) =
      transposeRow a0 a1 a2 a3 a4 a5 a6 a7 4 ∧
    simdIns64 (simdIns32 (simdTbl2_16b a0 a1 0xfffefffefffefffefffefffe1b1a0b0a#128) 1
        (lane32 (simdZip2_8h a2 a3) 1)) 1
      (lane64 (simdIns32 (simdTrn2_8h a4 a5) 3
        (lane32 (simdTbl2_16b a6 a7 0x1b1a0b0afffefffefffefffefffefffe#128) 3)) 1) =
      transposeRow a0 a1 a2 a3 a4 a5 a6 a7 5 ∧
    simdIns64 (simdIns32 (simdTbl2_16b a0 a1 0xfffefffefffefffefffefffe1d1c0d0c#128) 1
        (lane32 (simdTbl2_16b a2 a3 0xfffefffefffefffe1d1c0d0cfffefffe#128) 1)) 1
      (lane64 (simdIns32 (simdZip2_8h a4 a5) 3 (lane32 (simdTrn1_8h a6 a7) 3)) 1) =
      transposeRow a0 a1 a2 a3 a4 a5 a6 a7 6 ∧
    simdIns64 (simdIns32 (simdTbl2_16b a0 a1 0xfffefffefffefffefffefffe1f1e0f0e#128) 1
        (lane32 (simdTbl2_16b a2 a3 0xfffefffefffefffe1f1e0f0efffefffe#128) 1)) 1
      (lane64 (simdIns32 (simdTbl2_16b a4 a5 0xfffefffe1f1e0f0efffefffefffefffe#128) 3
        (lane32 (simdZip2_8h a6 a7) 3)) 1) =
      transposeRow a0 a1 a2 a3 a4 a5 a6 a7 7 := by
  have hp0 (v : BitVec 128) : lane8 v 1  ++ lane8 v 0  = lane16 v 0 := lane8_pair_eq_lane16 v 0
  have hp1 (v : BitVec 128) : lane8 v 3  ++ lane8 v 2  = lane16 v 1 := lane8_pair_eq_lane16 v 1
  have hp2 (v : BitVec 128) : lane8 v 5  ++ lane8 v 4  = lane16 v 2 := lane8_pair_eq_lane16 v 2
  have hp3 (v : BitVec 128) : lane8 v 7  ++ lane8 v 6  = lane16 v 3 := lane8_pair_eq_lane16 v 3
  have hp4 (v : BitVec 128) : lane8 v 9  ++ lane8 v 8  = lane16 v 4 := lane8_pair_eq_lane16 v 4
  have hp5 (v : BitVec 128) : lane8 v 11 ++ lane8 v 10 = lane16 v 5 := lane8_pair_eq_lane16 v 5
  have hp6 (v : BitVec 128) : lane8 v 13 ++ lane8 v 12 = lane16 v 6 := lane8_pair_eq_lane16 v 6
  have hp7 (v : BitVec 128) : lane8 v 15 ++ lane8 v 14 = lane16 v 7 := lane8_pair_eq_lane16 v 7
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
    apply ext_lane16; intro j
    induction j using fin8_cases <;>
      simp [lane16_simdIns64_lane64, lane16_simdIns32_lane32,
        lane16_simdTbl2_16b, tbl2Byte, toNat_lane8, transposeRow,
        lane16_simdZip1_8h, lane16_simdZip2_8h, lane16_simdTrn1_8h, lane16_simdTrn2_8h,
        hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7])

/-! ## 2. Disjoint Constant Sub-Bundles, Scratch Slots, & Output Half Pairs -/

@[expose] def cbdCstNtt (sp : BitVec 64) : SepProp :=
  ptsTo (sp + 0x5e0#64) .full (leBytes128 0x07060706030203020504050401000100#128) ∗
  ptsTo (sp + 0x5f0#64) .full (leBytes128 0x03020302030203020100010001000100#128)

@[expose] def cbdCstA (sp : BitVec 64) : SepProp :=
  ptsTo (sp + 0x860#64) .full (leBytes128 0xffffff03ffffff02ffffff01ffffff00#128) ∗
  ptsTo (sp + 0x870#64) .full (leBytes128 0xffffff07ffffff06ffffff05ffffff04#128) ∗
  ptsTo (sp + 0x880#64) .full (leBytes128 0xffffff0bffffff0affffff09ffffff08#128) ∗
  ptsTo (sp + 0x890#64) .full (leBytes128 0xffffff0fffffff0effffff0dffffff0c#128)

@[expose] def cbdCstB (sp : BitVec 64) : SepProp :=
  ptsTo (sp + 0x770#64) .full (leBytes128 0xfffefffe1f1e0f0efffefffefffefffe#128) ∗
  ptsTo (sp + 0x7a0#64) .full (leBytes128 0xfffefffefffefffefffefffe1d1c0d0c#128) ∗
  ptsTo (sp + 0x7c0#64) .full (leBytes128 0x1b1a0b0afffefffefffefffefffefffe#128) ∗
  ptsTo (sp + 0x7d0#64) .full (leBytes128 0xfffefffefffefffefffefffe1b1a0b0a#128) ∗
  ptsTo (sp + 0x800#64) .full (leBytes128 0xfffefffe17160706fffefffefffefffe#128) ∗
  ptsTo (sp + 0x850#64) .full (leBytes128 0xfffefffefffefffe11100100fffefffe#128)

@[expose] def cbdCst8b0 (sp : BitVec 64) : SepProp :=
  ptsTo (sp + 0x8b0#64) .full (leBytes128 0xfffefffe11100100fffefffefffefffe#128)

@[expose] def cbdCstC (sp : BitVec 64) : SepProp :=
  ptsTo (sp + 0x780#64) .full (leBytes128 0xfffefffefffefffefffefffe1f1e0f0e#128) ∗
  ptsTo (sp + 0x790#64) .full (leBytes128 0xfffefffefffefffe1f1e0f0efffefffe#128) ∗
  ptsTo (sp + 0x7b0#64) .full (leBytes128 0xfffefffefffefffe1d1c0d0cfffefffe#128) ∗
  ptsTo (sp + 0x7e0#64) .full (leBytes128 0x19180908fffefffefffefffefffefffe#128) ∗
  ptsTo (sp + 0x7f0#64) .full (leBytes128 0xfffefffefffefffe19180908fffefffe#128) ∗
  ptsTo (sp + 0x810#64) .full (leBytes128 0xfffefffefffefffefffefffe17160706#128) ∗
  ptsTo (sp + 0x820#64) .full (leBytes128 0x15140504fffefffefffefffefffefffe#128) ∗
  ptsTo (sp + 0x830#64) .full (leBytes128 0xfffefffefffefffefffefffe15140504#128) ∗
  ptsTo (sp + 0x840#64) .full (leBytes128 0x13120302fffefffefffefffefffefffe#128) ∗
  ptsTo (sp + 0x8a0#64) .full (leBytes128 0xfffefffe13120302fffefffefffefffe#128) ∗
  ptsTo (sp + 0x8c0#64) .full (leBytes128 0x11100100fffefffefffefffefffefffe#128)

theorem cbd2CstSlots_split (sp : BitVec 64) :
    cbd2CstSlots sp =
      (cbdCstNtt sp ∗ cbdCstA sp ∗ cbdCstB sp ∗ cbdCst8b0 sp ∗ cbdCstC sp) := by
  unfold cbd2CstSlots cbdCstNtt cbdCstA cbdCstB cbdCst8b0 cbdCstC
  sep_perm

/-- Values for the `19` transpose scratch `16`-byte slots `[sp + 0x600 .. sp + 0x710)` and
`[sp + 0x740 .. sp + 0x760)`. -/
structure Scratch19Vals where
  q00 : BitVec 128
  q01 : BitVec 128
  q02 : BitVec 128
  q03 : BitVec 128
  q04 : BitVec 128
  q05 : BitVec 128
  q06 : BitVec 128
  q07 : BitVec 128
  q08 : BitVec 128
  q09 : BitVec 128
  q10 : BitVec 128
  q11 : BitVec 128
  q12 : BitVec 128
  q13 : BitVec 128
  q14 : BitVec 128
  q15 : BitVec 128
  q16 : BitVec 128
  q20 : BitVec 128
  q21 : BitVec 128

@[expose] def cbdScratch19 (sp : BitVec 64) (s : Scratch19Vals) : SepProp :=
  ptsTo (sp + 0x600#64) .full (leBytes128 s.q00) ∗
  ptsTo (sp + 0x610#64) .full (leBytes128 s.q01) ∗
  ptsTo (sp + 0x620#64) .full (leBytes128 s.q02) ∗
  ptsTo (sp + 0x630#64) .full (leBytes128 s.q03) ∗
  ptsTo (sp + 0x640#64) .full (leBytes128 s.q04) ∗
  ptsTo (sp + 0x650#64) .full (leBytes128 s.q05) ∗
  ptsTo (sp + 0x660#64) .full (leBytes128 s.q06) ∗
  ptsTo (sp + 0x670#64) .full (leBytes128 s.q07) ∗
  ptsTo (sp + 0x680#64) .full (leBytes128 s.q08) ∗
  ptsTo (sp + 0x690#64) .full (leBytes128 s.q09) ∗
  ptsTo (sp + 0x6a0#64) .full (leBytes128 s.q10) ∗
  ptsTo (sp + 0x6b0#64) .full (leBytes128 s.q11) ∗
  ptsTo (sp + 0x6c0#64) .full (leBytes128 s.q12) ∗
  ptsTo (sp + 0x6d0#64) .full (leBytes128 s.q13) ∗
  ptsTo (sp + 0x6e0#64) .full (leBytes128 s.q14) ∗
  ptsTo (sp + 0x6f0#64) .full (leBytes128 s.q15) ∗
  ptsTo (sp + 0x700#64) .full (leBytes128 s.q16) ∗
  ptsTo (sp + 0x740#64) .full (leBytes128 s.q20) ∗
  ptsTo (sp + 0x750#64) .full (leBytes128 s.q21)

@[expose] def packScratch23 (s : Scratch19Vals) (q710 q720a q720b q760 : BitVec 128) :
    Fin 32 → BitVec 128 :=
  fun i => match i.val with
    | 0 => s.q00 | 1 => s.q01 | 2 => s.q02 | 3 => s.q03
    | 4 => s.q04 | 5 => s.q05 | 6 => s.q06 | 7 => s.q07
    | 8 => s.q08 | 9 => s.q09 | 10 => s.q10 | 11 => s.q11
    | 12 => s.q12 | 13 => s.q13 | 14 => s.q14 | 15 => s.q15
    | 16 => s.q16 | 17 => q710 | 18 => q720a | 19 => q720b
    | 20 => s.q20 | 21 => s.q21 | _ => q760

theorem vecSlots23_unpack (sp : BitVec 64) (f : Fin 32 → BitVec 128) :
    vecSlotsFrom sp .full f 0x600 0 23 =
      (cbdScratch19 sp ⟨f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8, f 9, f 10, f 11,
          f 12, f 13, f 14, f 15, f 16, f 20, f 21⟩ ∗
       ptsTo (sp + 0x710#64) .full (leBytes128 (f 17)) ∗
       ptsTo (sp + 0x720#64) .full (leBytes128 (f 18) ++ leBytes128 (f 19)) ∗
       ptsTo (sp + 0x760#64) .full (leBytes128 (f 22))) := by
  have hp : (ptsTo (sp + 0x720#64) .full (leBytes128 (f 18)) ∗
      ptsTo (sp + 0x730#64) .full (leBytes128 (f 19))) =
      ptsTo (sp + 0x720#64) .full (leBytes128 (f 18) ++ leBytes128 (f 19)) := by
    rw [ptsTo_append (by simp), Carbon.length_leBytes128, BitVec.add_assoc]; rfl
  unfold cbdScratch19
  simp only [vecSlotsFrom]
  have hf : ∀ (n : Nat) (h : n < 32), (⟨n, h⟩ : Fin 32) = Fin.ofNat 32 n := by
    intro n h; ext; simp [Nat.mod_eq_of_lt h]
  simp only [hf, Fin.ofNat_eq_cast]
  rw [← hp]
  sep_perm

theorem vecSlots23_pack (sp : BitVec 64) (s : Scratch19Vals)
    (q710 q720a q720b q760 : BitVec 128) :
    (cbdScratch19 sp s ∗
     ptsTo (sp + 0x710#64) .full (leBytes128 q710) ∗
     ptsTo (sp + 0x720#64) .full (leBytes128 q720a ++ leBytes128 q720b) ∗
     ptsTo (sp + 0x760#64) .full (leBytes128 q760)) =
    vecSlotsFrom sp .full (packScratch23 s q710 q720a q720b q760) 0x600 0 23 := by
  rw [vecSlots23_unpack]
  rfl

/-- `8 × 32`-byte `stp q` output pairs covering a `256`-byte polynomial half at `base`. -/
@[expose] def outHalf8 (base : BitVec 64) (g : Fin 16 → BitVec 128) : SepProp :=
  ptsTo base .full (leBytes128 (g 0) ++ leBytes128 (g 1)) ∗
  ptsTo (base + 0x20#64) .full (leBytes128 (g 2) ++ leBytes128 (g 3)) ∗
  ptsTo (base + 0x40#64) .full (leBytes128 (g 4) ++ leBytes128 (g 5)) ∗
  ptsTo (base + 0x60#64) .full (leBytes128 (g 6) ++ leBytes128 (g 7)) ∗
  ptsTo (base + 0x80#64) .full (leBytes128 (g 8) ++ leBytes128 (g 9)) ∗
  ptsTo (base + 0xa0#64) .full (leBytes128 (g 10) ++ leBytes128 (g 11)) ∗
  ptsTo (base + 0xc0#64) .full (leBytes128 (g 12) ++ leBytes128 (g 13)) ∗
  ptsTo (base + 0xe0#64) .full (leBytes128 (g 14) ++ leBytes128 (g 15))

theorem ptsTo_poly32_eq_two_outHalf8 (base : BitVec 64) (f : Fin 32 → BitVec 128) :
    ptsTo base .full (poly32Bytes f) =
      (outHalf8 base (fun i => f ⟨i.val, by omega⟩) ∗
       outHalf8 (base + 0x100#64) (fun i => f ⟨16 + i.val, by omega⟩)) := by
  unfold outHalf8
  rw [← poly32Bytes_of_pairs f rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl]
  repeat rw [ptsTo_append (by simp)]
  simp only [List.length_append, Carbon.length_leBytes128, BitVec.add_assoc, ← BitVec.ofNat_add]
  sep_perm

theorem vecSlots32_sp_eq_poly32 (sp : BitVec 64) (off : Nat) (f : Fin 32 → BitVec 128)
    (hbnd : off + 512 ≤ 2 ^ 64) :
    vecSlotsFrom sp .full f off 0 32 =
      ptsTo (sp + BitVec.ofNat 64 off) .full (poly32Bytes f) := by
  rw [vecSlotsFrom_eq_ptsTo sp .full f off 0 32 hbnd]
  change ptsTo (sp + BitVec.ofNat 64 off) .full (vecs128Bytes f) = _
  rw [← poly32Bytes_eq_vecs128Bytes]

private theorem vecs128BytesFrom_word128 {bs : List (BitVec 8)} (k n : Nat)
    (hk : k + n ≤ 32) (hbs : 16 * (k + n) ≤ bs.length) :
    vecs128BytesFrom (fun i : Fin 32 => word128OfBytesLE bs (16 * i.val)) k n =
      (bs.drop (16 * k)).take (16 * n) := by
  induction n generalizing k with
  | zero => simp [vecs128BytesFrom]
  | succ m ih =>
    dsimp only [vecs128BytesFrom]
    have hkm : k % 32 = k := Nat.mod_eq_of_lt (by omega)
    simp only [hkm]
    rw [Carbon.Pure.leBytes128_word128OfBytesLE (by omega), ih (k + 1) (by omega) (by omega)]
    apply List.ext_getElem
    · simp only [List.length_append, List.length_take, List.length_drop]; omega
    · intro idx h1 h2
      simp only [List.length_append, List.length_take, List.length_drop] at h1
      simp only [List.getElem_append, List.length_take, List.length_drop]
      split_ifs <;> simp [List.getElem_take, List.getElem_drop]
      all_goals (congr 1; omega)

theorem reaches_with_vecSlots {onExit : ProcessOutcome → Prop} {pc sp : BitVec 64}
    (startOff n : Nat) (hbnd : startOff + 16 * n ≤ 2 ^ 64) (hn : n ≤ 32)
    {P : SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ f : Fin 32 → BitVec 128,
      Reaches onExit pc (vecSlotsFrom sp .full f startOff 0 n ∗ P) post) :
    Reaches onExit pc (ptsToUninit (sp + BitVec.ofNat 64 startOff) (16 * n) ∗ P) post := by
  refine Reaches.materialize_uninit (sp + BitVec.ofNat 64 startOff) (16 * n) fun bs hbs => ?_
  let f : Fin 32 → BitVec 128 := fun i => word128OfBytesLE bs (16 * i.val)
  have heq : vecs128BytesFrom f 0 n = bs := by
    rw [vecs128BytesFrom_word128 0 n (by omega) (by omega)]; simp [hbs]
  rw [← heq, ← vecSlotsFrom_eq_ptsTo sp .full f startOff 0 n hbnd]
  exact h f

theorem reaches_restore_vecSlots {onExit : ProcessOutcome → Prop} {pc sp : BitVec 64}
    (startOff k n : Nat) (hbnd : startOff + 16 * n ≤ 2 ^ 64)
    {f : Fin 32 → BitVec 128} {P : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (ptsToUninit (sp + BitVec.ofNat 64 startOff) (16 * n) ∗ P) post) :
    Reaches onExit pc (vecSlotsFrom sp .full f startOff k n ∗ P) post := by
  rw [vecSlotsFrom_eq_ptsTo sp .full f startOff k n hbnd]
  refine Reaches.bupd_left ?_ h
  have hu := ptsTo_uninit_of_full (sp + BitVec.ofNat 64 startOff) (vecs128BytesFrom f k n)
  rw [vecs128BytesFrom_length] at hu
  exact Entails.trans (sepConj_mono_left _ hu) (bupd_frame_r _ _)

theorem reaches_with_uninit64 {onExit : ProcessOutcome → Prop} {pc addr : BitVec 64}
    {P : SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ v : BitVec 64, Reaches onExit pc (ptsTo addr .full (leBytes64 v) ∗ P) post) :
    Reaches onExit pc (ptsToUninit addr 8 ∗ P) post := by
  refine Reaches.materialize_uninit addr 8 fun bs hbs => ?_
  have heq : leBytes64 (word64OfBytesLE bs 0) = bs := by
    rw [Carbon.Pure.leBytes64_word64OfBytesLE (by omega)]; simp [hbs]
  rw [← heq]
  exact h (word64OfBytesLE bs 0)

theorem reaches_restore_uninit64 {onExit : ProcessOutcome → Prop} {pc addr : BitVec 64}
    {v : BitVec 64} {P : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (ptsToUninit addr 8 ∗ P) post) :
    Reaches onExit pc (ptsTo addr .full (leBytes64 v) ∗ P) post := by
  refine Reaches.bupd_left ?_ h
  have hu := ptsTo_uninit_of_full addr (leBytes64 v)
  rw [Carbon.length_leBytes64] at hu
  exact Entails.trans (sepConj_mono_left _ hu) (bupd_frame_r _ _)

theorem split128_two64 (addr : BitVec 64) (dq : Dfrac) {bs : List (BitVec 8)}
    (hbs : bs.length = 128) :
    ptsTo addr dq bs =
      (ptsTo addr dq
        (leBytes128 (word128OfBytesLE bs 0) ++
         (leBytes128 (word128OfBytesLE bs 16) ++
          (leBytes128 (word128OfBytesLE bs 32) ++ leBytes128 (word128OfBytesLE bs 48)))) ∗
       ptsTo (addr + 64#64) dq
        (leBytes128 (word128OfBytesLE bs 64) ++
         (leBytes128 (word128OfBytesLE bs 80) ++
          (leBytes128 (word128OfBytesLE bs 96) ++ leBytes128 (word128OfBytesLE bs 112))))) := by
  have hb :
      (leBytes128 (word128OfBytesLE bs 0) ++
       (leBytes128 (word128OfBytesLE bs 16) ++
        (leBytes128 (word128OfBytesLE bs 32) ++ leBytes128 (word128OfBytesLE bs 48)))) ++
      (leBytes128 (word128OfBytesLE bs 64) ++
       (leBytes128 (word128OfBytesLE bs 80) ++
        (leBytes128 (word128OfBytesLE bs 96) ++ leBytes128 (word128OfBytesLE bs 112)))) = bs := by
    repeat rw [Carbon.Pure.leBytes128_word128OfBytesLE (by omega)]
    apply List.ext_getElem
    · simp [hbs]
    · intro idx h1 h2
      simp only [List.getElem_append, List.length_append, List.length_take, List.length_drop,
        hbs] at h1 ⊢
      split_ifs <;> simp [List.getElem_take, List.getElem_drop]
      all_goals (congr 1; omega)
  conv => lhs; rw [← hb]
  rw [ptsTo_append (by simp)]
  simp only [List.length_append, Carbon.length_leBytes128]

/-- Shared Stage B -> Stage C SIMD register interface (`+0x3b2c` / `+0x5340`). -/
structure StageBMid (s : SimdRegs)
    (a0 a1 a2 a3 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 128) : Prop where
  hv0  : s.v0  = 0xfffefffefffefffe11100100fffefffe#128
  hv1  : s.v1  = simdZip1_8h a2 a3
  hv3  : s.v3  = b2
  hv4  : s.v4  = b3
  hv5  : s.v5  = simdZip2_8h a2 a3
  hv6  : s.v6  = simdTrn1_8h a2 a3
  hv8  : s.v8  = 0xfffefffe1f1e0f0efffefffefffefffe#128
  hv9  : s.v9  = simdZip1_8h b0 b1
  hv10 : s.v10 = 0xfffefffe17160706fffefffefffefffe#128
  hv11 : s.v11 = a2
  hv12 : s.v12 = a3
  hv13 : s.v13 = a6
  hv14 : s.v14 = a7
  hv16 : s.v16 = 0xfffefffefffefffefffefffe1b1a0b0a#128
  hv19 : s.v19 = 0xfffefffefffefffefffefffe1d1c0d0c#128
  hv20 : s.v20 = simdTbl2_16b a0 a1 0xfffefffefffefffefffefffe1d1c0d0c#128
  hv21 : s.v21 = b0
  hv22 : s.v22 = b1
  hv24 : s.v24 = simdTbl2_16b b4 b5 0xfffefffe11100100fffefffefffefffe#128
  hv25 : s.v25 = 0x1b1a0b0afffefffefffefffefffefffe#128
  hv26 : s.v26 = b4
  hv27 : s.v27 = b5
  hv28 : s.v28 = b6
  hv29 : s.v29 = b7
  hv30 : s.v30 = a0
  hv31 : s.v31 = a1

theorem word128_q128_0 (v0 : BitVec 128) (rest : List (BitVec 8)) :
    word128OfBytesLE (leBytes128 v0 ++ rest) 0 = v0 :=
  decodeSimd_q128_0 v0 rest

theorem word128_q128_step (v0 : BitVec 128) (rest : List (BitVec 8)) (k : Nat) :
    word128OfBytesLE (leBytes128 v0 ++ rest) (16 + k) = word128OfBytesLE rest k :=
  decodeSimd_q128_step v0 rest k

theorem word128_q128_single (v0 : BitVec 128) :
    word128OfBytesLE (leBytes128 v0) 0 = v0 :=
  decodeSimd_q128_single v0

@[expose] def stageCScratch19
    (a0 a1 a2 a3 b2 b3 b4 b5 b6 b7 : BitVec 128) : Scratch19Vals where
  q00 := simdTbl2_16b b2 b3 0xfffefffefffefffe1d1c0d0cfffefffe#128
  q01 := simdZip2_8h b2 b3
  q02 := simdTbl2_16b b2 b3 0xfffefffefffefffe19180908fffefffe#128
  q03 := simdTrn2_8h b2 b3
  q04 := simdTrn1_8h b2 b3
  q05 := simdZip1_8h b2 b3
  q06 := simdIns32 (simdTbl2_16b b4 b5 0xfffefffe11100100fffefffefffefffe#128) 3
           (lane32 (simdTbl2_16b b6 b7 0x11100100fffefffefffefffefffefffe#128) 3)
  q07 := simdTbl2_16b a0 a1 0xfffefffefffefffefffefffe1f1e0f0e#128
  q08 := simdTbl2_16b a2 a3 0xfffefffefffefffe1f1e0f0efffefffe#128
  q09 := simdTbl2_16b a2 a3 0xfffefffefffefffe19180908fffefffe#128
  q10 := simdZip2_8h a0 a1
  q11 := simdTbl2_16b a0 a1 0xfffefffefffefffefffefffe17160706#128
  q12 := simdTrn2_8h a2 a3
  q13 := simdIns32 (simdTbl2_16b a0 a1 0xfffefffefffefffefffefffe1d1c0d0c#128) 1
           (lane32 (simdTbl2_16b a2 a3 0xfffefffefffefffe1d1c0d0cfffefffe#128) 1)
  q14 := simdTbl2_16b a0 a1 0xfffefffefffefffefffefffe15140504#128
  q15 := simdIns32 (simdTbl2_16b a0 a1 0xfffefffefffefffefffefffe1b1a0b0a#128) 1
           (lane32 (simdZip2_8h a2 a3) 1)
  q16 := simdTrn1_8h a2 a3
  q20 := simdTrn2_8h a0 a1
  q21 := simdZip1_8h a2 a3

@[expose] def cbdIterIdx {iter : Nat} (hiter : iter < 2) (k : Fin 16) : Fin 32 :=
  ⟨16 * iter + k.val, by omega⟩

theorem outHalf8_iters_eq_poly32 {h0 : 0 < 2} {h1 : 1 < 2}
    (base : BitVec 64) (f : Fin 32 → BitVec 128) :
    (outHalf8 base (fun k => f (cbdIterIdx h0 k)) ∗
     outHalf8 (base + 0x100#64) (fun k => f (cbdIterIdx h1 k))) =
    ptsTo base .full (poly32Bytes f) := by
  rw [ptsTo_poly32_eq_two_outHalf8]
  have e0 : (fun k : Fin 16 => f (cbdIterIdx h0 k)) = (fun i => f ⟨i.val, by omega⟩) := by
    funext k; congr 1; ext; dsimp [cbdIterIdx]; omega
  have e1 : (fun k : Fin 16 => f (cbdIterIdx h1 k)) = (fun i => f ⟨16 + i.val, by omega⟩) := by
    funext k; congr 1
  rw [e0, e1]

end LibsignalBinary.Proofs.Crypto.MlKem.FromSeedCbdBase
