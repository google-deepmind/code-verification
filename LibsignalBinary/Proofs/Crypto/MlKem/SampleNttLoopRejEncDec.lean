/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopRejEncDecTriples -- proof-setup: allow-public-import

/-!
# `SampleNTT` `rej_uniform` Triples `5..7` & Multi-Chunk Stepper (`SampleNttLoopRejEncDec`)

Completes triples `5..7`, single-chunk `step_rej_chunk_ed`, and multi-chunk `step_rej_chunks_ed`
for Incremental ML-KEM-768 (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxRecDepth 200000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopRejEncDec

open Arm64 (PState)
open Arm64.Process (ProcessOutcome)
open Carbon (Dfrac SepProp MachineRegs Reaches regsOwn ptsTo ptsTo_append)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (mlkemQ)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec (
  rej12D1 rej12D2 rej12D1W32_ule_3328 rej12D2W32_ule_3328
  parseRej12Triple parseRej12Triple_length_le_2 parseRej12Chunk24 parseRej12Chunk24_length_le_16
  packHalfwordsLE rejWriteCandidates rejWriteCandidates_length rejChunkStepPure rejChunksFoldPure
)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopRejEncDecTriples (
  rejEncDecSubAtom rejEncDecSubAtom_bytes_len rejEncDecRegs orr_11_eq_add_11
  close_rej_step_ed close_rej_pstate_ed
  codeAtomLoaded_rejE1_init codeAtomLoaded_rejE1_extra codeAtomLoaded_rejDec_init codeAtomLoaded_rejDec_extra
  rawD1W32_eq rawD2W32_eq trunc32_3328
  bv64_add_ofNat bv64_add1_ofNat bv64_sub1_succ trunc16_d1 trunc16_d2
  rejWriteCandidates_append rejWrite_triple_step parseTriple_len_step
  step_strh_reg_ed step_triple0_ed step_triple1_ed step_triple2_ed
  step_triple3_ed step_triple4_ed
)

/-! ## 1. Per-Triple Step Lemmas (`t = 5 .. 7`) -/

private theorem step_triple5_ed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 : MachineRegs) {dq : Dfrac} {slotPtr chunkPtr : BitVec 64}
    {sampled rem acc : Nat} (alt : Bool) {x0 x1 x18 : BitVec 64} {pst : PState}
    {hws : List (BitVec 16)} (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 : BitVec 8)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hs : sampled < 256) (hacc : acc ≤ 10) (hhws : hws.length = 272)
    (hnext : ∀ (alt' : Bool) (x0' x1' x18' : BitVec 64) (pst' : PState),
      let cs := parseRej12Triple b15 b16 b17
      Reaches onExit
        (pl.atomAddr rejEncDecSubAtom.id + (if alt' then 0x290#64 else 0x138#64))
        (CodeAtomLoaded rejEncDecSubAtom pl ∗
          regsOwn (rejEncDecRegs rb0 (BitVec.ofNat 64 sampled) slotPtr (chunkPtr + 11#64)
            (BitVec.ofNat 64 rem) (slotPtr + BitVec.ofNat 64 (2 * sampled))
            (BitVec.ofNat 64 (acc + cs.length)) x0' x1' x18' pst') ∗
          ptsTo chunkPtr dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] ∗
          ptsTo slotPtr .full (packHalfwordsLE (rejWriteCandidates hws (sampled + acc) cs)) ∗ R) post) :
    Reaches onExit (pl.atomAddr rejEncDecSubAtom.id + (if alt then 0x258#64 else 0x110#64))
      (CodeAtomLoaded rejEncDecSubAtom pl ∗
        regsOwn (rejEncDecRegs rb0 (BitVec.ofNat 64 sampled) slotPtr (chunkPtr + 11#64)
          (BitVec.ofNat 64 rem) (slotPtr + BitVec.ofNat 64 (2 * sampled))
          (BitVec.ofNat 64 acc) x0 x1 x18 pst) ∗
        ptsTo chunkPtr dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] ∗
        ptsTo slotPtr .full (packHalfwordsLE hws) ∗ R) post := by
  have hS1 : rej12D1 b15 b16 < mlkemQ → ∀ (pst1 : PState),
      Reaches onExit (pl.atomAddr rejEncDecSubAtom.id + 0x270#64)
        (CodeAtomLoaded rejEncDecSubAtom pl ∗
          regsOwn (rejEncDecRegs rb0 (BitVec.ofNat 64 sampled) slotPtr (chunkPtr + 11#64)
            (BitVec.ofNat 64 rem) (slotPtr + BitVec.ofNat 64 (2 * sampled))
            (BitVec.ofNat 64 acc) (BitVec.zeroExtend 64 b17) (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 b15 &&& ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 4 - 1) <<< 8) ||| (BitVec.zeroExtend 64 b16 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 4 - 1)) <<< 8))) (BitVec.zeroExtend 64 b16) pst1) ∗
          ptsTo chunkPtr dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] ∗
          ptsTo slotPtr .full (packHalfwordsLE hws) ∗ R) post := by
    intro hd1 pst1
    unfold rejEncDecRegs
    refine step_strh_reg_ed 0x270 .x1 slotPtr sampled acc hws (BitVec.ofNat 16 (rej12D1 b15 b16))
      (by decide) (by rw [rejEncDecSubAtom_bytes_len]; omega) (by decide) (trunc16_d1 b15 b16) rfl rfl (by omega) hhws ?_
    sym_chunk_steps to 0x284
    sym_branch hbr2
    · have hd2 : ¬ (rej12D2 b16 b17 < mlkemQ) := by
        rw [rawD2W32_eq, trunc32_3328] at hbr2
        exact fun hlt => absurd ((rej12D2W32_ule_3328 b16 b17).mpr hlt)
          (BitVec.not_le.mpr (of_decide_eq_true hbr2))
      refine close_rej_step_ed (by simp only [Bool.false_eq_true, ↓reduceIte])
        (by rw [rejWrite_triple_step]; simp only [hd1, hd2, ↓reduceIte])
        (by dsimp only [rejEncDecRegs]; rw [parseTriple_len_step]; simp only [hd1, hd2, ↓reduceIte, Nat.add_zero, bv64_add1_ofNat]) (hnext false _ _ _ _)
    · have hd2 : rej12D2 b16 b17 < mlkemQ := by
        rw [rawD2W32_eq, trunc32_3328] at hbr2
        exact (rej12D2W32_ule_3328 b16 b17).mp (BitVec.not_lt.mp (of_decide_eq_false hbr2))
      have hhws1 : (hws.set (sampled + acc) (BitVec.ofNat 16 (rej12D1 b15 b16))).length = 272 := by
        simp [hhws]
      refine step_strh_reg_ed 0x288 .x18 slotPtr sampled (acc + 1)
        (hws.set (sampled + acc) (BitVec.ofNat 16 (rej12D1 b15 b16)))
        (BitVec.ofNat 16 (rej12D2 b16 b17))
        (by decide) (by rw [rejEncDecSubAtom_bytes_len]; omega) (by decide) (trunc16_d2 b16 b17)
        rfl (by dsimp; rw [bv64_add1_ofNat]) (by omega) hhws1 ?_
      sym_chunk_steps to 0x290
      refine close_rej_step_ed (by simp only [↓reduceIte])
        (by rw [rejWrite_triple_step]; simp only [hd1, hd2, ↓reduceIte, Nat.add_assoc])
        (by dsimp only [rejEncDecRegs]; rw [parseTriple_len_step]; simp only [hd1, hd2, ↓reduceIte, bv64_add_ofNat]) (hnext true _ _ _ _)
  have hD2 : ¬ (rej12D1 b15 b16 < mlkemQ) → ∀ (pst1 : PState),
      Reaches onExit (pl.atomAddr rejEncDecSubAtom.id + 0x128#64)
        (CodeAtomLoaded rejEncDecSubAtom pl ∗
          regsOwn (rejEncDecRegs rb0 (BitVec.ofNat 64 sampled) slotPtr (chunkPtr + 11#64)
            (BitVec.ofNat 64 rem) (slotPtr + BitVec.ofNat 64 (2 * sampled))
            (BitVec.ofNat 64 acc) (BitVec.zeroExtend 64 b17) (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 b15 &&& ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 4 - 1) <<< 8) ||| (BitVec.zeroExtend 64 b16 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 4 - 1)) <<< 8))) (BitVec.zeroExtend 64 b16) pst1) ∗
          ptsTo chunkPtr dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] ∗
          ptsTo slotPtr .full (packHalfwordsLE hws) ∗ R) post := by
    intro hd1 pst1
    unfold rejEncDecRegs
    sym_chunk_steps to 0x134
    sym_branch hbr2
    · have hd2 : rej12D2 b16 b17 < mlkemQ := by
        rw [rawD2W32_eq, trunc32_3328] at hbr2
        exact (rej12D2W32_ule_3328 b16 b17).mp (of_decide_eq_true hbr2)
      refine step_strh_reg_ed 0x288 .x18 slotPtr sampled acc hws (BitVec.ofNat 16 (rej12D2 b16 b17))
        (by decide) (by rw [rejEncDecSubAtom_bytes_len]; omega) (by decide) (trunc16_d2 b16 b17) rfl rfl (by omega) hhws ?_
      sym_chunk_steps to 0x290
      refine close_rej_step_ed (by simp only [↓reduceIte])
        (by rw [rejWrite_triple_step]; simp only [hd1, hd2, ↓reduceIte])
        (by dsimp only [rejEncDecRegs]; rw [parseTriple_len_step]; simp only [hd1, hd2, ↓reduceIte, Nat.zero_add, bv64_add1_ofNat]) (hnext true _ _ _ _)
    · have hd2 : ¬ (rej12D2 b16 b17 < mlkemQ) := by
        rw [rawD2W32_eq, trunc32_3328] at hbr2
        exact fun hlt => of_decide_eq_false hbr2 ((rej12D2W32_ule_3328 b16 b17).mpr hlt)
      refine close_rej_step_ed (by simp only [Bool.false_eq_true, ↓reduceIte])
        (by rw [rejWrite_triple_step]; simp only [hd1, hd2, ↓reduceIte])
        (by dsimp only [rejEncDecRegs]; rw [parseTriple_len_step]; simp only [hd1, hd2, ↓reduceIte, Nat.add_zero]) (hnext false _ _ _ _)
  cases alt
  · simp only [Bool.false_eq_true, ↓reduceIte]
    unfold rejEncDecRegs
    sym_chunk_steps to 0x124
    sym_branch hbr1
    · have hd1 : rej12D1 b15 b16 < mlkemQ := by
        rw [rawD1W32_eq, trunc32_3328] at hbr1
        exact (rej12D1W32_ule_3328 b15 b16).mp (of_decide_eq_true hbr1)
      exact close_rej_pstate_ed rfl (hS1 hd1 _)
    · have hd1 : ¬ (rej12D1 b15 b16 < mlkemQ) := by
        rw [rawD1W32_eq, trunc32_3328] at hbr1
        exact fun hlt => of_decide_eq_false hbr1 ((rej12D1W32_ule_3328 b15 b16).mpr hlt)
      exact close_rej_pstate_ed rfl (hD2 hd1 _)
  · simp only [↓reduceIte]
    unfold rejEncDecRegs
    sym_chunk_steps to 0x26c
    sym_branch hbr1
    · have hd1 : ¬ (rej12D1 b15 b16 < mlkemQ) := by
        rw [rawD1W32_eq, trunc32_3328] at hbr1
        exact fun hlt => absurd ((rej12D1W32_ule_3328 b15 b16).mpr hlt)
          (BitVec.not_le.mpr (of_decide_eq_true hbr1))
      exact close_rej_pstate_ed rfl (hD2 hd1 _)
    · have hd1 : rej12D1 b15 b16 < mlkemQ := by
        rw [rawD1W32_eq, trunc32_3328] at hbr1
        exact (rej12D1W32_ule_3328 b15 b16).mp (BitVec.not_lt.mp (of_decide_eq_false hbr1))
      exact close_rej_pstate_ed rfl (hS1 hd1 _)

private theorem step_triple6_ed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 : MachineRegs) {dq : Dfrac} {slotPtr chunkPtr : BitVec 64}
    {sampled rem acc : Nat} (alt : Bool) {x0 x1 x18 : BitVec 64} {pst : PState}
    {hws : List (BitVec 16)} (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 : BitVec 8)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hs : sampled < 256) (hacc : acc ≤ 12) (hhws : hws.length = 272)
    (hnext : ∀ (alt' : Bool) (x0' x1' x18' : BitVec 64) (pst' : PState),
      let cs := parseRej12Triple b18 b19 b20
      Reaches onExit
        (pl.atomAddr rejEncDecSubAtom.id + (if alt' then 0x2c8#64 else 0x160#64))
        (CodeAtomLoaded rejEncDecSubAtom pl ∗
          regsOwn (rejEncDecRegs rb0 (BitVec.ofNat 64 sampled) slotPtr (chunkPtr + 11#64)
            (BitVec.ofNat 64 rem) (slotPtr + BitVec.ofNat 64 (2 * sampled))
            (BitVec.ofNat 64 (acc + cs.length)) x0' x1' x18' pst') ∗
          ptsTo chunkPtr dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] ∗
          ptsTo slotPtr .full (packHalfwordsLE (rejWriteCandidates hws (sampled + acc) cs)) ∗ R) post) :
    Reaches onExit (pl.atomAddr rejEncDecSubAtom.id + (if alt then 0x290#64 else 0x138#64))
      (CodeAtomLoaded rejEncDecSubAtom pl ∗
        regsOwn (rejEncDecRegs rb0 (BitVec.ofNat 64 sampled) slotPtr (chunkPtr + 11#64)
          (BitVec.ofNat 64 rem) (slotPtr + BitVec.ofNat 64 (2 * sampled))
          (BitVec.ofNat 64 acc) x0 x1 x18 pst) ∗
        ptsTo chunkPtr dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] ∗
        ptsTo slotPtr .full (packHalfwordsLE hws) ∗ R) post := by
  have hS1 : rej12D1 b18 b19 < mlkemQ → ∀ (pst1 : PState),
      Reaches onExit (pl.atomAddr rejEncDecSubAtom.id + 0x2a8#64)
        (CodeAtomLoaded rejEncDecSubAtom pl ∗
          regsOwn (rejEncDecRegs rb0 (BitVec.ofNat 64 sampled) slotPtr (chunkPtr + 11#64)
            (BitVec.ofNat 64 rem) (slotPtr + BitVec.ofNat 64 (2 * sampled))
            (BitVec.ofNat 64 acc) (BitVec.zeroExtend 64 b20) (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 b18 &&& ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 4 - 1) <<< 8) ||| (BitVec.zeroExtend 64 b19 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 4 - 1)) <<< 8))) (BitVec.zeroExtend 64 b19) pst1) ∗
          ptsTo chunkPtr dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] ∗
          ptsTo slotPtr .full (packHalfwordsLE hws) ∗ R) post := by
    intro hd1 pst1
    unfold rejEncDecRegs
    refine step_strh_reg_ed 0x2a8 .x1 slotPtr sampled acc hws (BitVec.ofNat 16 (rej12D1 b18 b19))
      (by decide) (by rw [rejEncDecSubAtom_bytes_len]; omega) (by decide) (trunc16_d1 b18 b19) rfl rfl (by omega) hhws ?_
    sym_chunk_steps to 0x2bc
    sym_branch hbr2
    · have hd2 : ¬ (rej12D2 b19 b20 < mlkemQ) := by
        rw [rawD2W32_eq, trunc32_3328] at hbr2
        exact fun hlt => absurd ((rej12D2W32_ule_3328 b19 b20).mpr hlt)
          (BitVec.not_le.mpr (of_decide_eq_true hbr2))
      refine close_rej_step_ed (by simp only [Bool.false_eq_true, ↓reduceIte])
        (by rw [rejWrite_triple_step]; simp only [hd1, hd2, ↓reduceIte])
        (by dsimp only [rejEncDecRegs]; rw [parseTriple_len_step]; simp only [hd1, hd2, ↓reduceIte, Nat.add_zero, bv64_add1_ofNat]) (hnext false _ _ _ _)
    · have hd2 : rej12D2 b19 b20 < mlkemQ := by
        rw [rawD2W32_eq, trunc32_3328] at hbr2
        exact (rej12D2W32_ule_3328 b19 b20).mp (BitVec.not_lt.mp (of_decide_eq_false hbr2))
      have hhws1 : (hws.set (sampled + acc) (BitVec.ofNat 16 (rej12D1 b18 b19))).length = 272 := by
        simp [hhws]
      refine step_strh_reg_ed 0x2c0 .x18 slotPtr sampled (acc + 1)
        (hws.set (sampled + acc) (BitVec.ofNat 16 (rej12D1 b18 b19)))
        (BitVec.ofNat 16 (rej12D2 b19 b20))
        (by decide) (by rw [rejEncDecSubAtom_bytes_len]; omega) (by decide) (trunc16_d2 b19 b20)
        rfl (by dsimp; rw [bv64_add1_ofNat]) (by omega) hhws1 ?_
      sym_chunk_steps to 0x2c8
      refine close_rej_step_ed (by simp only [↓reduceIte])
        (by rw [rejWrite_triple_step]; simp only [hd1, hd2, ↓reduceIte, Nat.add_assoc])
        (by dsimp only [rejEncDecRegs]; rw [parseTriple_len_step]; simp only [hd1, hd2, ↓reduceIte, bv64_add_ofNat]) (hnext true _ _ _ _)
  have hD2 : ¬ (rej12D1 b18 b19 < mlkemQ) → ∀ (pst1 : PState),
      Reaches onExit (pl.atomAddr rejEncDecSubAtom.id + 0x150#64)
        (CodeAtomLoaded rejEncDecSubAtom pl ∗
          regsOwn (rejEncDecRegs rb0 (BitVec.ofNat 64 sampled) slotPtr (chunkPtr + 11#64)
            (BitVec.ofNat 64 rem) (slotPtr + BitVec.ofNat 64 (2 * sampled))
            (BitVec.ofNat 64 acc) (BitVec.zeroExtend 64 b20) (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 b18 &&& ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 4 - 1) <<< 8) ||| (BitVec.zeroExtend 64 b19 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 4 - 1)) <<< 8))) (BitVec.zeroExtend 64 b19) pst1) ∗
          ptsTo chunkPtr dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] ∗
          ptsTo slotPtr .full (packHalfwordsLE hws) ∗ R) post := by
    intro hd1 pst1
    unfold rejEncDecRegs
    sym_chunk_steps to 0x15c
    sym_branch hbr2
    · have hd2 : rej12D2 b19 b20 < mlkemQ := by
        rw [rawD2W32_eq, trunc32_3328] at hbr2
        exact (rej12D2W32_ule_3328 b19 b20).mp (of_decide_eq_true hbr2)
      refine step_strh_reg_ed 0x2c0 .x18 slotPtr sampled acc hws (BitVec.ofNat 16 (rej12D2 b19 b20))
        (by decide) (by rw [rejEncDecSubAtom_bytes_len]; omega) (by decide) (trunc16_d2 b19 b20) rfl rfl (by omega) hhws ?_
      sym_chunk_steps to 0x2c8
      refine close_rej_step_ed (by simp only [↓reduceIte])
        (by rw [rejWrite_triple_step]; simp only [hd1, hd2, ↓reduceIte])
        (by dsimp only [rejEncDecRegs]; rw [parseTriple_len_step]; simp only [hd1, hd2, ↓reduceIte, Nat.zero_add, bv64_add1_ofNat]) (hnext true _ _ _ _)
    · have hd2 : ¬ (rej12D2 b19 b20 < mlkemQ) := by
        rw [rawD2W32_eq, trunc32_3328] at hbr2
        exact fun hlt => of_decide_eq_false hbr2 ((rej12D2W32_ule_3328 b19 b20).mpr hlt)
      refine close_rej_step_ed (by simp only [Bool.false_eq_true, ↓reduceIte])
        (by rw [rejWrite_triple_step]; simp only [hd1, hd2, ↓reduceIte])
        (by dsimp only [rejEncDecRegs]; rw [parseTriple_len_step]; simp only [hd1, hd2, ↓reduceIte, Nat.add_zero]) (hnext false _ _ _ _)
  cases alt
  · simp only [Bool.false_eq_true, ↓reduceIte]
    unfold rejEncDecRegs
    sym_chunk_steps to 0x14c
    sym_branch hbr1
    · have hd1 : rej12D1 b18 b19 < mlkemQ := by
        rw [rawD1W32_eq, trunc32_3328] at hbr1
        exact (rej12D1W32_ule_3328 b18 b19).mp (of_decide_eq_true hbr1)
      exact close_rej_pstate_ed rfl (hS1 hd1 _)
    · have hd1 : ¬ (rej12D1 b18 b19 < mlkemQ) := by
        rw [rawD1W32_eq, trunc32_3328] at hbr1
        exact fun hlt => of_decide_eq_false hbr1 ((rej12D1W32_ule_3328 b18 b19).mpr hlt)
      exact close_rej_pstate_ed rfl (hD2 hd1 _)
  · simp only [↓reduceIte]
    unfold rejEncDecRegs
    sym_chunk_steps to 0x2a4
    sym_branch hbr1
    · have hd1 : ¬ (rej12D1 b18 b19 < mlkemQ) := by
        rw [rawD1W32_eq, trunc32_3328] at hbr1
        exact fun hlt => absurd ((rej12D1W32_ule_3328 b18 b19).mpr hlt)
          (BitVec.not_le.mpr (of_decide_eq_true hbr1))
      exact close_rej_pstate_ed rfl (hD2 hd1 _)
    · have hd1 : rej12D1 b18 b19 < mlkemQ := by
        rw [rawD1W32_eq, trunc32_3328] at hbr1
        exact (rej12D1W32_ule_3328 b18 b19).mp (BitVec.not_lt.mp (of_decide_eq_false hbr1))
      exact close_rej_pstate_ed rfl (hS1 hd1 _)

private theorem step_triple7_ed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 : MachineRegs) {dq : Dfrac} {slotPtr chunkPtr : BitVec 64}
    {sampled rem acc : Nat} (alt : Bool) {x0 x1 x18 : BitVec 64} {pst : PState}
    {hws : List (BitVec 16)} (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 : BitVec 8)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hs : sampled < 256) (hacc : acc ≤ 14) (hhws : hws.length = 272)
    (hnext : ∀ (x0' x1' x18' : BitVec 64) (pst' : PState),
      let cs := parseRej12Triple b21 b22 b23
      Reaches onExit (pl.atomAddr rejEncDecSubAtom.id + 0#64)
        (CodeAtomLoaded rejEncDecSubAtom pl ∗
          regsOwn (rejEncDecRegs rb0 (BitVec.ofNat 64 sampled) slotPtr (chunkPtr + 11#64)
            (BitVec.ofNat 64 rem) (slotPtr + BitVec.ofNat 64 (2 * sampled))
            (BitVec.ofNat 64 (acc + cs.length)) x0' x1' x18' pst') ∗
          ptsTo chunkPtr dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] ∗
          ptsTo slotPtr .full (packHalfwordsLE (rejWriteCandidates hws (sampled + acc) cs)) ∗ R) post) :
    Reaches onExit (pl.atomAddr rejEncDecSubAtom.id + (if alt then 0x2c8#64 else 0x160#64))
      (CodeAtomLoaded rejEncDecSubAtom pl ∗
        regsOwn (rejEncDecRegs rb0 (BitVec.ofNat 64 sampled) slotPtr (chunkPtr + 11#64)
          (BitVec.ofNat 64 rem) (slotPtr + BitVec.ofNat 64 (2 * sampled))
          (BitVec.ofNat 64 acc) x0 x1 x18 pst) ∗
        ptsTo chunkPtr dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] ∗
        ptsTo slotPtr .full (packHalfwordsLE hws) ∗ R) post := by
  have hS1 : rej12D1 b21 b22 < mlkemQ → ∀ (pst1 : PState),
      Reaches onExit (pl.atomAddr rejEncDecSubAtom.id + 0x2e0#64)
        (CodeAtomLoaded rejEncDecSubAtom pl ∗
          regsOwn (rejEncDecRegs rb0 (BitVec.ofNat 64 sampled) slotPtr (chunkPtr + 11#64)
            (BitVec.ofNat 64 rem) (slotPtr + BitVec.ofNat 64 (2 * sampled))
            (BitVec.ofNat 64 acc) (BitVec.zeroExtend 64 b23) (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 b21 &&& ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 4 - 1) <<< 8) ||| (BitVec.zeroExtend 64 b22 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 4 - 1)) <<< 8))) (BitVec.zeroExtend 64 b22) pst1) ∗
          ptsTo chunkPtr dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] ∗
          ptsTo slotPtr .full (packHalfwordsLE hws) ∗ R) post := by
    intro hd1 pst1
    unfold rejEncDecRegs
    refine step_strh_reg_ed 0x2e0 .x1 slotPtr sampled acc hws (BitVec.ofNat 16 (rej12D1 b21 b22))
      (by decide) (by rw [rejEncDecSubAtom_bytes_len]; omega) (by decide) (trunc16_d1 b21 b22) rfl rfl (by omega) hhws ?_
    sym_chunk_steps to 0x2f4
    sym_branch hbr2
    · have hd2 : ¬ (rej12D2 b22 b23 < mlkemQ) := by
        rw [rawD2W32_eq, trunc32_3328] at hbr2
        exact fun hlt => absurd ((rej12D2W32_ule_3328 b22 b23).mpr hlt)
          (BitVec.not_le.mpr (of_decide_eq_true hbr2))
      refine close_rej_step_ed rfl
        (by rw [rejWrite_triple_step]; simp only [hd1, hd2, ↓reduceIte])
        (by dsimp only [rejEncDecRegs]; rw [parseTriple_len_step]; simp only [hd1, hd2, ↓reduceIte, Nat.add_zero, bv64_add1_ofNat]) (hnext _ _ _ _)
    · have hd2 : rej12D2 b22 b23 < mlkemQ := by
        rw [rawD2W32_eq, trunc32_3328] at hbr2
        exact (rej12D2W32_ule_3328 b22 b23).mp (BitVec.not_lt.mp (of_decide_eq_false hbr2))
      have hhws1 : (hws.set (sampled + acc) (BitVec.ofNat 16 (rej12D1 b21 b22))).length = 272 := by
        simp [hhws]
      refine step_strh_reg_ed 0x2f8 .x18 slotPtr sampled (acc + 1)
        (hws.set (sampled + acc) (BitVec.ofNat 16 (rej12D1 b21 b22)))
        (BitVec.ofNat 16 (rej12D2 b22 b23))
        (by decide) (by rw [rejEncDecSubAtom_bytes_len]; omega) (by decide) (trunc16_d2 b22 b23)
        rfl (by dsimp; rw [bv64_add1_ofNat]) (by omega) hhws1 ?_
      sym_chunk_steps to 0x300
      sym_step
      refine close_rej_step_ed rfl
        (by rw [rejWrite_triple_step]; simp only [hd1, hd2, ↓reduceIte, Nat.add_assoc])
        (by dsimp only [rejEncDecRegs]; rw [parseTriple_len_step]; simp only [hd1, hd2, ↓reduceIte, bv64_add_ofNat]) (hnext _ _ _ _)
  have hD2 : ¬ (rej12D1 b21 b22 < mlkemQ) → ∀ (pst1 : PState),
      Reaches onExit (pl.atomAddr rejEncDecSubAtom.id + 0x178#64)
        (CodeAtomLoaded rejEncDecSubAtom pl ∗
          regsOwn (rejEncDecRegs rb0 (BitVec.ofNat 64 sampled) slotPtr (chunkPtr + 11#64)
            (BitVec.ofNat 64 rem) (slotPtr + BitVec.ofNat 64 (2 * sampled))
            (BitVec.ofNat 64 acc) (BitVec.zeroExtend 64 b23) (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 b21 &&& ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 4 - 1) <<< 8) ||| (BitVec.zeroExtend 64 b22 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 4 - 1)) <<< 8))) (BitVec.zeroExtend 64 b22) pst1) ∗
          ptsTo chunkPtr dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] ∗
          ptsTo slotPtr .full (packHalfwordsLE hws) ∗ R) post := by
    intro hd1 pst1
    unfold rejEncDecRegs
    sym_chunk_steps to 0x184
    sym_branch hbr2
    · have hd2 : ¬ (rej12D2 b22 b23 < mlkemQ) := by
        rw [rawD2W32_eq, trunc32_3328] at hbr2
        exact fun hlt => absurd ((rej12D2W32_ule_3328 b22 b23).mpr hlt)
          (BitVec.not_le.mpr (of_decide_eq_true hbr2))
      refine close_rej_step_ed rfl
        (by rw [rejWrite_triple_step]; simp only [hd1, hd2, ↓reduceIte])
        (by dsimp only [rejEncDecRegs]; rw [parseTriple_len_step]; simp only [hd1, hd2, ↓reduceIte, Nat.add_zero]) (hnext _ _ _ _)
    · have hd2 : rej12D2 b22 b23 < mlkemQ := by
        rw [rawD2W32_eq, trunc32_3328] at hbr2
        exact (rej12D2W32_ule_3328 b22 b23).mp (BitVec.not_lt.mp (of_decide_eq_false hbr2))
      sym_chunk_steps to 0x2f8
      refine step_strh_reg_ed 0x2f8 .x18 slotPtr sampled acc hws (BitVec.ofNat 16 (rej12D2 b22 b23))
        (by decide) (by rw [rejEncDecSubAtom_bytes_len]; omega) (by decide) (trunc16_d2 b22 b23) rfl rfl (by omega) hhws ?_
      sym_chunk_steps to 0x300
      sym_step
      refine close_rej_step_ed rfl
        (by rw [rejWrite_triple_step]; simp only [hd1, hd2, ↓reduceIte])
        (by dsimp only [rejEncDecRegs]; rw [parseTriple_len_step]; simp only [hd1, hd2, ↓reduceIte, Nat.zero_add, bv64_add1_ofNat]) (hnext _ _ _ _)
  cases alt
  · simp only [Bool.false_eq_true, ↓reduceIte]
    unfold rejEncDecRegs
    sym_chunk_steps to 0x174
    sym_branch hbr1
    · have hd1 : rej12D1 b21 b22 < mlkemQ := by
        rw [rawD1W32_eq, trunc32_3328] at hbr1
        exact (rej12D1W32_ule_3328 b21 b22).mp (of_decide_eq_true hbr1)
      exact close_rej_pstate_ed rfl (hS1 hd1 _)
    · have hd1 : ¬ (rej12D1 b21 b22 < mlkemQ) := by
        rw [rawD1W32_eq, trunc32_3328] at hbr1
        exact fun hlt => of_decide_eq_false hbr1 ((rej12D1W32_ule_3328 b21 b22).mpr hlt)
      exact close_rej_pstate_ed rfl (hD2 hd1 _)
  · simp only [↓reduceIte]
    unfold rejEncDecRegs
    sym_chunk_steps to 0x2dc
    sym_branch hbr1
    · have hd1 : ¬ (rej12D1 b21 b22 < mlkemQ) := by
        rw [rawD1W32_eq, trunc32_3328] at hbr1
        exact fun hlt => absurd ((rej12D1W32_ule_3328 b21 b22).mpr hlt)
          (BitVec.not_le.mpr (of_decide_eq_true hbr1))
      exact close_rej_pstate_ed rfl (hD2 hd1 _)
    · have hd1 : rej12D1 b21 b22 < mlkemQ := by
        rw [rawD1W32_eq, trunc32_3328] at hbr1
        exact (rej12D1W32_ule_3328 b21 b22).mp (BitVec.not_lt.mp (of_decide_eq_false hbr1))
      exact close_rej_pstate_ed rfl (hS1 hd1 _)

/-! ## 2. Single-Chunk (`step_rej_chunk_ed`) & Multi-Chunk (`step_rej_chunks_ed`) Steppers -/

private theorem close_rej_tail_ed {onExit : ProcessOutcome → Prop} {pc pc' : BitVec 64}
    {pl : LinkPlacement} {rb rb0 : MachineRegs} {dq : Dfrac} {chunkPtr slotPtr : BitVec 64}
    {chunkBs : List (BitVec 8)} {hws : List (BitVec 16)}
    {a1 a2 a3 a4 : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hpc : pc = pc')
    (hrb : rb = rejEncDecRegs rb0 a1 a2 a3 a4 rb.x16 rb.x17 rb.x0 rb.x1 rb.x18 rb.pstate)
    (hfin : Reaches onExit pc'
      (CodeAtomLoaded rejEncDecSubAtom pl ∗
        regsOwn (rejEncDecRegs rb0 a1 a2 a3 a4 rb.x16 rb.x17 rb.x0 rb.x1 rb.x18 rb.pstate) ∗
        ptsTo chunkPtr dq chunkBs ∗
        ptsTo slotPtr .full (packHalfwordsLE hws) ∗ R) post) :
    Reaches onExit pc
      (CodeAtomLoaded rejEncDecSubAtom pl ∗ regsOwn rb ∗
        ptsTo chunkPtr dq chunkBs ∗
        ptsTo slotPtr .full (packHalfwordsLE hws) ∗ R) post := by
  subst hpc; rw [hrb]; exact hfin

private theorem decompose_chunk24 {bs : List (BitVec 8)} (hlen : bs.length = 24) :
    bs = [bs.getD 0 0#8, bs.getD 1 0#8, bs.getD 2 0#8, bs.getD 3 0#8,
          bs.getD 4 0#8, bs.getD 5 0#8, bs.getD 6 0#8, bs.getD 7 0#8,
          bs.getD 8 0#8, bs.getD 9 0#8, bs.getD 10 0#8, bs.getD 11 0#8,
          bs.getD 12 0#8, bs.getD 13 0#8, bs.getD 14 0#8, bs.getD 15 0#8,
          bs.getD 16 0#8, bs.getD 17 0#8, bs.getD 18 0#8, bs.getD 19 0#8,
          bs.getD 20 0#8, bs.getD 21 0#8, bs.getD 22 0#8, bs.getD 23 0#8] := by
  rcases bs with _ | ⟨y0, _ | ⟨y1, _ | ⟨y2, _ | ⟨y3, _ | ⟨y4, _ | ⟨y5, _ | ⟨y6, _ | ⟨y7,
    _ | ⟨y8, _ | ⟨y9, _ | ⟨y10, _ | ⟨y11, _ | ⟨y12, _ | ⟨y13, _ | ⟨y14, _ | ⟨y15,
    _ | ⟨y16, _ | ⟨y17, _ | ⟨y18, _ | ⟨y19, _ | ⟨y20, _ | ⟨y21, _ | ⟨y22, _ | ⟨y23,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hlen
  rfl

private theorem ptr_advance_24 (chunkPtr : BitVec 64) :
    chunkPtr + 35#64 = (chunkPtr + 24#64) + 11#64 := by
  rw [BitVec.add_assoc]; rfl

private theorem parseRej12Chunk24_24 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 : BitVec 8) :
    parseRej12Chunk24 [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] =
      parseRej12Triple b0 b1 b2 ++ parseRej12Triple b3 b4 b5 ++
      parseRej12Triple b6 b7 b8 ++ parseRej12Triple b9 b10 b11 ++
      parseRej12Triple b12 b13 b14 ++ parseRej12Triple b15 b16 b17 ++
      parseRej12Triple b18 b19 b20 ++ parseRej12Triple b21 b22 b23 := rfl

private theorem step_tail_004_ed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 : MachineRegs) {dq : Dfrac} {slotPtr chunkPtr : BitVec 64}
    {s' rem : Nat} {x16 x17 x0 x1 x18 : BitVec 64} {pst : PState}
    {hws' : List (BitVec 16)} {chunk24 : List (BitVec 8)}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hrem : rem < 21)
    (hnext : ∀ (wbase' acc' x0' x1' x18' : BitVec 64) (pst' : PState),
      Reaches onExit
        (if rem = 0 then pl.atomAddr rejEncDecSubAtom.id - 0x2c#64 else pl.atomAddr rejEncDecSubAtom.id + 0x10#64)
        (CodeAtomLoaded rejEncDecSubAtom pl ∗
          regsOwn (rejEncDecRegs rb0 (BitVec.ofNat 64 s') slotPtr ((chunkPtr + 24#64) + 11#64)
            (BitVec.ofNat 64 rem) wbase' acc' x0' x1' x18' pst') ∗
          ptsTo chunkPtr dq chunk24 ∗
          ptsTo slotPtr .full (packHalfwordsLE hws') ∗ R) post) :
    Reaches onExit (pl.atomAddr rejEncDecSubAtom.id + 0x4#64)
      (CodeAtomLoaded rejEncDecSubAtom pl ∗
        regsOwn (rejEncDecRegs rb0 (BitVec.ofNat 64 s') slotPtr (chunkPtr + 11#64)
          (BitVec.ofNat 64 (rem + 1)) x16 x17 x0 x1 x18 pst) ∗
        ptsTo chunkPtr dq chunk24 ∗
        ptsTo slotPtr .full (packHalfwordsLE hws') ∗ R) post := by
  unfold rejEncDecRegs
  sym_chunk_steps to 0xc
  sym_branch hbr
  · have hrem0 : rem = 0 := by
      have hv := congrArg BitVec.toNat (eq_of_beq hbr)
      simp only [BitVec.toNat_ofNat] at hv; omega
    subst hrem0
    refine close_rej_tail_ed (by simp only [↓reduceIte])
      (by dsimp only [rejEncDecRegs]; rw [bv64_sub1_succ 0, ptr_advance_24])
      (hnext _ _ _ _ _ _)
  · have hrem_ne : rem ≠ 0 := by
      intro h0; subst h0; exact ne_of_beq_false hbr rfl
    refine close_rej_tail_ed (by simp only [hrem_ne, ↓reduceIte])
      (by dsimp only [rejEncDecRegs]; rw [bv64_sub1_succ, ptr_advance_24])
      (hnext _ _ _ _ _ _)

/-- Single 24-byte `rej_uniform` chunk step from `+0x010` (`cmp x12, #0x100`). -/
theorem step_rej_chunk_ed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 : MachineRegs) {dq : Dfrac} {slotPtr chunkPtr : BitVec 64}
    {sampled rem : Nat} {x16 x17 x0 x1 x18 : BitVec 64} {pst : PState}
    {hws : List (BitVec 16)} {chunk24 : List (BitVec 8)}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hs_le : sampled ≤ 271) (hrem : rem < 21) (hhws : hws.length = 272) (hchunk : chunk24.length = 24)
    (hnext : ∀ (wbase' acc' x0' x1' x18' : BitVec 64) (pst' : PState),
      let res := rejChunkStepPure sampled hws chunk24
      Reaches onExit
        (if rem = 0 then pl.atomAddr rejEncDecSubAtom.id - 0x2c#64 else pl.atomAddr rejEncDecSubAtom.id + 0x10#64)
        (CodeAtomLoaded rejEncDecSubAtom pl ∗
          regsOwn (rejEncDecRegs rb0 (BitVec.ofNat 64 res.1) slotPtr ((chunkPtr + 24#64) + 11#64)
            (BitVec.ofNat 64 rem) wbase' acc' x0' x1' x18' pst') ∗
          ptsTo chunkPtr dq chunk24 ∗
          ptsTo slotPtr .full (packHalfwordsLE res.2) ∗ R) post) :
    Reaches onExit (pl.atomAddr rejEncDecSubAtom.id + 0x10#64)
      (CodeAtomLoaded rejEncDecSubAtom pl ∗
        regsOwn (rejEncDecRegs rb0 (BitVec.ofNat 64 sampled) slotPtr (chunkPtr + 11#64)
          (BitVec.ofNat 64 (rem + 1)) x16 x17 x0 x1 x18 pst) ∗
        ptsTo chunkPtr dq chunk24 ∗
        ptsTo slotPtr .full (packHalfwordsLE hws) ∗ R) post := by
  unfold rejEncDecRegs
  sym_chunk_steps to 0x14
  sym_branch hbr
  · have hge : ¬ (sampled < 256) := by
      intro hlt
      have h1 : (256#64).toNat ≤ (BitVec.ofNat 64 sampled).toNat :=
        BitVec.le_def.mp (of_decide_eq_true hbr)
      simp only [BitVec.toNat_ofNat] at h1; omega
    refine close_rej_tail_ed rfl rfl
      (step_tail_004_ed rb0 hrem (fun wb ac t0 t1 t2 pst' => ?_))
    have hfin := hnext wb ac t0 t1 t2 pst'
    simpa only [rejChunkStepPure, hge, ↓reduceIte] using hfin
  · have hs : sampled < 256 := by
      have h1 : (BitVec.ofNat 64 sampled).toNat < (256#64).toNat :=
        BitVec.lt_def.mp (BitVec.not_le.mp (of_decide_eq_false hbr))
      simp only [BitVec.toNat_ofNat] at h1; omega
    have hdec := decompose_chunk24 hchunk
    generalize hb0 : chunk24.getD 0 0#8 = b0 at hdec
    generalize hb1 : chunk24.getD 1 0#8 = b1 at hdec
    generalize hb2 : chunk24.getD 2 0#8 = b2 at hdec
    generalize hb3 : chunk24.getD 3 0#8 = b3 at hdec
    generalize hb4 : chunk24.getD 4 0#8 = b4 at hdec
    generalize hb5 : chunk24.getD 5 0#8 = b5 at hdec
    generalize hb6 : chunk24.getD 6 0#8 = b6 at hdec
    generalize hb7 : chunk24.getD 7 0#8 = b7 at hdec
    generalize hb8 : chunk24.getD 8 0#8 = b8 at hdec
    generalize hb9 : chunk24.getD 9 0#8 = b9 at hdec
    generalize hb10 : chunk24.getD 10 0#8 = b10 at hdec
    generalize hb11 : chunk24.getD 11 0#8 = b11 at hdec
    generalize hb12 : chunk24.getD 12 0#8 = b12 at hdec
    generalize hb13 : chunk24.getD 13 0#8 = b13 at hdec
    generalize hb14 : chunk24.getD 14 0#8 = b14 at hdec
    generalize hb15 : chunk24.getD 15 0#8 = b15 at hdec
    generalize hb16 : chunk24.getD 16 0#8 = b16 at hdec
    generalize hb17 : chunk24.getD 17 0#8 = b17 at hdec
    generalize hb18 : chunk24.getD 18 0#8 = b18 at hdec
    generalize hb19 : chunk24.getD 19 0#8 = b19 at hdec
    generalize hb20 : chunk24.getD 20 0#8 = b20 at hdec
    generalize hb21 : chunk24.getD 21 0#8 = b21 at hdec
    generalize hb22 : chunk24.getD 22 0#8 = b22 at hdec
    generalize hb23 : chunk24.getD 23 0#8 = b23 at hdec
    subst hdec
    have hc0 := parseRej12Triple_length_le_2 b0 b1 b2
    have hc1 := parseRej12Triple_length_le_2 b3 b4 b5
    have hc2 := parseRej12Triple_length_le_2 b6 b7 b8
    have hc3 := parseRej12Triple_length_le_2 b9 b10 b11
    have hc4 := parseRej12Triple_length_le_2 b12 b13 b14
    have hc5 := parseRej12Triple_length_le_2 b15 b16 b17
    have hc6 := parseRej12Triple_length_le_2 b18 b19 b20
    refine close_rej_tail_ed rfl rfl
      (step_triple0_ed rb0 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 hs hhws (fun _ _ _ _ => ?_))
    refine step_triple1_ed rb0 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 hs hc0 (by simp [hhws]) (fun a1 _ _ _ _ => ?_)
    refine step_triple2_ed rb0 (alt := a1) b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 hs (by omega) (by simp [hhws]) (fun a2 _ _ _ _ => ?_)
    refine step_triple3_ed rb0 (alt := a2) b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 hs (by omega) (by simp [hhws]) (fun a3 _ _ _ _ => ?_)
    refine step_triple4_ed rb0 (alt := a3) b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 hs (by omega) (by simp [hhws]) (fun a4 _ _ _ _ => ?_)
    refine step_triple5_ed rb0 (alt := a4) b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 hs (by omega) (by simp [hhws]) (fun a5 _ _ _ _ => ?_)
    refine step_triple6_ed rb0 (alt := a5) b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 hs (by omega) (by simp [hhws]) (fun a6 _ _ _ _ => ?_)
    refine step_triple7_ed rb0 (alt := a6) b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 hs (by omega) (by simp [hhws]) (fun _ _ _ _ => ?_)
    dsimp only
    have hmerge :
        rejWriteCandidates (rejWriteCandidates (rejWriteCandidates (rejWriteCandidates
          (rejWriteCandidates (rejWriteCandidates (rejWriteCandidates
            (rejWriteCandidates hws sampled (parseRej12Triple b0 b1 b2))
            (sampled + (parseRej12Triple b0 b1 b2).length) (parseRej12Triple b3 b4 b5))
            (sampled + ((parseRej12Triple b0 b1 b2).length + (parseRej12Triple b3 b4 b5).length))
            (parseRej12Triple b6 b7 b8))
            (sampled + ((parseRej12Triple b0 b1 b2).length + (parseRej12Triple b3 b4 b5).length +
              (parseRej12Triple b6 b7 b8).length))
            (parseRej12Triple b9 b10 b11))
            (sampled + ((parseRej12Triple b0 b1 b2).length + (parseRej12Triple b3 b4 b5).length +
              (parseRej12Triple b6 b7 b8).length + (parseRej12Triple b9 b10 b11).length))
            (parseRej12Triple b12 b13 b14))
            (sampled + ((parseRej12Triple b0 b1 b2).length + (parseRej12Triple b3 b4 b5).length +
              (parseRej12Triple b6 b7 b8).length + (parseRej12Triple b9 b10 b11).length +
              (parseRej12Triple b12 b13 b14).length))
            (parseRej12Triple b15 b16 b17))
            (sampled + ((parseRej12Triple b0 b1 b2).length + (parseRej12Triple b3 b4 b5).length +
              (parseRej12Triple b6 b7 b8).length + (parseRej12Triple b9 b10 b11).length +
              (parseRej12Triple b12 b13 b14).length + (parseRej12Triple b15 b16 b17).length))
            (parseRej12Triple b18 b19 b20))
            (sampled + ((parseRej12Triple b0 b1 b2).length + (parseRej12Triple b3 b4 b5).length +
              (parseRej12Triple b6 b7 b8).length + (parseRej12Triple b9 b10 b11).length +
              (parseRej12Triple b12 b13 b14).length + (parseRej12Triple b15 b16 b17).length +
              (parseRej12Triple b18 b19 b20).length))
            (parseRej12Triple b21 b22 b23) =
          rejWriteCandidates hws sampled (parseRej12Chunk24 [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23]) := by
      rw [parseRej12Chunk24_24]
      simp only [rejWriteCandidates_append, List.length_append, Nat.add_assoc]
    have hlen_eq :
        (parseRej12Triple b0 b1 b2).length + (parseRej12Triple b3 b4 b5).length +
          (parseRej12Triple b6 b7 b8).length + (parseRej12Triple b9 b10 b11).length +
          (parseRej12Triple b12 b13 b14).length + (parseRej12Triple b15 b16 b17).length +
          (parseRej12Triple b18 b19 b20).length + (parseRej12Triple b21 b22 b23).length =
          (parseRej12Chunk24 [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23]).length := by
      rw [parseRej12Chunk24_24]
      simp only [List.length_append]
    rw [hmerge, hlen_eq]
    unfold rejEncDecRegs
    sym_chunk_steps to 0x4
    have hadd_s :
        BitVec.ofNat 64 (parseRej12Chunk24 [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23]).length + BitVec.ofNat 64 sampled =
          BitVec.ofNat 64 (sampled + (parseRej12Chunk24 [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23]).length) := by
      rw [BitVec.add_comm, bv64_add_ofNat]
    refine close_rej_tail_ed rfl
      (by dsimp only [rejEncDecRegs]; rw [hadd_s])
      (step_tail_004_ed rb0 hrem (fun wb ac t0 t1 t2 pst' => ?_))
    have hfin := hnext wb ac t0 t1 t2 pst'
    simpa only [rejChunkStepPure, hs, ↓reduceIte] using hfin

private theorem ptsTo_split_24 {addr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} (m : Nat)
    (hm : m + 24 ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64) :
    ptsTo addr dq bs =
      (ptsTo addr dq (bs.take m) ∗
        (ptsTo (addr + BitVec.ofNat 64 m) dq ((bs.drop m).take 24) ∗
         ptsTo (addr + BitVec.ofNat 64 (m + 24)) dq (bs.drop (m + 24)))) := by
  have h1 : bs = bs.take m ++ bs.drop m := (List.take_append_drop m bs).symm
  have hlen1 : (bs.take m).length = m := List.length_take_of_le (by omega)
  have hbnd1 : (bs.take m).length + (bs.drop m).length ≤ 2 ^ 64 := by
    rw [hlen1, List.length_drop]; omega
  have h2 : bs.drop m = (bs.drop m).take 24 ++ (bs.drop m).drop 24 :=
    (List.take_append_drop 24 (bs.drop m)).symm
  have hlen2 : ((bs.drop m).take 24).length = 24 := by
    apply List.length_take_of_le; rw [List.length_drop]; omega
  have hbnd2 : ((bs.drop m).take 24).length + ((bs.drop m).drop 24).length ≤ 2 ^ 64 := by
    rw [hlen2, List.length_drop, List.length_drop]; omega
  have hdrop : (bs.drop m).drop 24 = bs.drop (m + 24) := by
    rw [List.drop_drop, Nat.add_comm]
  have haddr : addr + BitVec.ofNat 64 m + 24#64 = addr + BitVec.ofNat 64 (m + 24) := by
    rw [BitVec.add_assoc]; congr 1; exact bv64_add_ofNat m 24
  conv => lhs; rw [h1, ptsTo_append hbnd1, hlen1]
  conv => lhs; rhs; rw [h2, ptsTo_append hbnd2, hlen2, hdrop]
  simp only [haddr]

private theorem rejChunkStepPure_le_271 {sampled : Nat} (hs : sampled ≤ 271)
    (hws : List (BitVec 16)) (chunk24 : List (BitVec 8)) :
    (rejChunkStepPure sampled hws chunk24).1 ≤ 271 := by
  unfold rejChunkStepPure
  by_cases h : sampled < 256
  · simp only [h, ↓reduceIte]
    have h16 := parseRej12Chunk24_length_le_16 chunk24
    omega
  · simp [h, hs]

private theorem rejChunkStepPure_len {sampled : Nat} {hws : List (BitVec 16)}
    (hhws : hws.length = 272) (chunk24 : List (BitVec 8)) :
    (rejChunkStepPure sampled hws chunk24).2.length = 272 := by
  unfold rejChunkStepPure
  by_cases h : sampled < 256 <;> simp [h, rejWriteCandidates_length, hhws]

private theorem close_rej_res_ed {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {C : SepProp} {rb0 : MachineRegs} {dq : Dfrac} {bufPtr slotPtr : BitVec 64}
    {buf : List (BitVec 8)} {res1 res2 : Nat × List (BitVec 16)} {ptr1 ptr2 : BitVec 64}
    {rem wb ac t0 t1 t2 : BitVec 64} {pst : PState}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hres : res1 = res2) (hptr : ptr1 = ptr2)
    (hfin : Reaches onExit pc
      (C ∗
        regsOwn (rejEncDecRegs rb0 (BitVec.ofNat 64 res2.1) slotPtr ptr2 rem wb ac t0 t1 t2 pst) ∗
        ptsTo bufPtr dq buf ∗
        ptsTo slotPtr .full (packHalfwordsLE res2.2) ∗ R) post) :
    Reaches onExit pc
      (C ∗
        regsOwn (rejEncDecRegs rb0 (BitVec.ofNat 64 res1.1) slotPtr ptr1 rem wb ac t0 t1 t2 pst) ∗
        ptsTo bufPtr dq buf ∗
        ptsTo slotPtr .full (packHalfwordsLE res1.2) ∗ R) post := by
  rw [hres, hptr]; exact hfin

private theorem step_rej_chunks_from_ed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 : MachineRegs) {dq : Dfrac} {slotPtr bufPtr : BitVec 64}
    (i rem : Nat) {sampled : Nat} {x16 x17 x0 x1 x18 : BitVec 64} {pst : PState}
    {hws : List (BitVec 16)} {buf : List (BitVec 8)}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hs_le : sampled ≤ 271) (hrem : rem < 21) (hhws : hws.length = 272)
    (hbuf : 24 * (i + rem + 1) ≤ buf.length) (hbuf64 : buf.length ≤ 2 ^ 64)
    (hnext : ∀ (wbase' acc' x0' x1' x18' : BitVec 64) (pst' : PState),
      let res := (List.range (rem + 1)).foldl
        (fun p k => rejChunkStepPure p.1 p.2 ((buf.drop (24 * (i + k))).take 24))
        (sampled, hws)
      Reaches onExit (pl.atomAddr rejEncDecSubAtom.id - 0x2c#64)
        (CodeAtomLoaded rejEncDecSubAtom pl ∗
          regsOwn (rejEncDecRegs rb0 (BitVec.ofNat 64 res.1) slotPtr
            ((bufPtr + BitVec.ofNat 64 (24 * (i + rem + 1))) + 11#64)
            0#64 wbase' acc' x0' x1' x18' pst') ∗
          ptsTo bufPtr dq buf ∗
          ptsTo slotPtr .full (packHalfwordsLE res.2) ∗ R) post) :
    Reaches onExit (pl.atomAddr rejEncDecSubAtom.id + 0x10#64)
      (CodeAtomLoaded rejEncDecSubAtom pl ∗
        regsOwn (rejEncDecRegs rb0 (BitVec.ofNat 64 sampled) slotPtr
          ((bufPtr + BitVec.ofNat 64 (24 * i)) + 11#64)
          (BitVec.ofNat 64 (rem + 1)) x16 x17 x0 x1 x18 pst) ∗
        ptsTo bufPtr dq buf ∗
        ptsTo slotPtr .full (packHalfwordsLE hws) ∗ R) post := by
  induction rem generalizing i sampled hws x16 x17 x0 x1 x18 pst with
  | zero =>
    have hsp := ptsTo_split_24 (addr := bufPtr) (dq := dq) (bs := buf) (24 * i) (by omega) hbuf64
    have hchk_len : ((buf.drop (24 * i)).take 24).length = 24 := by
      rw [List.length_take, List.length_drop]; omega
    apply Reaches.mono_pre (P' := CodeAtomLoaded rejEncDecSubAtom pl ∗
      regsOwn (rejEncDecRegs rb0 (BitVec.ofNat 64 sampled) slotPtr
        ((bufPtr + BitVec.ofNat 64 (24 * i)) + 11#64) 1#64 x16 x17 x0 x1 x18 pst) ∗
      ptsTo (bufPtr + BitVec.ofNat 64 (24 * i)) dq ((buf.drop (24 * i)).take 24) ∗
      ptsTo slotPtr .full (packHalfwordsLE hws) ∗
      (ptsTo bufPtr dq (buf.take (24 * i)) ∗
        ptsTo (bufPtr + BitVec.ofNat 64 (24 * i + 24)) dq (buf.drop (24 * i + 24)) ∗ R))
      (by rw [hsp]; sep_perm)
    refine step_rej_chunk_ed rb0 hs_le (by omega) hhws hchk_len (fun wb ac t0 t1 t2 pst' => ?_)
    dsimp only [↓reduceIte]
    apply Reaches.mono_pre (P' := CodeAtomLoaded rejEncDecSubAtom pl ∗
      regsOwn (rejEncDecRegs rb0
        (BitVec.ofNat 64 (rejChunkStepPure sampled hws ((buf.drop (24 * i)).take 24)).1) slotPtr
        (((bufPtr + BitVec.ofNat 64 (24 * i)) + 24#64) + 11#64) 0#64 wb ac t0 t1 t2 pst') ∗
      ptsTo bufPtr dq buf ∗
      ptsTo slotPtr .full
        (packHalfwordsLE (rejChunkStepPure sampled hws ((buf.drop (24 * i)).take 24)).2) ∗ R)
      (by rw [hsp]; sep_perm)
    refine close_rej_res_ed ?_ ?_ (hnext wb ac t0 t1 t2 pst')
    · symm
      rw [show List.range (0 + 1) = [0] from rfl, List.foldl_cons, List.foldl_nil, Nat.add_zero]
    · congr 1
      rw [BitVec.add_assoc]; congr 1
      exact bv64_add_ofNat (24 * i) 24
  | succ rem' ih =>
    have hsp := ptsTo_split_24 (addr := bufPtr) (dq := dq) (bs := buf) (24 * i) (by omega) hbuf64
    have hchk_len : ((buf.drop (24 * i)).take 24).length = 24 := by
      rw [List.length_take, List.length_drop]; omega
    apply Reaches.mono_pre (P' := CodeAtomLoaded rejEncDecSubAtom pl ∗
      regsOwn (rejEncDecRegs rb0 (BitVec.ofNat 64 sampled) slotPtr
        ((bufPtr + BitVec.ofNat 64 (24 * i)) + 11#64)
        (BitVec.ofNat 64 (rem' + 1 + 1)) x16 x17 x0 x1 x18 pst) ∗
      ptsTo (bufPtr + BitVec.ofNat 64 (24 * i)) dq ((buf.drop (24 * i)).take 24) ∗
      ptsTo slotPtr .full (packHalfwordsLE hws) ∗
      (ptsTo bufPtr dq (buf.take (24 * i)) ∗
        ptsTo (bufPtr + BitVec.ofNat 64 (24 * i + 24)) dq (buf.drop (24 * i + 24)) ∗ R))
      (by rw [hsp]; sep_perm)
    refine step_rej_chunk_ed rb0 hs_le (by omega) hhws hchk_len (fun wb ac t0 t1 t2 pst1 => ?_)
    dsimp only [Nat.succ_ne_zero, ↓reduceIte]
    have hs1 : (rejChunkStepPure sampled hws ((buf.drop (24 * i)).take 24)).1 ≤ 271 :=
      rejChunkStepPure_le_271 hs_le hws _
    have hlen1 : (rejChunkStepPure sampled hws ((buf.drop (24 * i)).take 24)).2.length = 272 :=
      rejChunkStepPure_len hhws _
    generalize hres : rejChunkStepPure sampled hws ((buf.drop (24 * i)).take 24) = res1 at hs1 hlen1 ⊢
    apply Reaches.mono_pre (P' := CodeAtomLoaded rejEncDecSubAtom pl ∗
      regsOwn (rejEncDecRegs rb0 (BitVec.ofNat 64 res1.1) slotPtr
        (((bufPtr + BitVec.ofNat 64 (24 * i)) + 24#64) + 11#64)
        (BitVec.ofNat 64 (rem' + 1)) wb ac t0 t1 t2 pst1) ∗
      ptsTo bufPtr dq buf ∗
      ptsTo slotPtr .full (packHalfwordsLE res1.2) ∗ R)
      (by rw [hsp]; sep_perm)
    refine close_rej_res_ed (res1 := res1) (res2 := res1) rfl
      (by congr 1; rw [BitVec.add_assoc]; congr 1; exact bv64_add_ofNat (24 * i) 24)
      (ih (i + 1) hs1 (by omega) hlen1 (by omega) (fun wb2 ac2 u0 u1 u2 pst2 => ?_))
    have hidx : 24 * (i + 1 + rem' + 1) = 24 * (i + (rem' + 1) + 1) := by omega
    refine close_rej_res_ed ?_ (by rw [hidx]) (hnext wb2 ac2 u0 u1 u2 pst2)
    symm
    rw [@List.range_succ_eq_map (rem' + 1), List.foldl_cons, List.foldl_map]
    simp only [Nat.add_zero]
    rw [hres]
    have hstep_eq :
        (fun (p : Nat × List (BitVec 16)) (k : Nat) =>
          rejChunkStepPure p.1 p.2 ((buf.drop (24 * (i + (k + 1)))).take 24)) =
        (fun (p : Nat × List (BitVec 16)) (k : Nat) =>
          rejChunkStepPure p.1 p.2 ((buf.drop (24 * (i + 1 + k))).take 24)) := by
      funext p k
      have hk : 24 * (i + (k + 1)) = 24 * (i + 1 + k) := by omega
      rw [hk]
    rw [hstep_eq]

/-- Multi-chunk `rej_uniform` loop stepping `rem + 1` consecutive 24-byte chunks (`21` or `7`)
    from `+0x010` directly to the outer loop header `pl.atomAddr rejEncDecSubAtom.id - 0x2c#64`. -/
theorem step_rej_chunks_ed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 : MachineRegs) {dq : Dfrac} {slotPtr bufPtr : BitVec 64}
    (rem : Nat) {sampled : Nat} {x16 x17 x0 x1 x18 : BitVec 64} {pst : PState}
    {hws : List (BitVec 16)} {buf : List (BitVec 8)}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hs_le : sampled ≤ 271) (hrem : rem < 21) (hhws : hws.length = 272)
    (hbuf : 24 * (rem + 1) ≤ buf.length) (hbuf64 : buf.length ≤ 2 ^ 64)
    (hnext : ∀ (wbase' acc' x0' x1' x18' : BitVec 64) (pst' : PState),
      let res := rejChunksFoldPure buf (rem + 1) sampled hws
      Reaches onExit (pl.atomAddr rejEncDecSubAtom.id - 0x2c#64)
        (CodeAtomLoaded rejEncDecSubAtom pl ∗
          regsOwn (rejEncDecRegs rb0 (BitVec.ofNat 64 res.1) slotPtr
            ((bufPtr + BitVec.ofNat 64 (24 * (rem + 1))) + 11#64)
            0#64 wbase' acc' x0' x1' x18' pst') ∗
          ptsTo bufPtr dq buf ∗
          ptsTo slotPtr .full (packHalfwordsLE res.2) ∗ R) post) :
    Reaches onExit (pl.atomAddr rejEncDecSubAtom.id + 0x10#64)
      (CodeAtomLoaded rejEncDecSubAtom pl ∗
        regsOwn (rejEncDecRegs rb0 (BitVec.ofNat 64 sampled) slotPtr (bufPtr + 11#64)
          (BitVec.ofNat 64 (rem + 1)) x16 x17 x0 x1 x18 pst) ∗
        ptsTo bufPtr dq buf ∗
        ptsTo slotPtr .full (packHalfwordsLE hws) ∗ R) post := by
  have hfn :
      (List.range (rem + 1)).foldl
        (fun p k => rejChunkStepPure p.1 p.2 ((buf.drop (24 * (0 + k))).take 24)) (sampled, hws) =
      rejChunksFoldPure buf (rem + 1) sampled hws := by
    unfold rejChunksFoldPure
    have hstep0 :
        (fun (p : Nat × List (BitVec 16)) (k : Nat) =>
          rejChunkStepPure p.1 p.2 ((buf.drop (24 * (0 + k))).take 24)) =
        (fun (p : Nat × List (BitVec 16)) (k : Nat) =>
          rejChunkStepPure p.1 p.2 ((buf.drop (24 * k)).take 24)) := by
      funext p k; rw [Nat.zero_add]
    rw [hstep0]
  refine close_rej_res_ed (res1 := (sampled, hws)) (res2 := (sampled, hws)) rfl
    (by simp only [Nat.mul_zero, BitVec.add_zero])
    (@step_rej_chunks_from_ed onExit pl rb0 dq slotPtr bufPtr
      0 rem sampled x16 x17 x0 x1 x18 pst hws buf R post
      hs_le hrem hhws (by simpa using hbuf) hbuf64
      (fun wb ac t0 t1 t2 pst' => ?_))
  have hidx0 : 24 * (0 + rem + 1) = 24 * (rem + 1) := by omega
  refine close_rej_res_ed hfn (by rw [hidx0]) (hnext wb ac t0 t1 t2 pst')

end LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopRejEncDec
