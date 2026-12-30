/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopRejKp -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.AutoRejEngine -- proof-setup: allow-public-import
meta import LibsignalBinary.Proofs.Crypto.MlKem.AutoRejEngine

/-!
# Kyber-1024 `dec2` `rej_sample` Multi-Chunk Proof (`subAtom 1001`) (`KyberSampleRej2`)

`AutoRejEngine`-backed proof of all 8 triples (`t = 0..7`), single-chunk `step_rej_chunk_dec2`,
and multi-chunk `step_rej_chunks_dec2` for `rejInnerDec2SegAtom` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej2

open Arm64 (PState)
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp Dfrac MachineRegs Reaches regsOwn ptsTo)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (mlkemQ)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec (
  rej12D1 rej12D2 parseRej12Triple parseRej12Triple_length_le_2 parseRej12Chunk24
  packHalfwordsLE rejWriteCandidates rejChunkStepPure rejChunksFoldPure
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0 (
  rejInnerDec2SegAtom rejInnerDec2SegAtom_len
)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopRejKp (rejKpRegs)
open LibsignalBinary.Proofs.Crypto.MlKem.AutoRejEngine (
  rawD1_64 bv64_lsl1_ofNat bv64_add_ofNat bv64_add1_ofNat bv64_sub1_succ
  trunc16_d1 trunc16_d2 rejWrite_triple_step parseTriple_len_step
  decompose_chunk24 ptr_advance_24 merge_8_triples_write merge_8_triples_len
  step_strh_imm0_gen step_strh_reg_gen close_rej_step_gen step_rej_chunks_gen
  rej_d1_lt_of_ule_true rej_d1_not_lt_of_ule_false rej_d1_not_lt_of_hi_true rej_d1_lt_of_hi_false
  rej_d1_not_lt_of_uge_true rej_d1_lt_of_uge_false
  rej_d2_lt_of_ule_true rej_d2_not_lt_of_ule_false rej_d2_not_lt_of_hi_true rej_d2_lt_of_hi_false
  rej_d2_not_lt_of_uge_true rej_d2_lt_of_uge_false rej_d2_lt_of_ult_true rej_d2_not_lt_of_ult_false
)

private theorem simd_eta (v : AtomSep.SimdRegs) :
    ({ v0 := v.v0, v1 := v.v1, v2 := v.v2, v3 := v.v3, v4 := v.v4, v5 := v.v5, v6 := v.v6, v7 := v.v7,
       v8 := v.v8, v9 := v.v9, v10 := v.v10, v11 := v.v11, v12 := v.v12, v13 := v.v13, v14 := v.v14, v15 := v.v15,
       v16 := v.v16, v17 := v.v17, v18 := v.v18, v19 := v.v19, v20 := v.v20, v21 := v.v21, v22 := v.v22, v23 := v.v23,
       v24 := v.v24, v25 := v.v25, v26 := v.v26, v27 := v.v27, v28 := v.v28, v29 := v.v29, v30 := v.v30, v31 := v.v31 } : AtomSep.SimdRegs) = v := by
  cases v; rfl

set_option maxRecDepth 200000 in
private theorem step_triple0_dec2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 : MachineRegs) {dq : Dfrac} {slotPtr chunkPtr : BitVec 64}
    {sampled : Nat} {rem x15 x16 x0 x17 x18 : BitVec 64} {pst : PState}
    {hws : List (BitVec 16)}
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 : BitVec 8)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hs : sampled < 256) (hhws : hws.length = 272)
    (hnext : ∀ (x0' x17' x18' : BitVec 64) (pst' : PState),
      let cs0 := parseRej12Triple b0 b1 b2
      Reaches onExit (pl.atomAddr rejInnerDec2SegAtom.id + 0x54#64)
        (CodeAtomLoaded rejInnerDec2SegAtom pl ∗
          regsOwn (rejKpRegs rb0 (BitVec.ofNat 64 sampled) slotPtr (chunkPtr + 11#64)
            rem (slotPtr + BitVec.ofNat 64 (2 * sampled))
            (BitVec.ofNat 64 cs0.length) x0' x17' x18' pst') ∗
          ptsTo chunkPtr dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] ∗
          ptsTo slotPtr .full (packHalfwordsLE (rejWriteCandidates hws sampled cs0)) ∗ R) post) :
    Reaches onExit (pl.atomAddr rejInnerDec2SegAtom.id + 0x18#64)
      (CodeAtomLoaded rejInnerDec2SegAtom pl ∗
        regsOwn (rejKpRegs rb0 (BitVec.ofNat 64 sampled) slotPtr (chunkPtr + 11#64)
          rem x15 x16 x0 x17 x18 pst) ∗
        ptsTo chunkPtr dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] ∗
        ptsTo slotPtr .full (packHalfwordsLE hws) ∗ R) post := by
  unfold rejKpRegs
  sym_chunk_steps to 0x2c
  sym_branch hbr1
  · have hd1 := rej_d1_not_lt_of_uge_true b0 b1 hbr1
    sym_chunk_steps to 0x184
    sym_branch hbr2
    · have hd2 := rej_d2_lt_of_ult_true b1 b2 hbr2
      refine step_strh_reg_gen rejInnerDec2SegAtom 0x4c .x17 .x15 .x16 slotPtr sampled 0 hws
        (BitVec.ofNat 16 (rej12D2 b1 b2))
        (by decide) (by rw [rejInnerDec2SegAtom_len]; omega) rfl (by decide) (by decide) (by decide)
        (trunc16_d2 b1 b2) (by dsimp only [AtomSep.MachineRegs.readReg64]; rw [bv64_lsl1_ofNat sampled hs]; rfl) rfl (by omega) hhws ?_
      sym_chunk_steps to 0x54
      refine close_rej_step_gen rfl
        (by rw [rejWrite_triple_step]; simp only [hd1, hd2, ↓reduceIte, Nat.add_zero])
        (by dsimp only [rejKpRegs]; rw [parseTriple_len_step, bv64_lsl1_ofNat sampled hs]; simp only [hd1, hd2, ↓reduceIte, Nat.zero_add]; rfl)
        (hnext _ _ _ _)
    · have hd2 := rej_d2_not_lt_of_ult_false b1 b2 hbr2
      sym_chunk_steps to 0x54
      refine close_rej_step_gen rfl
        (by rw [rejWrite_triple_step]; simp only [hd1, hd2, ↓reduceIte])
        (by dsimp only [rejKpRegs]; rw [parseTriple_len_step, bv64_lsl1_ofNat sampled hs]; simp only [hd1, hd2, ↓reduceIte, Nat.add_zero]; rfl)
        (hnext _ _ _ _)
  · have hd1 := rej_d1_lt_of_uge_false b0 b1 hbr1
    refine step_strh_imm0_gen rejInnerDec2SegAtom .x16 .x15 slotPtr sampled hws
      (by rw [rejInnerDec2SegAtom_len]; omega) rfl (by decide) (by decide) (by decide)
      (by dsimp only [AtomSep.MachineRegs.readReg64]; rw [bv64_lsl1_ofNat sampled hs]; rfl) (trunc16_d1 b0 b1) (by omega) hhws ?_
    have hhws1 : (hws.set sampled (BitVec.ofNat 16 (rej12D1 b0 b1))).length = 272 := by simp [hhws]
    sym_chunk_steps to 0x48
    sym_branch hbr2
    · have hd2 := rej_d2_not_lt_of_uge_true b1 b2 hbr2
      refine close_rej_step_gen rfl
        (by rw [rejWrite_triple_step]; simp only [hd1, hd2, ↓reduceIte])
        (by dsimp only [rejKpRegs]; rw [parseTriple_len_step, bv64_lsl1_ofNat sampled hs]; simp only [hd1, hd2, ↓reduceIte, Nat.add_zero]; rfl)
        (hnext _ _ _ _)
    · have hd2 := rej_d2_lt_of_uge_false b1 b2 hbr2
      refine step_strh_reg_gen rejInnerDec2SegAtom 0x4c .x17 .x15 .x16 slotPtr sampled 1
        (hws.set sampled (BitVec.ofNat 16 (rej12D1 b0 b1))) (BitVec.ofNat 16 (rej12D2 b1 b2))
        (by decide) (by rw [rejInnerDec2SegAtom_len]; omega) rfl (by decide) (by decide) (by decide)
        (trunc16_d2 b1 b2) (by dsimp only [AtomSep.MachineRegs.readReg64]; rw [bv64_lsl1_ofNat sampled hs]; rfl) rfl (by omega) hhws1 ?_
      sym_chunk_steps to 0x54
      refine close_rej_step_gen rfl
        (by rw [rejWrite_triple_step]; simp only [hd1, hd2, ↓reduceIte])
        (by dsimp only [rejKpRegs]; rw [parseTriple_len_step, bv64_lsl1_ofNat sampled hs]; simp only [hd1, hd2, ↓reduceIte]; rfl)
        (hnext _ _ _ _)

set_option maxRecDepth 200000 in
private theorem step_triple1_dec2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 : MachineRegs) {dq : Dfrac} {slotPtr chunkPtr : BitVec 64}
    {sampled acc : Nat} {rem x0 x17 x18 : BitVec 64} {pst : PState}
    {hws : List (BitVec 16)} (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 : BitVec 8)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hs : sampled < 256) (hacc : acc ≤ 2) (hhws : hws.length = 272)
    (hnext : ∀ (alt' : Bool) (x0' x17' x18' : BitVec 64) (pst' : PState),
      let cs := parseRej12Triple b3 b4 b5
      Reaches onExit (pl.atomAddr rejInnerDec2SegAtom.id + (if alt' then 0x1b0#64 else 0x7c#64))
        (CodeAtomLoaded rejInnerDec2SegAtom pl ∗
          regsOwn (rejKpRegs rb0 (BitVec.ofNat 64 sampled) slotPtr (chunkPtr + 11#64)
            rem (slotPtr + BitVec.ofNat 64 (2 * sampled))
            (BitVec.ofNat 64 (acc + cs.length)) x0' x17' x18' pst') ∗
          ptsTo chunkPtr dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] ∗
          ptsTo slotPtr .full (packHalfwordsLE (rejWriteCandidates hws (sampled + acc) cs)) ∗ R) post) :
    Reaches onExit (pl.atomAddr rejInnerDec2SegAtom.id + 0x54#64)
      (CodeAtomLoaded rejInnerDec2SegAtom pl ∗
        regsOwn (rejKpRegs rb0 (BitVec.ofNat 64 sampled) slotPtr (chunkPtr + 11#64)
          rem (slotPtr + BitVec.ofNat 64 (2 * sampled))
          (BitVec.ofNat 64 acc) x0 x17 x18 pst) ∗
        ptsTo chunkPtr dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] ∗
        ptsTo slotPtr .full (packHalfwordsLE hws) ∗ R) post := by
  rej_prove_t1 rejInnerDec2SegAtom rejInnerDec2SegAtom_len rejKpRegs .x15 .x16 .x18 .x17 b3 b4 b5 0x18c 0x68 0x1a4 0x1a8 0x1b0 0x78 0x64 x0 (BitVec.zeroExtend 64 b4) (rawD1_64 b3 b4)

set_option maxRecDepth 200000 in
private theorem step_triple2_dec2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 : MachineRegs) {dq : Dfrac} {slotPtr chunkPtr : BitVec 64}
    {sampled acc : Nat} (alt : Bool) {rem x0 x17 x18 : BitVec 64} {pst : PState}
    {hws : List (BitVec 16)} (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 : BitVec 8)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hs : sampled < 256) (hacc : acc ≤ 4) (hhws : hws.length = 272)
    (hnext : ∀ (alt' : Bool) (x0' x17' x18' : BitVec 64) (pst' : PState),
      let cs := parseRej12Triple b6 b7 b8
      Reaches onExit (pl.atomAddr rejInnerDec2SegAtom.id + (if alt' then 0x1e8#64 else 0xa4#64))
        (CodeAtomLoaded rejInnerDec2SegAtom pl ∗
          regsOwn (rejKpRegs rb0 (BitVec.ofNat 64 sampled) slotPtr (chunkPtr + 11#64)
            rem (slotPtr + BitVec.ofNat 64 (2 * sampled))
            (BitVec.ofNat 64 (acc + cs.length)) x0' x17' x18' pst') ∗
          ptsTo chunkPtr dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] ∗
          ptsTo slotPtr .full (packHalfwordsLE (rejWriteCandidates hws (sampled + acc) cs)) ∗ R) post) :
    Reaches onExit (pl.atomAddr rejInnerDec2SegAtom.id + (if alt then 0x1b0#64 else 0x7c#64))
      (CodeAtomLoaded rejInnerDec2SegAtom pl ∗
        regsOwn (rejKpRegs rb0 (BitVec.ofNat 64 sampled) slotPtr (chunkPtr + 11#64)
          rem (slotPtr + BitVec.ofNat 64 (2 * sampled))
          (BitVec.ofNat 64 acc) x0 x17 x18 pst) ∗
        ptsTo chunkPtr dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] ∗
        ptsTo slotPtr .full (packHalfwordsLE hws) ∗ R) post := by
  rej_prove_mid rejInnerDec2SegAtom rejInnerDec2SegAtom_len rejKpRegs .x15 .x16 .x18 .x17 b6 b7 b8 0x1c4 0x90 0x1dc 0x1e0 0x1e8 0xa0 0x8c 0x1c0 x0 (BitVec.zeroExtend 64 b7) (rawD1_64 b6 b7)

set_option maxRecDepth 200000 in
private theorem step_triple3_dec2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 : MachineRegs) {dq : Dfrac} {slotPtr chunkPtr : BitVec 64}
    {sampled acc : Nat} (alt : Bool) {rem x0 x17 x18 : BitVec 64} {pst : PState}
    {hws : List (BitVec 16)} (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 : BitVec 8)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hs : sampled < 256) (hacc : acc ≤ 6) (hhws : hws.length = 272)
    (hnext : ∀ (alt' : Bool) (x0' x17' x18' : BitVec 64) (pst' : PState),
      let cs := parseRej12Triple b9 b10 b11
      Reaches onExit (pl.atomAddr rejInnerDec2SegAtom.id + (if alt' then 0x220#64 else 0xcc#64))
        (CodeAtomLoaded rejInnerDec2SegAtom pl ∗
          regsOwn (rejKpRegs rb0 (BitVec.ofNat 64 sampled) slotPtr (chunkPtr + 11#64)
            rem (slotPtr + BitVec.ofNat 64 (2 * sampled))
            (BitVec.ofNat 64 (acc + cs.length)) x0' x17' x18' pst') ∗
          ptsTo chunkPtr dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] ∗
          ptsTo slotPtr .full (packHalfwordsLE (rejWriteCandidates hws (sampled + acc) cs)) ∗ R) post) :
    Reaches onExit (pl.atomAddr rejInnerDec2SegAtom.id + (if alt then 0x1e8#64 else 0xa4#64))
      (CodeAtomLoaded rejInnerDec2SegAtom pl ∗
        regsOwn (rejKpRegs rb0 (BitVec.ofNat 64 sampled) slotPtr (chunkPtr + 11#64)
          rem (slotPtr + BitVec.ofNat 64 (2 * sampled))
          (BitVec.ofNat 64 acc) x0 x17 x18 pst) ∗
        ptsTo chunkPtr dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] ∗
        ptsTo slotPtr .full (packHalfwordsLE hws) ∗ R) post := by
  rej_prove_mid rejInnerDec2SegAtom rejInnerDec2SegAtom_len rejKpRegs .x15 .x16 .x18 .x17 b9 b10 b11 0x1fc 0xb8 0x214 0x218 0x220 0xc8 0xb4 0x1f8 x0 (BitVec.zeroExtend 64 b10) (rawD1_64 b9 b10)

set_option maxRecDepth 200000 in
private theorem step_triple4_dec2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 : MachineRegs) {dq : Dfrac} {slotPtr chunkPtr : BitVec 64}
    {sampled acc : Nat} (alt : Bool) {rem x0 x17 x18 : BitVec 64} {pst : PState}
    {hws : List (BitVec 16)} (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 : BitVec 8)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hs : sampled < 256) (hacc : acc ≤ 8) (hhws : hws.length = 272)
    (hnext : ∀ (alt' : Bool) (x0' x17' x18' : BitVec 64) (pst' : PState),
      let cs := parseRej12Triple b12 b13 b14
      Reaches onExit (pl.atomAddr rejInnerDec2SegAtom.id + (if alt' then 0x258#64 else 0xf4#64))
        (CodeAtomLoaded rejInnerDec2SegAtom pl ∗
          regsOwn (rejKpRegs rb0 (BitVec.ofNat 64 sampled) slotPtr (chunkPtr + 11#64)
            rem (slotPtr + BitVec.ofNat 64 (2 * sampled))
            (BitVec.ofNat 64 (acc + cs.length)) x0' x17' x18' pst') ∗
          ptsTo chunkPtr dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] ∗
          ptsTo slotPtr .full (packHalfwordsLE (rejWriteCandidates hws (sampled + acc) cs)) ∗ R) post) :
    Reaches onExit (pl.atomAddr rejInnerDec2SegAtom.id + (if alt then 0x220#64 else 0xcc#64))
      (CodeAtomLoaded rejInnerDec2SegAtom pl ∗
        regsOwn (rejKpRegs rb0 (BitVec.ofNat 64 sampled) slotPtr (chunkPtr + 11#64)
          rem (slotPtr + BitVec.ofNat 64 (2 * sampled))
          (BitVec.ofNat 64 acc) x0 x17 x18 pst) ∗
        ptsTo chunkPtr dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] ∗
        ptsTo slotPtr .full (packHalfwordsLE hws) ∗ R) post := by
  rej_prove_mid rejInnerDec2SegAtom rejInnerDec2SegAtom_len rejKpRegs .x15 .x16 .x18 .x17 b12 b13 b14 0x234 0xe0 0x24c 0x250 0x258 0xf0 0xdc 0x230 x0 (BitVec.zeroExtend 64 b13) (rawD1_64 b12 b13)

set_option maxRecDepth 200000 in
private theorem step_triple5_dec2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 : MachineRegs) {dq : Dfrac} {slotPtr chunkPtr : BitVec 64}
    {sampled acc : Nat} (alt : Bool) {rem x0 x17 x18 : BitVec 64} {pst : PState}
    {hws : List (BitVec 16)} (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 : BitVec 8)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hs : sampled < 256) (hacc : acc ≤ 10) (hhws : hws.length = 272)
    (hnext : ∀ (alt' : Bool) (x0' x17' x18' : BitVec 64) (pst' : PState),
      let cs := parseRej12Triple b15 b16 b17
      Reaches onExit (pl.atomAddr rejInnerDec2SegAtom.id + (if alt' then 0x290#64 else 0x11c#64))
        (CodeAtomLoaded rejInnerDec2SegAtom pl ∗
          regsOwn (rejKpRegs rb0 (BitVec.ofNat 64 sampled) slotPtr (chunkPtr + 11#64)
            rem (slotPtr + BitVec.ofNat 64 (2 * sampled))
            (BitVec.ofNat 64 (acc + cs.length)) x0' x17' x18' pst') ∗
          ptsTo chunkPtr dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] ∗
          ptsTo slotPtr .full (packHalfwordsLE (rejWriteCandidates hws (sampled + acc) cs)) ∗ R) post) :
    Reaches onExit (pl.atomAddr rejInnerDec2SegAtom.id + (if alt then 0x258#64 else 0xf4#64))
      (CodeAtomLoaded rejInnerDec2SegAtom pl ∗
        regsOwn (rejKpRegs rb0 (BitVec.ofNat 64 sampled) slotPtr (chunkPtr + 11#64)
          rem (slotPtr + BitVec.ofNat 64 (2 * sampled))
          (BitVec.ofNat 64 acc) x0 x17 x18 pst) ∗
        ptsTo chunkPtr dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] ∗
        ptsTo slotPtr .full (packHalfwordsLE hws) ∗ R) post := by
  rej_prove_mid rejInnerDec2SegAtom rejInnerDec2SegAtom_len rejKpRegs .x15 .x16 .x0 .x17 b15 b16 b17 0x270 0x10c 0x284 0x288 0x290 0x118 0x108 0x26c (rawD1_64 b15 b16) (BitVec.zeroExtend 64 b16) (BitVec.zeroExtend 64 b17)

set_option maxRecDepth 200000 in
private theorem step_triple6_dec2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 : MachineRegs) {dq : Dfrac} {slotPtr chunkPtr : BitVec 64}
    {sampled acc : Nat} (alt : Bool) {rem x0 x17 x18 : BitVec 64} {pst : PState}
    {hws : List (BitVec 16)} (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 : BitVec 8)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hs : sampled < 256) (hacc : acc ≤ 12) (hhws : hws.length = 272)
    (hnext : ∀ (alt' : Bool) (x0' x17' x18' : BitVec 64) (pst' : PState),
      let cs := parseRej12Triple b18 b19 b20
      Reaches onExit (pl.atomAddr rejInnerDec2SegAtom.id + (if alt' then 0x2c8#64 else 0x144#64))
        (CodeAtomLoaded rejInnerDec2SegAtom pl ∗
          regsOwn (rejKpRegs rb0 (BitVec.ofNat 64 sampled) slotPtr (chunkPtr + 11#64)
            rem (slotPtr + BitVec.ofNat 64 (2 * sampled))
            (BitVec.ofNat 64 (acc + cs.length)) x0' x17' x18' pst') ∗
          ptsTo chunkPtr dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] ∗
          ptsTo slotPtr .full (packHalfwordsLE (rejWriteCandidates hws (sampled + acc) cs)) ∗ R) post) :
    Reaches onExit (pl.atomAddr rejInnerDec2SegAtom.id + (if alt then 0x290#64 else 0x11c#64))
      (CodeAtomLoaded rejInnerDec2SegAtom pl ∗
        regsOwn (rejKpRegs rb0 (BitVec.ofNat 64 sampled) slotPtr (chunkPtr + 11#64)
          rem (slotPtr + BitVec.ofNat 64 (2 * sampled))
          (BitVec.ofNat 64 acc) x0 x17 x18 pst) ∗
        ptsTo chunkPtr dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] ∗
        ptsTo slotPtr .full (packHalfwordsLE hws) ∗ R) post := by
  rej_prove_mid rejInnerDec2SegAtom rejInnerDec2SegAtom_len rejKpRegs .x15 .x16 .x0 .x17 b18 b19 b20 0x2a8 0x134 0x2bc 0x2c0 0x2c8 0x140 0x130 0x2a4 (rawD1_64 b18 b19) (BitVec.zeroExtend 64 b19) (BitVec.zeroExtend 64 b20)

set_option maxRecDepth 200000 in
private theorem step_triple7_dec2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 : MachineRegs) {dq : Dfrac} {slotPtr chunkPtr : BitVec 64}
    {sampled acc : Nat} (alt : Bool) {rem x0 x17 x18 : BitVec 64} {pst : PState}
    {hws : List (BitVec 16)} (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 : BitVec 8)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hs : sampled < 256) (hacc : acc ≤ 14) (hhws : hws.length = 272)
    (hnext : ∀ (x0' x17' x18' : BitVec 64) (pst' : PState),
      let cs := parseRej12Triple b21 b22 b23
      Reaches onExit (pl.atomAddr rejInnerDec2SegAtom.id + 0#64)
        (CodeAtomLoaded rejInnerDec2SegAtom pl ∗
          regsOwn (rejKpRegs rb0 (BitVec.ofNat 64 sampled) slotPtr (chunkPtr + 11#64)
            rem (slotPtr + BitVec.ofNat 64 (2 * sampled))
            (BitVec.ofNat 64 (acc + cs.length)) x0' x17' x18' pst') ∗
          ptsTo chunkPtr dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] ∗
          ptsTo slotPtr .full (packHalfwordsLE (rejWriteCandidates hws (sampled + acc) cs)) ∗ R) post) :
    Reaches onExit (pl.atomAddr rejInnerDec2SegAtom.id + (if alt then 0x2c8#64 else 0x144#64))
      (CodeAtomLoaded rejInnerDec2SegAtom pl ∗
        regsOwn (rejKpRegs rb0 (BitVec.ofNat 64 sampled) slotPtr (chunkPtr + 11#64)
          rem (slotPtr + BitVec.ofNat 64 (2 * sampled))
          (BitVec.ofNat 64 acc) x0 x17 x18 pst) ∗
        ptsTo chunkPtr dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] ∗
        ptsTo slotPtr .full (packHalfwordsLE hws) ∗ R) post := by
  have hS1 : rej12D1 b21 b22 < mlkemQ → ∀ (pst1 : PState),
      Reaches onExit (pl.atomAddr rejInnerDec2SegAtom.id + 0x2e0#64)
        (CodeAtomLoaded rejInnerDec2SegAtom pl ∗
          regsOwn (rejKpRegs rb0 (BitVec.ofNat 64 sampled) slotPtr (chunkPtr + 11#64)
            rem (slotPtr + BitVec.ofNat 64 (2 * sampled)) (BitVec.ofNat 64 acc)
            (rawD1_64 b21 b22) (BitVec.zeroExtend 64 b22) (BitVec.zeroExtend 64 b23) pst1) ∗
          ptsTo chunkPtr dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] ∗
          ptsTo slotPtr .full (packHalfwordsLE hws) ∗ R) post := by
    intro hd1 pst1; unfold rejKpRegs
    refine step_strh_reg_gen rejInnerDec2SegAtom 0x2e0 .x0 .x15 .x16 slotPtr sampled acc hws
      (BitVec.ofNat 16 (rej12D1 b21 b22))
      (by decide) (by rw [rejInnerDec2SegAtom_len]; omega) rfl (by decide) (by decide) (by decide)
      (trunc16_d1 b21 b22) rfl rfl (by omega) hhws ?_
    sym_chunk_steps to 0x2f4; sym_branch hbr2
    · have hd2 := rej_d2_not_lt_of_hi_true b22 b23 hbr2
      refine close_rej_step_gen rfl
        (by rw [rejWrite_triple_step]; simp only [hd1, hd2, ↓reduceIte])
        (by dsimp only [rejKpRegs]; rw [parseTriple_len_step]; simp only [hd1, hd2, ↓reduceIte, Nat.add_zero, bv64_add1_ofNat]; rfl)
        (hnext _ _ _ _)
    · have hd2 := rej_d2_lt_of_hi_false b22 b23 hbr2
      have hhws1 : (hws.set (sampled + acc) (BitVec.ofNat 16 (rej12D1 b21 b22))).length = 272 := by simp [hhws]
      refine step_strh_reg_gen rejInnerDec2SegAtom 0x2f8 .x17 .x15 .x16 slotPtr sampled (acc + 1)
        (hws.set (sampled + acc) (BitVec.ofNat 16 (rej12D1 b21 b22))) (BitVec.ofNat 16 (rej12D2 b22 b23))
        (by decide) (by rw [rejInnerDec2SegAtom_len]; omega) rfl (by decide) (by decide) (by decide)
        (trunc16_d2 b22 b23) rfl (by dsimp only [AtomSep.MachineRegs.readReg64]; rw [bv64_add1_ofNat]; rfl) (by omega) hhws1 ?_
      sym_chunk_steps to 0x300; sym_step
      refine close_rej_step_gen rfl
        (by rw [rejWrite_triple_step]; simp only [hd1, hd2, ↓reduceIte, Nat.add_assoc])
        (by dsimp only [rejKpRegs]; rw [parseTriple_len_step]; simp only [hd1, hd2, ↓reduceIte, bv64_add_ofNat]; rfl)
        (hnext _ _ _ _)
  have hD2 : ¬ (rej12D1 b21 b22 < mlkemQ) → ∀ (pst1 : PState),
      Reaches onExit (pl.atomAddr rejInnerDec2SegAtom.id + 0x15c#64)
        (CodeAtomLoaded rejInnerDec2SegAtom pl ∗
          regsOwn (rejKpRegs rb0 (BitVec.ofNat 64 sampled) slotPtr (chunkPtr + 11#64)
            rem (slotPtr + BitVec.ofNat 64 (2 * sampled)) (BitVec.ofNat 64 acc)
            (rawD1_64 b21 b22) (BitVec.zeroExtend 64 b22) (BitVec.zeroExtend 64 b23) pst1) ∗
          ptsTo chunkPtr dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] ∗
          ptsTo slotPtr .full (packHalfwordsLE hws) ∗ R) post := by
    intro hd1 pst1; unfold rejKpRegs
    sym_chunk_steps to 0x168; sym_branch hbr2
    · have hd2 := rej_d2_not_lt_of_hi_true b22 b23 hbr2
      refine close_rej_step_gen rfl
        (by rw [rejWrite_triple_step]; simp only [hd1, hd2, ↓reduceIte])
        (by dsimp only [rejKpRegs]; rw [parseTriple_len_step]; simp only [hd1, hd2, ↓reduceIte, Nat.add_zero]; rfl)
        (hnext _ _ _ _)
    · have hd2 := rej_d2_lt_of_hi_false b22 b23 hbr2
      sym_chunk_steps to 0x2f8
      refine step_strh_reg_gen rejInnerDec2SegAtom 0x2f8 .x17 .x15 .x16 slotPtr sampled acc hws
        (BitVec.ofNat 16 (rej12D2 b22 b23))
        (by decide) (by rw [rejInnerDec2SegAtom_len]; omega) rfl (by decide) (by decide) (by decide)
        (trunc16_d2 b22 b23) rfl rfl (by omega) hhws ?_
      sym_chunk_steps to 0x300; sym_step
      refine close_rej_step_gen rfl
        (by rw [rejWrite_triple_step]; simp only [hd1, hd2, ↓reduceIte])
        (by dsimp only [rejKpRegs]; rw [parseTriple_len_step]; simp only [hd1, hd2, ↓reduceIte, Nat.zero_add, bv64_add1_ofNat]; rfl)
        (hnext _ _ _ _)
  cases alt
  · simp only [Bool.false_eq_true, ↓reduceIte]; unfold rejKpRegs
    sym_chunk_steps to 0x158; sym_branch hbr1
    · exact close_rej_step_gen rfl rfl rfl (hS1 (rej_d1_lt_of_ule_true b21 b22 hbr1) _)
    · exact close_rej_step_gen rfl rfl rfl (hD2 (rej_d1_not_lt_of_ule_false b21 b22 hbr1) _)
  · simp only [↓reduceIte]; unfold rejKpRegs
    sym_chunk_steps to 0x2dc; sym_branch hbr1
    · exact close_rej_step_gen rfl rfl rfl (hD2 (rej_d1_not_lt_of_hi_true b21 b22 hbr1) _)
    · exact close_rej_step_gen rfl rfl rfl (hS1 (rej_d1_lt_of_hi_false b21 b22 hbr1) _)

private theorem step_rej_body_018_dec2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 : MachineRegs) {dq : Dfrac} {slotPtr chunkPtr : BitVec 64}
    {sampled : Nat} {rem x15 x16 x0 x17 x18 : BitVec 64} {pst : PState}
    {hws : List (BitVec 16)} {chunk24 : List (BitVec 8)}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hs : sampled < 256) (hhws : hws.length = 272) (hchunk : chunk24.length = 24)
    (hnext : ∀ (x0' x17' x18' : BitVec 64) (pst' : PState),
      let cs := parseRej12Chunk24 chunk24
      Reaches onExit (pl.atomAddr rejInnerDec2SegAtom.id + 0#64)
        (CodeAtomLoaded rejInnerDec2SegAtom pl ∗
          regsOwn (rejKpRegs rb0 (BitVec.ofNat 64 sampled) slotPtr (chunkPtr + 11#64)
            rem (slotPtr + BitVec.ofNat 64 (2 * sampled))
            (BitVec.ofNat 64 cs.length) x0' x17' x18' pst') ∗
          ptsTo chunkPtr dq chunk24 ∗
          ptsTo slotPtr .full (packHalfwordsLE (rejWriteCandidates hws sampled cs)) ∗ R) post) :
    Reaches onExit (pl.atomAddr rejInnerDec2SegAtom.id + 0x18#64)
      (CodeAtomLoaded rejInnerDec2SegAtom pl ∗
        regsOwn (rejKpRegs rb0 (BitVec.ofNat 64 sampled) slotPtr (chunkPtr + 11#64)
          rem x15 x16 x0 x17 x18 pst) ∗
        ptsTo chunkPtr dq chunk24 ∗
        ptsTo slotPtr .full (packHalfwordsLE hws) ∗ R) post := by
  have hdec := decompose_chunk24 hchunk
  generalize hb0 : chunk24.getD 0 0#8 = b0 at hdec; generalize hb1 : chunk24.getD 1 0#8 = b1 at hdec
  generalize hb2 : chunk24.getD 2 0#8 = b2 at hdec; generalize hb3 : chunk24.getD 3 0#8 = b3 at hdec
  generalize hb4 : chunk24.getD 4 0#8 = b4 at hdec; generalize hb5 : chunk24.getD 5 0#8 = b5 at hdec
  generalize hb6 : chunk24.getD 6 0#8 = b6 at hdec; generalize hb7 : chunk24.getD 7 0#8 = b7 at hdec
  generalize hb8 : chunk24.getD 8 0#8 = b8 at hdec; generalize hb9 : chunk24.getD 9 0#8 = b9 at hdec
  generalize hb10 : chunk24.getD 10 0#8 = b10 at hdec; generalize hb11 : chunk24.getD 11 0#8 = b11 at hdec
  generalize hb12 : chunk24.getD 12 0#8 = b12 at hdec; generalize hb13 : chunk24.getD 13 0#8 = b13 at hdec
  generalize hb14 : chunk24.getD 14 0#8 = b14 at hdec; generalize hb15 : chunk24.getD 15 0#8 = b15 at hdec
  generalize hb16 : chunk24.getD 16 0#8 = b16 at hdec; generalize hb17 : chunk24.getD 17 0#8 = b17 at hdec
  generalize hb18 : chunk24.getD 18 0#8 = b18 at hdec; generalize hb19 : chunk24.getD 19 0#8 = b19 at hdec
  generalize hb20 : chunk24.getD 20 0#8 = b20 at hdec; generalize hb21 : chunk24.getD 21 0#8 = b21 at hdec
  generalize hb22 : chunk24.getD 22 0#8 = b22 at hdec; generalize hb23 : chunk24.getD 23 0#8 = b23 at hdec
  subst hdec
  have hc0 := parseRej12Triple_length_le_2 b0 b1 b2; have hc1 := parseRej12Triple_length_le_2 b3 b4 b5
  have hc2 := parseRej12Triple_length_le_2 b6 b7 b8; have hc3 := parseRej12Triple_length_le_2 b9 b10 b11
  have hc4 := parseRej12Triple_length_le_2 b12 b13 b14; have hc5 := parseRej12Triple_length_le_2 b15 b16 b17
  have hc6 := parseRej12Triple_length_le_2 b18 b19 b20
  refine step_triple0_dec2 rb0 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 hs hhws (fun _ _ _ _ => ?_)
  refine step_triple1_dec2 rb0 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 hs hc0 (by simp [hhws]) (fun a1 _ _ _ _ => ?_)
  refine step_triple2_dec2 rb0 a1 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 hs (by omega) (by simp [hhws]) (fun a2 _ _ _ _ => ?_)
  refine step_triple3_dec2 rb0 a2 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 hs (by omega) (by simp [hhws]) (fun a3 _ _ _ _ => ?_)
  refine step_triple4_dec2 rb0 a3 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 hs (by omega) (by simp [hhws]) (fun a4 _ _ _ _ => ?_)
  refine step_triple5_dec2 rb0 a4 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 hs (by omega) (by simp [hhws]) (fun a5 _ _ _ _ => ?_)
  refine step_triple6_dec2 rb0 a5 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 hs (by omega) (by simp [hhws]) (fun a6 _ _ _ _ => ?_)
  refine step_triple7_dec2 rb0 a6 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 hs (by omega) (by simp [hhws]) (fun _ _ _ _ => ?_)
  dsimp only; rw [merge_8_triples_write, merge_8_triples_len]; exact hnext _ _ _ _

private theorem step_tail_004_dec2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 : MachineRegs) {dq : Dfrac} {slotPtr chunkPtr : BitVec 64}
    {s' rem : Nat} {x15 x16 x0 x17 x18 : BitVec 64} {pst : PState}
    {hws' : List (BitVec 16)} {chunk24 : List (BitVec 8)}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hrem : rem < 21)
    (hnext : ∀ (wbase' acc' x0' x17' x18' : BitVec 64) (pst' : PState),
      Reaches onExit
        (if rem = 0 then pl.atomAddr rejInnerDec2SegAtom.id - 0x2c#64 else pl.atomAddr rejInnerDec2SegAtom.id + 0x10#64)
        (CodeAtomLoaded rejInnerDec2SegAtom pl ∗
          regsOwn (rejKpRegs rb0 (BitVec.ofNat 64 s') slotPtr ((chunkPtr + 24#64) + 11#64)
            (BitVec.ofNat 64 rem) wbase' acc' x0' x17' x18' pst') ∗
          ptsTo chunkPtr dq chunk24 ∗
          ptsTo slotPtr .full (packHalfwordsLE hws') ∗ R) post) :
    Reaches onExit (pl.atomAddr rejInnerDec2SegAtom.id + 0x4#64)
      (CodeAtomLoaded rejInnerDec2SegAtom pl ∗
        regsOwn (rejKpRegs rb0 (BitVec.ofNat 64 s') slotPtr (chunkPtr + 11#64)
          (BitVec.ofNat 64 (rem + 1)) x15 x16 x0 x17 x18 pst) ∗
        ptsTo chunkPtr dq chunk24 ∗
        ptsTo slotPtr .full (packHalfwordsLE hws') ∗ R) post := by
  unfold rejKpRegs; sym_chunk_steps to 0xc; sym_branch hbr
  · have hrem0 : rem = 0 := by
      have hv := congrArg BitVec.toNat (eq_of_beq hbr); simp only [BitVec.toNat_ofNat] at hv; omega
    subst hrem0
    refine close_rej_step_gen (by simp only [↓reduceIte]) rfl
      (by dsimp only [rejKpRegs]; rw [bv64_sub1_succ 0, ptr_advance_24]) (hnext _ _ _ _ _ _)
  · have hrem_ne : rem ≠ 0 := fun h0 => by subst h0; exact ne_of_beq_false hbr rfl
    refine close_rej_step_gen (by simp only [hrem_ne, ↓reduceIte]) rfl
      (by dsimp only [rejKpRegs]; rw [bv64_sub1_succ, ptr_advance_24]) (hnext _ _ _ _ _ _)

private theorem step_rej_chunk_dec2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 : MachineRegs) {dq : Dfrac} {slotPtr chunkPtr : BitVec 64}
    {sampled rem : Nat} {x15 x16 x0 x17 x18 : BitVec 64} {pst : PState}
    {hws : List (BitVec 16)} {chunk24 : List (BitVec 8)}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hs_le : sampled ≤ 271) (hrem : rem < 21) (hhws : hws.length = 272) (hchunk : chunk24.length = 24)
    (hnext : ∀ (wbase' acc' x0' x17' x18' : BitVec 64) (pst' : PState),
      let res := rejChunkStepPure sampled hws chunk24
      Reaches onExit
        (if rem = 0 then pl.atomAddr rejInnerDec2SegAtom.id - 0x2c#64 else pl.atomAddr rejInnerDec2SegAtom.id + 0x10#64)
        (CodeAtomLoaded rejInnerDec2SegAtom pl ∗
          regsOwn (rejKpRegs rb0 (BitVec.ofNat 64 res.1) slotPtr ((chunkPtr + 24#64) + 11#64)
            (BitVec.ofNat 64 rem) wbase' acc' x0' x17' x18' pst') ∗
          ptsTo chunkPtr dq chunk24 ∗
          ptsTo slotPtr .full (packHalfwordsLE res.2) ∗ R) post) :
    Reaches onExit (pl.atomAddr rejInnerDec2SegAtom.id + 0x10#64)
      (CodeAtomLoaded rejInnerDec2SegAtom pl ∗
        regsOwn (rejKpRegs rb0 (BitVec.ofNat 64 sampled) slotPtr (chunkPtr + 11#64)
          (BitVec.ofNat 64 (rem + 1)) x15 x16 x0 x17 x18 pst) ∗
        ptsTo chunkPtr dq chunk24 ∗
        ptsTo slotPtr .full (packHalfwordsLE hws) ∗ R) post := by
  unfold rejKpRegs; sym_chunk_steps to 0x14; sym_branch hbr
  · have hge : ¬ (sampled < 256) := fun hlt => by
      have h1 : (256#64).toNat ≤ (BitVec.ofNat 64 sampled).toNat := BitVec.le_def.mp (of_decide_eq_true hbr)
      simp only [BitVec.toNat_ofNat] at h1; omega
    refine close_rej_step_gen rfl rfl rfl (step_tail_004_dec2 rb0 hrem (fun wb ac u0 u1 u2 pst' => ?_))
    simpa only [rejChunkStepPure, hge, ↓reduceIte] using hnext wb ac u0 u1 u2 pst'
  · have hs : sampled < 256 := by
      have h1 : (BitVec.ofNat 64 sampled).toNat < (256#64).toNat := BitVec.lt_def.mp (BitVec.not_le.mp (of_decide_eq_false hbr))
      simp only [BitVec.toNat_ofNat] at h1; omega
    refine close_rej_step_gen rfl rfl rfl (step_rej_body_018_dec2 rb0 hs hhws hchunk (fun _ _ _ _ => ?_))
    dsimp only; unfold rejKpRegs; sym_chunk_steps to 0x4
    have hadd_s : BitVec.ofNat 64 (parseRej12Chunk24 chunk24).length + BitVec.ofNat 64 sampled =
        BitVec.ofNat 64 (sampled + (parseRej12Chunk24 chunk24).length) := by
      rw [BitVec.add_comm, bv64_add_ofNat]
    refine close_rej_step_gen rfl rfl (by dsimp only [rejKpRegs]; rw [hadd_s])
      (step_tail_004_dec2 rb0 hrem (fun wb ac u0 u1 u2 pst' => ?_))
    simpa only [rejChunkStepPure, hs, ↓reduceIte] using hnext wb ac u0 u1 u2 pst'

/-- Multi-chunk `rej_uniform` loop on `rejInnerDec2SegAtom` (`subAtom 1001`). -/
theorem step_rej_chunks_dec2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 : MachineRegs) {dq : Dfrac} {slotPtr bufPtr : BitVec 64}
    (rem : Nat) {sampled : Nat} {x15 x16 x0 x17 x18 : BitVec 64} {pst : PState}
    {hws : List (BitVec 16)} {buf : List (BitVec 8)}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hs_le : sampled ≤ 271) (hrem : rem < 21) (hhws : hws.length = 272)
    (hbuf : 24 * (rem + 1) ≤ buf.length) (hbuf64 : buf.length ≤ 2 ^ 64)
    (hnext : ∀ (wbase' acc' x0' x17' x18' : BitVec 64) (pst' : PState),
      let res := rejChunksFoldPure buf (rem + 1) sampled hws
      Reaches onExit (pl.atomAddr rejInnerDec2SegAtom.id - 0x2c#64)
        (CodeAtomLoaded rejInnerDec2SegAtom pl ∗
          regsOwn (rejKpRegs rb0 (BitVec.ofNat 64 res.1) slotPtr
            ((bufPtr + BitVec.ofNat 64 (24 * (rem + 1))) + 11#64)
            0#64 wbase' acc' x0' x17' x18' pst') ∗
          ptsTo bufPtr dq buf ∗
          ptsTo slotPtr .full (packHalfwordsLE res.2) ∗ R) post) :
    Reaches onExit (pl.atomAddr rejInnerDec2SegAtom.id + 0x10#64)
      (CodeAtomLoaded rejInnerDec2SegAtom pl ∗
        regsOwn (rejKpRegs rb0 (BitVec.ofNat 64 sampled) slotPtr (bufPtr + 11#64)
          (BitVec.ofNat 64 (rem + 1)) x15 x16 x0 x17 x18 pst) ∗
        ptsTo bufPtr dq buf ∗
        ptsTo slotPtr .full (packHalfwordsLE hws) ∗ R) post :=
  step_rej_chunks_gen rejInnerDec2SegAtom (rejKpRegs rb0)
    (fun hs_le' hrem' hhws' hchk' hcont' => step_rej_chunk_dec2 rb0 hs_le' hrem' hhws' hchk' hcont')
    rem hs_le hrem hhws hbuf hbuf64 hnext

end LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej2
