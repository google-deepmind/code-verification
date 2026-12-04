/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkCommon -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkAux -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmEkSentCt1Aux -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers
import LibsignalBinary.Proofs.Spqr.StatesRecvArmSubAtom
import LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkSubAtoms2

/-!
# SPQR v1.6.0 `States::recv` `SendEk::EkSentCt1Received` Staging Helpers (`StatesRecvArmEkSentCt1PostAux`)

Shared 5-slice stack splitters and `0x0b14..0x0c44` staging block lemmas for
`StatesRecvArmEkSentCt1Post` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 16384

public section

namespace LibsignalBinary.Proofs.Spqr.StatesRecvArmEkSentCt1PostAux

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Entails MachineRegs
  ptsTo ptsToU64 regsOwn Reaches sepConj_mono_left)
open Carbon.Pure (leBytes128_append)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (statesRecvAtom)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (resultErrNicheWord)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers (
  leBytes128_append64_simp ptsTo_merge_off)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSubAtom (shiftAtomPl)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkSubAtoms2 (
  ekSentAd0SubAtom ekSentAd0SubAtom_ok
  ekSentB30aSubAtom ekSentB30aSubAtom_ok
  ekSentB30bSubAtom ekSentB30bSubAtom_ok
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkCommon (
  Words8 Words53 Words63
  Words8.toBytes_length Words53.toBytes_length Words63.toBytes_length
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkAux (
  reaches_subAtom_in w8BytesB w8BytesB_length
  w63_s0 w63_s1 w63_s2 w63_s3
  w63_s0_length w63_s1_length w63_s2_length w63_s3_length
  sp53_s1 sp53_s2
  sp53_s1_length sp53_s2_length
  ptsTo_words63_off
  extract_append64_lo extract_append64_hi
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmEkSentCt1Aux (
  ek3a0_s2 ek3a0_s2_length
)

attribute [local simp]
  Words8.toBytes_length Words53.toBytes_length Words63.toBytes_length
  w8BytesB_length w63_s0_length w63_s1_length w63_s2_length w63_s3_length
  sp53_s1_length sp53_s2_length ek3a0_s2_length

/-! ## 1. `cmn` Condition-Flag, `word128_off16`, & `0xbc0` 5-Slice Splitters -/

private theorem add_two_eq_zero (w : BitVec 64)
    (h : (w + 2#64 == 0#64) = true) : w = resultErrNicheWord := by
  rw [beq_iff_eq] at h
  have hsub := congrArg (· - 2#64) h
  simpa [BitVec.add_sub_cancel, resultErrNicheWord] using hsub

private theorem add_one_eq_zero (w : BitVec 64) (h : (w + 1#64 == 0#64) = true) :
    w = vecNoneNicheWord := by
  rw [beq_iff_eq] at h; have hsub := congrArg (· - 1#64) h
  simpa [BitVec.add_sub_cancel, vecNoneNicheWord] using hsub

private theorem add_one_eq_false (w : BitVec 64) (h : (w + 1#64 == 0#64) = false) :
    w ≠ vecNoneNicheWord := by intro hw; subst hw; revert h; decide

theorem word128_off16 (w0 w1 w2 w3 : BitVec 64) :
    word128OfBytesLE (leBytes64 w0 ++ (leBytes64 w1 ++ (leBytes64 w2 ++ leBytes64 w3))) 16 =
      w3 ++ w2 := by
  have h : leBytes64 w0 ++ (leBytes64 w1 ++ (leBytes64 w2 ++ leBytes64 w3)) =
      leBytes128 (w1 ++ w0) ++ (leBytes64 w2 ++ leBytes64 w3) := by
    rw [leBytes128_append64_simp, List.append_assoc]
  rw [h, Carbon.word128OfBytesLE_append_leBytes128_sixteen]
  exact Carbon.word128OfBytesLE_leBytes64_append_leBytes64 w2 w3

theorem word128_off16_rest (w0 w1 w2 w3 : BitVec 64) (rest : List (BitVec 8)) :
    word128OfBytesLE (leBytes64 w0 ++ (leBytes64 w1 ++ (leBytes64 w2 ++ (leBytes64 w3 ++ rest)))) 16 =
      w3 ++ w2 := by
  have h : leBytes64 w0 ++ (leBytes64 w1 ++ (leBytes64 w2 ++ (leBytes64 w3 ++ rest))) =
      leBytes128 (w1 ++ w0) ++ (leBytes128 (w3 ++ w2) ++ rest) := by
    rw [leBytes128_append64_simp, leBytes128_append64_simp]
    simp only [List.append_assoc]
  rw [h, Carbon.word128OfBytesLE_append_leBytes128_sixteen,
      Carbon.word128OfBytesLE_append_leBytes128_zero]

@[expose] def b30b_s1 (c : Words63) : List (BitVec 8) :=
  (w8BytesB c.b2 ++ w8BytesB c.b3) ++ leBytes64 c.b4.w0

@[expose] def b30b_s2 (c : Words63) : List (BitVec 8) :=
  ((leBytes64 c.b4.w1 ++ leBytes64 c.b4.w2) ++ (leBytes64 c.b4.w3 ++ leBytes64 c.b4.w4)) ++
  (((leBytes64 c.b4.w5 ++ leBytes64 c.b4.w6) ++ leBytes64 c.b4.w7) ++
   (((leBytes64 c.b5.w0 ++ leBytes64 c.b5.w1) ++ (leBytes64 c.b5.w2 ++ leBytes64 c.b5.w3)) ++
    leBytes64 c.b5.w4))

@[expose] def b30b_s3 (c : Words63) : List (BitVec 8) :=
  ((leBytes64 c.b5.w5 ++ leBytes64 c.b5.w6) ++ leBytes64 c.b5.w7) ++
  (w8BytesB c.b6 ++ leBytes64 c.w0)

@[simp] theorem b30b_s1_length (c : Words63) : (b30b_s1 c).length = 136 := by
  dsimp only [b30b_s1]; simp
@[simp] theorem b30b_s2_length (c : Words63) : (b30b_s2 c).length = 96 := by
  dsimp only [b30b_s2]; simp
@[simp] theorem b30b_s3_length (c : Words63) : (b30b_s3 c).length = 96 := by
  dsimp only [b30b_s3]; simp

private theorem ptsTo_b30b_split (spF : BitVec 64) (c : Words63) :
    ptsTo (spF + 928#64) .full c.toBytes =
      (ptsTo (spF + 928#64) .full (w63_s0 c) ∗
       ptsTo (spF + 1056#64) .full (b30b_s1 c) ∗
       ptsTo (spF + 1192#64) .full (b30b_s2 c) ∗
       ptsTo (spF + 1288#64) .full (b30b_s3 c) ∗
       ptsTo (spF + 1384#64) .full (ek3a0_s2 c)) := by
  have hb : c.toBytes = w63_s0 c ++ (b30b_s1 c ++ (b30b_s2 c ++ (b30b_s3 c ++ ek3a0_s2 c))) := by
    dsimp only [Words63.toBytes, Words8.toBytes, w63_s0, b30b_s1, b30b_s2, b30b_s3, ek3a0_s2, w8BytesB]
    simp only [List.append_assoc]
  rw [hb,
      ← ptsTo_merge_off spF 928 1056 (w63_s0 c) _ (by simp) (by simp),
      ← ptsTo_merge_off spF 1056 1192 (b30b_s1 c) _ (by simp) (by simp),
      ← ptsTo_merge_off spF 1192 1288 (b30b_s2 c) _ (by simp) (by simp),
      ← ptsTo_merge_off spF 1288 1384 (b30b_s3 c) (ek3a0_s2 c) (by simp) (by simp)]

private theorem b30a_to_b30b_slices (spF : BitVec 64) (c : Words63) :
    (ptsTo (spF + 928#64) .full (w63_s0 c) ∗
     ptsTo (spF + 1056#64) .full (w63_s1 c) ∗
     ptsTo (spF + 1184#64) .full (w63_s2 c) ∗
     ptsTo (spF + 1312#64) .full (w63_s3 c)) =
    (ptsTo (spF + 928#64) .full (w63_s0 c) ∗
     ptsTo (spF + 1056#64) .full (b30b_s1 c) ∗
     ptsTo (spF + 1192#64) .full (b30b_s2 c) ∗
     ptsTo (spF + 1288#64) .full (b30b_s3 c) ∗
     ptsTo (spF + 1384#64) .full (ek3a0_s2 c)) := by
  rw [← ptsTo_words63_off spF 928 1056 1184 1312 c rfl rfl rfl, ptsTo_b30b_split spF c]

private theorem reaches_resplit_b30b {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {Pall rest : SepProp} (spF : BitVec 64) (c : Words63)
    {s0 s1 s2 s3 : List (BitVec 8)} {post : BitVec 64 → SepProp}
    (hperm : Pall ⊢
      (ptsTo (spF + 928#64) .full s0 ∗
       ptsTo (spF + 1056#64) .full s1 ∗
       ptsTo (spF + 1184#64) .full s2 ∗
       ptsTo (spF + 1312#64) .full s3) ∗ rest := by sep_frame; try exact Entails.rfl)
    (h0 : s0 = w63_s0 c := by dsimp only [w63_s0, w8BytesB]; simp only [List.append_assoc])
    (h1 : s1 = w63_s1 c := by dsimp only [w63_s1, w8BytesB]; simp only [List.append_assoc])
    (h2 : s2 = w63_s2 c := by dsimp only [w63_s2, w8BytesB]; simp only [List.append_assoc])
    (h3 : s3 = w63_s3 c := by dsimp only [w63_s3, w8BytesB]; simp only [List.append_assoc])
    (hk : Reaches onExit pc
      ((ptsTo (spF + 928#64) .full (w63_s0 c) ∗
        ptsTo (spF + 1056#64) .full (b30b_s1 c) ∗
        ptsTo (spF + 1192#64) .full (b30b_s2 c) ∗
        ptsTo (spF + 1288#64) .full (b30b_s3 c) ∗
        ptsTo (spF + 1384#64) .full (ek3a0_s2 c)) ∗ rest) post) :
    Reaches onExit pc Pall post := by
  subst h0 h1 h2 h3
  exact Reaches.mono_pre (Entails.trans hperm (sepConj_mono_left _ (Entails.of_eq (b30a_to_b30b_slices spF c)))) hk

theorem reaches_refold_b30b {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {Pall rest : SepProp} (spF : BitVec 64) (c : Words63)
    {s0 s1 s2 s3 s4 : List (BitVec 8)} {post : BitVec 64 → SepProp}
    (hperm : Pall ⊢
      (ptsTo (spF + 928#64) .full s0 ∗
       ptsTo (spF + 1056#64) .full s1 ∗
       ptsTo (spF + 1192#64) .full s2 ∗
       ptsTo (spF + 1288#64) .full s3 ∗
       ptsTo (spF + 1384#64) .full s4) ∗ rest := by sep_frame; try exact Entails.rfl)
    (h0 : s0 = w63_s0 c := by dsimp only [w63_s0, w8BytesB]; try simp only [List.append_assoc])
    (h1 : s1 = b30b_s1 c := by dsimp only [b30b_s1, w8BytesB]; try simp only [List.append_assoc])
    (h2 : s2 = b30b_s2 c := by dsimp only [b30b_s2, w8BytesB]; try simp only [List.append_assoc])
    (h3 : s3 = b30b_s3 c := by dsimp only [b30b_s3, w8BytesB]; try simp only [List.append_assoc])
    (h4 : s4 = ek3a0_s2 c := by dsimp only [ek3a0_s2]; try simp only [List.append_assoc])
    (hk : Reaches onExit pc (ptsTo (spF + 928#64) .full c.toBytes ∗ rest) post) :
    Reaches onExit pc Pall post := by
  subst h0 h1 h2 h3 h4
  exact Reaches.mono_pre (Entails.trans hperm (sepConj_mono_left _ (Entails.of_eq (ptsTo_b30b_split spF c).symm))) hk

/-! ## 2. Factored Shared Staging Blocks (`0x0b14..0x0bc0` and `0x0bc0..0x0c44`) -/

@[expose] def sp320B30a (c : Words53) (d : Words63) : List (BitVec 8) :=
  (leBytes64 c.b4.w7 ++ w8BytesB c.b5) ++
  (((leBytes64 c.w0 ++ leBytes64 c.w1) ++ leBytes64 c.w2) ++
   (leBytes64 d.b0.w4 ++ leBytes64 d.b0.w5))

@[expose] def sp160B30b (d : Words63) : List (BitVec 8) :=
  (((leBytes64 d.b2.w6 ++ leBytes64 d.b2.w7) ++ (leBytes64 d.b2.w4 ++ leBytes64 d.b2.w5)) ++
   ((leBytes64 d.b2.w2 ++ leBytes64 d.b2.w3) ++ (leBytes64 d.b2.w0 ++ leBytes64 d.b2.w1))) ++
  ((((leBytes64 d.b1.w5 ++ leBytes64 d.b1.w6) ++ (leBytes64 d.b1.w2 ++ leBytes64 d.b1.w3)) ++
    ((leBytes64 d.b0.w7 ++ leBytes64 d.b1.w0) ++ (leBytes64 d.b2.w7 ++ leBytes64 d.b3.w0))) ++
   ((leBytes64 d.b4.w5 ++ leBytes64 d.b4.w6) ++ (leBytes64 d.b4.w7 ++ leBytes64 d.b5.w0)))

@[expose] def sp320B30b (d : Words63) : List (BitVec 8) :=
  (((leBytes64 d.b4.w1 ++ leBytes64 d.b4.w2) ++ (leBytes64 d.b4.w3 ++ leBytes64 d.b4.w4)) ++
   ((leBytes64 d.b3.w7 ++ leBytes64 d.b4.w0) ++ (leBytes64 d.b3.w5 ++ leBytes64 d.b3.w6))) ++
  (((leBytes64 d.b3.w3 ++ leBytes64 d.b3.w4) ++ (leBytes64 d.b3.w1 ++ leBytes64 d.b3.w2)) ++
   (leBytes64 d.b0.w4 ++ leBytes64 d.b0.w5))

@[simp] theorem sp320B30a_length (c : Words53) (d : Words63) :
    (sp320B30a c d).length = 112 := by dsimp only [sp320B30a]; simp

@[simp] theorem sp160B30b_length (d : Words63) :
    (sp160B30b d).length = 160 := by dsimp only [sp160B30b]; simp

@[simp] theorem sp320B30b_length (d : Words63) :
    (sp320B30b d).length = 112 := by dsimp only [sp320B30b]; simp

@[expose] def regsB30a (r : MachineRegs) (spF outPtr : BitVec 64) (d : Words63) : MachineRegs :=
  { r with
    sp := spF, x8 := d.b0.w0, x9 := d.b0.w6, x10 := d.b1.w1, x11 := d.b1.w4,
    x12 := d.b1.w7, x13 := d.w1, x14 := d.b0.w3, x15 := d.b0.w1, x16 := d.b0.w7,
    x17 := d.b0.w4, x18 := d.b1.w5, x19 := outPtr, x20 := spF + 1192#64,
    x22 := d.w2, x25 := spF + 928#64, x26 := d.b2.w0,
    pstate := Carbon.addPState d.b0.w0 1#64,
    simd := { r.simd with
      v0 := d.b0.w5 ++ d.b0.w4, v1 := d.b1.w0 ++ d.b0.w7, v2 := d.b3.w2 ++ d.b3.w1,
      v9 := d.b0.w6 ++ d.b0.w5, v11 := d.b1.w4 ++ d.b1.w3, v12 := d.b1.w7 ++ d.b1.w6,
      v13 := d.b2.w2 ++ d.b2.w1, v14 := d.b2.w4 ++ d.b2.w3, v15 := d.b2.w6 ++ d.b2.w5,
      v16 := d.b4.w3 ++ d.b4.w2, v17 := d.b4.w7 ++ d.b4.w6, v18 := d.b5.w3 ++ d.b5.w2,
      v19 := d.b5.w7 ++ d.b5.w6, v20 := d.b3.w1 ++ d.b3.w0, v21 := d.b3.w3 ++ d.b3.w2,
      v22 := d.b3.w5 ++ d.b3.w4, v23 := d.b3.w7 ++ d.b3.w6, v26 := d.b4.w1 ++ d.b4.w0,
      v27 := d.b4.w5 ++ d.b4.w4, v28 := d.b5.w1 ++ d.b5.w0, v29 := d.b5.w5 ++ d.b5.w4 } }

@[expose] def regsB30b (r : MachineRegs) (spF outPtr : BitVec 64) (d : Words63) : MachineRegs :=
  let r1 := regsB30a r spF outPtr d
  { r1 with
    x20 := d.w3,
    simd := { r1.simd with
      v0 := d.w0 ++ d.b6.w7, v1 := d.b5.w4 ++ d.b5.w3, v2 := d.b5.w2 ++ d.b5.w1,
      v3 := d.b6.w4 ++ d.b6.w3, v4 := d.b6.w0 ++ d.b5.w7, v5 := d.b5.w6 ++ d.b5.w5,
      v6 := d.b6.w2 ++ d.b6.w1, v7 := d.b6.w6 ++ d.b6.w5, v8 := d.w5 ++ d.w4,
      v10 := d.b1.w1 ++ d.b1.w0, v24 := d.b6.w3 ++ d.b6.w2, v25 := d.b6.w7 ++ d.b6.w6,
      v30 := d.b6.w1 ++ d.b6.w0, v31 := d.b6.w5 ++ d.b6.w4 } }

theorem ekSent_b14_to_bc0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx Pall rest : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (r : MachineRegs) (spF outPtr : BitVec 64) (d : Words63) (sp53 : Words53)
    (w1b8 w1c0 w1c8 : BitVec 64)
    (hperm : Pall ⊢
      (ctx ∗ regsOwn { r with sp := spF, x19 := outPtr, x20 := spF + 1192#64, x25 := spF + 928#64 } ∗
       ptsTo (spF + 320#64) .full (sp53_s2 sp53) ∗
       ptsToU64 (spF + 440#64) .full w1b8 ∗
       ptsToU64 (spF + 448#64) .full w1c0 ∗
       ptsToU64 (spF + 456#64) .full w1c8 ∗
       ptsTo (spF + 928#64) .full (w63_s0 d) ∗
       ptsTo (spF + 1056#64) .full (w63_s1 d) ∗
       ptsTo (spF + 1184#64) .full (w63_s2 d) ∗
       ptsTo (spF + 1312#64) .full (w63_s3 d)) ∗ rest := by sep_frame; try exact Entails.rfl)
    (hspF16 : spF.toNat % 16 = 0)
    (hd_n2 : d.b0.w0 ≠ resultErrNicheWord)
    (hcode : ctx ⊢ CodeAtomLoaded statesRecvAtom pl)
    (hk : Reaches onExit (pl.atomAddr statesRecvAtom.id + 0xbc0#64)
      ((ctx ∗ regsOwn (regsB30a r spF outPtr d) ∗
        ptsTo (spF + 320#64) .full (sp320B30a sp53 d) ∗
        ptsToU64 (spF + 440#64) .full d.b1.w2 ∗
        ptsToU64 (spF + 448#64) .full d.w0 ∗
        ptsToU64 (spF + 456#64) .full d.b0.w2 ∗
        ptsTo (spF + 928#64) .full (w63_s0 d) ∗
        ptsTo (spF + 1056#64) .full (b30b_s1 d) ∗
        ptsTo (spF + 1192#64) .full (b30b_s2 d) ∗
        ptsTo (spF + 1288#64) .full (b30b_s3 d) ∗
        ptsTo (spF + 1384#64) .full (ek3a0_s2 d)) ∗ rest) post) :
    Reaches onExit (pl.atomAddr statesRecvAtom.id + 0xb14#64) Pall post := by
  refine Reaches.mono_pre hperm ?_
  refine reaches_subAtom_in statesRecvAtom ekSentAd0SubAtom 0xad0 0x44 hcode rfl
    ekSentAd0SubAtom_ok fun _ _ _ => ?_
  dsimp only [w63_s0, w8BytesB]
  simp only [List.append_assoc]
  sym_block 6
  sym_branch hbr1
  · exact False.elim (hd_n2 (add_two_eq_zero d.b0.w0 hbr1))
  · have hpc_b30 : (shiftAtomPl pl statesRecvAtom.id ekSentAd0SubAtom.id 0xad0).atomAddr
        ekSentAd0SubAtom.id + 0x60#64 = pl.atomAddr statesRecvAtom.id + 0xb30#64 := by
      rw [StatesRecvArmSubAtom.shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
    rw [hpc_b30]
    refine reaches_subAtom_in statesRecvAtom ekSentB30aSubAtom 0xb30 0 hcode rfl
      ekSentB30aSubAtom_ok fun _ _ _ => ?_
    dsimp only [w63_s1, w63_s2, w63_s3, sp53_s2, w8BytesB]
    simp only [List.append_assoc]
    sym_block 18
    sym_block 18
    have hpc_bc0 : (shiftAtomPl pl statesRecvAtom.id ekSentB30aSubAtom.id 0xb30).atomAddr
        ekSentB30aSubAtom.id + 0x90#64 = pl.atomAddr statesRecvAtom.id + 0xbc0#64 := by
      rw [StatesRecvArmSubAtom.shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
    rw [hpc_bc0]
    refine reaches_resplit_b30b spF d (hk := ?_)
    refine Reaches.mono_pre ?_ hk
    dsimp only [regsB30a, sp320B30a, w8BytesB]
    set_option linter.unusedSimpArgs false in
    simp only [word128_off16, word128_off16_rest, extract_append64_lo, extract_append64_hi,
      leBytes128_append, leBytes128_append64_simp, List.append_assoc]
    sep_cancel

set_option maxHeartbeats 800000 in
theorem ekSent_bc0_to_c44 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx Pall rest : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (r : MachineRegs) (spF outPtr : BitVec 64) (d : Words63) (sp53 : Words53)
    (w1b0 a80_0 a80_1 : BitVec 64)
    (hperm : Pall ⊢
      (ctx ∗ regsOwn (regsB30a r spF outPtr d) ∗
       ptsTo (spF + 160#64) .full (sp53_s1 sp53) ∗
       ptsTo (spF + 320#64) .full (sp320B30a sp53 d) ∗
       ptsToU64 (spF + 432#64) .full w1b0 ∗
       ptsTo (spF + 928#64) .full (w63_s0 d) ∗
       ptsTo (spF + 1056#64) .full (b30b_s1 d) ∗
       ptsTo (spF + 1192#64) .full (b30b_s2 d) ∗
       ptsTo (spF + 1288#64) .full (b30b_s3 d) ∗
       ptsTo (spF + 1384#64) .full (ek3a0_s2 d) ∗
       ptsTo (spF + 2688#64) .full (leBytes64 a80_0 ++ leBytes64 a80_1)) ∗ rest := by
        sep_frame; try exact Entails.rfl)
    (hspF16 : spF.toNat % 16 = 0)
    (hcode : ctx ⊢ CodeAtomLoaded statesRecvAtom pl)
    (hk_done : d.b0.w0 = vecNoneNicheWord →
      Reaches onExit (pl.atomAddr statesRecvAtom.id + 0x2a28#64)
        ((ctx ∗ regsOwn (regsB30b r spF outPtr d) ∗
          ptsTo (spF + 160#64) .full (sp160B30b d) ∗ ptsTo (spF + 320#64) .full (sp320B30b d) ∗
          ptsToU64 (spF + 432#64) .full d.w1 ∗
          ptsTo (spF + 928#64) .full (w63_s0 d) ∗ ptsTo (spF + 1056#64) .full (b30b_s1 d) ∗
          ptsTo (spF + 1192#64) .full (b30b_s2 d) ∗ ptsTo (spF + 1288#64) .full (b30b_s3 d) ∗
          ptsTo (spF + 1384#64) .full (ek3a0_s2 d) ∗
          ptsTo (spF + 2688#64) .full (leBytes64 d.w4 ++ leBytes64 d.w5)) ∗ rest) post)
    (hk_still : d.b0.w0 ≠ vecNoneNicheWord →
      Reaches onExit (pl.atomAddr statesRecvAtom.id + 0xc48#64)
        ((ctx ∗ regsOwn (regsB30b r spF outPtr d) ∗
          ptsTo (spF + 160#64) .full (sp160B30b d) ∗ ptsTo (spF + 320#64) .full (sp320B30b d) ∗
          ptsToU64 (spF + 432#64) .full d.w1 ∗
          ptsTo (spF + 928#64) .full (w63_s0 d) ∗ ptsTo (spF + 1056#64) .full (b30b_s1 d) ∗
          ptsTo (spF + 1192#64) .full (b30b_s2 d) ∗ ptsTo (spF + 1288#64) .full (b30b_s3 d) ∗
          ptsTo (spF + 1384#64) .full (ek3a0_s2 d) ∗
          ptsTo (spF + 2688#64) .full (leBytes64 d.w4 ++ leBytes64 d.w5)) ∗ rest) post) :
    Reaches onExit (pl.atomAddr statesRecvAtom.id + 0xbc0#64) Pall post := by
  refine Reaches.mono_pre hperm ?_
  refine reaches_subAtom_in statesRecvAtom ekSentB30bSubAtom 0xbc0 0 hcode rfl
    ekSentB30bSubAtom_ok fun _ _ _ => ?_
  dsimp only [regsB30a, w63_s0, b30b_s1, b30b_s2, b30b_s3, ek3a0_s2, sp53_s1, sp320B30a, w8BytesB]
  simp only [List.append_assoc]
  sym_block 17
  sym_block 16
  sym_branch hbr2
  · have hpc_2a28 : (shiftAtomPl pl statesRecvAtom.id ekSentB30bSubAtom.id 0xbc0).atomAddr
        ekSentB30bSubAtom.id + 0x1e68#64 = pl.atomAddr statesRecvAtom.id + 0x2a28#64 := by
      rw [StatesRecvArmSubAtom.shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
    rw [hpc_2a28]
    refine Reaches.mono_pre ?_ (hk_done (add_one_eq_zero d.b0.w0 hbr2))
    dsimp only [regsB30b, regsB30a, sp160B30b, sp320B30b, w63_s0, b30b_s1, b30b_s2, b30b_s3, ek3a0_s2, w8BytesB]
    set_option linter.unusedSimpArgs false in
    simp only [word128_off16, word128_off16_rest, extract_append64_lo, extract_append64_hi,
      leBytes128_append, leBytes128_append64_simp, List.append_assoc]
    sep_cancel
  · have hpc_c48 : (shiftAtomPl pl statesRecvAtom.id ekSentB30bSubAtom.id 0xbc0).atomAddr
        ekSentB30bSubAtom.id + 0x88#64 = pl.atomAddr statesRecvAtom.id + 0xc48#64 := by
      rw [StatesRecvArmSubAtom.shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
    rw [hpc_c48]
    refine Reaches.mono_pre ?_ (hk_still (add_one_eq_false d.b0.w0 hbr2))
    dsimp only [regsB30b, regsB30a, sp160B30b, sp320B30b, w63_s0, b30b_s1, b30b_s2, b30b_s3, ek3a0_s2, w8BytesB]
    set_option linter.unusedSimpArgs false in
    simp only [word128_off16, word128_off16_rest, extract_append64_lo, extract_append64_hi,
      leBytes128_append, leBytes128_append64_simp, List.append_assoc]
    sep_cancel

theorem reaches_focus_active {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {Pall bg : SepProp} (active : SepProp) {post : BitVec 64 → SepProp}
    (hperm : Pall ⊢ active ∗ bg)
    (hk : ∀ restBg : SepProp, restBg = bg → Reaches onExit pc (active ∗ restBg) post) :
    Reaches onExit pc Pall post :=
  Reaches.mono_pre hperm (hk bg rfl)

end LibsignalBinary.Proofs.Spqr.StatesRecvArmEkSentCt1PostAux
