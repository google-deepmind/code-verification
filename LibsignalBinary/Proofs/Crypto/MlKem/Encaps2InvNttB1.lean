/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2SimdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Prologue -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2InvNttPure -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Simd
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Step
public meta import Lean
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2SimdBase
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Step

/-!
# Phase `P8` Part 1 (`+0x1078 .. +0x1aa0`) of `mlkem768::incremental::encapsulate2` (`LibsignalBinary.Proofs.Crypto.MlKem.Encaps2InvNttB1`)

Steps the first 650 straight-line NEON butterfly instructions (`segP8a` `+0x1078..+0x1750` and
`segP8b` `+0x1750..+0x1aa0`) of the 5-stage `InvNtt` block (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxRecDepth 262144

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Encaps2InvNttB1

open Arm64 (leBytes128)
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp MachineRegs Reaches ptsTo ptsToUninit regsOwn)
open Carbon.ObjLink (LinkPlacement CodeAtom CodeAtomLoaded)
open CryptoGames.MLKEM (Poly16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdAdd8h simdSub8h simdMul8h simdSqdmulh8h simdSshr8h
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt (simdBarrett8h_eq_mla)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2SimdBase (
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Prologue (
  encaps2Atom encaps2_bytes_len bind_regs2
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2InvNttPure (
  mont_k10 mont_k11 mont_k12 mont_k13 mont_k14 mont_k15 mont_k16 mont_k17 mont_k18 mont_k19 mont_k20 mont_k21 mont_k22 mont_k23 mont_k24 mont_k25 mont_k26 mont_k27 mont_k28 mont_k29 mont_k30 mont_k31 mont_k7 mont_k9 st0 st1 st1_0 st1_1 st1_10 st1_11 st1_12 st1_13 st1_14 st1_15 st1_16 st1_17 st1_18 st1_19 st1_2 st1_20 st1_21 st1_22 st1_23 st1_24 st1_25 st1_26 st1_27 st1_28 st1_29 st1_3 st1_30 st1_31 st1_4 st1_5 st1_6 st1_7 st1_8 st1_9 st2 st2_0_c st2_10 st2_11 st2_12_c st2_13_c st2_14 st2_15 st2_16_c st2_17_c st2_18 st2_19 st2_1_c st2_2 st2_20_c st2_21_c st2_22 st2_23 st2_24_c st2_25_c st2_26 st2_27 st2_28_c st2_3 st2_4_c st2_5_c st2_6 st2_7 st2_8_c st2_9_c st3 st3_0_c st3_1_c st3_2_c st3_3_c st3_4 st3_5 st3_6 st3_7 st3_8_c st3_9_c
)

/-! ## 1. Sub-Atoms `segP8a` (`+0x1078..+0x1750`) & `segP8b` (`+0x1750..+0x1aa0`) -/

attribute [local irreducible] LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith.zetaTableAt

@[expose] def segP8a : CodeAtom := subAtom 12 (slice_sub_atom% encaps2Atom 0x1078 0x06d8)
@[expose] def segP8b : CodeAtom := subAtom 13 (slice_sub_atom% encaps2Atom 0x1750 0x0350)
set_option maxRecDepth 8192 in
theorem segP8a_len : segP8a.bytes.length = 0x06d8 := rfl
theorem segP8a_norel : segP8a.relocs = [] := rfl
theorem segP8a_al : Nat.max segP8a.align 4 % 4 = 0 := rfl
set_option maxRecDepth 4096 in
theorem segP8b_len : segP8b.bytes.length = 0x0350 := rfl
theorem segP8b_norel : segP8b.relocs = [] := rfl
theorem segP8b_al : Nat.max segP8b.align 4 % 4 = 0 := rfl
set_option maxRecDepth 65536 in
theorem subslice_p8a (pl : LinkPlacement) :
    CodeAtomLoaded encaps2Atom pl ⊢
      CodeAtomLoaded segP8a (shiftPl pl (pl.atomAddr encaps2Atom.id + 0x1078#64)) :=
  codeAtomLoaded_subslice_noRelocs (start := 0x1078) (len := 0x06d8) rfl (hbnd := by rw [encaps2_bytes_len]; decide)
set_option maxRecDepth 65536 in
theorem subslice_p8b (pl : LinkPlacement) :
    CodeAtomLoaded encaps2Atom pl ⊢
      CodeAtomLoaded segP8b (shiftPl pl (pl.atomAddr encaps2Atom.id + 0x1750#64)) :=
  codeAtomLoaded_subslice_noRelocs (start := 0x1750) (len := 0x0350) rfl (hbnd := by rw [encaps2_bytes_len]; decide)

dsimproc dup8x16_trunc64 (dup8x16 _) := fun e => do
  let e := e.cleanupAnnotations
  if !e.isAppOfArity ``dup8x16 1 then return .continue
  let arg0 := (e.getArg! 0).cleanupAnnotations
  if arg0.isAppOfArity ``BitVec.ofNat 2 then
    if let some n := (arg0.getArg! 1).cleanupAnnotations.rawNatLit? then
      if n < 65536 then return .continue
  let arg ← Lean.Meta.zetaReduce arg0
  if arg.hasFVar || arg.hasExprMVar then return .continue
  let toNatE := Lean.mkApp2 (Lean.mkConst ``BitVec.toNat) (Lean.mkNatLit 16) arg
  let cr ← Lean.Meta.whnfD toNatE
  let some v := cr.rawNatLit? | return .continue
  let lit16 := Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit 16) (Lean.mkNatLit (v % 65536))
  return .done (Lean.mkApp (Lean.mkConst ``dup8x16) lit16)

theorem hr32 (a b : BitVec 128) :
    Carbon.Pure.readSlice (leBytes128 a ++ leBytes128 b) 0 32 = leBytes128 a ++ leBytes128 b := by
  unfold Carbon.Pure.readSlice; rw [List.drop_zero]; exact List.take_of_length_le (by simp)

/-! ## 2. Stepping `segP8a` (`p8a1`, `p8a2`) & `segP8b` (`p8b1`, `p8b2`) -/

set_option maxHeartbeats 400000 in
set_option maxRecDepth 262144 in
theorem step_p8a1 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {p : Poly16}
    {rb : MachineRegs} {sp : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = sp) (hsp_al : sp.toNat % 16 = 0)
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = sp →
      rb1.x19 = rb.x19 →
      rb1.x24 = rb.x24 ∧ rb1.x25 = rb.x25 ∧ rb1.x26 = rb.x26 ∧ rb1.x27 = rb.x27 →
      rb1.x8 = 20159#64 →
      rb1.simd.v0 = simdSqdmulh8h (simdSub8h (st0 p 31) (st0 p 30)) (dup8x16 573#16) →
      rb1.simd.v2 = st1 p 15 →
      rb1.simd.v3 = simdAdd8h (st1 p 2) (st1 p 0) →
      rb1.simd.v4 = st1 p 1 →
      rb1.simd.v5 = st1 p 16 →
      rb1.simd.v9 = simdSqdmulh8h (simdSub8h (st0 p 29) (st0 p 28)) (dup8x16 64211#16) →
      rb1.simd.v10 = simdSqdmulh8h (simdMul8h (simdSub8h (st0 p 29) (st0 p 28)) (dup8x16 17363#16)) (dup8x16 3329#16) →
      rb1.simd.v11 = simdSqdmulh8h (simdMul8h (simdSub8h (st0 p 31) (st0 p 30)) (dup8x16 59709#16)) (dup8x16 3329#16) →
      rb1.simd.v12 = st1 p 0 →
      rb1.simd.v13 = st1 p 3 →
      rb1.simd.v14 = st1 p 2 →
      rb1.simd.v16 = dup8x16 3329#16 →
      rb1.simd.v17 = st1 p 17 →
      rb1.simd.v18 = st1 p 21 →
      rb1.simd.v19 = st1 p 12 →
      rb1.simd.v20 = st1 p 24 →
      rb1.simd.v21 = st1 p 18 →
      rb1.simd.v22 = st1 p 20 →
      rb1.simd.v23 = st1 p 23 →
      rb1.simd.v24 = st1 p 22 →
      rb1.simd.v25 = st1 p 19 →
      rb1.simd.v26 = st1 p 25 →
      rb1.simd.v28 = st0 p 29 →
      rb1.simd.v29 = st0 p 28 →
      rb1.simd.v30 = st0 p 31 →
      rb1.simd.v31 = st0 p 30 →
      Reaches onExit (pl.atomAddr segP8a.id + 0x03b8#64)
        (CodeAtomLoaded segP8a pl ∗
          regsOwn rb1 ∗
          ptsTo (sp + 0x70#64) .full (leBytes128 (st1 p 27) ++ leBytes128 (st1 p 26)) ∗
          ptsTo (sp + 0x90#64) .full (leBytes128 (st1 p 13)) ∗
          ptsTo (sp + 0xa0#64) .full (leBytes128 (st1 p 10)) ∗
          ptsTo (sp + 0xc0#64) .full (leBytes128 (st1 p 14)) ∗
          ptsTo (sp + 0xb70#64) .full (leBytes128 (st1 p 0)) ∗
          ptsTo (sp + 0xb80#64) .full (leBytes128 (st1 p 1)) ∗
          ptsTo (sp + 0xb90#64) .full (leBytes128 (st1 p 2)) ∗
          ptsTo (sp + 0xba0#64) .full (leBytes128 (st1 p 3)) ∗
          ptsTo (sp + 0xbb0#64) .full (leBytes128 (st1 p 4)) ∗
          ptsTo (sp + 0xbc0#64) .full (leBytes128 (st1 p 5)) ∗
          ptsTo (sp + 0xbd0#64) .full (leBytes128 (st1 p 6)) ∗
          ptsTo (sp + 0xbe0#64) .full (leBytes128 (st1 p 7)) ∗
          ptsTo (sp + 0xbf0#64) .full (leBytes128 (st1 p 8)) ∗
          ptsTo (sp + 0xc00#64) .full (leBytes128 (st1 p 9)) ∗
          ptsTo (sp + 0xc10#64) .full (leBytes128 (st0 p 10)) ∗
          ptsTo (sp + 0xc20#64) .full (leBytes128 (st1 p 11)) ∗
          ptsTo (sp + 0xc30#64) .full (leBytes128 (st0 p 12)) ∗
          ptsTo (sp + 0xc40#64) .full (leBytes128 (st0 p 13)) ∗
          ptsTo (sp + 0xc50#64) .full (leBytes128 (st0 p 14)) ∗
          ptsTo (sp + 0xc60#64) .full (leBytes128 (st0 p 15)) ∗
          ptsTo (sp + 0xc70#64) .full (leBytes128 (st0 p 16)) ∗
          ptsTo (sp + 0xc80#64) .full (leBytes128 (st0 p 17)) ∗
          ptsTo (sp + 0xc90#64) .full (leBytes128 (st0 p 18)) ∗
          ptsTo (sp + 0xca0#64) .full (leBytes128 (st0 p 19)) ∗
          ptsTo (sp + 0xcb0#64) .full (leBytes128 (st0 p 20)) ∗
          ptsTo (sp + 0xcc0#64) .full (leBytes128 (st0 p 21)) ∗
          ptsTo (sp + 0xcd0#64) .full (leBytes128 (st0 p 22)) ∗
          ptsTo (sp + 0xce0#64) .full (leBytes128 (st0 p 23)) ∗
          ptsTo (sp + 0xcf0#64) .full (leBytes128 (st0 p 24)) ∗
          ptsTo (sp + 0xd00#64) .full (leBytes128 (st0 p 25)) ∗
          ptsTo (sp + 0xd10#64) .full (leBytes128 (st0 p 26)) ∗
          ptsTo (sp + 0xd20#64) .full (leBytes128 (st0 p 27)) ∗
          ptsTo (sp + 0xd30#64) .full (leBytes128 (st0 p 28)) ∗
          ptsTo (sp + 0xd40#64) .full (leBytes128 (st0 p 29)) ∗
          ptsTo (sp + 0xd50#64) .full (leBytes128 (st0 p 30)) ∗
          ptsTo (sp + 0xd60#64) .full (leBytes128 (st0 p 31)) ∗
          R) post) :
    Reaches onExit (pl.atomAddr segP8a.id + 0x0000#64)
      (CodeAtomLoaded segP8a pl ∗
        regsOwn rb ∗
        ptsToUninit (sp + 0x70#64) 32 ∗
        ptsToUninit (sp + 0x90#64) 16 ∗
        ptsToUninit (sp + 0xa0#64) 16 ∗
        ptsToUninit (sp + 0xc0#64) 16 ∗
        ptsTo (sp + 0xb70#64) .full (leBytes128 (st0 p 0)) ∗
        ptsTo (sp + 0xb80#64) .full (leBytes128 (st0 p 1)) ∗
        ptsTo (sp + 0xb90#64) .full (leBytes128 (st0 p 2)) ∗
        ptsTo (sp + 0xba0#64) .full (leBytes128 (st0 p 3)) ∗
        ptsTo (sp + 0xbb0#64) .full (leBytes128 (st0 p 4)) ∗
        ptsTo (sp + 0xbc0#64) .full (leBytes128 (st0 p 5)) ∗
        ptsTo (sp + 0xbd0#64) .full (leBytes128 (st0 p 6)) ∗
        ptsTo (sp + 0xbe0#64) .full (leBytes128 (st0 p 7)) ∗
        ptsTo (sp + 0xbf0#64) .full (leBytes128 (st0 p 8)) ∗
        ptsTo (sp + 0xc00#64) .full (leBytes128 (st0 p 9)) ∗
        ptsTo (sp + 0xc10#64) .full (leBytes128 (st0 p 10)) ∗
        ptsTo (sp + 0xc20#64) .full (leBytes128 (st0 p 11)) ∗
        ptsTo (sp + 0xc30#64) .full (leBytes128 (st0 p 12)) ∗
        ptsTo (sp + 0xc40#64) .full (leBytes128 (st0 p 13)) ∗
        ptsTo (sp + 0xc50#64) .full (leBytes128 (st0 p 14)) ∗
        ptsTo (sp + 0xc60#64) .full (leBytes128 (st0 p 15)) ∗
        ptsTo (sp + 0xc70#64) .full (leBytes128 (st0 p 16)) ∗
        ptsTo (sp + 0xc80#64) .full (leBytes128 (st0 p 17)) ∗
        ptsTo (sp + 0xc90#64) .full (leBytes128 (st0 p 18)) ∗
        ptsTo (sp + 0xca0#64) .full (leBytes128 (st0 p 19)) ∗
        ptsTo (sp + 0xcb0#64) .full (leBytes128 (st0 p 20)) ∗
        ptsTo (sp + 0xcc0#64) .full (leBytes128 (st0 p 21)) ∗
        ptsTo (sp + 0xcd0#64) .full (leBytes128 (st0 p 22)) ∗
        ptsTo (sp + 0xce0#64) .full (leBytes128 (st0 p 23)) ∗
        ptsTo (sp + 0xcf0#64) .full (leBytes128 (st0 p 24)) ∗
        ptsTo (sp + 0xd00#64) .full (leBytes128 (st0 p 25)) ∗
        ptsTo (sp + 0xd10#64) .full (leBytes128 (st0 p 26)) ∗
        ptsTo (sp + 0xd20#64) .full (leBytes128 (st0 p 27)) ∗
        ptsTo (sp + 0xd30#64) .full (leBytes128 (st0 p 28)) ∗
        ptsTo (sp + 0xd40#64) .full (leBytes128 (st0 p 29)) ∗
        ptsTo (sp + 0xd50#64) .full (leBytes128 (st0 p 30)) ∗
        ptsTo (sp + 0xd60#64) .full (leBytes128 (st0 p 31)) ∗
        R) post := by
  subst hsp
  sym_encaps2_seg segP8a segP8a_len segP8a_norel segP8a_al to 0x03b8
  apply bind_regs2; intro rb1 hrb1
  refine Reaches.mono_pre ?_
    (hcont rb1
      (by subst hrb1; rfl)
      (by subst hrb1; rfl)
      (by subst hrb1; exact ⟨rfl, rfl, rfl, rfl⟩)
      (by subst hrb1; rfl)
      (by subst hrb1; simp +zetaDelta only [dup8x16_trunc64])
      (by subst hrb1; simp +zetaDelta only [dup8x16_trunc64, mont_k24, st1_15])
      (by subst hrb1; simp +zetaDelta only [st1_0, st1_2])
      (by subst hrb1; simp +zetaDelta only [dup8x16_trunc64, mont_k31, st1_1])
      (by subst hrb1; simp +zetaDelta only [st1_16])
      (by subst hrb1; simp +zetaDelta only [dup8x16_trunc64])
      (by subst hrb1; simp +zetaDelta only [dup8x16_trunc64])
      (by subst hrb1; simp +zetaDelta only [dup8x16_trunc64])
      (by subst hrb1; simp +zetaDelta only [st1_0])
      (by subst hrb1; simp +zetaDelta only [dup8x16_trunc64, mont_k30, st1_3])
      (by subst hrb1; simp +zetaDelta only [st1_2])
      (by subst hrb1; simp +zetaDelta only [dup8x16_trunc64])
      (by subst hrb1; simp +zetaDelta only [dup8x16_trunc64, mont_k23, st1_17])
      (by subst hrb1; simp +zetaDelta only [dup8x16_trunc64, mont_k21, st1_21])
      (by subst hrb1; simp +zetaDelta only [st1_12])
      (by subst hrb1; simp +zetaDelta only [st1_24])
      (by subst hrb1; simp +zetaDelta only [st1_18])
      (by subst hrb1; simp +zetaDelta only [st1_20])
      (by subst hrb1; simp +zetaDelta only [dup8x16_trunc64, mont_k20, st1_23])
      (by subst hrb1; simp +zetaDelta only [st1_22])
      (by subst hrb1; simp +zetaDelta only [dup8x16_trunc64, mont_k22, st1_19])
      (by subst hrb1; simp +zetaDelta only [dup8x16_trunc64, mont_k19, st1_25])
      (by subst hrb1; rfl)
      (by subst hrb1; rfl)
      (by subst hrb1; rfl)
      (by subst hrb1; rfl))
  simp +zetaDelta only [dup8x16_trunc64, mont_k31, mont_k30, mont_k29, mont_k28, mont_k27, mont_k26, mont_k25, mont_k18, st1_0, st1_1, st1_10, st1_11, st1_13, st1_14, st1_2, st1_26, st1_27, st1_3, st1_4, st1_5, st1_6, st1_7, st1_8, st1_9]
  sep_frame

set_option maxHeartbeats 400000 in
set_option maxRecDepth 262144 in
theorem step_p8a2 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {p : Poly16}
    {rb : MachineRegs} {sp : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = sp) (hsp_al : sp.toNat % 16 = 0)
    (hx8 : rb.x8 = 20159#64)
    (hv0 : rb.simd.v0 = simdSqdmulh8h (simdSub8h (st0 p 31) (st0 p 30)) (dup8x16 573#16))
    (hv2 : rb.simd.v2 = st1 p 15)
    (hv3 : rb.simd.v3 = simdAdd8h (st1 p 2) (st1 p 0))
    (hv4 : rb.simd.v4 = st1 p 1)
    (hv5 : rb.simd.v5 = st1 p 16)
    (hv9 : rb.simd.v9 = simdSqdmulh8h (simdSub8h (st0 p 29) (st0 p 28)) (dup8x16 64211#16))
    (hv10 : rb.simd.v10 = simdSqdmulh8h (simdMul8h (simdSub8h (st0 p 29) (st0 p 28)) (dup8x16 17363#16)) (dup8x16 3329#16))
    (hv11 : rb.simd.v11 = simdSqdmulh8h (simdMul8h (simdSub8h (st0 p 31) (st0 p 30)) (dup8x16 59709#16)) (dup8x16 3329#16))
    (hv12 : rb.simd.v12 = st1 p 0)
    (hv13 : rb.simd.v13 = st1 p 3)
    (hv14 : rb.simd.v14 = st1 p 2)
    (hv16 : rb.simd.v16 = dup8x16 3329#16)
    (hv17 : rb.simd.v17 = st1 p 17)
    (hv18 : rb.simd.v18 = st1 p 21)
    (hv19 : rb.simd.v19 = st1 p 12)
    (hv20 : rb.simd.v20 = st1 p 24)
    (hv21 : rb.simd.v21 = st1 p 18)
    (hv22 : rb.simd.v22 = st1 p 20)
    (hv23 : rb.simd.v23 = st1 p 23)
    (hv24 : rb.simd.v24 = st1 p 22)
    (hv25 : rb.simd.v25 = st1 p 19)
    (hv26 : rb.simd.v26 = st1 p 25)
    (hv28 : rb.simd.v28 = st0 p 29)
    (hv29 : rb.simd.v29 = st0 p 28)
    (hv30 : rb.simd.v30 = st0 p 31)
    (hv31 : rb.simd.v31 = st0 p 30)
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = sp →
      rb1.x19 = rb.x19 →
      rb1.x24 = rb.x24 ∧ rb1.x25 = rb.x25 ∧ rb1.x26 = rb.x26 ∧ rb1.x27 = rb.x27 →
      rb1.x8 = 1577#64 →
      rb1.simd.v0 = simdAdd8h (simdSqdmulh8h (simdAdd8h (st1 p 18) (st1 p 16)) (dup8x16 20159#16)) (dup8x16 1024#16) →
      rb1.simd.v1 = simdAdd8h (st1 p 18) (st1 p 16) →
      rb1.simd.v2 = st2 p 12 →
      rb1.simd.v4 = simdAdd8h (st1 p 22) (st1 p 20) →
      rb1.simd.v6 = st2 p 13 →
      rb1.simd.v7 = st2 p 15 →
      rb1.simd.v8 = st2 p 14 →
      rb1.simd.v10 = simdAdd8h (st1 p 19) (st1 p 17) →
      rb1.simd.v15 = dup8x16 20159#16 →
      rb1.simd.v16 = simdAdd8h (st1 p 23) (st1 p 21) →
      rb1.simd.v17 = simdSub8h (st1 p 18) (st1 p 16) →
      rb1.simd.v18 = dup8x16 61737#16 →
      rb1.simd.v20 = simdSub8h (st1 p 19) (st1 p 17) →
      rb1.simd.v21 = simdAdd8h (simdSqdmulh8h (simdAdd8h (st1 p 19) (st1 p 17)) (dup8x16 20159#16)) (dup8x16 1024#16) →
      rb1.simd.v22 = dup8x16 182#16 →
      rb1.simd.v23 = st1 p 23 →
      rb1.simd.v25 = simdMul8h (simdSub8h (st1 p 18) (st1 p 16)) (dup8x16 49846#16) →
      rb1.simd.v26 = simdMul8h (simdSub8h (st1 p 19) (st1 p 17)) (dup8x16 49846#16) →
      rb1.simd.v27 = st1 p 21 →
      rb1.simd.v28 = simdSub8h (st1 p 22) (st1 p 20) →
      rb1.simd.v29 = dup8x16 3329#16 →
      rb1.simd.v31 = st2 p 7 →
      Reaches onExit (pl.atomAddr segP8a.id + 0x06d8#64)
        (CodeAtomLoaded segP8a pl ∗
          regsOwn rb1 ∗
          ptsTo (sp + 0x90#64) .full (leBytes128 (st1 p 13)) ∗
          ptsTo (sp + 0xa0#64) .full (leBytes128 (st1 p 31)) ∗
          ptsTo (sp + 0xc0#64) .full (leBytes128 (st1 p 14)) ∗
          ptsTo (sp + 0xb70#64) .full (leBytes128 (st2 p 0)) ∗
          ptsTo (sp + 0xb80#64) .full (leBytes128 (st2 p 1)) ∗
          ptsTo (sp + 0xb90#64) .full (leBytes128 (st2 p 2)) ∗
          ptsTo (sp + 0xba0#64) .full (leBytes128 (st2 p 3)) ∗
          ptsTo (sp + 0xbb0#64) .full (leBytes128 (st2 p 4)) ∗
          ptsTo (sp + 0xbc0#64) .full (leBytes128 (st2 p 5)) ∗
          ptsTo (sp + 0xbd0#64) .full (leBytes128 (st2 p 6)) ∗
          ptsTo (sp + 0xbe0#64) .full (leBytes128 (st1 p 7)) ∗
          ptsTo (sp + 0xbf0#64) .full (leBytes128 (st2 p 8)) ∗
          ptsTo (sp + 0xc00#64) .full (leBytes128 (st2 p 9)) ∗
          ptsTo (sp + 0xc10#64) .full (leBytes128 (st2 p 10)) ∗
          ptsTo (sp + 0xc20#64) .full (leBytes128 (st2 p 11)) ∗
          ptsTo (sp + 0xc30#64) .full (leBytes128 (st1 p 12)) ∗
          ptsTo (sp + 0xc40#64) .full (leBytes128 (st1 p 13)) ∗
          ptsTo (sp + 0xc50#64) .full (leBytes128 (st1 p 14)) ∗
          ptsTo (sp + 0xc60#64) .full (leBytes128 (st1 p 15)) ∗
          ptsTo (sp + 0xc70#64) .full (leBytes128 (st1 p 16)) ∗
          ptsTo (sp + 0xc80#64) .full (leBytes128 (st1 p 17)) ∗
          ptsTo (sp + 0xc90#64) .full (leBytes128 (st1 p 18)) ∗
          ptsTo (sp + 0xca0#64) .full (leBytes128 (st1 p 19)) ∗
          ptsTo (sp + 0xcb0#64) .full (leBytes128 (st1 p 20)) ∗
          ptsTo (sp + 0xcc0#64) .full (leBytes128 (st1 p 21)) ∗
          ptsTo (sp + 0xcd0#64) .full (leBytes128 (st1 p 22)) ∗
          ptsTo (sp + 0xce0#64) .full (leBytes128 (st1 p 23)) ∗
          ptsTo (sp + 0xcf0#64) .full (leBytes128 (st1 p 24)) ∗
          ptsTo (sp + 0xd00#64) .full (leBytes128 (st1 p 25)) ∗
          ptsTo (sp + 0xd30#64) .full (leBytes128 (st1 p 28)) ∗
          ptsTo (sp + 0xd40#64) .full (leBytes128 (st1 p 29)) ∗
          ptsTo (sp + 0xd50#64) .full (leBytes128 (st1 p 30)) ∗
          ptsTo (sp + 0xd60#64) .full (leBytes128 (st1 p 31)) ∗
          R) post) :
    Reaches onExit (pl.atomAddr segP8a.id + 0x03b8#64)
      (CodeAtomLoaded segP8a pl ∗
        regsOwn rb ∗
        ptsTo (sp + 0x90#64) .full (leBytes128 (st1 p 13)) ∗
        ptsTo (sp + 0xa0#64) .full (leBytes128 (st1 p 10)) ∗
        ptsTo (sp + 0xc0#64) .full (leBytes128 (st1 p 14)) ∗
        ptsTo (sp + 0xb70#64) .full (leBytes128 (st1 p 0)) ∗
        ptsTo (sp + 0xb80#64) .full (leBytes128 (st1 p 1)) ∗
        ptsTo (sp + 0xb90#64) .full (leBytes128 (st1 p 2)) ∗
        ptsTo (sp + 0xba0#64) .full (leBytes128 (st1 p 3)) ∗
        ptsTo (sp + 0xbb0#64) .full (leBytes128 (st1 p 4)) ∗
        ptsTo (sp + 0xbc0#64) .full (leBytes128 (st1 p 5)) ∗
        ptsTo (sp + 0xbd0#64) .full (leBytes128 (st1 p 6)) ∗
        ptsTo (sp + 0xbe0#64) .full (leBytes128 (st1 p 7)) ∗
        ptsTo (sp + 0xbf0#64) .full (leBytes128 (st1 p 8)) ∗
        ptsTo (sp + 0xc00#64) .full (leBytes128 (st1 p 9)) ∗
        ptsTo (sp + 0xc10#64) .full (leBytes128 (st0 p 10)) ∗
        ptsTo (sp + 0xc20#64) .full (leBytes128 (st1 p 11)) ∗
        ptsTo (sp + 0xc30#64) .full (leBytes128 (st0 p 12)) ∗
        ptsTo (sp + 0xc40#64) .full (leBytes128 (st0 p 13)) ∗
        ptsTo (sp + 0xc50#64) .full (leBytes128 (st0 p 14)) ∗
        ptsTo (sp + 0xc60#64) .full (leBytes128 (st0 p 15)) ∗
        ptsTo (sp + 0xc70#64) .full (leBytes128 (st0 p 16)) ∗
        ptsTo (sp + 0xc80#64) .full (leBytes128 (st0 p 17)) ∗
        ptsTo (sp + 0xc90#64) .full (leBytes128 (st0 p 18)) ∗
        ptsTo (sp + 0xca0#64) .full (leBytes128 (st0 p 19)) ∗
        ptsTo (sp + 0xcb0#64) .full (leBytes128 (st0 p 20)) ∗
        ptsTo (sp + 0xcc0#64) .full (leBytes128 (st0 p 21)) ∗
        ptsTo (sp + 0xcd0#64) .full (leBytes128 (st0 p 22)) ∗
        ptsTo (sp + 0xce0#64) .full (leBytes128 (st0 p 23)) ∗
        ptsTo (sp + 0xcf0#64) .full (leBytes128 (st0 p 24)) ∗
        ptsTo (sp + 0xd00#64) .full (leBytes128 (st0 p 25)) ∗
        ptsTo (sp + 0xd30#64) .full (leBytes128 (st0 p 28)) ∗
        ptsTo (sp + 0xd40#64) .full (leBytes128 (st0 p 29)) ∗
        ptsTo (sp + 0xd50#64) .full (leBytes128 (st0 p 30)) ∗
        ptsTo (sp + 0xd60#64) .full (leBytes128 (st0 p 31)) ∗
        R) post := by
  subst hsp
  sym_encaps2_seg segP8a segP8a_len segP8a_norel segP8a_al to 0x06d8
  apply bind_regs2; intro rb1 hrb1
  refine Reaches.mono_pre ?_
    (hcont rb1
      (by subst hrb1; rfl)
      (by subst hrb1; rfl)
      (by subst hrb1; exact ⟨rfl, rfl, rfl, rfl⟩)
      (by subst hrb1; rfl)
      (by subst hrb1; simp +zetaDelta only [hx8, hv5, hv21, dup8x16_trunc64])
      (by subst hrb1; simp +zetaDelta only [hv5, hv21])
      (by subst hrb1; simp +zetaDelta only [hx8, hv19, dup8x16_trunc64, simdBarrett8h_eq_mla, st2_12_c])
      (by subst hrb1; simp +zetaDelta only [hv22, hv24])
      (by subst hrb1; simp +zetaDelta only [hx8, hv2, dup8x16_trunc64, simdBarrett8h_eq_mla, st2_13_c])
      (by subst hrb1; simp +zetaDelta only [hv2, hv16, dup8x16_trunc64, mont_k12, st2_15])
      (by subst hrb1; simp +zetaDelta only [hv16, hv19, dup8x16_trunc64, mont_k12, st2_14])
      (by subst hrb1; simp +zetaDelta only [hv17, hv25])
      (by subst hrb1; simp +zetaDelta only [hx8, dup8x16_trunc64])
      (by subst hrb1; simp +zetaDelta only [hv18, hv23])
      (by subst hrb1; simp +zetaDelta only [hv5, hv21])
      (by subst hrb1; simp +zetaDelta only [dup8x16_trunc64])
      (by subst hrb1; simp +zetaDelta only [hv17, hv25])
      (by subst hrb1; simp +zetaDelta only [hx8, hv17, hv25, dup8x16_trunc64])
      (by subst hrb1; rfl)
      (by subst hrb1; simp +zetaDelta only [hv23])
      (by subst hrb1; simp +zetaDelta only [hv5, hv21, dup8x16_trunc64])
      (by subst hrb1; simp +zetaDelta only [hv17, hv25, dup8x16_trunc64])
      (by subst hrb1; simp +zetaDelta only [hv18])
      (by subst hrb1; simp +zetaDelta only [hv22, hv24])
      (by subst hrb1; simp +zetaDelta only [hv16])
      (by subst hrb1; simp +zetaDelta only [hv16, dup8x16_trunc64, mont_k14, st2_7]))
  simp +zetaDelta only [hx8, hv0, hv2, hv3, hv4, hv5, hv9, hv10, hv11, hv12, hv13, hv14, hv16, hv17, hv18, hv19, hv20, hv21, hv22, hv23, hv24, hv25, hv26, hv28, hv29, hv30, hv31, dup8x16_trunc64, mont_k17, mont_k16, mont_k15, mont_k14, mont_k13, simdBarrett8h_eq_mla, st1_28, st1_29, st1_30, st1_31, st2_0_c, st2_10, st2_11, st2_1_c, st2_2, st2_3, st2_4_c, st2_5_c, st2_6, st2_8_c, st2_9_c]
  sep_frame

set_option maxHeartbeats 400000 in
set_option maxRecDepth 262144 in
theorem step_p8b1 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {p : Poly16}
    {rb : MachineRegs} {sp : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = sp) (hsp_al : sp.toNat % 16 = 0)
    (hx8 : rb.x8 = 1577#64)
    (hv0 : rb.simd.v0 = simdAdd8h (simdSqdmulh8h (simdAdd8h (st1 p 18) (st1 p 16)) (dup8x16 20159#16)) (dup8x16 1024#16))
    (hv1 : rb.simd.v1 = simdAdd8h (st1 p 18) (st1 p 16))
    (hv2 : rb.simd.v2 = st2 p 12)
    (hv4 : rb.simd.v4 = simdAdd8h (st1 p 22) (st1 p 20))
    (hv6 : rb.simd.v6 = st2 p 13)
    (hv7 : rb.simd.v7 = st2 p 15)
    (hv8 : rb.simd.v8 = st2 p 14)
    (hv10 : rb.simd.v10 = simdAdd8h (st1 p 19) (st1 p 17))
    (hv15 : rb.simd.v15 = dup8x16 20159#16)
    (hv16 : rb.simd.v16 = simdAdd8h (st1 p 23) (st1 p 21))
    (hv17 : rb.simd.v17 = simdSub8h (st1 p 18) (st1 p 16))
    (hv18 : rb.simd.v18 = dup8x16 61737#16)
    (hv20 : rb.simd.v20 = simdSub8h (st1 p 19) (st1 p 17))
    (hv21 : rb.simd.v21 = simdAdd8h (simdSqdmulh8h (simdAdd8h (st1 p 19) (st1 p 17)) (dup8x16 20159#16)) (dup8x16 1024#16))
    (hv22 : rb.simd.v22 = dup8x16 182#16)
    (hv23 : rb.simd.v23 = st1 p 23)
    (hv25 : rb.simd.v25 = simdMul8h (simdSub8h (st1 p 18) (st1 p 16)) (dup8x16 49846#16))
    (hv26 : rb.simd.v26 = simdMul8h (simdSub8h (st1 p 19) (st1 p 17)) (dup8x16 49846#16))
    (hv27 : rb.simd.v27 = st1 p 21)
    (hv28 : rb.simd.v28 = simdSub8h (st1 p 22) (st1 p 20))
    (hv29 : rb.simd.v29 = dup8x16 3329#16)
    (hv31 : rb.simd.v31 = st2 p 7)
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = sp →
      rb1.x19 = rb.x19 →
      rb1.x24 = rb.x24 ∧ rb1.x25 = rb.x25 ∧ rb1.x26 = rb.x26 ∧ rb1.x27 = rb.x27 →
      rb1.simd.v0 = simdAdd8h (st1 p 26) (st1 p 24) →
      rb1.simd.v1 = st2 p 16 →
      rb1.simd.v3 = dup8x16 1024#16 →
      rb1.simd.v4 = simdAdd8h (st1 p 22) (st1 p 20) →
      rb1.simd.v5 = st1 p 27 →
      rb1.simd.v7 = dup8x16 62207#16 →
      rb1.simd.v8 = st2 p 14 →
      rb1.simd.v10 = st2 p 17 →
      rb1.simd.v13 = dup8x16 3329#16 →
      rb1.simd.v15 = dup8x16 20159#16 →
      rb1.simd.v16 = simdAdd8h (st1 p 23) (st1 p 21) →
      rb1.simd.v17 = simdSqdmulh8h (simdSub8h (st1 p 18) (st1 p 16)) (dup8x16 182#16) →
      rb1.simd.v18 = dup8x16 61737#16 →
      rb1.simd.v19 = simdSqdmulh8h (simdMul8h (simdSub8h (st1 p 18) (st1 p 16)) (dup8x16 49846#16)) (dup8x16 3329#16) →
      rb1.simd.v20 = simdSshr8h (simdSqdmulh8h (simdSub8h (st1 p 19) (st1 p 17)) (dup8x16 182#16)) 1 →
      rb1.simd.v21 = simdSshr8h (simdAdd8h (simdSqdmulh8h (simdAdd8h (st1 p 22) (st1 p 20)) (dup8x16 20159#16)) (dup8x16 1024#16)) 11 →
      rb1.simd.v22 = simdSshr8h (simdSqdmulh8h (simdMul8h (simdSub8h (st1 p 19) (st1 p 17)) (dup8x16 49846#16)) (dup8x16 3329#16)) 1 →
      rb1.simd.v23 = simdSub8h (st1 p 23) (st1 p 21) →
      rb1.simd.v24 = simdSshr8h (simdAdd8h (simdSqdmulh8h (simdAdd8h (st1 p 23) (st1 p 21)) (dup8x16 20159#16)) (dup8x16 1024#16)) 11 →
      rb1.simd.v25 = simdSshr8h (simdSqdmulh8h (simdMul8h (simdSub8h (st1 p 22) (st1 p 20)) (dup8x16 61737#16)) (dup8x16 3329#16)) 1 →
      rb1.simd.v26 = st1 p 24 →
      rb1.simd.v28 = st1 p 26 →
      rb1.simd.v29 = dup8x16 1577#16 →
      rb1.simd.v30 = simdSshr8h (simdSqdmulh8h (simdSub8h (st1 p 22) (st1 p 20)) (dup8x16 1577#16)) 1 →
      Reaches onExit (pl.atomAddr segP8b.id + 0x0090#64)
        (CodeAtomLoaded segP8b pl ∗
          regsOwn rb1 ∗
          ptsTo (sp + 0x70#64) .full (leBytes128 (st1 p 27)) ∗
          ptsTo (sp + 0x80#64) .full (leBytes128 (st1 p 26)) ∗
          ptsTo (sp + 0xbe0#64) .full (leBytes128 (st2 p 7)) ∗
          ptsTo (sp + 0xc30#64) .full (leBytes128 (st2 p 12)) ∗
          ptsTo (sp + 0xc40#64) .full (leBytes128 (st2 p 13)) ∗
          ptsTo (sp + 0xc60#64) .full (leBytes128 (st2 p 15)) ∗
          ptsTo (sp + 0xcf0#64) .full (leBytes128 (st1 p 24)) ∗
          ptsTo (sp + 0xd10#64) .full (leBytes128 (st1 p 26)) ∗
          R) post) :
    Reaches onExit (pl.atomAddr segP8b.id + 0x0000#64)
      (CodeAtomLoaded segP8b pl ∗
        regsOwn rb ∗
        ptsTo (sp + 0x70#64) .full (leBytes128 (st1 p 27)) ∗
        ptsTo (sp + 0x80#64) .full (leBytes128 (st1 p 26)) ∗
        ptsTo (sp + 0xbe0#64) .full (leBytes128 (st1 p 7)) ∗
        ptsTo (sp + 0xc30#64) .full (leBytes128 (st1 p 12)) ∗
        ptsTo (sp + 0xc40#64) .full (leBytes128 (st1 p 13)) ∗
        ptsTo (sp + 0xc60#64) .full (leBytes128 (st1 p 15)) ∗
        ptsTo (sp + 0xcf0#64) .full (leBytes128 (st1 p 24)) ∗
        ptsTo (sp + 0xd10#64) .full (leBytes128 (st0 p 26)) ∗
        R) post := by
  subst hsp
  sym_encaps2_seg segP8b segP8b_len segP8b_norel segP8b_al to 0x0090
  apply bind_regs2; intro rb1 hrb1
  refine Reaches.mono_pre ?_
    (hcont rb1
      (by subst hrb1; rfl)
      (by subst hrb1; rfl)
      (by subst hrb1; exact ⟨rfl, rfl, rfl, rfl⟩)
      (by subst hrb1; rfl)
      (by subst hrb1; simp +zetaDelta only [hv0, hv1, simdBarrett8h_eq_mla, st2_16_c])
      (by subst hrb1; rfl)
      (by subst hrb1; simp +zetaDelta only [hv4])
      (by subst hrb1; rfl)
      (by subst hrb1; rfl)
      (by subst hrb1; simp +zetaDelta only [hv8])
      (by subst hrb1; simp +zetaDelta only [hv10, hv21, simdBarrett8h_eq_mla, st2_17_c])
      (by subst hrb1; simp +zetaDelta only [hv29])
      (by subst hrb1; simp +zetaDelta only [hv15])
      (by subst hrb1; simp +zetaDelta only [hv16])
      (by subst hrb1; simp +zetaDelta only [hv17, hv22])
      (by subst hrb1; simp +zetaDelta only [hv18])
      (by subst hrb1; simp +zetaDelta only [hv25, hv29])
      (by subst hrb1; simp +zetaDelta only [hv20, hv22])
      (by subst hrb1; simp +zetaDelta only [hv4, hv15])
      (by subst hrb1; simp +zetaDelta only [hv26, hv29])
      (by subst hrb1; simp +zetaDelta only [hv23, hv27])
      (by subst hrb1; simp +zetaDelta only [hv15, hv16])
      (by subst hrb1; simp +zetaDelta only [hv18, hv28, hv29])
      (by subst hrb1; rfl)
      (by subst hrb1; rfl)
      (by subst hrb1; simp +zetaDelta only [hx8, dup8x16_trunc64])
      (by subst hrb1; simp +zetaDelta only [hx8, hv28, dup8x16_trunc64]))
  simp +zetaDelta only [hv2, hv6, hv7, hv31]
  sep_frame

set_option maxHeartbeats 400000 in
set_option maxRecDepth 262144 in
theorem step_p8b2 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {p : Poly16}
    {rb : MachineRegs} {sp : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = sp) (hsp_al : sp.toNat % 16 = 0)
    (hv0 : rb.simd.v0 = simdAdd8h (st1 p 26) (st1 p 24))
    (hv1 : rb.simd.v1 = st2 p 16)
    (hv3 : rb.simd.v3 = dup8x16 1024#16)
    (hv4 : rb.simd.v4 = simdAdd8h (st1 p 22) (st1 p 20))
    (hv5 : rb.simd.v5 = st1 p 27)
    (hv7 : rb.simd.v7 = dup8x16 62207#16)
    (hv8 : rb.simd.v8 = st2 p 14)
    (hv10 : rb.simd.v10 = st2 p 17)
    (hv13 : rb.simd.v13 = dup8x16 3329#16)
    (hv15 : rb.simd.v15 = dup8x16 20159#16)
    (hv16 : rb.simd.v16 = simdAdd8h (st1 p 23) (st1 p 21))
    (hv17 : rb.simd.v17 = simdSqdmulh8h (simdSub8h (st1 p 18) (st1 p 16)) (dup8x16 182#16))
    (hv18 : rb.simd.v18 = dup8x16 61737#16)
    (hv19 : rb.simd.v19 = simdSqdmulh8h (simdMul8h (simdSub8h (st1 p 18) (st1 p 16)) (dup8x16 49846#16)) (dup8x16 3329#16))
    (hv20 : rb.simd.v20 = simdSshr8h (simdSqdmulh8h (simdSub8h (st1 p 19) (st1 p 17)) (dup8x16 182#16)) 1)
    (hv21 : rb.simd.v21 = simdSshr8h (simdAdd8h (simdSqdmulh8h (simdAdd8h (st1 p 22) (st1 p 20)) (dup8x16 20159#16)) (dup8x16 1024#16)) 11)
    (hv22 : rb.simd.v22 = simdSshr8h (simdSqdmulh8h (simdMul8h (simdSub8h (st1 p 19) (st1 p 17)) (dup8x16 49846#16)) (dup8x16 3329#16)) 1)
    (hv23 : rb.simd.v23 = simdSub8h (st1 p 23) (st1 p 21))
    (hv24 : rb.simd.v24 = simdSshr8h (simdAdd8h (simdSqdmulh8h (simdAdd8h (st1 p 23) (st1 p 21)) (dup8x16 20159#16)) (dup8x16 1024#16)) 11)
    (hv25 : rb.simd.v25 = simdSshr8h (simdSqdmulh8h (simdMul8h (simdSub8h (st1 p 22) (st1 p 20)) (dup8x16 61737#16)) (dup8x16 3329#16)) 1)
    (hv26 : rb.simd.v26 = st1 p 24)
    (hv28 : rb.simd.v28 = st1 p 26)
    (hv29 : rb.simd.v29 = dup8x16 1577#16)
    (hv30 : rb.simd.v30 = simdSshr8h (simdSqdmulh8h (simdSub8h (st1 p 22) (st1 p 20)) (dup8x16 1577#16)) 1)
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = sp →
      rb1.x19 = rb.x19 →
      rb1.x24 = rb.x24 ∧ rb1.x25 = rb.x25 ∧ rb1.x26 = rb.x26 ∧ rb1.x27 = rb.x27 →
      rb1.x0 = sp + 0xd70#64 →
      rb1.x1 = sp + 0xb70#64 →
      rb1.x2 = 512#64 →
      rb1.x8 = 44629#64 →
      rb1.x20 = sp + 0xd70#64 →
      rb1.simd.v0 = st2 p 16 →
      rb1.simd.v2 = dup8x16 1024#16 →
      rb1.simd.v3 = st2 p 17 →
      rb1.simd.v4 = st2 p 20 →
      rb1.simd.v5 = dup8x16 20159#16 →
      rb1.simd.v6 = st2 p 18 →
      rb1.simd.v7 = st2 p 22 →
      rb1.simd.v9 = st2 p 15 →
      rb1.simd.v10 = dup8x16 65365#16 →
      rb1.simd.v11 = simdSqdmulh8h (simdMul8h (simdSub8h (st2 p 13) (st2 p 9)) (dup8x16 28191#16)) (dup8x16 3329#16) →
      rb1.simd.v12 = simdSub8h (st1 p 31) (st1 p 29) →
      rb1.simd.v13 = st2 p 10 →
      rb1.simd.v14 = st2 p 14 →
      rb1.simd.v15 = dup8x16 3329#16 →
      rb1.simd.v16 = st2 p 21 →
      rb1.simd.v17 = st2 p 27 →
      rb1.simd.v18 = st2 p 26 →
      rb1.simd.v19 = st2 p 23 →
      rb1.simd.v20 = st2 p 28 →
      rb1.simd.v21 = simdAdd8h (st1 p 31) (st1 p 29) →
      rb1.simd.v22 = st2 p 11 →
      rb1.simd.v23 = st3 p 9 →
      rb1.simd.v24 = simdAdd8h (st2 p 14) (st2 p 10) →
      rb1.simd.v25 = st3 p 8 →
      rb1.simd.v26 = simdSshr8h (simdSqdmulh8h (simdSub8h (st2 p 12) (st2 p 8)) (dup8x16 287#16)) 1 →
      rb1.simd.v27 = dup8x16 28191#16 →
      rb1.simd.v28 = dup8x16 287#16 →
      rb1.simd.v29 = simdSub8h (st1 p 30) (st1 p 28) →
      rb1.simd.v30 = simdSshr8h (simdSqdmulh8h (simdMul8h (simdSub8h (st2 p 12) (st2 p 8)) (dup8x16 28191#16)) (dup8x16 3329#16)) 1 →
      rb1.simd.v31 = simdSshr8h (simdSqdmulh8h (simdSub8h (st2 p 13) (st2 p 9)) (dup8x16 287#16)) 1 →
      Reaches onExit (pl.atomAddr segP8b.id + 0x0350#64)
        (CodeAtomLoaded segP8b pl ∗
          regsOwn rb1 ∗
          ptsTo (sp + 0x70#64) .full (leBytes128 (st2 p 25)) ∗
          ptsTo (sp + 0x80#64) .full (leBytes128 (st2 p 17) ++ leBytes128 (st2 p 16)) ∗
          ptsTo (sp + 0xa0#64) .full (leBytes128 (st2 p 24)) ∗
          ptsTo (sp + 0xb0#64) .full (leBytes128 (dup8x16 3329#16)) ∗
          ptsTo (sp + 0xc0#64) .full (leBytes128 (st2 p 19)) ∗
          ptsTo (sp + 0xb70#64) .full (leBytes128 (st3 p 0)) ∗
          ptsTo (sp + 0xb80#64) .full (leBytes128 (st3 p 1)) ∗
          ptsTo (sp + 0xb90#64) .full (leBytes128 (st3 p 2)) ∗
          ptsTo (sp + 0xba0#64) .full (leBytes128 (st3 p 3)) ∗
          ptsTo (sp + 0xbb0#64) .full (leBytes128 (st3 p 4)) ∗
          ptsTo (sp + 0xbc0#64) .full (leBytes128 (st3 p 5)) ∗
          ptsTo (sp + 0xbd0#64) .full (leBytes128 (st3 p 6)) ∗
          ptsTo (sp + 0xbe0#64) .full (leBytes128 (st3 p 7)) ∗
          ptsTo (sp + 0xbf0#64) .full (leBytes128 (st2 p 8)) ∗
          ptsTo (sp + 0xc00#64) .full (leBytes128 (st2 p 9)) ∗
          ptsTo (sp + 0xc10#64) .full (leBytes128 (st2 p 10)) ∗
          ptsTo (sp + 0xc20#64) .full (leBytes128 (st2 p 11)) ∗
          ptsTo (sp + 0xc30#64) .full (leBytes128 (st2 p 12)) ∗
          ptsTo (sp + 0xc40#64) .full (leBytes128 (st2 p 13)) ∗
          ptsTo (sp + 0xc50#64) .full (leBytes128 (st2 p 14)) ∗
          ptsTo (sp + 0xc60#64) .full (leBytes128 (st2 p 15)) ∗
          ptsTo (sp + 0xd00#64) .full (leBytes128 (st1 p 25)) ∗
          ptsTo (sp + 0xd20#64) .full (leBytes128 (st1 p 27)) ∗
          ptsTo (sp + 0xd30#64) .full (leBytes128 (st1 p 28)) ∗
          ptsTo (sp + 0xd40#64) .full (leBytes128 (st1 p 29)) ∗
          ptsTo (sp + 0xd50#64) .full (leBytes128 (st1 p 30)) ∗
          ptsTo (sp + 0xd60#64) .full (leBytes128 (st1 p 31)) ∗
          R) post) :
    Reaches onExit (pl.atomAddr segP8b.id + 0x0090#64)
      (CodeAtomLoaded segP8b pl ∗
        regsOwn rb ∗
        ptsTo (sp + 0x70#64) .full (leBytes128 (st1 p 27)) ∗
        ptsTo (sp + 0x80#64) .full (leBytes128 (st1 p 26) ++ leBytes128 (st1 p 13)) ∗
        ptsTo (sp + 0xa0#64) .full (leBytes128 (st1 p 31)) ∗
        ptsToUninit (sp + 0xb0#64) 16 ∗
        ptsTo (sp + 0xc0#64) .full (leBytes128 (st1 p 14)) ∗
        ptsTo (sp + 0xb70#64) .full (leBytes128 (st2 p 0)) ∗
        ptsTo (sp + 0xb80#64) .full (leBytes128 (st2 p 1)) ∗
        ptsTo (sp + 0xb90#64) .full (leBytes128 (st2 p 2)) ∗
        ptsTo (sp + 0xba0#64) .full (leBytes128 (st2 p 3)) ∗
        ptsTo (sp + 0xbb0#64) .full (leBytes128 (st2 p 4)) ∗
        ptsTo (sp + 0xbc0#64) .full (leBytes128 (st2 p 5)) ∗
        ptsTo (sp + 0xbd0#64) .full (leBytes128 (st2 p 6)) ∗
        ptsTo (sp + 0xbe0#64) .full (leBytes128 (st2 p 7)) ∗
        ptsTo (sp + 0xbf0#64) .full (leBytes128 (st2 p 8)) ∗
        ptsTo (sp + 0xc00#64) .full (leBytes128 (st2 p 9)) ∗
        ptsTo (sp + 0xc10#64) .full (leBytes128 (st2 p 10)) ∗
        ptsTo (sp + 0xc20#64) .full (leBytes128 (st2 p 11)) ∗
        ptsTo (sp + 0xc30#64) .full (leBytes128 (st2 p 12)) ∗
        ptsTo (sp + 0xc40#64) .full (leBytes128 (st2 p 13)) ∗
        ptsTo (sp + 0xc50#64) .full (leBytes128 (st1 p 14)) ∗
        ptsTo (sp + 0xc60#64) .full (leBytes128 (st2 p 15)) ∗
        ptsTo (sp + 0xd00#64) .full (leBytes128 (st1 p 25)) ∗
        ptsTo (sp + 0xd20#64) .full (leBytes128 (st0 p 27)) ∗
        ptsTo (sp + 0xd30#64) .full (leBytes128 (st1 p 28)) ∗
        ptsTo (sp + 0xd40#64) .full (leBytes128 (st1 p 29)) ∗
        ptsTo (sp + 0xd50#64) .full (leBytes128 (st1 p 30)) ∗
        ptsTo (sp + 0xd60#64) .full (leBytes128 (st1 p 31)) ∗
        R) post := by
  subst hsp
  sym_encaps2_seg segP8b segP8b_len segP8b_norel segP8b_al to 0x0350
  apply bind_regs2; intro rb1 hrb1
  refine Reaches.mono_pre ?_
    (hcont rb1
      (by subst hrb1; rfl)
      (by subst hrb1; rfl)
      (by subst hrb1; exact ⟨rfl, rfl, rfl, rfl⟩)
      (by subst hrb1; rfl)
      (by subst hrb1; rfl)
      (by subst hrb1; rfl)
      (by subst hrb1; rfl)
      (by subst hrb1; rfl)
      (by subst hrb1; simp +zetaDelta only [hv1])
      (by subst hrb1; rfl)
      (by subst hrb1; simp +zetaDelta only [hv10])
      (by subst hrb1; simp +zetaDelta only [hv4, hv7, hv21, simdBarrett8h_eq_mla, st2_20_c])
      (by subst hrb1; simp +zetaDelta only [hv15])
      (by subst hrb1; simp +zetaDelta only [hv17, hv19, mont_k11, st2_18])
      (by subst hrb1; simp +zetaDelta only [hv25, hv30, mont_k10, st2_22])
      (by subst hrb1; rfl)
      (by subst hrb1; rfl)
      (by subst hrb1; simp +zetaDelta only [hv13, dup8x16_trunc64])
      (by subst hrb1; rfl)
      (by subst hrb1; rfl)
      (by subst hrb1; simp +zetaDelta only [hv8])
      (by subst hrb1; simp +zetaDelta only [hv13])
      (by subst hrb1; simp +zetaDelta only [hv7, hv16, hv24, simdBarrett8h_eq_mla, st2_21_c])
      (by subst hrb1; simp +zetaDelta only [hv5, hv13, dup8x16_trunc64, mont_k9, st2_27])
      (by subst hrb1; simp +zetaDelta only [hv13, hv26, hv28, dup8x16_trunc64, mont_k9, st2_26])
      (by subst hrb1; simp +zetaDelta only [hv13, hv18, hv23, hv29, mont_k10, st2_23])
      (by subst hrb1; simp +zetaDelta only [hv15, simdBarrett8h_eq_mla, st2_28_c])
      (by subst hrb1; rfl)
      (by subst hrb1; rfl)
      (by subst hrb1; simp +zetaDelta only [hv15, simdBarrett8h_eq_mla, st3_9_c])
      (by subst hrb1; simp +zetaDelta only [hv8])
      (by subst hrb1; simp +zetaDelta only [hv15, simdBarrett8h_eq_mla, st3_8_c])
      (by subst hrb1; simp +zetaDelta only [dup8x16_trunc64])
      (by subst hrb1; simp +zetaDelta only [dup8x16_trunc64])
      (by subst hrb1; simp +zetaDelta only [dup8x16_trunc64])
      (by subst hrb1; rfl)
      (by subst hrb1; simp +zetaDelta only [hv13, dup8x16_trunc64])
      (by subst hrb1; simp +zetaDelta only [dup8x16_trunc64]))
  simp +zetaDelta only [hv0, hv1, hv3, hv5, hv8, hv10, hv13, hv15, hv20, hv22, dup8x16_trunc64, mont_k11, mont_k7, simdBarrett8h_eq_mla, st2_19, st2_24_c, st2_25_c, st3_0_c, st3_1_c, st3_2_c, st3_3_c, st3_4, st3_5, st3_6, st3_7]
  sep_frame

end LibsignalBinary.Proofs.Crypto.MlKem.Encaps2InvNttB1
