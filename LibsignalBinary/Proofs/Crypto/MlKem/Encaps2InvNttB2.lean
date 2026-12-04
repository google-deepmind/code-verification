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
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2InvNttB1
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Simd
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Step
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2InvNttB1
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2SimdBase
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Step

/-!
# Phase `P8` Part 2 (`+0x1aa0 .. +0x28c0`) of `mlkem768::incremental::encapsulate2` (`LibsignalBinary.Proofs.Crypto.MlKem.Encaps2InvNttB2`)

Steps the remaining 904 straight-line NEON butterfly instructions (`segP8c` `+0x1aa0..+0x2100` and
`segP8d` `+0x2100..+0x28c0`) of the 5-stage `InvNtt` block (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxRecDepth 262144

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Encaps2InvNttB2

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
  fold_stOut mont_k1 mont_k2 mont_k3 mont_k4 mont_k5 mont_k6 mont_k8 st1 st2 st2_29_c st2_30 st2_31 st3 st3_10_c st3_11_c st3_12 st3_13 st3_14 st3_15 st3_16_c st3_17_c st3_18_c st3_19_c st3_20 st3_21 st3_22 st3_23 st3_24_c st3_25_c st3_26_c st3_27_c st3_28 st3_29 st3_30 st3_31 st4 st4_0_c st4_10 st4_11 st4_12 st4_13 st4_14 st4_15 st4_16_c st4_17_c st4_18_c st4_19_c st4_1_c st4_20_c st4_21_c st4_22_c st4_23_c st4_24 st4_25 st4_26 st4_27 st4_28 st4_29 st4_2_c st4_30 st4_31 st4_3_c st4_4_c st4_5_c st4_6_c st4_7_c st4_8 st4_9 st5 st5_0_c st5_10_c st5_11_c st5_12_c st5_13_c st5_14_c st5_15_c st5_16 st5_17 st5_18 st5_19 st5_1_c st5_20 st5_21 st5_22 st5_23 st5_24 st5_25 st5_26 st5_27 st5_28 st5_29 st5_2_c st5_30 st5_31 st5_3_c st5_4_c st5_5_c st5_6_c st5_7_c st5_8_c st5_9_c stOut
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2InvNttB1 (dup8x16_trunc64)

/-! ## 1. Sub-Atoms `segP8c` (`+0x1aa0..+0x2100`) & `segP8d` (`+0x2100..+0x28c0`) -/

attribute [local irreducible] LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith.zetaTableAt

@[expose] def segP8c  : CodeAtom := subAtom 14 (slice_sub_atom% encaps2Atom 0x1aa0 0x0660)
@[expose] def segP8d  : CodeAtom := subAtom 15 (slice_sub_atom% encaps2Atom 0x2100 0x0400)
@[expose] def segP8d2 : CodeAtom := subAtom 21 (slice_sub_atom% encaps2Atom 0x2500 0x03c0)
set_option maxRecDepth 8192 in
theorem segP8c_len : segP8c.bytes.length = 0x0660 := rfl
theorem segP8c_norel : segP8c.relocs = [] := rfl
theorem segP8c_al : Nat.max segP8c.align 4 % 4 = 0 := rfl
set_option maxRecDepth 8192 in
theorem segP8d_len : segP8d.bytes.length = 0x0400 := rfl
theorem segP8d_norel : segP8d.relocs = [] := rfl
theorem segP8d_al : Nat.max segP8d.align 4 % 4 = 0 := rfl
set_option maxRecDepth 8192 in
theorem segP8d2_len : segP8d2.bytes.length = 0x03c0 := rfl
theorem segP8d2_norel : segP8d2.relocs = [] := rfl
theorem segP8d2_al : Nat.max segP8d2.align 4 % 4 = 0 := rfl
set_option maxRecDepth 65536 in
theorem subslice_p8c (pl : LinkPlacement) :
    CodeAtomLoaded encaps2Atom pl ⊢
      CodeAtomLoaded segP8c (shiftPl pl (pl.atomAddr encaps2Atom.id + 0x1aa0#64)) :=
  codeAtomLoaded_subslice_noRelocs (start := 0x1aa0) (len := 0x0660) rfl (hbnd := by rw [encaps2_bytes_len]; decide)
set_option maxRecDepth 65536 in
theorem subslice_p8d (pl : LinkPlacement) :
    CodeAtomLoaded encaps2Atom pl ⊢
      CodeAtomLoaded segP8d (shiftPl pl (pl.atomAddr encaps2Atom.id + 0x2100#64)) :=
  codeAtomLoaded_subslice_noRelocs (start := 0x2100) (len := 0x0400) rfl (hbnd := by rw [encaps2_bytes_len]; decide)
set_option maxRecDepth 65536 in
theorem subslice_p8d2 (pl : LinkPlacement) :
    CodeAtomLoaded encaps2Atom pl ⊢
      CodeAtomLoaded segP8d2 (shiftPl pl (pl.atomAddr encaps2Atom.id + 0x2500#64)) :=
  codeAtomLoaded_subslice_noRelocs (start := 0x2500) (len := 0x03c0) rfl (hbnd := by rw [encaps2_bytes_len]; decide)

/-! ## 2. Stepping `segP8c` (`p8c1`, `p8c2`) & `segP8d` (`p8d1`, `p8d2`) -/

set_option maxHeartbeats 400000 in
set_option maxRecDepth 262144 in
theorem step_p8c1 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {p : Poly16}
    {rb : MachineRegs} {sp : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = sp) (hsp_al : sp.toNat % 16 = 0)
    (hx8 : rb.x8 = 44629#64)
    (hv0 : rb.simd.v0 = st2 p 16)
    (hv2 : rb.simd.v2 = dup8x16 1024#16)
    (hv3 : rb.simd.v3 = st2 p 17)
    (hv4 : rb.simd.v4 = st2 p 20)
    (hv5 : rb.simd.v5 = dup8x16 20159#16)
    (hv6 : rb.simd.v6 = st2 p 18)
    (hv7 : rb.simd.v7 = st2 p 22)
    (hv9 : rb.simd.v9 = st2 p 15)
    (hv10 : rb.simd.v10 = dup8x16 65365#16)
    (hv11 : rb.simd.v11 = simdSqdmulh8h (simdMul8h (simdSub8h (st2 p 13) (st2 p 9)) (dup8x16 28191#16)) (dup8x16 3329#16))
    (hv12 : rb.simd.v12 = simdSub8h (st1 p 31) (st1 p 29))
    (hv13 : rb.simd.v13 = st2 p 10)
    (hv14 : rb.simd.v14 = st2 p 14)
    (hv15 : rb.simd.v15 = dup8x16 3329#16)
    (hv16 : rb.simd.v16 = st2 p 21)
    (hv17 : rb.simd.v17 = st2 p 27)
    (hv18 : rb.simd.v18 = st2 p 26)
    (hv19 : rb.simd.v19 = st2 p 23)
    (hv20 : rb.simd.v20 = st2 p 28)
    (hv21 : rb.simd.v21 = simdAdd8h (st1 p 31) (st1 p 29))
    (hv22 : rb.simd.v22 = st2 p 11)
    (hv23 : rb.simd.v23 = st3 p 9)
    (hv24 : rb.simd.v24 = simdAdd8h (st2 p 14) (st2 p 10))
    (hv25 : rb.simd.v25 = st3 p 8)
    (hv26 : rb.simd.v26 = simdSshr8h (simdSqdmulh8h (simdSub8h (st2 p 12) (st2 p 8)) (dup8x16 287#16)) 1)
    (hv27 : rb.simd.v27 = dup8x16 28191#16)
    (hv28 : rb.simd.v28 = dup8x16 287#16)
    (hv29 : rb.simd.v29 = simdSub8h (st1 p 30) (st1 p 28))
    (hv30 : rb.simd.v30 = simdSshr8h (simdSqdmulh8h (simdMul8h (simdSub8h (st2 p 12) (st2 p 8)) (dup8x16 28191#16)) (dup8x16 3329#16)) 1)
    (hv31 : rb.simd.v31 = simdSshr8h (simdSqdmulh8h (simdSub8h (st2 p 13) (st2 p 9)) (dup8x16 287#16)) 1)
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = sp →
      rb1.x0 = rb.x0 →
      rb1.x1 = rb.x1 →
      rb1.x2 = rb.x2 →
      rb1.x20 = rb.x20 →
      rb1.x19 = rb.x19 →
      rb1.x24 = rb.x24 ∧ rb1.x25 = rb.x25 ∧ rb1.x26 = rb.x26 ∧ rb1.x27 = rb.x27 →
      rb1.x8 = 14745#64 →
      rb1.simd.v0 = dup8x16 64019#16 →
      rb1.simd.v1 = dup8x16 787#16 →
      rb1.simd.v2 = simdSub8h (st3 p 10) (st3 p 2) →
      rb1.simd.v3 = simdAdd8h (st3 p 9) (st3 p 1) →
      rb1.simd.v5 = simdSshr8h (simdSqdmulh8h (simdSub8h (st2 p 30) (st2 p 26)) (dup8x16 1493#16)) 1 →
      rb1.simd.v6 = simdAdd8h (st3 p 10) (st3 p 2) →
      rb1.simd.v7 = simdAdd8h (st3 p 8) (st3 p 0) →
      rb1.simd.v15 = dup8x16 3329#16 →
      rb1.simd.v16 = simdSshr8h (simdSqdmulh8h (simdMul8h (simdSub8h (st2 p 30) (st2 p 26)) (dup8x16 13525#16)) (dup8x16 3329#16)) 1 →
      rb1.simd.v17 = simdSqdmulh8h (simdSub8h (st2 p 31) (st2 p 27)) (dup8x16 1493#16) →
      rb1.simd.v18 = simdSshr8h (simdAdd8h (simdSqdmulh8h (simdAdd8h (st3 p 8) (st3 p 0)) (dup8x16 20159#16)) (dup8x16 1024#16)) 11 →
      rb1.simd.v19 = simdSub8h (st3 p 8) (st3 p 0) →
      rb1.simd.v20 = simdSqdmulh8h (simdAdd8h (st3 p 9) (st3 p 1)) (dup8x16 20159#16) →
      rb1.simd.v21 = simdSub8h (st3 p 9) (st3 p 1) →
      rb1.simd.v22 = simdMul8h (simdSub8h (st3 p 8) (st3 p 0)) (dup8x16 787#16) →
      rb1.simd.v23 = simdMul8h (simdSub8h (st3 p 9) (st3 p 1)) (dup8x16 787#16) →
      rb1.simd.v25 = st3 p 11 →
      rb1.simd.v27 = st3 p 3 →
      rb1.simd.v28 = simdSshr8h (simdSqdmulh8h (simdMul8h (simdSub8h (st2 p 31) (st2 p 27)) (dup8x16 13525#16)) (dup8x16 3329#16)) 1 →
      rb1.simd.v30 = dup8x16 1024#16 →
      rb1.simd.v31 = dup8x16 20159#16 →
      Reaches onExit (pl.atomAddr segP8c.id + 0x0320#64)
        (CodeAtomLoaded segP8c pl ∗
          regsOwn rb1 ∗
          ptsTo (sp + 0x60#64) .full (leBytes128 (dup8x16 20159#16)) ∗
          ptsTo (sp + 0x70#64) .full (leBytes128 (st2 p 25)) ∗
          ptsTo (sp + 0xa0#64) .full (leBytes128 (st2 p 24)) ∗
          ptsTo (sp + 0xc0#64) .full (leBytes128 (st2 p 19)) ∗
          ptsTo (sp + 0xb70#64) .full (leBytes128 (st3 p 0)) ∗
          ptsTo (sp + 0xb80#64) .full (leBytes128 (st3 p 1)) ∗
          ptsTo (sp + 0xb90#64) .full (leBytes128 (st3 p 2)) ∗
          ptsTo (sp + 0xba0#64) .full (leBytes128 (st3 p 3)) ∗
          ptsTo (sp + 0xbf0#64) .full (leBytes128 (st3 p 8)) ∗
          ptsTo (sp + 0xc00#64) .full (leBytes128 (st3 p 9)) ∗
          ptsTo (sp + 0xc10#64) .full (leBytes128 (st3 p 10)) ∗
          ptsTo (sp + 0xc20#64) .full (leBytes128 (st3 p 11)) ∗
          ptsTo (sp + 0xc30#64) .full (leBytes128 (st3 p 12)) ∗
          ptsTo (sp + 0xc40#64) .full (leBytes128 (st3 p 13)) ∗
          ptsTo (sp + 0xc50#64) .full (leBytes128 (st3 p 14)) ∗
          ptsTo (sp + 0xc60#64) .full (leBytes128 (st3 p 15)) ∗
          ptsTo (sp + 0xc70#64) .full (leBytes128 (st3 p 16)) ∗
          ptsTo (sp + 0xc80#64) .full (leBytes128 (st3 p 17)) ∗
          ptsTo (sp + 0xc90#64) .full (leBytes128 (st3 p 18)) ∗
          ptsTo (sp + 0xca0#64) .full (leBytes128 (st3 p 19)) ∗
          ptsTo (sp + 0xcb0#64) .full (leBytes128 (st3 p 20)) ∗
          ptsTo (sp + 0xcc0#64) .full (leBytes128 (st3 p 21)) ∗
          ptsTo (sp + 0xcd0#64) .full (leBytes128 (st3 p 22)) ∗
          ptsTo (sp + 0xce0#64) .full (leBytes128 (st3 p 23)) ∗
          ptsTo (sp + 0xcf0#64) .full (leBytes128 (st3 p 24)) ∗
          ptsTo (sp + 0xd00#64) .full (leBytes128 (st3 p 25)) ∗
          ptsTo (sp + 0xd10#64) .full (leBytes128 (st3 p 26)) ∗
          ptsTo (sp + 0xd20#64) .full (leBytes128 (st3 p 27)) ∗
          ptsTo (sp + 0xd30#64) .full (leBytes128 (st3 p 28)) ∗
          ptsTo (sp + 0xd40#64) .full (leBytes128 (st3 p 29)) ∗
          R) post) :
    Reaches onExit (pl.atomAddr segP8c.id + 0x0000#64)
      (CodeAtomLoaded segP8c pl ∗
        regsOwn rb ∗
        ptsToUninit (sp + 0x60#64) 16 ∗
        ptsTo (sp + 0x70#64) .full (leBytes128 (st2 p 25)) ∗
        ptsTo (sp + 0xa0#64) .full (leBytes128 (st2 p 24)) ∗
        ptsTo (sp + 0xc0#64) .full (leBytes128 (st2 p 19)) ∗
        ptsTo (sp + 0xb70#64) .full (leBytes128 (st3 p 0)) ∗
        ptsTo (sp + 0xb80#64) .full (leBytes128 (st3 p 1)) ∗
        ptsTo (sp + 0xb90#64) .full (leBytes128 (st3 p 2)) ∗
        ptsTo (sp + 0xba0#64) .full (leBytes128 (st3 p 3)) ∗
        ptsTo (sp + 0xbf0#64) .full (leBytes128 (st2 p 8)) ∗
        ptsTo (sp + 0xc00#64) .full (leBytes128 (st2 p 9)) ∗
        ptsTo (sp + 0xc10#64) .full (leBytes128 (st2 p 10)) ∗
        ptsTo (sp + 0xc20#64) .full (leBytes128 (st2 p 11)) ∗
        ptsTo (sp + 0xc30#64) .full (leBytes128 (st2 p 12)) ∗
        ptsTo (sp + 0xc40#64) .full (leBytes128 (st2 p 13)) ∗
        ptsTo (sp + 0xc50#64) .full (leBytes128 (st2 p 14)) ∗
        ptsTo (sp + 0xc60#64) .full (leBytes128 (st2 p 15)) ∗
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
        ptsTo (sp + 0xd10#64) .full (leBytes128 (st1 p 26)) ∗
        ptsTo (sp + 0xd20#64) .full (leBytes128 (st1 p 27)) ∗
        ptsTo (sp + 0xd30#64) .full (leBytes128 (st1 p 28)) ∗
        ptsTo (sp + 0xd40#64) .full (leBytes128 (st1 p 29)) ∗
        R) post := by
  subst hsp
  sym_encaps2_seg segP8c segP8c_len segP8c_norel segP8c_al to 0x0320
  apply bind_regs2; intro rb1 hrb1
  refine Reaches.mono_pre ?_
    (hcont rb1
      (by subst hrb1; rfl)
      (by subst hrb1; rfl)
      (by subst hrb1; rfl)
      (by subst hrb1; rfl)
      (by subst hrb1; rfl)
      (by subst hrb1; rfl)
      (by subst hrb1; exact ⟨rfl, rfl, rfl, rfl⟩)
      (by subst hrb1; rfl)
      (by subst hrb1; simp +zetaDelta only [dup8x16_trunc64])
      (by subst hrb1; simp +zetaDelta only [dup8x16_trunc64])
      (by subst hrb1; simp +zetaDelta only [hv2, hv5, hv24, simdBarrett8h_eq_mla, st3_10_c])
      (by subst hrb1; simp +zetaDelta only [hv23])
      (by subst hrb1; simp +zetaDelta only [hx8, hv10, hv15, hv18, hv29, dup8x16_trunc64, mont_k8, st2_30])
      (by subst hrb1; simp +zetaDelta only [hv2, hv5, hv24, simdBarrett8h_eq_mla, st3_10_c])
      (by subst hrb1; simp +zetaDelta only [hv25])
      (by subst hrb1; simp +zetaDelta only [hv15])
      (by subst hrb1; simp +zetaDelta only [hx8, hv10, hv15, hv18, hv29, dup8x16_trunc64, mont_k8, st2_30])
      (by subst hrb1; simp +zetaDelta only [hx8, hv10, hv12, hv15, hv17, dup8x16_trunc64, mont_k8, st2_31])
      (by subst hrb1; simp +zetaDelta only [hv5, hv25])
      (by subst hrb1; simp +zetaDelta only [hv25])
      (by subst hrb1; simp +zetaDelta only [hv5, hv23])
      (by subst hrb1; simp +zetaDelta only [hv23])
      (by subst hrb1; simp +zetaDelta only [hv25, dup8x16_trunc64])
      (by subst hrb1; simp +zetaDelta only [hv23, dup8x16_trunc64])
      (by subst hrb1; simp +zetaDelta only [hv2, hv5, hv9, hv22, simdBarrett8h_eq_mla, st3_11_c])
      (by subst hrb1; rfl)
      (by subst hrb1; simp +zetaDelta only [hx8, hv10, hv12, hv15, hv17, dup8x16_trunc64, mont_k8, st2_31])
      (by subst hrb1; rfl)
      (by subst hrb1; simp +zetaDelta only [hv5]))
  simp +zetaDelta only [hx8, hv0, hv2, hv3, hv4, hv5, hv6, hv7, hv9, hv10, hv11, hv12, hv13, hv14, hv15, hv16, hv17, hv18, hv19, hv20, hv21, hv22, hv23, hv24, hv25, hv26, hv27, hv28, hv29, hv30, hv31, dup8x16_trunc64, mont_k8, mont_k6, mont_k5, mont_k4, simdBarrett8h_eq_mla, st2_29_c, st2_30, st2_31, st3_10_c, st3_11_c, st3_12, st3_13, st3_14, st3_15, st3_16_c, st3_17_c, st3_18_c, st3_19_c, st3_20, st3_21, st3_22, st3_23, st3_24_c, st3_25_c, st3_26_c, st3_27_c, st3_28, st3_29]
  sep_frame

set_option maxHeartbeats 400000 in
set_option maxRecDepth 262144 in
theorem step_p8c2 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {p : Poly16}
    {rb : MachineRegs} {sp : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = sp) (hsp_al : sp.toNat % 16 = 0)
    (hx8 : rb.x8 = 14745#64)
    (hv0 : rb.simd.v0 = dup8x16 64019#16)
    (hv1 : rb.simd.v1 = dup8x16 787#16)
    (hv2 : rb.simd.v2 = simdSub8h (st3 p 10) (st3 p 2))
    (hv3 : rb.simd.v3 = simdAdd8h (st3 p 9) (st3 p 1))
    (hv5 : rb.simd.v5 = simdSshr8h (simdSqdmulh8h (simdSub8h (st2 p 30) (st2 p 26)) (dup8x16 1493#16)) 1)
    (hv6 : rb.simd.v6 = simdAdd8h (st3 p 10) (st3 p 2))
    (hv7 : rb.simd.v7 = simdAdd8h (st3 p 8) (st3 p 0))
    (hv15 : rb.simd.v15 = dup8x16 3329#16)
    (hv16 : rb.simd.v16 = simdSshr8h (simdSqdmulh8h (simdMul8h (simdSub8h (st2 p 30) (st2 p 26)) (dup8x16 13525#16)) (dup8x16 3329#16)) 1)
    (hv17 : rb.simd.v17 = simdSqdmulh8h (simdSub8h (st2 p 31) (st2 p 27)) (dup8x16 1493#16))
    (hv18 : rb.simd.v18 = simdSshr8h (simdAdd8h (simdSqdmulh8h (simdAdd8h (st3 p 8) (st3 p 0)) (dup8x16 20159#16)) (dup8x16 1024#16)) 11)
    (hv19 : rb.simd.v19 = simdSub8h (st3 p 8) (st3 p 0))
    (hv20 : rb.simd.v20 = simdSqdmulh8h (simdAdd8h (st3 p 9) (st3 p 1)) (dup8x16 20159#16))
    (hv21 : rb.simd.v21 = simdSub8h (st3 p 9) (st3 p 1))
    (hv22 : rb.simd.v22 = simdMul8h (simdSub8h (st3 p 8) (st3 p 0)) (dup8x16 787#16))
    (hv23 : rb.simd.v23 = simdMul8h (simdSub8h (st3 p 9) (st3 p 1)) (dup8x16 787#16))
    (hv25 : rb.simd.v25 = st3 p 11)
    (hv27 : rb.simd.v27 = st3 p 3)
    (hv28 : rb.simd.v28 = simdSshr8h (simdSqdmulh8h (simdMul8h (simdSub8h (st2 p 31) (st2 p 27)) (dup8x16 13525#16)) (dup8x16 3329#16)) 1)
    (hv30 : rb.simd.v30 = dup8x16 1024#16)
    (hv31 : rb.simd.v31 = dup8x16 20159#16)
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = sp →
      rb1.x0 = rb.x0 →
      rb1.x1 = rb.x1 →
      rb1.x2 = rb.x2 →
      rb1.x20 = rb.x20 →
      rb1.x19 = rb.x19 →
      rb1.x24 = rb.x24 ∧ rb1.x25 = rb.x25 ∧ rb1.x26 = rb.x26 ∧ rb1.x27 = rb.x27 →
      rb1.x8 = 31498#64 →
      rb1.simd.v0 = dup8x16 65177#16 →
      rb1.simd.v1 = dup8x16 14745#16 →
      rb1.simd.v2 = simdAdd8h (st3 p 30) (st3 p 22) →
      rb1.simd.v4 = simdAdd8h (st3 p 31) (st3 p 23) →
      rb1.simd.v5 = simdSshr8h (simdSqdmulh8h (simdMul8h (simdSub8h (st3 p 27) (st3 p 19)) (dup8x16 14745#16)) (dup8x16 3329#16)) 1 →
      rb1.simd.v6 = simdAdd8h (st3 p 29) (st3 p 21) →
      rb1.simd.v7 = simdAdd8h (st3 p 28) (st3 p 20) →
      rb1.simd.v15 = dup8x16 3329#16 →
      rb1.simd.v17 = simdSub8h (st3 p 28) (st3 p 20) →
      rb1.simd.v18 = simdSshr8h (simdAdd8h (simdSqdmulh8h (simdAdd8h (st3 p 28) (st3 p 20)) (dup8x16 20159#16)) (dup8x16 1024#16)) 11 →
      rb1.simd.v19 = simdSub8h (st3 p 29) (st3 p 21) →
      rb1.simd.v20 = simdSshr8h (simdAdd8h (simdSqdmulh8h (simdAdd8h (st3 p 29) (st3 p 21)) (dup8x16 20159#16)) (dup8x16 1024#16)) 11 →
      rb1.simd.v21 = simdSqdmulh8h (simdMul8h (simdSub8h (st3 p 28) (st3 p 20)) (dup8x16 14745#16)) (dup8x16 3329#16) →
      rb1.simd.v22 = simdMul8h (simdSub8h (st3 p 29) (st3 p 21)) (dup8x16 14745#16) →
      rb1.simd.v23 = st3 p 22 →
      rb1.simd.v24 = st3 p 31 →
      rb1.simd.v25 = st3 p 30 →
      rb1.simd.v26 = simdSshr8h (simdSqdmulh8h (simdSub8h (st3 p 27) (st3 p 19)) (dup8x16 65177#16)) 1 →
      rb1.simd.v27 = st3 p 23 →
      rb1.simd.v29 = dup8x16 1024#16 →
      rb1.simd.v30 = dup8x16 62207#16 →
      rb1.simd.v31 = dup8x16 20159#16 →
      Reaches onExit (pl.atomAddr segP8c.id + 0x0660#64)
        (CodeAtomLoaded segP8c pl ∗
          regsOwn rb1 ∗
          ptsTo (sp + 0xb70#64) .full (leBytes128 (st4 p 0)) ∗
          ptsTo (sp + 0xb80#64) .full (leBytes128 (st4 p 1)) ∗
          ptsTo (sp + 0xb90#64) .full (leBytes128 (st4 p 2)) ∗
          ptsTo (sp + 0xba0#64) .full (leBytes128 (st4 p 3)) ∗
          ptsTo (sp + 0xbb0#64) .full (leBytes128 (st4 p 4)) ∗
          ptsTo (sp + 0xbc0#64) .full (leBytes128 (st4 p 5)) ∗
          ptsTo (sp + 0xbd0#64) .full (leBytes128 (st4 p 6)) ∗
          ptsTo (sp + 0xbe0#64) .full (leBytes128 (st4 p 7)) ∗
          ptsTo (sp + 0xbf0#64) .full (leBytes128 (st4 p 8)) ∗
          ptsTo (sp + 0xc00#64) .full (leBytes128 (st4 p 9)) ∗
          ptsTo (sp + 0xc10#64) .full (leBytes128 (st4 p 10)) ∗
          ptsTo (sp + 0xc20#64) .full (leBytes128 (st4 p 11)) ∗
          ptsTo (sp + 0xc30#64) .full (leBytes128 (st4 p 12)) ∗
          ptsTo (sp + 0xc40#64) .full (leBytes128 (st4 p 13)) ∗
          ptsTo (sp + 0xc50#64) .full (leBytes128 (st4 p 14)) ∗
          ptsTo (sp + 0xc60#64) .full (leBytes128 (st4 p 15)) ∗
          ptsTo (sp + 0xc70#64) .full (leBytes128 (st4 p 16)) ∗
          ptsTo (sp + 0xc80#64) .full (leBytes128 (st4 p 17)) ∗
          ptsTo (sp + 0xc90#64) .full (leBytes128 (st4 p 18)) ∗
          ptsTo (sp + 0xca0#64) .full (leBytes128 (st4 p 19)) ∗
          ptsTo (sp + 0xcb0#64) .full (leBytes128 (st3 p 20)) ∗
          ptsTo (sp + 0xcc0#64) .full (leBytes128 (st3 p 21)) ∗
          ptsTo (sp + 0xcd0#64) .full (leBytes128 (st3 p 22)) ∗
          ptsTo (sp + 0xce0#64) .full (leBytes128 (st3 p 23)) ∗
          ptsTo (sp + 0xcf0#64) .full (leBytes128 (st4 p 24)) ∗
          ptsTo (sp + 0xd00#64) .full (leBytes128 (st4 p 25)) ∗
          ptsTo (sp + 0xd10#64) .full (leBytes128 (st4 p 26)) ∗
          ptsTo (sp + 0xd20#64) .full (leBytes128 (st3 p 27)) ∗
          ptsTo (sp + 0xd30#64) .full (leBytes128 (st3 p 28)) ∗
          ptsTo (sp + 0xd40#64) .full (leBytes128 (st3 p 29)) ∗
          ptsTo (sp + 0xd50#64) .full (leBytes128 (st3 p 30)) ∗
          ptsTo (sp + 0xd60#64) .full (leBytes128 (st3 p 31)) ∗
          R) post) :
    Reaches onExit (pl.atomAddr segP8c.id + 0x0320#64)
      (CodeAtomLoaded segP8c pl ∗
        regsOwn rb ∗
        ptsTo (sp + 0xb70#64) .full (leBytes128 (st3 p 0)) ∗
        ptsTo (sp + 0xb80#64) .full (leBytes128 (st3 p 1)) ∗
        ptsTo (sp + 0xb90#64) .full (leBytes128 (st3 p 2)) ∗
        ptsTo (sp + 0xba0#64) .full (leBytes128 (st3 p 3)) ∗
        ptsTo (sp + 0xbb0#64) .full (leBytes128 (st3 p 4)) ∗
        ptsTo (sp + 0xbc0#64) .full (leBytes128 (st3 p 5)) ∗
        ptsTo (sp + 0xbd0#64) .full (leBytes128 (st3 p 6)) ∗
        ptsTo (sp + 0xbe0#64) .full (leBytes128 (st3 p 7)) ∗
        ptsTo (sp + 0xbf0#64) .full (leBytes128 (st3 p 8)) ∗
        ptsTo (sp + 0xc00#64) .full (leBytes128 (st3 p 9)) ∗
        ptsTo (sp + 0xc10#64) .full (leBytes128 (st3 p 10)) ∗
        ptsTo (sp + 0xc20#64) .full (leBytes128 (st3 p 11)) ∗
        ptsTo (sp + 0xc30#64) .full (leBytes128 (st3 p 12)) ∗
        ptsTo (sp + 0xc40#64) .full (leBytes128 (st3 p 13)) ∗
        ptsTo (sp + 0xc50#64) .full (leBytes128 (st3 p 14)) ∗
        ptsTo (sp + 0xc60#64) .full (leBytes128 (st3 p 15)) ∗
        ptsTo (sp + 0xc70#64) .full (leBytes128 (st3 p 16)) ∗
        ptsTo (sp + 0xc80#64) .full (leBytes128 (st3 p 17)) ∗
        ptsTo (sp + 0xc90#64) .full (leBytes128 (st3 p 18)) ∗
        ptsTo (sp + 0xca0#64) .full (leBytes128 (st3 p 19)) ∗
        ptsTo (sp + 0xcb0#64) .full (leBytes128 (st3 p 20)) ∗
        ptsTo (sp + 0xcc0#64) .full (leBytes128 (st3 p 21)) ∗
        ptsTo (sp + 0xcd0#64) .full (leBytes128 (st3 p 22)) ∗
        ptsTo (sp + 0xce0#64) .full (leBytes128 (st3 p 23)) ∗
        ptsTo (sp + 0xcf0#64) .full (leBytes128 (st3 p 24)) ∗
        ptsTo (sp + 0xd00#64) .full (leBytes128 (st3 p 25)) ∗
        ptsTo (sp + 0xd10#64) .full (leBytes128 (st3 p 26)) ∗
        ptsTo (sp + 0xd20#64) .full (leBytes128 (st3 p 27)) ∗
        ptsTo (sp + 0xd30#64) .full (leBytes128 (st3 p 28)) ∗
        ptsTo (sp + 0xd40#64) .full (leBytes128 (st3 p 29)) ∗
        ptsTo (sp + 0xd50#64) .full (leBytes128 (st1 p 30)) ∗
        ptsTo (sp + 0xd60#64) .full (leBytes128 (st1 p 31)) ∗
        R) post := by
  subst hsp
  sym_encaps2_seg segP8c segP8c_len segP8c_norel segP8c_al to 0x0660
  apply bind_regs2; intro rb1 hrb1
  refine Reaches.mono_pre ?_
    (hcont rb1
      (by subst hrb1; rfl)
      (by subst hrb1; rfl)
      (by subst hrb1; rfl)
      (by subst hrb1; rfl)
      (by subst hrb1; rfl)
      (by subst hrb1; rfl)
      (by subst hrb1; exact ⟨rfl, rfl, rfl, rfl⟩)
      (by subst hrb1; rfl)
      (by subst hrb1; simp +zetaDelta only [dup8x16_trunc64])
      (by subst hrb1; simp +zetaDelta only [hx8, dup8x16_trunc64])
      (by subst hrb1; simp +zetaDelta only [hv5, hv16, mont_k4, st3_30])
      (by subst hrb1; simp +zetaDelta only [hv17, hv28, mont_k4, st3_31])
      (by subst hrb1; simp +zetaDelta only [hx8, hv15, dup8x16_trunc64])
      (by subst hrb1; rfl)
      (by subst hrb1; rfl)
      (by subst hrb1; simp +zetaDelta only [hv15])
      (by subst hrb1; rfl)
      (by subst hrb1; simp +zetaDelta only [hv31])
      (by subst hrb1; rfl)
      (by subst hrb1; simp +zetaDelta only [hv31])
      (by subst hrb1; simp +zetaDelta only [hx8, hv15, dup8x16_trunc64])
      (by subst hrb1; simp +zetaDelta only [hx8, dup8x16_trunc64])
      (by subst hrb1; rfl)
      (by subst hrb1; simp +zetaDelta only [hv17, hv28, mont_k4, st3_31])
      (by subst hrb1; simp +zetaDelta only [hv5, hv16, mont_k4, st3_30])
      (by subst hrb1; simp +zetaDelta only [dup8x16_trunc64])
      (by subst hrb1; rfl)
      (by subst hrb1; rfl)
      (by subst hrb1; rfl)
      (by subst hrb1; simp +zetaDelta only [hv31]))
  simp +zetaDelta only [hx8, hv0, hv1, hv2, hv3, hv5, hv6, hv7, hv15, hv16, hv17, hv18, hv19, hv20, hv21, hv22, hv23, hv25, hv27, hv28, hv30, hv31, dup8x16_trunc64, mont_k4, mont_k3, mont_k2, simdBarrett8h_eq_mla, st3_30, st3_31, st4_0_c, st4_10, st4_11, st4_12, st4_13, st4_14, st4_15, st4_16_c, st4_17_c, st4_18_c, st4_19_c, st4_1_c, st4_24, st4_25, st4_26, st4_2_c, st4_3_c, st4_4_c, st4_5_c, st4_6_c, st4_7_c, st4_8, st4_9]
  sep_frame

set_option maxHeartbeats 400000 in
set_option maxRecDepth 262144 in
theorem step_p8d1 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {p : Poly16}
    {rb : MachineRegs} {sp : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = sp) (hsp_al : sp.toNat % 16 = 0)
    (hx8 : rb.x8 = 31498#64)
    (hv0 : rb.simd.v0 = dup8x16 65177#16)
    (hv1 : rb.simd.v1 = dup8x16 14745#16)
    (hv2 : rb.simd.v2 = simdAdd8h (st3 p 30) (st3 p 22))
    (hv4 : rb.simd.v4 = simdAdd8h (st3 p 31) (st3 p 23))
    (hv5 : rb.simd.v5 = simdSshr8h (simdSqdmulh8h (simdMul8h (simdSub8h (st3 p 27) (st3 p 19)) (dup8x16 14745#16)) (dup8x16 3329#16)) 1)
    (hv6 : rb.simd.v6 = simdAdd8h (st3 p 29) (st3 p 21))
    (hv7 : rb.simd.v7 = simdAdd8h (st3 p 28) (st3 p 20))
    (hv15 : rb.simd.v15 = dup8x16 3329#16)
    (hv17 : rb.simd.v17 = simdSub8h (st3 p 28) (st3 p 20))
    (hv18 : rb.simd.v18 = simdSshr8h (simdAdd8h (simdSqdmulh8h (simdAdd8h (st3 p 28) (st3 p 20)) (dup8x16 20159#16)) (dup8x16 1024#16)) 11)
    (hv19 : rb.simd.v19 = simdSub8h (st3 p 29) (st3 p 21))
    (hv20 : rb.simd.v20 = simdSshr8h (simdAdd8h (simdSqdmulh8h (simdAdd8h (st3 p 29) (st3 p 21)) (dup8x16 20159#16)) (dup8x16 1024#16)) 11)
    (hv21 : rb.simd.v21 = simdSqdmulh8h (simdMul8h (simdSub8h (st3 p 28) (st3 p 20)) (dup8x16 14745#16)) (dup8x16 3329#16))
    (hv22 : rb.simd.v22 = simdMul8h (simdSub8h (st3 p 29) (st3 p 21)) (dup8x16 14745#16))
    (hv23 : rb.simd.v23 = st3 p 22)
    (hv24 : rb.simd.v24 = st3 p 31)
    (hv25 : rb.simd.v25 = st3 p 30)
    (hv26 : rb.simd.v26 = simdSshr8h (simdSqdmulh8h (simdSub8h (st3 p 27) (st3 p 19)) (dup8x16 65177#16)) 1)
    (hv27 : rb.simd.v27 = st3 p 23)
    (hv29 : rb.simd.v29 = dup8x16 1024#16)
    (hv30 : rb.simd.v30 = dup8x16 62207#16)
    (hv31 : rb.simd.v31 = dup8x16 20159#16)
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = sp →
      rb1.x0 = rb.x0 →
      rb1.x1 = rb.x1 →
      rb1.x2 = rb.x2 →
      rb1.x20 = rb.x20 →
      rb1.x19 = rb.x19 →
      rb1.x24 = rb.x24 ∧ rb1.x25 = rb.x25 ∧ rb1.x26 = rb.x26 ∧ rb1.x27 = rb.x27 →
      rb1.simd.v0 = dup8x16 64778#16 →
      rb1.simd.v1 = dup8x16 31498#16 →
      rb1.simd.v4 = simdAdd8h (st4 p 28) (st4 p 12) →
      rb1.simd.v5 = simdAdd8h (st4 p 29) (st4 p 13) →
      rb1.simd.v6 = simdAdd8h (st4 p 30) (st4 p 14) →
      rb1.simd.v7 = simdAdd8h (st4 p 31) (st4 p 15) →
      rb1.simd.v15 = dup8x16 3329#16 →
      rb1.simd.v16 = simdSshr8h (simdSqdmulh8h (simdMul8h (simdSub8h (st4 p 27) (st4 p 11)) (dup8x16 31498#16)) (dup8x16 3329#16)) 1 →
      rb1.simd.v17 = simdAdd8h (simdSqdmulh8h (simdAdd8h (st4 p 28) (st4 p 12)) (dup8x16 20159#16)) (dup8x16 1024#16) →
      rb1.simd.v18 = simdSshr8h (simdSqdmulh8h (simdSub8h (st4 p 27) (st4 p 11)) (dup8x16 64778#16)) 1 →
      rb1.simd.v19 = simdSqdmulh8h (simdSub8h (st4 p 28) (st4 p 12)) (dup8x16 64778#16) →
      rb1.simd.v20 = simdAdd8h (simdSqdmulh8h (simdAdd8h (st4 p 29) (st4 p 13)) (dup8x16 20159#16)) (dup8x16 1024#16) →
      rb1.simd.v21 = st4 p 14 →
      rb1.simd.v22 = st4 p 31 →
      rb1.simd.v23 = simdSub8h (st4 p 29) (st4 p 13) →
      rb1.simd.v24 = st4 p 30 →
      rb1.simd.v25 = st4 p 15 →
      rb1.simd.v26 = st5 p 26 →
      rb1.simd.v27 = simdMul8h (simdSub8h (st4 p 28) (st4 p 12)) (dup8x16 31498#16) →
      rb1.simd.v29 = dup8x16 1024#16 →
      rb1.simd.v30 = dup8x16 62207#16 →
      rb1.simd.v31 = dup8x16 20159#16 →
      Reaches onExit (pl.atomAddr segP8d.id + 0x0400#64)
        (CodeAtomLoaded segP8d pl ∗
          regsOwn rb1 ∗
          ptsTo (sp + 0xb70#64) .full (leBytes128 (st5 p 0)) ∗
          ptsTo (sp + 0xb80#64) .full (leBytes128 (st5 p 1)) ∗
          ptsTo (sp + 0xb90#64) .full (leBytes128 (st5 p 2)) ∗
          ptsTo (sp + 0xba0#64) .full (leBytes128 (st5 p 3)) ∗
          ptsTo (sp + 0xbb0#64) .full (leBytes128 (st5 p 4)) ∗
          ptsTo (sp + 0xbc0#64) .full (leBytes128 (st5 p 5)) ∗
          ptsTo (sp + 0xbd0#64) .full (leBytes128 (st5 p 6)) ∗
          ptsTo (sp + 0xbe0#64) .full (leBytes128 (st5 p 7)) ∗
          ptsTo (sp + 0xbf0#64) .full (leBytes128 (st5 p 8)) ∗
          ptsTo (sp + 0xc00#64) .full (leBytes128 (st5 p 9)) ∗
          ptsTo (sp + 0xc10#64) .full (leBytes128 (st5 p 10)) ∗
          ptsTo (sp + 0xc20#64) .full (leBytes128 (st5 p 11)) ∗
          ptsTo (sp + 0xc30#64) .full (leBytes128 (st4 p 12)) ∗
          ptsTo (sp + 0xc40#64) .full (leBytes128 (st4 p 13)) ∗
          ptsTo (sp + 0xc50#64) .full (leBytes128 (st4 p 14)) ∗
          ptsTo (sp + 0xc60#64) .full (leBytes128 (st4 p 15)) ∗
          ptsTo (sp + 0xc70#64) .full (leBytes128 (st5 p 16)) ∗
          ptsTo (sp + 0xc80#64) .full (leBytes128 (st5 p 17)) ∗
          ptsTo (sp + 0xc90#64) .full (leBytes128 (st5 p 18)) ∗
          ptsTo (sp + 0xca0#64) .full (leBytes128 (st5 p 19)) ∗
          ptsTo (sp + 0xcb0#64) .full (leBytes128 (st5 p 20)) ∗
          ptsTo (sp + 0xcc0#64) .full (leBytes128 (st5 p 21)) ∗
          ptsTo (sp + 0xcd0#64) .full (leBytes128 (st5 p 22)) ∗
          ptsTo (sp + 0xce0#64) .full (leBytes128 (st5 p 23)) ∗
          ptsTo (sp + 0xcf0#64) .full (leBytes128 (st5 p 24)) ∗
          ptsTo (sp + 0xd00#64) .full (leBytes128 (st5 p 25)) ∗
          ptsTo (sp + 0xd10#64) .full (leBytes128 (st4 p 26)) ∗
          ptsTo (sp + 0xd20#64) .full (leBytes128 (st4 p 27)) ∗
          ptsTo (sp + 0xd30#64) .full (leBytes128 (st4 p 28)) ∗
          ptsTo (sp + 0xd40#64) .full (leBytes128 (st4 p 29)) ∗
          ptsTo (sp + 0xd50#64) .full (leBytes128 (st4 p 30)) ∗
          ptsTo (sp + 0xd60#64) .full (leBytes128 (st4 p 31)) ∗
          R) post) :
    Reaches onExit (pl.atomAddr segP8d.id + 0x0000#64)
      (CodeAtomLoaded segP8d pl ∗
        regsOwn rb ∗
        ptsTo (sp + 0xb70#64) .full (leBytes128 (st4 p 0)) ∗
        ptsTo (sp + 0xb80#64) .full (leBytes128 (st4 p 1)) ∗
        ptsTo (sp + 0xb90#64) .full (leBytes128 (st4 p 2)) ∗
        ptsTo (sp + 0xba0#64) .full (leBytes128 (st4 p 3)) ∗
        ptsTo (sp + 0xbb0#64) .full (leBytes128 (st4 p 4)) ∗
        ptsTo (sp + 0xbc0#64) .full (leBytes128 (st4 p 5)) ∗
        ptsTo (sp + 0xbd0#64) .full (leBytes128 (st4 p 6)) ∗
        ptsTo (sp + 0xbe0#64) .full (leBytes128 (st4 p 7)) ∗
        ptsTo (sp + 0xbf0#64) .full (leBytes128 (st4 p 8)) ∗
        ptsTo (sp + 0xc00#64) .full (leBytes128 (st4 p 9)) ∗
        ptsTo (sp + 0xc10#64) .full (leBytes128 (st4 p 10)) ∗
        ptsTo (sp + 0xc20#64) .full (leBytes128 (st4 p 11)) ∗
        ptsTo (sp + 0xc30#64) .full (leBytes128 (st4 p 12)) ∗
        ptsTo (sp + 0xc40#64) .full (leBytes128 (st4 p 13)) ∗
        ptsTo (sp + 0xc50#64) .full (leBytes128 (st4 p 14)) ∗
        ptsTo (sp + 0xc60#64) .full (leBytes128 (st4 p 15)) ∗
        ptsTo (sp + 0xc70#64) .full (leBytes128 (st4 p 16)) ∗
        ptsTo (sp + 0xc80#64) .full (leBytes128 (st4 p 17)) ∗
        ptsTo (sp + 0xc90#64) .full (leBytes128 (st4 p 18)) ∗
        ptsTo (sp + 0xca0#64) .full (leBytes128 (st4 p 19)) ∗
        ptsTo (sp + 0xcb0#64) .full (leBytes128 (st3 p 20)) ∗
        ptsTo (sp + 0xcc0#64) .full (leBytes128 (st3 p 21)) ∗
        ptsTo (sp + 0xcd0#64) .full (leBytes128 (st3 p 22)) ∗
        ptsTo (sp + 0xce0#64) .full (leBytes128 (st3 p 23)) ∗
        ptsTo (sp + 0xcf0#64) .full (leBytes128 (st4 p 24)) ∗
        ptsTo (sp + 0xd00#64) .full (leBytes128 (st4 p 25)) ∗
        ptsTo (sp + 0xd10#64) .full (leBytes128 (st4 p 26)) ∗
        ptsTo (sp + 0xd20#64) .full (leBytes128 (st3 p 27)) ∗
        ptsTo (sp + 0xd30#64) .full (leBytes128 (st3 p 28)) ∗
        ptsTo (sp + 0xd40#64) .full (leBytes128 (st3 p 29)) ∗
        ptsTo (sp + 0xd50#64) .full (leBytes128 (st3 p 30)) ∗
        ptsTo (sp + 0xd60#64) .full (leBytes128 (st3 p 31)) ∗
        R) post := by
  subst hsp
  sym_encaps2_seg segP8d segP8d_len segP8d_norel segP8d_al to 0x0400
  apply bind_regs2; intro rb1 hrb1
  refine Reaches.mono_pre ?_
    (hcont rb1
      (by subst hrb1; rfl)
      (by subst hrb1; rfl)
      (by subst hrb1; rfl)
      (by subst hrb1; rfl)
      (by subst hrb1; rfl)
      (by subst hrb1; rfl)
      (by subst hrb1; exact ⟨rfl, rfl, rfl, rfl⟩)
      (by subst hrb1; simp +zetaDelta only [dup8x16_trunc64])
      (by subst hrb1; simp +zetaDelta only [hx8, dup8x16_trunc64])
      (by subst hrb1; simp +zetaDelta only [hv0, hv17, hv21, mont_k2, st4_28])
      (by subst hrb1; simp +zetaDelta only [hv0, hv15, hv19, hv22, mont_k2, st4_29])
      (by subst hrb1; simp +zetaDelta only [hv0, hv1, hv15, hv23, hv25, mont_k2, st4_30])
      (by subst hrb1; simp +zetaDelta only [hv0, hv1, hv15, hv24, hv27, mont_k2, st4_31])
      (by subst hrb1; simp +zetaDelta only [hv15])
      (by subst hrb1; simp +zetaDelta only [hx8, hv5, hv15, hv26, dup8x16_trunc64, mont_k2, st4_27])
      (by subst hrb1; simp +zetaDelta only [hv0, hv17, hv21, hv29, hv31, mont_k2, st4_28])
      (by subst hrb1; simp +zetaDelta only [hv5, hv26, dup8x16_trunc64, mont_k2, st4_27])
      (by subst hrb1; simp +zetaDelta only [hv0, hv17, hv21, dup8x16_trunc64, mont_k2, st4_28])
      (by subst hrb1; simp +zetaDelta only [hv0, hv15, hv19, hv22, hv29, hv31, mont_k2, st4_29])
      (by subst hrb1; rfl)
      (by subst hrb1; simp +zetaDelta only [hv0, hv1, hv15, hv24, hv27, mont_k2, st4_31])
      (by subst hrb1; simp +zetaDelta only [hv0, hv15, hv19, hv22, mont_k2, st4_29])
      (by subst hrb1; simp +zetaDelta only [hv0, hv1, hv15, hv23, hv25, mont_k2, st4_30])
      (by subst hrb1; rfl)
      (by subst hrb1; simp +zetaDelta only [hx8, hv15, dup8x16_trunc64, mont_k1, st5_26])
      (by subst hrb1; simp +zetaDelta only [hx8, hv0, hv17, hv21, dup8x16_trunc64, mont_k2, st4_28])
      (by subst hrb1; simp +zetaDelta only [hv29])
      (by subst hrb1; simp +zetaDelta only [hv30])
      (by subst hrb1; simp +zetaDelta only [hv31]))
  simp +zetaDelta only [hx8, hv0, hv1, hv2, hv4, hv5, hv6, hv7, hv15, hv17, hv18, hv19, hv20, hv21, hv22, hv23, hv24, hv25, hv26, hv27, hv29, hv30, hv31, dup8x16_trunc64, mont_k2, mont_k1, simdBarrett8h_eq_mla, st4_20_c, st4_21_c, st4_22_c, st4_23_c, st4_27, st4_28, st4_29, st4_30, st4_31, st5_0_c, st5_10_c, st5_11_c, st5_16, st5_17, st5_18, st5_19, st5_1_c, st5_20, st5_21, st5_22, st5_23, st5_24, st5_25, st5_2_c, st5_3_c, st5_4_c, st5_5_c, st5_6_c, st5_7_c, st5_8_c, st5_9_c]
  sep_frame

set_option maxHeartbeats 400000 in
set_option maxRecDepth 262144 in
theorem step_p8d2 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {p : Poly16}
    {rb : MachineRegs} {sp : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = sp) (hsp_al : sp.toNat % 16 = 0)
    (hv0 : rb.simd.v0 = dup8x16 64778#16)
    (hv1 : rb.simd.v1 = dup8x16 31498#16)
    (hv4 : rb.simd.v4 = simdAdd8h (st4 p 28) (st4 p 12))
    (hv5 : rb.simd.v5 = simdAdd8h (st4 p 29) (st4 p 13))
    (hv6 : rb.simd.v6 = simdAdd8h (st4 p 30) (st4 p 14))
    (hv7 : rb.simd.v7 = simdAdd8h (st4 p 31) (st4 p 15))
    (hv15 : rb.simd.v15 = dup8x16 3329#16)
    (hv16 : rb.simd.v16 = simdSshr8h (simdSqdmulh8h (simdMul8h (simdSub8h (st4 p 27) (st4 p 11)) (dup8x16 31498#16)) (dup8x16 3329#16)) 1)
    (hv17 : rb.simd.v17 = simdAdd8h (simdSqdmulh8h (simdAdd8h (st4 p 28) (st4 p 12)) (dup8x16 20159#16)) (dup8x16 1024#16))
    (hv18 : rb.simd.v18 = simdSshr8h (simdSqdmulh8h (simdSub8h (st4 p 27) (st4 p 11)) (dup8x16 64778#16)) 1)
    (hv19 : rb.simd.v19 = simdSqdmulh8h (simdSub8h (st4 p 28) (st4 p 12)) (dup8x16 64778#16))
    (hv20 : rb.simd.v20 = simdAdd8h (simdSqdmulh8h (simdAdd8h (st4 p 29) (st4 p 13)) (dup8x16 20159#16)) (dup8x16 1024#16))
    (hv21 : rb.simd.v21 = st4 p 14)
    (hv22 : rb.simd.v22 = st4 p 31)
    (hv23 : rb.simd.v23 = simdSub8h (st4 p 29) (st4 p 13))
    (hv24 : rb.simd.v24 = st4 p 30)
    (hv25 : rb.simd.v25 = st4 p 15)
    (hv26 : rb.simd.v26 = st5 p 26)
    (hv27 : rb.simd.v27 = simdMul8h (simdSub8h (st4 p 28) (st4 p 12)) (dup8x16 31498#16))
    (hv29 : rb.simd.v29 = dup8x16 1024#16)
    (hv30 : rb.simd.v30 = dup8x16 62207#16)
    (hv31 : rb.simd.v31 = dup8x16 20159#16)
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = sp →
      rb1.x0 = rb.x0 →
      rb1.x1 = rb.x1 →
      rb1.x2 = rb.x2 →
      rb1.x20 = rb.x20 →
      rb1.x19 = rb.x19 →
      rb1.x24 = rb.x24 ∧ rb1.x25 = rb.x25 ∧ rb1.x26 = rb.x26 ∧ rb1.x27 = rb.x27 →
      Reaches onExit (pl.atomAddr segP8d2.id + 0x03c0#64)
        (CodeAtomLoaded segP8d2 pl ∗
          regsOwn rb1 ∗
          ptsTo (sp + 0xb70#64) .full (leBytes128 (stOut p 0)) ∗
          ptsTo (sp + 0xb80#64) .full (leBytes128 (stOut p 1)) ∗
          ptsTo (sp + 0xb90#64) .full (leBytes128 (stOut p 2)) ∗
          ptsTo (sp + 0xba0#64) .full (leBytes128 (stOut p 3)) ∗
          ptsTo (sp + 0xbb0#64) .full (leBytes128 (stOut p 4)) ∗
          ptsTo (sp + 0xbc0#64) .full (leBytes128 (stOut p 5)) ∗
          ptsTo (sp + 0xbd0#64) .full (leBytes128 (stOut p 6)) ∗
          ptsTo (sp + 0xbe0#64) .full (leBytes128 (stOut p 7)) ∗
          ptsTo (sp + 0xbf0#64) .full (leBytes128 (stOut p 8)) ∗
          ptsTo (sp + 0xc00#64) .full (leBytes128 (stOut p 9)) ∗
          ptsTo (sp + 0xc10#64) .full (leBytes128 (stOut p 10)) ∗
          ptsTo (sp + 0xc20#64) .full (leBytes128 (stOut p 11)) ∗
          ptsTo (sp + 0xc30#64) .full (leBytes128 (stOut p 12)) ∗
          ptsTo (sp + 0xc40#64) .full (leBytes128 (stOut p 13)) ∗
          ptsTo (sp + 0xc50#64) .full (leBytes128 (stOut p 14)) ∗
          ptsTo (sp + 0xc60#64) .full (leBytes128 (stOut p 15)) ∗
          ptsTo (sp + 0xc70#64) .full (leBytes128 (stOut p 16)) ∗
          ptsTo (sp + 0xc80#64) .full (leBytes128 (stOut p 17)) ∗
          ptsTo (sp + 0xc90#64) .full (leBytes128 (stOut p 18)) ∗
          ptsTo (sp + 0xca0#64) .full (leBytes128 (stOut p 19)) ∗
          ptsTo (sp + 0xcb0#64) .full (leBytes128 (stOut p 20)) ∗
          ptsTo (sp + 0xcc0#64) .full (leBytes128 (stOut p 21)) ∗
          ptsTo (sp + 0xcd0#64) .full (leBytes128 (stOut p 22)) ∗
          ptsTo (sp + 0xce0#64) .full (leBytes128 (stOut p 23)) ∗
          ptsTo (sp + 0xcf0#64) .full (leBytes128 (stOut p 24)) ∗
          ptsTo (sp + 0xd00#64) .full (leBytes128 (stOut p 25)) ∗
          ptsTo (sp + 0xd10#64) .full (leBytes128 (stOut p 26)) ∗
          ptsTo (sp + 0xd20#64) .full (leBytes128 (stOut p 27)) ∗
          ptsTo (sp + 0xd30#64) .full (leBytes128 (stOut p 28)) ∗
          ptsTo (sp + 0xd40#64) .full (leBytes128 (stOut p 29)) ∗
          ptsTo (sp + 0xd50#64) .full (leBytes128 (stOut p 30)) ∗
          ptsTo (sp + 0xd60#64) .full (leBytes128 (stOut p 31)) ∗
          R) post) :
    Reaches onExit (pl.atomAddr segP8d2.id + 0x0000#64)
      (CodeAtomLoaded segP8d2 pl ∗
        regsOwn rb ∗
        ptsTo (sp + 0xb70#64) .full (leBytes128 (st5 p 0)) ∗
        ptsTo (sp + 0xb80#64) .full (leBytes128 (st5 p 1)) ∗
        ptsTo (sp + 0xb90#64) .full (leBytes128 (st5 p 2)) ∗
        ptsTo (sp + 0xba0#64) .full (leBytes128 (st5 p 3)) ∗
        ptsTo (sp + 0xbb0#64) .full (leBytes128 (st5 p 4)) ∗
        ptsTo (sp + 0xbc0#64) .full (leBytes128 (st5 p 5)) ∗
        ptsTo (sp + 0xbd0#64) .full (leBytes128 (st5 p 6)) ∗
        ptsTo (sp + 0xbe0#64) .full (leBytes128 (st5 p 7)) ∗
        ptsTo (sp + 0xbf0#64) .full (leBytes128 (st5 p 8)) ∗
        ptsTo (sp + 0xc00#64) .full (leBytes128 (st5 p 9)) ∗
        ptsTo (sp + 0xc10#64) .full (leBytes128 (st5 p 10)) ∗
        ptsTo (sp + 0xc20#64) .full (leBytes128 (st5 p 11)) ∗
        ptsTo (sp + 0xc30#64) .full (leBytes128 (st4 p 12)) ∗
        ptsTo (sp + 0xc40#64) .full (leBytes128 (st4 p 13)) ∗
        ptsTo (sp + 0xc50#64) .full (leBytes128 (st4 p 14)) ∗
        ptsTo (sp + 0xc60#64) .full (leBytes128 (st4 p 15)) ∗
        ptsTo (sp + 0xc70#64) .full (leBytes128 (st5 p 16)) ∗
        ptsTo (sp + 0xc80#64) .full (leBytes128 (st5 p 17)) ∗
        ptsTo (sp + 0xc90#64) .full (leBytes128 (st5 p 18)) ∗
        ptsTo (sp + 0xca0#64) .full (leBytes128 (st5 p 19)) ∗
        ptsTo (sp + 0xcb0#64) .full (leBytes128 (st5 p 20)) ∗
        ptsTo (sp + 0xcc0#64) .full (leBytes128 (st5 p 21)) ∗
        ptsTo (sp + 0xcd0#64) .full (leBytes128 (st5 p 22)) ∗
        ptsTo (sp + 0xce0#64) .full (leBytes128 (st5 p 23)) ∗
        ptsTo (sp + 0xcf0#64) .full (leBytes128 (st5 p 24)) ∗
        ptsTo (sp + 0xd00#64) .full (leBytes128 (st5 p 25)) ∗
        ptsTo (sp + 0xd10#64) .full (leBytes128 (st4 p 26)) ∗
        ptsTo (sp + 0xd20#64) .full (leBytes128 (st4 p 27)) ∗
        ptsTo (sp + 0xd30#64) .full (leBytes128 (st4 p 28)) ∗
        ptsTo (sp + 0xd40#64) .full (leBytes128 (st4 p 29)) ∗
        ptsTo (sp + 0xd50#64) .full (leBytes128 (st4 p 30)) ∗
        ptsTo (sp + 0xd60#64) .full (leBytes128 (st4 p 31)) ∗
        R) post := by
  subst hsp
  sym_encaps2_seg segP8d2 segP8d2_len segP8d2_norel segP8d2_al to 0x03c0
  apply bind_regs2; intro rb1 hrb1
  refine Reaches.mono_pre ?_
    (hcont rb1
      (by subst hrb1; rfl)
      (by subst hrb1; rfl)
      (by subst hrb1; rfl)
      (by subst hrb1; rfl)
      (by subst hrb1; rfl)
      (by subst hrb1; rfl)
      (by subst hrb1; exact ⟨rfl, rfl, rfl, rfl⟩))
  simp +zetaDelta only [hv0, hv1, hv4, hv5, hv6, hv7, hv15, hv16, hv17, hv18, hv19, hv20, hv21, hv22, hv23, hv24, hv25, hv26, hv27, hv29, hv30, hv31, mont_k1, simdBarrett8h_eq_mla, st5_12_c, st5_13_c, st5_14_c, st5_15_c, st5_27, st5_28, st5_29, st5_30, st5_31, fold_stOut]
  sep_frame

end LibsignalBinary.Proofs.Crypto.MlKem.Encaps2InvNttB2
