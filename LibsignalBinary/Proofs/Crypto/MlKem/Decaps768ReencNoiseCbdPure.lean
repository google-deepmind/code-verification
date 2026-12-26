/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseBase
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms

/-!
# Shared Pure NEON `cbd2` (`ld4` + `tbl1` + SWAR + `8×8` Transpose) Algebra (`Decaps768ReencNoiseCbdPure`)

Proves ONCE that the autovectorized AdvSIMD `cbd2` half-loop (`64` input bytes → `16` output
`BitVec 128` vectors) shared across `rHat` (`+0x74fc..+0x7a40`), `e1` (`+0x8ccc..+0x920c`), and
`e2` (`+0x942c..+0x996c`) produces the exact `PolyVec128 (neonCbd2Poly16 bs)` halves for
`mlkem768::incremental::decapsulate_compressed_key` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdPure

open Arm64 (word128OfBytesLE simdDeinterleaveReg)
open LibsignalBinary.Generated.Crypto (
  libcrux_ml_kem_cst16_off460Atom libcrux_ml_kem_cst16_off470Atom
  libcrux_ml_kem_cst16_off480Atom libcrux_ml_kem_cst16_off490Atom
  libcrux_ml_kem_cst16_off4a0Atom libcrux_ml_kem_cst16_off4b0Atom
  libcrux_ml_kem_cst16_off4c0Atom libcrux_ml_kem_cst16_off4d0Atom
  libcrux_ml_kem_cst16_off4e0Atom libcrux_ml_kem_cst16_off4f0Atom
  libcrux_ml_kem_cst16_off500Atom libcrux_ml_kem_cst16_off510Atom
  libcrux_ml_kem_cst16_off520Atom libcrux_ml_kem_cst16_off530Atom
  libcrux_ml_kem_cst16_off540Atom libcrux_ml_kem_cst16_off550Atom
  libcrux_ml_kem_cst16_off560Atom libcrux_ml_kem_cst16_off570Atom
  libcrux_ml_kem_cst16_off580Atom libcrux_ml_kem_cst16_off590Atom
  libcrux_ml_kem_cst16_off5a0Atom libcrux_ml_kem_cst16_off5b0Atom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  PolyVec128 lane8 lane16 lane32 lane64 pack8x16 pack4x32 pack2x64
  fin8_cases fin4_cases lane16_pack8x16 ext_lane16
  lane16_polyVec128
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdSub8h simdUshr8h simdTbl16b
  simdTrn1_8h simdTrn2_8h simdUzp1_8h simdUzp2_8h simdZip1_8h simdZip2_8h
  lane16_and lane16_simdSub8h lane16_simdUshr8h
  lane16_simdTrn1_8h lane16_simdTrn2_8h lane16_simdUzp1_8h lane16_simdUzp2_8h
  lane16_simdZip1_8h lane16_simdZip2_8h
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd (
  cbd2SwarSum cbd2CoeffFromWord readU32LE neonCbd2Poly16
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  simdAdd4s simdShl4s simdUshr4s simdIns32 simdIns64 simdTbl2_16b
  simdAddhn4h simdAddhn2_8h
  lane32_simdAdd4s lane32_simdShl4s lane32_simdUshr4s
  lane16_simdAddhn4h lane16_simdAddhn2_8h
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseBase (
  lane8_word128OfBytesLE lane8_simdDeinterleaveReg_ld4 lane32_simdTbl16b_zext8
  or_shl_u32_le readU32LE_eq_getD cbd2HalfCoeff cbd2HalfCoeff_eq_cbd2CoeffFromWord
  ushr8_bic_0xfc_eq ushr10_bic_0x3c_eq ushr12_bic_0x0c_eq ushr14_eq_and3
  lane16_simdTbl2_lo lane16_simdTbl2_hi
)

/-! ## 1. `4S` / `2D` Insertion & Bitwise Lane Helpers -/

@[simp] theorem lane32_and (a b : BitVec 128) (c : Fin 4) :
    lane32 (a &&& b) c = lane32 a c &&& lane32 b c := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [lane32, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, hk, decide_true, Bool.true_and]

@[simp] theorem lane32_orr (a b : BitVec 128) (c : Fin 4) :
    lane32 (a ||| b) c = lane32 a c ||| lane32 b c := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [lane32, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, hk, decide_true, Bool.true_and]

private theorem lane32_eq_pair16 (v : BitVec 128) (c : Fin 4) :
    lane32 v c = lane16 v ⟨2 * c.val + 1, by omega⟩ ++ lane16 v ⟨2 * c.val, by omega⟩ := by
  simp only [lane32, lane16]
  rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by omega)]
  congr 1; omega

private theorem pack4x32_eq_pack8x16_sub (g : Fin 4 → BitVec 32) :
    pack4x32 g = pack8x16 (fun i => (g ⟨i.val / 2, by omega⟩).extractLsb' (16 * (i.val % 2)) 16) := by
  apply ext_lane16; intro i
  rw [lane16_pack8x16]
  rcases i with ⟨i, hi⟩
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · dsimp only [pack4x32, lane16]
    repeat (first
      | rw [BitVec.extractLsb'_append_eq_of_add_le (by decide)]
      | rw [BitVec.extractLsb'_append_eq_of_le (by decide)])
    rfl

theorem lane16_simdIns32_lane32 (vd : BitVec 128) (dstIdx : Nat) (vn : BitVec 128)
    (srcIdx : Fin 4) (i : Fin 8) :
    lane16 (simdIns32 vd dstIdx (lane32 vn srcIdx)) i =
      if i.val / 2 = dstIdx then lane16 vn ⟨2 * srcIdx.val + i.val % 2, by omega⟩
      else lane16 vd i := by
  have hex (v : BitVec 128) (c : Fin 4) (r : Nat) (hr : r < 2) :
      (lane32 v c).extractLsb' (16 * r) 16 = lane16 v ⟨2 * c.val + r, by omega⟩ := by
    rw [lane32_eq_pair16]
    rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
    · rw [BitVec.extractLsb'_append_eq_of_add_le (by decide), BitVec.extractLsb'_eq_self]; rfl
    · rw [BitVec.extractLsb'_append_eq_of_le (by decide), BitVec.extractLsb'_eq_self]
  unfold simdIns32
  rw [pack4x32_eq_pack8x16_sub, lane16_pack8x16]
  dsimp only
  by_cases h : i.val / 2 = dstIdx
  · simp only [h, ↓reduceIte, hex vn srcIdx (i.val % 2) (by omega)]
  · simp only [h, ↓reduceIte, hex vd ⟨i.val / 2, by omega⟩ (i.val % 2) (by omega)]
    congr 1; ext; dsimp only; omega

theorem lane16_simdIns64_1_lane64_1 (vd vn : BitVec 128) (i : Fin 8) :
    lane16 (simdIns64 vd 1 (lane64 vn 1)) i =
      if i.val < 4 then lane16 vd i else lane16 vn i := by
  unfold simdIns64 pack2x64
  have h1 : (1 : Fin 2).val = 1 := rfl
  have h0 : (0 : Fin 2).val = 0 := rfl
  dsimp only [lane16, lane64]
  simp only [h1, h0, Nat.reduceEqDiff, ↓reduceIte, Nat.mul_zero]
  rcases i with ⟨i, hi⟩
  by_cases hi4 : i < 4
  · simp only [hi4, ↓reduceIte]
    rw [BitVec.extractLsb'_append_eq_of_add_le (by omega)]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    have hk64 : 16 * i + k < 64 := by omega
    simp only [BitVec.getLsbD_extractLsb', hk, hk64, Nat.zero_add, decide_true, Bool.true_and]
  · simp only [hi4, ↓reduceIte]
    rw [BitVec.extractLsb'_append_eq_of_le (by omega)]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    have hk64 : (16 * i - 64) + k < 64 := by omega
    simp only [BitVec.getLsbD_extractLsb', hk, hk64, decide_true, Bool.true_and]
    congr 1; omega

theorem combine4_quadrants_eq (q0 q1 q2 q3 : BitVec 128) (f : Fin 8 → BitVec 16)
    (h0 : lane16 q0 0 = f 0) (h1 : lane16 q0 1 = f 1)
    (h2 : lane16 q1 2 = f 2) (h3 : lane16 q1 3 = f 3)
    (h4 : lane16 q2 4 = f 4) (h5 : lane16 q2 5 = f 5)
    (h6 : lane16 q3 6 = f 6) (h7 : lane16 q3 7 = f 7) :
    simdIns64 (simdIns32 q0 1 (lane32 q1 1)) 1
      (lane64 (simdIns32 q2 3 (lane32 q3 3)) 1) = pack8x16 f := by
  have v0 : (0 : Fin 8).val = 0 := rfl; have v1 : (1 : Fin 8).val = 1 := rfl
  have v2 : (2 : Fin 8).val = 2 := rfl; have v3 : (3 : Fin 8).val = 3 := rfl
  have v4 : (4 : Fin 8).val = 4 := rfl; have v5 : (5 : Fin 8).val = 5 := rfl
  have v6 : (6 : Fin 8).val = 6 := rfl; have v7 : (7 : Fin 8).val = 7 := rfl
  apply ext_lane16; intro i
  rw [lane16_simdIns64_1_lane64_1, lane16_pack8x16]
  induction i using fin8_cases
  · simp only [v0, Nat.reduceLT, ↓reduceIte, lane16_simdIns32_lane32, Nat.reduceDiv, Nat.reduceEqDiff]
    exact h0
  · simp only [v1, Nat.reduceLT, ↓reduceIte, lane16_simdIns32_lane32, Nat.reduceDiv, Nat.reduceEqDiff]
    exact h1
  · simp only [v2, Nat.reduceLT, ↓reduceIte, lane16_simdIns32_lane32, Nat.reduceDiv]
    exact (congrArg (lane16 q1) (by apply Fin.ext; dsimp only; decide)).trans h2
  · simp only [v3, Nat.reduceLT, ↓reduceIte, lane16_simdIns32_lane32, Nat.reduceDiv]
    exact (congrArg (lane16 q1) (by apply Fin.ext; dsimp only; decide)).trans h3
  · simp only [v4, Nat.reduceLT, ↓reduceIte, lane16_simdIns32_lane32, Nat.reduceDiv, Nat.reduceEqDiff]
    exact h4
  · simp only [v5, Nat.reduceLT, ↓reduceIte, lane16_simdIns32_lane32, Nat.reduceDiv, Nat.reduceEqDiff]
    exact h5
  · simp only [v6, Nat.reduceLT, ↓reduceIte, lane16_simdIns32_lane32, Nat.reduceDiv]
    exact (congrArg (lane16 q3) (by apply Fin.ext; dsimp only; decide)).trans h6
  · simp only [v7, Nat.reduceLT, ↓reduceIte, lane16_simdIns32_lane32, Nat.reduceDiv]
    exact (congrArg (lane16 q3) (by apply Fin.ext; dsimp only; decide)).trans h7

/-! ## 2. Pure Part A (`64` Bytes → `(lo0, hi0, ah0, lo1, hi1, ah1)`) & Correctness -/

@[expose] def hwGatherU32x4 (t1 t2 t3 t4 tab : BitVec 128) : BitVec 128 :=
  ((simdShl4s (simdTbl16b t2 tab) 8 ||| simdTbl16b t1 tab) |||
    (simdShl4s (simdTbl16b t3 tab) 16 ||| simdShl4s (simdTbl16b t4 tab) 24))

/-- Exact pure vector tuple `(lo0, hi0, ah0, lo1, hi1, ah1)` produced by Part A of all three
`cbd2` loops (`+0x74fc..+0x7620`, `+0x8ccc..+0x8df0`, `+0x942c..+0x9550`). -/
@[expose] def hwCbd2PartA (bs64 : List (BitVec 8)) :
    BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128 :=
  let c0 := word128OfBytesLE bs64 0
  let c1 := word128OfBytesLE bs64 16
  let c2 := word128OfBytesLE bs64 32
  let c3 := word128OfBytesLE bs64 48
  let t1 := simdDeinterleaveReg true 0#2 4 0 c0 c1 c2 c3
  let t2 := simdDeinterleaveReg true 0#2 4 1 c0 c1 c2 c3
  let t3 := simdDeinterleaveReg true 0#2 4 2 c0 c1 c2 c3
  let t4 := simdDeinterleaveReg true 0#2 4 3 c0 c1 c2 c3
  let w4_7 := hwGatherU32x4 t1 t2 t3 t4 (word128OfBytesLE libcrux_ml_kem_cst16_off480Atom.bytes 0)
  let w0_3 := hwGatherU32x4 t1 t2 t3 t4 (word128OfBytesLE libcrux_ml_kem_cst16_off490Atom.bytes 0)
  let w12_15 := hwGatherU32x4 t1 t2 t3 t4 (word128OfBytesLE libcrux_ml_kem_cst16_off460Atom.bytes 0)
  let w8_11 := hwGatherU32x4 t1 t2 t3 t4 (word128OfBytesLE libcrux_ml_kem_cst16_off470Atom.bytes 0)
  let m55 := 0x55555555555555555555555555555555#128
  let e0 := simdUshr4s w0_3 1 &&& m55
  let o0 := w0_3 &&& m55
  let e1 := simdUshr4s w4_7 1 &&& m55
  let o1 := w4_7 &&& m55
  let e2 := simdUshr4s w8_11 1 &&& m55
  let o2 := w8_11 &&& m55
  let e3 := simdUshr4s w12_15 1 &&& m55
  let o3 := w12_15 &&& m55
  let s0 := simdAdd4s e0 o0
  let s1 := simdAdd4s e1 o1
  let s2 := simdAdd4s e2 o2
  let s3 := simdAdd4s e3 o3
  (simdUzp1_8h s0 s1,
   simdUzp2_8h s0 s1,
   simdAddhn2_8h (simdAddhn4h e0 o0) e1 o1,
   simdUzp1_8h s2 s3,
   simdUzp2_8h s2 s3,
   simdAddhn2_8h (simdAddhn4h e2 o2) e3 o3)

private theorem lane32_hwGatherU32x4 (bs64 : List (BitVec 8)) (tab : BitVec 128) (base : Nat)
    (c : Fin 4) (hbase : base + c.val < 16 := by omega)
    (hb0 : (lane8 tab ⟨4 * c.val, by omega⟩).toNat = base + c.val := by decide)
    (hb1 : 16 ≤ (lane8 tab ⟨4 * c.val + 1, by omega⟩).toNat := by decide)
    (hb2 : 16 ≤ (lane8 tab ⟨4 * c.val + 2, by omega⟩).toNat := by decide)
    (hb3 : 16 ≤ (lane8 tab ⟨4 * c.val + 3, by omega⟩).toNat := by decide) :
    let c0 := word128OfBytesLE bs64 0
    let c1 := word128OfBytesLE bs64 16
    let c2 := word128OfBytesLE bs64 32
    let c3 := word128OfBytesLE bs64 48
    lane32 (hwGatherU32x4
      (simdDeinterleaveReg true 0#2 4 0 c0 c1 c2 c3)
      (simdDeinterleaveReg true 0#2 4 1 c0 c1 c2 c3)
      (simdDeinterleaveReg true 0#2 4 2 c0 c1 c2 c3)
      (simdDeinterleaveReg true 0#2 4 3 c0 c1 c2 c3) tab) c =
      readU32LE bs64 (base + c.val) := by
  dsimp only [hwGatherU32x4]
  simp only [lane32_orr, lane32_simdShl4s]
  rw [lane32_simdTbl16b_zext8 _ tab c (base + c.val) hbase hb0 hb1 hb2 hb3,
    lane32_simdTbl16b_zext8 _ tab c (base + c.val) hbase hb0 hb1 hb2 hb3,
    lane32_simdTbl16b_zext8 _ tab c (base + c.val) hbase hb0 hb1 hb2 hb3,
    lane32_simdTbl16b_zext8 _ tab c (base + c.val) hbase hb0 hb1 hb2 hb3,
    or_shl_u32_le,
    lane8_simdDeinterleaveReg_ld4 bs64 3 (by decide),
    lane8_simdDeinterleaveReg_ld4 bs64 2 (by decide),
    lane8_simdDeinterleaveReg_ld4 bs64 1 (by decide),
    lane8_simdDeinterleaveReg_ld4 bs64 0 (by decide),
    readU32LE_eq_getD]
  simp only [Nat.add_zero]

private theorem lane32_swar4s (w : BitVec 128) (c : Fin 4) :
    let m55 := 0x55555555555555555555555555555555#128
    lane32 (simdAdd4s (simdUshr4s w 1 &&& m55) (w &&& m55)) c =
      cbd2SwarSum (lane32 w c) := by
  dsimp only
  have hm : lane32 0x55555555555555555555555555555555#128 c = 0x55555555#32 := by
    induction c using fin4_cases <;> decide
  simp only [lane32_simdAdd4s, lane32_and, lane32_simdUshr4s, hm, cbd2SwarSum]

theorem hwCbd2PartA_eq (bs64 : List (BitVec 8)) :
    let lo := pack8x16 (fun j => (cbd2SwarSum (readU32LE bs64 j.val)).setWidth 16)
    let hi := pack8x16 (fun j => ((cbd2SwarSum (readU32LE bs64 j.val)) >>> 16).setWidth 16)
    let lo' := pack8x16 (fun j => (cbd2SwarSum (readU32LE bs64 (8 + j.val))).setWidth 16)
    let hi' := pack8x16 (fun j => ((cbd2SwarSum (readU32LE bs64 (8 + j.val))) >>> 16).setWidth 16)
    hwCbd2PartA bs64 = (lo, hi, hi, lo', hi', hi') := by
  dsimp only [hwCbd2PartA]
  have hw0 (c : Fin 4) :=
    (by induction c using fin4_cases <;>
          simpa only [Nat.zero_add] using
            lane32_hwGatherU32x4 bs64
              (word128OfBytesLE libcrux_ml_kem_cst16_off490Atom.bytes 0) 0 _ (by decide) :
      lane32 (hwGatherU32x4
        (simdDeinterleaveReg true 0#2 4 0 (word128OfBytesLE bs64 0) (word128OfBytesLE bs64 16)
          (word128OfBytesLE bs64 32) (word128OfBytesLE bs64 48))
        (simdDeinterleaveReg true 0#2 4 1 (word128OfBytesLE bs64 0) (word128OfBytesLE bs64 16)
          (word128OfBytesLE bs64 32) (word128OfBytesLE bs64 48))
        (simdDeinterleaveReg true 0#2 4 2 (word128OfBytesLE bs64 0) (word128OfBytesLE bs64 16)
          (word128OfBytesLE bs64 32) (word128OfBytesLE bs64 48))
        (simdDeinterleaveReg true 0#2 4 3 (word128OfBytesLE bs64 0) (word128OfBytesLE bs64 16)
          (word128OfBytesLE bs64 32) (word128OfBytesLE bs64 48))
        (word128OfBytesLE libcrux_ml_kem_cst16_off490Atom.bytes 0)) c = readU32LE bs64 c.val)
  have hw1 (c : Fin 4) :
      lane32 (hwGatherU32x4
        (simdDeinterleaveReg true 0#2 4 0 (word128OfBytesLE bs64 0) (word128OfBytesLE bs64 16)
          (word128OfBytesLE bs64 32) (word128OfBytesLE bs64 48))
        (simdDeinterleaveReg true 0#2 4 1 (word128OfBytesLE bs64 0) (word128OfBytesLE bs64 16)
          (word128OfBytesLE bs64 32) (word128OfBytesLE bs64 48))
        (simdDeinterleaveReg true 0#2 4 2 (word128OfBytesLE bs64 0) (word128OfBytesLE bs64 16)
          (word128OfBytesLE bs64 32) (word128OfBytesLE bs64 48))
        (simdDeinterleaveReg true 0#2 4 3 (word128OfBytesLE bs64 0) (word128OfBytesLE bs64 16)
          (word128OfBytesLE bs64 32) (word128OfBytesLE bs64 48))
        (word128OfBytesLE libcrux_ml_kem_cst16_off480Atom.bytes 0)) c = readU32LE bs64 (4 + c.val) := by
    induction c using fin4_cases <;>
      exact lane32_hwGatherU32x4 bs64
        (word128OfBytesLE libcrux_ml_kem_cst16_off480Atom.bytes 0) 4 _ (by decide)
  have hw2 (c : Fin 4) :
      lane32 (hwGatherU32x4
        (simdDeinterleaveReg true 0#2 4 0 (word128OfBytesLE bs64 0) (word128OfBytesLE bs64 16)
          (word128OfBytesLE bs64 32) (word128OfBytesLE bs64 48))
        (simdDeinterleaveReg true 0#2 4 1 (word128OfBytesLE bs64 0) (word128OfBytesLE bs64 16)
          (word128OfBytesLE bs64 32) (word128OfBytesLE bs64 48))
        (simdDeinterleaveReg true 0#2 4 2 (word128OfBytesLE bs64 0) (word128OfBytesLE bs64 16)
          (word128OfBytesLE bs64 32) (word128OfBytesLE bs64 48))
        (simdDeinterleaveReg true 0#2 4 3 (word128OfBytesLE bs64 0) (word128OfBytesLE bs64 16)
          (word128OfBytesLE bs64 32) (word128OfBytesLE bs64 48))
        (word128OfBytesLE libcrux_ml_kem_cst16_off470Atom.bytes 0)) c = readU32LE bs64 (8 + c.val) := by
    induction c using fin4_cases <;>
      exact lane32_hwGatherU32x4 bs64
        (word128OfBytesLE libcrux_ml_kem_cst16_off470Atom.bytes 0) 8 _ (by decide)
  have hw3 (c : Fin 4) :
      lane32 (hwGatherU32x4
        (simdDeinterleaveReg true 0#2 4 0 (word128OfBytesLE bs64 0) (word128OfBytesLE bs64 16)
          (word128OfBytesLE bs64 32) (word128OfBytesLE bs64 48))
        (simdDeinterleaveReg true 0#2 4 1 (word128OfBytesLE bs64 0) (word128OfBytesLE bs64 16)
          (word128OfBytesLE bs64 32) (word128OfBytesLE bs64 48))
        (simdDeinterleaveReg true 0#2 4 2 (word128OfBytesLE bs64 0) (word128OfBytesLE bs64 16)
          (word128OfBytesLE bs64 32) (word128OfBytesLE bs64 48))
        (simdDeinterleaveReg true 0#2 4 3 (word128OfBytesLE bs64 0) (word128OfBytesLE bs64 16)
          (word128OfBytesLE bs64 32) (word128OfBytesLE bs64 48))
        (word128OfBytesLE libcrux_ml_kem_cst16_off460Atom.bytes 0)) c = readU32LE bs64 (12 + c.val) := by
    induction c using fin4_cases <;>
      exact lane32_hwGatherU32x4 bs64
        (word128OfBytesLE libcrux_ml_kem_cst16_off460Atom.bytes 0) 12 _ (by decide)
  have huzp_lo (u v : BitVec 128) (j : Fin 8) :
      lane16 (simdUzp1_8h u v) j =
        if h : j.val < 4 then (lane32 u ⟨j.val, h⟩).setWidth 16
        else (lane32 v ⟨j.val - 4, by omega⟩).setWidth 16 := by
    rw [lane16_simdUzp1_8h]
    by_cases h : j.val < 4
    · simp only [h, ↓reduceDIte]; rw [lane32_eq_pair16 u ⟨j.val, h⟩]
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_append, hk, decide_true, Bool.true_and,
        ↓reduceIte]
    · simp only [h, ↓reduceDIte]; rw [lane32_eq_pair16 v ⟨j.val - 4, by omega⟩]
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_append, hk, decide_true, Bool.true_and,
        ↓reduceIte]
  have huzp_hi (u v : BitVec 128) (j : Fin 8) :
      lane16 (simdUzp2_8h u v) j =
        if h : j.val < 4 then ((lane32 u ⟨j.val, h⟩) >>> 16).setWidth 16
        else ((lane32 v ⟨j.val - 4, by omega⟩) >>> 16).setWidth 16 := by
    rw [lane16_simdUzp2_8h]
    by_cases h : j.val < 4
    · simp only [h, ↓reduceDIte]; rw [lane32_eq_pair16 u ⟨j.val, h⟩]
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      have hn : ¬(16 + k < 16) := by omega
      have hs : 16 + k - 16 = k := by omega
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append,
        hk, hn, hs, decide_true, Bool.true_and, ↓reduceIte]
    · simp only [h, ↓reduceDIte]; rw [lane32_eq_pair16 v ⟨j.val - 4, by omega⟩]
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      have hn : ¬(16 + k < 16) := by omega
      have hs : 16 + k - 16 = k := by omega
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append,
        hk, hn, hs, decide_true, Bool.true_and, ↓reduceIte]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))))
  · apply ext_lane16; intro j; rw [huzp_lo, lane16_pack8x16]
    by_cases hj : j.val < 4
    · simp only [hj, ↓reduceDIte, lane32_swar4s, hw0]
    · simp only [hj, ↓reduceDIte, lane32_swar4s, hw1]
      have h4 : 4 + (j.val - 4) = j.val := by omega
      rw [h4]
  · apply ext_lane16; intro j; rw [huzp_hi, lane16_pack8x16]
    by_cases hj : j.val < 4
    · simp only [hj, ↓reduceDIte, lane32_swar4s, hw0]
    · simp only [hj, ↓reduceDIte, lane32_swar4s, hw1]
      have h4 : 4 + (j.val - 4) = j.val := by omega
      rw [h4]
  · apply ext_lane16; intro j
    rw [lane16_simdAddhn2_8h, lane16_pack8x16]
    by_cases hj : j.val < 4
    · simp only [hj, ↓reduceDIte, lane16_simdAddhn4h, BitVec.truncate_eq_setWidth,
        ← lane32_simdAdd4s, lane32_swar4s, hw0]
    · simp only [hj, ↓reduceDIte, BitVec.truncate_eq_setWidth,
        ← lane32_simdAdd4s, lane32_swar4s, hw1]
      have h4 : 4 + (j.val - 4) = j.val := by omega
      rw [h4]
  · apply ext_lane16; intro j; rw [huzp_lo, lane16_pack8x16]
    by_cases hj : j.val < 4
    · simp only [hj, ↓reduceDIte, lane32_swar4s, hw2]
    · simp only [hj, ↓reduceDIte, lane32_swar4s, hw3]
      have h4 : 12 + (j.val - 4) = 8 + j.val := by omega
      rw [h4]
  · apply ext_lane16; intro j; rw [huzp_hi, lane16_pack8x16]
    by_cases hj : j.val < 4
    · simp only [hj, ↓reduceDIte, lane32_swar4s, hw2]
    · simp only [hj, ↓reduceDIte, lane32_swar4s, hw3]
      have h4 : 12 + (j.val - 4) = 8 + j.val := by omega
      rw [h4]
  · apply ext_lane16; intro j
    rw [lane16_simdAddhn2_8h, lane16_pack8x16]
    by_cases hj : j.val < 4
    · simp only [hj, ↓reduceDIte, lane16_simdAddhn4h, BitVec.truncate_eq_setWidth,
        ← lane32_simdAdd4s, lane32_swar4s, hw2]
    · simp only [hj, ↓reduceDIte, BitVec.truncate_eq_setWidth,
        ← lane32_simdAdd4s, lane32_swar4s, hw3]
      have h4 : 12 + (j.val - 4) = 8 + j.val := by omega
      rw [h4]

/-! ## 3. Pure Part B (`8×8` Coefficient Extraction + Transpose) & Full `cbd2` Bridge -/

@[expose] def hwCbd2Row (lo hi ah : BitVec 128) : Fin 8 → BitVec 128
  | ⟨0, _⟩ => simdSub8h (lo &&& 0x00030003000300030003000300030003#128)
      (simdUshr8h lo 2 &&& 0x00030003000300030003000300030003#128)
  | ⟨1, _⟩ => simdSub8h (simdUshr8h lo 4 &&& 0x00030003000300030003000300030003#128)
      (simdUshr8h lo 6 &&& 0x00030003000300030003000300030003#128)
  | ⟨2, _⟩ => simdSub8h (simdUshr8h lo 8 &&& 0xff03ff03ff03ff03ff03ff03ff03ff03#128)
      (simdUshr8h lo 10 &&& 0xffc3ffc3ffc3ffc3ffc3ffc3ffc3ffc3#128)
  | ⟨3, _⟩ => simdSub8h (simdUshr8h lo 12 &&& 0xfff3fff3fff3fff3fff3fff3fff3fff3#128)
      (simdUshr8h lo 14)
  | ⟨4, _⟩ => simdSub8h (ah &&& 0x00030003000300030003000300030003#128)
      (simdUshr8h hi 2 &&& 0x00030003000300030003000300030003#128)
  | ⟨5, _⟩ => simdSub8h (simdUshr8h hi 4 &&& 0x00030003000300030003000300030003#128)
      (simdUshr8h hi 6 &&& 0x00030003000300030003000300030003#128)
  | ⟨6, _⟩ => simdSub8h (simdUshr8h hi 8 &&& 0xff03ff03ff03ff03ff03ff03ff03ff03#128)
      (simdUshr8h hi 10 &&& 0xffc3ffc3ffc3ffc3ffc3ffc3ffc3ffc3#128)
  | ⟨_ + 7, _⟩ => simdSub8h (simdUshr8h hi 12 &&& 0xfff3fff3fff3fff3fff3fff3fff3fff3#128)
      (simdUshr8h hi 14)

@[expose] def hwTranspose8x8 (r0 r1 r2 r3 r4 r5 r6 r7 : BitVec 128) : Fin 8 → BitVec 128
  | ⟨0, _⟩ => simdIns64
      (simdIns32 (simdZip1_8h r0 r1) 1
        (lane32 (simdTbl2_16b r2 r3 (word128OfBytesLE libcrux_ml_kem_cst16_off4a0Atom.bytes 0)) 1)) 1
      (lane64 (simdIns32
        (simdTbl2_16b r4 r5 (word128OfBytesLE libcrux_ml_kem_cst16_off4c0Atom.bytes 0)) 3
        (lane32 (simdTbl2_16b r6 r7 (word128OfBytesLE libcrux_ml_kem_cst16_off4b0Atom.bytes 0)) 3)) 1)
  | ⟨1, _⟩ => simdIns64
      (simdIns32 (simdTrn2_8h r0 r1) 1 (lane32 (simdZip1_8h r2 r3) 1)) 1
      (lane64 (simdIns32
        (simdTbl2_16b r4 r5 (word128OfBytesLE libcrux_ml_kem_cst16_off4e0Atom.bytes 0)) 3
        (lane32 (simdTbl2_16b r6 r7 (word128OfBytesLE libcrux_ml_kem_cst16_off4d0Atom.bytes 0)) 3)) 1)
  | ⟨2, _⟩ => simdIns64
      (simdIns32
        (simdTbl2_16b r0 r1 (word128OfBytesLE libcrux_ml_kem_cst16_off4f0Atom.bytes 0)) 1
        (lane32 (simdTrn1_8h r2 r3) 1)) 1
      (lane64 (simdIns32 (simdZip1_8h r4 r5) 3
        (lane32 (simdTbl2_16b r6 r7 (word128OfBytesLE libcrux_ml_kem_cst16_off500Atom.bytes 0)) 3)) 1)
  | ⟨3, _⟩ => simdIns64
      (simdIns32
        (simdTbl2_16b r0 r1 (word128OfBytesLE libcrux_ml_kem_cst16_off510Atom.bytes 0)) 1
        (lane32 (simdTrn2_8h r2 r3) 1)) 1
      (lane64 (simdIns32
        (simdTbl2_16b r4 r5 (word128OfBytesLE libcrux_ml_kem_cst16_off520Atom.bytes 0)) 3
        (lane32 (simdZip1_8h r6 r7) 3)) 1)
  | ⟨4, _⟩ => simdIns64
      (simdIns32 (simdZip2_8h r0 r1) 1
        (lane32 (simdTbl2_16b r2 r3 (word128OfBytesLE libcrux_ml_kem_cst16_off530Atom.bytes 0)) 1)) 1
      (lane64 (simdIns32 (simdTrn1_8h r4 r5) 3
        (lane32 (simdTbl2_16b r6 r7 (word128OfBytesLE libcrux_ml_kem_cst16_off540Atom.bytes 0)) 3)) 1)
  | ⟨5, _⟩ => simdIns64
      (simdIns32
        (simdTbl2_16b r0 r1 (word128OfBytesLE libcrux_ml_kem_cst16_off550Atom.bytes 0)) 1
        (lane32 (simdZip2_8h r2 r3) 1)) 1
      (lane64 (simdIns32 (simdTrn2_8h r4 r5) 3
        (lane32 (simdTbl2_16b r6 r7 (word128OfBytesLE libcrux_ml_kem_cst16_off560Atom.bytes 0)) 3)) 1)
  | ⟨6, _⟩ => simdIns64
      (simdIns32
        (simdTbl2_16b r0 r1 (word128OfBytesLE libcrux_ml_kem_cst16_off580Atom.bytes 0)) 1
        (lane32 (simdTbl2_16b r2 r3 (word128OfBytesLE libcrux_ml_kem_cst16_off570Atom.bytes 0)) 1)) 1
      (lane64 (simdIns32 (simdZip2_8h r4 r5) 3 (lane32 (simdTrn1_8h r6 r7) 3)) 1)
  | ⟨_ + 7, _⟩ => simdIns64
      (simdIns32
        (simdTbl2_16b r0 r1 (word128OfBytesLE libcrux_ml_kem_cst16_off5a0Atom.bytes 0)) 1
        (lane32 (simdTbl2_16b r2 r3 (word128OfBytesLE libcrux_ml_kem_cst16_off590Atom.bytes 0)) 1)) 1
      (lane64 (simdIns32
        (simdTbl2_16b r4 r5 (word128OfBytesLE libcrux_ml_kem_cst16_off5b0Atom.bytes 0)) 3
        (lane32 (simdZip2_8h r6 r7) 3)) 1)

/-- Exact 16 output `BitVec 128` vectors stored by Part B of all three `cbd2` loops. -/
@[expose] def hwCbd2PartB (lo0 hi0 ah0 lo1 hi1 ah1 : BitVec 128) (m : Fin 16) : BitVec 128 :=
  if h : m.val < 8 then
    hwTranspose8x8
      (hwCbd2Row lo0 hi0 ah0 0) (hwCbd2Row lo0 hi0 ah0 1)
      (hwCbd2Row lo0 hi0 ah0 2) (hwCbd2Row lo0 hi0 ah0 3)
      (hwCbd2Row lo0 hi0 ah0 4) (hwCbd2Row lo0 hi0 ah0 5)
      (hwCbd2Row lo0 hi0 ah0 6) (hwCbd2Row lo0 hi0 ah0 7) ⟨m.val, h⟩
  else
    hwTranspose8x8
      (hwCbd2Row lo1 hi1 ah1 0) (hwCbd2Row lo1 hi1 ah1 1)
      (hwCbd2Row lo1 hi1 ah1 2) (hwCbd2Row lo1 hi1 ah1 3)
      (hwCbd2Row lo1 hi1 ah1 4) (hwCbd2Row lo1 hi1 ah1 5)
      (hwCbd2Row lo1 hi1 ah1 6) (hwCbd2Row lo1 hi1 ah1 7) ⟨m.val - 8, by omega⟩

@[expose] def hwCbd2OutVec (bs64 : List (BitVec 8)) (m : Fin 16) : BitVec 128 :=
  let (lo0, hi0, ah0, lo1, hi1, ah1) := hwCbd2PartA bs64
  hwCbd2PartB lo0 hi0 ah0 lo1 hi1 ah1 m

theorem hwTranspose8x8_eq (r : Fin 8 → BitVec 128) (k : Fin 8) :
    hwTranspose8x8 (r 0) (r 1) (r 2) (r 3) (r 4) (r 5) (r 6) (r 7) k =
      pack8x16 (fun c => lane16 (r c) k) := by
  induction k using fin8_cases <;>
  · dsimp only [hwTranspose8x8]
    refine combine4_quadrants_eq _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    first
    | (simp only [lane16_simdZip1_8h, lane16_simdZip2_8h, lane16_simdTrn1_8h, lane16_simdTrn2_8h]
       rfl)
    | exact lane16_simdTbl2_lo _ _ _ _ _
    | exact lane16_simdTbl2_hi _ _ _ _ _

theorem lane16_hwCbd2Row (lo hi : BitVec 128) (c j : Fin 8) :
    lane16 (hwCbd2Row lo hi hi c) j = cbd2HalfCoeff (lane16 lo j) (lane16 hi j) c := by
  have hm3 : lane16 0x00030003000300030003000300030003#128 j = 3#16 := by
    induction j using fin8_cases <;> decide
  have hmfc : lane16 0xff03ff03ff03ff03ff03ff03ff03ff03#128 j = 0xff03#16 := by
    induction j using fin8_cases <;> decide
  have hm3c : lane16 0xffc3ffc3ffc3ffc3ffc3ffc3ffc3ffc3#128 j = 0xffc3#16 := by
    induction j using fin8_cases <;> decide
  have hm0c : lane16 0xfff3fff3fff3fff3fff3fff3fff3fff3#128 j = 0xfff3#16 := by
    induction j using fin8_cases <;> decide
  rcases c with ⟨c, hc⟩
  rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · dsimp only [hwCbd2Row, cbd2HalfCoeff]
    simp [lane16_simdSub8h, lane16_and, lane16_simdUshr8h, hm3, hmfc, hm3c, hm0c,
      ushr8_bic_0xfc_eq, ushr10_bic_0x3c_eq, ushr12_bic_0x0c_eq]
    try rw [← ushr14_eq_and3]

theorem hwCbd2OutVec_eq (bs64 : List (BitVec 8)) (m : Fin 16) :
    hwCbd2OutVec bs64 m =
      pack8x16 (fun l => cbd2CoeffFromWord (readU32LE bs64 m.val) l) := by
  unfold hwCbd2OutVec
  rw [hwCbd2PartA_eq bs64]
  dsimp only [hwCbd2PartB]
  by_cases hm : m.val < 8
  · simp only [hm, ↓reduceDIte]
    let rows : Fin 8 → BitVec 128 := fun c =>
      hwCbd2Row
        (pack8x16 (fun j => (cbd2SwarSum (readU32LE bs64 j.val)).setWidth 16))
        (pack8x16 (fun j => ((cbd2SwarSum (readU32LE bs64 j.val)) >>> 16).setWidth 16))
        (pack8x16 (fun j => ((cbd2SwarSum (readU32LE bs64 j.val)) >>> 16).setWidth 16)) c
    change hwTranspose8x8 (rows 0) (rows 1) (rows 2) (rows 3) (rows 4) (rows 5) (rows 6) (rows 7)
      ⟨m.val, hm⟩ = _
    rw [hwTranspose8x8_eq rows ⟨m.val, hm⟩]
    congr 1; funext l
    dsimp only [rows]
    rw [lane16_hwCbd2Row, lane16_pack8x16, lane16_pack8x16, cbd2HalfCoeff_eq_cbd2CoeffFromWord]
  · simp only [hm, ↓reduceDIte]
    let rows : Fin 8 → BitVec 128 := fun c =>
      hwCbd2Row
        (pack8x16 (fun j => (cbd2SwarSum (readU32LE bs64 (8 + j.val))).setWidth 16))
        (pack8x16 (fun j => ((cbd2SwarSum (readU32LE bs64 (8 + j.val))) >>> 16).setWidth 16))
        (pack8x16 (fun j => ((cbd2SwarSum (readU32LE bs64 (8 + j.val))) >>> 16).setWidth 16)) c
    change hwTranspose8x8 (rows 0) (rows 1) (rows 2) (rows 3) (rows 4) (rows 5) (rows 6) (rows 7)
      ⟨m.val - 8, _⟩ = _
    rw [hwTranspose8x8_eq rows ⟨m.val - 8, by omega⟩]
    congr 1; funext l
    dsimp only [rows]
    rw [lane16_hwCbd2Row, lane16_pack8x16, lane16_pack8x16, cbd2HalfCoeff_eq_cbd2CoeffFromWord]
    have hidx : 8 + (m.val - 8) = m.val := by omega
    rw [hidx]

theorem hwCbd2Full_eq_polyVec128 (bs : List (BitVec 8)) (k : Fin 32) :
    (if hk : k.val < 16 then hwCbd2OutVec (bs.take 64) ⟨k.val, hk⟩
     else hwCbd2OutVec (bs.drop 64) ⟨k.val - 16, by omega⟩) =
      PolyVec128 (neonCbd2Poly16 bs) k := by
  have htake64 (idx : Nat) (hidx : idx < 64) : (bs.take 64).getD idx 0#8 = bs.getD idx 0#8 := by
    simp [List.getD_eq_getElem?_getD, hidx]
  have hget_take (m : Nat) (hm : m < 16) :
      readU32LE (bs.take 64) m = readU32LE bs m := by
    rw [readU32LE_eq_getD, readU32LE_eq_getD,
      htake64 _ (by omega), htake64 _ (by omega), htake64 _ (by omega), htake64 _ (by omega)]
  have hget_drop (m : Nat) :
      readU32LE (bs.drop 64) m = readU32LE bs (16 + m) := by
    rw [readU32LE_eq_getD, readU32LE_eq_getD]
    have hd (idx : Nat) : (bs.drop 64).getD idx 0#8 = bs.getD (64 + idx) 0#8 := by
      simp [List.getD_eq_getElem?_getD]
    rw [hd, hd, hd, hd]
    have e3 : 64 + (4 * m + 3) = 4 * (16 + m) + 3 := by omega
    have e2 : 64 + (4 * m + 2) = 4 * (16 + m) + 2 := by omega
    have e1 : 64 + (4 * m + 1) = 4 * (16 + m) + 1 := by omega
    have e0 : 64 + 4 * m = 4 * (16 + m) := by omega
    rw [e3, e2, e1, e0]
  apply ext_lane16; intro l
  rw [lane16_polyVec128]
  have hcbd : (neonCbd2Poly16 bs).getD (8 * k.val + l.val) 0#16 =
      cbd2CoeffFromWord (readU32LE bs k.val) l := by
    unfold neonCbd2Poly16
    have hlt : 8 * k.val + l.val < 256 := by omega
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
    simp only [hlt, ↓reduceDIte, Option.getD_some]
    have hdiv : (8 * k.val + l.val) / 8 = k.val := by omega
    have hmod : (8 * k.val + l.val) % 8 = l.val := by omega
    rw [hdiv]
    congr 1; ext; exact hmod
  rw [hcbd]
  by_cases hk : k.val < 16
  · simp only [hk, ↓reduceDIte, hwCbd2OutVec_eq, lane16_pack8x16, hget_take k.val hk]
  · simp only [hk, ↓reduceDIte, hwCbd2OutVec_eq, lane16_pack8x16, hget_drop (k.val - 16)]
    have heq : 16 + (k.val - 16) = k.val := by omega
    rw [heq]

end LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdPure
