/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedPolyBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdPerm

/-!
# Pure NEON `cbd2` Algebra & Binomial NTT Vector Soundness (`FromSeedCbdPure`)

Reusable pure vector-level lemmas connecting autovectorized `cbd2` (`ld4` + `tbl` + `0x55` SWAR +
shift/mask/sub + `8 × 8` `i16` transpose) to `PolyVec128 (neonCbd2Poly16 bs)` and
`neonPolyNttBinomial16` for both `sHat` and `eHat` in `generate_keypair_compressed`
(`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.FromSeedCbdPure

open Arm64 (
  leBytes128 word32OfBytesLE word64OfBytesLE word128OfBytesLE simdDeinterleaveReg
)
open Carbon (
  decodeSimdSizedPure word128OfBytesLE_leBytes128 word128OfBytesLE_append_leBytes128_zero
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs (polyBounded16_mono)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedPolyBase (vecPolyNttBinom_eq)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  simdAdd4s simdShl4s simdUshr4s simdIns32 simdIns64 simdTbl2_16b
  simdAddhn4h simdAddhn2_8h
  lane32_simdAdd4s lane32_simdShl4s lane32_simdUshr4s
  lane32_simdIns32 lane64_simdIns64
  lane16_simdAddhn4h lane16_simdAddhn2_8h
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdPerm (lane8_pack16x8)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (shake256List)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (
  Poly Poly16 zeroPoly polyNtt samplePolyCbd2 sampleVecCbd2
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  lane8 lane16 lane32 lane64 pack8x16 pack4x32 pack16x8
  fin4_cases fin8_cases ext_lane16 ext_lane32
  lane16_pack8x16 lane32_pack4x32
  PolyVec128 vec128ToPoly16_size lane16_polyVec128
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdSub8h simdUshr8h simdTbl16b simdUzp1_8h simdUzp2_8h
  lane16_and lane16_simdSub8h lane16_simdUshr8h lane16_simdUzp1_8h lane16_simdUzp2_8h
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd (
  cbd2SwarSum cbd2CoeffFromWord readU32LE neonCbd2Poly16 neonCbd2Poly16_spec
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt (
  neonPolyNttBinomial16 neonPolyNttBinomial16_spec
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (
  PolyBounded16 PolyRepresents
)

/-! ## 1. `Q128` Byte-Slice Decoding & Stage A1 (`ld4` + `16 × tbl` + `shl`/`orr`) -/

theorem decodeSimd_q128_0 (v0 : BitVec 128) (rest : List (BitVec 8)) :
    decodeSimdSizedPure .Q128 (leBytes128 v0 ++ rest) 0 = v0 := by
  simp [decodeSimdSizedPure, word128OfBytesLE_append_leBytes128_zero]

theorem decodeSimd_q128_step (v0 : BitVec 128) (rest : List (BitVec 8)) (k : Nat) :
    decodeSimdSizedPure .Q128 (leBytes128 v0 ++ rest) (16 + k) =
      decodeSimdSizedPure .Q128 rest k := by
  have hlen : (leBytes128 v0).length = 16 := Carbon.length_leBytes128 v0
  have hw32 (m : Nat) :
      word32OfBytesLE (leBytes128 v0 ++ rest) (16 + m) = word32OfBytesLE rest m := by
    simp only [word32OfBytesLE, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
        List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
    simp only [hlen]
    have e0 : 16 + m - 16 = m := by omega
    have e1 : 16 + m + 1 - 16 = m + 1 := by omega
    have e2 : 16 + m + 2 - 16 = m + 2 := by omega
    have e3 : 16 + m + 3 - 16 = m + 3 := by omega
    rw [e0, e1, e2, e3]
  dsimp only [decodeSimdSizedPure, word128OfBytesLE, word64OfBytesLE]
  rw [show 16 + k + 8 + 4 = 16 + (k + 8 + 4) by omega,
      show 16 + k + 8 = 16 + (k + 8) by omega,
      show 16 + k + 4 = 16 + (k + 4) by omega,
      hw32 (k + 8 + 4), hw32 (k + 8), hw32 (k + 4), hw32 k]

theorem decodeSimd_q128_single (v0 : BitVec 128) :
    decodeSimdSizedPure .Q128 (leBytes128 v0) 0 = v0 := by
  dsimp [decodeSimdSizedPure]
  exact word128OfBytesLE_leBytes128 v0

theorem lane32_orr (a b : BitVec 128) (i : Fin 4) :
    lane32 (a ||| b) i = lane32 a i ||| lane32 b i := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp [lane32, hk]

theorem lane32_and (a b : BitVec 128) (i : Fin 4) :
    lane32 (a &&& b) i = lane32 a i &&& lane32 b i := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp [lane32, hk]

theorem reassemble_lane32 (u : BitVec 128) (w : Fin 4) :
    (((lane8 u ⟨4 * w.val + 1, by omega⟩).zeroExtend 32 <<< 8 |||
       (lane8 u ⟨4 * w.val + 0, by omega⟩).zeroExtend 32) |||
     (((lane8 u ⟨4 * w.val + 2, by omega⟩).zeroExtend 32 <<< 16) |||
       ((lane8 u ⟨4 * w.val + 3, by omega⟩).zeroExtend 32 <<< 24))) = lane32 u w := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [lane32, BitVec.getLsbD_extractLsb', BitVec.zeroExtend, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, hk, decide_true, Bool.true_and]
  by_cases h8 : k < 8
  · simp only [lane8, BitVec.getLsbD_extractLsb', h8, show k < 16 by omega, show k < 24 by omega,
      decide_true, Bool.not_true, Bool.false_and, Bool.true_and, Bool.or_false, Bool.false_or]
    congr 1; omega
  · by_cases h16 : k < 16
    · have hk8 : k - 8 < 8 := by omega
      have hk32 : k - 8 < 32 := by omega
      have h0 : (lane8 u ⟨4 * w.val + 0, by omega⟩).getLsbD k = false :=
        BitVec.getLsbD_of_ge _ k (by omega)
      rw [h0]
      simp only [lane8, BitVec.getLsbD_extractLsb', h8, h16, hk8, hk32, show k < 24 by omega,
        decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_and, Bool.true_and,
        Bool.or_false]
      congr 1; omega
    · by_cases h24 : k < 24
      · have hk16 : k - 16 < 8 := by omega
        have hk32 : k - 16 < 32 := by omega
        have h0 : (lane8 u ⟨4 * w.val + 0, by omega⟩).getLsbD k = false :=
          BitVec.getLsbD_of_ge _ k (by omega)
        have h1 : (lane8 u ⟨4 * w.val + 1, by omega⟩).getLsbD (k - 8) = false :=
          BitVec.getLsbD_of_ge _ (k - 8) (by omega)
        rw [h0, h1]
        simp only [lane8, BitVec.getLsbD_extractLsb', h8, h16, h24, hk16, hk32,
          decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_and, Bool.and_false,
          Bool.true_and, Bool.or_false, Bool.false_or]
        congr 1; omega
      · have hk24 : k - 24 < 8 := by omega
        have hk32 : k - 24 < 32 := by omega
        have h0 : (lane8 u ⟨4 * w.val + 0, by omega⟩).getLsbD k = false :=
          BitVec.getLsbD_of_ge _ k (by omega)
        have h1 : (lane8 u ⟨4 * w.val + 1, by omega⟩).getLsbD (k - 8) = false :=
          BitVec.getLsbD_of_ge _ (k - 8) (by omega)
        have h2 : (lane8 u ⟨4 * w.val + 2, by omega⟩).getLsbD (k - 16) = false :=
          BitVec.getLsbD_of_ge _ (k - 16) (by omega)
        rw [h0, h1, h2]
        simp only [lane8, BitVec.getLsbD_extractLsb', h8, h16, h24, hk24, hk32,
          decide_true, decide_false, Bool.not_false, Bool.and_false, Bool.true_and,
          Bool.or_false, Bool.false_or]
        congr 1; omega

private theorem lane8_orr_shift8 (acc : BitVec 128) (b : BitVec 8) (j : Nat) (e : Fin 16) :
    lane8 (acc ||| (b.zeroExtend 128 <<< (j * 8))) e =
      if e.val = j then lane8 acc e ||| b else lane8 acc e := by
  by_cases hej : e.val = j
  · subst hej
    simp only [↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    have hge : ¬(8 * e.val + k < e.val * 8) := by omega
    have hsub : 8 * e.val + k - e.val * 8 = k := by omega
    have hk128 : k < 128 := by omega
    have hek : 8 * e.val + k < 128 := by omega
    simp only [lane8, BitVec.zeroExtend, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, hk, hge, hsub, hk128, hek,
      decide_true, decide_false, Bool.not_false, Bool.true_and]
  · simp only [hej, ↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    have hek : 8 * e.val + k < 128 := by omega
    by_cases hlt : 8 * e.val + k < j * 8
    · simp only [lane8, BitVec.zeroExtend, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or,
        BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, hk, hek, hlt,
        decide_true, Bool.not_true, Bool.and_false, Bool.false_and, Bool.or_false]
    · have hout : b.getLsbD (8 * e.val + k - j * 8) = false :=
        BitVec.getLsbD_of_ge b _ (by omega)
      simp only [lane8, BitVec.zeroExtend, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or,
        BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, hk, hek, hlt, hout,
        decide_true, decide_false, Bool.not_false, Bool.and_false, Bool.or_false]

private theorem lane8_foldl_bytes (n : Nat) (f : Nat → BitVec 8) (e : Fin 16) :
    lane8 ((List.range n).foldl (fun acc j => acc ||| ((f j).zeroExtend 128 <<< (j * 8))) 0#128) e =
      if e.val < n then f e.val else 0#8 := by
  induction n with
  | zero =>
    simp only [List.range_zero, List.foldl_nil, Nat.not_lt_zero, ↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [lane8, hk]
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        lane8_orr_shift8, ih]
    by_cases hem : e.val = m
    · subst hem; simp
    · have hiff : (e.val < m + 1) ↔ (e.val < m) := by omega
      simp [hem, hiff]

private theorem getSimdLane8_eq_zext (v : BitVec 128) (i : Fin 16) :
    Arm64.getSimdLane v 8 i.val = (lane8 v i).zeroExtend 128 := by
  dsimp only [Arm64.getSimdLane]
  have hm : (1#128 <<< 8) - 1#128 = (0xff#8).zeroExtend 128 := rfl
  rw [hm]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  by_cases h8 : k < 8
  · have hb8 : (0xff#8 : BitVec 8).getLsbD k = true := by revert k hk h8; decide
    simp only [BitVec.zeroExtend, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_setWidth, hk, h8, hb8, decide_true, Bool.true_and, Bool.and_true,
      lane8, BitVec.getLsbD_extractLsb', Nat.mul_comm]
  · have hb8 : (0xff#8 : BitVec 8).getLsbD k = false := BitVec.getLsbD_of_ge _ k (by omega)
    simp only [BitVec.zeroExtend, BitVec.getLsbD_and, BitVec.getLsbD_setWidth, hk, hb8,
      decide_true, Bool.and_false,
      BitVec.getLsbD_of_ge (lane8 v i) k (by omega)]

private theorem lane8_deinterleave4 (sIdx : Fin 4) (u0 u1 u2 u3 : BitVec 128) (e : Fin 16) :
    lane8 (simdDeinterleaveReg true 0#2 4 sIdx.val u0 u1 u2 u3) e =
      lane8 (match e.val / 4 with | 0 => u0 | 1 => u1 | 2 => u2 | _ => u3)
        ⟨(4 * e.val + sIdx.val) % 16, by omega⟩ := by
  dsimp only [simdDeinterleaveReg]
  have h16 : (if true then 128 else 64) / (8 <<< (0#2 : BitVec 2).toNat) = 16 := rfl
  have he8 : (8 <<< (0#2 : BitVec 2).toNat) = 8 := rfl
  rw [h16]
  simp only [he8]
  let fn1 := fun (acc : BitVec 128) (j : Nat) =>
    acc |||
      (Arm64.getSimdLane
        (match (j * 4 + sIdx.val) / 16 with | 0 => u0 | 1 => u1 | 2 => u2 | _ => u3)
        8 ((j * 4 + sIdx.val) % 16) <<< (j * 8))
  let fn2 := fun (acc : BitVec 128) (j : Nat) =>
    acc |||
      ((lane8 (match (j * 4 + sIdx.val) / 16 with | 0 => u0 | 1 => u1 | 2 => u2 | _ => u3)
        ⟨(j * 4 + sIdx.val) % 16, by omega⟩).zeroExtend 128 <<< (j * 8))
  have hfn : fn1 = fn2 := by
    funext acc j
    dsimp only [fn1, fn2]
    rw [getSimdLane8_eq_zext _ ⟨(j * 4 + sIdx.val) % 16, by omega⟩]
  change lane8 ((List.range 16).foldl fn1 0#128) e = _
  rw [hfn, lane8_foldl_bytes 16 _ e]
  simp only [e.isLt, ↓reduceIte]
  have hmul : e.val * 4 = 4 * e.val := by omega
  have hdiv : (4 * e.val + sIdx.val) / 16 = e.val / 4 := by omega
  simp only [hmul]
  simp only [hdiv]

private theorem lane32_pack16x8_zext (b0 b1 b2 b3 : BitVec 8) :
    let f : Fin 16 → BitVec 8 := fun i =>
      if i.val = 0 then b0 else if i.val = 4 then b1
      else if i.val = 8 then b2 else if i.val = 12 then b3 else 0#8
    ∀ w : Fin 4,
      lane32 (pack16x8 f) w =
        (match w.val with | 0 => b0 | 1 => b1 | 2 => b2 | _ => b3).zeroExtend 32 := by
  intro f w
  rw [← reassemble_lane32 (pack16x8 f) w]
  induction w using fin4_cases <;>
    simp [f, lane8_pack16x8]

private theorem lane32_tbl_deint_gen {mask : BitVec 128} {g : Fin 4}
    (sIdx : Fin 4) (u0 u1 u2 u3 : BitVec 128) (w : Fin 4)
    (hm0  : (lane8 mask ⟨0,  by decide⟩).toNat = 4 * g.val + 0)
    (hm4  : (lane8 mask ⟨4,  by decide⟩).toNat = 4 * g.val + 1)
    (hm8  : (lane8 mask ⟨8,  by decide⟩).toNat = 4 * g.val + 2)
    (hm12 : (lane8 mask ⟨12, by decide⟩).toNat = 4 * g.val + 3)
    (hm_other : ∀ i : Fin 16, i.val ≠ 0 → i.val ≠ 4 → i.val ≠ 8 → i.val ≠ 12 →
      16 ≤ (lane8 mask i).toNat) :
    lane32 (simdTbl16b (simdDeinterleaveReg true 0#2 4 sIdx.val u0 u1 u2 u3) mask) w =
      (lane8 (match g.val with | 0 => u0 | 1 => u1 | 2 => u2 | _ => u3)
        ⟨4 * w.val + sIdx.val, by omega⟩).zeroExtend 32 := by
  let ug := match g.val with | 0 => u0 | 1 => u1 | 2 => u2 | _ => u3
  have htbl : simdTbl16b (simdDeinterleaveReg true 0#2 4 sIdx.val u0 u1 u2 u3) mask =
      pack16x8 fun i =>
        if i.val = 0 then lane8 ug ⟨sIdx.val, by omega⟩
        else if i.val = 4 then lane8 ug ⟨4 + sIdx.val, by omega⟩
        else if i.val = 8 then lane8 ug ⟨8 + sIdx.val, by omega⟩
        else if i.val = 12 then lane8 ug ⟨12 + sIdx.val, by omega⟩
        else 0#8 := by
    dsimp only [simdTbl16b]
    congr 1; funext i
    by_cases h0 : i = ⟨0, by decide⟩
    · subst h0; simp only [hm0]
      have hlt : 4 * g.val + 0 < 16 := by omega
      simp only [hlt, ↓reduceDIte, ↓reduceIte]
      rw [lane8_deinterleave4 sIdx u0 u1 u2 u3 ⟨4 * g.val + 0, hlt⟩]
      have hd : (4 * g.val + 0) / 4 = g.val := by omega
      simp only [ug, hd]; congr 1; ext; dsimp; omega
    · by_cases h4 : i = ⟨4, by decide⟩
      · subst h4; simp only [hm4]
        have hlt : 4 * g.val + 1 < 16 := by omega
        simp only [hlt, ↓reduceDIte, ↓reduceIte, Nat.reduceEqDiff]
        rw [lane8_deinterleave4 sIdx u0 u1 u2 u3 ⟨4 * g.val + 1, hlt⟩]
        have hd : (4 * g.val + 1) / 4 = g.val := by omega
        simp only [ug, hd]; congr 1; ext; dsimp; omega
      · by_cases h8 : i = ⟨8, by decide⟩
        · subst h8; simp only [hm8]
          have hlt : 4 * g.val + 2 < 16 := by omega
          simp only [hlt, ↓reduceDIte, ↓reduceIte, Nat.reduceEqDiff]
          rw [lane8_deinterleave4 sIdx u0 u1 u2 u3 ⟨4 * g.val + 2, hlt⟩]
          have hd : (4 * g.val + 2) / 4 = g.val := by omega
          simp only [ug, hd]; congr 1; ext; dsimp; omega
        · by_cases h12 : i = ⟨12, by decide⟩
          · subst h12; simp only [hm12]
            have hlt : 4 * g.val + 3 < 16 := by omega
            simp only [hlt, ↓reduceDIte, ↓reduceIte, Nat.reduceEqDiff]
            rw [lane8_deinterleave4 sIdx u0 u1 u2 u3 ⟨4 * g.val + 3, hlt⟩]
            have hd : (4 * g.val + 3) / 4 = g.val := by omega
            simp only [ug, hd]; congr 1; ext; dsimp; omega
          · have hv0 : i.val ≠ 0 := fun e => h0 (Fin.ext e)
            have hv4 : i.val ≠ 4 := fun e => h4 (Fin.ext e)
            have hv8 : i.val ≠ 8 := fun e => h8 (Fin.ext e)
            have hv12 : i.val ≠ 12 := fun e => h12 (Fin.ext e)
            have hge := hm_other i hv0 hv4 hv8 hv12
            simp [hv0, hv4, hv8, hv12, show ¬((lane8 mask i).toNat < 16) by omega]
  rw [htbl, lane32_pack16x8_zext]
  induction w using fin4_cases <;> simp [ug]

theorem lane32_tbl_deint_off860 (sIdx : Fin 4) (u0 u1 u2 u3 : BitVec 128) (w : Fin 4) :
    lane32 (simdTbl16b (simdDeinterleaveReg true 0#2 4 sIdx.val u0 u1 u2 u3)
      0xffffff03ffffff02ffffff01ffffff00#128) w =
      (lane8 u0 ⟨4 * w.val + sIdx.val, by omega⟩).zeroExtend 32 :=
  lane32_tbl_deint_gen (g := 0) sIdx u0 u1 u2 u3 w
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem lane32_tbl_deint_off870 (sIdx : Fin 4) (u0 u1 u2 u3 : BitVec 128) (w : Fin 4) :
    lane32 (simdTbl16b (simdDeinterleaveReg true 0#2 4 sIdx.val u0 u1 u2 u3)
      0xffffff07ffffff06ffffff05ffffff04#128) w =
      (lane8 u1 ⟨4 * w.val + sIdx.val, by omega⟩).zeroExtend 32 :=
  lane32_tbl_deint_gen (g := 1) sIdx u0 u1 u2 u3 w
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem lane32_tbl_deint_off880 (sIdx : Fin 4) (u0 u1 u2 u3 : BitVec 128) (w : Fin 4) :
    lane32 (simdTbl16b (simdDeinterleaveReg true 0#2 4 sIdx.val u0 u1 u2 u3)
      0xffffff0bffffff0affffff09ffffff08#128) w =
      (lane8 u2 ⟨4 * w.val + sIdx.val, by omega⟩).zeroExtend 32 :=
  lane32_tbl_deint_gen (g := 2) sIdx u0 u1 u2 u3 w
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem lane32_tbl_deint_off890 (sIdx : Fin 4) (u0 u1 u2 u3 : BitVec 128) (w : Fin 4) :
    lane32 (simdTbl16b (simdDeinterleaveReg true 0#2 4 sIdx.val u0 u1 u2 u3)
      0xffffff0fffffff0effffff0dffffff0c#128) w =
      (lane8 u3 ⟨4 * w.val + sIdx.val, by omega⟩).zeroExtend 32 :=
  lane32_tbl_deint_gen (g := 3) sIdx u0 u1 u2 u3 w
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Bundled Stage A1 reassembly (`+0x3888 .. +0x3948`): `ld4` + `16 × tbl` + `shl`/`orr`
recovers `(u0, u1, u2, u3)`. -/
theorem stageA1_reassemble_eq (u0 u1 u2 u3 : BitVec 128) :
    let d0 := simdDeinterleaveReg true 0#2 4 0 u0 u1 u2 u3
    let d1 := simdDeinterleaveReg true 0#2 4 1 u0 u1 u2 u3
    let d2 := simdDeinterleaveReg true 0#2 4 2 u0 u1 u2 u3
    let d3 := simdDeinterleaveReg true 0#2 4 3 u0 u1 u2 u3
    let m0 := 0xffffff03ffffff02ffffff01ffffff00#128
    let m1 := 0xffffff07ffffff06ffffff05ffffff04#128
    let m2 := 0xffffff0bffffff0affffff09ffffff08#128
    let m3 := 0xffffff0fffffff0effffff0dffffff0c#128
    ((simdShl4s (simdTbl16b d1 m0) 8 ||| simdTbl16b d0 m0) |||
      (simdShl4s (simdTbl16b d2 m0) 16 ||| simdShl4s (simdTbl16b d3 m0) 24)) = u0 ∧
    ((simdShl4s (simdTbl16b d1 m1) 8 ||| simdTbl16b d0 m1) |||
      (simdShl4s (simdTbl16b d2 m1) 16 ||| simdShl4s (simdTbl16b d3 m1) 24)) = u1 ∧
    ((simdShl4s (simdTbl16b d1 m2) 8 ||| simdTbl16b d0 m2) |||
      (simdShl4s (simdTbl16b d2 m2) 16 ||| simdShl4s (simdTbl16b d3 m2) 24)) = u2 ∧
    ((simdShl4s (simdTbl16b d1 m3) 8 ||| simdTbl16b d0 m3) |||
      (simdShl4s (simdTbl16b d2 m3) 16 ||| simdShl4s (simdTbl16b d3 m3) 24)) = u3 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply ext_lane32; intro w
    simp only [lane32_orr, lane32_simdShl4s,
      lane32_tbl_deint_off860 ⟨0, by decide⟩, lane32_tbl_deint_off860 ⟨1, by decide⟩,
      lane32_tbl_deint_off860 ⟨2, by decide⟩, lane32_tbl_deint_off860 ⟨3, by decide⟩]
    exact reassemble_lane32 u0 w
  · apply ext_lane32; intro w
    simp only [lane32_orr, lane32_simdShl4s,
      lane32_tbl_deint_off870 ⟨0, by decide⟩, lane32_tbl_deint_off870 ⟨1, by decide⟩,
      lane32_tbl_deint_off870 ⟨2, by decide⟩, lane32_tbl_deint_off870 ⟨3, by decide⟩]
    exact reassemble_lane32 u1 w
  · apply ext_lane32; intro w
    simp only [lane32_orr, lane32_simdShl4s,
      lane32_tbl_deint_off880 ⟨0, by decide⟩, lane32_tbl_deint_off880 ⟨1, by decide⟩,
      lane32_tbl_deint_off880 ⟨2, by decide⟩, lane32_tbl_deint_off880 ⟨3, by decide⟩]
    exact reassemble_lane32 u2 w
  · apply ext_lane32; intro w
    simp only [lane32_orr, lane32_simdShl4s,
      lane32_tbl_deint_off890 ⟨0, by decide⟩, lane32_tbl_deint_off890 ⟨1, by decide⟩,
      lane32_tbl_deint_off890 ⟨2, by decide⟩, lane32_tbl_deint_off890 ⟨3, by decide⟩]
    exact reassemble_lane32 u3 w

/-! ## 2. Stage A2 & Stage B (`swarLo`, `swarHi`, `coeffRow`) -/

@[expose] def uPairWord (x y : BitVec 128) (w : Fin 8) : BitVec 32 :=
  if h : w.val < 4 then lane32 x ⟨w.val, h⟩ else lane32 y ⟨w.val - 4, by omega⟩

@[expose] def swarLo (x y : BitVec 128) : BitVec 128 :=
  pack8x16 fun w => (cbd2SwarSum (uPairWord x y w)).truncate 16

@[expose] def swarHi (x y : BitVec 128) : BitVec 128 :=
  pack8x16 fun w => (cbd2SwarSum (uPairWord x y w) >>> 16).truncate 16

@[expose] def coeffRow (x y : BitVec 128) (j : Fin 8) : BitVec 128 :=
  pack8x16 fun w => cbd2CoeffFromWord (uPairWord x y w) j

theorem lane32_mask_0x55 :
    ∀ i : Fin 4, lane32 0x55555555555555555555555555555555#128 i = 0x55555555#32 := by
  decide

theorem lane16_eq_of_lane32 (v : BitVec 128) (i : Fin 8) :
    lane16 v i =
      if i.val % 2 = 0 then (lane32 v ⟨i.val / 2, by omega⟩).truncate 16
      else (lane32 v ⟨i.val / 2, by omega⟩ >>> 16).truncate 16 := by
  by_cases hev : i.val % 2 = 0
  · simp only [hev, ↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    simp only [lane16, lane32, BitVec.truncate_eq_setWidth, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_setWidth, hb, decide_true, Bool.true_and, show b < 32 by omega]
    congr 1; omega
  · simp only [hev, ↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    simp only [lane16, lane32, BitVec.truncate_eq_setWidth, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hb, decide_true, Bool.true_and,
      show 16 + b < 32 by omega]
    congr 1; omega

theorem stageB1_swar_eq (x y : BitVec 128) :
    let dx := simdAdd4s (simdUshr4s x 1 &&& 0x55555555555555555555555555555555#128)
      (x &&& 0x55555555555555555555555555555555#128)
    let dy := simdAdd4s (simdUshr4s y 1 &&& 0x55555555555555555555555555555555#128)
      (y &&& 0x55555555555555555555555555555555#128)
    simdUzp1_8h dx dy = swarLo x y ∧
    simdUzp2_8h dx dy = swarHi x y ∧
    simdAddhn2_8h
      (simdAddhn4h (simdUshr4s x 1 &&& 0x55555555555555555555555555555555#128)
        (x &&& 0x55555555555555555555555555555555#128))
      (simdUshr4s y 1 &&& 0x55555555555555555555555555555555#128)
      (y &&& 0x55555555555555555555555555555555#128) = swarHi x y := by
  dsimp only
  have hdx : ∀ (n : Nat) (hn : n < 4),
      lane32 (simdAdd4s (simdUshr4s x 1 &&& 0x55555555555555555555555555555555#128)
        (x &&& 0x55555555555555555555555555555555#128)) ⟨n, hn⟩ = cbd2SwarSum (lane32 x ⟨n, hn⟩) := by
    intro n hn; simp [lane32_simdAdd4s, lane32_simdUshr4s, lane32_and, lane32_mask_0x55, cbd2SwarSum]
  have hdy : ∀ (n : Nat) (hn : n < 4),
      lane32 (simdAdd4s (simdUshr4s y 1 &&& 0x55555555555555555555555555555555#128)
        (y &&& 0x55555555555555555555555555555555#128)) ⟨n, hn⟩ = cbd2SwarSum (lane32 y ⟨n, hn⟩) := by
    intro n hn; simp [lane32_simdAdd4s, lane32_simdUshr4s, lane32_and, lane32_mask_0x55, cbd2SwarSum]
  refine ⟨?_, ?_, ?_⟩
  · apply ext_lane16; intro w
    rw [swarLo, lane16_pack8x16, lane16_simdUzp1_8h]
    induction w using fin8_cases <;> (dsimp only [uPairWord]; simp [lane16_eq_of_lane32, hdx, hdy])
  · apply ext_lane16; intro w
    rw [swarHi, lane16_pack8x16, lane16_simdUzp2_8h]
    induction w using fin8_cases <;> (dsimp only [uPairWord]; simp [lane16_eq_of_lane32, hdx, hdy])
  · apply ext_lane16; intro w
    rw [swarHi, lane16_pack8x16, lane16_simdAddhn2_8h]
    induction w using fin8_cases <;>
      (dsimp only [uPairWord]
       simp [lane16_simdAddhn4h, lane32_simdUshr4s, lane32_and, lane32_mask_0x55, cbd2SwarSum])

private theorem bic16_ushr8 (h : BitVec 16) : (h >>> 8) &&& 0xff03#16 = (h >>> 8) &&& 3#16 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_and, BitVec.getLsbD_and]
  by_cases hk8 : k < 8
  · have hm : (0xff03#16 : BitVec 16).getLsbD k = (3#16 : BitVec 16).getLsbD k := by
      revert k hk hk8; decide
    rw [hm]
  · rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_of_ge h (8 + k) (by omega),
        Bool.false_and, Bool.false_and]

private theorem bic16_ushr10 (h : BitVec 16) : (h >>> 10) &&& 0xffc3#16 = (h >>> 10) &&& 3#16 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_and, BitVec.getLsbD_and]
  by_cases hk6 : k < 6
  · have hm : (0xffc3#16 : BitVec 16).getLsbD k = (3#16 : BitVec 16).getLsbD k := by
      revert k hk hk6; decide
    rw [hm]
  · rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_of_ge h (10 + k) (by omega),
        Bool.false_and, Bool.false_and]

private theorem bic16_ushr12 (h : BitVec 16) : (h >>> 12) &&& 0xfff3#16 = (h >>> 12) &&& 3#16 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_and, BitVec.getLsbD_and]
  by_cases hk4 : k < 4
  · have hm : (0xfff3#16 : BitVec 16).getLsbD k = (3#16 : BitVec 16).getLsbD k := by
      revert k hk hk4; decide
    rw [hm]
  · rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_of_ge h (12 + k) (by omega),
        Bool.false_and, Bool.false_and]

private theorem nobic16_ushr14 (h : BitVec 16) : h >>> 14 = (h >>> 14) &&& 3#16 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_and]
  by_cases hk2 : k < 2
  · have hm : (3#16 : BitVec 16).getLsbD k = true := by revert k hk hk2; decide
    rw [hm, Bool.and_true]
  · rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_of_ge h (14 + k) (by omega), Bool.false_and]

private theorem setWidth16_sub32 (a b : BitVec 32) :
    (a - b).truncate 16 = a.truncate 16 - b.truncate 16 := by
  apply BitVec.eq_of_toNat_eq
  have ha := a.isLt; have hb := b.isLt
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_sub]
  omega

private theorem trunc16_shr_and3_single (d : BitVec 32) (s : Nat) (hs : s ≤ 14) :
    ((d.truncate 16 >>> s) &&& 3#16) = (((d >>> s) &&& 3#32).truncate 16) := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_and, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_and]
  by_cases hk2 : k < 2
  · have hm16 : (3#16 : BitVec 16).getLsbD k = true := by revert k hk hk2; decide
    have hm32 : (3#32 : BitVec 32).getLsbD k = true := by revert k hk hk2; decide
    rw [hm16, hm32]
    simp [hk, show s + k < 16 by omega]
  · have hm16 : (3#16 : BitVec 16).getLsbD k = false := by revert k hk hk2; decide
    have hm32 : (3#32 : BitVec 32).getLsbD k = false := by revert k hk hk2; decide
    rw [hm16, hm32, Bool.and_false, Bool.and_false, Bool.and_false]

private theorem trunc16_sub_and3 (d : BitVec 32) (sh : Nat) (hsh : sh ≤ 12) :
    (((d.truncate 16 >>> sh) &&& 3#16) - ((d.truncate 16 >>> (sh + 2)) &&& 3#16)) =
      (((d >>> sh) &&& 3#32) - ((d >>> (sh + 2)) &&& 3#32)).truncate 16 := by
  rw [setWidth16_sub32,
      trunc16_shr_and3_single d sh (by omega),
      trunc16_shr_and3_single d (sh + 2) (by omega)]

private theorem ushiftRight32_add (d : BitVec 32) (a b : Nat) :
    (d >>> a) >>> b = d >>> (a + b) := by
  apply BitVec.eq_of_getLsbD_eq; intro k _
  simp only [BitVec.getLsbD_ushiftRight]
  congr 1; omega

private theorem trunc16_hi_sub_and3 (d : BitVec 32) (sh : Nat) (hsh : sh ≤ 12) :
    (((((d >>> 16).truncate 16) >>> sh) &&& 3#16) -
      ((((d >>> 16).truncate 16) >>> (sh + 2)) &&& 3#16)) =
      (((d >>> (16 + sh)) &&& 3#32) - ((d >>> (16 + sh + 2)) &&& 3#32)).truncate 16 := by
  rw [trunc16_sub_and3 (d >>> 16) sh hsh,
      ushiftRight32_add d 16 sh,
      ushiftRight32_add d 16 (sh + 2),
      Nat.add_assoc]

theorem stageB2_rows_eq (x y : BitVec 128) :
    let m3   := 0x00030003000300030003000300030003#128
    let mfc  := 0xff03ff03ff03ff03ff03ff03ff03ff03#128
    let m3c  := 0xffc3ffc3ffc3ffc3ffc3ffc3ffc3ffc3#128
    let m0c  := 0xfff3fff3fff3fff3fff3fff3fff3fff3#128
    let sL := swarLo x y
    let sH := swarHi x y
    simdSub8h (sL &&& m3) (simdUshr8h sL 2 &&& m3) = coeffRow x y 0 ∧
    simdSub8h (simdUshr8h sL 4 &&& m3) (simdUshr8h sL 6 &&& m3) = coeffRow x y 1 ∧
    simdSub8h (simdUshr8h sL 8 &&& mfc) (simdUshr8h sL 10 &&& m3c) = coeffRow x y 2 ∧
    simdSub8h (simdUshr8h sL 12 &&& m0c) (simdUshr8h sL 14) = coeffRow x y 3 ∧
    simdSub8h (sH &&& m3) (simdUshr8h sH 2 &&& m3) = coeffRow x y 4 ∧
    simdSub8h (simdUshr8h sH 4 &&& m3) (simdUshr8h sH 6 &&& m3) = coeffRow x y 5 ∧
    simdSub8h (simdUshr8h sH 8 &&& mfc) (simdUshr8h sH 10 &&& m3c) = coeffRow x y 6 ∧
    simdSub8h (simdUshr8h sH 12 &&& m0c) (simdUshr8h sH 14) = coeffRow x y 7 := by
  have hm3  : ∀ i : Fin 8, lane16 0x00030003000300030003000300030003#128 i = 3#16 := by decide
  have hmfc : ∀ i : Fin 8, lane16 0xff03ff03ff03ff03ff03ff03ff03ff03#128 i = 0xff03#16 := by decide
  have hm3c : ∀ i : Fin 8, lane16 0xffc3ffc3ffc3ffc3ffc3ffc3ffc3ffc3#128 i = 0xffc3#16 := by decide
  have hm0c : ∀ i : Fin 8, lane16 0xfff3fff3fff3fff3fff3fff3fff3fff3#128 i = 0xfff3#16 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply ext_lane16; intro w
    simp only [coeffRow, swarLo, cbd2CoeffFromWord, lane16_simdSub8h, lane16_and,
      lane16_simdUshr8h, lane16_pack8x16, hm3, Fin.val_zero, Nat.mul_zero, Nat.zero_add]
    have h0 : ∀ v : BitVec 16, v &&& 3#16 = (v >>> 0) &&& 3#16 := by simp
    rw [h0]; exact trunc16_sub_and3 (cbd2SwarSum (uPairWord x y w)) 0 (by decide)
  · apply ext_lane16; intro w
    simp only [coeffRow, swarLo, cbd2CoeffFromWord, lane16_simdSub8h, lane16_and,
      lane16_simdUshr8h, lane16_pack8x16, hm3, Fin.val_one, Nat.mul_one]
    exact trunc16_sub_and3 (cbd2SwarSum (uPairWord x y w)) 4 (by decide)
  · apply ext_lane16; intro w
    simp only [coeffRow, swarLo, cbd2CoeffFromWord, lane16_simdSub8h, lane16_and,
      lane16_simdUshr8h, lane16_pack8x16, hmfc, hm3c, bic16_ushr8, bic16_ushr10]
    exact trunc16_sub_and3 (cbd2SwarSum (uPairWord x y w)) 8 (by decide)
  · apply ext_lane16; intro w
    simp only [coeffRow, swarLo, cbd2CoeffFromWord, lane16_simdSub8h, lane16_and,
      lane16_simdUshr8h, lane16_pack8x16, hm0c, bic16_ushr12]
    rw [nobic16_ushr14]
    exact trunc16_sub_and3 (cbd2SwarSum (uPairWord x y w)) 12 (by decide)
  · apply ext_lane16; intro w
    simp only [coeffRow, swarHi, cbd2CoeffFromWord, lane16_simdSub8h, lane16_and,
      lane16_simdUshr8h, lane16_pack8x16, hm3]
    have h0 : ∀ v : BitVec 16, v &&& 3#16 = (v >>> 0) &&& 3#16 := by simp
    rw [h0]; exact trunc16_hi_sub_and3 (cbd2SwarSum (uPairWord x y w)) 0 (by decide)
  · apply ext_lane16; intro w
    simp only [coeffRow, swarHi, cbd2CoeffFromWord, lane16_simdSub8h, lane16_and,
      lane16_simdUshr8h, lane16_pack8x16, hm3]
    exact trunc16_hi_sub_and3 (cbd2SwarSum (uPairWord x y w)) 4 (by decide)
  · apply ext_lane16; intro w
    simp only [coeffRow, swarHi, cbd2CoeffFromWord, lane16_simdSub8h, lane16_and,
      lane16_simdUshr8h, lane16_pack8x16, hmfc, hm3c, bic16_ushr8, bic16_ushr10]
    exact trunc16_hi_sub_and3 (cbd2SwarSum (uPairWord x y w)) 8 (by decide)
  · apply ext_lane16; intro w
    simp only [coeffRow, swarHi, cbd2CoeffFromWord, lane16_simdSub8h, lane16_and,
      lane16_simdUshr8h, lane16_pack8x16, hm0c, bic16_ushr12]
    rw [nobic16_ushr14]
    exact trunc16_hi_sub_and3 (cbd2SwarSum (uPairWord x y w)) 12 (by decide)

/-! ## 3. Stage C (`8 × 8` `i16` Transpose Helpers & `PolyVec128 (neonCbd2Poly16 bs)` Bridge) -/

@[expose] def tbl2Byte (t0 t1 : BitVec 128) (b : BitVec 8) : BitVec 8 :=
  if h0 : b.toNat < 16 then lane8 t0 ⟨b.toNat, h0⟩
  else if h1 : b.toNat < 32 then lane8 t1 ⟨b.toNat - 16, by omega⟩
  else 0#8

theorem lane16_simdTbl2_16b (t0 t1 vm : BitVec 128) (i : Fin 8) :
    lane16 (simdTbl2_16b t0 t1 vm) i =
      tbl2Byte t0 t1 (lane8 vm ⟨2 * i.val + 1, by omega⟩) ++
        tbl2Byte t0 t1 (lane8 vm ⟨2 * i.val, by omega⟩) := by
  have hbyte : ∀ k : Fin 16, lane8 (simdTbl2_16b t0 t1 vm) k = tbl2Byte t0 t1 (lane8 vm k) := by
    intro k; dsimp only [simdTbl2_16b, tbl2Byte]; rw [lane8_pack16x8]
  rw [← hbyte ⟨2 * i.val + 1, by omega⟩, ← hbyte ⟨2 * i.val, by omega⟩]
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  simp only [lane16, lane8, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hb,
    decide_true, Bool.true_and]
  by_cases h8 : b < 8
  · simp [h8]; congr 1; omega
  · simp [h8, show b - 8 < 8 by omega]; congr 1; omega

theorem lane8_pair_eq_lane16 (v : BitVec 128) (m : Fin 8) :
    lane8 v ⟨2 * m.val + 1, by omega⟩ ++ lane8 v ⟨2 * m.val, by omega⟩ = lane16 v m := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  simp only [lane16, lane8, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hb,
    decide_true, Bool.true_and]
  by_cases h8 : b < 8
  · simp [h8]; congr 1; omega
  · simp [h8, show b - 8 < 8 by omega]; congr 1; omega

theorem lane16_simdIns32_lane32 (vd : BitVec 128) (dstIdx : Nat) (vn : BitVec 128)
    (srcIdx : Fin 4) (i : Fin 8) :
    lane16 (simdIns32 vd dstIdx (lane32 vn srcIdx)) i =
      if i.val / 2 = dstIdx then lane16 vn ⟨2 * srcIdx.val + i.val % 2, by omega⟩
      else lane16 vd i := by
  rw [lane16_eq_of_lane32 (simdIns32 vd dstIdx (lane32 vn srcIdx)) i, lane32_simdIns32]
  by_cases h : i.val / 2 = dstIdx
  · simp only [h, ↓reduceIte]
    rw [lane16_eq_of_lane32 vn ⟨2 * srcIdx.val + i.val % 2, by omega⟩]
    have hdiv : (⟨(2 * srcIdx.val + i.val % 2) / 2, by omega⟩ : Fin 4) = srcIdx := by
      ext; dsimp; omega
    have hmod : (2 * srcIdx.val + i.val % 2) % 2 = i.val % 2 := by omega
    simp [hdiv, hmod]
  · simp only [h, ↓reduceIte]
    rw [lane16_eq_of_lane32 vd i]

private theorem lane16_eq_of_lane64 (v : BitVec 128) (i : Fin 8) :
    lane16 v i = (lane64 v ⟨i.val / 4, by omega⟩).extractLsb' (16 * (i.val % 4)) 16 := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  simp only [lane16, lane64, BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and,
    show 16 * (i.val % 4) + b < 64 by omega]
  congr 1; omega

theorem lane16_simdIns64_lane64 (vd : BitVec 128) (dstIdx : Nat) (vn : BitVec 128)
    (srcIdx : Fin 2) (i : Fin 8) :
    lane16 (simdIns64 vd dstIdx (lane64 vn srcIdx)) i =
      if i.val / 4 = dstIdx then lane16 vn ⟨4 * srcIdx.val + i.val % 4, by omega⟩
      else lane16 vd i := by
  rw [lane16_eq_of_lane64 (simdIns64 vd dstIdx (lane64 vn srcIdx)) i, lane64_simdIns64]
  by_cases h : i.val / 4 = dstIdx
  · simp only [h, ↓reduceIte]
    rw [lane16_eq_of_lane64 vn ⟨4 * srcIdx.val + i.val % 4, by omega⟩]
    have hdiv : (⟨(4 * srcIdx.val + i.val % 4) / 4, by omega⟩ : Fin 2) = srcIdx := by
      ext; dsimp; omega
    have hmod : (4 * srcIdx.val + i.val % 4) % 4 = i.val % 4 := by omega
    simp [hdiv, hmod]
  · simp only [h, ↓reduceIte]
    rw [lane16_eq_of_lane64 vd i]

@[expose] def transposeRow (a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 128) (w : Fin 8) : BitVec 128 :=
  pack8x16 fun j =>
    lane16 (match j.val with
      | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3
      | 4 => a4 | 5 => a5 | 6 => a6 | _ => a7) w

private theorem hw32_eq_readU32LE (bs : List (BitVec 8)) (m : Nat) :
    word32OfBytesLE bs (4 * m) = readU32LE bs m := by
  dsimp only [word32OfBytesLE, readU32LE]
  have ha : ∀ idx : Nat, bs.toArray.getD idx 0#8 = bs.getD idx 0#8 := by
    intro idx; by_cases h : idx < bs.length <;> simp [Array.getD, List.getD_eq_getElem?_getD, h]
  rw [ha, ha, ha, ha]

theorem lane32_word128OfBytesLE (bs : List (BitVec 8)) (off : Nat) (k : Fin 4) :
    lane32 (word128OfBytesLE bs off) k = word32OfBytesLE bs (off + 4 * k.val) := by
  have hpack : word128OfBytesLE bs off =
      pack4x32 (fun i => word32OfBytesLE bs (off + 4 * i.val)) := by
    dsimp only [word128OfBytesLE, word64OfBytesLE, pack4x32]
    change (word32OfBytesLE bs (off + 8 + 4) ++ word32OfBytesLE bs (off + 8)) ++
        (word32OfBytesLE bs (off + 4) ++ word32OfBytesLE bs off) =
      word32OfBytesLE bs (off + 4 * 3) ++ word32OfBytesLE bs (off + 4 * 2) ++
        word32OfBytesLE bs (off + 4 * 1) ++ word32OfBytesLE bs (off + 4 * 0)
    rw [show off + 8 + 4 = off + 4 * 3 by omega, show off + 8 = off + 4 * 2 by omega,
        show off + 4 * 1 = off + 4 by omega, show off + 4 * 0 = off by omega]
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    simp only [BitVec.getLsbD_append]
    by_cases h32 : b < 32
    · simp [h32, show b < 64 by omega]
    · by_cases h64 : b < 64
      · simp [h32, h64, show b - 32 < 32 by omega]
      · by_cases h96 : b < 96
        · simp [h32, h64, show ¬(b - 32 < 32) by omega,
            show b - 64 < 32 by omega, show b - 32 - 32 = b - 64 by omega]
        · simp [h32, h64, show ¬(b - 32 < 32) by omega, show ¬(b - 32 - 32 < 32) by omega,
            show ¬(b - 64 < 32) by omega, show b - 32 - 32 - 32 = b - 64 - 32 by omega]
  rw [hpack, lane32_pack4x32]

theorem transposeRow_coeffRow_eq {bs : List (BitVec 8)} (_hbs : bs.length = 128)
    (iter half : Nat) (hiter : iter < 2) (hhalf : half < 2) (w : Fin 8) :
    let x := word128OfBytesLE bs (64 * iter + 32 * half)
    let y := word128OfBytesLE bs (64 * iter + 32 * half + 16)
    transposeRow
      (coeffRow x y 0) (coeffRow x y 1) (coeffRow x y 2) (coeffRow x y 3)
      (coeffRow x y 4) (coeffRow x y 5) (coeffRow x y 6) (coeffRow x y 7) w =
      PolyVec128 (neonCbd2Poly16 bs) ⟨16 * iter + 8 * half + w.val, by omega⟩ := by
  intro x y
  apply ext_lane16; intro j
  rw [lane16_polyVec128]
  have hidx : 8 * (16 * iter + 8 * half + w.val) + j.val < 256 := by omega
  have hget : (neonCbd2Poly16 bs).getD (8 * (16 * iter + 8 * half + w.val) + j.val) 0#16 =
      cbd2CoeffFromWord (readU32LE bs ((8 * (16 * iter + 8 * half + w.val) + j.val) / 8))
        ⟨(8 * (16 * iter + 8 * half + w.val) + j.val) % 8, by omega⟩ := by
    unfold neonCbd2Poly16; simp [Array.getD, hidx]
  rw [hget]
  have hdiv : (8 * (16 * iter + 8 * half + w.val) + j.val) / 8 =
      16 * iter + 8 * half + w.val := by omega
  have hmod : (⟨(8 * (16 * iter + 8 * half + w.val) + j.val) % 8, by omega⟩ : Fin 8) = j := by
    ext; simp
  rw [hdiv, hmod]
  have hrow : lane16 (transposeRow
      (coeffRow x y 0) (coeffRow x y 1) (coeffRow x y 2) (coeffRow x y 3)
      (coeffRow x y 4) (coeffRow x y 5) (coeffRow x y 6) (coeffRow x y 7) w) j =
      cbd2CoeffFromWord (uPairWord x y w) j := by
    induction j using fin8_cases <;> simp [transposeRow, coeffRow]
  rw [hrow]
  apply congrArg (cbd2CoeffFromWord · j)
  rw [← hw32_eq_readU32LE]
  dsimp only [uPairWord, x, y]
  split_ifs with hw4
  · rw [lane32_word128OfBytesLE _ _ ⟨w.val, hw4⟩]; exact congrArg (word32OfBytesLE bs) (by dsimp only; omega)
  · rw [lane32_word128OfBytesLE _ _ ⟨w.val - 4, by omega⟩]; exact congrArg (word32OfBytesLE bs) (by dsimp only; omega)

/-! ## 4. `sampleVecCbd2` Unfolding & `cbd2` + Binomial NTT Soundness -/

private theorem map_ofFn_getD_3 (f : Fin 3 → Poly) (g : Poly → Poly) :
    ((Array.ofFn f).map g).getD 0 zeroPoly = g (f 0) ∧
    ((Array.ofFn f).map g).getD 1 zeroPoly = g (f 1) ∧
    ((Array.ofFn f).map g).getD 2 zeroPoly = g (f 2) := by
  rw [Array.map_ofFn]
  unfold Array.getD
  have hsz : (Array.ofFn (g ∘ f)).size = 3 := Array.size_ofFn
  refine ⟨?_, ?_, ?_⟩ <;> { simp only [hsz, Nat.reduceLT, ↓reduceDIte]; exact Array.getElem_ofFn (h := by simp) }

theorem sampleVecCbd2_sHat_getD {sigma : List (BitVec 8)} (hsig : sigma.length = 32) :
    ((sampleVecCbd2 3 sigma 0).map polyNtt).getD 0 zeroPoly =
      polyNtt (samplePolyCbd2 (shake256List 128 (sigma ++ [0#8]))) ∧
    ((sampleVecCbd2 3 sigma 0).map polyNtt).getD 1 zeroPoly =
      polyNtt (samplePolyCbd2 (shake256List 128 (sigma ++ [1#8]))) ∧
    ((sampleVecCbd2 3 sigma 0).map polyNtt).getD 2 zeroPoly =
      polyNtt (samplePolyCbd2 (shake256List 128 (sigma ++ [2#8]))) := by
  have htake : sigma.take 32 = sigma := by rw [← hsig, List.take_length]
  unfold sampleVecCbd2; rw [htake]; exact map_ofFn_getD_3 _ polyNtt

theorem sampleVecCbd2_eHat_getD {sigma : List (BitVec 8)} (hsig : sigma.length = 32) :
    ((sampleVecCbd2 3 sigma 3).map polyNtt).getD 0 zeroPoly =
      polyNtt (samplePolyCbd2 (shake256List 128 (sigma ++ [3#8]))) ∧
    ((sampleVecCbd2 3 sigma 3).map polyNtt).getD 1 zeroPoly =
      polyNtt (samplePolyCbd2 (shake256List 128 (sigma ++ [4#8]))) ∧
    ((sampleVecCbd2 3 sigma 3).map polyNtt).getD 2 zeroPoly =
      polyNtt (samplePolyCbd2 (shake256List 128 (sigma ++ [5#8]))) := by
  have htake : sigma.take 32 = sigma := by rw [← hsig, List.take_length]
  unfold sampleVecCbd2; rw [htake]; exact map_ofFn_getD_3 _ polyNtt

@[simp] theorem neonCbd2Poly16_size (bs : List (BitVec 8)) :
    (neonCbd2Poly16 bs).size = 256 := by simp [neonCbd2Poly16]

@[simp] theorem neonPolyNttBinomial16_size {p : Poly16} (hp : p.size = 256) :
    (neonPolyNttBinomial16 p).size = 256 := by
  rw [← vecPolyNttBinom_eq hp]
  exact vec128ToPoly16_size _

theorem binomNtt_cbd2_spec {bs : List (BitVec 8)} (hbs : bs.length = 128) :
    let out := neonPolyNttBinomial16 (neonCbd2Poly16 bs)
    PolyBounded16 1664 out ∧ PolyRepresents out (polyNtt (samplePolyCbd2 bs)) := by
  dsimp only
  obtain ⟨hbnd2, hrep⟩ := neonCbd2Poly16_spec hbs
  have hbnd3 : PolyBounded16 3 (neonCbd2Poly16 bs) := polyBounded16_mono (by omega) hbnd2
  have hf : (samplePolyCbd2 bs).size = 256 := by simp [samplePolyCbd2]
  obtain ⟨_, hbndOut, hrepOut⟩ := neonPolyNttBinomial16_spec hbnd3 hrep hf
  exact ⟨hbndOut, hrepOut⟩

end LibsignalBinary.Proofs.Crypto.MlKem.FromSeedCbdPure
