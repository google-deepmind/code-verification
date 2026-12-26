/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.V5.MidProg.Rules
public import ProofLib.Arm64.V4.Arm64RawSimd
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.GF16
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkVDecBase
import ProofLib.Arm64.V5
import ProofLib.Arm64.BV.SimdEval
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Spqr.PolyNextChunkPure
import GeneratedLean.SpqrAtoms

/-!
# SPQR v1.6.0 `PolyEncoder::next_chunk` V5 Enumeration & Completeness Check (`B35..B51`, `B147..B154`)

Proves the `PolyEncoder::enumerate_pts` allocation + SIMD/scalar copy loops (`B35..B47`, `B147..B154`)
and `Poly::check_complete_points` (`B48..B51 → B52`), plus shared 16-bit NEON `ST2` pure lemmas reused
by `PolyNextChunkVDecBasisGen`.
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Spqr.PolyNextChunkVDecEnum

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp Dfrac Entails emp ptsTo ptsToU16 ptsToU32 ptsToU64 ptsToU128 ptsToUninit
  ptsTo_nil ptsTo_append ptsToUninit_zero ptsToUninit_add
  sepConj_emp emp_sepConj sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  pure_sepConj_intro_left pure_sepConj_elim_left
  length_leBytes16 length_leBytes32 length_leBytes64 length_leBytes128
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open CryptoVerification.LibsignalSpqrV1 (GF16 Pt PolyEncoder)
open LibsignalBinary.Proofs.Spqr.Defs (
  gf16ListLeBytes gf16ListLeBytes_length ptListLeBytes ptListLeBytes_length
)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkVDecBase (
  pnCtx pnExt pnExt_alloc pnExt_noAlloc
  SimdRegsOk simdRegsOk_of_preserveLow64 OptPtVecBlock bv_add_ofNat_add
)
open LibsignalBinary.Generated.Spqr (cst16_off240Atom)
open ProofLib.V4 (Val bvInsertBits)
open ProofLib.Arm64.V4 (simdInterleaveChunkVals)

public section

/-! ## 1. Pure 16-Bit NEON Packing, `ST2` Interleave, & Enumeration Slice Helpers -/

@[expose] def pack4h (a0 a1 a2 a3 : BitVec 16) : BitVec 128 :=
  a0.zeroExtend 128 ||| (a1.zeroExtend 128 <<< 16) |||
  (a2.zeroExtend 128 <<< 32) ||| (a3.zeroExtend 128 <<< 48)

@[expose] def pack8h (a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 16) : BitVec 128 :=
  a0.zeroExtend 128 ||| (a1.zeroExtend 128 <<< 16) |||
  (a2.zeroExtend 128 <<< 32) ||| (a3.zeroExtend 128 <<< 48) |||
  (a4.zeroExtend 128 <<< 64) ||| (a5.zeroExtend 128 <<< 80) |||
  (a6.zeroExtend 128 <<< 96) ||| (a7.zeroExtend 128 <<< 112)

@[expose] def lane16 (v : BitVec 128) (i : Nat) : BitVec 16 :=
  (v >>> (i * 16)).setWidth 16

private theorem getLsbD_zext16_shl (a : BitVec 16) (i j k : Nat) (hj : j < 8) (hk : k < 16) :
    (a.zeroExtend 128 <<< (i * 16)).getLsbD (j * 16 + k) =
      if j = i then a.getLsbD k else false := by
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, show j * 16 + k < 128 by omega,
    decide_true, Bool.true_and]
  by_cases hji : j = i
  · subst hji
    have hle : ¬ (j * 16 + k < j * 16) := by omega
    have hsub : j * 16 + k - j * 16 = k := by omega
    simp [hle, hsub, hk, show k < 128 by omega]
  · simp only [hji, ↓reduceIte]
    by_cases hlt : j * 16 + k < i * 16
    · simp [hlt]
    · have hge : 16 ≤ j * 16 + k - i * 16 := by omega
      simp [hlt, BitVec.getLsbD_of_ge a (j * 16 + k - i * 16) hge]

private theorem getLsbD_pack8h (a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 16) (j k : Nat)
    (hj : j < 8) (hk : k < 16) :
    (pack8h a0 a1 a2 a3 a4 a5 a6 a7).getLsbD (j * 16 + k) =
      (match j with
       | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5 | 6 => a6 | _ => a7).getLsbD k := by
  have h0 := getLsbD_zext16_shl a0 0 j k hj hk
  have h1 := getLsbD_zext16_shl a1 1 j k hj hk
  have h2 := getLsbD_zext16_shl a2 2 j k hj hk
  have h3 := getLsbD_zext16_shl a3 3 j k hj hk
  have h4 := getLsbD_zext16_shl a4 4 j k hj hk
  have h5 := getLsbD_zext16_shl a5 5 j k hj hk
  have h6 := getLsbD_zext16_shl a6 6 j k hj hk
  have h7 := getLsbD_zext16_shl a7 7 j k hj hk
  simp only [Nat.zero_mul, BitVec.shiftLeft_zero] at h0
  simp only [pack8h, BitVec.getLsbD_or, h0, h1, h2, h3, h4, h5, h6, h7]
  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | j <;> (try omega) <;> simp

private theorem getLsbD_pack4h (a0 a1 a2 a3 : BitVec 16) (j k : Nat)
    (hj : j < 8) (hk : k < 16) :
    (pack4h a0 a1 a2 a3).getLsbD (j * 16 + k) =
      (match j with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | _ => 0#16).getLsbD k := by
  have h0 := getLsbD_zext16_shl a0 0 j k hj hk
  have h1 := getLsbD_zext16_shl a1 1 j k hj hk
  have h2 := getLsbD_zext16_shl a2 2 j k hj hk
  have h3 := getLsbD_zext16_shl a3 3 j k hj hk
  simp only [Nat.zero_mul, BitVec.shiftLeft_zero] at h0
  simp only [pack4h, BitVec.getLsbD_or, h0, h1, h2, h3]
  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | j <;> (try omega) <;> simp

theorem pack8h_lane16 (a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 16) :
    lane16 (pack8h a0 a1 a2 a3 a4 a5 a6 a7) 0 = a0 ∧
    lane16 (pack8h a0 a1 a2 a3 a4 a5 a6 a7) 1 = a1 ∧
    lane16 (pack8h a0 a1 a2 a3 a4 a5 a6 a7) 2 = a2 ∧
    lane16 (pack8h a0 a1 a2 a3 a4 a5 a6 a7) 3 = a3 ∧
    lane16 (pack8h a0 a1 a2 a3 a4 a5 a6 a7) 4 = a4 ∧
    lane16 (pack8h a0 a1 a2 a3 a4 a5 a6 a7) 5 = a5 ∧
    lane16 (pack8h a0 a1 a2 a3 a4 a5 a6 a7) 6 = a6 ∧
    lane16 (pack8h a0 a1 a2 a3 a4 a5 a6 a7) 7 = a7 := by
  have h : ∀ j < 8, lane16 (pack8h a0 a1 a2 a3 a4 a5 a6 a7) j =
      (match j with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5 | 6 => a6 | _ => a7) := by
    intro j hj; apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [lane16, BitVec.getLsbD_setWidth, hk, decide_true, Bool.true_and,
      BitVec.getLsbD_ushiftRight, getLsbD_pack8h a0 a1 a2 a3 a4 a5 a6 a7 j k hj hk]
  exact ⟨h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega),
         h 4 (by omega), h 5 (by omega), h 6 (by omega), h 7 (by omega)⟩

theorem pack4h_lane16 (a0 a1 a2 a3 : BitVec 16) :
    lane16 (pack4h a0 a1 a2 a3) 0 = a0 ∧
    lane16 (pack4h a0 a1 a2 a3) 1 = a1 ∧
    lane16 (pack4h a0 a1 a2 a3) 2 = a2 ∧
    lane16 (pack4h a0 a1 a2 a3) 3 = a3 := by
  have h : ∀ j < 4, lane16 (pack4h a0 a1 a2 a3) j =
      (match j with | 0 => a0 | 1 => a1 | 2 => a2 | _ => a3) := by
    intro j hj; apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [lane16, BitVec.getLsbD_setWidth, hk, decide_true, Bool.true_and,
      BitVec.getLsbD_ushiftRight, getLsbD_pack4h a0 a1 a2 a3 j k (by omega) hk]
    rcases j with _ | _ | _ | _ | j <;> (try omega) <;> simp
  exact ⟨h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega)⟩

theorem eq_pack8h_of_lane16 {v : BitVec 128} {a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 16}
    (h0 : lane16 v 0 = a0) (h1 : lane16 v 1 = a1) (h2 : lane16 v 2 = a2) (h3 : lane16 v 3 = a3)
    (h4 : lane16 v 4 = a4) (h5 : lane16 v 5 = a5) (h6 : lane16 v 6 = a6) (h7 : lane16 v 7 = a7) :
    v = pack8h a0 a1 a2 a3 a4 a5 a6 a7 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  have hdiv : k / 16 < 8 := by omega
  have hmod : k % 16 < 16 := Nat.mod_lt _ (by omega)
  have hlo : (k / 16) * 16 + k % 16 = k := by omega
  have hrec : ∀ j < 8, lane16 v j = (match j with
      | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5 | 6 => a6 | _ => a7) := by
    intro j hj; rcases j with _ | _ | _ | _ | _ | _ | _ | _ | j <;> simp_all; omega
  have hbit := congrArg (fun x : BitVec 16 => x.getLsbD (k % 16)) (hrec (k / 16) hdiv)
  simp only [lane16, BitVec.getLsbD_setWidth, hmod, decide_true, Bool.true_and,
    BitVec.getLsbD_ushiftRight, hlo] at hbit
  rw [hbit]; conv_rhs => rw [← hlo]
  rw [getLsbD_pack8h a0 a1 a2 a3 a4 a5 a6 a7 (k / 16) (k % 16) hdiv hmod]

theorem trunc64_eq_pack4h_of_lane16 {v : BitVec 128} {a0 a1 a2 a3 : BitVec 16}
    (h0 : lane16 v 0 = a0) (h1 : lane16 v 1 = a1) (h2 : lane16 v 2 = a2) (h3 : lane16 v 3 = a3) :
    v.truncate 64 = (pack4h a0 a1 a2 a3).truncate 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  have hdiv : k / 16 < 4 := by omega
  have hmod : k % 16 < 16 := Nat.mod_lt _ (by omega)
  have hlo : (k / 16) * 16 + k % 16 = k := by omega
  have hrec : ∀ j < 4, lane16 v j = (match j with | 0 => a0 | 1 => a1 | 2 => a2 | _ => a3) := by
    intro j hj; rcases j with _ | _ | _ | _ | j <;> simp_all; omega
  have hbit := congrArg (fun x : BitVec 16 => x.getLsbD (k % 16)) (hrec (k / 16) hdiv)
  simp only [lane16, BitVec.getLsbD_setWidth, hmod, decide_true, Bool.true_and,
    BitVec.getLsbD_ushiftRight, hlo] at hbit
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, hk, decide_true, Bool.true_and]
  rw [hbit]; conv_rhs => rw [← hlo]
  rw [getLsbD_pack4h a0 a1 a2 a3 (k / 16) (k % 16) (by omega) hmod]
  have : k / 16 = 0 ∨ k / 16 = 1 ∨ k / 16 = 2 ∨ k / 16 = 3 := by omega
  rcases this with hc | hc | hc | hc <;> simp [hc]

private theorem pack4h_eq_pack8h_zero (a0 a1 a2 a3 : BitVec 16) :
    pack4h a0 a1 a2 a3 = pack8h a0 a1 a2 a3 0#16 0#16 0#16 0#16 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  have hlo : (k / 16) * 16 + k % 16 = k := by omega
  rw [← hlo, getLsbD_pack4h a0 a1 a2 a3 (k / 16) (k % 16) (by omega) (by omega),
      getLsbD_pack8h a0 a1 a2 a3 0#16 0#16 0#16 0#16 (k / 16) (k % 16) (by omega) (by omega)]
  have : k / 16 = 0 ∨ k / 16 = 1 ∨ k / 16 = 2 ∨ k / 16 = 3 ∨
      k / 16 = 4 ∨ k / 16 = 5 ∨ k / 16 = 6 ∨ k / 16 = 7 := by omega
  rcases this with hc | hc | hc | hc | hc | hc | hc | hc <;> simp [hc]

theorem leBytes64_pack4h (a0 a1 a2 a3 : BitVec 16) :
    leBytes64 ((pack4h a0 a1 a2 a3).truncate 64) =
      leBytes16 a0 ++ leBytes16 a1 ++ leBytes16 a2 ++ leBytes16 a3 := by
  have hbyte (j : Nat) (hj : j < 4) :
      BitVec.extractLsb' (16 * j) 8 ((pack4h a0 a1 a2 a3).truncate 64) =
        BitVec.extractLsb' 0 8 (match j with | 0 => a0 | 1 => a1 | 2 => a2 | _ => a3) ∧
      BitVec.extractLsb' (16 * j + 8) 8 ((pack4h a0 a1 a2 a3).truncate 64) =
        BitVec.extractLsb' 8 8 (match j with | 0 => a0 | 1 => a1 | 2 => a2 | _ => a3) := by
    constructor <;> (apply BitVec.eq_of_getLsbD_eq; intro k hk)
    · simp only [BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and, Nat.zero_add,
        BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
        show 16 * j + k = j * 16 + k by omega, show j * 16 + k < 64 by omega]
      rw [getLsbD_pack4h a0 a1 a2 a3 j k (by omega) (by omega)]
      rcases j with _ | _ | _ | _ | j <;> (try omega) <;> rfl
    · simp only [BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and,
        BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
        show 16 * j + 8 + k = j * 16 + (8 + k) by omega, show j * 16 + (8 + k) < 64 by omega]
      rw [getLsbD_pack4h a0 a1 a2 a3 j (8 + k) (by omega) (by omega)]
      rcases j with _ | _ | _ | _ | j <;> (try omega) <;> rfl
  have b0 := hbyte 0 (by omega); have b1 := hbyte 1 (by omega)
  have b2 := hbyte 2 (by omega); have b3 := hbyte 3 (by omega)
  simp only [leBytes64, leBytes16, List.cons_append, List.nil_append, List.cons.injEq, and_true]
  exact ⟨b0.1, b0.2, b1.1, b1.2, b2.1, b2.2, b3.1, b3.2⟩

theorem leBytes128_pack8h (a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 16) :
    leBytes128 (pack8h a0 a1 a2 a3 a4 a5 a6 a7) =
      leBytes16 a0 ++ leBytes16 a1 ++ leBytes16 a2 ++ leBytes16 a3 ++
      leBytes16 a4 ++ leBytes16 a5 ++ leBytes16 a6 ++ leBytes16 a7 := by
  have hlo : BitVec.extractLsb' 0 64 (pack8h a0 a1 a2 a3 a4 a5 a6 a7) =
      (pack4h a0 a1 a2 a3).truncate 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    have hlo' : (k / 16) * 16 + k % 16 = k := by omega
    simp only [BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and, Nat.zero_add,
      BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth]
    rw [← hlo', getLsbD_pack8h a0 a1 a2 a3 a4 a5 a6 a7 (k / 16) (k % 16) (by omega) (by omega),
        getLsbD_pack4h a0 a1 a2 a3 (k / 16) (k % 16) (by omega) (by omega)]
    have : k / 16 = 0 ∨ k / 16 = 1 ∨ k / 16 = 2 ∨ k / 16 = 3 := by omega
    rcases this with hc | hc | hc | hc <;> simp [hc]
  have hhi : BitVec.extractLsb' 64 64 (pack8h a0 a1 a2 a3 a4 a5 a6 a7) =
      (pack4h a4 a5 a6 a7).truncate 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    have hlo' : 64 + k = (4 + k / 16) * 16 + k % 16 := by omega
    have hlo2 : (k / 16) * 16 + k % 16 = k := by omega
    simp only [BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and,
      BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth]
    rw [hlo', getLsbD_pack8h a0 a1 a2 a3 a4 a5 a6 a7 (4 + k / 16) (k % 16) (by omega) (by omega)]
    conv_rhs => rw [← hlo2]
    rw [getLsbD_pack4h a4 a5 a6 a7 (k / 16) (k % 16) (by omega) (by omega)]
    have : k / 16 = 0 ∨ k / 16 = 1 ∨ k / 16 = 2 ∨ k / 16 = 3 := by omega
    rcases this with hc | hc | hc | hc <;> simp [hc]
  rw [leBytes128, hlo, hhi, leBytes64_pack4h, leBytes64_pack4h]
  simp [List.append_assoc]

theorem leBytes32_bvInsertBits_16 (x y : BitVec 16) :
    leBytes32 (bvInsertBits 16 16 (x.zeroExtend 32) (y.zeroExtend 32)) =
      leBytes16 x ++ leBytes16 y := by
  have hbit : ∀ k < 32,
      (bvInsertBits 16 16 (x.zeroExtend 32) (y.zeroExtend 32)).getLsbD k =
        if k < 16 then x.getLsbD k else y.getLsbD (k - 16) := by
    intro k hk
    have hm : ∀ b : Fin 32, (((1#32 <<< 16) - 1#32) <<< 16 : BitVec 32).getLsbD b.val =
        decide (16 ≤ b.val) := by decide
    simp only [bvInsertBits, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
      BitVec.getLsbD_setWidth, hk, decide_true, Bool.true_and,
      BitVec.getLsbD_shiftLeft]
    by_cases h16 : k < 16
    · simp [h16]
    · have hge : 16 ≤ k := by omega
      have hmask : ∀ b : Fin 16, (65535#32 : BitVec 32).getLsbD b.val = true := by decide
      simp [h16, hge, show k - 16 < 16 by omega, show k - 16 < 32 by omega, hmask ⟨k - 16, by omega⟩]
  have hb (s : Nat) (hs : s + 8 ≤ 32) (halign : s + 8 ≤ 16 ∨ 16 ≤ s) :
      BitVec.extractLsb' s 8 (bvInsertBits 16 16 (x.zeroExtend 32) (y.zeroExtend 32)) =
        if s < 16 then BitVec.extractLsb' s 8 x else BitVec.extractLsb' (s - 16) 8 y := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    by_cases h16 : s < 16
    · have hs8 : s + 8 ≤ 16 := halign.resolve_right (by omega)
      simp only [h16, ↓reduceIte, BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and]
      rw [hbit (s + k) (by omega)]; simp [show s + k < 16 by omega]
    · simp only [h16, ↓reduceIte, BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and]
      rw [hbit (s + k) (by omega)]
      simp [show ¬ (s + k < 16) by omega, show s + k - 16 = s - 16 + k by omega]
  simp only [leBytes32, leBytes16, List.cons_append, List.nil_append, List.cons.injEq, and_true]
  exact ⟨by simpa using hb 0 (by omega) (by omega), by simpa using hb 8 (by omega) (by omega),
         by simpa using hb 16 (by omega) (by omega), by simpa using hb 24 (by omega) (by omega)⟩

theorem ptsTo_gf16_4 (addr : BitVec 64) (dq : Dfrac) (y0 y1 y2 y3 : GF16) :
    ptsTo addr dq (gf16ListLeBytes [y0, y1, y2, y3]) =
      ptsToU64 addr dq ((pack4h y0.value y1.value y2.value y3.value).truncate 64) := by
  unfold ptsToU64; rw [leBytes64_pack4h]; simp [gf16ListLeBytes]

theorem ptsTo_gf16_8 (addr : BitVec 64) (dq : Dfrac) (y0 y1 y2 y3 y4 y5 y6 y7 : GF16) :
    ptsTo addr dq (gf16ListLeBytes [y0, y1, y2, y3, y4, y5, y6, y7]) =
      ptsToU128 addr dq (pack8h y0.value y1.value y2.value y3.value y4.value y5.value y6.value y7.value) := by
  unfold ptsToU128; rw [leBytes128_pack8h]; simp [gf16ListLeBytes]

theorem word128_cst16_off240 :
    word128OfBytesLE cst16_off240Atom.bytes 0 = pack8h 0#16 1#16 2#16 3#16 4#16 5#16 6#16 7#16 := by
  decide

theorem step8_eq_pack8h :
    (0x80008000800080008000800080008#128 : BitVec 128) = pack8h 8#16 8#16 8#16 8#16 8#16 8#16 8#16 8#16 := by
  decide

theorem step16_eq_pack8h :
    (0x100010001000100010001000100010#128 : BitVec 128) = pack8h 16#16 16#16 16#16 16#16 16#16 16#16 16#16 16#16 := by
  decide

private theorem mask16_getLsbD (m : Nat) :
    (0xffff#128 : BitVec 128).getLsbD m = decide (m < 16) := by
  by_cases hm : m < 16
  · have : ∀ k : Fin 16, (0xffff#128 : BitVec 128).getLsbD k.val = true := by decide
    simpa [hm] using this ⟨m, hm⟩
  · simp only [hm, decide_false]
    by_cases h128 : m < 128
    · rw [BitVec.getLsbD_ofNat]; simp only [h128, decide_true, Bool.true_and, Nat.testBit]
      have hlt : 0xffff < 2 ^ m :=
        Nat.lt_of_lt_of_le (by omega : 0xffff < 2 ^ 16) (Nat.pow_le_pow_right (by omega) (by omega))
      simp [Nat.shiftRight_eq_zero _ _ hlt]
    · exact BitVec.getLsbD_of_ge _ m (by omega)

private theorem lane16_or (a b : BitVec 128) (i : Nat) :
    lane16 (a ||| b) i = lane16 a i ||| lane16 b i := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp [lane16, hk]

private theorem lane16_mask_shl (x : BitVec 128) (j i : Nat) (hi : i < 8) :
    lane16 ((x &&& 0xffff#128) <<< (j * 16)) i =
      if i = j then x.setWidth 16 else 0#16 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [lane16, BitVec.getLsbD_setWidth, hk, decide_true, Bool.true_and,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, mask16_getLsbD]
  by_cases hij : i = j
  · subst hij
    simp [show i * 16 + k < 128 by omega, show ¬ (i * 16 + k < i * 16) by omega,
      show i * 16 + k - i * 16 = k by omega, hk]
  · simp only [hij, ↓reduceIte, BitVec.getLsbD_zero]
    by_cases h2 : i * 16 + k < j * 16
    · simp [h2]
    · simp [show i * 16 + k < 128 by omega, h2, show ¬ (i * 16 + k - j * 16 < 16) by omega]

private theorem lane16_getSimdLane_shl (v : BitVec 128) (src s i : Nat) (hi : i < 8) (hs : s % 16 = 0) :
    lane16 (getSimdLane v 16 src <<< s) i =
      if i = s / 16 then lane16 v src else 0#16 := by
  have hm : ((1#128 <<< 16) - 1#128) = 0xffff#128 := by decide
  have hs' : s = (s / 16) * 16 := by omega
  rw [hs']
  simpa [getSimdLane, hm, lane16] using lane16_mask_shl (v >>> (src * 16)) (s / 16) i hi

private theorem lane16_getSimdLane_zero (v : BitVec 128) (src i : Nat) (hi : i < 8) :
    lane16 (getSimdLane v 16 src) i = if i = 0 then lane16 v src else 0#16 := by
  simpa using lane16_getSimdLane_shl v src 0 i hi (by rfl)

private theorem lane16_zero (i : Nat) : lane16 0#128 i = 0#16 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [lane16, hk]

private theorem setWidth16_add_lanes (vn vm : BitVec 128) (j : Nat) :
    (((vn >>> (j * 16)) &&& 0xffff#128) + ((vm >>> (j * 16)) &&& 0xffff#128)).setWidth 16 =
      lane16 vn j + lane16 vm j := by
  apply BitVec.eq_of_toNat_eq
  simp only [lane16, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_and,
    BitVec.toNat_ushiftRight]
  have hmod : ∀ x : Nat, x &&& 65535 = x % 65536 := fun x => Nat.and_two_pow_sub_one_eq_mod x 16
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, hmod]
  have hlt : vn.toNat >>> (j * 16) % 65536 + vm.toNat >>> (j * 16) % 65536 <
      340282366920938463463374607431768211456 := by omega
  rw [Nat.mod_eq_of_lt hlt]

theorem zipSimdLanes_add_8h (a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 16) :
    zipSimdLanes true 16
      (pack8h a0 a1 a2 a3 a4 a5 a6 a7) (pack8h b0 b1 b2 b3 b4 b5 b6 b7) (· + ·) =
    pack8h (a0 + b0) (a1 + b1) (a2 + b2) (a3 + b3) (a4 + b4) (a5 + b5) (a6 + b6) (a7 + b7) := by
  rw [AtomSep.zipSimdLanes_true_16]
  have hpa := pack8h_lane16 a0 a1 a2 a3 a4 a5 a6 a7
  have hpb := pack8h_lane16 b0 b1 b2 b3 b4 b5 b6 b7
  have hr8 : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  rw [hr8]
  have hlane : ∀ i < 8,
      lane16 (([0, 1, 2, 3, 4, 5, 6, 7] : List Nat).foldl (fun acc j =>
        acc ||| (((((pack8h a0 a1 a2 a3 a4 a5 a6 a7 >>> (j * 16)) &&& 0xffff#128) +
                   ((pack8h b0 b1 b2 b3 b4 b5 b6 b7 >>> (j * 16)) &&& 0xffff#128)) &&& 0xffff#128) <<< (j * 16))) 0#128) i =
      lane16 (pack8h a0 a1 a2 a3 a4 a5 a6 a7) i + lane16 (pack8h b0 b1 b2 b3 b4 b5 b6 b7) i := by
    intro i hi
    simp only [List.foldl_cons, List.foldl_nil, lane16_or, lane16_mask_shl _ _ i hi,
      lane16_zero, setWidth16_add_lanes]
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> (try omega) <;> simp
  exact eq_pack8h_of_lane16
    (by rw [hlane 0 (by omega), hpa.1, hpb.1])
    (by rw [hlane 1 (by omega), hpa.2.1, hpb.2.1])
    (by rw [hlane 2 (by omega), hpa.2.2.1, hpb.2.2.1])
    (by rw [hlane 3 (by omega), hpa.2.2.2.1, hpb.2.2.2.1])
    (by rw [hlane 4 (by omega), hpa.2.2.2.2.1, hpb.2.2.2.2.1])
    (by rw [hlane 5 (by omega), hpa.2.2.2.2.2.1, hpb.2.2.2.2.2.1])
    (by rw [hlane 6 (by omega), hpa.2.2.2.2.2.2.1, hpb.2.2.2.2.2.2.1])
    (by rw [hlane 7 (by omega), hpa.2.2.2.2.2.2.2, hpb.2.2.2.2.2.2.2])

private theorem lane16_low4_of_trunc64 {v : BitVec 128} {a0 a1 a2 a3 : BitVec 16}
    (hv : v.truncate 64 = (pack4h a0 a1 a2 a3).truncate 64) {i : Nat} (hi : i < 4) :
    lane16 v i = lane16 (pack4h a0 a1 a2 a3) i := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  have hbit := congrArg (fun x : BitVec 64 => x.getLsbD (i * 16 + k)) hv
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, show i * 16 + k < 64 by omega,
    decide_true, Bool.true_and] at hbit
  simpa [lane16, hk] using hbit

theorem zipSimdLanes_add_4h (a0 a1 a2 a3 : BitVec 16) {vm : BitVec 128}
    (b0 b1 b2 b3 : BitVec 16) (hvm : vm.truncate 64 = (pack4h b0 b1 b2 b3).truncate 64) :
    zipSimdLanes false 16 (pack4h a0 a1 a2 a3) vm (· + ·) =
    pack4h (a0 + b0) (a1 + b1) (a2 + b2) (a3 + b3) := by
  rw [AtomSep.zipSimdLanes_false_16]
  have hpa := pack4h_lane16 a0 a1 a2 a3
  have hpb := pack4h_lane16 b0 b1 b2 b3
  have hr4 : List.range 4 = [0, 1, 2, 3] := by decide
  rw [hr4]
  have hlane : ∀ i < 8,
      lane16 (([0, 1, 2, 3] : List Nat).foldl (fun acc j =>
        acc ||| (((((pack4h a0 a1 a2 a3 >>> (j * 16)) &&& 0xffff#128) +
                   ((vm >>> (j * 16)) &&& 0xffff#128)) &&& 0xffff#128) <<< (j * 16))) 0#128) i =
      if i < 4 then lane16 (pack4h a0 a1 a2 a3) i + lane16 vm i else 0#16 := by
    intro i hi
    simp only [List.foldl_cons, List.foldl_nil, lane16_or, lane16_mask_shl _ _ i hi,
      lane16_zero, setWidth16_add_lanes]
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> (try omega) <;> simp
  conv_rhs => rw [pack4h_eq_pack8h_zero]
  exact eq_pack8h_of_lane16
    (by rw [hlane 0 (by omega)]; simp only [show (0 : Nat) < 4 by omega, ↓reduceIte, lane16_low4_of_trunc64 hvm (by omega : 0 < 4), hpa.1, hpb.1])
    (by rw [hlane 1 (by omega)]; simp only [show (1 : Nat) < 4 by omega, ↓reduceIte, lane16_low4_of_trunc64 hvm (by omega : 1 < 4), hpa.2.1, hpb.2.1])
    (by rw [hlane 2 (by omega)]; simp only [show (2 : Nat) < 4 by omega, ↓reduceIte, lane16_low4_of_trunc64 hvm (by omega : 2 < 4), hpa.2.2.1, hpb.2.2.1])
    (by rw [hlane 3 (by omega)]; simp only [show (3 : Nat) < 4 by omega, ↓reduceIte, lane16_low4_of_trunc64 hvm (by omega : 3 < 4), hpa.2.2.2, hpb.2.2.2])
    (by rw [hlane 4 (by omega)]; simp only [show ¬ ((4 : Nat) < 4) by omega, ↓reduceIte])
    (by rw [hlane 5 (by omega)]; simp only [show ¬ ((5 : Nat) < 4) by omega, ↓reduceIte])
    (by rw [hlane 6 (by omega)]; simp only [show ¬ ((6 : Nat) < 4) by omega, ↓reduceIte])
    (by rw [hlane 7 (by omega)]; simp only [show ¬ ((7 : Nat) < 4) by omega, ↓reduceIte])

theorem dup4h_orr {v9 : BitVec 128} (hv9 : v9.truncate 64 = 0x0003000200010000#64)
    (w : BitVec 64) (hw : w.toNat % 4 = 0) :
    (((mapSimdLanes false 16 0#128 (fun _ => w.zeroExtend 128 &&& 0xffff#128) ||| v9).truncate 64).zeroExtend 128) =
    pack4h (w.truncate 16 + 0#16) (w.truncate 16 + 1#16)
           (w.truncate 16 + 2#16) (w.truncate 16 + 3#16) := by
  have hdup : mapSimdLanes false 16 0#128 (fun _ => w.zeroExtend 128 &&& 0xffff#128) =
      pack4h (w.truncate 16) (w.truncate 16) (w.truncate 16) (w.truncate 16) := by
    rw [AtomSep.mapSimdLanes_false_16]
    have hr4 : List.range 4 = [0, 1, 2, 3] := by decide
    have hsw : (w.zeroExtend 128 &&& 0xffff#128).setWidth 16 = w.truncate 16 := by
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      simp only [BitVec.getLsbD_setWidth, hk, decide_true, Bool.true_and, BitVec.getLsbD_and,
        mask16_getLsbD, Bool.and_true, BitVec.truncate_eq_setWidth, show k < 128 by omega]
    rw [hr4]; conv_rhs => rw [pack4h_eq_pack8h_zero]
    have hl : ∀ i < 8,
        lane16 (([0, 1, 2, 3] : List Nat).foldl (fun acc j =>
          acc ||| (((w.zeroExtend 128 &&& 0xffff#128) &&& 0xffff#128) <<< (j * 16))) 0#128) i =
        if i < 4 then w.truncate 16 else 0#16 := by
      intro i hi
      simp only [List.foldl_cons, List.foldl_nil, lane16_or, lane16_mask_shl _ _ i hi,
        lane16_zero, hsw]
      rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> (try omega) <;> simp
    exact eq_pack8h_of_lane16
      (hl 0 (by omega)) (hl 1 (by omega)) (hl 2 (by omega)) (hl 3 (by omega))
      (hl 4 (by omega)) (hl 5 (by omega)) (hl 6 (by omega)) (hl 7 (by omega))
  rw [hdup]
  have hw2 : (w.truncate 16).toNat % 4 = 0 := by
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]; omega
  have hb0 : (w.truncate 16).getLsbD 0 = false := by
    rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat]
    simp [Nat.testBit]; omega
  have hb1 : (w.truncate 16).getLsbD 1 = false := by
    rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat]
    simp [Nat.testBit]; omega
  have hor_add : ∀ c : BitVec 16, c.toNat < 4 → w.truncate 16 ||| c = w.truncate 16 + c := by
    intro c hc
    have hdisj : (w.truncate 16 &&& c) = 0#16 := by
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
      rcases k with _ | _ | k'
      · rw [hb0]; rfl
      · rw [hb1]; rfl
      · have hck : c.getLsbD (k' + 2) = false := by
          rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat]
          have h4le : 2 ^ 2 ≤ 2 ^ (k' + 2) := Nat.pow_le_pow_right (by omega) (by omega)
          have hlt : c.toNat < 2 ^ (k' + 2) := Nat.lt_of_lt_of_le (by omega) h4le
          simp [Nat.testBit, Nat.shiftRight_eq_zero _ _ hlt]
        rw [hck]; exact Bool.and_false _
    exact (BitVec.add_eq_or_of_and_eq_zero _ _ hdisj).symm
  have hseq : (0x0003000200010000#64 : BitVec 64) = (pack4h 0#16 1#16 2#16 3#16).truncate 64 := by decide
  have hv9' : v9.truncate 64 = (pack4h 0#16 1#16 2#16 3#16).truncate 64 := hv9.trans hseq
  conv_rhs => rw [pack4h_eq_pack8h_zero]
  have hl_trunc : ∀ i < 8, lane16 (((pack4h (w.truncate 16) (w.truncate 16) (w.truncate 16) (w.truncate 16) ||| v9).truncate 64).zeroExtend 128) i =
      if i < 4 then lane16 (pack4h (w.truncate 16) (w.truncate 16) (w.truncate 16) (w.truncate 16)) i ||| lane16 v9 i else 0#16 := by
    intro i hi
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    by_cases h4 : i < 4
    · simp [lane16, BitVec.truncate_eq_setWidth, hk, h4, show i * 16 + k < 64 by omega, show i * 16 + k < 128 by omega]
    · have : ¬ (i * 16 + k < 64) := by omega
      simp [lane16, BitVec.truncate_eq_setWidth, hk, h4, this, show i * 16 + k < 128 by omega]
  have hpw := pack4h_lane16 (w.truncate 16) (w.truncate 16) (w.truncate 16) (w.truncate 16)
  have hps := pack4h_lane16 0#16 1#16 2#16 3#16
  exact eq_pack8h_of_lane16
    (by rw [hl_trunc 0 (by omega)]; simp only [show (0 : Nat) < 4 by omega, ↓reduceIte, hpw.1, lane16_low4_of_trunc64 hv9' (by omega : 0 < 4), hps.1, hor_add 0#16 (by simp)])
    (by rw [hl_trunc 1 (by omega)]; simp only [show (1 : Nat) < 4 by omega, ↓reduceIte, hpw.2.1, lane16_low4_of_trunc64 hv9' (by omega : 1 < 4), hps.2.1, hor_add 1#16 (by simp)])
    (by rw [hl_trunc 2 (by omega)]; simp only [show (2 : Nat) < 4 by omega, ↓reduceIte, hpw.2.2.1, lane16_low4_of_trunc64 hv9' (by omega : 2 < 4), hps.2.2.1, hor_add 2#16 (by simp)])
    (by rw [hl_trunc 3 (by omega)]; simp only [show (3 : Nat) < 4 by omega, ↓reduceIte, hpw.2.2.2, lane16_low4_of_trunc64 hv9' (by omega : 3 < 4), hps.2.2.2, hor_add 3#16 (by simp)])
    (by rw [hl_trunc 4 (by omega)]; simp only [show ¬ ((4 : Nat) < 4) by omega, ↓reduceIte])
    (by rw [hl_trunc 5 (by omega)]; simp only [show ¬ ((5 : Nat) < 4) by omega, ↓reduceIte])
    (by rw [hl_trunc 6 (by omega)]; simp only [show ¬ ((6 : Nat) < 4) by omega, ↓reduceIte])
    (by rw [hl_trunc 7 (by omega)]; simp only [show ¬ ((7 : Nat) < 4) by omega, ↓reduceIte])

theorem leBytes128_interleave_8h (x0 x1 x2 x3 x4 x5 x6 x7 y0 y1 y2 y3 y4 y5 y6 y7 : BitVec 16) :
    leBytes128 (simdInterleaveChunkVals true 1#2 2
        (pack8h x0 x1 x2 x3 x4 x5 x6 x7) (pack8h y0 y1 y2 y3 y4 y5 y6 y7) 0#128 0#128 0) ++
    leBytes128 (simdInterleaveChunkVals true 1#2 2
        (pack8h x0 x1 x2 x3 x4 x5 x6 x7) (pack8h y0 y1 y2 y3 y4 y5 y6 y7) 0#128 0#128 1) =
    ptListLeBytes
      [⟨⟨x0⟩, ⟨y0⟩⟩, ⟨⟨x1⟩, ⟨y1⟩⟩, ⟨⟨x2⟩, ⟨y2⟩⟩, ⟨⟨x3⟩, ⟨y3⟩⟩,
       ⟨⟨x4⟩, ⟨y4⟩⟩, ⟨⟨x5⟩, ⟨y5⟩⟩, ⟨⟨x6⟩, ⟨y6⟩⟩, ⟨⟨x7⟩, ⟨y7⟩⟩] := by
  have hpx := pack8h_lane16 x0 x1 x2 x3 x4 x5 x6 x7
  have hpy := pack8h_lane16 y0 y1 y2 y3 y4 y5 y6 y7
  have hr8 : List.range (128 / (8 <<< (1#2 : BitVec 2).toNat)) = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  have hc0 : simdInterleaveChunkVals true 1#2 2
      (pack8h x0 x1 x2 x3 x4 x5 x6 x7) (pack8h y0 y1 y2 y3 y4 y5 y6 y7) 0#128 0#128 0 =
      pack8h x0 y0 x1 y1 x2 y2 x3 y3 := by
    unfold simdInterleaveChunkVals simdInterleaveChunk
    simp only [↓reduceIte, hr8, List.foldl_cons, List.foldl_nil]
    apply eq_pack8h_of_lane16 <;>
      simp [lane16_or, lane16_getSimdLane_shl, lane16_getSimdLane_zero,
        hpx.1, hpx.2.1, hpx.2.2.1, hpx.2.2.2.1, hpy.1, hpy.2.1, hpy.2.2.1, hpy.2.2.2.1]
  have hc1 : simdInterleaveChunkVals true 1#2 2
      (pack8h x0 x1 x2 x3 x4 x5 x6 x7) (pack8h y0 y1 y2 y3 y4 y5 y6 y7) 0#128 0#128 1 =
      pack8h x4 y4 x5 y5 x6 y6 x7 y7 := by
    unfold simdInterleaveChunkVals simdInterleaveChunk
    simp only [↓reduceIte, hr8, List.foldl_cons, List.foldl_nil]
    apply eq_pack8h_of_lane16 <;>
      simp [lane16_or, lane16_getSimdLane_shl, lane16_getSimdLane_zero,
        hpx.2.2.2.2.1, hpx.2.2.2.2.2.1, hpx.2.2.2.2.2.2.1, hpx.2.2.2.2.2.2.2,
        hpy.2.2.2.2.1, hpy.2.2.2.2.2.1, hpy.2.2.2.2.2.2.1, hpy.2.2.2.2.2.2.2]
  simp only [hc0, hc1, leBytes128_pack8h, ptListLeBytes, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.append_assoc]

theorem leBytes64_interleave_4h {vx vy : BitVec 128}
    (x0 x1 x2 x3 y0 y1 y2 y3 : BitVec 16)
    (hvx : vx.truncate 64 = (pack4h x0 x1 x2 x3).truncate 64)
    (hvy : vy.truncate 64 = (pack4h y0 y1 y2 y3).truncate 64) :
    leBytes64 ((simdInterleaveChunkVals false 1#2 2 vx vy 0#128 0#128 0).truncate 64) ++
    leBytes64 ((simdInterleaveChunkVals false 1#2 2 vx vy 0#128 0#128 1).truncate 64) =
    ptListLeBytes [⟨⟨x0⟩, ⟨y0⟩⟩, ⟨⟨x1⟩, ⟨y1⟩⟩, ⟨⟨x2⟩, ⟨y2⟩⟩, ⟨⟨x3⟩, ⟨y3⟩⟩] := by
  have hpx := pack4h_lane16 x0 x1 x2 x3
  have hpy := pack4h_lane16 y0 y1 y2 y3
  have hlx : ∀ i < 4, lane16 vx i = lane16 (pack4h x0 x1 x2 x3) i :=
    fun i hi => lane16_low4_of_trunc64 hvx hi
  have hly : ∀ i < 4, lane16 vy i = lane16 (pack4h y0 y1 y2 y3) i :=
    fun i hi => lane16_low4_of_trunc64 hvy hi
  have hr4 : List.range (64 / (8 <<< (1#2 : BitVec 2).toNat)) = [0, 1, 2, 3] := by decide
  have hc0 : (simdInterleaveChunkVals false 1#2 2 vx vy 0#128 0#128 0).truncate 64 =
      (pack4h x0 y0 x1 y1).truncate 64 := by
    unfold simdInterleaveChunkVals simdInterleaveChunk
    simp only [Bool.false_eq_true, ↓reduceIte, hr4, List.foldl_cons, List.foldl_nil]
    apply trunc64_eq_pack4h_of_lane16 <;>
      simp [lane16_or, lane16_getSimdLane_shl, lane16_getSimdLane_zero,
        hlx 0 (by omega), hlx 1 (by omega), hly 0 (by omega), hly 1 (by omega),
        hpx.1, hpx.2.1, hpy.1, hpy.2.1]
  have hc1 : (simdInterleaveChunkVals false 1#2 2 vx vy 0#128 0#128 1).truncate 64 =
      (pack4h x2 y2 x3 y3).truncate 64 := by
    unfold simdInterleaveChunkVals simdInterleaveChunk
    simp only [Bool.false_eq_true, ↓reduceIte, hr4, List.foldl_cons, List.foldl_nil]
    apply trunc64_eq_pack4h_of_lane16 <;>
      simp [lane16_or, lane16_getSimdLane_shl, lane16_getSimdLane_zero,
        hlx 2 (by omega), hlx 3 (by omega), hly 2 (by omega), hly 3 (by omega),
        hpx.2.2.1, hpx.2.2.2, hpy.2.2.1, hpy.2.2.2]
  simp only [hc0, hc1, leBytes64_pack4h, ptListLeBytes, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.append_assoc]

theorem enumeratePts_append (k : Nat) (xs ys : List GF16) :
    PolyEncoder.enumeratePts k (xs ++ ys) =
      PolyEncoder.enumeratePts k xs ++ PolyEncoder.enumeratePts (k + xs.length) ys := by
  induction xs generalizing k with
  | nil => simp [PolyEncoder.enumeratePts]
  | cons x xs ih =>
    simp only [List.cons_append, PolyEncoder.enumeratePts, List.length_cons, ih (k + 1),
      show k + 1 + xs.length = k + (xs.length + 1) by omega]

theorem ptListLeBytes_append (xs ys : List Pt) :
    ptListLeBytes (xs ++ ys) = ptListLeBytes xs ++ ptListLeBytes ys := by
  simp [ptListLeBytes]

theorem gf16ListLeBytes_append (xs ys : List GF16) :
    gf16ListLeBytes (xs ++ ys) = gf16ListLeBytes xs ++ gf16ListLeBytes ys := by
  simp [gf16ListLeBytes]

private theorem bv64_and_mask4 (n : Nat) (_hn : n ≤ 65536) :
    BitVec.ofNat 64 n &&& 0xfffffffffffffffc#64 = BitVec.ofNat 64 ((n / 4) * 4) := by
  have hm : ∀ b : Fin 64, (0xfffffffffffffffc#64 : BitVec 64).getLsbD b.val = decide (2 ≤ b.val) := by decide
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  simp only [BitVec.getLsbD_and, hm ⟨b, hb⟩, BitVec.getLsbD_ofNat, hb, decide_true, Bool.true_and]
  rcases b with _ | _ | b'
  · simp [Nat.testBit]; omega
  · simp [Nat.testBit]; omega
  · simp only [show 2 ≤ b' + 2 by omega, decide_true, Bool.and_true, Nat.testBit,
      Nat.shiftRight_eq_div_pow]
    have hdiv : n / 4 * 4 / 2 ^ (b' + 1 + 1) = n / 2 ^ (b' + 1 + 1) := by
      rw [show b' + 1 + 1 = 2 + b' by omega, Nat.pow_add, show 2 ^ 2 = 4 by rfl,
          ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (by omega), Nat.div_div_eq_div_mul,
          ← Nat.div_div_eq_div_mul]
    rw [hdiv]

private theorem bv64_and_mask16 (n : Nat) (_hn : n ≤ 65536) :
    BitVec.ofNat 64 n &&& 0xfffffffffffffff0#64 = BitVec.ofNat 64 ((n / 16) * 16) := by
  have hm : ∀ b : Fin 64, (0xfffffffffffffff0#64 : BitVec 64).getLsbD b.val = decide (4 ≤ b.val) := by decide
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  simp only [BitVec.getLsbD_and, hm ⟨b, hb⟩, BitVec.getLsbD_ofNat, hb, decide_true, Bool.true_and]
  rcases b with _ | _ | _ | _ | b'
  · simp [Nat.testBit]; omega
  · simp [Nat.testBit]; omega
  · simp [Nat.testBit]; omega
  · simp [Nat.testBit]; omega
  · simp only [show 4 ≤ b' + 4 by omega, decide_true, Bool.and_true, Nat.testBit,
      Nat.shiftRight_eq_div_pow]
    have hdiv : n / 16 * 16 / 2 ^ (b' + 1 + 1 + 1 + 1) = n / 2 ^ (b' + 1 + 1 + 1 + 1) := by
      rw [show b' + 1 + 1 + 1 + 1 = 4 + b' by omega, Nat.pow_add, show 2 ^ 4 = 16 by rfl,
          ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (by omega), Nat.div_div_eq_div_mul,
          ← Nat.div_div_eq_div_mul]
    rw [hdiv]

private theorem bv64_and_maskC (n : Nat) :
    BitVec.ofNat 64 n &&& 0xc#64 = BitVec.ofNat 64 (((n % 16) / 4) * 4) := by
  have hm : ∀ b : Fin 64, (0xc#64 : BitVec 64).getLsbD b.val = (decide (b.val = 2) || decide (b.val = 3)) := by decide
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  simp only [BitVec.getLsbD_and, hm ⟨b, hb⟩, BitVec.getLsbD_ofNat, hb, decide_true, Bool.true_and]
  rcases b with _ | _ | _ | _ | b'
  · simp [Nat.testBit]; omega
  · simp [Nat.testBit]; omega
  · simp [Nat.testBit]; omega
  · simp [Nat.testBit]; omega
  · have hlt : (n % 16) / 4 * 4 < 2 ^ (b' + 1 + 1 + 1 + 1) :=
      Nat.lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by omega) (by omega : 4 ≤ b' + 1 + 1 + 1 + 1))
    simp [Nat.testBit, Nat.shiftRight_eq_zero _ _ hlt]

/-! ## 2. Local `@[local prog_isa_raw]` Helpers for 16-bit NEON Ops -/

end

section LocalRawRules

open ProofLib.V4 (wpOps envGetList)
open ProofLib.Arm64.V5 (HasArm64Raw wpOps_isaRaw_arm64_simd_eval1)
open ProofLib.Arm64.V4 (arm64RawTable arm64RawSimdEval)

private theorem arm64RawSimdEval_add8h (vn vm : BitVec 128) :
    arm64RawSimdEval 0x330 [.v128 vn, .v128 vm] =
      some [.v128 (zipSimdLanes true 16 vn vm (· + ·))] := by
  rfl

private theorem arm64RawSimdEval_add4h (vn vm : BitVec 128) :
    arm64RawSimdEval 0x230 [.v128 vn, .v128 vm] =
      some [.v128 (zipSimdLanes false 16 vn vm (· + ·))] := by
  rfl

private theorem arm64RawSimdEval_dupGpr4h (xn : BitVec 64) :
    arm64RawSimdEval 0x1021 [.int .w64 xn] =
      some [.v128 (mapSimdLanes false 16 0#128 (fun _ => xn.zeroExtend 128 &&& 0xffff#128))] := by
  rfl

private theorem arm64RawSimdEval_interleave_8h_0 (v0 v1 : BitVec 128) :
    arm64RawSimdEval 0xbd0 [.v128 v0, .v128 v1] =
      some [.v128 (simdInterleaveChunkVals true 1#2 2 v0 v1 0#128 0#128 0)] := by
  rfl

private theorem arm64RawSimdEval_interleave_8h_1 (v0 v1 : BitVec 128) :
    arm64RawSimdEval 0xbd1 [.v128 v0, .v128 v1] =
      some [.v128 (simdInterleaveChunkVals true 1#2 2 v0 v1 0#128 0#128 1)] := by
  rfl

private theorem arm64RawSimdEval_interleave_4h_0 (v0 v1 : BitVec 128) :
    arm64RawSimdEval 0xb90 [.v128 v0, .v128 v1] =
      some [.v128 (simdInterleaveChunkVals false 1#2 2 v0 v1 0#128 0#128 0)] := by
  rfl

private theorem arm64RawSimdEval_interleave_4h_1 (v0 v1 : BitVec 128) :
    arm64RawSimdEval 0xb91 [.v128 v0, .v128 v1] =
      some [.v128 (simdInterleaveChunkVals false 1#2 2 v0 v1 0#128 0#128 1)] := by
  rfl

variable {A : ProofLib.V4.V4Arch SepProp} [HasArm64Raw A]
  {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : ProofLib.V4.AllocaId → BitVec 64}
  {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
  {argVars : List ProofLib.V4.VarId} {rest : List ProofLib.V4.Op} {env : List Val}
  {k : List Val → SepProp} {P : SepProp}

@[local prog_isa_raw 0x330]
private theorem wpOps_isaRaw_add8h {vn vm : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn, .v128 vm])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 (zipSimdLanes true 16 vn vm (· + ·)) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x330 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_simd_eval1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_add8h vn vm) hCont

@[local prog_isa_raw 0x230]
private theorem wpOps_isaRaw_add4h {vn vm : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn, .v128 vm])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 (zipSimdLanes false 16 vn vm (· + ·)) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x230 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_simd_eval1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_add4h vn vm) hCont

@[local prog_isa_raw 0x1021]
private theorem wpOps_isaRaw_dupGpr4h {xn : BitVec 64}
    (hIns : envGetList env argVars = [.int .w64 xn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 (mapSimdLanes false 16 0#128 (fun _ => xn.zeroExtend 128 &&& 0xffff#128)) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x1021 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_simd_eval1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_dupGpr4h xn) hCont

@[local prog_isa_raw 0xbd0]
private theorem wpOps_isaRaw_interleave_8h_0 {v0 v1 : BitVec 128}
    (hIns : envGetList env argVars = [.v128 v0, .v128 v1])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 (simdInterleaveChunkVals true 1#2 2 v0 v1 0#128 0#128 0) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0xbd0 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_simd_eval1 (by decide) (by decide) rfl hIns
    (arm64RawSimdEval_interleave_8h_0 v0 v1) hCont

@[local prog_isa_raw 0xbd1]
private theorem wpOps_isaRaw_interleave_8h_1 {v0 v1 : BitVec 128}
    (hIns : envGetList env argVars = [.v128 v0, .v128 v1])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 (simdInterleaveChunkVals true 1#2 2 v0 v1 0#128 0#128 1) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0xbd1 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_simd_eval1 (by decide) (by decide) rfl hIns
    (arm64RawSimdEval_interleave_8h_1 v0 v1) hCont

@[local prog_isa_raw 0xb90]
private theorem wpOps_isaRaw_interleave_4h_0 {v0 v1 : BitVec 128}
    (hIns : envGetList env argVars = [.v128 v0, .v128 v1])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 (simdInterleaveChunkVals false 1#2 2 v0 v1 0#128 0#128 0) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0xb90 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_simd_eval1 (by decide) (by decide) rfl hIns
    (arm64RawSimdEval_interleave_4h_0 v0 v1) hCont

@[local prog_isa_raw 0xb91]
private theorem wpOps_isaRaw_interleave_4h_1 {v0 v1 : BitVec 128}
    (hIns : envGetList env argVars = [.v128 v0, .v128 v1])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 (simdInterleaveChunkVals false 1#2 2 v0 v1 0#128 0#128 1) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0xb91 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_simd_eval1 (by decide) (by decide) rfl hIns
    (arm64RawSimdEval_interleave_4h_1 v0 v1) hCont

end LocalRawRules

public section

/-! ## 3. Completeness Check (`B48..B51 → B52`) -/

section Blocks

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  (m : MallocngIface onExit pl) (allocSN deallocSN reallocSN : Nat)
  (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
  (hwcapStackNeed : Nat) (hwcapInv : SepProp)
  (ab : ProofLib.V4.AllocaId → BitVec 64) (post : SepProp)

theorem v5_check_complete_48 (fp : BitVec 64) (j : Nat) (ys : List GF16) (ptPtr : BitVec 64)
    (v8 v9 v10 : BitVec 128) (R : SepProp)
    (hn65536 : ys.length ≤ 65536)
    (hk : (ptsToU64 (ab 0 + 80#64) .full (BitVec.ofNat 64 (j + 1)) ∗
           ptsTo ptPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) ∗ R) ⊢
      (pnCtx m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post).wpBlk 52
        [.int .w64 (BitVec.ofNat 64 ys.length), .int .w64 0x7ffffffffffffffe#64,
         .int .w64 (BitVec.ofNat 64 (4 * ys.length)), .int .w64 fp, .int .w64 24#64,
         .v128 v8, .v128 v9, .v128 v10, .int .w64 ptPtr,
         .int .w64 (BitVec.ofNat 64 j), .v128 0x80008000800080008000800080008#128]) :
    (ptsToUninit (ab 0 + 80#64) 8 ∗
     ptsTo ptPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) ∗ R) ⊢
    (pnCtx m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post).wpBlk 48
      [.int .w64 (BitVec.ofNat 64 ys.length), .int .w64 0x7ffffffffffffffe#64,
       .int .w64 (BitVec.ofNat 64 (4 * ys.length)), .int .w64 fp, .int .w64 24#64,
       .v128 v8, .v128 v9, .v128 v10, .int .w64 ptPtr,
       .int .w64 (BitVec.ofNat 64 j), .v128 0x80008000800080008000800080008#128] := by
  prog_steps_block
  dsimp only [Val.encodeLE, Val.asInt, Val.as64]
  have hj1 : BitVec.ofNat 64 j + 1#64 = BitVec.ofNat 64 (j + 1) := by rw [BitVec.ofNat_add]
  rw [hj1]
  suffices hloop : ∀ (rem k : Nat), k + rem = ys.length →
      (ptsToU64 (ab 0 + 80#64) .full (BitVec.ofNat 64 (j + 1)) ∗
       ptsTo ptPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) ∗ R) ⊢
      (pnCtx m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post).wpBlk 49
        [.int .w64 (BitVec.ofNat 64 (4 * k)), .int .w64 (BitVec.ofNat 64 ys.length),
         .int .w64 0x7ffffffffffffffe#64, .int .w64 (BitVec.ofNat 64 (4 * ys.length)),
         .int .w64 fp, .int .w64 (BitVec.ofNat 64 k), .int .w64 24#64,
         .v128 v8, .v128 v9, .v128 v10, .int .w64 ptPtr,
         .int .w64 (BitVec.ofNat 64 j), .v128 0x80008000800080008000800080008#128] by
    exact Entails.trans (by unfold ptsToU64; sep_perm) (hloop ys.length 0 (by omega))
  intro rem
  induction rem with
  | zero =>
    intro k hk_eq
    prog_steps_block
    prog_branch_true by simp [show 4 * ys.length = 4 * k by omega]
    exact hk
  | succ rem' ih =>
    intro k hk_eq
    have hk_lt : k < ys.length := by omega
    have hne : BitVec.ofNat 64 (4 * ys.length) ≠ BitVec.ofNat 64 (4 * k) := by
      intro h; have := congrArg BitVec.toNat h; simp at this; omega
    prog_steps_block
    prog_branch_false by simp [hne]
    have hsp : PolyEncoder.enumeratePts 0 ys =
        PolyEncoder.enumeratePts 0 (ys.take k) ++
        [{ x := ⟨BitVec.ofNat 16 k⟩, y := ys[k]'hk_lt }] ++
        PolyEncoder.enumeratePts (k + 1) (ys.drop (k + 1)) := by
      have hys : ys = ys.take k ++ ys[k]'hk_lt :: ys.drop (k + 1) :=
        (List.take_append_drop k ys).symm.trans (by rw [List.drop_eq_getElem_cons hk_lt])
      conv_lhs => rw [hys]
      rw [enumeratePts_append, List.length_take_of_le (by omega), Nat.zero_add]
      simp [PolyEncoder.enumeratePts, GF16.new, List.append_assoc]
    have hpts_sp : ptsTo ptPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) =
        (ptsTo ptPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 (ys.take k))) ∗
         ptsToU16 (ptPtr + BitVec.ofNat 64 (4 * k)) .full (BitVec.ofNat 16 k) ∗
         ptsToU16 ((ptPtr + BitVec.ofNat 64 (4 * k)) + 2#64) .full (ys[k]'hk_lt).value ∗
         ptsTo (ptPtr + BitVec.ofNat 64 (4 * (k + 1))) .full
           (ptListLeBytes (PolyEncoder.enumeratePts (k + 1) (ys.drop (k + 1))))) := by
      conv_lhs => rw [hsp]
      rw [ptListLeBytes_append, ptListLeBytes_append]
      have hl1 : (ptListLeBytes (PolyEncoder.enumeratePts 0 (ys.take k))).length = 4 * k := by
        rw [ptListLeBytes_length, PolyNextChunkPure.enumeratePts_length, List.length_take_of_le (by omega)]; omega
      have hl2 : (ptListLeBytes [{ x := ⟨BitVec.ofNat 16 k⟩, y := ys[k]'hk_lt }]).length = 4 := by
        simp [ptListLeBytes]
      have hl3 : (ptListLeBytes (PolyEncoder.enumeratePts (k + 1) (ys.drop (k + 1)))).length =
          4 * (ys.length - (k + 1)) := by
        rw [ptListLeBytes_length, PolyNextChunkPure.enumeratePts_length, List.length_drop]; omega
      rw [ptsTo_append (by rw [List.length_append, hl1, hl2, hl3]; omega),
          ptsTo_append (by rw [hl1, hl2]; omega),
          List.length_append, hl1, hl2, show 4 * k + 4 = 4 * (k + 1) by omega]
      simp only [ptListLeBytes, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [ptsTo_append (by simp), length_leBytes16]
      unfold ptsToU16; sep_perm
    rw [hpts_sp]
    prog_steps_block
    prog_branch_true by
      simp only [beq_iff_eq]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    have h4k1 : BitVec.ofNat 64 (4 * k) + 4#64 = BitVec.ofNat 64 (4 * (k + 1)) := by
      rw [← BitVec.ofNat_add, show 4 * k + 4 = 4 * (k + 1) by omega]
    have hk1 : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := by rw [BitVec.ofNat_add]
    rw [h4k1, hk1]
    refine Entails.trans ?_ (ih (k + 1) (by omega))
    rw [hpts_sp]; sep_perm

/-! ## 4. Scalar Copy Loop (`B46 → B47 → B48`) -/

private theorem v5_enum_scalar_46 (fp : BitVec 64) (j k : Nat) (ys : List GF16) (yPtr ptPtr : BitVec 64)
    (v8 v9 v10 : BitVec 128) (R : SepProp)
    (hk_lt : k < ys.length) (hn65536 : ys.length ≤ 65536)
    (hk52 : (ptsToU64 (ab 0 + 80#64) .full (BitVec.ofNat 64 (j + 1)) ∗
             ptsTo ptPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) ∗
             ptsTo yPtr .full (gf16ListLeBytes ys) ∗ R) ⊢
      (pnCtx m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post).wpBlk 52
        [.int .w64 (BitVec.ofNat 64 ys.length), .int .w64 0x7ffffffffffffffe#64,
         .int .w64 (BitVec.ofNat 64 (4 * ys.length)), .int .w64 fp, .int .w64 24#64,
         .v128 v8, .v128 v9, .v128 v10, .int .w64 ptPtr,
         .int .w64 (BitVec.ofNat 64 j), .v128 0x80008000800080008000800080008#128]) :
    (ptsToUninit (ab 0 + 80#64) 8 ∗
     ptsTo yPtr .full (gf16ListLeBytes ys) ∗
     ptsTo ptPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 (ys.take k))) ∗
     ptsToUninit (ptPtr + BitVec.ofNat 64 (4 * k)) (4 * (ys.length - k)) ∗ R) ⊢
    (pnCtx m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post).wpBlk 46
      [.int .w64 (BitVec.ofNat 64 k), .int .w64 (BitVec.ofNat 64 ys.length),
       .int .w64 0x7ffffffffffffffe#64, .int .w64 (BitVec.ofNat 64 (4 * ys.length)),
       .int .w64 fp, .int .w64 yPtr, .int .w64 24#64,
       .v128 v8, .v128 v9, .v128 v10, .int .w64 ptPtr,
       .int .w64 (BitVec.ofNat 64 j), .v128 0x80008000800080008000800080008#128] := by
  prog_steps_block
  have hshl4 : BitVec.ofNat 64 k <<< 2 = BitVec.ofNat 64 (4 * k) := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  rw [hshl4]
  suffices hloop : ∀ (rem idx : Nat), idx + rem = ys.length → 1 ≤ rem →
      (ptsToUninit (ab 0 + 80#64) 8 ∗
       ptsTo yPtr .full (gf16ListLeBytes ys) ∗
       ptsTo ptPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 (ys.take idx))) ∗
       ptsToUninit (ptPtr + BitVec.ofNat 64 (4 * idx)) (4 * rem) ∗ R) ⊢
      (pnCtx m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post).wpBlk 47
        [.int .w64 (BitVec.ofNat 64 idx), .int .w64 (BitVec.ofNat 64 ys.length),
         .int .w64 0x7ffffffffffffffe#64, .int .w64 (BitVec.ofNat 64 (4 * ys.length)),
         .int .w64 fp, .int .w64 yPtr, .int .w64 ((ptPtr + BitVec.ofNat 64 (4 * idx)) + 2#64),
         .int .w64 24#64, .v128 v8, .v128 v9, .v128 v10, .int .w64 ptPtr,
         .int .w64 (BitVec.ofNat 64 j), .v128 0x80008000800080008000800080008#128] by
    exact hloop (ys.length - k) k (by omega) (by omega)
  intro rem
  induction rem with
  | zero => intro _ _ h1; omega
  | succ rem' ih =>
    intro idx hsum _
    have hidx_lt : idx < ys.length := by omega
    have hy_sp : ptsTo yPtr .full (gf16ListLeBytes ys) =
        (ptsTo yPtr .full (gf16ListLeBytes (ys.take idx)) ∗
         ptsToU16 (yPtr + BitVec.ofNat 64 (2 * idx)) .full (ys[idx]'hidx_lt).value ∗
         ptsTo (yPtr + BitVec.ofNat 64 (2 * (idx + 1))) .full (gf16ListLeBytes (ys.drop (idx + 1)))) := by
      have hys : ys = ys.take idx ++ ys[idx]'hidx_lt :: ys.drop (idx + 1) :=
        (List.take_append_drop idx ys).symm.trans (by rw [List.drop_eq_getElem_cons hidx_lt])
      conv_lhs => rw [hys]
      have hl1 : (gf16ListLeBytes (ys.take idx)).length = 2 * idx := by
        rw [gf16ListLeBytes_length, List.length_take_of_le (by omega)]; omega
      have hl2 : (gf16ListLeBytes (ys[idx]'hidx_lt :: ys.drop (idx + 1))).length =
          2 * (ys.length - idx) := by
        rw [gf16ListLeBytes_length, List.length_cons, List.length_drop]; omega
      rw [gf16ListLeBytes_append, ptsTo_append (by rw [hl1, hl2]; omega), hl1]
      simp only [gf16ListLeBytes, List.flatMap_cons]
      rw [ptsTo_append (by rw [length_leBytes16, ← gf16ListLeBytes, gf16ListLeBytes_length, List.length_drop]; omega),
          length_leBytes16, BitVec.add_assoc, ← BitVec.ofNat_add, show 2 * idx + 2 = 2 * (idx + 1) by omega]
      unfold ptsToU16; sep_perm
    have hback : ((ptPtr + BitVec.ofNat 64 (4 * idx)) + 2#64) + 0xfffffffffffffffe#64 =
        ptPtr + BitVec.ofNat 64 (4 * idx) := by
      rw [BitVec.add_assoc]; exact BitVec.add_zero _
    have hun_sp : ptsToUninit (ptPtr + BitVec.ofNat 64 (4 * idx)) (4 * (rem' + 1)) =
        (ptsToUninit (((ptPtr + BitVec.ofNat 64 (4 * idx)) + 2#64) + 0xfffffffffffffffe#64) 4 ∗
         ptsToUninit (ptPtr + BitVec.ofNat 64 (4 * (idx + 1))) (4 * rem')) := by
      rw [hback, show 4 * (rem' + 1) = 4 + 4 * rem' by omega,
          ptsToUninit_add (by omega), BitVec.add_assoc, ← BitVec.ofNat_add,
          show 4 * idx + 4 = 4 * (idx + 1) by omega]
    have hshl2 : BitVec.ofNat 64 idx <<< 1 = BitVec.ofNat 64 (2 * idx) := by
      apply BitVec.eq_of_toNat_eq; simp; omega
    have hy_sp' : ptsTo yPtr .full (gf16ListLeBytes ys) =
        (ptsTo yPtr .full (gf16ListLeBytes (ys.take idx)) ∗
         ptsToU16 (yPtr + (BitVec.ofNat 64 idx <<< 1)) .full (ys[idx]'hidx_lt).value ∗
         ptsTo (yPtr + BitVec.ofNat 64 (2 * (idx + 1))) .full (gf16ListLeBytes (ys.drop (idx + 1)))) := by
      rw [hshl2]; exact hy_sp
    rw [hy_sp', hun_sp]
    prog_steps_block
    have hval_x : BitVec.truncate 16 (BitVec.ofNat 64 idx) = BitVec.ofNat 16 idx := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate_eq_setWidth]
    have hjoin_pt :
        (ptsTo ptPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 (ys.take idx))) ∗
         ptsTo (((ptPtr + BitVec.ofNat 64 (4 * idx)) + 2#64) + 0xfffffffffffffffe#64) .full
           (leBytes32 (bvInsertBits 16 16
             ((BitVec.truncate 16 (BitVec.ofNat 64 idx)).zeroExtend 32)
             ((ys[idx]'hidx_lt).value.zeroExtend 32)))) =
        ptsTo ptPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 (ys.take (idx + 1)))) := by
      rw [hback, hval_x, leBytes32_bvInsertBits_16]
      have htake : ys.take (idx + 1) = ys.take idx ++ [ys[idx]'hidx_lt] := List.take_succ_eq_append_getElem hidx_lt
      rw [htake, enumeratePts_append, List.length_take_of_le (by omega), Nat.zero_add,
          ptListLeBytes_append]
      have hl1 : (ptListLeBytes (PolyEncoder.enumeratePts 0 (ys.take idx))).length = 4 * idx := by
        rw [ptListLeBytes_length, PolyNextChunkPure.enumeratePts_length, List.length_take_of_le (by omega)]; omega
      conv_rhs =>
        rw [ptsTo_append (by rw [hl1]; simp [PolyEncoder.enumeratePts, ptListLeBytes]; omega), hl1]
      simp only [PolyEncoder.enumeratePts, GF16.new, ptListLeBytes, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hidx1 : BitVec.ofNat 64 idx + 1#64 = BitVec.ofNat 64 (idx + 1) := by rw [BitVec.ofNat_add]
    have hptr1 : (ptPtr + BitVec.ofNat 64 (4 * idx)) + 6#64 =
        (ptPtr + BitVec.ofNat 64 (4 * (idx + 1))) + 2#64 := by
      rw [show (6#64 : BitVec 64) = 4#64 + 2#64 by rfl,
          ← BitVec.add_assoc (ptPtr + BitVec.ofNat 64 (4 * idx)),
          BitVec.add_assoc ptPtr, ← BitVec.ofNat_add, show 4 * idx + 4 = 4 * (idx + 1) by omega]
    cases rem' with
    | zero =>
      prog_branch_false by simp [hidx1, show ys.length = idx + 1 by omega]
      have htake_all : ys.take (idx + 1) = ys := List.take_of_length_le (by omega)
      have hjoin_all :
          (ptsTo ptPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 (ys.take idx))) ∗
           ptsTo (((ptPtr + BitVec.ofNat 64 (4 * idx)) + 2#64) + 0xfffffffffffffffe#64) .full
             (leBytes32 (bvInsertBits 16 16
               ((BitVec.truncate 16 (BitVec.ofNat 64 idx)).zeroExtend 32)
               ((ys[idx]'hidx_lt).value.zeroExtend 32)))) =
          ptsTo ptPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) := by
        conv_rhs => rw [← htake_all]
        exact hjoin_pt
      refine Entails.trans ?_ (v5_check_complete_48 m allocSN deallocSN reallocSN
        lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post fp j ys ptPtr v8 v9 v10
        (ptsTo yPtr .full (gf16ListLeBytes ys) ∗ R) hn65536
        (Entails.trans (by sep_perm) hk52))
      rw [hy_sp', ← hjoin_all, show 4 * 0 = 0 by rfl, ptsToUninit_zero]; sep_perm
    | succ rem'' =>
      prog_branch_true by
        rw [hidx1, bne_iff_ne]; intro h; have := congrArg BitVec.toNat h; simp at this; omega
      rw [hidx1, hptr1]
      refine Entails.trans ?_ (ih (idx + 1) (by omega) (by omega))
      rw [hy_sp', ← hjoin_pt]; sep_perm

/-! ## 5. 4-Wide & 16-Wide NEON Copy Loops (`B151..B154`, `B147..B150`) -/

private theorem v5_enum_simd4_151 (fp : BitVec 64) (j k : Nat) (ys : List GF16) (yPtr ptPtr : BitVec 64)
    (v8 v9 v10 : BitVec 128) (R : SepProp)
    (hk4 : k % 4 = 0) (hk_le : k + 4 ≤ ys.length) (hn65536 : ys.length ≤ 65536)
    (hsimd : SimdRegsOk v8 v9 v10)
    (hk52 : (ptsToU64 (ab 0 + 80#64) .full (BitVec.ofNat 64 (j + 1)) ∗
             ptsTo ptPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) ∗
             ptsTo yPtr .full (gf16ListLeBytes ys) ∗ R) ⊢
      (pnCtx m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post).wpBlk 52
        [.int .w64 (BitVec.ofNat 64 ys.length), .int .w64 0x7ffffffffffffffe#64,
         .int .w64 (BitVec.ofNat 64 (4 * ys.length)), .int .w64 fp, .int .w64 24#64,
         .v128 v8, .v128 v9, .v128 v10, .int .w64 ptPtr,
         .int .w64 (BitVec.ofNat 64 j), .v128 0x80008000800080008000800080008#128]) :
    (ptsToUninit (ab 0 + 80#64) 8 ∗
     ptsTo yPtr .full (gf16ListLeBytes ys) ∗
     ptsTo ptPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 (ys.take k))) ∗
     ptsToUninit (ptPtr + BitVec.ofNat 64 (4 * k)) (4 * (ys.length - k)) ∗ R) ⊢
    (pnCtx m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post).wpBlk 151
      [.int .w64 (BitVec.ofNat 64 k), .int .w64 (BitVec.ofNat 64 ys.length),
       .int .w64 0x7ffffffffffffffe#64, .int .w64 (BitVec.ofNat 64 (4 * ys.length)),
       .int .w64 fp, .int .w64 yPtr, .int .w64 24#64,
       .v128 v8, .v128 v9, .v128 v10, .int .w64 ptPtr,
       .int .w64 (BitVec.ofNat 64 j), .v128 0x80008000800080008000800080008#128] := by
  prog_steps_block
  set n4 := (ys.length / 4) * 4 with hn4_def
  have hand4 : BitVec.ofNat 64 ys.length &&& 0xfffffffffffffffc#64 = BitVec.ofNat 64 n4 :=
    bv64_and_mask4 ys.length hn65536
  have hshl2 : BitVec.ofNat 64 k <<< 2 = BitVec.ofNat 64 (4 * k) := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  have hshl1 : BitVec.ofNat 64 k <<< 1 = BitVec.ofNat 64 (2 * k) := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  have hinit_v :
      (((mapSimdLanes false 16 0#128 (fun _ => (BitVec.ofNat 64 k).zeroExtend 128 &&& 0xffff#128) ||| v9).truncate 64).zeroExtend 128) =
      pack4h (BitVec.ofNat 16 k) (BitVec.ofNat 16 (k + 1))
             (BitVec.ofNat 16 (k + 2)) (BitVec.ofNat 16 (k + 3)) := by
    have h := dup4h_orr hsimd.2.1 (BitVec.ofNat 64 k) (by simp; omega)
    rw [h]
    have ht : (BitVec.ofNat 64 k).truncate 16 = BitVec.ofNat 16 k := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate_eq_setWidth]
    rw [ht, BitVec.add_zero, ← BitVec.ofNat_add, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  rw [hand4, hshl2, hshl1, hinit_v]
  have hv10_pack : v10.truncate 64 = (pack4h 4#16 4#16 4#16 4#16).truncate 64 := by
    rw [hsimd.2.2]; decide
  suffices hloop : ∀ (iters idx : Nat), idx + 4 * iters = n4 → 1 ≤ iters →
      (ptsToUninit (ab 0 + 80#64) 8 ∗
       ptsTo yPtr .full (gf16ListLeBytes ys) ∗
       ptsTo ptPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 (ys.take idx))) ∗
       ptsToUninit (ptPtr + BitVec.ofNat 64 (4 * idx)) (4 * (ys.length - idx)) ∗ R) ⊢
      (pnCtx m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post).wpBlk 152
        [.int .w64 (BitVec.ofNat 64 n4), .int .w64 (BitVec.ofNat 64 ys.length),
         .int .w64 0x7ffffffffffffffe#64, .int .w64 (BitVec.ofNat 64 (4 * ys.length)),
         .int .w64 fp, .int .w64 yPtr, .int .w64 (ptPtr + BitVec.ofNat 64 (4 * idx)),
         .int .w64 24#64,
         .v128 (pack4h (BitVec.ofNat 16 idx) (BitVec.ofNat 16 (idx + 1))
                       (BitVec.ofNat 16 (idx + 2)) (BitVec.ofNat 16 (idx + 3))),
         .v128 v8, .v128 v9, .v128 v10, .int .w64 ptPtr,
         .int .w64 (BitVec.ofNat 64 j), .v128 0x80008000800080008000800080008#128,
         .int .w64 (yPtr + BitVec.ofNat 64 (2 * idx)),
         .int .w64 (BitVec.ofNat 64 idx - BitVec.ofNat 64 n4)] by
    exact hloop ((n4 - k) / 4) k (by omega) (by omega)
  intro iters
  induction iters with
  | zero => intro _ _ h1; omega
  | succ it' ih =>
    intro idx hsum _
    have h4lt : idx + 4 ≤ ys.length := by omega
    set y0 := ys[idx]'(by omega)
    set y1 := ys[idx + 1]'(by omega)
    set y2 := ys[idx + 2]'(by omega)
    set y3 := ys[idx + 3]'(by omega)
    have htake4 : ys.take (idx + 4) = ys.take idx ++ [y0, y1, y2, y3] := by
      have step : ∀ t (ht : t < ys.length), ys.take (t + 1) = ys.take t ++ [ys[t]'ht] :=
        fun t ht => List.take_succ_eq_append_getElem ht
      rw [show idx + 4 = (((idx + 1) + 1) + 1) + 1 by omega]
      repeat rw [step _ (by omega)]
      simp only [y0, y1, y2, y3, List.append_assoc, List.cons_append, List.nil_append]
    have hy_sp : ptsTo yPtr .full (gf16ListLeBytes ys) =
        (ptsTo yPtr .full (gf16ListLeBytes (ys.take idx)) ∗
         ptsToU64 (yPtr + BitVec.ofNat 64 (2 * idx)) .full
           ((pack4h y0.value y1.value y2.value y3.value).truncate 64) ∗
         ptsTo (yPtr + BitVec.ofNat 64 (2 * (idx + 4))) .full (gf16ListLeBytes (ys.drop (idx + 4)))) := by
      have hys : ys = ys.take idx ++ [y0, y1, y2, y3] ++ ys.drop (idx + 4) := by
        rw [← htake4, List.take_append_drop]
      conv_lhs => rw [hys]
      rw [gf16ListLeBytes_append, gf16ListLeBytes_append]
      have hl1 : (gf16ListLeBytes (ys.take idx)).length = 2 * idx := by
        rw [gf16ListLeBytes_length, List.length_take_of_le (by omega)]; omega
      have hl2 : (gf16ListLeBytes [y0, y1, y2, y3]).length = 8 := by simp [gf16ListLeBytes]
      rw [ptsTo_append (by rw [List.length_append, hl1, hl2, gf16ListLeBytes_length, List.length_drop]; omega),
          ptsTo_append (by rw [hl1, hl2]; omega),
          List.length_append, hl1, hl2, show 2 * idx + 8 = 2 * (idx + 4) by omega,
          ptsTo_gf16_4]
      sep_perm
    have hun_sp : ptsToUninit (ptPtr + BitVec.ofNat 64 (4 * idx)) (4 * (ys.length - idx)) =
        (ptsToUninit (ptPtr + BitVec.ofNat 64 (4 * idx)) 8 ∗
         ptsToUninit ((ptPtr + BitVec.ofNat 64 (4 * idx)) + 8#64) 8 ∗
         ptsToUninit (ptPtr + BitVec.ofNat 64 (4 * (idx + 4))) (4 * (ys.length - (idx + 4)))) := by
      rw [show 4 * (ys.length - idx) = 8 + (8 + 4 * (ys.length - (idx + 4))) by omega,
          ptsToUninit_add (by omega), ptsToUninit_add (by omega),
          BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add,
          show 4 * idx + 8 + 8 = 4 * (idx + 4) by omega]
    rw [hy_sp, hun_sp]
    prog_steps_block
    dsimp only [Val.encodeLE, Val.asInt, Val.as64]
    have hbytes4 :
        leBytes64 ((simdInterleaveChunkVals false 1#2 2
          (pack4h (BitVec.ofNat 16 idx) (BitVec.ofNat 16 (idx + 1))
                  (BitVec.ofNat 16 (idx + 2)) (BitVec.ofNat 16 (idx + 3)))
          (((pack4h y0.value y1.value y2.value y3.value).truncate 64).zeroExtend 128) 0#128 0#128 0).truncate 64) ++
        leBytes64 ((simdInterleaveChunkVals false 1#2 2
          (pack4h (BitVec.ofNat 16 idx) (BitVec.ofNat 16 (idx + 1))
                  (BitVec.ofNat 16 (idx + 2)) (BitVec.ofNat 16 (idx + 3)))
          (((pack4h y0.value y1.value y2.value y3.value).truncate 64).zeroExtend 128) 0#128 0#128 1).truncate 64) =
        ptListLeBytes (PolyEncoder.enumeratePts idx [y0, y1, y2, y3]) := by
      have hvy : (((pack4h y0.value y1.value y2.value y3.value).truncate 64).zeroExtend 128).truncate 64 =
          (pack4h y0.value y1.value y2.value y3.value).truncate 64 := by
        apply BitVec.eq_of_getLsbD_eq; intro b hb; simp [BitVec.truncate_eq_setWidth, hb]
      rw [leBytes64_interleave_4h _ _ _ _ _ _ _ _ rfl hvy]
      simp [PolyEncoder.enumeratePts, GF16.new]
    have hjoin4 :
        (ptsTo ptPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 (ys.take idx))) ∗
         ptsTo (ptPtr + BitVec.ofNat 64 (4 * idx)) .full
           (leBytes64 ((simdInterleaveChunkVals false 1#2 2
             (pack4h (BitVec.ofNat 16 idx) (BitVec.ofNat 16 (idx + 1))
                     (BitVec.ofNat 16 (idx + 2)) (BitVec.ofNat 16 (idx + 3)))
             (((pack4h y0.value y1.value y2.value y3.value).truncate 64).zeroExtend 128) 0#128 0#128 0).truncate 64)) ∗
         ptsTo ((ptPtr + BitVec.ofNat 64 (4 * idx)) + 8#64) .full
           (leBytes64 ((simdInterleaveChunkVals false 1#2 2
             (pack4h (BitVec.ofNat 16 idx) (BitVec.ofNat 16 (idx + 1))
                     (BitVec.ofNat 16 (idx + 2)) (BitVec.ofNat 16 (idx + 3)))
             (((pack4h y0.value y1.value y2.value y3.value).truncate 64).zeroExtend 128) 0#128 0#128 1).truncate 64))) =
        ptsTo ptPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 (ys.take (idx + 4)))) := by
      have h16 :
          (ptsTo (ptPtr + BitVec.ofNat 64 (4 * idx)) .full
            (leBytes64 ((simdInterleaveChunkVals false 1#2 2
              (pack4h (BitVec.ofNat 16 idx) (BitVec.ofNat 16 (idx + 1))
                      (BitVec.ofNat 16 (idx + 2)) (BitVec.ofNat 16 (idx + 3)))
              (((pack4h y0.value y1.value y2.value y3.value).truncate 64).zeroExtend 128) 0#128 0#128 0).truncate 64)) ∗
           ptsTo ((ptPtr + BitVec.ofNat 64 (4 * idx)) + 8#64) .full
            (leBytes64 ((simdInterleaveChunkVals false 1#2 2
              (pack4h (BitVec.ofNat 16 idx) (BitVec.ofNat 16 (idx + 1))
                      (BitVec.ofNat 16 (idx + 2)) (BitVec.ofNat 16 (idx + 3)))
              (((pack4h y0.value y1.value y2.value y3.value).truncate 64).zeroExtend 128) 0#128 0#128 1).truncate 64))) =
          ptsTo (ptPtr + BitVec.ofNat 64 (4 * idx)) .full
            (ptListLeBytes (PolyEncoder.enumeratePts idx [y0, y1, y2, y3])) := by
        rw [← hbytes4, ptsTo_append (by rw [length_leBytes64, length_leBytes64]; decide), length_leBytes64]
      rw [h16, htake4, enumeratePts_append, List.length_take_of_le (by omega),
          Nat.zero_add, ptListLeBytes_append]
      have hl1 : (ptListLeBytes (PolyEncoder.enumeratePts 0 (ys.take idx))).length = 4 * idx := by
        rw [ptListLeBytes_length, PolyNextChunkPure.enumeratePts_length, List.length_take_of_le (by omega)]; omega
      rw [ptsTo_append (by rw [hl1, ptListLeBytes_length, PolyNextChunkPure.enumeratePts_length]; simp; omega), hl1]
    have hcnt_next : (BitVec.ofNat 64 idx - BitVec.ofNat 64 n4) + 4#64 =
        BitVec.ofNat 64 (idx + 4) - BitVec.ofNat 64 n4 := by
      rw [BitVec.sub_add_comm, ← BitVec.ofNat_add]
    cases it' with
    | zero =>
      prog_branch_true by simp [hcnt_next, show idx + 4 = n4 by omega]
      prog_steps_block
      by_cases hrem0 : ys.length = n4
      · prog_branch_true by simp [hrem0]
        have htake_all : ys.take (idx + 4) = ys := List.take_of_length_le (by omega)
        have hjoin4_all := hjoin4.trans
          (congrArg (fun l => ptsTo ptPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 l))) htake_all)
        refine Entails.trans ?_ (v5_check_complete_48 m allocSN deallocSN reallocSN
          lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post fp j ys ptPtr v8 v9 v10
          (ptsTo yPtr .full (gf16ListLeBytes ys) ∗ R) hn65536
          (Entails.trans (by sep_perm) hk52))
        rw [hy_sp, ← hjoin4_all, show ys.length - (idx + 4) = 0 by omega,
            show 4 * 0 = 0 by rfl, ptsToUninit_zero]; sep_perm
      · prog_branch_false by
          simp only [beq_eq_false_iff_ne]; intro h; have := congrArg BitVec.toNat h; simp at this; omega
        prog_steps_block
        refine Entails.trans ?_ (v5_enum_scalar_46 m allocSN deallocSN reallocSN
          lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post fp j n4 ys yPtr ptPtr v8 v9 v10 R
          (by omega) hn65536 hk52)
        rw [hy_sp, show n4 = idx + 4 by omega, ← hjoin4]; sep_perm
    | succ it'' =>
      prog_branch_false by
        rw [hcnt_next, beq_eq_false_iff_ne]; intro h
        have hEq : BitVec.ofNat 64 (idx + 4) = BitVec.ofNat 64 n4 := by
          rw [← BitVec.sub_add_cancel (BitVec.ofNat 64 (idx + 4)) (BitVec.ofNat 64 n4), h, BitVec.zero_add]
        have := congrArg BitVec.toNat hEq; simp at this; omega
      have hv_next : zipSimdLanes false 16
          (pack4h (BitVec.ofNat 16 idx) (BitVec.ofNat 16 (idx + 1))
                  (BitVec.ofNat 16 (idx + 2)) (BitVec.ofNat 16 (idx + 3))) v10 (· + ·) =
          pack4h (BitVec.ofNat 16 (idx + 4)) (BitVec.ofNat 16 (idx + 4 + 1))
                 (BitVec.ofNat 16 (idx + 4 + 2)) (BitVec.ofNat 16 (idx + 4 + 3)) := by
        rw [zipSimdLanes_add_4h _ _ _ _ 4#16 4#16 4#16 4#16 hv10_pack,
            ← BitVec.ofNat_add, ← BitVec.ofNat_add, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
            show idx + 1 + 4 = idx + 4 + 1 by omega, show idx + 2 + 4 = idx + 4 + 2 by omega,
            show idx + 3 + 4 = idx + 4 + 3 by omega]
      have hy_next : (yPtr + BitVec.ofNat 64 (2 * idx)) + 8#64 = yPtr + BitVec.ofNat 64 (2 * (idx + 4)) := by
        rw [bv_add_ofNat_add, show 2 * idx + 8 = 2 * (idx + 4) by omega]
      have hpt_next : (ptPtr + BitVec.ofNat 64 (4 * idx)) + 16#64 = ptPtr + BitVec.ofNat 64 (4 * (idx + 4)) := by
        rw [bv_add_ofNat_add, show 4 * idx + 16 = 4 * (idx + 4) by omega]
      rw [hcnt_next, hv_next, hy_next, hpt_next]
      refine Entails.trans ?_ (ih (idx + 4) (by omega) (by omega))
      rw [hy_sp, ← hjoin4]; sep_perm

private theorem v5_enum_simd16_147 (fp : BitVec 64) (j : Nat) (ys : List GF16) (yPtr ptPtr : BitVec 64)
    (v8 v9 v10 : BitVec 128) (R : SepProp)
    (h16le : 16 ≤ ys.length) (hn65536 : ys.length ≤ 65536)
    (hsimd : SimdRegsOk v8 v9 v10)
    (hk52 : (ptsToU64 (ab 0 + 80#64) .full (BitVec.ofNat 64 (j + 1)) ∗
             ptsToU128 (ab 0 + 48#64) .full (word128OfBytesLE cst16_off240Atom.bytes 0) ∗
             ptsTo ptPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) ∗
             ptsTo yPtr .full (gf16ListLeBytes ys) ∗ R) ⊢
      (pnCtx m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post).wpBlk 52
        [.int .w64 (BitVec.ofNat 64 ys.length), .int .w64 0x7ffffffffffffffe#64,
         .int .w64 (BitVec.ofNat 64 (4 * ys.length)), .int .w64 fp, .int .w64 24#64,
         .v128 v8, .v128 v9, .v128 v10, .int .w64 ptPtr,
         .int .w64 (BitVec.ofNat 64 j), .v128 0x80008000800080008000800080008#128]) :
    (ptsToUninit (ab 0 + 80#64) 8 ∗
     ptsToU128 (ab 0 + 48#64) .full (word128OfBytesLE cst16_off240Atom.bytes 0) ∗
     ptsTo yPtr .full (gf16ListLeBytes ys) ∗
     ptsToUninit ptPtr (4 * ys.length) ∗ R) ⊢
    (pnCtx m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post).wpBlk 147
      [.int .w64 (BitVec.ofNat 64 ys.length), .int .w64 0x7ffffffffffffffe#64,
       .int .w64 (BitVec.ofNat 64 (4 * ys.length)), .int .w64 fp, .int .w64 yPtr,
       .int .w64 24#64, .v128 v8, .v128 v9, .v128 v10, .int .w64 ptPtr,
       .int .w64 (BitVec.ofNat 64 j), .v128 0x80008000800080008000800080008#128] := by
  prog_steps_block
  set n16 := (ys.length / 16) * 16 with hn16_def
  set rem4 := ((ys.length % 16) / 4) * 4 with hrem4_def
  rw [bv64_and_mask16 ys.length hn65536, bv64_and_maskC ys.length, word128_cst16_off240]
  suffices hloop : ∀ (iters idx : Nat), idx + 16 * iters = n16 → 1 ≤ iters →
      (ptsToUninit (ab 0 + 80#64) 8 ∗
       ptsToU128 (ab 0 + 48#64) .full (pack8h 0#16 1#16 2#16 3#16 4#16 5#16 6#16 7#16) ∗
       ptsTo yPtr .full (gf16ListLeBytes ys) ∗
       ptsTo ptPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 (ys.take idx))) ∗
       ptsToUninit (ptPtr + BitVec.ofNat 64 (4 * idx)) (4 * (ys.length - idx)) ∗ R) ⊢
      (pnCtx m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post).wpBlk 148
        [.int .w64 (BitVec.ofNat 64 n16), .int .w64 (BitVec.ofNat 64 ys.length),
         .int .w64 0x7ffffffffffffffe#64, .int .w64 (BitVec.ofNat 64 (4 * ys.length)),
         .int .w64 fp, .int .w64 yPtr, .int .w64 (BitVec.ofNat 64 rem4), .int .w64 24#64,
         .v128 (pack8h (BitVec.ofNat 16 idx) (BitVec.ofNat 16 (idx + 1))
                       (BitVec.ofNat 16 (idx + 2)) (BitVec.ofNat 16 (idx + 3))
                       (BitVec.ofNat 16 (idx + 4)) (BitVec.ofNat 16 (idx + 5))
                       (BitVec.ofNat 16 (idx + 6)) (BitVec.ofNat 16 (idx + 7))),
         .v128 v8, .v128 v9, .v128 v10, .int .w64 ptPtr,
         .int .w64 (BitVec.ofNat 64 j), .v128 0x80008000800080008000800080008#128,
         .int .w64 ((ptPtr + BitVec.ofNat 64 (4 * idx)) + 32#64),
         .int .w64 ((yPtr + BitVec.ofNat 64 (2 * idx)) + 16#64),
         .int .w64 (BitVec.ofNat 64 (16 * iters)),
         .v128 0x100010001000100010001000100010#128] by
    have h0 := hloop (ys.length / 16) 0 (by omega) (by omega)
    have hp0 : ptPtr + BitVec.ofNat 64 (4 * 0) = ptPtr := by simp
    have hy0 : yPtr + BitVec.ofNat 64 (2 * 0) = yPtr := by simp
    have hmul : 16 * (ys.length / 16) = n16 := by omega
    rw [hp0, hy0, hmul] at h0
    refine Entails.trans ?_ h0
    simp [List.take, PolyEncoder.enumeratePts, ptListLeBytes, ptsTo_nil]; sep_perm
  intro iters
  induction iters with
  | zero => intro _ _ h1; omega
  | succ it' ih =>
    intro idx hsum _
    have h16lt : idx + 16 ≤ ys.length := by omega
    have hys16 : ys.take (idx + 16) =
        ys.take idx ++
        [ys[idx]'(by omega), ys[idx + 1]'(by omega), ys[idx + 2]'(by omega), ys[idx + 3]'(by omega),
         ys[idx + 4]'(by omega), ys[idx + 5]'(by omega), ys[idx + 6]'(by omega), ys[idx + 7]'(by omega)] ++
        [ys[idx + 8]'(by omega), ys[idx + 9]'(by omega), ys[idx + 10]'(by omega), ys[idx + 11]'(by omega),
         ys[idx + 12]'(by omega), ys[idx + 13]'(by omega), ys[idx + 14]'(by omega), ys[idx + 15]'(by omega)] := by
      have step : ∀ t (ht : t < ys.length), ys.take (t + 1) = ys.take t ++ [ys[t]'ht] :=
        fun t ht => List.take_succ_eq_append_getElem ht
      have h16eq : idx + 16 = (((((((((((((((idx + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1 := by omega
      rw [h16eq]
      repeat rw [step _ (by omega)]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    set g0 := pack8h (ys[idx]'(by omega)).value (ys[idx + 1]'(by omega)).value
      (ys[idx + 2]'(by omega)).value (ys[idx + 3]'(by omega)).value
      (ys[idx + 4]'(by omega)).value (ys[idx + 5]'(by omega)).value
      (ys[idx + 6]'(by omega)).value (ys[idx + 7]'(by omega)).value
    set g1 := pack8h (ys[idx + 8]'(by omega)).value (ys[idx + 9]'(by omega)).value
      (ys[idx + 10]'(by omega)).value (ys[idx + 11]'(by omega)).value
      (ys[idx + 12]'(by omega)).value (ys[idx + 13]'(by omega)).value
      (ys[idx + 14]'(by omega)).value (ys[idx + 15]'(by omega)).value
    have hy_back : ((yPtr + BitVec.ofNat 64 (2 * idx)) + 16#64) + 0xfffffffffffffff0#64 =
        yPtr + BitVec.ofNat 64 (2 * idx) := by
      rw [BitVec.add_assoc]; exact BitVec.add_zero _
    have hy_sp : ptsTo yPtr .full (gf16ListLeBytes ys) =
        (ptsTo yPtr .full (gf16ListLeBytes (ys.take idx)) ∗
         ptsToU128 (((yPtr + BitVec.ofNat 64 (2 * idx)) + 16#64) + 0xfffffffffffffff0#64) .full g0 ∗
         ptsToU128 ((((yPtr + BitVec.ofNat 64 (2 * idx)) + 16#64) + 0xfffffffffffffff0#64) + 16#64) .full g1 ∗
         ptsTo (yPtr + BitVec.ofNat 64 (2 * (idx + 16))) .full (gf16ListLeBytes (ys.drop (idx + 16)))) := by
      rw [hy_back]
      have hys : ys = ys.take (idx + 16) ++ ys.drop (idx + 16) := (List.take_append_drop _ _).symm
      conv_lhs => rw [hys, hys16]
      rw [gf16ListLeBytes_append, gf16ListLeBytes_append, gf16ListLeBytes_append]
      have hl0 : (gf16ListLeBytes (ys.take idx)).length = 2 * idx := by
        rw [gf16ListLeBytes_length, List.length_take_of_le (by omega)]; omega
      have hl1 : (gf16ListLeBytes [ys[idx]'(by omega), ys[idx + 1]'(by omega), ys[idx + 2]'(by omega),
          ys[idx + 3]'(by omega), ys[idx + 4]'(by omega), ys[idx + 5]'(by omega),
          ys[idx + 6]'(by omega), ys[idx + 7]'(by omega)]).length = 16 := by simp [gf16ListLeBytes]
      have hl2 : (gf16ListLeBytes [ys[idx + 8]'(by omega), ys[idx + 9]'(by omega), ys[idx + 10]'(by omega),
          ys[idx + 11]'(by omega), ys[idx + 12]'(by omega), ys[idx + 13]'(by omega),
          ys[idx + 14]'(by omega), ys[idx + 15]'(by omega)]).length = 16 := by simp [gf16ListLeBytes]
      rw [ptsTo_append (by rw [List.length_append, List.length_append, hl0, hl1, hl2,
            gf16ListLeBytes_length, List.length_drop]; omega),
          ptsTo_append (by rw [List.length_append, hl0, hl1, hl2]; omega),
          ptsTo_append (by rw [hl0, hl1]; omega),
          List.length_append, List.length_append, List.length_append, hl0, hl1, hl2,
          show 2 * idx + 16 + 16 = 2 * (idx + 16) by omega,
          show yPtr + BitVec.ofNat 64 (2 * idx + 16) = (yPtr + BitVec.ofNat 64 (2 * idx)) + 16#64 by
            rw [BitVec.add_assoc, ← BitVec.ofNat_add],
          ptsTo_gf16_8, ptsTo_gf16_8]
      simp only [g0, g1]; sep_perm
    have hpt_sub32 : ((ptPtr + BitVec.ofNat 64 (4 * idx)) + 32#64) - 32#64 =
        ptPtr + BitVec.ofNat 64 (4 * idx) := by
      rw [BitVec.add_sub_cancel]
    have hun_sp : ptsToUninit (ptPtr + BitVec.ofNat 64 (4 * idx)) (4 * (ys.length - idx)) =
        (ptsToUninit (((ptPtr + BitVec.ofNat 64 (4 * idx)) + 32#64) - 32#64) 16 ∗
         ptsToUninit ((((ptPtr + BitVec.ofNat 64 (4 * idx)) + 32#64) - 32#64) + 16#64) 16 ∗
         ptsToUninit ((ptPtr + BitVec.ofNat 64 (4 * idx)) + 32#64) 16 ∗
         ptsToUninit (((ptPtr + BitVec.ofNat 64 (4 * idx)) + 32#64) + 16#64) 16 ∗
         ptsToUninit (ptPtr + BitVec.ofNat 64 (4 * (idx + 16))) (4 * (ys.length - (idx + 16)))) := by
      rw [hpt_sub32, show 4 * (ys.length - idx) = 16 + (16 + (16 + (16 + 4 * (ys.length - (idx + 16))))) by omega,
          ptsToUninit_add (by omega), ptsToUninit_add (by omega),
          ptsToUninit_add (by omega), ptsToUninit_add (by omega)]
      simp only [BitVec.add_assoc, show (16#64 + 16#64 : BitVec 64) = 32#64 by decide,
        show (32#64 + 16#64 : BitVec 64) = 48#64 by decide,
        show (48#64 + 16#64 : BitVec 64) = 64#64 by decide]
      rw [show BitVec.ofNat 64 (4 * idx) + 64#64 = BitVec.ofNat 64 (4 * (idx + 16)) by
            rw [← BitVec.ofNat_add, show 4 * idx + 64 = 4 * (idx + 16) by omega]]
    rw [hy_sp, hun_sp]
    prog_steps_block
    have hadd8 : zipSimdLanes true 16
        (pack8h (BitVec.ofNat 16 idx) (BitVec.ofNat 16 (idx + 1))
                (BitVec.ofNat 16 (idx + 2)) (BitVec.ofNat 16 (idx + 3))
                (BitVec.ofNat 16 (idx + 4)) (BitVec.ofNat 16 (idx + 5))
                (BitVec.ofNat 16 (idx + 6)) (BitVec.ofNat 16 (idx + 7)))
        0x80008000800080008000800080008#128 (· + ·) =
        pack8h (BitVec.ofNat 16 (idx + 8)) (BitVec.ofNat 16 (idx + 9))
               (BitVec.ofNat 16 (idx + 10)) (BitVec.ofNat 16 (idx + 11))
               (BitVec.ofNat 16 (idx + 12)) (BitVec.ofNat 16 (idx + 13))
               (BitVec.ofNat 16 (idx + 14)) (BitVec.ofNat 16 (idx + 15)) := by
      rw [step8_eq_pack8h, zipSimdLanes_add_8h,
          ← BitVec.ofNat_add, ← BitVec.ofNat_add, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
          ← BitVec.ofNat_add, ← BitVec.ofNat_add, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
          show idx + 1 + 8 = idx + 9 by omega, show idx + 2 + 8 = idx + 10 by omega,
          show idx + 3 + 8 = idx + 11 by omega, show idx + 4 + 8 = idx + 12 by omega,
          show idx + 5 + 8 = idx + 13 by omega, show idx + 6 + 8 = idx + 14 by omega,
          show idx + 7 + 8 = idx + 15 by omega]
    have hadd16 : zipSimdLanes true 16
        (pack8h (BitVec.ofNat 16 idx) (BitVec.ofNat 16 (idx + 1))
                (BitVec.ofNat 16 (idx + 2)) (BitVec.ofNat 16 (idx + 3))
                (BitVec.ofNat 16 (idx + 4)) (BitVec.ofNat 16 (idx + 5))
                (BitVec.ofNat 16 (idx + 6)) (BitVec.ofNat 16 (idx + 7)))
        0x100010001000100010001000100010#128 (· + ·) =
        pack8h (BitVec.ofNat 16 (idx + 16)) (BitVec.ofNat 16 (idx + 16 + 1))
               (BitVec.ofNat 16 (idx + 16 + 2)) (BitVec.ofNat 16 (idx + 16 + 3))
               (BitVec.ofNat 16 (idx + 16 + 4)) (BitVec.ofNat 16 (idx + 16 + 5))
               (BitVec.ofNat 16 (idx + 16 + 6)) (BitVec.ofNat 16 (idx + 16 + 7)) := by
      rw [step16_eq_pack8h, zipSimdLanes_add_8h,
          ← BitVec.ofNat_add, ← BitVec.ofNat_add, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
          ← BitVec.ofNat_add, ← BitVec.ofNat_add, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
          show idx + 1 + 16 = idx + 16 + 1 by omega, show idx + 2 + 16 = idx + 16 + 2 by omega,
          show idx + 3 + 16 = idx + 16 + 3 by omega, show idx + 4 + 16 = idx + 16 + 4 by omega,
          show idx + 5 + 16 = idx + 16 + 5 by omega, show idx + 6 + 16 = idx + 16 + 6 by omega,
          show idx + 7 + 16 = idx + 16 + 7 by omega]
    have hjoin16 :
        (ptsTo ptPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 (ys.take idx))) ∗
         ptsTo (((ptPtr + BitVec.ofNat 64 (4 * idx)) + 32#64) - 32#64) .full
           (leBytes128 (simdInterleaveChunkVals true 1#2 2
              (pack8h (BitVec.ofNat 16 idx) (BitVec.ofNat 16 (idx + 1))
                      (BitVec.ofNat 16 (idx + 2)) (BitVec.ofNat 16 (idx + 3))
                      (BitVec.ofNat 16 (idx + 4)) (BitVec.ofNat 16 (idx + 5))
                      (BitVec.ofNat 16 (idx + 6)) (BitVec.ofNat 16 (idx + 7))) g0 0#128 0#128 0)) ∗
         ptsTo ((((ptPtr + BitVec.ofNat 64 (4 * idx)) + 32#64) - 32#64) + 16#64) .full
           (leBytes128 (simdInterleaveChunkVals true 1#2 2
              (pack8h (BitVec.ofNat 16 idx) (BitVec.ofNat 16 (idx + 1))
                      (BitVec.ofNat 16 (idx + 2)) (BitVec.ofNat 16 (idx + 3))
                      (BitVec.ofNat 16 (idx + 4)) (BitVec.ofNat 16 (idx + 5))
                      (BitVec.ofNat 16 (idx + 6)) (BitVec.ofNat 16 (idx + 7))) g0 0#128 0#128 1)) ∗
         ptsTo ((ptPtr + BitVec.ofNat 64 (4 * idx)) + 32#64) .full
           (leBytes128 (simdInterleaveChunkVals true 1#2 2
              (zipSimdLanes true 16
                (pack8h (BitVec.ofNat 16 idx) (BitVec.ofNat 16 (idx + 1))
                        (BitVec.ofNat 16 (idx + 2)) (BitVec.ofNat 16 (idx + 3))
                        (BitVec.ofNat 16 (idx + 4)) (BitVec.ofNat 16 (idx + 5))
                        (BitVec.ofNat 16 (idx + 6)) (BitVec.ofNat 16 (idx + 7)))
                0x80008000800080008000800080008#128 (· + ·)) g1 0#128 0#128 0)) ∗
         ptsTo (((ptPtr + BitVec.ofNat 64 (4 * idx)) + 32#64) + 16#64) .full
           (leBytes128 (simdInterleaveChunkVals true 1#2 2
              (zipSimdLanes true 16
                (pack8h (BitVec.ofNat 16 idx) (BitVec.ofNat 16 (idx + 1))
                        (BitVec.ofNat 16 (idx + 2)) (BitVec.ofNat 16 (idx + 3))
                        (BitVec.ofNat 16 (idx + 4)) (BitVec.ofNat 16 (idx + 5))
                        (BitVec.ofNat 16 (idx + 6)) (BitVec.ofNat 16 (idx + 7)))
                0x80008000800080008000800080008#128 (· + ·)) g1 0#128 0#128 1))) =
        ptsTo ptPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 (ys.take (idx + 16)))) := by
      rw [hpt_sub32, hadd8]
      have hpair0 :
          (ptsTo (ptPtr + BitVec.ofNat 64 (4 * idx)) .full
            (leBytes128 (simdInterleaveChunkVals true 1#2 2
              (pack8h (BitVec.ofNat 16 idx) (BitVec.ofNat 16 (idx + 1))
                      (BitVec.ofNat 16 (idx + 2)) (BitVec.ofNat 16 (idx + 3))
                      (BitVec.ofNat 16 (idx + 4)) (BitVec.ofNat 16 (idx + 5))
                      (BitVec.ofNat 16 (idx + 6)) (BitVec.ofNat 16 (idx + 7))) g0 0#128 0#128 0)) ∗
           ptsTo ((ptPtr + BitVec.ofNat 64 (4 * idx)) + 16#64) .full
            (leBytes128 (simdInterleaveChunkVals true 1#2 2
              (pack8h (BitVec.ofNat 16 idx) (BitVec.ofNat 16 (idx + 1))
                      (BitVec.ofNat 16 (idx + 2)) (BitVec.ofNat 16 (idx + 3))
                      (BitVec.ofNat 16 (idx + 4)) (BitVec.ofNat 16 (idx + 5))
                      (BitVec.ofNat 16 (idx + 6)) (BitVec.ofNat 16 (idx + 7))) g0 0#128 0#128 1))) =
          ptsTo (ptPtr + BitVec.ofNat 64 (4 * idx)) .full
            (leBytes128 (simdInterleaveChunkVals true 1#2 2
              (pack8h (BitVec.ofNat 16 idx) (BitVec.ofNat 16 (idx + 1))
                      (BitVec.ofNat 16 (idx + 2)) (BitVec.ofNat 16 (idx + 3))
                      (BitVec.ofNat 16 (idx + 4)) (BitVec.ofNat 16 (idx + 5))
                      (BitVec.ofNat 16 (idx + 6)) (BitVec.ofNat 16 (idx + 7))) g0 0#128 0#128 0) ++
             leBytes128 (simdInterleaveChunkVals true 1#2 2
              (pack8h (BitVec.ofNat 16 idx) (BitVec.ofNat 16 (idx + 1))
                      (BitVec.ofNat 16 (idx + 2)) (BitVec.ofNat 16 (idx + 3))
                      (BitVec.ofNat 16 (idx + 4)) (BitVec.ofNat 16 (idx + 5))
                      (BitVec.ofNat 16 (idx + 6)) (BitVec.ofNat 16 (idx + 7))) g0 0#128 0#128 1)) := by
        rw [ptsTo_append (by rw [length_leBytes128, length_leBytes128]; decide), length_leBytes128]
      have hpair1 :
          (ptsTo ((ptPtr + BitVec.ofNat 64 (4 * idx)) + 32#64) .full
            (leBytes128 (simdInterleaveChunkVals true 1#2 2
              (pack8h (BitVec.ofNat 16 (idx + 8)) (BitVec.ofNat 16 (idx + 9))
                      (BitVec.ofNat 16 (idx + 10)) (BitVec.ofNat 16 (idx + 11))
                      (BitVec.ofNat 16 (idx + 12)) (BitVec.ofNat 16 (idx + 13))
                      (BitVec.ofNat 16 (idx + 14)) (BitVec.ofNat 16 (idx + 15))) g1 0#128 0#128 0)) ∗
           ptsTo (((ptPtr + BitVec.ofNat 64 (4 * idx)) + 32#64) + 16#64) .full
            (leBytes128 (simdInterleaveChunkVals true 1#2 2
              (pack8h (BitVec.ofNat 16 (idx + 8)) (BitVec.ofNat 16 (idx + 9))
                      (BitVec.ofNat 16 (idx + 10)) (BitVec.ofNat 16 (idx + 11))
                      (BitVec.ofNat 16 (idx + 12)) (BitVec.ofNat 16 (idx + 13))
                      (BitVec.ofNat 16 (idx + 14)) (BitVec.ofNat 16 (idx + 15))) g1 0#128 0#128 1))) =
          ptsTo ((ptPtr + BitVec.ofNat 64 (4 * idx)) + 32#64) .full
            (leBytes128 (simdInterleaveChunkVals true 1#2 2
              (pack8h (BitVec.ofNat 16 (idx + 8)) (BitVec.ofNat 16 (idx + 9))
                      (BitVec.ofNat 16 (idx + 10)) (BitVec.ofNat 16 (idx + 11))
                      (BitVec.ofNat 16 (idx + 12)) (BitVec.ofNat 16 (idx + 13))
                      (BitVec.ofNat 16 (idx + 14)) (BitVec.ofNat 16 (idx + 15))) g1 0#128 0#128 0) ++
             leBytes128 (simdInterleaveChunkVals true 1#2 2
              (pack8h (BitVec.ofNat 16 (idx + 8)) (BitVec.ofNat 16 (idx + 9))
                      (BitVec.ofNat 16 (idx + 10)) (BitVec.ofNat 16 (idx + 11))
                      (BitVec.ofNat 16 (idx + 12)) (BitVec.ofNat 16 (idx + 13))
                      (BitVec.ofNat 16 (idx + 14)) (BitVec.ofNat 16 (idx + 15))) g1 0#128 0#128 1)) := by
        rw [ptsTo_append (by rw [length_leBytes128, length_leBytes128]; decide), length_leBytes128]
      have hregrp :
          (ptsTo ptPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 (ys.take idx))) ∗
           ptsTo (ptPtr + BitVec.ofNat 64 (4 * idx)) .full
             (leBytes128 (simdInterleaveChunkVals true 1#2 2
               (pack8h (BitVec.ofNat 16 idx) (BitVec.ofNat 16 (idx + 1))
                       (BitVec.ofNat 16 (idx + 2)) (BitVec.ofNat 16 (idx + 3))
                       (BitVec.ofNat 16 (idx + 4)) (BitVec.ofNat 16 (idx + 5))
                       (BitVec.ofNat 16 (idx + 6)) (BitVec.ofNat 16 (idx + 7))) g0 0#128 0#128 0)) ∗
           ptsTo ((ptPtr + BitVec.ofNat 64 (4 * idx)) + 16#64) .full
             (leBytes128 (simdInterleaveChunkVals true 1#2 2
               (pack8h (BitVec.ofNat 16 idx) (BitVec.ofNat 16 (idx + 1))
                       (BitVec.ofNat 16 (idx + 2)) (BitVec.ofNat 16 (idx + 3))
                       (BitVec.ofNat 16 (idx + 4)) (BitVec.ofNat 16 (idx + 5))
                       (BitVec.ofNat 16 (idx + 6)) (BitVec.ofNat 16 (idx + 7))) g0 0#128 0#128 1)) ∗
           ptsTo ((ptPtr + BitVec.ofNat 64 (4 * idx)) + 32#64) .full
             (leBytes128 (simdInterleaveChunkVals true 1#2 2
               (pack8h (BitVec.ofNat 16 (idx + 8)) (BitVec.ofNat 16 (idx + 9))
                       (BitVec.ofNat 16 (idx + 10)) (BitVec.ofNat 16 (idx + 11))
                       (BitVec.ofNat 16 (idx + 12)) (BitVec.ofNat 16 (idx + 13))
                       (BitVec.ofNat 16 (idx + 14)) (BitVec.ofNat 16 (idx + 15))) g1 0#128 0#128 0)) ∗
           ptsTo (((ptPtr + BitVec.ofNat 64 (4 * idx)) + 32#64) + 16#64) .full
             (leBytes128 (simdInterleaveChunkVals true 1#2 2
               (pack8h (BitVec.ofNat 16 (idx + 8)) (BitVec.ofNat 16 (idx + 9))
                       (BitVec.ofNat 16 (idx + 10)) (BitVec.ofNat 16 (idx + 11))
                       (BitVec.ofNat 16 (idx + 12)) (BitVec.ofNat 16 (idx + 13))
                       (BitVec.ofNat 16 (idx + 14)) (BitVec.ofNat 16 (idx + 15))) g1 0#128 0#128 1))) =
          (ptsTo ptPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 (ys.take idx))) ∗
           (ptsTo (ptPtr + BitVec.ofNat 64 (4 * idx)) .full
              (leBytes128 (simdInterleaveChunkVals true 1#2 2
                (pack8h (BitVec.ofNat 16 idx) (BitVec.ofNat 16 (idx + 1))
                        (BitVec.ofNat 16 (idx + 2)) (BitVec.ofNat 16 (idx + 3))
                        (BitVec.ofNat 16 (idx + 4)) (BitVec.ofNat 16 (idx + 5))
                        (BitVec.ofNat 16 (idx + 6)) (BitVec.ofNat 16 (idx + 7))) g0 0#128 0#128 0)) ∗
            ptsTo ((ptPtr + BitVec.ofNat 64 (4 * idx)) + 16#64) .full
              (leBytes128 (simdInterleaveChunkVals true 1#2 2
                (pack8h (BitVec.ofNat 16 idx) (BitVec.ofNat 16 (idx + 1))
                        (BitVec.ofNat 16 (idx + 2)) (BitVec.ofNat 16 (idx + 3))
                        (BitVec.ofNat 16 (idx + 4)) (BitVec.ofNat 16 (idx + 5))
                        (BitVec.ofNat 16 (idx + 6)) (BitVec.ofNat 16 (idx + 7))) g0 0#128 0#128 1))) ∗
           (ptsTo ((ptPtr + BitVec.ofNat 64 (4 * idx)) + 32#64) .full
              (leBytes128 (simdInterleaveChunkVals true 1#2 2
                (pack8h (BitVec.ofNat 16 (idx + 8)) (BitVec.ofNat 16 (idx + 9))
                        (BitVec.ofNat 16 (idx + 10)) (BitVec.ofNat 16 (idx + 11))
                        (BitVec.ofNat 16 (idx + 12)) (BitVec.ofNat 16 (idx + 13))
                        (BitVec.ofNat 16 (idx + 14)) (BitVec.ofNat 16 (idx + 15))) g1 0#128 0#128 0)) ∗
            ptsTo (((ptPtr + BitVec.ofNat 64 (4 * idx)) + 32#64) + 16#64) .full
              (leBytes128 (simdInterleaveChunkVals true 1#2 2
                (pack8h (BitVec.ofNat 16 (idx + 8)) (BitVec.ofNat 16 (idx + 9))
                        (BitVec.ofNat 16 (idx + 10)) (BitVec.ofNat 16 (idx + 11))
                        (BitVec.ofNat 16 (idx + 12)) (BitVec.ofNat 16 (idx + 13))
                        (BitVec.ofNat 16 (idx + 14)) (BitVec.ofNat 16 (idx + 15))) g1 0#128 0#128 1)))) := by
        sep_perm
      rw [hregrp, hpair0, hpair1]
      simp only [g0, g1]
      rw [leBytes128_interleave_8h, leBytes128_interleave_8h, hys16,
          enumeratePts_append, enumeratePts_append, List.length_append,
          List.length_take_of_le (by omega), Nat.zero_add,
          ptListLeBytes_append, ptListLeBytes_append]
      have hl0 : (ptListLeBytes (PolyEncoder.enumeratePts 0 (ys.take idx))).length = 4 * idx := by
        rw [ptListLeBytes_length, PolyNextChunkPure.enumeratePts_length, List.length_take_of_le (by omega)]; omega
      have hl1 : (ptListLeBytes (PolyEncoder.enumeratePts idx
          [ys[idx]'(by omega), ys[idx + 1]'(by omega), ys[idx + 2]'(by omega), ys[idx + 3]'(by omega),
           ys[idx + 4]'(by omega), ys[idx + 5]'(by omega), ys[idx + 6]'(by omega), ys[idx + 7]'(by omega)])).length = 32 := by
        rw [ptListLeBytes_length, PolyNextChunkPure.enumeratePts_length]; rfl
      have hl2 : (ptListLeBytes (PolyEncoder.enumeratePts (idx + 8)
          [ys[idx + 8]'(by omega), ys[idx + 9]'(by omega), ys[idx + 10]'(by omega), ys[idx + 11]'(by omega),
           ys[idx + 12]'(by omega), ys[idx + 13]'(by omega), ys[idx + 14]'(by omega), ys[idx + 15]'(by omega)])).length = 32 := by
        rw [ptListLeBytes_length, PolyNextChunkPure.enumeratePts_length]; rfl
      have hlen_c : ([ys[idx]'(by omega), ys[idx + 1]'(by omega), ys[idx + 2]'(by omega), ys[idx + 3]'(by omega),
          ys[idx + 4]'(by omega), ys[idx + 5]'(by omega), ys[idx + 6]'(by omega), ys[idx + 7]'(by omega)]).length = 8 := rfl
      rw [hlen_c, Nat.zero_add]
      rw [ptsTo_append (by rw [List.length_append, hl0, hl1, hl2]; omega),
          ptsTo_append (by rw [hl0, hl1]; omega),
          List.length_append, hl0, hl1,
          show ptPtr + BitVec.ofNat 64 (4 * idx + 32) = (ptPtr + BitVec.ofNat 64 (4 * idx)) + 32#64 by
            rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
      have heta : ∀ g : GF16, (⟨g.value⟩ : GF16) = g := fun ⟨_⟩ => rfl
      simp only [PolyEncoder.enumeratePts, GF16.new, heta,
        show idx + 1 + 1 = idx + 2 by omega, show idx + 2 + 1 = idx + 3 by omega,
        show idx + 3 + 1 = idx + 4 by omega, show idx + 4 + 1 = idx + 5 by omega,
        show idx + 5 + 1 = idx + 6 by omega, show idx + 6 + 1 = idx + 7 by omega,
        show idx + 8 + 1 = idx + 9 by omega, show idx + 9 + 1 = idx + 10 by omega,
        show idx + 10 + 1 = idx + 11 by omega, show idx + 11 + 1 = idx + 12 by omega,
        show idx + 12 + 1 = idx + 13 by omega, show idx + 13 + 1 = idx + 14 by omega,
        show idx + 14 + 1 = idx + 15 by omega]
      sep_perm
    cases it' with
    | zero =>
      prog_branch_true by simp
      prog_steps_block
      by_cases hrem0 : ys.length = n16
      · prog_branch_true by simp [hrem0]
        have htake_all : ys.take (idx + 16) = ys := List.take_of_length_le (by omega)
        have hjoin16_all := hjoin16.trans
          (congrArg (fun l => ptsTo ptPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 l))) htake_all)
        refine Entails.trans ?_ (v5_check_complete_48 m allocSN deallocSN reallocSN
          lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post fp j ys ptPtr v8 v9 v10
          (ptsToU128 (ab 0 + 48#64) .full (word128OfBytesLE cst16_off240Atom.bytes 0) ∗
           ptsTo yPtr .full (gf16ListLeBytes ys) ∗ R) hn65536
          (Entails.trans (by sep_perm) hk52))
        rw [hy_sp, word128_cst16_off240, ← hjoin16_all, show ys.length - (idx + 16) = 0 by omega,
            show 4 * 0 = 0 by rfl, ptsToUninit_zero]; sep_perm
      · prog_branch_false by
          simp only [beq_eq_false_iff_ne]; intro h; have := congrArg BitVec.toNat h; simp at this; omega
        prog_steps_block
        by_cases hr4 : rem4 = 0
        · prog_branch_true by simp [hr4]
          refine Entails.trans ?_ (v5_enum_scalar_46 m allocSN deallocSN reallocSN
            lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post fp j n16 ys yPtr ptPtr v8 v9 v10
            (ptsToU128 (ab 0 + 48#64) .full (word128OfBytesLE cst16_off240Atom.bytes 0) ∗ R)
            (by omega) hn65536 (Entails.trans (by sep_perm) hk52))
          rw [hy_sp, word128_cst16_off240, show n16 = idx + 16 by omega, ← hjoin16]; sep_perm
        · prog_branch_false by
            simp only [beq_eq_false_iff_ne]; intro h; have := congrArg BitVec.toNat h; simp at this; omega
          refine Entails.trans ?_ (v5_enum_simd4_151 m allocSN deallocSN reallocSN
            lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post fp j n16 ys yPtr ptPtr v8 v9 v10
            (ptsToU128 (ab 0 + 48#64) .full (word128OfBytesLE cst16_off240Atom.bytes 0) ∗ R)
            (by omega) (by omega) hn65536 hsimd (Entails.trans (by sep_perm) hk52))
          rw [hy_sp, word128_cst16_off240, show n16 = idx + 16 by omega, ← hjoin16]; sep_perm
    | succ it'' =>
      prog_branch_false by
        simp only [beq_eq_false_iff_ne]; intro h; have := congrArg BitVec.toNat h; simp at this; omega
      have hcnt_next : BitVec.ofNat 64 (16 * (it'' + 1 + 1)) - 16#64 =
          BitVec.ofNat 64 (16 * (it'' + 1)) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp; omega))]; simp; omega
      have hpt_next : (ptPtr + BitVec.ofNat 64 (4 * idx)) + 96#64 =
          (ptPtr + BitVec.ofNat 64 (4 * (idx + 16))) + 32#64 := by
        rw [show (96#64 : BitVec 64) = 64#64 + 32#64 by rfl,
            ← BitVec.add_assoc (ptPtr + BitVec.ofNat 64 (4 * idx)),
            BitVec.add_assoc ptPtr, ← BitVec.ofNat_add, show 4 * idx + 64 = 4 * (idx + 16) by omega]
      have hy_next : (yPtr + BitVec.ofNat 64 (2 * idx)) + 48#64 =
          (yPtr + BitVec.ofNat 64 (2 * (idx + 16))) + 16#64 := by
        rw [show (48#64 : BitVec 64) = 32#64 + 16#64 by rfl,
            ← BitVec.add_assoc (yPtr + BitVec.ofNat 64 (2 * idx)),
            BitVec.add_assoc yPtr, ← BitVec.ofNat_add, show 2 * idx + 32 = 2 * (idx + 16) by omega]
      rw [hadd16, hcnt_next, hpt_next, hy_next]
      refine Entails.trans ?_ (ih (idx + 16) (by omega) (by omega))
      rw [hy_sp, ← hjoin16]; sep_perm

/-! ## 6. Unified Entry (`B35 → B52`) -/

theorem v5_enum_35 (fp selfPtr yPtr : BitVec 64) (j : Nat) (ys : List GF16)
    (v8 v9 v10 : BitVec 128) (pa sa : Nat) (R : SepProp)
    (_hj : j < 16) (hn65536 : ys.length ≤ 65536)
    (hpa : mallocPhysCost (4 * ys.length) ≤ pa)
    (hsa : mallocSlotsCost (4 * ys.length) ≤ sa)
    (hsimd : SimdRegsOk v8 v9 v10)
    (hk52 : ∀ (ptPtr : BitVec 64) (v8' v9' v10' : BitVec 128),
      SimdRegsOk v8' v9' v10' →
      (ys.length = 0 → ptPtr = 2#64) →
      (ys.length ≠ 0 → ptPtr ≠ 0#64 ∧ ptPtr.toNat % 2 = 0 ∧ ptPtr.toNat + 4 * ys.length ≤ 2 ^ 64) →
      (ptsToU64 (ab 0 + 80#64) .full (BitVec.ofNat 64 (j + 1)) ∗
       ptsToU64 (ab 0 + 88#64) .full (BitVec.ofNat 64 ys.length) ∗
       ptsToU128 (ab 0 + 48#64) .full (word128OfBytesLE cst16_off240Atom.bytes 0) ∗
       ptsTo ptPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) ∗
       OptPtVecBlock m.Block ptPtr ys.length ∗
       ptsToU64 (((selfPtr + 8#64) + BitVec.ofNat 64 (24 * j)) + 8#64) .full yPtr ∗
       ptsToU64 (((selfPtr + 8#64) + BitVec.ofNat 64 (24 * j)) + 16#64) .full (BitVec.ofNat 64 ys.length) ∗
       ptsTo yPtr .full (gf16ListLeBytes ys) ∗
       m.Heap (pa - if ys.length = 0 then 0 else mallocPhysCost (4 * ys.length))
              (sa - if ys.length = 0 then 0 else mallocSlotsCost (4 * ys.length)) ∗ R) ⊢
      (pnCtx m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post).wpBlk 52
        [.int .w64 (BitVec.ofNat 64 ys.length), .int .w64 0x7ffffffffffffffe#64,
         .int .w64 (BitVec.ofNat 64 (4 * ys.length)), .int .w64 fp, .int .w64 24#64,
         .v128 v8', .v128 v9', .v128 v10', .int .w64 ptPtr,
         .int .w64 (BitVec.ofNat 64 j), .v128 0x80008000800080008000800080008#128]) :
    (ptsToUninit (ab 0 + 80#64) 16 ∗
     ptsToU128 (ab 0 + 48#64) .full (word128OfBytesLE cst16_off240Atom.bytes 0) ∗
     ptsToU64 (((selfPtr + 8#64) + BitVec.ofNat 64 (24 * j)) + 8#64) .full yPtr ∗
     ptsToU64 (((selfPtr + 8#64) + BitVec.ofNat 64 (24 * j)) + 16#64) .full (BitVec.ofNat 64 ys.length) ∗
     ptsTo yPtr .full (gf16ListLeBytes ys) ∗
     m.Heap pa sa ∗ R) ⊢
    (pnCtx m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post).wpBlk 35
      [.int .w64 0x7ffffffffffffffe#64, .int .w64 fp, .int .w64 (selfPtr + 8#64),
       .int .w64 24#64, .v128 v8, .v128 v9, .v128 v10,
       .int .w64 (BitVec.ofNat 64 j), .v128 0x80008000800080008000800080008#128] := by
  have hun16 : ptsToUninit (ab 0 + 80#64) 16 =
      (ptsToUninit (ab 0 + 80#64) 8 ∗ ptsToUninit (ab 0 + 88#64) 8) := by
    rw [show (16 : Nat) = 8 + 8 from rfl, ptsToUninit_add (by decide), bv_add_ofNat_add]
  have hmadd : (selfPtr + 8#64) + BitVec.ofNat 64 j * 24#64 =
      (selfPtr + 8#64) + BitVec.ofNat 64 (24 * j) := by
    congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
  have hshl4 : BitVec.ofNat 64 ys.length <<< 2 = BitVec.ofNat 64 (4 * ys.length) := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  rw [hun16,
    show ptsToU64 (((selfPtr + 8#64) + BitVec.ofNat 64 (24 * j)) + 8#64) .full yPtr =
        ptsToU64 (((selfPtr + 8#64) + BitVec.ofNat 64 j * 24#64) + 8#64) .full yPtr by rw [hmadd],
    show ptsToU64 (((selfPtr + 8#64) + BitVec.ofNat 64 (24 * j)) + 16#64) .full (BitVec.ofNat 64 ys.length) =
        ptsToU64 (((selfPtr + 8#64) + BitVec.ofNat 64 j * 24#64) + 16#64) .full (BitVec.ofNat 64 ys.length) by rw [hmadd]]
  prog_steps_block
  rw [hshl4]
  prog_branch_false by simp [BitVec.ult]; omega
  prog_steps_block
  by_cases hn0 : ys.length = 0
  · prog_branch_true by simp [hn0]
    prog_steps_block
    dsimp only [Val.encodeLE, Val.asInt, Val.as64]
    prog_branch_true by simp [hn0]
    have hys_nil : ys = [] := List.eq_nil_of_length_eq_zero hn0
    have hk' := hk52 2#64 v8 v9 v10 hsimd (fun _ => rfl) (fun h => (h hn0).elim)
    simp only [hn0, ↓reduceIte, Nat.sub_zero, OptPtVecBlock] at hk'
    refine Entails.trans ?_ (v5_check_complete_48 m allocSN deallocSN reallocSN
      lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post fp j ys 2#64 v8 v9 v10
      (ptsToU64 (ab 0 + 88#64) .full (BitVec.ofNat 64 ys.length) ∗
       ptsToU128 (ab 0 + 48#64) .full (word128OfBytesLE cst16_off240Atom.bytes 0) ∗
       ptsToU64 (((selfPtr + 8#64) + BitVec.ofNat 64 (24 * j)) + 8#64) .full yPtr ∗
       ptsToU64 (((selfPtr + 8#64) + BitVec.ofNat 64 (24 * j)) + 16#64) .full (BitVec.ofNat 64 ys.length) ∗
       ptsTo yPtr .full (gf16ListLeBytes ys) ∗ m.Heap pa sa ∗ R) hn65536
      (by simp only [hn0] at hk' ⊢; exact Entails.trans (by sep_perm) hk'))
    simp only [hmadd, hys_nil, List.length_nil, PolyEncoder.enumeratePts, ptListLeBytes,
      List.flatMap_nil, ptsTo_nil]
    unfold ptsToU64; sep_perm
  · prog_branch_false by
      simp only [beq_eq_false_iff_ne]; intro h; have := congrArg BitVec.toNat h; simp at this; omega
    prog_steps_block
    prog_ext_call! (pnExt_noAlloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) => _
    prog_steps_block
    rename_i v8_1 hv8_1 v9_1 hv9_1 v10_1 hv10_1
    have hsimd1 : SimdRegsOk v8_1 v9_1 v10_1 := simdRegsOk_of_preserveLow64 hsimd hv8_1 hv9_1 hv10_1
    have h4n_toNat : (BitVec.ofNat 64 (4 * ys.length)).toNat = 4 * ys.length := by
      simp only [BitVec.toNat_ofNat]; omega
    prog_ext_call! (pnExt_alloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv pa sa) => ptPtr
    · dsimp [PolyNextChunkVDecBase.pnRegsOfGpr]
      exact ⟨by rw [h4n_toNat]; omega, by rw [h4n_toNat]; simp [MAX_MALLOC_REQ]; omega,
        by simp, by rw [h4n_toNat]; simp; omega,
        by rw [h4n_toNat]; exact hpa, by rw [h4n_toNat]; exact hsa⟩
    dsimp [PolyNextChunkVDecBase.pnRegsOfGpr]
    rw [h4n_toNat]
    simp only [sepConj_assoc]
    refine pure_sepConj_elim_left (fun ⟨hpt_ne, hpt_al, hpt_bnd⟩ => ?_)
    prog_steps_block
    dsimp only [Val.encodeLE, Val.asInt, Val.as64]
    rename_i v8' hv8' v9' hv9' v10' hv10'
    have hsimd' : SimdRegsOk v8' v9' v10' := simdRegsOk_of_preserveLow64 hsimd1 hv8' hv9' hv10'
    prog_branch_false by simp [hpt_ne]
    prog_steps_block
    prog_branch_true by
      simp only [bne_iff_ne]; intro h; have := congrArg BitVec.toNat h; simp at this; omega
    let R' : SepProp :=
      ptsToU64 (ab 0 + 88#64) .full (BitVec.ofNat 64 ys.length) ∗
      ptsToU128 (ab 0 + 48#64) .full (word128OfBytesLE cst16_off240Atom.bytes 0) ∗
      OptPtVecBlock m.Block ptPtr ys.length ∗
      ptsToU64 (((selfPtr + 8#64) + BitVec.ofNat 64 (24 * j)) + 8#64) .full yPtr ∗
      ptsToU64 (((selfPtr + 8#64) + BitVec.ofNat 64 (24 * j)) + 16#64) .full (BitVec.ofNat 64 ys.length) ∗
      m.Heap (pa - mallocPhysCost (4 * ys.length)) (sa - mallocSlotsCost (4 * ys.length)) ∗ R
    have hopt : m.Block ptPtr (4 * ys.length) ⊢ OptPtVecBlock m.Block ptPtr ys.length := by
      simp only [OptPtVecBlock, hn0, ↓reduceIte]
      exact pure_sepConj_intro_left ⟨hpt_ne, by omega⟩ Entails.rfl
    have hk52' :
        (ptsToU64 (ab 0 + 80#64) .full (BitVec.ofNat 64 (j + 1)) ∗
         ptsTo ptPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) ∗
         ptsTo yPtr .full (gf16ListLeBytes ys) ∗ R') ⊢
        (pnCtx m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post).wpBlk 52
          [.int .w64 (BitVec.ofNat 64 ys.length), .int .w64 0x7ffffffffffffffe#64,
           .int .w64 (BitVec.ofNat 64 (4 * ys.length)), .int .w64 fp, .int .w64 24#64,
           .v128 v8', .v128 v9', .v128 v10', .int .w64 ptPtr,
           .int .w64 (BitVec.ofNat 64 j), .v128 0x80008000800080008000800080008#128] := by
      have h := hk52 ptPtr v8' v9' v10' hsimd' (fun h => (hn0 h).elim)
        (fun _ => ⟨hpt_ne, by omega, hpt_bnd.2⟩)
      simp only [hn0, ↓reduceIte] at h
      exact Entails.trans (by dsimp only [R']; sep_perm) h
    have hscalar0 :
        (ptsToUninit (ab 0 + 80#64) 8 ∗ ptsTo yPtr .full (gf16ListLeBytes ys) ∗
         ptsToUninit ptPtr (4 * ys.length) ∗ R') ⊢
        (pnCtx m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post).wpBlk 45
          [.int .w64 (BitVec.ofNat 64 ys.length), .int .w64 0x7ffffffffffffffe#64,
           .int .w64 (BitVec.ofNat 64 (4 * ys.length)), .int .w64 fp, .int .w64 yPtr,
           .int .w64 24#64, .v128 v8', .v128 v9', .v128 v10', .int .w64 ptPtr,
           .int .w64 (BitVec.ofNat 64 j), .v128 0x80008000800080008000800080008#128] := by
      prog_steps_block
      refine Entails.trans ?_ (v5_enum_scalar_46 m allocSN deallocSN reallocSN
        lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post fp j 0 ys yPtr ptPtr v8' v9' v10' R'
        (by omega) hn65536 hk52')
      simp [List.take, PolyEncoder.enumeratePts, ptListLeBytes, ptsTo_nil]; sep_perm
    have hpre_R' :
        (ptsToUninit ptPtr (4 * ys.length) ∗ m.Block ptPtr (4 * ys.length) ∗
         m.Heap (pa - mallocPhysCost (4 * ys.length)) (sa - mallocSlotsCost (4 * ys.length)) ∗
         ptsToU64 (((selfPtr + 8#64) + BitVec.ofNat 64 j * 24#64) + 8#64) .full yPtr ∗
         ptsToU64 (((selfPtr + 8#64) + BitVec.ofNat 64 j * 24#64) + 16#64) .full (BitVec.ofNat 64 ys.length) ∗
         ptsToUninit (ab 0 + 80#64) 8 ∗
         ptsTo (ab 0 + 88#64) .full (leBytes64 (BitVec.ofNat 64 ys.length)) ∗
         ptsToU128 (ab 0 + 48#64) .full (word128OfBytesLE cst16_off240Atom.bytes 0) ∗
         ptsTo yPtr .full (gf16ListLeBytes ys) ∗ R) ⊢
        (ptsToUninit (ab 0 + 80#64) 8 ∗ ptsTo yPtr .full (gf16ListLeBytes ys) ∗
         ptsToUninit ptPtr (4 * ys.length) ∗ R') := by
      rw [hmadd]; dsimp only [R']; unfold ptsToU64
      exact Entails.trans (by sep_perm) (sepConj_mono_left _ hopt |>.trans (by sep_perm))
    refine Entails.trans (by sep_perm) (Entails.trans hpre_R' ?_)
    prog_steps_block
    by_cases hlt4 : ys.length < 4
    · prog_branch_true by simp [BitVec.ult]; omega
      exact hscalar0
    · prog_branch_false by simp [BitVec.ult]; omega
      have h43 :
          (ptsToUninit (ab 0 + 80#64) 8 ∗ ptsTo yPtr .full (gf16ListLeBytes ys) ∗
           ptsToUninit ptPtr (4 * ys.length) ∗ R') ⊢
          (pnCtx m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post).wpBlk 43
            [.int .w64 (BitVec.ofNat 64 ys.length), .int .w64 0x7ffffffffffffffe#64,
             .int .w64 (BitVec.ofNat 64 (4 * ys.length)), .int .w64 fp, .int .w64 yPtr,
             .int .w64 24#64, .v128 v8', .v128 v9', .v128 v10', .int .w64 ptPtr,
             .int .w64 (BitVec.ofNat 64 j), .v128 0x80008000800080008000800080008#128] := by
        prog_steps_block
        by_cases h16 : 16 ≤ ys.length
        · prog_branch_true by simp [BitVec.ule]; omega
          refine Entails.trans ?_ (v5_enum_simd16_147 m allocSN deallocSN reallocSN
            lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post fp j ys yPtr ptPtr v8' v9' v10'
            (ptsToU64 (ab 0 + 88#64) .full (BitVec.ofNat 64 ys.length) ∗
             OptPtVecBlock m.Block ptPtr ys.length ∗
             ptsToU64 (((selfPtr + 8#64) + BitVec.ofNat 64 (24 * j)) + 8#64) .full yPtr ∗
             ptsToU64 (((selfPtr + 8#64) + BitVec.ofNat 64 (24 * j)) + 16#64) .full (BitVec.ofNat 64 ys.length) ∗
             m.Heap (pa - mallocPhysCost (4 * ys.length)) (sa - mallocSlotsCost (4 * ys.length)) ∗ R)
            h16 hn65536 hsimd' (Entails.trans (by dsimp only [R']; sep_perm) hk52'))
          dsimp only [R']; sep_perm
        · prog_branch_false by simp [BitVec.ule]; omega
          prog_steps_block
          refine Entails.trans ?_ (v5_enum_simd4_151 m allocSN deallocSN reallocSN
            lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post fp j 0 ys yPtr ptPtr v8' v9' v10' R'
            (by omega) (by omega) hn65536 hsimd' hk52')
          simp [List.take, PolyEncoder.enumeratePts, ptListLeBytes, ptsTo_nil]; sep_perm
      prog_steps_block
      dsimp only [pnCtx, ProofLib.Core.V5.MidBlockCtx.wpBlk] at h43 hscalar0
      split
      · split
        · exact h43
        · exact hscalar0
      · exact h43

end Blocks

end

end LibsignalBinary.Proofs.Spqr.PolyNextChunkVDecEnum
