/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2SimdBase -- proof-setup: allow-public-import

/-!
# Pure NEON NTT Base-Case Chunk & Dot-Product Bridges (`LibsignalBinary.Proofs.Crypto.MlKem.Encaps2NttMulPure`)

Proves bit-exact equivalence of the 47-instruction `P5` NEON vector pipeline (`+0x0ca0..+0x0d88`)
to `CryptoGames.MLKEM.neonPolyNttMul16` and the 3-way accumulator fold to `mlkem768Encaps2List`'s
`dot` polynomial (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Encaps2NttMulPure

open CryptoGames.MLKEM (Poly16 neonMontgomeryReduce16 neonMontgomeryMul16 neonPolyNttMul16
  zetasTimesMontgomeryR)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  lane8 lane16 lane32 pack8x16 pack16x8 dup8x16
  fin8_cases fin4_cases lane16_pack8x16 lane16_dup8x16 ext_lane16
  PolyVec128 lane16_polyVec128
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdAdd8h simdSub8h simdMul8h simdSqdmulh8h simdSshr8h simdExt16b
  simdTrn1_8h simdTrn2_8h simdTrn1_4s simdTrn2_4s simdSmull4s simdSmlal4s
  lane16_simdAdd8h lane16_simdSub8h lane16_simdMul8h lane16_simdSqdmulh8h lane16_simdSshr8h
  lane16_simdTrn1_8h lane16_simdTrn2_8h lane32_simdTrn1_4s lane32_simdTrn2_4s
  lane32_simdSmull4s lane32_simdSmlal4s
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith (
  zetaTableAt zetaTableAt_eq_zetasTimesMontgomeryR
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2SimdBase (
  simdRev64_4s simdUzp1_4s simdIns16
  lane32_simdRev64_4s lane32_simdUzp1_4s lane16_simdIns16
)

/-! ## 1. Pure 47-Instruction `P5` Chunk Pipeline (`nttMulChunkVecs`) -/

@[expose] def unshufflePair (ev od : BitVec 128) : BitVec 128 × BitVec 128 :=
  let v4 := simdTrn1_8h ev od
  let v2 := simdTrn2_8h ev od
  let v3 := simdTrn1_4s v4 v2
  let v2' := simdTrn2_4s v4 v2
  (simdUzp1_4s v3 (simdRev64_4s v3), simdUzp1_4s v2' (simdRev64_4s v2'))

@[expose] def nttMulChunkVecs (lhs0 lhs1 rhs0 rhs1 : BitVec 128)
    (z0 z1 z2 z3 : BitVec 16) : BitVec 128 × BitVec 128 :=
  let v17 := dup8x16 62209#16
  let v18 := dup8x16 3329#16
  let v20 := simdIns16 (simdIns16 (simdIns16 ((z0.zeroExtend 32).zeroExtend 128) 1 z2) 2 (-z0)) 3 (-z2)
  let v21 := simdIns16 (simdIns16 (simdIns16 ((z1.zeroExtend 32).zeroExtend 128) 1 z3) 2 (-z1)) 3 (-z3)
  let v6 := simdTrn2_8h lhs0 lhs1
  let v2 := simdTrn1_8h lhs0 lhs1
  let v7 := simdTrn2_8h rhs0 rhs1
  let v4 := simdTrn1_8h rhs0 rhs1
  let v16a := simdMul8h v6 v7
  let v19a := simdSqdmulh8h v6 v7
  let v3a := simdSmull4s false v4 v6
  let v6a := simdSmull4s true v4 v6
  let v16b := simdMul8h v16a v17
  let v19b := simdSshr8h v19a 1
  let v3b := simdSmlal4s false v3a v7 v2
  let v6b := simdSmlal4s true v6a v7 v2
  let v16c := simdSub8h v19b (simdSshr8h (simdSqdmulh8h v16b v18) 1)
  let v5a := simdExt16b v16c v16c 8
  let v16d := simdSmlal4s false (simdSmull4s false v16c v20) v4 v2
  let v5b := simdSmlal4s true (simdSmull4s false v5a v21) v4 v2
  let oddLo := simdTrn1_8h v3b v6b
  let oddHi := simdTrn2_8h v3b v6b
  let evLo := simdTrn1_8h v16d v5b
  let evHi := simdTrn2_8h v16d v5b
  let oddRed := simdSub8h oddHi (simdSshr8h (simdSqdmulh8h (simdMul8h oddLo v17) v18) 1)
  let evRed := simdSub8h evHi (simdSshr8h (simdSqdmulh8h (simdMul8h evLo v17) v18) 1)
  unshufflePair evRed oddRed

/-! ## 2. Sub-Word Extraction & Permutation Lemmas -/

private theorem lane16_of_lane32_lo (v : BitVec 128) (r : Fin 4) :
    lane16 v ⟨2 * r.val, by omega⟩ = (lane32 v r).truncate 16 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [lane16, lane32, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and, show k < 32 by omega]
  exact congrArg v.getLsbD (by omega)

private theorem lane16_of_lane32_hi (v : BitVec 128) (r : Fin 4) :
    lane16 v ⟨2 * r.val + 1, by omega⟩ = ((lane32 v r) >>> 16).truncate 16 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [lane16, lane32, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and,
    show 16 + k < 32 by omega]
  exact congrArg v.getLsbD (by omega)

private theorem lane32_pack8x16 (f : Fin 8 → BitVec 16) (r : Fin 4) :
    lane32 (pack8x16 f) r =
      (f ⟨2 * r.val + 1, by omega⟩) ++ (f ⟨2 * r.val, by omega⟩) := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  have hlo := lane16_of_lane32_lo (pack8x16 f) r
  have hhi := lane16_of_lane32_hi (pack8x16 f) r
  rw [lane16_pack8x16] at hlo hhi
  by_cases hk16 : k < 16
  · have h := congrArg (fun x => x.getLsbD k) hlo.symm
    rw [BitVec.getLsbD_append]
    simpa [BitVec.truncate_eq_setWidth, hk16, hk] using h
  · have hk' : k - 16 < 16 := by omega
    have h := congrArg (fun x => x.getLsbD (k - 16)) hhi.symm
    simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      hk', decide_true, Bool.true_and, show 16 + (k - 16) = k by omega] at h
    rw [BitVec.getLsbD_append]
    simp [hk16, h]

private theorem lane16_append_lo (hi lo : BitVec 16) : (hi ++ lo : BitVec 32).truncate 16 = lo := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth]
  simp only [hk, decide_true, Bool.true_and, BitVec.getLsbD_append]
  simp [hk]

private theorem lane16_append_hi (hi lo : BitVec 16) : ((hi ++ lo : BitVec 32) >>> 16).truncate 16 = hi := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  simp only [hk, decide_true, Bool.true_and, BitVec.getLsbD_append]
  simp [hk]

private theorem lane16_trn1_from_4s (lo hi : BitVec 128) (r : Fin 4) :
    lane16 (simdTrn1_8h lo hi) ⟨2 * r.val, by omega⟩ = (lane32 lo r).truncate 16 ∧
    lane16 (simdTrn1_8h lo hi) ⟨2 * r.val + 1, by omega⟩ = (lane32 hi r).truncate 16 := by
  constructor
  · rw [lane16_simdTrn1_8h]
    simp [Nat.mul_div_right _ (by decide : 0 < 2), Nat.mul_comm r.val 2, ← lane16_of_lane32_lo]
  · rw [lane16_simdTrn1_8h]
    have hmod : (2 * r.val + 1) % 2 = 1 := by omega
    have hdiv : (2 * r.val + 1) / 2 = r.val := by omega
    simp [hmod, hdiv, Nat.mul_comm r.val 2, ← lane16_of_lane32_lo]

private theorem lane16_trn2_from_4s (lo hi : BitVec 128) (r : Fin 4) :
    lane16 (simdTrn2_8h lo hi) ⟨2 * r.val, by omega⟩ = ((lane32 lo r) >>> 16).truncate 16 ∧
    lane16 (simdTrn2_8h lo hi) ⟨2 * r.val + 1, by omega⟩ = ((lane32 hi r) >>> 16).truncate 16 := by
  constructor
  · rw [lane16_simdTrn2_8h]
    simp [Nat.mul_div_right _ (by decide : 0 < 2), Nat.mul_comm r.val 2, ← lane16_of_lane32_hi]
  · rw [lane16_simdTrn2_8h]
    have hmod : (2 * r.val + 1) % 2 = 1 := by omega
    have hdiv : (2 * r.val + 1) / 2 = r.val := by omega
    simp [hmod, hdiv, Nat.mul_comm r.val 2, ← lane16_of_lane32_hi]

private theorem lane16_unshufflePair_fst (ev od : BitVec 128) :
    (lane16 (unshufflePair ev od).1 0 = lane16 ev 0) ∧
    (lane16 (unshufflePair ev od).1 1 = lane16 od 0) ∧
    (lane16 (unshufflePair ev od).1 2 = lane16 ev 4) ∧
    (lane16 (unshufflePair ev od).1 3 = lane16 od 4) ∧
    (lane16 (unshufflePair ev od).1 4 = lane16 ev 1) ∧
    (lane16 (unshufflePair ev od).1 5 = lane16 od 1) ∧
    (lane16 (unshufflePair ev od).1 6 = lane16 ev 5) ∧
    (lane16 (unshufflePair ev od).1 7 = lane16 od 5) := by
  dsimp only [unshufflePair]
  set u := simdTrn1_4s (simdTrn1_8h ev od) (simdTrn2_8h ev od)
  have hev (r : Fin 4) : lane32 (simdTrn1_8h ev od) r =
      (lane16 od ⟨2 * r.val, by omega⟩) ++ (lane16 ev ⟨2 * r.val, by omega⟩) := by
    have hd : (2 * r.val + 1) / 2 * 2 = 2 * r.val := by omega
    unfold simdTrn1_8h; rw [lane32_pack8x16]
    simp [hd, Nat.mul_div_right _ (by decide : 0 < 2), Nat.mul_comm r.val 2]
  have hod (r : Fin 4) : lane32 (simdTrn2_8h ev od) r =
      (lane16 od ⟨2 * r.val + 1, by omega⟩) ++ (lane16 ev ⟨2 * r.val + 1, by omega⟩) := by
    have hd : (2 * r.val + 1) / 2 * 2 = 2 * r.val := by omega
    unfold simdTrn2_8h; rw [lane32_pack8x16]
    simp [hd, Nat.mul_div_right _ (by decide : 0 < 2), Nat.mul_comm r.val 2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [u, lane32_simdUzp1_4s, lane32_simdTrn1_4s, hev, lane16_append_lo] using
      lane16_of_lane32_lo (simdUzp1_4s u (simdRev64_4s u)) 0
  · simpa [u, lane32_simdUzp1_4s, lane32_simdTrn1_4s, hev, lane16_append_hi] using
      lane16_of_lane32_hi (simdUzp1_4s u (simdRev64_4s u)) 0
  · simpa [u, lane32_simdUzp1_4s, lane32_simdTrn1_4s, hev, lane16_append_lo] using
      lane16_of_lane32_lo (simdUzp1_4s u (simdRev64_4s u)) 1
  · simpa [u, lane32_simdUzp1_4s, lane32_simdTrn1_4s, hev, lane16_append_hi] using
      lane16_of_lane32_hi (simdUzp1_4s u (simdRev64_4s u)) 1
  · simpa [u, lane32_simdUzp1_4s, lane32_simdRev64_4s, lane32_simdTrn1_4s, hod, lane16_append_lo] using
      lane16_of_lane32_lo (simdUzp1_4s u (simdRev64_4s u)) 2
  · simpa [u, lane32_simdUzp1_4s, lane32_simdRev64_4s, lane32_simdTrn1_4s, hod, lane16_append_hi] using
      lane16_of_lane32_hi (simdUzp1_4s u (simdRev64_4s u)) 2
  · simpa [u, lane32_simdUzp1_4s, lane32_simdRev64_4s, lane32_simdTrn1_4s, hod, lane16_append_lo] using
      lane16_of_lane32_lo (simdUzp1_4s u (simdRev64_4s u)) 3
  · simpa [u, lane32_simdUzp1_4s, lane32_simdRev64_4s, lane32_simdTrn1_4s, hod, lane16_append_hi] using
      lane16_of_lane32_hi (simdUzp1_4s u (simdRev64_4s u)) 3

private theorem lane16_unshufflePair_snd (ev od : BitVec 128) :
    (lane16 (unshufflePair ev od).2 0 = lane16 ev 2) ∧
    (lane16 (unshufflePair ev od).2 1 = lane16 od 2) ∧
    (lane16 (unshufflePair ev od).2 2 = lane16 ev 6) ∧
    (lane16 (unshufflePair ev od).2 3 = lane16 od 6) ∧
    (lane16 (unshufflePair ev od).2 4 = lane16 ev 3) ∧
    (lane16 (unshufflePair ev od).2 5 = lane16 od 3) ∧
    (lane16 (unshufflePair ev od).2 6 = lane16 ev 7) ∧
    (lane16 (unshufflePair ev od).2 7 = lane16 od 7) := by
  dsimp only [unshufflePair]
  set u := simdTrn2_4s (simdTrn1_8h ev od) (simdTrn2_8h ev od)
  have hev (r : Fin 4) : lane32 (simdTrn1_8h ev od) r =
      (lane16 od ⟨2 * r.val, by omega⟩) ++ (lane16 ev ⟨2 * r.val, by omega⟩) := by
    have hd : (2 * r.val + 1) / 2 * 2 = 2 * r.val := by omega
    unfold simdTrn1_8h; rw [lane32_pack8x16]
    simp [hd, Nat.mul_div_right _ (by decide : 0 < 2), Nat.mul_comm r.val 2]
  have hod (r : Fin 4) : lane32 (simdTrn2_8h ev od) r =
      (lane16 od ⟨2 * r.val + 1, by omega⟩) ++ (lane16 ev ⟨2 * r.val + 1, by omega⟩) := by
    have hd : (2 * r.val + 1) / 2 * 2 = 2 * r.val := by omega
    unfold simdTrn2_8h; rw [lane32_pack8x16]
    simp [hd, Nat.mul_div_right _ (by decide : 0 < 2), Nat.mul_comm r.val 2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [u, lane32_simdUzp1_4s, lane32_simdTrn2_4s, hev, lane16_append_lo] using
      lane16_of_lane32_lo (simdUzp1_4s u (simdRev64_4s u)) 0
  · simpa [u, lane32_simdUzp1_4s, lane32_simdTrn2_4s, hev, lane16_append_hi] using
      lane16_of_lane32_hi (simdUzp1_4s u (simdRev64_4s u)) 0
  · simpa [u, lane32_simdUzp1_4s, lane32_simdTrn2_4s, hev, lane16_append_lo] using
      lane16_of_lane32_lo (simdUzp1_4s u (simdRev64_4s u)) 1
  · simpa [u, lane32_simdUzp1_4s, lane32_simdTrn2_4s, hev, lane16_append_hi] using
      lane16_of_lane32_hi (simdUzp1_4s u (simdRev64_4s u)) 1
  · simpa [u, lane32_simdUzp1_4s, lane32_simdRev64_4s, lane32_simdTrn2_4s, hod, lane16_append_lo] using
      lane16_of_lane32_lo (simdUzp1_4s u (simdRev64_4s u)) 2
  · simpa [u, lane32_simdUzp1_4s, lane32_simdRev64_4s, lane32_simdTrn2_4s, hod, lane16_append_hi] using
      lane16_of_lane32_hi (simdUzp1_4s u (simdRev64_4s u)) 2
  · simpa [u, lane32_simdUzp1_4s, lane32_simdRev64_4s, lane32_simdTrn2_4s, hod, lane16_append_lo] using
      lane16_of_lane32_lo (simdUzp1_4s u (simdRev64_4s u)) 3
  · simpa [u, lane32_simdUzp1_4s, lane32_simdRev64_4s, lane32_simdTrn2_4s, hod, lane16_append_hi] using
      lane16_of_lane32_hi (simdUzp1_4s u (simdRev64_4s u)) 3

private theorem lane8_pack16x8 (f : Fin 16 → BitVec 8) (idx : Fin 16) :
    lane8 (pack16x8 f) idx = f idx := by
  rcases idx with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n, hn⟩ <;> try omega
  all_goals (
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    unfold pack16x8 lane8; rw [BitVec.getLsbD_extractLsb']
    simp only [hk, decide_true, Bool.true_and]
    repeat (rw [BitVec.getLsbD_append]; split <;> try omega)
    exact congrArg (f _).getLsbD (by omega)
  )

private theorem lane16_ext8_low4 (v : BitVec 128) (i : Fin 4) :
    lane16 (simdExt16b v v 8) ⟨i.val, by omega⟩ = lane16 v ⟨i.val + 4, by omega⟩ := by
  have hbyte (m : Fin 16) (hm : m.val < 8) :
      lane8 (simdExt16b v v 8) m = lane8 v ⟨m.val + 8, by omega⟩ := by
    simp only [simdExt16b, lane8_pack16x8, show m.val + 8 < 16 by omega, ↓reduceDIte]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  by_cases hk8 : k < 8
  · have h := congrArg (fun x => x.getLsbD k) (hbyte ⟨2 * i.val, by omega⟩ (by simp; omega))
    simpa [lane16, lane8, hk, hk8, show 16 * i.val + k = 8 * (2 * i.val) + k by omega,
      show 16 * (i.val + 4) + k = 8 * (2 * i.val + 8) + k by omega] using h
  · have hk' : k - 8 < 8 := by omega
    have h := congrArg (fun x => x.getLsbD (k - 8)) (hbyte ⟨2 * i.val + 1, by omega⟩ (by simp; omega))
    simpa [lane16, lane8, hk, hk', show 16 * i.val + k = 8 * (2 * i.val + 1) + (k - 8) by omega,
      show 16 * (i.val + 4) + k = 8 * (2 * i.val + 1 + 8) + (k - 8) by omega] using h

private theorem lane16_zext32_128_zero (z : BitVec 16) (h : 0 < 8) :
    lane16 ((z.zeroExtend 32).zeroExtend 128) ⟨0, h⟩ = z := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp [lane16, BitVec.zeroExtend, hk, show k < 128 by omega]

private theorem trn1_0 (lo hi : BitVec 128) : lane16 (simdTrn1_8h lo hi) 0 = (lane32 lo 0).truncate 16 := (lane16_trn1_from_4s lo hi 0).1
private theorem trn1_1 (lo hi : BitVec 128) : lane16 (simdTrn1_8h lo hi) 1 = (lane32 hi 0).truncate 16 := (lane16_trn1_from_4s lo hi 0).2
private theorem trn1_2 (lo hi : BitVec 128) : lane16 (simdTrn1_8h lo hi) 2 = (lane32 lo 1).truncate 16 := (lane16_trn1_from_4s lo hi 1).1
private theorem trn1_3 (lo hi : BitVec 128) : lane16 (simdTrn1_8h lo hi) 3 = (lane32 hi 1).truncate 16 := (lane16_trn1_from_4s lo hi 1).2
private theorem trn1_4 (lo hi : BitVec 128) : lane16 (simdTrn1_8h lo hi) 4 = (lane32 lo 2).truncate 16 := (lane16_trn1_from_4s lo hi 2).1
private theorem trn1_5 (lo hi : BitVec 128) : lane16 (simdTrn1_8h lo hi) 5 = (lane32 hi 2).truncate 16 := (lane16_trn1_from_4s lo hi 2).2
private theorem trn1_6 (lo hi : BitVec 128) : lane16 (simdTrn1_8h lo hi) 6 = (lane32 lo 3).truncate 16 := (lane16_trn1_from_4s lo hi 3).1
private theorem trn1_7 (lo hi : BitVec 128) : lane16 (simdTrn1_8h lo hi) 7 = (lane32 hi 3).truncate 16 := (lane16_trn1_from_4s lo hi 3).2

private theorem trn2_0 (lo hi : BitVec 128) : lane16 (simdTrn2_8h lo hi) 0 = ((lane32 lo 0) >>> 16).truncate 16 := (lane16_trn2_from_4s lo hi 0).1
private theorem trn2_1 (lo hi : BitVec 128) : lane16 (simdTrn2_8h lo hi) 1 = ((lane32 hi 0) >>> 16).truncate 16 := (lane16_trn2_from_4s lo hi 0).2
private theorem trn2_2 (lo hi : BitVec 128) : lane16 (simdTrn2_8h lo hi) 2 = ((lane32 lo 1) >>> 16).truncate 16 := (lane16_trn2_from_4s lo hi 1).1
private theorem trn2_3 (lo hi : BitVec 128) : lane16 (simdTrn2_8h lo hi) 3 = ((lane32 hi 1) >>> 16).truncate 16 := (lane16_trn2_from_4s lo hi 1).2
private theorem trn2_4 (lo hi : BitVec 128) : lane16 (simdTrn2_8h lo hi) 4 = ((lane32 lo 2) >>> 16).truncate 16 := (lane16_trn2_from_4s lo hi 2).1
private theorem trn2_5 (lo hi : BitVec 128) : lane16 (simdTrn2_8h lo hi) 5 = ((lane32 hi 2) >>> 16).truncate 16 := (lane16_trn2_from_4s lo hi 2).2
private theorem trn2_6 (lo hi : BitVec 128) : lane16 (simdTrn2_8h lo hi) 6 = ((lane32 lo 3) >>> 16).truncate 16 := (lane16_trn2_from_4s lo hi 3).1
private theorem trn2_7 (lo hi : BitVec 128) : lane16 (simdTrn2_8h lo hi) 7 = ((lane32 hi 3) >>> 16).truncate 16 := (lane16_trn2_from_4s lo hi 3).2

private theorem ext8_0 (v : BitVec 128) (h : 0 < 8) : lane16 (simdExt16b v v 8) ⟨0, h⟩ = lane16 v ⟨4, by decide⟩ := lane16_ext8_low4 v 0
private theorem ext8_1 (v : BitVec 128) (h : 1 < 8) : lane16 (simdExt16b v v 8) ⟨1, h⟩ = lane16 v ⟨5, by decide⟩ := lane16_ext8_low4 v 1
private theorem ext8_2 (v : BitVec 128) (h : 2 < 8) : lane16 (simdExt16b v v 8) ⟨2, h⟩ = lane16 v ⟨6, by decide⟩ := lane16_ext8_low4 v 2
private theorem ext8_3 (v : BitVec 128) (h : 3 < 8) : lane16 (simdExt16b v v 8) ⟨3, h⟩ = lane16 v ⟨7, by decide⟩ := lane16_ext8_low4 v 3

private theorem smlal_lo (acc a b : BitVec 128) (r : Fin 4) :
    lane32 (simdSmlal4s false acc a b) r =
      lane32 acc r + (lane16 a ⟨r.val, by omega⟩).signExtend 32 * (lane16 b ⟨r.val, by omega⟩).signExtend 32 := by
  simp [lane32_simdSmlal4s]

private theorem smlal_hi (acc a b : BitVec 128) (r : Fin 4) :
    lane32 (simdSmlal4s true acc a b) r =
      lane32 acc r + (lane16 a ⟨4 + r.val, by omega⟩).signExtend 32 * (lane16 b ⟨4 + r.val, by omega⟩).signExtend 32 := by
  simp [lane32_simdSmlal4s]

private theorem smull_lo (a b : BitVec 128) (r : Fin 4) :
    lane32 (simdSmull4s false a b) r =
      (lane16 a ⟨r.val, by omega⟩).signExtend 32 * (lane16 b ⟨r.val, by omega⟩).signExtend 32 := by
  simp [lane32_simdSmull4s]

private theorem smull_hi (a b : BitVec 128) (r : Fin 4) :
    lane32 (simdSmull4s true a b) r =
      (lane16 a ⟨4 + r.val, by omega⟩).signExtend 32 * (lane16 b ⟨4 + r.val, by omega⟩).signExtend 32 := by
  simp [lane32_simdSmull4s]

/-! ## 3. Main `nttMulChunkVecs_eq_polyVec128` & 3-Way Dot-Product Fold -/

theorem nttMulChunkVecs_eq_polyVec128 (lhs rhs : Poly16) (c : Nat) (hc : c < 16) :
    nttMulChunkVecs
      (PolyVec128 lhs ⟨2 * c, by omega⟩) (PolyVec128 lhs ⟨2 * c + 1, by omega⟩)
      (PolyVec128 rhs ⟨2 * c, by omega⟩) (PolyVec128 rhs ⟨2 * c + 1, by omega⟩)
      (zetaTableAt (64 + 4 * c)) (zetaTableAt (64 + 4 * c + 1))
      (zetaTableAt (64 + 4 * c + 2)) (zetaTableAt (64 + 4 * c + 3)) =
    (PolyVec128 (neonPolyNttMul16 lhs rhs) ⟨2 * c, by omega⟩,
     PolyVec128 (neonPolyNttMul16 lhs rhs) ⟨2 * c + 1, by omega⟩) := by
  have hz0 := zetaTableAt_eq_zetasTimesMontgomeryR (k := 64 + 4 * c) (by omega)
  have hz1 := zetaTableAt_eq_zetasTimesMontgomeryR (k := 64 + 4 * c + 1) (by omega)
  have hz2 := zetaTableAt_eq_zetasTimesMontgomeryR (k := 64 + 4 * c + 2) (by omega)
  have hz3 := zetaTableAt_eq_zetasTimesMontgomeryR (k := 64 + 4 * c + 3) (by omega)
  have fv0 : (0 : Fin 4).val = 0 := rfl
  have fv1 : (1 : Fin 4).val = 1 := rfl
  have fv2 : (2 : Fin 4).val = 2 := rfl
  have fv3 : (3 : Fin 4).val = 3 := rfl
  have hget_prod (idx : Nat) (hidx : idx < 256) :
      (neonPolyNttMul16 lhs rhs).getD idx 0#16 =
        let p := idx / 2
        let a0 := lhs.getD (2 * p) 0#16
        let a1 := lhs.getD (2 * p + 1) 0#16
        let b0 := rhs.getD (2 * p) 0#16
        let b1 := rhs.getD (2 * p + 1) 0#16
        let baseZ := zetasTimesMontgomeryR.getD (64 + p / 2) 0#16
        let z := if p % 2 == 0 then baseZ else -baseZ
        if idx % 2 == 0 then
          let a1b1 := neonMontgomeryMul16 a1 b1
          let prod32 : BitVec 32 :=
            a1b1.signExtend 32 * z.signExtend 32 + a0.signExtend 32 * b0.signExtend 32
          neonMontgomeryReduce16 (prod32.truncate 16) ((prod32 >>> 16).truncate 16)
        else
          let prod32 : BitVec 32 :=
            a0.signExtend 32 * b1.signExtend 32 + a1.signExtend 32 * b0.signExtend 32
          neonMontgomeryReduce16 (prod32.truncate 16) ((prod32 >>> 16).truncate 16) := by
    unfold neonPolyNttMul16
    simp [Array.getD, hidx]
  dsimp only [nttMulChunkVecs]
  rcases lane16_unshufflePair_fst _ _ with ⟨hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7⟩
  rcases lane16_unshufflePair_snd _ _ with ⟨hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩
  apply Prod.ext
  · apply ext_lane16; intro j
    rw [lane16_polyVec128]
    induction j using fin8_cases
    · change _ = (neonPolyNttMul16 lhs rhs).getD (8 * (2 * c) + 0) 0#16
      rw [hf0, hget_prod (8 * (2 * c) + 0) (by omega)]
      simp only [lane16_simdSub8h, lane16_simdSshr8h, lane16_simdSqdmulh8h, lane16_simdMul8h,
        lane16_dup8x16, trn1_0, trn2_0]
      simp only [smlal_lo, smull_lo, fv0, lane16_simdIns16, lane16_zext32_128_zero,
        lane16_simdSub8h, lane16_simdSshr8h, lane16_simdSqdmulh8h, lane16_simdMul8h, lane16_dup8x16,
        lane16_simdTrn1_8h, lane16_simdTrn2_8h, lane16_polyVec128, hz0,
        Nat.reduceEqDiff, Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd,
        beq_self_eq_true, ↓reduceIte, Nat.add_zero]
      have hd : (8 * (2 * c)) / 2 = 8 * c := by omega
      have hm : (8 * (2 * c)) % 2 = 0 := by omega
      have hp2 : (8 * c) / 2 = 4 * c := by omega
      have hpm : (8 * c) % 2 = 0 := by omega
      simp only [hd, hm, hp2, hpm, beq_self_eq_true, ↓reduceIte,
        show 2 * (8 * c) = 8 * (2 * c) by omega]
      dsimp only [neonMontgomeryMul16, neonMontgomeryReduce16]
      rw [BitVec.mul_comm ((rhs.getD (8 * (2 * c)) 0#16).signExtend 32) _]
    · change _ = (neonPolyNttMul16 lhs rhs).getD (8 * (2 * c) + 1) 0#16
      rw [hf1, hget_prod (8 * (2 * c) + 1) (by omega)]
      simp only [lane16_simdSub8h, lane16_simdSshr8h, lane16_simdSqdmulh8h, lane16_simdMul8h,
        lane16_dup8x16, trn1_0, trn2_0]
      simp only [smlal_lo, smull_lo, fv0,
        lane16_simdTrn1_8h, lane16_simdTrn2_8h, lane16_polyVec128,
        Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd,
        beq_self_eq_true, ↓reduceIte, Nat.add_zero]
      have hd : (8 * (2 * c) + 1) / 2 = 8 * c := by omega
      have hm : (8 * (2 * c) + 1) % 2 = 1 := by omega
      simp only [hd, hm, show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
        show 2 * (8 * c) = 8 * (2 * c) by omega]
      dsimp only [neonMontgomeryReduce16]
      have hc1 : (rhs.getD (8 * (2 * c)) 0#16).signExtend 32 * (lhs.getD (8 * (2 * c) + 1) 0#16).signExtend 32 +
          (rhs.getD (8 * (2 * c) + 1) 0#16).signExtend 32 * (lhs.getD (8 * (2 * c)) 0#16).signExtend 32 =
          (lhs.getD (8 * (2 * c)) 0#16).signExtend 32 * (rhs.getD (8 * (2 * c) + 1) 0#16).signExtend 32 +
          (lhs.getD (8 * (2 * c) + 1) 0#16).signExtend 32 * (rhs.getD (8 * (2 * c)) 0#16).signExtend 32 := by
        rw [BitVec.mul_comm ((rhs.getD (8 * (2 * c)) 0#16).signExtend 32) _,
            BitVec.mul_comm ((rhs.getD (8 * (2 * c) + 1) 0#16).signExtend 32) _, BitVec.add_comm]
      rw [hc1]
    · change _ = (neonPolyNttMul16 lhs rhs).getD (8 * (2 * c) + 2) 0#16
      rw [hf2, hget_prod (8 * (2 * c) + 2) (by omega)]
      simp only [lane16_simdSub8h, lane16_simdSshr8h, lane16_simdSqdmulh8h, lane16_simdMul8h,
        lane16_dup8x16, trn1_4, trn2_4]
      simp only [smlal_lo, smull_lo, fv2, lane16_simdIns16,
        lane16_simdSub8h, lane16_simdSshr8h, lane16_simdSqdmulh8h, lane16_simdMul8h, lane16_dup8x16,
        lane16_simdTrn1_8h, lane16_simdTrn2_8h, lane16_polyVec128, hz0,
        Nat.reduceEqDiff, Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd,
        beq_self_eq_true, ↓reduceIte]
      have hd : (8 * (2 * c) + 2) / 2 = 8 * c + 1 := by omega
      have hm : (8 * (2 * c) + 2) % 2 = 0 := by omega
      have hp2 : (8 * c + 1) / 2 = 4 * c := by omega
      have hpm : (8 * c + 1) % 2 = 1 := by omega
      simp only [hd, hm, hp2, hpm, beq_self_eq_true, show (1 == 0) = false from rfl,
        Bool.false_eq_true, ↓reduceIte,
        show 2 * (8 * c + 1) = 8 * (2 * c) + 2 by omega,
        show 8 * (2 * c) + 2 + 1 = 8 * (2 * c) + 3 by omega]
      dsimp only [neonMontgomeryMul16, neonMontgomeryReduce16]
      rw [BitVec.mul_comm ((rhs.getD (8 * (2 * c) + 2) 0#16).signExtend 32) _]
    · change _ = (neonPolyNttMul16 lhs rhs).getD (8 * (2 * c) + 3) 0#16
      rw [hf3, hget_prod (8 * (2 * c) + 3) (by omega)]
      simp only [lane16_simdSub8h, lane16_simdSshr8h, lane16_simdSqdmulh8h, lane16_simdMul8h,
        lane16_dup8x16, trn1_4, trn2_4]
      simp only [smlal_lo, smull_lo, fv2,
        lane16_simdTrn1_8h, lane16_simdTrn2_8h, lane16_polyVec128,
        Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd,
        beq_self_eq_true, ↓reduceIte]
      have hd : (8 * (2 * c) + 3) / 2 = 8 * c + 1 := by omega
      have hm : (8 * (2 * c) + 3) % 2 = 1 := by omega
      simp only [hd, hm, show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
        show 2 * (8 * c + 1) = 8 * (2 * c) + 2 by omega,
        show 8 * (2 * c) + 2 + 1 = 8 * (2 * c) + 3 by omega]
      dsimp only [neonMontgomeryReduce16]
      have hc1 : (rhs.getD (8 * (2 * c) + 2) 0#16).signExtend 32 * (lhs.getD (8 * (2 * c) + 3) 0#16).signExtend 32 +
          (rhs.getD (8 * (2 * c) + 3) 0#16).signExtend 32 * (lhs.getD (8 * (2 * c) + 2) 0#16).signExtend 32 =
          (lhs.getD (8 * (2 * c) + 2) 0#16).signExtend 32 * (rhs.getD (8 * (2 * c) + 3) 0#16).signExtend 32 +
          (lhs.getD (8 * (2 * c) + 3) 0#16).signExtend 32 * (rhs.getD (8 * (2 * c) + 2) 0#16).signExtend 32 := by
        rw [BitVec.mul_comm ((rhs.getD (8 * (2 * c) + 2) 0#16).signExtend 32) _,
            BitVec.mul_comm ((rhs.getD (8 * (2 * c) + 3) 0#16).signExtend 32) _, BitVec.add_comm]
      rw [hc1]
    · change _ = (neonPolyNttMul16 lhs rhs).getD (8 * (2 * c) + 4) 0#16
      rw [hf4, hget_prod (8 * (2 * c) + 4) (by omega)]
      simp only [lane16_simdSub8h, lane16_simdSshr8h, lane16_simdSqdmulh8h, lane16_simdMul8h,
        lane16_dup8x16, trn1_1, trn2_1]
      simp only [smlal_hi, smull_lo, fv0, lane16_simdIns16, lane16_zext32_128_zero, ext8_0,
        lane16_simdSub8h, lane16_simdSshr8h, lane16_simdSqdmulh8h, lane16_simdMul8h, lane16_dup8x16,
        lane16_simdTrn1_8h, lane16_simdTrn2_8h, lane16_polyVec128, hz1,
        Nat.reduceEqDiff, Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd,
        beq_self_eq_true, ↓reduceIte, Nat.add_zero]
      have hd : (8 * (2 * c) + 4) / 2 = 8 * c + 2 := by omega
      have hm : (8 * (2 * c) + 4) % 2 = 0 := by omega
      have hp2 : 64 + (8 * c + 2) / 2 = 64 + 4 * c + 1 := by omega
      have hpm : (8 * c + 2) % 2 = 0 := by omega
      simp only [hd, hm, hp2, hpm, beq_self_eq_true, ↓reduceIte,
        show 2 * (8 * c + 2) = 8 * (2 * c) + 4 by omega,
        show 8 * (2 * c) + 4 + 1 = 8 * (2 * c) + 5 by omega]
      dsimp only [neonMontgomeryMul16, neonMontgomeryReduce16]
      rw [BitVec.mul_comm ((rhs.getD (8 * (2 * c) + 4) 0#16).signExtend 32) _]
    · change _ = (neonPolyNttMul16 lhs rhs).getD (8 * (2 * c) + 5) 0#16
      rw [hf5, hget_prod (8 * (2 * c) + 5) (by omega)]
      simp only [lane16_simdSub8h, lane16_simdSshr8h, lane16_simdSqdmulh8h, lane16_simdMul8h,
        lane16_dup8x16, trn1_1, trn2_1]
      simp only [smlal_hi, smull_hi, fv0,
        lane16_simdTrn1_8h, lane16_simdTrn2_8h, lane16_polyVec128,
        Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd,
        beq_self_eq_true, ↓reduceIte, Nat.add_zero]
      have hd : (8 * (2 * c) + 5) / 2 = 8 * c + 2 := by omega
      have hm : (8 * (2 * c) + 5) % 2 = 1 := by omega
      simp only [hd, hm, show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
        show 2 * (8 * c + 2) = 8 * (2 * c) + 4 by omega,
        show 8 * (2 * c) + 4 + 1 = 8 * (2 * c) + 5 by omega]
      dsimp only [neonMontgomeryReduce16]
      have hc1 : (rhs.getD (8 * (2 * c) + 4) 0#16).signExtend 32 * (lhs.getD (8 * (2 * c) + 5) 0#16).signExtend 32 +
          (rhs.getD (8 * (2 * c) + 5) 0#16).signExtend 32 * (lhs.getD (8 * (2 * c) + 4) 0#16).signExtend 32 =
          (lhs.getD (8 * (2 * c) + 4) 0#16).signExtend 32 * (rhs.getD (8 * (2 * c) + 5) 0#16).signExtend 32 +
          (lhs.getD (8 * (2 * c) + 5) 0#16).signExtend 32 * (rhs.getD (8 * (2 * c) + 4) 0#16).signExtend 32 := by
        rw [BitVec.mul_comm ((rhs.getD (8 * (2 * c) + 4) 0#16).signExtend 32) _,
            BitVec.mul_comm ((rhs.getD (8 * (2 * c) + 5) 0#16).signExtend 32) _, BitVec.add_comm]
      rw [hc1]
    · change _ = (neonPolyNttMul16 lhs rhs).getD (8 * (2 * c) + 6) 0#16
      rw [hf6, hget_prod (8 * (2 * c) + 6) (by omega)]
      simp only [lane16_simdSub8h, lane16_simdSshr8h, lane16_simdSqdmulh8h, lane16_simdMul8h,
        lane16_dup8x16, trn1_5, trn2_5]
      simp only [smlal_hi, smull_lo, fv2, lane16_simdIns16, ext8_2,
        lane16_simdSub8h, lane16_simdSshr8h, lane16_simdSqdmulh8h, lane16_simdMul8h, lane16_dup8x16,
        lane16_simdTrn1_8h, lane16_simdTrn2_8h, lane16_polyVec128, hz1,
        Nat.reduceEqDiff, Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd,
        beq_self_eq_true, ↓reduceIte]
      have hd : (8 * (2 * c) + 6) / 2 = 8 * c + 3 := by omega
      have hm : (8 * (2 * c) + 6) % 2 = 0 := by omega
      have hp2 : 64 + (8 * c + 3) / 2 = 64 + 4 * c + 1 := by omega
      have hpm : (8 * c + 3) % 2 = 1 := by omega
      simp only [hd, hm, hp2, hpm, beq_self_eq_true, show (1 == 0) = false from rfl,
        Bool.false_eq_true, ↓reduceIte,
        show 2 * (8 * c + 3) = 8 * (2 * c) + 6 by omega,
        show 8 * (2 * c) + 6 + 1 = 8 * (2 * c) + 7 by omega]
      dsimp only [neonMontgomeryMul16, neonMontgomeryReduce16]
      rw [BitVec.mul_comm ((rhs.getD (8 * (2 * c) + 6) 0#16).signExtend 32) _]
    · change _ = (neonPolyNttMul16 lhs rhs).getD (8 * (2 * c) + 7) 0#16
      rw [hf7, hget_prod (8 * (2 * c) + 7) (by omega)]
      simp only [lane16_simdSub8h, lane16_simdSshr8h, lane16_simdSqdmulh8h, lane16_simdMul8h,
        lane16_dup8x16, trn1_5, trn2_5]
      simp only [smlal_hi, smull_hi, fv2,
        lane16_simdTrn1_8h, lane16_simdTrn2_8h, lane16_polyVec128,
        Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd,
        beq_self_eq_true, ↓reduceIte]
      have hd : (8 * (2 * c) + 7) / 2 = 8 * c + 3 := by omega
      have hm : (8 * (2 * c) + 7) % 2 = 1 := by omega
      simp only [hd, hm, show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
        show 2 * (8 * c + 3) = 8 * (2 * c) + 6 by omega,
        show 8 * (2 * c) + 6 + 1 = 8 * (2 * c) + 7 by omega]
      dsimp only [neonMontgomeryReduce16]
      have hc1 : (rhs.getD (8 * (2 * c) + 6) 0#16).signExtend 32 * (lhs.getD (8 * (2 * c) + 7) 0#16).signExtend 32 +
          (rhs.getD (8 * (2 * c) + 7) 0#16).signExtend 32 * (lhs.getD (8 * (2 * c) + 6) 0#16).signExtend 32 =
          (lhs.getD (8 * (2 * c) + 6) 0#16).signExtend 32 * (rhs.getD (8 * (2 * c) + 7) 0#16).signExtend 32 +
          (lhs.getD (8 * (2 * c) + 7) 0#16).signExtend 32 * (rhs.getD (8 * (2 * c) + 6) 0#16).signExtend 32 := by
        rw [BitVec.mul_comm ((rhs.getD (8 * (2 * c) + 6) 0#16).signExtend 32) _,
            BitVec.mul_comm ((rhs.getD (8 * (2 * c) + 7) 0#16).signExtend 32) _, BitVec.add_comm]
      rw [hc1]
  · apply ext_lane16; intro j
    rw [lane16_polyVec128]
    induction j using fin8_cases
    · change _ = (neonPolyNttMul16 lhs rhs).getD (8 * (2 * c + 1) + 0) 0#16
      rw [hs0, hget_prod (8 * (2 * c + 1) + 0) (by omega)]
      simp only [lane16_simdSub8h, lane16_simdSshr8h, lane16_simdSqdmulh8h, lane16_simdMul8h,
        lane16_dup8x16, trn1_2, trn2_2]
      simp only [smlal_lo, smull_lo, fv1, lane16_simdIns16,
        lane16_simdSub8h, lane16_simdSshr8h, lane16_simdSqdmulh8h, lane16_simdMul8h, lane16_dup8x16,
        lane16_simdTrn1_8h, lane16_simdTrn2_8h, lane16_polyVec128, hz2,
        Nat.reduceEqDiff, Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd,
        show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      have hd : (8 * (2 * c + 1)) / 2 = 8 * c + 4 := by omega
      have hm : (8 * (2 * c + 1)) % 2 = 0 := by omega
      have hp2 : 64 + (8 * c + 4) / 2 = 64 + 4 * c + 2 := by omega
      have hpm : (8 * c + 4) % 2 = 0 := by omega
      simp only [hd, hm, hp2, hpm, beq_self_eq_true, ↓reduceIte,
        show 2 * (8 * c + 4) = 8 * (2 * c + 1) by omega]
      dsimp only [neonMontgomeryMul16, neonMontgomeryReduce16]
      rw [BitVec.mul_comm ((rhs.getD (8 * (2 * c + 1)) 0#16).signExtend 32) _]
    · change _ = (neonPolyNttMul16 lhs rhs).getD (8 * (2 * c + 1) + 1) 0#16
      rw [hs1, hget_prod (8 * (2 * c + 1) + 1) (by omega)]
      simp only [lane16_simdSub8h, lane16_simdSshr8h, lane16_simdSqdmulh8h, lane16_simdMul8h,
        lane16_dup8x16, trn1_2, trn2_2]
      simp only [smlal_lo, smull_lo, fv1,
        lane16_simdTrn1_8h, lane16_simdTrn2_8h, lane16_polyVec128,
        Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd,
        show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      have hd : (8 * (2 * c + 1) + 1) / 2 = 8 * c + 4 := by omega
      have hm : (8 * (2 * c + 1) + 1) % 2 = 1 := by omega
      simp only [hd, hm, show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
        show 2 * (8 * c + 4) = 8 * (2 * c + 1) by omega]
      dsimp only [neonMontgomeryReduce16]
      have hc1 : (rhs.getD (8 * (2 * c + 1)) 0#16).signExtend 32 * (lhs.getD (8 * (2 * c + 1) + 1) 0#16).signExtend 32 +
          (rhs.getD (8 * (2 * c + 1) + 1) 0#16).signExtend 32 * (lhs.getD (8 * (2 * c + 1)) 0#16).signExtend 32 =
          (lhs.getD (8 * (2 * c + 1)) 0#16).signExtend 32 * (rhs.getD (8 * (2 * c + 1) + 1) 0#16).signExtend 32 +
          (lhs.getD (8 * (2 * c + 1) + 1) 0#16).signExtend 32 * (rhs.getD (8 * (2 * c + 1)) 0#16).signExtend 32 := by
        rw [BitVec.mul_comm ((rhs.getD (8 * (2 * c + 1)) 0#16).signExtend 32) _,
            BitVec.mul_comm ((rhs.getD (8 * (2 * c + 1) + 1) 0#16).signExtend 32) _, BitVec.add_comm]
      rw [hc1]
    · change _ = (neonPolyNttMul16 lhs rhs).getD (8 * (2 * c + 1) + 2) 0#16
      rw [hs2, hget_prod (8 * (2 * c + 1) + 2) (by omega)]
      simp only [lane16_simdSub8h, lane16_simdSshr8h, lane16_simdSqdmulh8h, lane16_simdMul8h,
        lane16_dup8x16, trn1_6, trn2_6]
      simp only [smlal_lo, smull_lo, fv3, lane16_simdIns16,
        lane16_simdSub8h, lane16_simdSshr8h, lane16_simdSqdmulh8h, lane16_simdMul8h, lane16_dup8x16,
        lane16_simdTrn1_8h, lane16_simdTrn2_8h, lane16_polyVec128, hz2,
        Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd,
        show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      have hd : (8 * (2 * c + 1) + 2) / 2 = 8 * c + 5 := by omega
      have hm : (8 * (2 * c + 1) + 2) % 2 = 0 := by omega
      have hp2 : 64 + (8 * c + 5) / 2 = 64 + 4 * c + 2 := by omega
      have hpm : (8 * c + 5) % 2 = 1 := by omega
      simp only [hd, hm, hp2, hpm, beq_self_eq_true, show (1 == 0) = false from rfl,
        Bool.false_eq_true, ↓reduceIte,
        show 2 * (8 * c + 5) = 8 * (2 * c + 1) + 2 by omega,
        show 8 * (2 * c + 1) + 2 + 1 = 8 * (2 * c + 1) + 3 by omega]
      dsimp only [neonMontgomeryMul16, neonMontgomeryReduce16]
      rw [BitVec.mul_comm ((rhs.getD (8 * (2 * c + 1) + 2) 0#16).signExtend 32) _]
    · change _ = (neonPolyNttMul16 lhs rhs).getD (8 * (2 * c + 1) + 3) 0#16
      rw [hs3, hget_prod (8 * (2 * c + 1) + 3) (by omega)]
      simp only [lane16_simdSub8h, lane16_simdSshr8h, lane16_simdSqdmulh8h, lane16_simdMul8h,
        lane16_dup8x16, trn1_6, trn2_6]
      simp only [smlal_lo, smull_lo, fv3,
        lane16_simdTrn1_8h, lane16_simdTrn2_8h, lane16_polyVec128,
        Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd,
        show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      have hd : (8 * (2 * c + 1) + 3) / 2 = 8 * c + 5 := by omega
      have hm : (8 * (2 * c + 1) + 3) % 2 = 1 := by omega
      simp only [hd, hm, show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
        show 2 * (8 * c + 5) = 8 * (2 * c + 1) + 2 by omega,
        show 8 * (2 * c + 1) + 2 + 1 = 8 * (2 * c + 1) + 3 by omega]
      dsimp only [neonMontgomeryReduce16]
      have hc1 : (rhs.getD (8 * (2 * c + 1) + 2) 0#16).signExtend 32 * (lhs.getD (8 * (2 * c + 1) + 3) 0#16).signExtend 32 +
          (rhs.getD (8 * (2 * c + 1) + 3) 0#16).signExtend 32 * (lhs.getD (8 * (2 * c + 1) + 2) 0#16).signExtend 32 =
          (lhs.getD (8 * (2 * c + 1) + 2) 0#16).signExtend 32 * (rhs.getD (8 * (2 * c + 1) + 3) 0#16).signExtend 32 +
          (lhs.getD (8 * (2 * c + 1) + 3) 0#16).signExtend 32 * (rhs.getD (8 * (2 * c + 1) + 2) 0#16).signExtend 32 := by
        rw [BitVec.mul_comm ((rhs.getD (8 * (2 * c + 1) + 2) 0#16).signExtend 32) _,
            BitVec.mul_comm ((rhs.getD (8 * (2 * c + 1) + 3) 0#16).signExtend 32) _, BitVec.add_comm]
      rw [hc1]
    · change _ = (neonPolyNttMul16 lhs rhs).getD (8 * (2 * c + 1) + 4) 0#16
      rw [hs4, hget_prod (8 * (2 * c + 1) + 4) (by omega)]
      simp only [lane16_simdSub8h, lane16_simdSshr8h, lane16_simdSqdmulh8h, lane16_simdMul8h,
        lane16_dup8x16, trn1_3, trn2_3]
      simp only [smlal_hi, smull_lo, fv1, lane16_simdIns16, ext8_1,
        lane16_simdSub8h, lane16_simdSshr8h, lane16_simdSqdmulh8h, lane16_simdMul8h, lane16_dup8x16,
        lane16_simdTrn1_8h, lane16_simdTrn2_8h, lane16_polyVec128, hz3,
        Nat.reduceEqDiff, Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd,
        show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      have hd : (8 * (2 * c + 1) + 4) / 2 = 8 * c + 6 := by omega
      have hm : (8 * (2 * c + 1) + 4) % 2 = 0 := by omega
      have hp2 : 64 + (8 * c + 6) / 2 = 64 + 4 * c + 3 := by omega
      have hpm : (8 * c + 6) % 2 = 0 := by omega
      simp only [hd, hm, hp2, hpm, beq_self_eq_true, ↓reduceIte,
        show 2 * (8 * c + 6) = 8 * (2 * c + 1) + 4 by omega,
        show 8 * (2 * c + 1) + 4 + 1 = 8 * (2 * c + 1) + 5 by omega]
      dsimp only [neonMontgomeryMul16, neonMontgomeryReduce16]
      rw [BitVec.mul_comm ((rhs.getD (8 * (2 * c + 1) + 4) 0#16).signExtend 32) _]
    · change _ = (neonPolyNttMul16 lhs rhs).getD (8 * (2 * c + 1) + 5) 0#16
      rw [hs5, hget_prod (8 * (2 * c + 1) + 5) (by omega)]
      simp only [lane16_simdSub8h, lane16_simdSshr8h, lane16_simdSqdmulh8h, lane16_simdMul8h,
        lane16_dup8x16, trn1_3, trn2_3]
      simp only [smlal_hi, smull_hi, fv1,
        lane16_simdTrn1_8h, lane16_simdTrn2_8h, lane16_polyVec128,
        Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd,
        show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      have hd : (8 * (2 * c + 1) + 5) / 2 = 8 * c + 6 := by omega
      have hm : (8 * (2 * c + 1) + 5) % 2 = 1 := by omega
      simp only [hd, hm, show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
        show 2 * (8 * c + 6) = 8 * (2 * c + 1) + 4 by omega,
        show 8 * (2 * c + 1) + 4 + 1 = 8 * (2 * c + 1) + 5 by omega]
      dsimp only [neonMontgomeryReduce16]
      have hc1 : (rhs.getD (8 * (2 * c + 1) + 4) 0#16).signExtend 32 * (lhs.getD (8 * (2 * c + 1) + 5) 0#16).signExtend 32 +
          (rhs.getD (8 * (2 * c + 1) + 5) 0#16).signExtend 32 * (lhs.getD (8 * (2 * c + 1) + 4) 0#16).signExtend 32 =
          (lhs.getD (8 * (2 * c + 1) + 4) 0#16).signExtend 32 * (rhs.getD (8 * (2 * c + 1) + 5) 0#16).signExtend 32 +
          (lhs.getD (8 * (2 * c + 1) + 5) 0#16).signExtend 32 * (rhs.getD (8 * (2 * c + 1) + 4) 0#16).signExtend 32 := by
        rw [BitVec.mul_comm ((rhs.getD (8 * (2 * c + 1) + 4) 0#16).signExtend 32) _,
            BitVec.mul_comm ((rhs.getD (8 * (2 * c + 1) + 5) 0#16).signExtend 32) _, BitVec.add_comm]
      rw [hc1]
    · change _ = (neonPolyNttMul16 lhs rhs).getD (8 * (2 * c + 1) + 6) 0#16
      rw [hs6, hget_prod (8 * (2 * c + 1) + 6) (by omega)]
      simp only [lane16_simdSub8h, lane16_simdSshr8h, lane16_simdSqdmulh8h, lane16_simdMul8h,
        lane16_dup8x16, trn1_7, trn2_7]
      simp only [smlal_hi, smull_lo, fv3, lane16_simdIns16, ext8_3,
        lane16_simdSub8h, lane16_simdSshr8h, lane16_simdSqdmulh8h, lane16_simdMul8h, lane16_dup8x16,
        lane16_simdTrn1_8h, lane16_simdTrn2_8h, lane16_polyVec128, hz3,
        Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd,
        show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      have hd : (8 * (2 * c + 1) + 6) / 2 = 8 * c + 7 := by omega
      have hm : (8 * (2 * c + 1) + 6) % 2 = 0 := by omega
      have hp2 : 64 + (8 * c + 7) / 2 = 64 + 4 * c + 3 := by omega
      have hpm : (8 * c + 7) % 2 = 1 := by omega
      simp only [hd, hm, hp2, hpm, beq_self_eq_true, show (1 == 0) = false from rfl,
        Bool.false_eq_true, ↓reduceIte,
        show 2 * (8 * c + 7) = 8 * (2 * c + 1) + 6 by omega,
        show 8 * (2 * c + 1) + 6 + 1 = 8 * (2 * c + 1) + 7 by omega]
      dsimp only [neonMontgomeryMul16, neonMontgomeryReduce16]
      rw [BitVec.mul_comm ((rhs.getD (8 * (2 * c + 1) + 6) 0#16).signExtend 32) _]
    · change _ = (neonPolyNttMul16 lhs rhs).getD (8 * (2 * c + 1) + 7) 0#16
      rw [hs7, hget_prod (8 * (2 * c + 1) + 7) (by omega)]
      simp only [lane16_simdSub8h, lane16_simdSshr8h, lane16_simdSqdmulh8h, lane16_simdMul8h,
        lane16_dup8x16, trn1_7, trn2_7]
      simp only [smlal_hi, smull_hi, fv3,
        lane16_simdTrn1_8h, lane16_simdTrn2_8h, lane16_polyVec128,
        Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd,
        show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      have hd : (8 * (2 * c + 1) + 7) / 2 = 8 * c + 7 := by omega
      have hm : (8 * (2 * c + 1) + 7) % 2 = 1 := by omega
      simp only [hd, hm, show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
        show 2 * (8 * c + 7) = 8 * (2 * c + 1) + 6 by omega,
        show 8 * (2 * c + 1) + 6 + 1 = 8 * (2 * c + 1) + 7 by omega]
      dsimp only [neonMontgomeryReduce16]
      have hc1 : (rhs.getD (8 * (2 * c + 1) + 6) 0#16).signExtend 32 * (lhs.getD (8 * (2 * c + 1) + 7) 0#16).signExtend 32 +
          (rhs.getD (8 * (2 * c + 1) + 7) 0#16).signExtend 32 * (lhs.getD (8 * (2 * c + 1) + 6) 0#16).signExtend 32 =
          (lhs.getD (8 * (2 * c + 1) + 6) 0#16).signExtend 32 * (rhs.getD (8 * (2 * c + 1) + 7) 0#16).signExtend 32 +
          (lhs.getD (8 * (2 * c + 1) + 7) 0#16).signExtend 32 * (rhs.getD (8 * (2 * c + 1) + 6) 0#16).signExtend 32 := by
        rw [BitVec.mul_comm ((rhs.getD (8 * (2 * c + 1) + 6) 0#16).signExtend 32) _,
            BitVec.mul_comm ((rhs.getD (8 * (2 * c + 1) + 7) 0#16).signExtend 32) _, BitVec.add_comm]
      rw [hc1]

theorem dotFold3_eq_polyVec128 (tHat rHat : Array Poly16) (vIdx : Fin 32) :
    let prod0 := neonPolyNttMul16 (tHat.getD 0 #[]) (rHat.getD 0 #[])
    let prod1 := neonPolyNttMul16 (tHat.getD 1 #[]) (rHat.getD 1 #[])
    let prod2 := neonPolyNttMul16 (tHat.getD 2 #[]) (rHat.getD 2 #[])
    let dot : Poly16 := (List.range 3).foldl
      (fun acc j =>
        let prod := neonPolyNttMul16 (tHat.getD j #[]) (rHat.getD j #[])
        Array.ofFn (n := 256) fun ⟨i, _⟩ => acc.getD i 0#16 + prod.getD i 0#16)
      (Array.replicate 256 0#16)
    simdAdd8h (PolyVec128 prod2 vIdx)
      (simdAdd8h (PolyVec128 prod1 vIdx)
        (simdAdd8h (PolyVec128 prod0 vIdx) 0#128)) =
    PolyVec128 dot vIdx := by
  dsimp only
  have hr3 : List.range 3 = [0, 1, 2] := rfl
  rw [hr3]
  dsimp only [List.foldl_cons, List.foldl_nil]
  apply ext_lane16; intro lane
  have hzero : lane16 0#128 lane = 0#16 := by
    induction lane using fin8_cases <;> rfl
  have hofFn (f : Fin 256 → BitVec 16) (i : Nat) (hi : i < 256) :
      (Array.ofFn f).getD i 0#16 = f ⟨i, hi⟩ := by
    simp [Array.getD, hi]
  have hrep (i : Nat) (hi : i < 256) :
      (Array.replicate 256 0#16).getD i 0#16 = 0#16 := by
    simp [Array.getD, hi]
  simp only [lane16_simdAdd8h, lane16_polyVec128, hzero, hofFn, hrep,
    show 8 * vIdx.val + lane.val < 256 by omega]
  rw [BitVec.add_comm _ 0#16,
      BitVec.add_comm ((neonPolyNttMul16 (tHat.getD 1 #[]) (rHat.getD 1 #[])).getD _ 0#16) _,
      BitVec.add_comm ((neonPolyNttMul16 (tHat.getD 2 #[]) (rHat.getD 2 #[])).getD _ 0#16) _]

end LibsignalBinary.Proofs.Crypto.MlKem.Encaps2NttMulPure
