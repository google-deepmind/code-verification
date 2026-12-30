/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.SimdEvalAux
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdPerm
import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SimdBridges

/-!
# Wave-4 ProofLib V5 NEON SIMD Bridges for ML-KEM / Kyber (`MlKemV5SimdBridgesWave4`)

Covers the 72 remaining NEON `Op.isaRaw` IDs across all 6 full ML-KEM / Kyber functions
(`Encaps1`, `GenKp`, `Decaps768`, `KyberKg`, `KyberEnc`, `KyberDec`) not yet in
`MlKemV5SimdBridges` or `MlKemV5SimdBridgesExt`:
1. Keccak `SHL.2D` (23 IDs; parametric over all `sh < 64` at `0x680a + sh * 32`).
2. Keccak `USRA.2D` (24 IDs `0x7822..0x7fc2`, `q=1, op=1, opc=0b00010`; parametric over all
   `k < 64` at `0x7802 + k * 32` with right-shift `64 - k`, plus combined Keccak 64-bit
   rotate-left lemmas `simdUsra2d (simdShl2d v r) v (64 - r) = rotl64_2d v r` and
   `simdUsra2d (simdAdd2d v v) v 63 = rotl64_2d v 1`).
3. `USHLL.8H #0` / `UXTL.8H` (`0x5114`, 1 ID).
4. CBD2 `LD4.16B` deinterleave (`0x0b48..0x0b4b`, 4 IDs; parametric over `sIdx : Fin 4`).
5. `SimdThreeSame` `q = 0` 64-bit ops (`0x0203` `AND.8B`, `0x0243` `ORR.8B`, `0x0288` `USHL.8B`,
   `0x02a8` `USHL.4H`, `0x02c8` `USHL.2S`, 5 IDs).
6. `SimdInsDup` ops (`0x1020`, `0x1027`, `0x1413`, `0x1423`, `0x1433`, `0x1453`, `0x14d3`,
   `0x1626`, `0x1634`, `0x16a6`, `0x16c4`, `0x16e2`, `0x16e6`, `0x1788`, `0x17cc`, 15 IDs).

Exports `evalMlKemRawWave4` and `evalMlKemRawWave4_eq_arm64RawSimdEval` matching
`MlKemV5BufSim.evalMlKemRawExt`, plus Tier-1 `@[buf_isa_raw]` steppers.
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SimdBridgesWave4

public section

open Arm64 ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  lane8 lane16 lane32 lane64 pack16x8 pack8x16 pack4x32 pack2x64 dup4hLow
  ext_lane16 ext_lane32 lane16_pack8x16 lane32_pack4x32 lane64_pack2x64
  lane16_dup4hLow_lt4 lane16_dup4hLow_ge4
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (simdUshlElem16)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  simdIns8 simdIns16 simdIns32 simdIns64 simdUshll8h0 simdUshl4h
  lane16_simdUshll8h0 lane16_simdUshl4h
)
open LibsignalBinary.Proofs.Crypto.MlKem.SimdEval (
  simdAdd2d simdShl2d simdUsra2d lane64_simdAdd2d lane64_simdShl2d lane64_simdUsra2d
  shl_add_ushr_eq_rotateLeft add_self_add_ushr63_eq_rotateLeft1 mapSimdLanes_shl_2d
)
open LibsignalBinary.Proofs.Crypto.MlKem.SimdEvalAux (
  ext_lane64 getLsbD_0xffff_128 getLsbD_0xffffffff_128 getLsbD_0xffffffffffffffff_128
  zipSimdLanes_true_64 lane64_lo_mask lane64_hi_mask or_lo_hi_eq_pack2x64
  zeroExtend128_add_mask64 uint64_ushr_eq
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdPerm (lane8_pack16x8)
open LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SimdBridges (buf_step_mlkem_simd1)

/-! ## 1. Pure Computable Helpers & Keccak 2D Rotation Algebra -/

/-- Rotate each 64-bit lane of a 128-bit vector left by `r` bits (`Keccak` ρ step). -/
@[expose] def rotl64_2d (vn : BitVec 128) (r : Nat) : BitVec 128 :=
  pack2x64 fun i => (lane64 vn i).rotateLeft r

@[simp] theorem lane64_rotl64_2d (vn : BitVec 128) (r : Nat) (i : Fin 2) :
    lane64 (rotl64_2d vn r) i = (lane64 vn i).rotateLeft r := by
  simp [rotl64_2d]

/-- Combined Keccak 64-bit lane rotation: `SHL.2D v, #r` followed by `USRA.2D vd, v, #(64 - r)`. -/
theorem simdUsra2d_simdShl2d_eq_rotl64_2d (v : BitVec 128) {r : Nat} (hr0 : 0 < r) (hr64 : r < 64) :
    simdUsra2d (simdShl2d v r) v (64 - r) = rotl64_2d v r := by
  apply ext_lane64 <;>
    (rw [lane64_simdUsra2d, lane64_simdShl2d, lane64_rotl64_2d];
     exact shl_add_ushr_eq_rotateLeft _ hr0 hr64)

/-- Combined Keccak 1-bit lane rotation: `ADD.2D v, v` followed by `USRA.2D vd, v, #63`. -/
theorem simdUsra2d_simdAdd2d_self_eq_rotl64_2d_1 (v : BitVec 128) :
    simdUsra2d (simdAdd2d v v) v 63 = rotl64_2d v 1 := by
  apply ext_lane64 <;>
    (rw [lane64_simdUsra2d, lane64_simdAdd2d, lane64_rotl64_2d];
     exact add_self_add_ushr63_eq_rotateLeft1 _)

/-- Pure `pack16x8` form of `LD4.16B` deinterleave for register `sIdx ∈ {0, 1, 2, 3}`. -/
@[expose] def simdDeinterleave4_16b (sIdx : Fin 4) (c0 c1 c2 c3 : BitVec 128) : BitVec 128 :=
  pack16x8 fun e =>
    let chunk :=
      if e.val < 4 then c0
      else if e.val < 8 then c1
      else if e.val < 12 then c2
      else c3
    lane8 chunk ⟨4 * (e.val % 4) + sIdx.val, by omega⟩

@[simp] theorem lane8_simdDeinterleave4_16b (sIdx : Fin 4) (c0 c1 c2 c3 : BitVec 128) (e : Fin 16) :
    lane8 (simdDeinterleave4_16b sIdx c0 c1 c2 c3) e =
      lane8 (if e.val < 4 then c0 else if e.val < 8 then c1 else if e.val < 12 then c2 else c3)
        ⟨4 * (e.val % 4) + sIdx.val, by omega⟩ := by
  simp [simdDeinterleave4_16b, lane8_pack16x8]

/-- Single-lane unsigned variable shift (`USHL`) on 8-bit lanes. -/
@[expose] def simdUshlElem8 (x sh : BitVec 8) : BitVec 8 :=
  let s := sh.toInt
  if s ≥ 0 then x <<< s.toNat else x >>> (-s).toNat

/-- `USHL.8B` (`q = false, u = true, size = 0, opc = 8`): shifts low 8 bytes, zeros upper 64 bits. -/
@[expose] def simdUshl8b (vn vm : BitVec 128) : BitVec 128 :=
  pack16x8 fun i => if i.val < 8 then simdUshlElem8 (lane8 vn i) (lane8 vm i) else 0#8

@[simp] theorem lane8_simdUshl8b (vn vm : BitVec 128) (i : Fin 16) :
    lane8 (simdUshl8b vn vm) i =
      if i.val < 8 then simdUshlElem8 (lane8 vn i) (lane8 vm i) else 0#8 := by
  simp [simdUshl8b, lane8_pack16x8]

/-- Single-lane unsigned variable shift (`USHL`) on 32-bit lanes (signed shift amount in low byte). -/
@[expose] def simdUshlElem32 (x sh : BitVec 32) : BitVec 32 :=
  let s := (sh.truncate 8).toInt
  if s ≥ 0 then x <<< s.toNat else x >>> (-s).toNat

/-- `USHL.2S` (`q = false, u = true, size = 2, opc = 8`): shifts low 2 words, zeros upper 64 bits. -/
@[expose] def simdUshl2s (vn vm : BitVec 128) : BitVec 128 :=
  pack4x32 fun i => if i.val < 2 then simdUshlElem32 (lane32 vn i) (lane32 vm i) else 0#32

@[simp] theorem lane32_simdUshl2s (vn vm : BitVec 128) (i : Fin 4) :
    lane32 (simdUshl2s vn vm) i =
      if i.val < 2 then simdUshlElem32 (lane32 vn i) (lane32 vm i) else 0#32 := by
  simp [simdUshl2s, lane32_pack4x32]

/-! ## 2. Private Lane & Bitwise Proof Helpers -/

private theorem some_v128_eq {u v : BitVec 128} (h : u = v) :
    (some [Val.v128 u] : Option (List Val)) = some [Val.v128 v] :=
  congrArg (fun x => some [Val.v128 x]) h

private theorem some_w64_eq {u v : BitVec 64} (h : u = v) :
    (some [Val.int .w64 u] : Option (List Val)) = some [Val.int .w64 v] :=
  congrArg (fun x => some [Val.int .w64 x]) h

private theorem ext_lane64_forall {u v : BitVec 128} (h : ∀ i : Fin 2, lane64 u i = lane64 v i) :
    u = v :=
  ext_lane64 (h 0) (h 1)

private theorem ext_lane8 {u v : BitVec 128} (h : ∀ i : Fin 16, lane8 u i = lane8 v i) : u = v := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  have hi := congrArg (fun x => x.getLsbD (k % 8)) (h ⟨k / 8, by omega⟩)
  simpa [lane8, BitVec.getLsbD_extractLsb', show k % 8 < 8 by omega,
    show 8 * (k / 8) + k % 8 = k by omega] using hi

private theorem mask8_getLsbD (k : Nat) :
    (0xff#128).getLsbD k = decide (k < 8) := by
  by_cases hk : k < 128
  · exact (by decide : ∀ j : Fin 128, (0xff#128).getLsbD j.val = decide (j.val < 8)) ⟨k, hk⟩
  · simp [BitVec.getLsbD_of_ge _ _ (show 128 ≤ k by omega), show ¬ (k < 8) by omega]

private theorem mask8_64_getLsbD (k : Nat) :
    (0xff#64).getLsbD k = decide (k < 8) := by
  by_cases hk : k < 64
  · exact (by decide : ∀ j : Fin 64, (0xff#64).getLsbD j.val = decide (j.val < 8)) ⟨k, hk⟩
  · simp [BitVec.getLsbD_of_ge _ _ (show 64 ≤ k by omega), show ¬ (k < 8) by omega]

private theorem append_immh_immb_toNat (a b : Nat) (ha : a < 16) (hb : b < 8) :
    (BitVec.ofNat 4 a ++ BitVec.ofNat 3 b).toNat = a * 8 + b := by
  have h : ∀ (x : Fin 16) (y : Fin 8),
      (BitVec.ofNat 4 x.val ++ BitVec.ofNat 3 y.val).toNat = x.val * 8 + y.val := by decide
  exact h ⟨a, ha⟩ ⟨b, hb⟩

private theorem forIn_range_or_eq_foldl (n : Nat) (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8)
    (g : Nat → BitVec 128) :
    (Id.run do
      let mut acc : BitVec 128 := 0#128
      for i in [0:n] do
        acc := acc ||| g i
      return acc) =
    (List.range n).foldl (fun acc i => acc ||| g i) 0#128 := by
  rcases hn with rfl | rfl | rfl | rfl <;>
    (simp only [Std.Legacy.Range.forIn_eq_forIn_range']; rfl)

private theorem getLsbD_getSimdLane (v : BitVec 128) (esize idx k : Nat)
    (he : esize = 8 ∨ esize = 16 ∨ esize = 32 ∨ esize = 64) :
    (getSimdLane v esize idx).getLsbD k = (decide (k < esize) && v.getLsbD (idx * esize + k)) := by
  unfold getSimdLane
  rcases he with rfl | rfl | rfl | rfl
  · simp only [show ((1#128 <<< 8) - 1#128 : BitVec 128) = 0xff#128 by decide,
      BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, mask8_getLsbD k]
    by_cases h8 : k < 8 <;> simp [h8, Nat.add_comm]
  · simp only [show ((1#128 <<< 16) - 1#128 : BitVec 128) = 0xffff#128 by decide,
      BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, getLsbD_0xffff_128 k]
    by_cases h16 : k < 16 <;> simp [h16, Nat.add_comm]
  · simp only [show ((1#128 <<< 32) - 1#128 : BitVec 128) = 0xffffffff#128 by decide,
      BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, getLsbD_0xffffffff_128 k]
    by_cases h32 : k < 32 <;> simp [h32, Nat.add_comm]
  · simp only [show ((1#128 <<< 64) - 1#128 : BitVec 128) = 0xffffffffffffffff#128 by decide,
      BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, getLsbD_0xffffffffffffffff_128 k]
    by_cases h64 : k < 64 <;> simp [h64, Nat.add_comm]

private theorem foldl_or_lanes_getLsbD (esize : Nat)
    (he : esize = 8 ∨ esize = 16 ∨ esize = 32 ∨ esize = 64)
    (g : Nat → BitVec 128)
    (hg : ∀ j k, esize ≤ k → (g j).getLsbD k = false)
    (n : Nat) (hn : n * esize ≤ 128) (k : Nat) (hk : k < 128) :
    ((List.range n).foldl (fun acc j => acc ||| (g j <<< (j * esize))) 0#128).getLsbD k =
      if k / esize < n then (g (k / esize)).getLsbD (k % esize) else false := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [BitVec.getLsbD_or, ih (by rcases he with rfl | rfl | rfl | rfl <;> omega),
      BitVec.getLsbD_shiftLeft]
    by_cases hlt : k / esize < m
    · have hlt' : k / esize < m + 1 := by omega
      have hkm : ¬ (m * esize ≤ k) := by rcases he with rfl | rfl | rfl | rfl <;> omega
      simp [hlt, hlt', hkm]
    · by_cases heq : k / esize = m
      · have hlt' : k / esize < m + 1 := by omega
        have hkm : m * esize ≤ k := by rcases he with rfl | rfl | rfl | rfl <;> omega
        have hsub : k - m * esize = k % esize := by rcases he with rfl | rfl | rfl | rfl <;> omega
        simp [heq, hkm, hsub, hk]
      · have hgt : ¬ (k / esize < m + 1) := by omega
        have hge : esize ≤ k - m * esize := by rcases he with rfl | rfl | rfl | rfl <;> omega
        simp [hlt, hgt, hg m (k - m * esize) hge]

private theorem zipSimdLanes_false_getLsbD (esize : Nat)
    (he : esize = 8 ∨ esize = 16 ∨ esize = 32 ∨ esize = 64)
    (vn vm : BitVec 128) (f : BitVec 128 → BitVec 128 → BitVec 128)
    (k : Nat) (hk : k < 128) :
    (zipSimdLanes false esize vn vm f).getLsbD k =
      if k < 64 then
        (f (getSimdLane vn esize (k / esize)) (getSimdLane vm esize (k / esize))).getLsbD (k % esize)
      else false := by
  unfold zipSimdLanes
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hdiv : 64 / esize * esize = 64 := by rcases he with rfl | rfl | rfl | rfl <;> decide
  have hn : 64 / esize = 1 ∨ 64 / esize = 2 ∨ 64 / esize = 4 ∨ 64 / esize = 8 := by
    rcases he with rfl | rfl | rfl | rfl <;> decide
  rw [forIn_range_or_eq_foldl (64 / esize) hn]
  have hmask : ∀ x : BitVec 128, ∀ j, esize ≤ j →
      (x &&& ((1#128 <<< esize) - 1#128)).getLsbD j = false := by
    intro x j hj
    rw [BitVec.getLsbD_and]
    rcases he with rfl | rfl | rfl | rfl
    · simp [
        mask8_getLsbD j, show ¬ (j < 8) by omega]
    · simp [
        getLsbD_0xffff_128 j, show ¬ (j < 16) by omega]
    · simp [
        getLsbD_0xffffffff_128 j, show ¬ (j < 32) by omega]
    · simp [
        getLsbD_0xffffffffffffffff_128 j, show ¬ (j < 64) by omega]
  have hfn := foldl_or_lanes_getLsbD esize he
    (fun i => (f ((vn >>> (i * esize)) &&& ((1#128 <<< esize) - 1#128))
      ((vm >>> (i * esize)) &&& ((1#128 <<< esize) - 1#128))) &&& ((1#128 <<< esize) - 1#128))
    (fun i j hj => hmask _ j hj) (64 / esize) (by omega) k hk
  rw [hfn]
  have hlt_iff : (k / esize < 64 / esize) ↔ k < 64 := by
    rcases he with rfl | rfl | rfl | rfl <;> omega
  by_cases hk64 : k < 64
  · simp only [hlt_iff.mpr hk64, hk64, ↓reduceIte]
    have hmod_lt : k % esize < esize := by rcases he with rfl | rfl | rfl | rfl <;> omega
    rw [BitVec.getLsbD_and]
    have hm1 : (((1#128 <<< esize) - 1#128 : BitVec 128)).getLsbD (k % esize) = true := by
      rcases he with rfl | rfl | rfl | rfl
      · simp [
          mask8_getLsbD _, hmod_lt]
      · simp [
          getLsbD_0xffff_128 _, hmod_lt]
      · simp [
          getLsbD_0xffffffff_128 _, hmod_lt]
      · simp [
          getLsbD_0xffffffffffffffff_128 _, hmod_lt]
    rw [hm1, Bool.and_true]
    rfl
  · simp only [show ¬ (k / esize < 64 / esize) by omega, hk64, ↓reduceIte]

private theorem getSimdLane8_eq_zext (v : BitVec 128) (i : Fin 16) :
    getSimdLane v 8 i.val = (lane8 v i).zeroExtend 128 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [getLsbD_getSimdLane v 8 i.val k (Or.inl rfl), BitVec.getLsbD_setWidth]
  by_cases h8 : k < 8
  · simp [h8, hk, lane8, Nat.mul_comm]
  · simp [h8, BitVec.getLsbD_of_ge _ _ (show 8 ≤ k by omega)]

private theorem getSimdLane16_eq_zext (v : BitVec 128) (i : Fin 8) :
    getSimdLane v 16 i.val = (lane16 v i).zeroExtend 128 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [getLsbD_getSimdLane v 16 i.val k (Or.inr (Or.inl rfl)), BitVec.getLsbD_setWidth]
  by_cases h16 : k < 16
  · simp [h16, hk, lane16, Nat.mul_comm]
  · simp [h16, BitVec.getLsbD_of_ge _ _ (show 16 ≤ k by omega)]

private theorem getSimdLane32_eq_zext (v : BitVec 128) (i : Fin 4) :
    getSimdLane v 32 i.val = (lane32 v i).zeroExtend 128 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [getLsbD_getSimdLane v 32 i.val k (Or.inr (Or.inr (Or.inl rfl))), BitVec.getLsbD_setWidth]
  by_cases h32 : k < 32
  · simp [h32, hk, lane32, Nat.mul_comm]
  · simp [h32, BitVec.getLsbD_of_ge _ _ (show 32 ≤ k by omega)]

private theorem getSimdLane64_eq_zext (v : BitVec 128) (i : Fin 2) :
    getSimdLane v 64 i.val = (lane64 v i).zeroExtend 128 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [getLsbD_getSimdLane v 64 i.val k (Or.inr (Or.inr (Or.inr rfl))), BitVec.getLsbD_setWidth]
  by_cases h64 : k < 64
  · simp [h64, hk, lane64, Nat.mul_comm]
  · simp [h64, BitVec.getLsbD_of_ge _ _ (show 64 ≤ k by omega)]

/-! ## 3. Group 1 & Group 2: Parametric Keccak `SHL.2D` (23 IDs) and `USRA.2D` (24 IDs) -/

/-- Parametric bridge for all 64 `SHL.2D` immediate-shift IDs `0x680a + sh * 32` (`sh < 64`),
    covering all 23 Keccak ρ-step `SHL.2D` IDs (`0x684a`..`0x6fca`). -/
theorem arm64RawSimdEval_shl2d (sh : Nat) (hsh : sh < 64) (vn : BitVec 128) :
    arm64RawSimdEval (0x680a + sh * 32) [.v128 vn] = some [.v128 (simdShl2d vn sh)] := by
  let immh : BitVec 4 := BitVec.ofNat 4 (8 + sh / 8)
  let immb : BitVec 3 := BitVec.ofNat 3 (sh % 8)
  have hId : (SimdRawKey.immShift true false immh immb 10#5).toRawId = 0x680a + sh * 32 := by
    have h : ∀ s : Fin 64,
        (SimdRawKey.immShift true false (BitVec.ofNat 4 (8 + s.val / 8))
          (BitVec.ofNat 3 (s.val % 8)) 10#5).toRawId = 0x680a + s.val * 32 := by decide
    exact h ⟨sh, hsh⟩
  have himmh0 : (immh == 0#4) = false := by
    simp only [immh, beq_eq_false_iff_ne, ne_eq]
    intro h
    have ht := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, show (0#4).toNat = 0 by decide] at ht
    omega
  have himmhb : (immh ++ immb).toNat = 64 + sh := by
    have h := append_immh_immb_toNat (8 + sh / 8) (sh % 8) (by omega) (by omega)
    simpa [immh, immb] using h.trans (by omega)
  unfold arm64RawSimdEval
  rw [← hId, SimdRawKey.ofRawId?_toRawId]
  dsimp only
  simp only [simdImmShiftValid, simdImmShiftReadsRd, evalSimdImmShiftVal,
    himmh0, himmhb, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true,
    Bool.and_false, Bool.and_true, beq_self_eq_true, Option.map_some,
    show (64 + sh ≥ 64) by omega, show (64 + sh - 64 = sh) by omega]
  exact some_v128_eq (mapSimdLanes_shl_2d vn sh)

private theorem zipSimdLanes_usra_2d_eq (vd vn : BitVec 128) (sh : Nat) (hsh : sh ≤ 64) :
    zipSimdLanes true 64 vn vd (fun lane acc =>
      acc + intToSimdLane 64 (aslRShr (simdLaneUInt 64 lane) sh false)) =
      simdUsra2d vd vn sh := by
  rw [zipSimdLanes_true_64]
  have hstep : ∀ a b : BitVec 64,
      ((b.zeroExtend 128 + intToSimdLane 64 (aslRShr (simdLaneUInt 64 (a.zeroExtend 128)) sh false)) &&&
        0xffffffffffffffff#128) = (b + (a >>> sh)).zeroExtend 128 := by
    intro a b
    have hush : intToSimdLane 64 (aslRShr (simdLaneUInt 64 (a.zeroExtend 128)) sh false) =
        (a >>> sh).zeroExtend 128 := uint64_ushr_eq a hsh
    rw [hush]
    exact zeroExtend128_add_mask64 b (a >>> sh)
  rw [lane64_lo_mask vn, lane64_hi_mask vn, lane64_lo_mask vd, lane64_hi_mask vd]
  rw [hstep, hstep, or_lo_hi_eq_pack2x64]
  apply ext_lane64 <;> simp [simdUsra2d, lane64_pack2x64]

/-- Parametric bridge for all 64 `USRA.2D` immediate-shift IDs `0x7802 + k * 32` (`k < 64`),
    with right-shift `64 - k`, covering all 24 Keccak ρ-step `USRA.2D` IDs (`0x7822`..`0x7fc2`). -/
theorem arm64RawSimdEval_usra2d (k : Nat) (hk : k < 64) (vd vn : BitVec 128) :
    arm64RawSimdEval (0x7802 + k * 32) [.v128 vd, .v128 vn] =
      some [.v128 (simdUsra2d vd vn (64 - k))] := by
  let immh : BitVec 4 := BitVec.ofNat 4 (8 + k / 8)
  let immb : BitVec 3 := BitVec.ofNat 3 (k % 8)
  have hId : (SimdRawKey.immShift true true immh immb 2#5).toRawId = 0x7802 + k * 32 := by
    have h : ∀ s : Fin 64,
        (SimdRawKey.immShift true true (BitVec.ofNat 4 (8 + s.val / 8))
          (BitVec.ofNat 3 (s.val % 8)) 2#5).toRawId = 0x7802 + s.val * 32 := by decide
    exact h ⟨k, hk⟩
  have himmh0 : (immh == 0#4) = false := by
    simp only [immh, beq_eq_false_iff_ne, ne_eq]
    intro h
    have ht := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, show (0#4).toNat = 0 by decide] at ht
    omega
  have himmhb : (immh ++ immb).toNat = 64 + k := by
    have h := append_immh_immb_toNat (8 + k / 8) (k % 8) (by omega) (by omega)
    simpa [immh, immb] using h.trans (by omega)
  unfold arm64RawSimdEval
  rw [← hId, SimdRawKey.ofRawId?_toRawId]
  dsimp only
  simp only [simdImmShiftValid, simdImmShiftReadsRd, evalSimdImmShiftVal,
    evalSimdImmShiftNonZeroExt, himmh0, himmhb,
    Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true,
    Bool.and_false, Bool.and_true, Bool.or_false, Bool.or_true,
    beq_self_eq_true, show ((2#5 == 0b01010#5) = false) by decide,
    show ((2#5 == 0b10100#5) = false) by decide,
    show ((2#5 == 0b00000#5) = false) by decide,
    show ((2#5 == 0b01000#5) = false) by decide,
    show ((2#5 == 0b00100#5) = false) by decide,
    show ((2#5 == 0b00110#5) = false) by decide,
    show (64 + k ≥ 64) by omega, show (2 * 64 - (64 + k) = 64 - k) by omega,
    Except.toOption]
  exact some_v128_eq (zipSimdLanes_usra_2d_eq vd vn (64 - k) (by omega))

/-! ## 4. Group 3: `USHLL.8H #0` / `UXTL.8H` (`0x5114`) -/

theorem arm64RawSimdEval_ushll8h0 (vn : BitVec 128) :
    arm64RawSimdEval 0x5114 [.v128 vn] = some [.v128 (simdUshll8h0 vn)] := by
  have hk : SimdRawKey.ofRawId? 0x5114 = some (.immShift false true 1#4 0#3 20#5) := by decide
  unfold arm64RawSimdEval
  rw [hk]; dsimp only
  simp only [simdImmShiftValid, simdImmShiftReadsRd, evalSimdImmShiftVal,
    show ((1#4 == 0#4) = false) by decide,
    show ((20#5 == 0b01010#5) = false) by decide,
    show ((20#5 == 0b10100#5) = true) by decide,
    show ((1#4).getLsbD 3 = false) by decide,
    show ((1#4 ++ 0#3).toNat = 8) by decide,
    show (if 8 ≥ 64 then 64 else if 8 ≥ 32 then 32 else if 8 ≥ 16 then 16 else 8) = 8 by decide,
    show (64 / 8 = 8) by decide, show (2 * 8 = 16) by decide, show (8 - 8 = 0) by decide,
    show ((1#64 <<< 8) - 1#64 : BitVec 64) = 0xff#64 by decide,
    Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte, Option.map_some]
  apply some_v128_eq
  rw [forIn_range_or_eq_foldl 8 (Or.inr (Or.inr (Or.inr rfl)))]
  apply ext_lane16; intro i
  rw [lane16_simdUshll8h0]
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  have hbi : 16 * i.val + b < 128 := by omega
  have hfold := foldl_or_lanes_getLsbD 16 (Or.inr (Or.inl rfl))
    (fun j => ((((vn.truncate 64 >>> (j * 8)) &&& 0xff#64).zeroExtend 128) <<< 0))
    (fun j m hm => by
      simp only [BitVec.shiftLeft_zero, BitVec.getLsbD_setWidth, BitVec.getLsbD_and,
        mask8_64_getLsbD m, show ¬ (m < 8) by omega, decide_false, Bool.and_false])
    8 (by omega) (16 * i.val + b) hbi
  simp only [lane16, BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and]
  rw [hfold]; simp only [show (16 * i.val + b) / 16 < 8 by omega, ↓reduceIte]
  have hdiv : (16 * i.val + b) / 16 = i.val := by omega
  have hmod : (16 * i.val + b) % 16 = b := by omega
  rw [hdiv, hmod, BitVec.shiftLeft_zero, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, mask8_64_getLsbD b]
  by_cases hb8 : b < 8
  · simp [hb, hb8, show b < 128 by omega, show i.val * 8 + b < 64 by omega,
      lane8, Nat.mul_comm]
  · simp [hb, hb8, BitVec.getLsbD_of_ge _ _ (show 8 ≤ b by omega)]

/-! ## 5. Group 4: CBD2 `LD4.16B` Deinterleave (`0x0b48`..`0x0b4b`) -/

private theorem simdDeinterleaveReg_ld4_16b_eq (sIdx : Fin 4) (c0 c1 c2 c3 : BitVec 128) :
    simdDeinterleaveReg true 0#2 4 sIdx.val c0 c1 c2 c3 =
      simdDeinterleave4_16b sIdx c0 c1 c2 c3 := by
  unfold simdDeinterleaveReg
  dsimp only
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  have hfold := foldl_or_lanes_getLsbD 8 (Or.inl rfl)
    (fun e =>
      getSimdLane (if (e * 4 + sIdx.val) / 16 = 0 then c0
        else if (e * 4 + sIdx.val) / 16 = 1 then c1
        else if (e * 4 + sIdx.val) / 16 = 2 then c2
        else c3)
        8 ((e * 4 + sIdx.val) % 16))
    (fun e j hj => by
      rw [getLsbD_getSimdLane _ 8 _ j (Or.inl rfl)]; simp [show ¬ (j < 8) by omega])
    16 (by omega) k hk
  simp only [↓reduceIte, show (8 <<< (0#2).toNat = 8) by decide, show (128 / 8 = 16) by decide]
  rw [show (List.foldl _ 0#128 (List.range 16)) =
      (List.foldl (fun acc e => acc |||
        getSimdLane (if (e * 4 + sIdx.val) / 16 = 0 then c0
          else if (e * 4 + sIdx.val) / 16 = 1 then c1
          else if (e * 4 + sIdx.val) / 16 = 2 then c2
          else c3) 8 ((e * 4 + sIdx.val) % 16) <<< (e * 8)) 0#128 (List.range 16)) by
    congr 1; funext acc e; congr 2
    generalize (e * 4 + sIdx.val) / 16 = q
    cases q with
    | zero => rfl
    | succ q => cases q with | zero => rfl | succ q => cases q <;> rfl]
  rw [hfold]; simp only [show k / 8 < 16 by omega, ↓reduceIte]
  have hmod8 : k % 8 < 8 := Nat.mod_lt k (by omega)
  have hdiv16 : k / 8 < 16 := by omega
  have hdiv_eq : (k / 8 * 4 + sIdx.val) / 16 = (k / 8) / 4 := by omega
  have hmod_eq : (k / 8 * 4 + sIdx.val) % 16 = 4 * ((k / 8) % 4) + sIdx.val := by omega
  rw [hdiv_eq, hmod_eq]
  have hchunk :
      (if k / 8 / 4 = 0 then c0 else if k / 8 / 4 = 1 then c1 else if k / 8 / 4 = 2 then c2 else c3) =
      (if k / 8 < 4 then c0 else if k / 8 < 8 then c1 else if k / 8 < 12 then c2 else c3) := by
    by_cases h1 : k / 8 < 4
    · simp [show k / 8 / 4 = 0 by omega, h1]
    · by_cases h2 : k / 8 < 8
      · simp [show k / 8 / 4 = 1 by omega, h1, h2]
      · by_cases h3 : k / 8 < 12
        · simp [show k / 8 / 4 = 2 by omega, h1, h2, h3]
        · simp [show k / 8 / 4 = 3 by omega, h1, h2, h3]
  rw [hchunk]
  rw [getLsbD_getSimdLane _ 8 _ (k % 8) (Or.inl rfl)]
  simp only [hmod8, decide_true, Bool.true_and]
  have hlane := congrArg (fun x => x.getLsbD (k % 8))
    (lane8_simdDeinterleave4_16b sIdx c0 c1 c2 c3 ⟨k / 8, hdiv16⟩)
  simpa [lane8, BitVec.getLsbD_extractLsb', hmod8,
    show 8 * (k / 8) + k % 8 = k by omega, Nat.mul_comm] using hlane.symm

/-- Parametric bridge for `LD4.16B` deinterleave (`0x0b48`..`0x0b4b`). -/
theorem arm64RawSimdEval_deinterleave4_16b (sIdx : Fin 4) (c0 c1 c2 c3 : BitVec 128) :
    arm64RawSimdEval (0x0b48 + sIdx.val) [.v128 c0, .v128 c1, .v128 c2, .v128 c3] =
      some [.v128 (simdDeinterleave4_16b sIdx c0 c1 c2 c3)] := by
  let regIdx : BitVec 2 := BitVec.ofNat 2 sIdx.val
  have hId : (SimdRawKey.simdDeinterleave true 0#2 2#2 regIdx).toRawId = 0x0b48 + sIdx.val := by
    simp [SimdRawKey.toRawId, boolToNat, regIdx]
  have hValid : simdMultiStructValid true 0#2 2#2 regIdx = true := by
    have h : ∀ x : Fin 4, simdMultiStructValid true 0#2 2#2 (BitVec.ofNat 2 x.val) = true := by decide
    exact h sIdx
  have hRegVal : regIdx.toNat = sIdx.val := by
    simp only [regIdx, BitVec.toNat_ofNat]; omega
  unfold arm64RawSimdEval
  rw [← hId, SimdRawKey.ofRawId?_toRawId]
  dsimp only
  simp only [hValid, ↓reduceIte, hRegVal]
  exact some_v128_eq (simdDeinterleaveReg_ld4_16b_eq sIdx c0 c1 c2 c3)

theorem arm64RawSimdEval_deinterleave4_16b_0 (c0 c1 c2 c3 : BitVec 128) : arm64RawSimdEval 0x0b48 [.v128 c0, .v128 c1, .v128 c2, .v128 c3] = some [.v128 (simdDeinterleave4_16b 0 c0 c1 c2 c3)] := arm64RawSimdEval_deinterleave4_16b 0 c0 c1 c2 c3
theorem arm64RawSimdEval_deinterleave4_16b_1 (c0 c1 c2 c3 : BitVec 128) : arm64RawSimdEval 0x0b49 [.v128 c0, .v128 c1, .v128 c2, .v128 c3] = some [.v128 (simdDeinterleave4_16b 1 c0 c1 c2 c3)] := arm64RawSimdEval_deinterleave4_16b 1 c0 c1 c2 c3
theorem arm64RawSimdEval_deinterleave4_16b_2 (c0 c1 c2 c3 : BitVec 128) : arm64RawSimdEval 0x0b4a [.v128 c0, .v128 c1, .v128 c2, .v128 c3] = some [.v128 (simdDeinterleave4_16b 2 c0 c1 c2 c3)] := arm64RawSimdEval_deinterleave4_16b 2 c0 c1 c2 c3
theorem arm64RawSimdEval_deinterleave4_16b_3 (c0 c1 c2 c3 : BitVec 128) : arm64RawSimdEval 0x0b4b [.v128 c0, .v128 c1, .v128 c2, .v128 c3] = some [.v128 (simdDeinterleave4_16b 3 c0 c1 c2 c3)] := arm64RawSimdEval_deinterleave4_16b 3 c0 c1 c2 c3

/-! ## 6. Group 5: `SimdThreeSame` `q = 0` 64-Bit Ops (`0x0203`, `0x0243`, `0x0288`, `0x02a8`, `0x02c8`) -/

theorem arm64RawSimdEval_and8b (vn vm : BitVec 128) :
    arm64RawSimdEval 0x0203 [.v128 vn, .v128 vm] =
      some [.v128 (((vn &&& vm).truncate 64).zeroExtend 128)] := by
  have hk : SimdRawKey.ofRawId? 0x0203 = some (.threeSame false false 0#2 3#5) := by decide
  unfold arm64RawSimdEval; rw [hk]; dsimp only
  simp [simdThreeSameValid, simdThreeSameReadsRd, evalSimdThreeSameVal]

theorem arm64RawSimdEval_orr8b (vn vm : BitVec 128) :
    arm64RawSimdEval 0x0243 [.v128 vn, .v128 vm] =
      some [.v128 (((vn ||| vm).truncate 64).zeroExtend 128)] := by
  have hk : SimdRawKey.ofRawId? 0x0243 = some (.threeSame false false 2#2 3#5) := by decide
  unfold arm64RawSimdEval; rw [hk]; dsimp only
  simp [simdThreeSameValid, simdThreeSameReadsRd, evalSimdThreeSameVal]

private theorem ushl_lane_eq {w : Nat} (hw : w = 8 ∨ w = 16 ∨ w = 32)
    (x sh : BitVec w) :
    (let a := x.zeroExtend 128
     let b := sh.zeroExtend 128
     let shInt := (b.truncate 8).toInt
     let laneMask : BitVec 128 := (1#128 <<< w) - 1#128
     if shInt ≥ 0 then
       let amt := shInt.toNat
       if amt ≥ w then 0#128 else (a <<< amt) &&& laneMask
     else
       let amt := (-shInt).toNat
       if amt ≥ w then 0#128 else a >>> amt).setWidth w =
    (let s := (sh.truncate 8).toInt
     if s ≥ 0 then x <<< s.toNat else x >>> (-s).toNat) := by
  have htr : ((sh.zeroExtend 128).truncate 8) = sh.truncate 8 := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    have hkw : k < w := by rcases hw with rfl | rfl | rfl <;> omega
    simp [hk, hkw]
  dsimp only
  rw [htr]
  generalize (sh.truncate 8).toInt = s
  by_cases hge : s ≥ 0
  · simp only [hge, ↓reduceIte]
    by_cases hamt : s.toNat ≥ w
    · simp only [hamt, ↓reduceIte]
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      simp [BitVec.getLsbD_shiftLeft, show k < s.toNat by omega]
    · simp only [hamt, ↓reduceIte]
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      have hk128 : k < 128 := by rcases hw with rfl | rfl | rfl <;> omega
      simp only [BitVec.getLsbD_setWidth, hk, decide_true, Bool.true_and,
        BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft]
      have hm : (((1#128 <<< w) - 1#128 : BitVec 128)).getLsbD k = true := by
        rcases hw with rfl | rfl | rfl
        · simp [
            mask8_getLsbD k, hk]
        · simp [
            getLsbD_0xffff_128 k, hk]
        · simp [
            getLsbD_0xffffffff_128 k, hk]
      rw [hm, Bool.and_true]
      by_cases hks : k < s.toNat
      · simp [hks]
      · simp [hks, hk128, show k - s.toNat < 128 by omega]
  · simp only [hge, ↓reduceIte]
    by_cases hamt : (-s).toNat ≥ w
    · simp only [hamt, ↓reduceIte]
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      simp [BitVec.getLsbD_ushiftRight,
        BitVec.getLsbD_of_ge _ _ (show w ≤ (-s).toNat + k by omega)]
    · simp only [hamt, ↓reduceIte]
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      simp only [BitVec.getLsbD_setWidth, hk, decide_true, Bool.true_and, BitVec.getLsbD_ushiftRight]
      by_cases hsum : (-s).toNat + k < w
      · simp [show (-s).toNat + k < 128 by rcases hw with rfl | rfl | rfl <;> omega]
      · simp [BitVec.getLsbD_of_ge _ _ (show w ≤ (-s).toNat + k by omega)]

private theorem evalThreeSameUshl64_eq {r : RawId} (size : BitVec 2) (esize : Nat)
    (hk : SimdRawKey.ofRawId? r = some (.threeSame false true size 8#5))
    (hValid : simdThreeSameValid false true size 8#5 = true)
    (hNot3 : (size == 0b11#2) = false) (hEs : (8 <<< size.toNat) = esize)
    (vn vm : BitVec 128) :
    arm64RawSimdEval r [.v128 vn, .v128 vm] =
      some [.v128 (zipSimdLanes false esize vn vm (fun a b =>
        let shInt : Int := (b.truncate 8).toInt
        if shInt ≥ 0 then
          let amt := shInt.toNat
          if amt ≥ esize then 0#128 else (a <<< amt) &&& ((1#128 <<< esize) - 1#128)
        else
          let amt := (-shInt).toNat
          if amt ≥ esize then 0#128 else a >>> amt))] := by
  unfold arm64RawSimdEval; rw [hk]; dsimp only
  simp only [hValid, hNot3, hEs, simdThreeSameReadsRd, evalSimdThreeSameVal,
    show ((8#5 == 0b00011#5) = false) by decide, show ((8#5 == 0b10000#5) = false) by decide,
    show ((8#5 == 0b10001#5) = false) by decide, show ((8#5 == 0b00111#5) = false) by decide,
    show ((8#5 == 0b00110#5) = false) by decide, show ((8#5 == 0b01000#5) = true) by decide,
    show ((8#5 == 0b00101#5) = false) by decide,
    Bool.false_eq_true, ↓reduceIte, Bool.true_or, Bool.false_and]
  rfl

theorem arm64RawSimdEval_ushl8b (vn vm : BitVec 128) :
    arm64RawSimdEval 0x0288 [.v128 vn, .v128 vm] = some [.v128 (simdUshl8b vn vm)] := by
  rw [evalThreeSameUshl64_eq 0#2 8 (by decide) (by decide) (by decide) (by decide)]
  apply some_v128_eq; apply ext_lane8; intro i; rw [lane8_simdUshl8b]
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  simp only [lane8, BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and]
  rw [zipSimdLanes_false_getLsbD 8 (Or.inl rfl) vn vm _ (8 * i.val + b) (by omega)]
  by_cases hi8 : i.val < 8
  · simp only [show 8 * i.val + b < 64 by omega, hi8, ↓reduceIte,
      show (8 * i.val + b) / 8 = i.val by omega, show (8 * i.val + b) % 8 = b by omega,
      getSimdLane8_eq_zext vn i, getSimdLane8_eq_zext vm i]
    have hcore := congrArg (fun x => x.getLsbD b)
      (ushl_lane_eq (w := 8) (Or.inl rfl) (lane8 vn i) (lane8 vm i))
    simp only [BitVec.getLsbD_setWidth, hb, decide_true, Bool.true_and,
      show (lane8 vm i).truncate 8 = lane8 vm i by exact BitVec.setWidth_eq _] at hcore
    exact hcore
  · simp [show ¬ (8 * i.val + b < 64) by omega, hi8]

theorem arm64RawSimdEval_ushl4h (vn vm : BitVec 128) :
    arm64RawSimdEval 0x02a8 [.v128 vn, .v128 vm] = some [.v128 (simdUshl4h vn vm)] := by
  rw [evalThreeSameUshl64_eq 1#2 16 (by decide) (by decide) (by decide) (by decide)]
  apply some_v128_eq; apply ext_lane16; intro i; rw [lane16_simdUshl4h]
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  simp only [lane16, BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and]
  rw [zipSimdLanes_false_getLsbD 16 (Or.inr (Or.inl rfl)) vn vm _ (16 * i.val + b) (by omega)]
  by_cases hi4 : i.val < 4
  · simp only [show 16 * i.val + b < 64 by omega, hi4, ↓reduceIte,
      show (16 * i.val + b) / 16 = i.val by omega, show (16 * i.val + b) % 16 = b by omega,
      getSimdLane16_eq_zext vn i, getSimdLane16_eq_zext vm i]
    have hcore := congrArg (fun x => x.getLsbD b)
      (ushl_lane_eq (w := 16) (Or.inr (Or.inl rfl)) (lane16 vn i) (lane16 vm i))
    simp only [BitVec.getLsbD_setWidth, hb, decide_true, Bool.true_and] at hcore
    exact hcore
  · simp [show ¬ (16 * i.val + b < 64) by omega, hi4]

theorem arm64RawSimdEval_ushl2s (vn vm : BitVec 128) :
    arm64RawSimdEval 0x02c8 [.v128 vn, .v128 vm] = some [.v128 (simdUshl2s vn vm)] := by
  rw [evalThreeSameUshl64_eq 2#2 32 (by decide) (by decide) (by decide) (by decide)]
  apply some_v128_eq; apply ext_lane32; intro i; rw [lane32_simdUshl2s]
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  simp only [lane32, BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and]
  rw [zipSimdLanes_false_getLsbD 32 (Or.inr (Or.inr (Or.inl rfl))) vn vm _ (32 * i.val + b) (by omega)]
  by_cases hi2 : i.val < 2
  · simp only [show 32 * i.val + b < 64 by omega, hi2, ↓reduceIte,
      show (32 * i.val + b) / 32 = i.val by omega, show (32 * i.val + b) % 32 = b by omega,
      getSimdLane32_eq_zext vn i, getSimdLane32_eq_zext vm i]
    have hcore := congrArg (fun x => x.getLsbD b)
      (ushl_lane_eq (w := 32) (Or.inr (Or.inr rfl)) (lane32 vn i) (lane32 vm i))
    simp only [BitVec.getLsbD_setWidth, hb, decide_true, Bool.true_and] at hcore
    exact hcore
  · simp [show ¬ (32 * i.val + b < 64) by omega, hi2]

/-! ## 7. Group 6: `SimdInsDup` Ops (15 IDs) -/

private theorem ins_mask_getLsbD {w : Nat} (hw : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64)
    (vd : BitVec 128) (dstIdx idx b : Nat) (val : BitVec w) (hb : b < w) (hbi : w * idx + b < 128) :
    ((vd &&& ~~~(((1#128 <<< w) - 1#128) <<< (dstIdx * w))) |||
      ((val.zeroExtend 128) <<< (dstIdx * w))).getLsbD (w * idx + b) =
      if idx = dstIdx then val.getLsbD b else vd.getLsbD (w * idx + b) := by
  have hm : ∀ k : Nat, (((1#128 <<< w) - 1#128 : BitVec 128)).getLsbD k = decide (k < w) := by
    intro k; rcases hw with rfl | rfl | rfl | rfl
    · exact mask8_getLsbD k
    · exact getLsbD_0xffff_128 k
    · exact getLsbD_0xffffffff_128 k
    · exact getLsbD_0xffffffffffffffff_128 k
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, hbi, hm]
  by_cases heq : idx = dstIdx
  · have hlt : ¬ (w * dstIdx + b < dstIdx * w) := by rcases hw with rfl | rfl | rfl | rfl <;> omega
    have hsub : w * dstIdx + b - dstIdx * w = b := by rcases hw with rfl | rfl | rfl | rfl <;> omega
    have hb128 : b < 128 := by rcases hw with rfl | rfl | rfl | rfl <;> omega
    simp [heq, hlt, hsub, hb, hb128]
  · simp only [heq, ↓reduceIte]
    by_cases hge : dstIdx * w ≤ w * idx + b
    · have hlt : ¬ (w * idx + b < dstIdx * w) := by omega
      have hsubw : ¬ (w * idx + b - dstIdx * w < w) := by rcases hw with rfl | rfl | rfl | rfl <;> omega
      simp [hlt, hsubw, BitVec.getLsbD_of_ge val _ (show w ≤ w * idx + b - dstIdx * w by omega)]
    · simp [show w * idx + b < dstIdx * w by omega]

private theorem ins_mask_eq_simdIns8 (vd : BitVec 128) (dstIdx : Nat) (val8 : BitVec 8) :
    (vd &&& ~~~(((1#128 <<< 8) - 1#128) <<< (dstIdx * 8))) ||| ((val8.zeroExtend 128) <<< (dstIdx * 8)) =
      simdIns8 vd dstIdx val8 := by
  apply ext_lane8; intro i; simp only [simdIns8, lane8_pack16x8]
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  have h := ins_mask_getLsbD (Or.inl rfl) vd dstIdx i.val b val8 hb (by omega)
  by_cases heq : i.val = dstIdx <;> simp [lane8, hb, heq] at h ⊢ <;> exact h

private theorem ins_mask_eq_simdIns16 (vd : BitVec 128) (dstIdx : Nat) (val16 : BitVec 16) :
    (vd &&& ~~~(((1#128 <<< 16) - 1#128) <<< (dstIdx * 16))) ||| ((val16.zeroExtend 128) <<< (dstIdx * 16)) =
      simdIns16 vd dstIdx val16 := by
  apply ext_lane16; intro i; simp only [simdIns16, lane16_pack8x16]
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  have h := ins_mask_getLsbD (Or.inr (Or.inl rfl)) vd dstIdx i.val b val16 hb (by omega)
  by_cases heq : i.val = dstIdx <;> simp [lane16, hb, heq] at h ⊢ <;> exact h

private theorem ins_mask_eq_simdIns32 (vd : BitVec 128) (dstIdx : Nat) (val32 : BitVec 32) :
    (vd &&& ~~~(((1#128 <<< 32) - 1#128) <<< (dstIdx * 32))) ||| ((val32.zeroExtend 128) <<< (dstIdx * 32)) =
      simdIns32 vd dstIdx val32 := by
  apply ext_lane32; intro i; simp only [simdIns32, lane32_pack4x32]
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  have h := ins_mask_getLsbD (Or.inr (Or.inr (Or.inl rfl))) vd dstIdx i.val b val32 hb (by omega)
  by_cases heq : i.val = dstIdx <;> simp [lane32, hb, heq] at h ⊢ <;> exact h

private theorem ins_mask_eq_simdIns64 (vd : BitVec 128) (dstIdx : Nat) (val64 : BitVec 64) :
    (vd &&& ~~~(((1#128 <<< 64) - 1#128) <<< (dstIdx * 64))) ||| ((val64.zeroExtend 128) <<< (dstIdx * 64)) =
      simdIns64 vd dstIdx val64 := by
  apply ext_lane64_forall; intro i; simp only [simdIns64, lane64_pack2x64]
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  have h := ins_mask_getLsbD (Or.inr (Or.inr (Or.inr rfl))) vd dstIdx i.val b val64 hb (by omega)
  by_cases heq : i.val = dstIdx <;> simp [lane64, hb, heq] at h ⊢ <;> exact h

private theorem zext64_and_mask8 (xn : BitVec 64) :
    (xn.zeroExtend 128) &&& ((1#128 <<< 8) - 1#128) = (xn.truncate 8).zeroExtend 128 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [show ((1#128 <<< 8) - 1#128 : BitVec 128) = 0xff#128 by decide,
    BitVec.getLsbD_and, BitVec.getLsbD_setWidth, mask8_getLsbD k, hk]
  by_cases h8 : k < 8
  · simp [h8, show k < 64 by omega]
  · simp [h8]

private theorem zext64_and_mask16 (xn : BitVec 64) :
    (xn.zeroExtend 128) &&& ((1#128 <<< 16) - 1#128) = (xn.truncate 16).zeroExtend 128 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [show ((1#128 <<< 16) - 1#128 : BitVec 128) = 0xffff#128 by decide,
    BitVec.getLsbD_and, BitVec.getLsbD_setWidth, getLsbD_0xffff_128 k, hk]
  by_cases h16 : k < 16
  · simp [h16, show k < 64 by omega]
  · simp [h16]

/-- `DUP.4H Vd, Vn.H[0]` (`0x1020`). -/
theorem arm64RawSimdEval_dup4h_elem0 (vn : BitVec 128) :
    arm64RawSimdEval 0x1020 [.v128 vn] = some [.v128 (dup4hLow (lane16 vn 0))] := by
  have hk : SimdRawKey.ofRawId? 0x1020 = some (.insDup false false 2#5 0#4) := by decide
  have hKind : simdInsDupKind? false false 2#5 0#4 = some .dupElem := by decide
  have hE : simdInsDupEsize 2#5 = 16 := by decide
  have hD : simdInsDupDstIdx 2#5 = 0 := by decide
  unfold arm64RawSimdEval; rw [hk]; dsimp only
  rw [hKind, hE, hD]; dsimp only
  apply some_v128_eq
  have h0 := getSimdLane16_eq_zext vn 0; dsimp only [Fin.val_zero] at h0; rw [h0]
  apply ext_lane16; intro i
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  have hbi : 16 * i.val + b < 128 := by omega
  unfold mapSimdLanes
  simp only [Bool.false_eq_true, ↓reduceIte, show (64 / 16 = 4) by decide]
  rw [forIn_range_or_eq_foldl 4 (Or.inr (Or.inr (Or.inl rfl)))]
  have hfn := foldl_or_lanes_getLsbD 16 (Or.inr (Or.inl rfl))
    (fun _ => (lane16 vn 0).zeroExtend 128 &&& ((1#128 <<< 16) - 1#128))
    (fun _ j hj => by
      rw [BitVec.getLsbD_and]
      simp [
        getLsbD_0xffff_128 j, show ¬ (j < 16) by omega])
    4 (by omega) (16 * i.val + b) hbi
  change ((List.foldl _ 0#128 (List.range 4)).extractLsb' (16 * i.val) 16).getLsbD b =
    ((dup4hLow (lane16 vn 0)).extractLsb' (16 * i.val) 16).getLsbD b
  simp only [BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and]
  rw [hfn]
  have hdiv : (16 * i.val + b) / 16 = i.val := by omega
  have hmod : (16 * i.val + b) % 16 = b := by omega
  rw [hdiv, hmod]
  by_cases hi4 : i.val < 4
  · simp only [hi4, ↓reduceIte]
    have hdup := congrArg (fun x => x.getLsbD b) (lane16_dup4hLow_lt4 (lane16 vn 0) i hi4)
    change ((dup4hLow (lane16 vn 0)).extractLsb' (16 * i.val) 16).getLsbD b = _ at hdup
    simp only [BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and] at hdup
    rw [hdup, BitVec.getLsbD_and, BitVec.getLsbD_setWidth,
      show ((1#128 <<< 16) - 1#128 : BitVec 128) = 0xffff#128 by decide,
      getLsbD_0xffff_128 b]
    simp [hb, show b < 128 by omega]
  · simp only [hi4, ↓reduceIte]
    have hdup := congrArg (fun x => x.getLsbD b) (lane16_dup4hLow_ge4 (lane16 vn 0) i (by omega))
    change ((dup4hLow (lane16 vn 0)).extractLsb' (16 * i.val) 16).getLsbD b = _ at hdup
    simp only [BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and] at hdup
    rw [hdup]; simp

/-- `UMOV Wd, Vn.H[0]` (`0x1027`). -/
theorem arm64RawSimdEval_umov16_0 (vn : BitVec 128) :
    arm64RawSimdEval 0x1027 [.v128 vn] = some [.int .w64 ((lane16 vn 0).zeroExtend 64)] := by
  have hk : SimdRawKey.ofRawId? 0x1027 = some (.insDup false false 2#5 7#4) := by decide
  have hKind : simdInsDupKind? false false 2#5 7#4 = some .umov := by decide
  have hE : simdInsDupEsize 2#5 = 16 := by decide
  have hD : simdInsDupDstIdx 2#5 = 0 := by decide
  unfold arm64RawSimdEval; rw [hk]; dsimp only
  rw [hKind, hE, hD]; simp only [Bool.false_eq_true, ↓reduceIte]
  apply some_w64_eq
  have h0 := getSimdLane16_eq_zext vn 0; dsimp only [Fin.val_zero] at h0; rw [h0]
  apply BitVec.eq_of_getLsbD_eq; intro k hk64
  simp only [BitVec.getLsbD_setWidth, hk64]
  by_cases h16 : k < 16
  · simp [h16, show k < 32 by omega, show k < 128 by omega]
  · simp [BitVec.getLsbD_of_ge _ _ (show 16 ≤ k by omega)]

private theorem evalInsGpr8_eq {r : RawId} (imm5 : BitVec 5) (dstIdx : Nat)
    (hk : SimdRawKey.ofRawId? r = some (.insDup true false imm5 3#4))
    (hKind : simdInsDupKind? true false imm5 3#4 = some .insGpr)
    (hE : simdInsDupEsize imm5 = 8) (hD : simdInsDupDstIdx imm5 = dstIdx) (vd : BitVec 128) (xn : BitVec 64) :
    arm64RawSimdEval r [.v128 vd, .int .w64 xn] = some [.v128 (simdIns8 vd dstIdx (xn.truncate 8))] := by
  unfold arm64RawSimdEval; rw [hk]; dsimp only; rw [hKind, hE, hD]; dsimp only
  rw [zext64_and_mask8]; exact some_v128_eq (ins_mask_eq_simdIns8 vd dstIdx (xn.truncate 8))

private theorem evalInsGpr16_eq {r : RawId} (imm5 : BitVec 5) (dstIdx : Nat)
    (hk : SimdRawKey.ofRawId? r = some (.insDup true false imm5 3#4))
    (hKind : simdInsDupKind? true false imm5 3#4 = some .insGpr)
    (hE : simdInsDupEsize imm5 = 16) (hD : simdInsDupDstIdx imm5 = dstIdx) (vd : BitVec 128) (xn : BitVec 64) :
    arm64RawSimdEval r [.v128 vd, .int .w64 xn] = some [.v128 (simdIns16 vd dstIdx (xn.truncate 16))] := by
  unfold arm64RawSimdEval; rw [hk]; dsimp only; rw [hKind, hE, hD]; dsimp only
  rw [zext64_and_mask16]; exact some_v128_eq (ins_mask_eq_simdIns16 vd dstIdx (xn.truncate 16))

private theorem evalInsElem8_eq {r : RawId} (imm5 : BitVec 5) (imm4 : BitVec 4) (dstIdx : Nat) (srcIdx : Fin 16)
    (hk : SimdRawKey.ofRawId? r = some (.insDup true true imm5 imm4))
    (hKind : simdInsDupKind? true true imm5 imm4 = some .insElem)
    (hE : simdInsDupEsize imm5 = 8) (hD : simdInsDupDstIdx imm5 = dstIdx) (hS : imm4.toNat = srcIdx.val) (vd vn : BitVec 128) :
    arm64RawSimdEval r [.v128 vd, .v128 vn] = some [.v128 (simdIns8 vd dstIdx (lane8 vn srcIdx))] := by
  unfold arm64RawSimdEval; rw [hk]; dsimp only; rw [hKind, hE, hD]; simp only [beq_self_eq_true, ↓reduceIte, hS]
  rw [getSimdLane8_eq_zext vn srcIdx]; exact some_v128_eq (ins_mask_eq_simdIns8 vd dstIdx (lane8 vn srcIdx))

private theorem evalInsElem16_eq {r : RawId} (imm5 : BitVec 5) (imm4 : BitVec 4) (dstIdx : Nat) (srcIdx : Fin 8)
    (hk : SimdRawKey.ofRawId? r = some (.insDup true true imm5 imm4))
    (hKind : simdInsDupKind? true true imm5 imm4 = some .insElem)
    (hE : simdInsDupEsize imm5 = 16) (hD : simdInsDupDstIdx imm5 = dstIdx) (hS : imm4.toNat >>> 1 = srcIdx.val) (vd vn : BitVec 128) :
    arm64RawSimdEval r [.v128 vd, .v128 vn] = some [.v128 (simdIns16 vd dstIdx (lane16 vn srcIdx))] := by
  unfold arm64RawSimdEval; rw [hk]; dsimp only; rw [hKind, hE, hD]
  simp only [show ((16 == 8) = false) by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hS]
  rw [getSimdLane16_eq_zext vn srcIdx]; exact some_v128_eq (ins_mask_eq_simdIns16 vd dstIdx (lane16 vn srcIdx))

private theorem evalInsElem32_eq {r : RawId} (imm5 : BitVec 5) (imm4 : BitVec 4) (dstIdx : Nat) (srcIdx : Fin 4)
    (hk : SimdRawKey.ofRawId? r = some (.insDup true true imm5 imm4))
    (hKind : simdInsDupKind? true true imm5 imm4 = some .insElem)
    (hE : simdInsDupEsize imm5 = 32) (hD : simdInsDupDstIdx imm5 = dstIdx) (hS : imm4.toNat >>> 2 = srcIdx.val) (vd vn : BitVec 128) :
    arm64RawSimdEval r [.v128 vd, .v128 vn] = some [.v128 (simdIns32 vd dstIdx (lane32 vn srcIdx))] := by
  unfold arm64RawSimdEval; rw [hk]; dsimp only; rw [hKind, hE, hD]
  simp only [show ((32 == 8) = false) by decide, show ((32 == 16) = false) by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hS]
  rw [getSimdLane32_eq_zext vn srcIdx]; exact some_v128_eq (ins_mask_eq_simdIns32 vd dstIdx (lane32 vn srcIdx))

private theorem evalInsElem64_eq {r : RawId} (imm5 : BitVec 5) (imm4 : BitVec 4) (dstIdx : Nat) (srcIdx : Fin 2)
    (hk : SimdRawKey.ofRawId? r = some (.insDup true true imm5 imm4))
    (hKind : simdInsDupKind? true true imm5 imm4 = some .insElem)
    (hE : simdInsDupEsize imm5 = 64) (hD : simdInsDupDstIdx imm5 = dstIdx) (hS : imm4.toNat >>> 3 = srcIdx.val) (vd vn : BitVec 128) :
    arm64RawSimdEval r [.v128 vd, .v128 vn] = some [.v128 (simdIns64 vd dstIdx (lane64 vn srcIdx))] := by
  unfold arm64RawSimdEval; rw [hk]; dsimp only; rw [hKind, hE, hD]
  simp only [show ((64 == 8) = false) by decide, show ((64 == 16) = false) by decide, show ((64 == 32) = false) by decide, Bool.false_eq_true, ↓reduceIte, hS]
  rw [getSimdLane64_eq_zext vn srcIdx]; exact some_v128_eq (ins_mask_eq_simdIns64 vd dstIdx (lane64 vn srcIdx))

theorem arm64RawSimdEval_ins8_0 (vd : BitVec 128) (xn : BitVec 64) : arm64RawSimdEval 0x1413 [.v128 vd, .int .w64 xn] = some [.v128 (simdIns8 vd 0 (xn.truncate 8))] := evalInsGpr8_eq 1#5 0 (by decide) (by decide) (by decide) (by decide) vd xn
theorem arm64RawSimdEval_ins16_0 (vd : BitVec 128) (xn : BitVec 64) : arm64RawSimdEval 0x1423 [.v128 vd, .int .w64 xn] = some [.v128 (simdIns16 vd 0 (xn.truncate 16))] := evalInsGpr16_eq 2#5 0 (by decide) (by decide) (by decide) (by decide) vd xn
theorem arm64RawSimdEval_ins8_1 (vd : BitVec 128) (xn : BitVec 64) : arm64RawSimdEval 0x1433 [.v128 vd, .int .w64 xn] = some [.v128 (simdIns8 vd 1 (xn.truncate 8))] := evalInsGpr8_eq 3#5 1 (by decide) (by decide) (by decide) (by decide) vd xn
theorem arm64RawSimdEval_ins8_2 (vd : BitVec 128) (xn : BitVec 64) : arm64RawSimdEval 0x1453 [.v128 vd, .int .w64 xn] = some [.v128 (simdIns8 vd 2 (xn.truncate 8))] := evalInsGpr8_eq 5#5 2 (by decide) (by decide) (by decide) (by decide) vd xn
theorem arm64RawSimdEval_ins8_6 (vd : BitVec 128) (xn : BitVec 64) : arm64RawSimdEval 0x14d3 [.v128 vd, .int .w64 xn] = some [.v128 (simdIns8 vd 6 (xn.truncate 8))] := evalInsGpr8_eq 13#5 6 (by decide) (by decide) (by decide) (by decide) vd xn
theorem arm64RawSimdEval_insElem16_0_3 (vd vn : BitVec 128) : arm64RawSimdEval 0x1626 [.v128 vd, .v128 vn] = some [.v128 (simdIns16 vd 0 (lane16 vn 3))] := evalInsElem16_eq 2#5 6#4 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) vd vn
theorem arm64RawSimdEval_insElem8_1_4 (vd vn : BitVec 128) : arm64RawSimdEval 0x1634 [.v128 vd, .v128 vn] = some [.v128 (simdIns8 vd 1 (lane8 vn 4))] := evalInsElem8_eq 3#5 4#4 1 4 (by decide) (by decide) (by decide) (by decide) (by decide) vd vn
theorem arm64RawSimdEval_insElem16_2_3 (vd vn : BitVec 128) : arm64RawSimdEval 0x16a6 [.v128 vd, .v128 vn] = some [.v128 (simdIns16 vd 2 (lane16 vn 3))] := evalInsElem16_eq 10#5 6#4 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) vd vn
theorem arm64RawSimdEval_insElem32_1_1 (vd vn : BitVec 128) : arm64RawSimdEval 0x16c4 [.v128 vd, .v128 vn] = some [.v128 (simdIns32 vd 1 (lane32 vn 1))] := evalInsElem32_eq 12#5 4#4 1 1 (by decide) (by decide) (by decide) (by decide) (by decide) vd vn
theorem arm64RawSimdEval_insElem16_3_1 (vd vn : BitVec 128) : arm64RawSimdEval 0x16e2 [.v128 vd, .v128 vn] = some [.v128 (simdIns16 vd 3 (lane16 vn 1))] := evalInsElem16_eq 14#5 2#4 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) vd vn
theorem arm64RawSimdEval_insElem16_3_3 (vd vn : BitVec 128) : arm64RawSimdEval 0x16e6 [.v128 vd, .v128 vn] = some [.v128 (simdIns16 vd 3 (lane16 vn 3))] := evalInsElem16_eq 14#5 6#4 3 3 (by decide) (by decide) (by decide) (by decide) (by decide) vd vn
theorem arm64RawSimdEval_insElem64_1_1 (vd vn : BitVec 128) : arm64RawSimdEval 0x1788 [.v128 vd, .v128 vn] = some [.v128 (simdIns64 vd 1 (lane64 vn 1))] := evalInsElem64_eq 24#5 8#4 1 1 (by decide) (by decide) (by decide) (by decide) (by decide) vd vn
theorem arm64RawSimdEval_insElem32_3_3 (vd vn : BitVec 128) : arm64RawSimdEval 0x17cc [.v128 vd, .v128 vn] = some [.v128 (simdIns32 vd 3 (lane32 vn 3))] := evalInsElem32_eq 28#5 12#4 3 3 (by decide) (by decide) (by decide) (by decide) (by decide) vd vn

/-! ## 8. Exported Wave-4 Dispatcher & Soundness (`MlKemV5BufSim` Integration) -/

/-- Wave-4 `Op.isaRaw` dispatcher covering all 72 remaining NEON raw IDs across all 6 big
    ML-KEM / Kyber functions (plus all 64 `SHL.2D` and all 64 `USRA.2D` shift amounts).
    Returns `none` for IDs outside this set so `MlKemV5BufSim.evalMlKemRawExt` can delegate cleanly. -/
@[expose] def evalMlKemRawWave4 (id : RawId) (ins : List Val) : Option (List Val) :=
  match id with
  | 0x0203 => match ins with | [.v128 vn, .v128 vm] => some [.v128 (((vn &&& vm).truncate 64).zeroExtend 128)] | _ => none
  | 0x0243 => match ins with | [.v128 vn, .v128 vm] => some [.v128 (((vn ||| vm).truncate 64).zeroExtend 128)] | _ => none
  | 0x0288 => match ins with | [.v128 vn, .v128 vm] => some [.v128 (simdUshl8b vn vm)] | _ => none
  | 0x02a8 => match ins with | [.v128 vn, .v128 vm] => some [.v128 (simdUshl4h vn vm)] | _ => none
  | 0x02c8 => match ins with | [.v128 vn, .v128 vm] => some [.v128 (simdUshl2s vn vm)] | _ => none
  | 0x0b48 => match ins with | [.v128 c0, .v128 c1, .v128 c2, .v128 c3] => some [.v128 (simdDeinterleave4_16b 0 c0 c1 c2 c3)] | _ => none
  | 0x0b49 => match ins with | [.v128 c0, .v128 c1, .v128 c2, .v128 c3] => some [.v128 (simdDeinterleave4_16b 1 c0 c1 c2 c3)] | _ => none
  | 0x0b4a => match ins with | [.v128 c0, .v128 c1, .v128 c2, .v128 c3] => some [.v128 (simdDeinterleave4_16b 2 c0 c1 c2 c3)] | _ => none
  | 0x0b4b => match ins with | [.v128 c0, .v128 c1, .v128 c2, .v128 c3] => some [.v128 (simdDeinterleave4_16b 3 c0 c1 c2 c3)] | _ => none
  | 0x1020 => match ins with | [.v128 vn] => some [.v128 (dup4hLow (lane16 vn 0))] | _ => none
  | 0x1027 => match ins with | [.v128 vn] => some [.int .w64 ((lane16 vn 0).zeroExtend 64)] | _ => none
  | 0x1413 => match ins with | [.v128 vd, .int .w64 xn] => some [.v128 (simdIns8 vd 0 (xn.truncate 8))] | _ => none
  | 0x1423 => match ins with | [.v128 vd, .int .w64 xn] => some [.v128 (simdIns16 vd 0 (xn.truncate 16))] | _ => none
  | 0x1433 => match ins with | [.v128 vd, .int .w64 xn] => some [.v128 (simdIns8 vd 1 (xn.truncate 8))] | _ => none
  | 0x1453 => match ins with | [.v128 vd, .int .w64 xn] => some [.v128 (simdIns8 vd 2 (xn.truncate 8))] | _ => none
  | 0x14d3 => match ins with | [.v128 vd, .int .w64 xn] => some [.v128 (simdIns8 vd 6 (xn.truncate 8))] | _ => none
  | 0x1626 => match ins with | [.v128 vd, .v128 vn] => some [.v128 (simdIns16 vd 0 (lane16 vn 3))] | _ => none
  | 0x1634 => match ins with | [.v128 vd, .v128 vn] => some [.v128 (simdIns8 vd 1 (lane8 vn 4))] | _ => none
  | 0x16a6 => match ins with | [.v128 vd, .v128 vn] => some [.v128 (simdIns16 vd 2 (lane16 vn 3))] | _ => none
  | 0x16c4 => match ins with | [.v128 vd, .v128 vn] => some [.v128 (simdIns32 vd 1 (lane32 vn 1))] | _ => none
  | 0x16e2 => match ins with | [.v128 vd, .v128 vn] => some [.v128 (simdIns16 vd 3 (lane16 vn 1))] | _ => none
  | 0x16e6 => match ins with | [.v128 vd, .v128 vn] => some [.v128 (simdIns16 vd 3 (lane16 vn 3))] | _ => none
  | 0x1788 => match ins with | [.v128 vd, .v128 vn] => some [.v128 (simdIns64 vd 1 (lane64 vn 1))] | _ => none
  | 0x17cc => match ins with | [.v128 vd, .v128 vn] => some [.v128 (simdIns32 vd 3 (lane32 vn 3))] | _ => none
  | 0x5114 => match ins with | [.v128 vn] => some [.v128 (simdUshll8h0 vn)] | _ => none
  | _ =>
      if Nat.ble 0x680a id && Nat.ble id 0x6fea && Nat.beq ((id - 0x680a) % 32) 0 then
        match ins with
        | [.v128 vn] => some [.v128 (simdShl2d vn ((id - 0x680a) / 32))]
        | _ => none
      else if Nat.ble 0x7802 id && Nat.ble id 0x7fe2 && Nat.beq ((id - 0x7802) % 32) 0 then
        match ins with
        | [.v128 vd, .v128 vn] => some [.v128 (simdUsra2d vd vn (64 - (id - 0x7802) / 32))]
        | _ => none
      else none

private theorem shl2d_range_eq (id : Nat) (hLo : 0x680a ≤ id) (hHi : id ≤ 0x6fea)
    (hMod : (id - 0x680a) % 32 = 0) (vn : BitVec 128) :
    0x100 ≤ id ∧ arm64RawSimdEval id [.v128 vn] = some [.v128 (simdShl2d vn ((id - 0x680a) / 32))] := by
  have hsh : (id - 0x680a) / 32 < 64 := by omega
  have hid : 0x680a + (id - 0x680a) / 32 * 32 = id := by omega
  have hEv := arm64RawSimdEval_shl2d ((id - 0x680a) / 32) hsh vn
  rw [hid] at hEv
  exact ⟨by omega, hEv⟩

private theorem usra2d_range_eq (id : Nat) (hLo : 0x7802 ≤ id) (hHi : id ≤ 0x7fe2)
    (hMod : (id - 0x7802) % 32 = 0) (vd vn : BitVec 128) :
    0x100 ≤ id ∧ arm64RawSimdEval id [.v128 vd, .v128 vn] =
      some [.v128 (simdUsra2d vd vn (64 - (id - 0x7802) / 32))] := by
  have hk : (id - 0x7802) / 32 < 64 := by omega
  have hid : 0x7802 + (id - 0x7802) / 32 * 32 = id := by omega
  have hEv := arm64RawSimdEval_usra2d ((id - 0x7802) / 32) hk vd vn
  rw [hid] at hEv
  exact ⟨by omega, hEv⟩

/-- Soundness bridge for `evalMlKemRawWave4`, matching `MlKemV5BufSim.evalMlKemRawExt_eq_arm64RawSimdEval`. -/
theorem evalMlKemRawWave4_eq_arm64RawSimdEval (id : RawId) (ins outs : List Val)
    (h : evalMlKemRawWave4 id ins = some outs) :
    0x100 ≤ id ∧ arm64RawSimdEval id ins = some outs := by
  unfold evalMlKemRawWave4 at h; split at h
  case h_26 =>
    split at h
    · rename_i hShl
      simp only [Bool.and_eq_true] at hShl
      split at h <;> cases h
      rename_i vn
      exact shl2d_range_eq _ (Nat.le_of_ble_eq_true hShl.1.1) (Nat.le_of_ble_eq_true hShl.1.2)
        (Nat.eq_of_beq_eq_true hShl.2) vn
    · split at h
      · rename_i _ hUsra
        simp only [Bool.and_eq_true] at hUsra
        split at h <;> cases h
        rename_i vd vn
        exact usra2d_range_eq _ (Nat.le_of_ble_eq_true hUsra.1.1) (Nat.le_of_ble_eq_true hUsra.1.2)
          (Nat.eq_of_beq_eq_true hUsra.2) vd vn
      · cases h
  all_goals ((split at h <;> cases h); refine ⟨by decide, ?_⟩)
  all_goals simp only [
    arm64RawSimdEval_and8b, arm64RawSimdEval_orr8b, arm64RawSimdEval_ushl8b, arm64RawSimdEval_ushl4h,
    arm64RawSimdEval_ushl2s, arm64RawSimdEval_deinterleave4_16b_0, arm64RawSimdEval_deinterleave4_16b_1,
    arm64RawSimdEval_deinterleave4_16b_2, arm64RawSimdEval_deinterleave4_16b_3, arm64RawSimdEval_dup4h_elem0,
    arm64RawSimdEval_umov16_0, arm64RawSimdEval_ins8_0, arm64RawSimdEval_ins16_0, arm64RawSimdEval_ins8_1,
    arm64RawSimdEval_ins8_2, arm64RawSimdEval_ins8_6, arm64RawSimdEval_insElem16_0_3, arm64RawSimdEval_insElem8_1_4,
    arm64RawSimdEval_insElem16_2_3, arm64RawSimdEval_insElem32_1_1, arm64RawSimdEval_insElem16_3_1,
    arm64RawSimdEval_insElem16_3_3, arm64RawSimdEval_insElem64_1_1, arm64RawSimdEval_insElem32_3_3,
    arm64RawSimdEval_ushll8h0]

/-! ## 9. Tier-1 `@[buf_isa_raw]` Steppers -/

section Tier1Steppers

variable {α : Type} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
  {argVars : List VarId} {rest : List PromotedOp} {env : List Val} {regs : RegEnv}
  {k : List Val → RegEnv → FuncM α} {m : BufMem} {Q : α → BufMem → Prop}

@[buf_isa_raw 0x0203] theorem buf_step_isaRaw_and8b {vn vm : BitVec 128} (hIns : envGetList env argVars = [.v128 vn, .v128 vm]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (((vn &&& vm).truncate 64).zeroExtend 128) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x0203 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_and8b vn vm) hCont
@[buf_isa_raw 0x0243] theorem buf_step_isaRaw_orr8b {vn vm : BitVec 128} (hIns : envGetList env argVars = [.v128 vn, .v128 vm]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (((vn ||| vm).truncate 64).zeroExtend 128) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x0243 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_orr8b vn vm) hCont
@[buf_isa_raw 0x0288] theorem buf_step_isaRaw_ushl8b {vn vm : BitVec 128} (hIns : envGetList env argVars = [.v128 vn, .v128 vm]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdUshl8b vn vm) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x0288 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_ushl8b vn vm) hCont
@[buf_isa_raw 0x02a8] theorem buf_step_isaRaw_ushl4h {vn vm : BitVec 128} (hIns : envGetList env argVars = [.v128 vn, .v128 vm]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdUshl4h vn vm) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x02a8 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_ushl4h vn vm) hCont
@[buf_isa_raw 0x02c8] theorem buf_step_isaRaw_ushl2s {vn vm : BitVec 128} (hIns : envGetList env argVars = [.v128 vn, .v128 vm]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdUshl2s vn vm) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x02c8 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_ushl2s vn vm) hCont
@[buf_isa_raw 0x0b48] theorem buf_step_isaRaw_deinterleave4_16b_0 {c0 c1 c2 c3 : BitVec 128} (hIns : envGetList env argVars = [.v128 c0, .v128 c1, .v128 c2, .v128 c3]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdDeinterleave4_16b 0 c0 c1 c2 c3) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x0b48 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_deinterleave4_16b_0 c0 c1 c2 c3) hCont
@[buf_isa_raw 0x0b49] theorem buf_step_isaRaw_deinterleave4_16b_1 {c0 c1 c2 c3 : BitVec 128} (hIns : envGetList env argVars = [.v128 c0, .v128 c1, .v128 c2, .v128 c3]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdDeinterleave4_16b 1 c0 c1 c2 c3) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x0b49 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_deinterleave4_16b_1 c0 c1 c2 c3) hCont
@[buf_isa_raw 0x0b4a] theorem buf_step_isaRaw_deinterleave4_16b_2 {c0 c1 c2 c3 : BitVec 128} (hIns : envGetList env argVars = [.v128 c0, .v128 c1, .v128 c2, .v128 c3]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdDeinterleave4_16b 2 c0 c1 c2 c3) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x0b4a argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_deinterleave4_16b_2 c0 c1 c2 c3) hCont
@[buf_isa_raw 0x0b4b] theorem buf_step_isaRaw_deinterleave4_16b_3 {c0 c1 c2 c3 : BitVec 128} (hIns : envGetList env argVars = [.v128 c0, .v128 c1, .v128 c2, .v128 c3]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdDeinterleave4_16b 3 c0 c1 c2 c3) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x0b4b argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_deinterleave4_16b_3 c0 c1 c2 c3) hCont
@[buf_isa_raw 0x1020] theorem buf_step_isaRaw_dup4h_elem0 {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (dup4hLow (lane16 vn 0)) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x1020 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_dup4h_elem0 vn) hCont
@[buf_isa_raw 0x1027] theorem buf_step_isaRaw_umov16_0 {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.int .w64 ((lane16 vn 0).zeroExtend 64) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x1027 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_umov16_0 vn) hCont
@[buf_isa_raw 0x1413] theorem buf_step_isaRaw_ins8_0 {vd : BitVec 128} {xn : BitVec 64} (hIns : envGetList env argVars = [.v128 vd, .int .w64 xn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdIns8 vd 0 (xn.truncate 8)) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x1413 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_ins8_0 vd xn) hCont
@[buf_isa_raw 0x1423] theorem buf_step_isaRaw_ins16_0 {vd : BitVec 128} {xn : BitVec 64} (hIns : envGetList env argVars = [.v128 vd, .int .w64 xn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdIns16 vd 0 (xn.truncate 16)) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x1423 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_ins16_0 vd xn) hCont
@[buf_isa_raw 0x1433] theorem buf_step_isaRaw_ins8_1 {vd : BitVec 128} {xn : BitVec 64} (hIns : envGetList env argVars = [.v128 vd, .int .w64 xn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdIns8 vd 1 (xn.truncate 8)) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x1433 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_ins8_1 vd xn) hCont
@[buf_isa_raw 0x1453] theorem buf_step_isaRaw_ins8_2 {vd : BitVec 128} {xn : BitVec 64} (hIns : envGetList env argVars = [.v128 vd, .int .w64 xn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdIns8 vd 2 (xn.truncate 8)) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x1453 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_ins8_2 vd xn) hCont
@[buf_isa_raw 0x14d3] theorem buf_step_isaRaw_ins8_6 {vd : BitVec 128} {xn : BitVec 64} (hIns : envGetList env argVars = [.v128 vd, .int .w64 xn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdIns8 vd 6 (xn.truncate 8)) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x14d3 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_ins8_6 vd xn) hCont
@[buf_isa_raw 0x1626] theorem buf_step_isaRaw_insElem16_0_3 {vd vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vd, .v128 vn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdIns16 vd 0 (lane16 vn 3)) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x1626 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_insElem16_0_3 vd vn) hCont
@[buf_isa_raw 0x1634] theorem buf_step_isaRaw_insElem8_1_4 {vd vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vd, .v128 vn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdIns8 vd 1 (lane8 vn 4)) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x1634 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_insElem8_1_4 vd vn) hCont
@[buf_isa_raw 0x16a6] theorem buf_step_isaRaw_insElem16_2_3 {vd vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vd, .v128 vn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdIns16 vd 2 (lane16 vn 3)) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x16a6 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_insElem16_2_3 vd vn) hCont
@[buf_isa_raw 0x16c4] theorem buf_step_isaRaw_insElem32_1_1 {vd vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vd, .v128 vn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdIns32 vd 1 (lane32 vn 1)) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x16c4 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_insElem32_1_1 vd vn) hCont
@[buf_isa_raw 0x16e2] theorem buf_step_isaRaw_insElem16_3_1 {vd vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vd, .v128 vn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdIns16 vd 3 (lane16 vn 1)) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x16e2 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_insElem16_3_1 vd vn) hCont
@[buf_isa_raw 0x16e6] theorem buf_step_isaRaw_insElem16_3_3 {vd vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vd, .v128 vn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdIns16 vd 3 (lane16 vn 3)) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x16e6 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_insElem16_3_3 vd vn) hCont
@[buf_isa_raw 0x1788] theorem buf_step_isaRaw_insElem64_1_1 {vd vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vd, .v128 vn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdIns64 vd 1 (lane64 vn 1)) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x1788 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_insElem64_1_1 vd vn) hCont
@[buf_isa_raw 0x17cc] theorem buf_step_isaRaw_insElem32_3_3 {vd vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vd, .v128 vn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdIns32 vd 3 (lane32 vn 3)) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x17cc argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_insElem32_3_3 vd vn) hCont
@[buf_isa_raw 0x5114] theorem buf_step_isaRaw_ushll8h0 {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdUshll8h0 vn) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x5114 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_ushll8h0 vn) hCont

end Tier1Steppers

/-! ## 10. Exhaustive 72-ID Self-Check -/

private def wave4CheckCases : List (RawId × List Val) :=
  let v0 : Val := .v128 0#128
  let x0 : Val := .int .w64 0#64
  -- 1. Keccak SHL.2D (23 IDs, arity 1)
  [0x684a, 0x686a, 0x68ca, 0x690a, 0x694a, 0x69ca, 0x69ea, 0x6a4a, 0x6a8a, 0x6aaa,
   0x6b2a, 0x6b6a, 0x6b8a, 0x6c8a, 0x6cea, 0x6d2a, 0x6d6a, 0x6d8a, 0x6daa, 0x6eea,
   0x6f0a, 0x6faa, 0x6fca].map (·, [v0]) ++
  -- 2. Keccak USRA.2D (24 IDs, arity 2)
  [0x7822, 0x7842, 0x7862, 0x78c2, 0x7902, 0x7942, 0x79c2, 0x79e2, 0x7a42, 0x7a82,
   0x7aa2, 0x7b22, 0x7b62, 0x7b82, 0x7c82, 0x7ce2, 0x7d22, 0x7d62, 0x7d82, 0x7da2,
   0x7ee2, 0x7f02, 0x7fa2, 0x7fc2].map (·, [v0, v0]) ++
  -- 3. USHLL.8H #0 (1 ID, arity 1)
  [(0x5114, [v0])] ++
  -- 4. CBD2 LD4.16B deinterleave (4 IDs, arity 4)
  [0x0b48, 0x0b49, 0x0b4a, 0x0b4b].map (·, [v0, v0, v0, v0]) ++
  -- 5. SimdThreeSame q=0 64-bit ops (5 IDs, arity 2)
  [0x0203, 0x0243, 0x0288, 0x02a8, 0x02c8].map (·, [v0, v0]) ++
  -- 6. SimdInsDup ops (15 IDs)
  [(0x1020, [v0]), (0x1027, [v0]),
   (0x1413, [v0, x0]), (0x1423, [v0, x0]), (0x1433, [v0, x0]), (0x1453, [v0, x0]), (0x14d3, [v0, x0]),
   (0x1626, [v0, v0]), (0x1634, [v0, v0]), (0x16a6, [v0, v0]), (0x16c4, [v0, v0]),
   (0x16e2, [v0, v0]), (0x16e6, [v0, v0]), (0x1788, [v0, v0]), (0x17cc, [v0, v0])]

example : wave4CheckCases.length = 72 := by decide

example : wave4CheckCases.all (fun p => (evalMlKemRawWave4 p.1 p.2).isSome) = true := by decide

end

end LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SimdBridgesWave4
