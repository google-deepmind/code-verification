/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
public import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.SimdEvalAux
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdPerm
import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SimdBridges
import ProofLib.Arm64.BV.SimdEval
import ProofLib.Arm64.SymExec.BlockChunk

/-! # Companion ProofLib V5 NEON SIMD Bridges for ML-KEM (`MlKemV5SimdBridgesExt`)
Extends `MlKemV5SimdBridges` with `arm64RawSimdEval` bridges and `@[buf_isa_raw]` steppers for
the 6 full NEON ML-KEM functions (`0x0383`/`0x03a3`/`0x03c3` reuse `Arm64RawStep`). -/
set_option autoImplicit false
namespace LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SimdBridgesExt
public section
open Arm64 ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  lane8 lane16 lane32 lane64 pack16x8 pack8x16 pack4x32 pack2x64 dup8x16 dup4hLow ext_lane16 ext_lane32
  lane16_pack8x16 lane32_pack4x32 lane64_pack2x64 lane16_append64_lo lane16_append64_hi lane16_dup4hLow_lt4 lane16_dup4hLow_ge4)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdMls8h simdUshr8h simdSli4s simdSli2d simdCmhs8h simdCmge8h simdRev64_8h
  simdUzp1_8h simdUzp2_8h simdZip1_8h simdZip2_8h simdUmull4s umin16 simdUminv8h)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common (simdAddv8h)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  simdShl4s simdUshr4s dup4x32 dup2x64 simdTbl2_16b simdAddhn4h simdAddhn2_8h simdUmlal4s simdFneg2d
  lane16_zipSimdLanes lane32_zipSimdLanes lane16_mapSimdLanes lane32_mapSimdLanes)
open LibsignalBinary.Proofs.Crypto.MlKem.SimdEval (simdAdd2d simdXtn4h simdShrn4h16 zipSimdLanes_add_2d)
open LibsignalBinary.Proofs.Crypto.MlKem.SimdEvalAux (
  ext_lane64 getLsbD_eq_testBit_toNat getLsbD_0xffff_128 getLsbD_0xffff_64 getLsbD_0xffffffff_128 getLsbD_0xffffffffffffffff_128
  pure_lane16_eq pure_lane32_eq zipSimdLanes_true_64 mapSimdLanes_true_64 lane64_lo_mask lane64_hi_mask or_lo_hi_eq_pack2x64)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdPerm (lane8_pack16x8)
open LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SimdBridges (buf_step_mlkem_simd1)

/-! ## 1. Private Lane & Evaluator Helpers -/
private theorem some_v128_eq {u v : BitVec 128} (h : u = v) : (some [Val.v128 u] : Option (List Val)) = some [Val.v128 v] := by rw [h]
private theorem some_w64_eq {u v : BitVec 64} (h : u = v) : (some [Val.int .w64 u] : Option (List Val)) = some [Val.int .w64 v] := by rw [h]
private theorem pure_lane8_eq (v : BitVec 128) (i : Fin 16) : AtomSep.Pure.lane8 v i.val = lane8 v i := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb; simp [AtomSep.Pure.lane8, lane8, hb, Nat.mul_comm]
private theorem ext_lane8 {u v : BitVec 128} (h : ∀ i : Fin 16, lane8 u i = lane8 v i) : u = v := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simpa [lane8, show k % 8 < 8 by omega, show 8 * (k / 8) + k % 8 = k by omega] using congrArg (fun x => x.getLsbD (k % 8)) (h ⟨k / 8, by omega⟩)
private theorem zip16_pack (vn vm : BitVec 128) (f : BitVec 128 → BitVec 128 → BitVec 128) (g : BitVec 16 → BitVec 16 → BitVec 16)
    (h : ∀ a b : BitVec 16, (f (a.zeroExtend 128) (b.zeroExtend 128)).setWidth 16 = g a b) :
    zipSimdLanes true 16 vn vm f = pack8x16 fun i => g (lane16 vn i) (lane16 vm i) := by apply ext_lane16; intro i; rw [lane16_zipSimdLanes, lane16_pack8x16, h]
private theorem zip32_pack (vn vm : BitVec 128) (f : BitVec 128 → BitVec 128 → BitVec 128) (g : BitVec 32 → BitVec 32 → BitVec 32)
    (h : ∀ a b : BitVec 32, (f (a.zeroExtend 128) (b.zeroExtend 128)).setWidth 32 = g a b) :
    zipSimdLanes true 32 vn vm f = pack4x32 fun i => g (lane32 vn i) (lane32 vm i) := by apply ext_lane32; intro i; rw [lane32_zipSimdLanes, lane32_pack4x32, h]
private theorem map16_pack (vn : BitVec 128) (f : BitVec 128 → BitVec 128) (g : BitVec 16 → BitVec 16)
    (h : ∀ a : BitVec 16, (f (a.zeroExtend 128)).setWidth 16 = g a) :
    mapSimdLanes true 16 vn f = pack8x16 fun i => g (lane16 vn i) := by apply ext_lane16; intro i; rw [lane16_mapSimdLanes, lane16_pack8x16, h]
private theorem map32_pack (vn : BitVec 128) (f : BitVec 128 → BitVec 128) (g : BitVec 32 → BitVec 32)
    (h : ∀ a : BitVec 32, (f (a.zeroExtend 128)).setWidth 32 = g a) :
    mapSimdLanes true 32 vn f = pack4x32 fun i => g (lane32 vn i) := by apply ext_lane32; intro i; rw [lane32_mapSimdLanes, lane32_pack4x32, h]
private theorem mask64_eq_zext (x : BitVec 128) : x &&& 0xffffffffffffffff#128 = (x.setWidth 64).zeroExtend 128 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk; by_cases h64 : k < 64 <;> simp [h64, hk]
private theorem map64_pack (vn : BitVec 128) (f : BitVec 128 → BitVec 128) (g : BitVec 64 → BitVec 64)
    (h : ∀ a : BitVec 64, (f (a.zeroExtend 128)).setWidth 64 = g a) : mapSimdLanes true 64 vn f = pack2x64 fun i => g (lane64 vn i) := by
  rw [mapSimdLanes_true_64, lane64_lo_mask vn, lane64_hi_mask vn, mask64_eq_zext, mask64_eq_zext, h, h, or_lo_hi_eq_pack2x64]; apply ext_lane64 <;> simp [lane64_pack2x64]
private theorem zip64_pack (vn vm : BitVec 128) (f : BitVec 128 → BitVec 128 → BitVec 128) (g : BitVec 64 → BitVec 64 → BitVec 64)
    (h : ∀ a b : BitVec 64, (f (a.zeroExtend 128) (b.zeroExtend 128)).setWidth 64 = g a b) : zipSimdLanes true 64 vn vm f = pack2x64 fun i => g (lane64 vn i) (lane64 vm i) := by
  rw [zipSimdLanes_true_64, lane64_lo_mask vn, lane64_lo_mask vm, lane64_hi_mask vn, lane64_hi_mask vm, mask64_eq_zext, mask64_eq_zext, h, h, or_lo_hi_eq_pack2x64]; apply ext_lane64 <;> simp [lane64_pack2x64]
private theorem getLsbD_low_mask {w : Nat} (sh : Nat) (hsh : sh < w) (k : Nat) (hk : k < w) : ((1#w <<< sh) - 1#w : BitVec w).getLsbD k = decide (k < sh) := by
  rw [getLsbD_eq_testBit_toNat]
  have h1 : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega); have hlt : 2 ^ sh < 2 ^ w := Nat.pow_lt_pow_right (by omega) hsh; have hpos : 1 ≤ 2 ^ sh := Nat.one_le_two_pow
  rw [show ((1#w <<< sh) - 1#w : BitVec w).toNat = 2 ^ sh - 1 by
    rw [BitVec.toNat_sub, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, show 1 <<< sh = 2 ^ sh by simp [Nat.shiftLeft_eq],
        Nat.mod_eq_of_lt hlt, show 2 ^ w - 1 + 2 ^ sh = 2 ^ w + (2 ^ sh - 1) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)], Nat.testBit_two_pow_sub_one]
private theorem extractLsb'_or {n : Nat} (a b : BitVec n) (s w : Nat) : (a ||| b).extractLsb' s w = a.extractLsb' s w ||| b.extractLsb' s w := by apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [hk]
private theorem extractLsb'_zero {n : Nat} (s w : Nat) : (0#n).extractLsb' s w = 0#w := by apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [hk]
private theorem extract_zext_shl {n w : Nat} (x : BitVec w) (k i : Nat) (h : w * i + w ≤ n) :
    (x.zeroExtend n <<< (w * k)).extractLsb' (w * i) w = if i = k then x else 0#w := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb; by_cases hik : i = k
  · subst hik; simp [hb, show ¬(w * i + b < w * i) by omega, show w * i + b < n by omega]
  · by_cases hlt : w * i + b < w * k
    · simp [hik, hb, hlt]
    · have hki : k < i := by by_contra hle; have : w * i + w ≤ w * k := (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left w (by omega)); omega
      have : w * k + w ≤ w * i := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left w hki
      simp [hik, hb, hlt, BitVec.getLsbD_of_ge x _ (show w ≤ w * i + b - w * k by omega)]
private theorem extract_zext_shl' (n w : Nat) (x : BitVec w) (sh k i : Nat) (hsh : sh = w * k) (h : w * i + w ≤ n) :
    (x.zeroExtend n <<< sh).extractLsb' (w * i) w = if i = k then x else 0#w := hsh ▸ extract_zext_shl x k i h
private theorem extract_zext_zero (n w : Nat) (x : BitVec w) (i : Nat) (h : w * i + w ≤ n) :
    (x.zeroExtend n).extractLsb' (w * i) w = if i = 0 then x else 0#w := by simpa using extract_zext_shl (n := n) x 0 i h
private theorem getSimdLane_extract (v : BitVec 128) (w : Nat) (hw : w < 128) (idx : Nat) : getSimdLane v w idx = (v.extractLsb' (w * idx) w).zeroExtend 128 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [getSimdLane, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, getLsbD_low_mask w hw k hk, BitVec.getLsbD_setWidth, hk, decide_true, Bool.true_and]
  by_cases hkw : k < w
  · simp [hkw, Nat.mul_comm w idx]
  · simp [hkw, BitVec.getLsbD_of_ge _ k (show w ≤ k by omega)]
private theorem getSimdLane8_eq (v : BitVec 128) (i : Fin 16) : getSimdLane v 8 i.val = (lane8 v i).zeroExtend 128 := getSimdLane_extract v 8 (by omega) i.val
private theorem getSimdLane16_eq (v : BitVec 128) (i : Fin 8) : getSimdLane v 16 i.val = (lane16 v i).zeroExtend 128 := getSimdLane_extract v 16 (by omega) i.val
private theorem getSimdLane32_eq (v : BitVec 128) (i : Fin 4) : getSimdLane v 32 i.val = (lane32 v i).zeroExtend 128 := getSimdLane_extract v 32 (by omega) i.val
private theorem getSimdLane64_eq (v : BitVec 128) (i : Fin 2) : getSimdLane v 64 i.val = (lane64 v i).zeroExtend 128 := getSimdLane_extract v 64 (by omega) i.val
private theorem getSimdLane16_half (q : Bool) (v : BitVec 128) (i : Fin 4) :
    getSimdLane (if q then v >>> 64 else v) 16 i.val = (lane16 v (if q then ⟨4 + i.val, by omega⟩ else ⟨i.val, by omega⟩)).zeroExtend 128 := by
  rw [getSimdLane_extract _ 16 (by omega)]; congr 1; apply BitVec.eq_of_getLsbD_eq; intro k hk; cases q <;> simp [lane16, hk, show 64 + (16 * i.val + k) = 16 * (4 + i.val) + k by omega]
private theorem shr_and_ffff128 (v : BitVec 128) (k : Nat) (hk : k < 8) (m : Nat) (hm : m = k * 16) :
    (v >>> m) &&& 0xffff#128 = (lane16 v ⟨k, hk⟩).zeroExtend 128 := by subst hm; simpa [getSimdLane, show ((1#128 <<< 16) - 1#128 : BitVec 128) = 0xffff#128 by decide] using getSimdLane16_eq v ⟨k, hk⟩
private theorem simdLaneUInt_zext {w : Nat} (hw : w ≤ 128) (a : BitVec w) (hm : ((1#128 <<< w) - 1#128 : BitVec 128) = (BitVec.allOnes w).zeroExtend 128) :
    simdLaneUInt w (a.zeroExtend 128) = Int.ofNat a.toNat := by
  have hmask : (a.zeroExtend 128 &&& ((1#128 <<< w) - 1#128)) = a.zeroExtend 128 := by
    rw [hm]; apply BitVec.eq_of_getLsbD_eq; intro k hk; by_cases hkw : k < w
    · simp [hk, hkw]
    · simp [hk, hkw, BitVec.getLsbD_of_ge a k (by omega)]
  simp only [simdLaneUInt, hmask, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by omega) hw))]
private theorem setWidth32_ofInt128 (z : Int) : (BitVec.ofInt 128 z).setWidth 32 = BitVec.ofInt 32 z := by apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofInt, BitVec.toNat_ofInt]; omega
private theorem ofInt32_ofNat_mul (a b : BitVec 16) : BitVec.ofInt 32 (Int.ofNat a.toNat * Int.ofNat b.toNat) = a.zeroExtend 32 * b.zeroExtend 32 := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofInt, BitVec.toNat_mul, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans a.isLt (by decide : 2 ^ 16 < 2 ^ 32)), Nat.mod_eq_of_lt (Nat.lt_trans b.isLt (by decide : 2 ^ 16 < 2 ^ 32))]; rfl
private theorem foldl4_16_lane (g : Nat → BitVec 64) (f : Fin 4 → BitVec 16) (hg : ∀ i : Fin 4, g i.val = (f i).zeroExtend 64) (j : Fin 4) :
    ((List.range 4).foldl (fun acc e => acc ||| (g e <<< (e * 16))) 0#64).extractLsb' (16 * j.val) 16 = f j := by
  rw [show List.range 4 = [0, 1, 2, 3] by decide]; simp only [List.foldl_cons, List.foldl_nil, hg ⟨0, by omega⟩, hg ⟨1, by omega⟩, hg ⟨2, by omega⟩, hg ⟨3, by omega⟩,
    extractLsb'_or, extractLsb'_zero, extract_zext_shl' 64 16 _ 0 0 j.val rfl (by omega), extract_zext_shl' 64 16 _ 16 1 j.val rfl (by omega),
    extract_zext_shl' 64 16 _ 32 2 j.val rfl (by omega), extract_zext_shl' 64 16 _ 48 3 j.val rfl (by omega)]; fin_cases j <;> simp
private theorem foldl4_16_low (g : Nat → BitVec 64) (f : Fin 4 → BitVec 16) (hg : ∀ i : Fin 4, g i.val = (f i).zeroExtend 64) :
    ((List.range 4).foldl (fun acc e => acc ||| (g e <<< (e * 16))) 0#64).zeroExtend 128 = pack8x16 fun i => if h : i.val < 4 then f ⟨i.val, h⟩ else 0#16 := by
  apply ext_lane16; intro i; rw [lane16_pack8x16]; by_cases h4 : i.val < 4
  · rw [show lane16 (((List.range 4).foldl (fun acc e => acc ||| (g e <<< (e * 16))) 0#64).zeroExtend 128) i =
        ((List.range 4).foldl (fun acc e => acc ||| (g e <<< (e * 16))) 0#64).extractLsb' (16 * i.val) 16 by apply BitVec.eq_of_getLsbD_eq; intro b hb; simp [lane16, hb, show 16 * i.val + b < 64 by omega, show 16 * i.val + b < 128 by omega], foldl4_16_lane g f hg ⟨i.val, h4⟩]; simp [h4]
  · simp only [h4, ↓reduceDIte]; apply BitVec.eq_of_getLsbD_eq; intro b hb; simp [lane16, hb, BitVec.getLsbD_of_ge ((List.range 4).foldl (fun acc e => acc ||| (g e <<< (e * 16))) 0#64) (16 * i.val + b) (by omega)]
private theorem foldl4_16_high (vd : BitVec 128) (g : Nat → BitVec 64) (f : Fin 4 → BitVec 16) (hg : ∀ i : Fin 4, g i.val = (f i).zeroExtend 64) :
    ((List.range 4).foldl (fun acc e => acc ||| (g e <<< (e * 16))) 0#64) ++ vd.truncate 64 = pack8x16 fun i => if h : i.val < 4 then lane16 vd i else f ⟨i.val - 4, by omega⟩ := by
  apply ext_lane16; intro i; rw [lane16_pack8x16]; by_cases h4 : i.val < 4
  · rw [lane16_append64_lo _ _ i h4]; simp only [h4, ↓reduceDIte]; apply BitVec.eq_of_getLsbD_eq; intro b hb; simp [lane16, hb, show 16 * i.val + b < 64 by omega]
  · rw [lane16_append64_hi _ _ i (by omega)]; simp only [h4, ↓reduceDIte]; exact foldl4_16_lane g f hg ⟨i.val - 4, by omega⟩
private theorem addhn_lane (vn vm : BitVec 128) (i : Fin 4) :
    (((intToSimdLane 32 (simdLaneUInt 32 (getSimdLane vn 32 i.val) + simdLaneUInt 32 (getSimdLane vm 32 i.val) + 0)) >>> 16).truncate 64 &&& 0xffff#64) =
      (((lane32 vn i + lane32 vm i) >>> 16).truncate 16).zeroExtend 64 := by
  rw [Int.add_zero, getSimdLane32_eq vn i, getSimdLane32_eq vm i, simdLaneUInt_zext (by omega) _ (by decide), simdLaneUInt_zext (by omega) _ (by decide)]
  rw [show intToSimdLane 32 (Int.ofNat (lane32 vn i).toNat + Int.ofNat (lane32 vm i).toNat) = (lane32 vn i + lane32 vm i).zeroExtend 128 by
    have hmask : intToSimdLane 32 (Int.ofNat (lane32 vn i).toNat + Int.ofNat (lane32 vm i).toNat) = (BitVec.ofInt 32 (Int.ofNat (lane32 vn i).toNat + Int.ofNat (lane32 vm i).toNat)).zeroExtend 128 := by
      apply BitVec.eq_of_getLsbD_eq; intro k hk; by_cases hk32 : k < 32
      · simp [intToSimdLane, hk32, hk, ← setWidth32_ofInt128]
      · simp [intToSimdLane, getLsbD_0xffffffff_128, hk32, BitVec.getLsbD_of_ge _ k (show 32 ≤ k by omega)]
    rw [hmask]; rfl]
  apply BitVec.eq_of_getLsbD_eq; intro k hk; by_cases hk16 : k < 16
  · simp [hk16, hk, show k + 16 < 128 by omega, Nat.add_comm]
  · simp [getLsbD_0xffff_64, hk16, BitVec.getLsbD_of_ge _ k (show 16 ≤ k by omega)]

/-! ## 2. `arm64RawSimdEval` Bridge Theorems -/
theorem arm64RawSimdEval_v128ToScalar_w8 (v : BitVec 128) : arm64RawSimdEval 0x0104 [.v128 v] = some [.int .w8 (v.truncate 8)] := rfl
theorem arm64RawSimdEval_v128ToScalar_w16 (v : BitVec 128) : arm64RawSimdEval 0x0105 [.v128 v] = some [.int .w16 (v.truncate 16)] := rfl
theorem arm64RawSimdEval_v128ToScalar_w32 (v : BitVec 128) : arm64RawSimdEval 0x0106 [.v128 v] = some [.int .w32 (v.truncate 32)] := rfl
theorem arm64RawSimdEval_v128ToScalar_w64 (v : BitVec 128) : arm64RawSimdEval 0x0107 [.v128 v] = some [.int .w64 (v.truncate 64)] := rfl
theorem arm64RawSimdEval_fmovXFromD (vn : BitVec 128) : arm64RawSimdEval 0x0111 [.v128 vn] = some [.int .w64 (vn.truncate 64)] := rfl
theorem arm64RawSimdEval_simdReplicate_2d (v : BitVec 64) : arm64RawSimdEval 0x0137 [.int .w64 v] = some [.v128 (dup2x64 v)] := by
  unfold arm64RawSimdEval; rw [show SimdRawKey.ofRawId? 0x0137 = some (.simdReplicate true 3#2) by decide]
  dsimp only [simdReplicateVal, MemWidth.ofBits, MemWidth.bytes]; exact some_v128_eq (map64_pack 0#128 _ (fun _ => v) fun _ => by simp)
theorem arm64RawSimdEval_eor16b (vn vm : BitVec 128) : arm64RawSimdEval 0x0383 [.v128 vn, .v128 vm] = some [.v128 (vn ^^^ vm)] := rfl
theorem arm64RawSimdEval_bsl16b (vd vn vm : BitVec 128) : arm64RawSimdEval 0x03a3 [.v128 vd, .v128 vn, .v128 vm] = some [.v128 (((vn ^^^ vm) &&& vd) ^^^ vm)] := rfl
theorem arm64RawSimdEval_bit16b (vd vn vm : BitVec 128) : arm64RawSimdEval 0x03c3 [.v128 vd, .v128 vn, .v128 vm] = some [.v128 (vd ^^^ ((vd ^^^ vn) &&& vm))] := rfl

private theorem evalThreeSame_eq {r : RawId} (u : Bool) (sz : BitVec 2) (opc : BitVec 5) {vn vm out : BitVec 128}
    (hk : SimdRawKey.ofRawId? r = some (.threeSame true u sz opc)) (h5 : (opc == 5#5) = false) (hv : simdThreeSameValid true u sz opc = true)
    (hrd : simdThreeSameReadsRd u sz opc = false) (heq : evalSimdThreeSameVal true u sz opc 0#128 vn vm = some out) :
    arm64RawSimdEval r [.v128 vn, .v128 vm] = some [.v128 out] := by unfold arm64RawSimdEval; rw [hk]; simp only [h5, hv, hrd, Bool.false_eq_true, ↓reduceIte, heq, Option.map_some]
theorem arm64RawSimdEval_add2d (vn vm : BitVec 128) : arm64RawSimdEval 0x0370 [.v128 vn, .v128 vm] = some [.v128 (simdAdd2d vn vm)] :=
  evalThreeSame_eq false 3#2 16#5 (by decide) (by decide) (by decide) (by decide) <| by
    simp only [evalSimdThreeSameVal, show (8 <<< (3#2).toNat) = 64 by decide, show (16#5 == 3#5) = false by decide,
      show (3#2 == 3#2 && !true) = false by decide, show (16#5 == 16#5) = true by decide, Bool.false_eq_true, ↓reduceIte, zipSimdLanes_add_2d]
theorem arm64RawSimdEval_cmhs8h (vn vm : BitVec 128) : arm64RawSimdEval 0x03a7 [.v128 vn, .v128 vm] = some [.v128 (simdCmhs8h vn vm)] :=
  evalThreeSame_eq true 1#2 7#5 (by decide) (by decide) (by decide) (by decide) <| by
    simp only [evalSimdThreeSameVal, show (8 <<< (1#2).toNat) = 16 by decide, show (1#128 <<< 16) - 1#128 = (0xffff#128 : BitVec 128) by decide,
      show (7#5 == 3#5) = false by decide, show (1#2 == 3#2 && !true) = false by decide, show (7#5 == 16#5) = false by decide,
      show (7#5 == 17#5) = false by decide, show (7#5 == 7#5) = true by decide, Bool.false_eq_true, ↓reduceIte]
    refine congrArg some (zip16_pack vn vm _ (fun a b => if b.toNat ≤ a.toNat then 0xffff#16 else 0#16) fun a b => ?_)
    rw [show BitVec.ule (b.zeroExtend 128) (a.zeroExtend 128) = decide (b.toNat ≤ a.toNat) by
      rw [BitVec.ule, BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans a.isLt (by decide : 2 ^ 16 < 2 ^ 128)), Nat.mod_eq_of_lt (Nat.lt_trans b.isLt (by decide : 2 ^ 16 < 2 ^ 128))]]
    by_cases h : b.toNat ≤ a.toNat <;> simp [h]
theorem arm64RawSimdEval_cmge8h (vn vm : BitVec 128) : arm64RawSimdEval 0x0327 [.v128 vn, .v128 vm] = some [.v128 (simdCmge8h vn vm)] :=
  evalThreeSame_eq false 1#2 7#5 (by decide) (by decide) (by decide) (by decide) <| by
    simp only [evalSimdThreeSameVal, show (8 <<< (1#2).toNat) = 16 by decide, show (1#128 <<< 16) - 1#128 = (0xffff#128 : BitVec 128) by decide,
      show (1#128 <<< (16 - 1)) = (0x8000#128 : BitVec 128) by decide, show (7#5 == 3#5) = false by decide, show (1#2 == 3#2 && !true) = false by decide,
      show (7#5 == 16#5) = false by decide, show (7#5 == 17#5) = false by decide, show (7#5 == 7#5) = true by decide, Bool.false_eq_true, ↓reduceIte]
    refine congrArg some (zip16_pack vn vm _ (fun a b => if b.toInt ≤ a.toInt then 0xffff#16 else 0#16) fun a b => ?_)
    have hflip : ∀ x : BitVec 16, ((x.zeroExtend 128 ^^^ 0x8000#128).toNat : Int) = x.toInt + 32768 := fun x => by
      have h1 : x.zeroExtend 128 ^^^ 0x8000#128 = (x ^^^ 0x8000#16).zeroExtend 128 := by
        rw [show (0x8000#128 : BitVec 128) = (0x8000#16).zeroExtend 128 by decide]; apply BitVec.eq_of_getLsbD_eq; intro k hk
        by_cases hk16 : k < 16
        · simp [hk, hk16]
        · simp [hk, BitVec.getLsbD_of_ge _ k (show 16 ≤ k by omega)]
      rw [h1, show x ^^^ 0x8000#16 = x + 0x8000#16 by bv_solve, BitVec.toNat_setWidth,
          Nat.mod_eq_of_lt (Nat.lt_trans (x + 0x8000#16).isLt (by decide : 2 ^ 16 < 2 ^ 128)), BitVec.toNat_add, BitVec.toInt_eq_msb_cond, BitVec.msb_eq_toNat]
      have := x.isLt; by_cases h32 : 32768 ≤ x.toNat <;> simp only [show (2 ^ (16 - 1) : Nat) = 32768 by decide, show (0x8000#16).toNat = 32768 by decide, show (2 ^ 16 : Nat) = 65536 by decide, h32, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] <;> omega
    have ha := hflip a; have hb := hflip b
    rw [show BitVec.ule (b.zeroExtend 128 ^^^ 0x8000#128) (a.zeroExtend 128 ^^^ 0x8000#128) = decide (b.toInt ≤ a.toInt) by rw [BitVec.ule]; simp only [show (b.zeroExtend 128 ^^^ 0x8000#128).toNat ≤ (a.zeroExtend 128 ^^^ 0x8000#128).toNat ↔ b.toInt ≤ a.toInt by omega]]
    by_cases h : b.toInt ≤ a.toInt <;> simp [h]
theorem arm64RawSimdEval_mls8h (vd vn vm : BitVec 128) : arm64RawSimdEval 0x03b2 [.v128 vd, .v128 vn, .v128 vm] = some [.v128 (simdMls8h vd vn vm)] := by
  unfold arm64RawSimdEval; rw [show SimdRawKey.ofRawId? 0x03b2 = some (.threeSame true true 1#2 18#5) by decide]
  simp only [simdThreeSameValid, simdThreeSameReadsRd, evalSimdThreeSameVal, evalSimdThreeSameExt, show (8 <<< (1#2).toNat) = 16 by decide, ↓reduceIte, Except.toOption, Option.map]
  refine some_v128_eq ?_; apply ext_lane16; intro i; rw [lane16_zipSimdLanes, lane16_zipSimdLanes]; simp only [simdMls8h, lane16_pack8x16]
  rw [AtomSep.BV.bv_setWidth_sub_of_le _ _ (by omega), BitVec.setWidth_setWidth_of_le _ (by omega), BitVec.setWidth_setWidth_of_le _ (by omega), BitVec.setWidth_mul _ _ (by omega)]; simp

theorem arm64RawSimdEval_xtn4h (vn : BitVec 128) : arm64RawSimdEval 0x0432 [.v128 vn] = some [.v128 (simdXtn4h vn)] := by
  unfold arm64RawSimdEval; rw [show SimdRawKey.ofRawId? 0x0432 = some (.twoRegMisc false false 1#2 18#5) by decide]
  simp only [simdTwoRegMiscValid, simdTwoRegMiscReadsRd, evalSimdTwoRegMiscVal, evalSimdTwoRegMiscExt, narrowSimdLanes,
    show (8 <<< (1#2).toNat) = 16 by decide, show (2 * 16 : Nat) = 32 by decide, show (64 / 16 : Nat) = 4 by decide,
    show (1#64 <<< 16) - 1#64 = (0xffff#64 : BitVec 64) by decide, Bool.false_eq_true, ↓reduceIte, Except.toOption, Option.map]
  refine some_v128_eq (foldl4_16_low (fun j => (getSimdLane vn 32 j).truncate 64 &&& 0xffff#64) (fun i => (lane32 vn i).truncate 16) fun i => ?_)
  rw [getSimdLane32_eq vn i]; apply BitVec.eq_of_getLsbD_eq; intro k hk; by_cases hk16 : k < 16
  · simp [hk16, hk, show k < 32 by omega]
  · simp [getLsbD_0xffff_64, hk16, BitVec.getLsbD_of_ge _ k (show 16 ≤ k by omega)]
theorem arm64RawSimdEval_rev64_8h (vn : BitVec 128) : arm64RawSimdEval 0x0520 [.v128 vn] = some [.v128 (simdRev64_8h vn)] := by
  unfold arm64RawSimdEval; rw [show SimdRawKey.ofRawId? 0x0520 = some (.twoRegMisc true false 1#2 0#5) by decide]
  simp only [simdTwoRegMiscValid, simdTwoRegMiscReadsRd, evalSimdTwoRegMiscVal, show (8 <<< (1#2).toNat) = 16 by decide, show (64 / 16 : Nat) = 4 by decide, show (1#64 <<< 16) - 1#64 = (0xffff#64 : BitVec 64) by decide, ↓reduceIte, Option.map]
  have hrev : ∀ (d : BitVec 64) (j : Fin 4), (Id.run do
      let mut acc : BitVec 64 := 0#64
      for i in [0:4] do acc := acc ||| (((d >>> (i * 16)) &&& 0xffff#64) <<< ((4 - 1 - i) * 16))
      return acc).extractLsb' (16 * j.val) 16 = d.extractLsb' (16 * (3 - j.val)) 16 := fun d j => by
    have hfold : (Id.run do
        let mut acc : BitVec 64 := 0#64
        for i in [0:4] do acc := acc ||| (((d >>> (i * 16)) &&& 0xffff#64) <<< ((4 - 1 - i) * 16))
        return acc) = (((0#64 ||| ((d &&& 0xffff#64) <<< 48)) ||| (((d >>> 16) &&& 0xffff#64) <<< 32)) ||| (((d >>> 32) &&& 0xffff#64) <<< 16)) ||| ((d >>> 48) &&& 0xffff#64) := by simp [Id.run, List.range', Pure.pure, Bind.bind]
    have he (k : Nat) : (d >>> (16 * k)) &&& 0xffff#64 = (d.extractLsb' (16 * k) 16).zeroExtend 64 := by apply BitVec.eq_of_getLsbD_eq; intro b hb; by_cases h16 : b < 16 <;> simp [h16, hb, Nat.add_comm]
    rw [hfold, show d &&& 0xffff#64 = (d >>> (16 * 0)) &&& 0xffff#64 by simp, he 0, he 1, he 2, he 3, extractLsb'_or, extractLsb'_or, extractLsb'_or, extractLsb'_or, extractLsb'_zero,
        extract_zext_shl' 64 16 _ 48 3 j.val rfl (by omega), extract_zext_shl' 64 16 _ 32 2 j.val rfl (by omega), extract_zext_shl' 64 16 _ 16 1 j.val rfl (by omega), extract_zext_zero 64 16 _ j.val (by omega)]; fin_cases j <;> simp
  refine some_v128_eq ?_; apply ext_lane16; intro i; simp only [simdRev64_8h, lane16_pack8x16]; by_cases h4 : i.val < 4
  · rw [lane16_append64_lo _ _ i h4, hrev _ ⟨i.val, h4⟩]; apply BitVec.eq_of_getLsbD_eq; intro b hb; simp [lane16, hb, show 16 * (3 - i.val) + b < 64 by omega, show (i.val / 4) * 4 + (3 - i.val % 4) = 3 - i.val by omega]
  · rw [lane16_append64_hi _ _ i (by omega), hrev _ ⟨i.val - 4, by omega⟩]; apply BitVec.eq_of_getLsbD_eq; intro b hb; simp [lane16, hb, show 16 * (3 - (i.val - 4)) + b < 64 by omega, show 64 + (16 * (3 - (i.val - 4)) + b) = 16 * ((i.val / 4) * 4 + (3 - i.val % 4)) + b by omega]
theorem arm64RawSimdEval_fneg2d (vn : BitVec 128) : arm64RawSimdEval 0x05ef [.v128 vn] = some [.v128 (simdFneg2d vn)] := by
  unfold arm64RawSimdEval; rw [show SimdRawKey.ofRawId? 0x05ef = some (.twoRegMisc true true 3#2 15#5) by decide]
  simp only [simdTwoRegMiscValid, simdTwoRegMiscReadsRd, evalSimdTwoRegMiscVal, evalSimdTwoRegMiscExt, show (8 <<< (3#2).toNat) = 64 by decide, show (1#128 <<< (64 - 1)) = (0x8000000000000000#128 : BitVec 128) by decide, ↓reduceIte, Except.toOption, Option.map]
  exact some_v128_eq (map64_pack vn _ (fun a => a ^^^ 0x8000000000000000#64) fun a => by rw [show (0x8000000000000000#128 : BitVec 128) = (0x8000000000000000#64).zeroExtend 128 by decide]; apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [hk])
theorem arm64RawSimdEval_addv8h (vn : BitVec 128) : arm64RawSimdEval 0x073b [.v128 vn] = some [.v128 ((simdAddv8h vn).zeroExtend 128)] := by
  unfold arm64RawSimdEval; rw [show SimdRawKey.ofRawId? 0x073b = some (.acrossLanes true false 1#2 27#5) by decide]
  simp only [simdAcrossLanesValid, evalSimdAcrossLanesVal, show (8 <<< (1#2).toNat) = 16 by decide, show (128 / 16 : Nat) = 8 by decide, show (1#128 <<< 16) - 1#128 = (0xffff#128 : BitVec 128) by decide, show (27#5 == 3#5) = false by decide, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Option.map]
  refine some_v128_eq ?_
  have htot : Id.run (do
      let mut acc : BitVec 128 := 0#128
      for i in [0:8] do acc := acc + ((vn >>> (i * 16)) &&& 0xffff#128)
      return acc) = (vn &&& 0xffff#128) + ((vn >>> 16) &&& 0xffff#128) + ((vn >>> 32) &&& 0xffff#128) + ((vn >>> 48) &&& 0xffff#128) + ((vn >>> 64) &&& 0xffff#128) + ((vn >>> 80) &&& 0xffff#128) + ((vn >>> 96) &&& 0xffff#128) + ((vn >>> 112) &&& 0xffff#128) := by simp [Id.run, List.range', Pure.pure, Bind.bind]
  have hand : ∀ x : BitVec 128, x &&& 0xffff#128 = (x.setWidth 16).zeroExtend 128 := fun x => by apply BitVec.eq_of_getLsbD_eq; intro k hk; by_cases hk16 : k < 16 <;> simp [hk16, hk]
  have hz16 : ∀ a : BitVec 16, (a.zeroExtend 128).setWidth 16 = a := fun a => by simp
  rw [htot, hand]; repeat rw [BitVec.setWidth_add _ _ (by omega)]
  rw [show vn &&& 0xffff#128 = (lane16 vn 0).zeroExtend 128 by simpa using shr_and_ffff128 vn 0 (by omega) 0 rfl, shr_and_ffff128 vn 1 (by omega) 16 rfl, shr_and_ffff128 vn 2 (by omega) 32 rfl, shr_and_ffff128 vn 3 (by omega) 48 rfl, shr_and_ffff128 vn 4 (by omega) 64 rfl, shr_and_ffff128 vn 5 (by omega) 80 rfl, shr_and_ffff128 vn 6 (by omega) 96 rfl, shr_and_ffff128 vn 7 (by omega) 112 rfl, simdAddv8h]; simp only [hz16, BitVec.add_assoc]; rfl
private def umin128Step (cur x : BitVec 128) : BitVec 128 := if BitVec.ult x cur then x else cur
private theorem yield_umin128Step (c x : BitVec 128) [Decidable (BitVec.ult x c = true)] :
    (if BitVec.ult x c = true then ForInStep.yield x else ForInStep.yield c) = ForInStep.yield (umin128Step c x) := by dsimp only [umin128Step]; by_cases h : BitVec.ult x c = true <;> simp [h]
theorem arm64RawSimdEval_uminv8h (vn : BitVec 128) : arm64RawSimdEval 0x07ba [.v128 vn] = some [.v128 ((simdUminv8h vn).zeroExtend 128)] := by
  unfold arm64RawSimdEval; rw [show SimdRawKey.ofRawId? 0x07ba = some (.acrossLanes true true 1#2 26#5) by decide]
  simp only [simdAcrossLanesValid, evalSimdAcrossLanesVal, show (8 <<< (1#2).toNat) = 16 by decide, show (128 / 16 : Nat) = 8 by decide, show (1#128 <<< 16) - 1#128 = (0xffff#128 : BitVec 128) by decide, show (26#5 == 26#5) = true by decide, ↓reduceIte, Option.map]
  refine some_v128_eq ?_
  have hstep : ∀ a b : BitVec 16, umin128Step (a.zeroExtend 128) (b.zeroExtend 128) = (umin16 a b).zeroExtend 128 := fun a b => by
    simp only [umin128Step, umin16]; rw [show BitVec.ult (b.zeroExtend 128) (a.zeroExtend 128) = decide (b.toNat < a.toNat) by rw [BitVec.ult, BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans a.isLt (by decide : 2 ^ 16 < 2 ^ 128)), Nat.mod_eq_of_lt (Nat.lt_trans b.isLt (by decide : 2 ^ 16 < 2 ^ 128))]]; by_cases h : a.toNat ≤ b.toNat <;> simp [h, show (b.toNat < a.toNat) ↔ ¬(a.toNat ≤ b.toNat) by omega]
  have hfor : Id.run (do
      let mut cur : BitVec 128 := vn &&& 0xffff#128
      for i in [1:8] do
        let lane := (vn >>> (i * 16)) &&& 0xffff#128
        if BitVec.ult lane cur then cur := lane
      return cur) = umin128Step (umin128Step (umin128Step (umin128Step (umin128Step (umin128Step (umin128Step (vn &&& 0xffff#128) ((vn >>> 16) &&& 0xffff#128)) ((vn >>> 32) &&& 0xffff#128)) ((vn >>> 48) &&& 0xffff#128)) ((vn >>> 64) &&& 0xffff#128)) ((vn >>> 80) &&& 0xffff#128)) ((vn >>> 96) &&& 0xffff#128)) ((vn >>> 112) &&& 0xffff#128) := by
    simp [Id.run, List.range', Pure.pure, Bind.bind]; (iterate 6 (rw [yield_umin128Step]; dsimp only)); rw [yield_umin128Step]
  have hassoc : ∀ a b c : BitVec 16, umin16 (umin16 a b) c = umin16 a (umin16 b c) := fun a b c => by simp only [umin16]; by_cases h1 : a.toNat ≤ b.toNat <;> by_cases h2 : b.toNat ≤ c.toNat <;> by_cases h3 : a.toNat ≤ c.toNat <;> simp [h1, h2, h3] <;> (apply BitVec.eq_of_toNat_eq; omega)
  rw [hfor, show vn &&& 0xffff#128 = (lane16 vn 0).zeroExtend 128 by simpa using shr_and_ffff128 vn 0 (by omega) 0 rfl, shr_and_ffff128 vn 1 (by omega) 16 rfl, hstep, shr_and_ffff128 vn 2 (by omega) 32 rfl, hstep, shr_and_ffff128 vn 3 (by omega) 48 rfl, hstep, shr_and_ffff128 vn 4 (by omega) 64 rfl, hstep, shr_and_ffff128 vn 5 (by omega) 80 rfl, hstep, shr_and_ffff128 vn 6 (by omega) 96 rfl, hstep, shr_and_ffff128 vn 7 (by omega) 112 rfl, hstep, simdUminv8h]; refine congrArg (BitVec.zeroExtend 128) ?_; simp only [hassoc]; rfl

private theorem evalPermute_eq {r : RawId} (q : Bool) (size : BitVec 2) (opc : BitVec 3) {vn vm out : BitVec 128}
    (hk : SimdRawKey.ofRawId? r = some (.permute q size opc)) (hv : simdPermuteValid q size opc = true) (heq : AtomSep.evalSimdPermuteVal q size opc vn vm = out) :
    arm64RawSimdEval r [.v128 vn, .v128 vm] = some [.v128 out] := by unfold arm64RawSimdEval; rw [hk]; simp only [hv, ↓reduceIte, heq]
theorem arm64RawSimdEval_uzp1_8h (vn vm : BitVec 128) : arm64RawSimdEval 0x0829 [.v128 vn, .v128 vm] = some [.v128 (simdUzp1_8h vn vm)] :=
  evalPermute_eq true 1#2 1#3 (by decide) (by decide) <| by rw [AtomSep.evalSimdPermuteVal_uzp1_8h]; apply ext_lane16; intro ⟨v, hv⟩; rw [← pure_lane16_eq _ hv, AtomSep.Pure.lane16_uzp1 vn vm hv]; simp only [simdUzp1_8h, lane16_pack8x16]; rcases v with _ | _ | _ | _ | _ | _ | _ | _ | v <;> first | omega | simp [pure_lane16_eq]
theorem arm64RawSimdEval_uzp2_8h (vn vm : BitVec 128) : arm64RawSimdEval 0x082d [.v128 vn, .v128 vm] = some [.v128 (simdUzp2_8h vn vm)] :=
  evalPermute_eq true 1#2 5#3 (by decide) (by decide) <| by rw [AtomSep.evalSimdPermuteVal_uzp2_8h]; apply ext_lane16; intro ⟨v, hv⟩; rw [← pure_lane16_eq _ hv, AtomSep.Pure.lane16_uzp2 vn vm hv]; simp only [simdUzp2_8h, lane16_pack8x16]; rcases v with _ | _ | _ | _ | _ | _ | _ | _ | v <;> first | omega | simp [pure_lane16_eq]
private theorem pure_zip1_8h_eq (vn vm : BitVec 128) : AtomSep.Pure.simdZip1_16 vn vm = simdZip1_8h vn vm := by
  apply ext_lane16; intro ⟨v, hv⟩; rw [← pure_lane16_eq _ hv, AtomSep.Pure.lane16_zip1 vn vm hv]; simp only [simdZip1_8h, lane16_pack8x16]; rcases v with _ | _ | _ | _ | _ | _ | _ | _ | v <;> first | omega | simp [pure_lane16_eq]
theorem arm64RawSimdEval_zip1_8h (vn vm : BitVec 128) : arm64RawSimdEval 0x082b [.v128 vn, .v128 vm] = some [.v128 (simdZip1_8h vn vm)] :=
  evalPermute_eq true 1#2 3#3 (by decide) (by decide) (by rw [AtomSep.evalSimdPermuteVal_zip1_8h, pure_zip1_8h_eq])
theorem arm64RawSimdEval_zip2_8h (vn vm : BitVec 128) : arm64RawSimdEval 0x082f [.v128 vn, .v128 vm] = some [.v128 (simdZip2_8h vn vm)] :=
  evalPermute_eq true 1#2 7#3 (by decide) (by decide) <| by rw [AtomSep.evalSimdPermuteVal_zip2_8h]; apply ext_lane16; intro ⟨v, hv⟩; rw [← pure_lane16_eq _ hv, AtomSep.Pure.lane16_zip2 vn vm hv]; simp only [simdZip2_8h, lane16_pack8x16]; rcases v with _ | _ | _ | _ | _ | _ | _ | _ | v <;> first | omega | simp [pure_lane16_eq]
theorem arm64RawSimdEval_uzp1_8b (vn vm : BitVec 128) :
    arm64RawSimdEval 0x0801 [.v128 vn, .v128 vm] = some [.v128 (pack16x8 fun i => if h : i.val < 4 then lane8 vn ⟨2 * i.val, by omega⟩ else if h2 : i.val < 8 then lane8 vm ⟨2 * (i.val - 4), by omega⟩ else 0#8)] :=
  evalPermute_eq false 0#2 1#3 (by decide) (by decide) <| by
    rw [show AtomSep.evalSimdPermuteVal false 0#2 1#3 vn vm = (((0#128 ||| getSimdLane vn 8 0 <<< 0 ||| getSimdLane vm 8 0 <<< 32) ||| getSimdLane vn 8 2 <<< 8 ||| getSimdLane vm 8 2 <<< 40) ||| getSimdLane vn 8 4 <<< 16 ||| getSimdLane vm 8 4 <<< 48) ||| getSimdLane vn 8 6 <<< 24 ||| getSimdLane vm 8 6 <<< 56 from rfl]
    apply ext_lane8; intro i; rw [lane8_pack16x8]; conv_lhs => rw [lane8]
    rw [getSimdLane8_eq vn ⟨0, by omega⟩, getSimdLane8_eq vm ⟨0, by omega⟩, getSimdLane8_eq vn ⟨2, by omega⟩, getSimdLane8_eq vm ⟨2, by omega⟩, getSimdLane8_eq vn ⟨4, by omega⟩, getSimdLane8_eq vm ⟨4, by omega⟩, getSimdLane8_eq vn ⟨6, by omega⟩, getSimdLane8_eq vm ⟨6, by omega⟩]
    simp only [extractLsb'_or, extractLsb'_zero, extract_zext_shl' 128 8 _ 0 0 i.val rfl (by omega), extract_zext_shl' 128 8 _ 32 4 i.val rfl (by omega), extract_zext_shl' 128 8 _ 8 1 i.val rfl (by omega), extract_zext_shl' 128 8 _ 40 5 i.val rfl (by omega), extract_zext_shl' 128 8 _ 16 2 i.val rfl (by omega), extract_zext_shl' 128 8 _ 48 6 i.val rfl (by omega), extract_zext_shl' 128 8 _ 24 3 i.val rfl (by omega), extract_zext_shl' 128 8 _ 56 7 i.val rfl (by omega)]; fin_cases i <;> simp
theorem arm64RawSimdEval_zip1_4h (vn vm : BitVec 128) : arm64RawSimdEval 0x080b [.v128 vn, .v128 vm] = some [.v128 (((simdZip1_8h vn vm).truncate 64).zeroExtend 128)] :=
  evalPermute_eq false 1#2 3#3 (by decide) (by decide) <| by
    rw [AtomSep.evalSimdPermuteVal_zip1_4h, pure_zip1_8h_eq]; apply ext_lane16; intro ⟨v, hv⟩; apply BitVec.eq_of_getLsbD_eq; intro b hb; by_cases h4 : v < 4
    · simp [lane16, AtomSep.Pure.lane64, hb, show 16 * v + b < 64 by omega, show 16 * v + b < 128 by omega]
    · simp [lane16, AtomSep.Pure.lane64, hb, BitVec.getLsbD_of_ge (BitVec.truncate 64 (simdZip1_8h vn vm)) (16 * v + b) (by omega)]
theorem arm64RawSimdEval_zip1_2s (vn vm : BitVec 128) :
    arm64RawSimdEval 0x0813 [.v128 vn, .v128 vm] = some [.v128 (pack4x32 fun i => if i.val = 0 then lane32 vn 0 else if i.val = 1 then lane32 vm 0 else 0#32)] :=
  evalPermute_eq false 2#2 3#3 (by decide) (by decide) <| by
    rw [show AtomSep.evalSimdPermuteVal false 2#2 3#3 vn vm = getSimdLane vn 32 0 ||| (getSimdLane vm 32 0 <<< 32) by simp [AtomSep.evalSimdPermuteVal]]
    apply ext_lane32; intro i; rw [lane32_pack4x32]; conv_lhs => rw [lane32]
    rw [getSimdLane32_eq vn ⟨0, by omega⟩, getSimdLane32_eq vm ⟨0, by omega⟩, extractLsb'_or, extract_zext_zero 128 32 _ i.val (by omega), extract_zext_shl' 128 32 _ 32 1 i.val rfl (by omega)]; fin_cases i <;> simp
theorem arm64RawSimdEval_tbl2_16b (t0 t1 vm : BitVec 128) : arm64RawSimdEval 0x088a [.v128 t0, .v128 t1, .v128 vm] = some [.v128 (simdTbl2_16b t0 t1 vm)] := by
  unfold arm64RawSimdEval; rw [show SimdRawKey.ofRawId? 0x088a = some (.tbl true 1#2 false) by decide]; simp only [evalSimdTblArgs, Bool.false_eq_true, ↓reduceIte]; rw [AtomSep.evalSimdTblVal_tbl2]
  refine some_v128_eq ?_; apply ext_lane8; intro i; rw [← pure_lane8_eq, AtomSep.Pure.lane8_tbl2 t0 t1 vm i.isLt, pure_lane8_eq, simdTbl2_16b, lane8_pack16x8]
  by_cases h0 : (lane8 vm i).toNat < 16
  · simp only [h0, ↓reduceIte, ↓reduceDIte]; exact pure_lane8_eq t0 ⟨(lane8 vm i).toNat, h0⟩
  · by_cases h1 : (lane8 vm i).toNat < 32
    · simp only [h0, h1, ↓reduceIte, ↓reduceDIte]; exact pure_lane8_eq t1 ⟨(lane8 vm i).toNat - 16, by omega⟩
    · simp [h0, h1]
private theorem evalDupScalar_eq {r : RawId} (imm5 : BitVec 5) {vn out : BitVec 128} (hk : SimdRawKey.ofRawId? r = some (.dupScalar imm5)) (hv : simdDupScalarValid imm5 = true) (heq : evalSimdDupScalar imm5 vn = out) :
    arm64RawSimdEval r [.v128 vn] = some [.v128 out] := by unfold arm64RawSimdEval; rw [hk]; simp only [hv, ↓reduceIte, heq]
theorem arm64RawSimdEval_dupScalar_b4 (vn : BitVec 128) : arm64RawSimdEval 0x08a9 [.v128 vn] = some [.v128 ((lane8 vn 4).zeroExtend 128)] := evalDupScalar_eq 9#5 (by decide) (by decide) (by simpa [evalSimdDupScalar] using getSimdLane8_eq vn 4)
theorem arm64RawSimdEval_dupScalar_h2 (vn : BitVec 128) : arm64RawSimdEval 0x08aa [.v128 vn] = some [.v128 ((lane16 vn 2).zeroExtend 128)] := evalDupScalar_eq 10#5 (by decide) (by decide) (by simpa [evalSimdDupScalar] using getSimdLane16_eq vn 2)
theorem arm64RawSimdEval_dupScalar_d1 (vn : BitVec 128) : arm64RawSimdEval 0x08b8 [.v128 vn] = some [.v128 ((lane64 vn 1).zeroExtend 128)] := evalDupScalar_eq 24#5 (by decide) (by decide) (by simpa [evalSimdDupScalar] using getSimdLane64_eq vn 1)
theorem arm64RawSimdEval_dupScalar_b12 (vn : BitVec 128) : arm64RawSimdEval 0x08b9 [.v128 vn] = some [.v128 ((lane8 vn 12).zeroExtend 128)] := evalDupScalar_eq 25#5 (by decide) (by decide) (by simpa [evalSimdDupScalar] using getSimdLane8_eq vn 12)

theorem arm64RawSimdEval_addhn4h (vn vm : BitVec 128) : arm64RawSimdEval 0x0914 [.v128 vn, .v128 vm] = some [.v128 (simdAddhn4h vn vm)] := by
  unfold arm64RawSimdEval; rw [show SimdRawKey.ofRawId? 0x0914 = some (.threeDiff false false 1#2 4#4) by decide]
  simp only [show validSimdThreeDiff 1#2 4#4 = true by decide, show simdThreeDiffReadsRd false 4#4 = false by decide, AsmCore.evalSimdThreeDiff, show (8 <<< (1#2).toNat) = 16 by decide, show (2 * 16 : Nat) = 32 by decide, show (64 / 16 : Nat) = 4 by decide, show (1#64 <<< 16) - 1#64 = (0xffff#64 : BitVec 64) by decide, show (4#4 == 4#4) = true by decide, show (4#4 == 6#4) = false by decide, Bool.true_or, Bool.false_eq_true, ↓reduceIte]
  rw [simdAddhn4h]; exact some_v128_eq (foldl4_16_low (fun j => ((intToSimdLane 32 (simdLaneUInt 32 (getSimdLane vn 32 j) + simdLaneUInt 32 (getSimdLane vm 32 j) + 0)) >>> 16).truncate 64 &&& 0xffff#64) (fun i => ((lane32 vn i + lane32 vm i) >>> 16).truncate 16) (addhn_lane vn vm))
theorem arm64RawSimdEval_addhn2_8h (vd vn vm : BitVec 128) : arm64RawSimdEval 0x0994 [.v128 vd, .v128 vn, .v128 vm] = some [.v128 (simdAddhn2_8h vd vn vm)] := by
  unfold arm64RawSimdEval; rw [show SimdRawKey.ofRawId? 0x0994 = some (.threeDiff true false 1#2 4#4) by decide]
  simp only [show validSimdThreeDiff 1#2 4#4 = true by decide, show simdThreeDiffReadsRd true 4#4 = true by decide, AsmCore.evalSimdThreeDiff, show (8 <<< (1#2).toNat) = 16 by decide, show (2 * 16 : Nat) = 32 by decide, show (64 / 16 : Nat) = 4 by decide, show (1#64 <<< 16) - 1#64 = (0xffff#64 : BitVec 64) by decide, show (4#4 == 4#4) = true by decide, show (4#4 == 6#4) = false by decide, Bool.true_or, Bool.false_eq_true, ↓reduceIte]
  rw [simdAddhn2_8h]; exact some_v128_eq (foldl4_16_high vd (fun j => ((intToSimdLane 32 (simdLaneUInt 32 (getSimdLane vn 32 j) + simdLaneUInt 32 (getSimdLane vm 32 j) + 0)) >>> 16).truncate 64 &&& 0xffff#64) (fun i => ((lane32 vn i + lane32 vm i) >>> 16).truncate 16) (addhn_lane vn vm))
theorem arm64RawSimdEval_umlal4s (vd vn vm : BitVec 128) : arm64RawSimdEval 0x0958 [.v128 vd, .v128 vn, .v128 vm] = some [.v128 (simdUmlal4s vd vn vm)] := by
  unfold arm64RawSimdEval; rw [show SimdRawKey.ofRawId? 0x0958 = some (.threeDiff false true 1#2 8#4) by decide]; dsimp only [validSimdThreeDiff, simdThreeDiffReadsRd]; refine some_v128_eq ?_; apply ext_lane32; intro i; rw [← pure_lane32_eq _ i.isLt]
  change AtomSep.Pure.lane32 ((List.range 4).foldl (fun acc j => acc ||| (((BitVec.ofInt 128 (simdLaneUInt 32 (getSimdLane vd 32 j) + simdLaneUInt 16 (getSimdLane vn 16 j) * simdLaneUInt 16 (getSimdLane vm 16 j))) &&& 0xffffffff#128) <<< (j * 32))) 0#128) i.val = _
  rw [AtomSep.lane32_foldl_range 4 _ i.isLt]; simp only [i.isLt, ↓reduceIte]
  rw [setWidth32_ofInt128, getSimdLane32_eq, getSimdLane16_eq vn ⟨i.val, by omega⟩, getSimdLane16_eq vm ⟨i.val, by omega⟩, simdLaneUInt_zext (by omega) _ (by decide), simdLaneUInt_zext (by omega) _ (by decide), simdLaneUInt_zext (by omega) _ (by decide), BitVec.ofInt_add, ofInt32_ofNat_mul, show BitVec.ofInt 32 (Int.ofNat (lane32 vd i).toNat) = lane32 vd i by apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofInt]; exact Nat.mod_eq_of_lt (lane32 vd i).isLt]; simp [simdUmlal4s]
private theorem evalUmull4s_eq (q : Bool) (vn vm : BitVec 128) : AsmCore.evalSimdThreeDiff q true 1#2 12#4 0#128 vn vm = simdUmull4s q vn vm := by
  apply ext_lane32; intro i; rw [← pure_lane32_eq _ i.isLt]
  change AtomSep.Pure.lane32 ((List.range 4).foldl (fun acc j => acc ||| (((BitVec.ofInt 128 (simdLaneUInt 16 (getSimdLane (if q then vn >>> 64 else vn) 16 j) * simdLaneUInt 16 (getSimdLane (if q then vm >>> 64 else vm) 16 j))) &&& 0xffffffff#128) <<< (j * 32))) 0#128) i.val = _
  rw [AtomSep.lane32_foldl_range 4 _ i.isLt]; simp only [i.isLt, ↓reduceIte]; rw [setWidth32_ofInt128, getSimdLane16_half, getSimdLane16_half, simdLaneUInt_zext (by omega) _ (by decide), simdLaneUInt_zext (by omega) _ (by decide), ofInt32_ofNat_mul]; simp [simdUmull4s]
theorem arm64RawSimdEval_umull4s (vn vm : BitVec 128) : arm64RawSimdEval 0x095c [.v128 vn, .v128 vm] = some [.v128 (simdUmull4s false vn vm)] := by
  unfold arm64RawSimdEval; rw [show SimdRawKey.ofRawId? 0x095c = some (.threeDiff false true 1#2 12#4) by decide]; dsimp only [validSimdThreeDiff, simdThreeDiffReadsRd]; exact some_v128_eq (evalUmull4s_eq false vn vm)
theorem arm64RawSimdEval_umull2_4s (vn vm : BitVec 128) : arm64RawSimdEval 0x09dc [.v128 vn, .v128 vm] = some [.v128 (simdUmull4s true vn vm)] := by
  unfold arm64RawSimdEval; rw [show SimdRawKey.ofRawId? 0x09dc = some (.threeDiff true true 1#2 12#4) by decide]; dsimp only [validSimdThreeDiff, simdThreeDiffReadsRd]; exact some_v128_eq (evalUmull4s_eq true vn vm)

theorem arm64RawSimdEval_dup4h (xn : BitVec 64) : arm64RawSimdEval 0x1021 [.int .w64 xn] = some [.v128 (dup4hLow (xn.truncate 16))] := by
  unfold arm64RawSimdEval; rw [show SimdRawKey.ofRawId? 0x1021 = some (.insDup false false 2#5 1#4) by decide]; dsimp only
  rw [show simdInsDupEsize 2#5 = 16 by decide, show simdInsDupKind? false false 2#5 1#4 = some .dupGpr by decide]; dsimp only; refine some_v128_eq ?_
  have h16 : ((1#128 <<< 16) - 1#128 : BitVec 128) = 0xffff#128 := by decide
  have hm : xn.zeroExtend 128 &&& 0xffff#128 = (xn.truncate 16).zeroExtend 128 := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk; by_cases hk16 : k < 16
    · simp [hk16, hk, show k < 64 by omega]
    · simp [getLsbD_0xffff_128, hk16, BitVec.getLsbD_of_ge _ k (show 16 ≤ k by omega)]
  have hm2 : (xn.truncate 16).zeroExtend 128 &&& 0xffff#128 = (xn.truncate 16).zeroExtend 128 := by rw [← hm, BitVec.and_assoc, BitVec.and_self]
  rw [h16, show mapSimdLanes false 16 0#128 (fun _ => xn.zeroExtend 128 &&& 0xffff#128) = (((0#128 ||| (xn.truncate 16).zeroExtend 128) ||| ((xn.truncate 16).zeroExtend 128 <<< 16)) ||| ((xn.truncate 16).zeroExtend 128 <<< 32)) ||| ((xn.truncate 16).zeroExtend 128 <<< 48) by simp [mapSimdLanes, Id.run, List.range', Pure.pure, Bind.bind, hm, hm2]]
  apply ext_lane16; intro i; conv_lhs => rw [lane16]
  simp only [extractLsb'_or, extractLsb'_zero, extract_zext_zero 128 16 _ i.val (by omega), extract_zext_shl' 128 16 _ 16 1 i.val rfl (by omega), extract_zext_shl' 128 16 _ 32 2 i.val rfl (by omega), extract_zext_shl' 128 16 _ 48 3 i.val rfl (by omega)]
  fin_cases i <;> first | (rw [lane16_dup4hLow_lt4 _ _ (by decide)]; simp) | (rw [lane16_dup4hLow_ge4 _ _ (by decide)]; simp)
theorem arm64RawSimdEval_dup2s (xn : BitVec 64) : arm64RawSimdEval 0x1041 [.int .w64 xn] = some [.v128 (pack4x32 fun i => if i.val < 2 then xn.truncate 32 else 0#32)] := by
  unfold arm64RawSimdEval; rw [show SimdRawKey.ofRawId? 0x1041 = some (.insDup false false 4#5 1#4) by decide]; dsimp only
  rw [show simdInsDupEsize 4#5 = 32 by decide, show simdInsDupKind? false false 4#5 1#4 = some .dupGpr by decide]; dsimp only; refine some_v128_eq ?_
  have h32 : ((1#128 <<< 32) - 1#128 : BitVec 128) = 0xffffffff#128 := by decide
  have hm : xn.zeroExtend 128 &&& 0xffffffff#128 = (xn.truncate 32).zeroExtend 128 := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk; by_cases hk32 : k < 32
    · simp [hk32, hk, show k < 64 by omega]
    · simp [getLsbD_0xffffffff_128, hk32, BitVec.getLsbD_of_ge _ k (show 32 ≤ k by omega)]
  have hm2 : (xn.truncate 32).zeroExtend 128 &&& 0xffffffff#128 = (xn.truncate 32).zeroExtend 128 := by rw [← hm, BitVec.and_assoc, BitVec.and_self]
  rw [h32, show mapSimdLanes false 32 0#128 (fun _ => xn.zeroExtend 128 &&& 0xffffffff#128) = (0#128 ||| (xn.truncate 32).zeroExtend 128) ||| ((xn.truncate 32).zeroExtend 128 <<< 32) by simp [mapSimdLanes, Id.run, List.range', Pure.pure, Bind.bind, hm, hm2]]
  apply ext_lane32; intro i; rw [lane32_pack4x32]; conv_lhs => rw [lane32]
  simp only [extractLsb'_or, extractLsb'_zero, extract_zext_zero 128 32 _ i.val (by omega), extract_zext_shl' 128 32 _ 32 1 i.val rfl (by omega)]; fin_cases i <;> simp
private theorem evalDup2dElem_eq {r : RawId} (imm5 : BitVec 5) (idx : Fin 2) (vn : BitVec 128) (hk : SimdRawKey.ofRawId? r = some (.insDup true false imm5 0#4)) (he : simdInsDupEsize imm5 = 64) (hd : simdInsDupDstIdx imm5 = idx.val) (hkind : simdInsDupKind? true false imm5 0#4 = some .dupElem) :
    arm64RawSimdEval r [.v128 vn] = some [.v128 (dup2x64 (lane64 vn idx))] := by
  unfold arm64RawSimdEval; rw [hk]; dsimp only; rw [he, hd, hkind]; dsimp only; rw [getSimdLane64_eq vn idx]; exact some_v128_eq (map64_pack 0#128 _ (fun _ => lane64 vn idx) fun _ => by simp)
theorem arm64RawSimdEval_dup2d_0 (vn : BitVec 128) : arm64RawSimdEval 0x1480 [.v128 vn] = some [.v128 (dup2x64 (lane64 vn 0))] := evalDup2dElem_eq 8#5 0 vn (by decide) (by decide) (by decide) (by decide)
theorem arm64RawSimdEval_dup2d_1 (vn : BitVec 128) : arm64RawSimdEval 0x1580 [.v128 vn] = some [.v128 (dup2x64 (lane64 vn 1))] := evalDup2dElem_eq 24#5 1 vn (by decide) (by decide) (by decide) (by decide)
private theorem evalUmov16_eq {r : RawId} (imm5 : BitVec 5) (idx : Fin 8) (vn : BitVec 128) (hk : SimdRawKey.ofRawId? r = some (.insDup false false imm5 7#4)) (he : simdInsDupEsize imm5 = 16) (hd : simdInsDupDstIdx imm5 = idx.val) (hkind : simdInsDupKind? false false imm5 7#4 = some .umov) :
    arm64RawSimdEval r [.v128 vn] = some [.int .w64 ((lane16 vn idx).zeroExtend 64)] := by
  unfold arm64RawSimdEval; rw [hk]; dsimp only; rw [he, hd, hkind]; dsimp only; rw [getSimdLane16_eq vn idx]; refine some_w64_eq ?_; apply BitVec.eq_of_getLsbD_eq; intro k hk
  by_cases hk16 : k < 16
  · simp [hk16, hk]
  · simp [BitVec.getLsbD_of_ge _ k (show 16 ≤ k by omega)]
theorem arm64RawSimdEval_umov16_1 (vn : BitVec 128) : arm64RawSimdEval 0x1067 [.v128 vn] = some [.int .w64 ((lane16 vn 1).zeroExtend 64)] := evalUmov16_eq 6#5 1 vn (by decide) (by decide) (by decide) (by decide)
theorem arm64RawSimdEval_umov16_2 (vn : BitVec 128) : arm64RawSimdEval 0x10a7 [.v128 vn] = some [.int .w64 ((lane16 vn 2).zeroExtend 64)] := evalUmov16_eq 10#5 2 vn (by decide) (by decide) (by decide) (by decide)
theorem arm64RawSimdEval_umov16_3 (vn : BitVec 128) : arm64RawSimdEval 0x10e7 [.v128 vn] = some [.int .w64 ((lane16 vn 3).zeroExtend 64)] := evalUmov16_eq 14#5 3 vn (by decide) (by decide) (by decide) (by decide)
theorem arm64RawSimdEval_umov16_4 (vn : BitVec 128) : arm64RawSimdEval 0x1127 [.v128 vn] = some [.int .w64 ((lane16 vn 4).zeroExtend 64)] := evalUmov16_eq 18#5 4 vn (by decide) (by decide) (by decide) (by decide)
theorem arm64RawSimdEval_umov16_5 (vn : BitVec 128) : arm64RawSimdEval 0x1167 [.v128 vn] = some [.int .w64 ((lane16 vn 5).zeroExtend 64)] := evalUmov16_eq 22#5 5 vn (by decide) (by decide) (by decide) (by decide)
theorem arm64RawSimdEval_umov16_6 (vn : BitVec 128) : arm64RawSimdEval 0x11a7 [.v128 vn] = some [.int .w64 ((lane16 vn 6).zeroExtend 64)] := evalUmov16_eq 26#5 6 vn (by decide) (by decide) (by decide) (by decide)
theorem arm64RawSimdEval_umov16_7 (vn : BitVec 128) : arm64RawSimdEval 0x11e7 [.v128 vn] = some [.int .w64 ((lane16 vn 7).zeroExtend 64)] := evalUmov16_eq 30#5 7 vn (by decide) (by decide) (by decide) (by decide)
theorem arm64RawSimdEval_umov64_1 (vn : BitVec 128) : arm64RawSimdEval 0x1587 [.v128 vn] = some [.int .w64 (lane64 vn 1)] := by
  unfold arm64RawSimdEval; rw [show SimdRawKey.ofRawId? 0x1587 = some (.insDup true false 24#5 7#4) by decide]; dsimp only
  rw [show simdInsDupEsize 24#5 = 64 by decide, show simdInsDupDstIdx 24#5 = 1 by decide, show simdInsDupKind? true false 24#5 7#4 = some .umov by decide]; dsimp only
  have h1 := getSimdLane64_eq vn 1; simp only [Fin.val_one] at h1; rw [h1]; exact some_w64_eq (by simp)

theorem arm64RawSimdEval_shrn4h_16 (vn : BitVec 128) : arm64RawSimdEval 0x4210 [.v128 vn] = some [.v128 (simdShrn4h16 vn)] := by
  unfold arm64RawSimdEval; rw [show SimdRawKey.ofRawId? 0x4210 = some (.immShift false false 2#4 0#3 16#5) by decide]
  simp only [show simdImmShiftValid false false 2#4 16#5 = true by decide, show simdImmShiftReadsRd false false 16#5 = false by decide, evalSimdImmShiftVal, evalSimdImmShiftNonZeroExt, narrowSimdLanes,
    show (2#4 == 0#4) = false by decide, show ((2#4 ++ 0#3 : BitVec 7)).toNat = 16 by decide, show ¬(16 ≥ 64) by omega, show ¬(16 ≥ 32) by omega, show (16 ≥ 16) by omega,
    show (16#5 == 10#5) = false by decide, show (16#5 == 20#5) = false by decide, show (16#5 == 0#5) = false by decide, show (16#5 == 8#5) = false by decide, show (16#5 == 16#5) = true by decide,
    show (2#4).getLsbD 3 = false by decide, show (16#5 == 2#5 || 16#5 == 4#5 || 16#5 == 6#5) = false by decide, show (16#5 == 14#5) = false by decide, show (16#5).getLsbD 0 = false by decide,
    show (2 * 16 : Nat) = 32 by decide, show (64 / 16 : Nat) = 4 by decide, show (2 * 16 - 16 : Nat) = 16 by decide, show (1#64 <<< 16) - 1#64 = (0xffff#64 : BitVec 64) by decide,
    Bool.false_eq_true, Bool.not_false, Bool.true_and, Bool.false_and, Bool.false_or, Bool.true_or, ↓reduceIte, Except.toOption, Option.map]
  rw [simdShrn4h16]; refine some_v128_eq (foldl4_16_low (fun j => (intToSimdLane 16 (aslRShr (simdLaneUInt 32 (getSimdLane vn 32 j)) 16 false)).truncate 64 &&& 0xffff#64) (fun i => (lane32 vn i >>> 16).truncate 16) fun i => ?_)
  rw [getSimdLane32_eq vn i, simdLaneUInt_zext (by omega) _ (by decide), show aslRShr (Int.ofNat (lane32 vn i).toNat) 16 false = Int.ofNat ((lane32 vn i).toNat / 65536) from rfl]
  apply BitVec.eq_of_getLsbD_eq; intro k hk; have h16m : ((1#128 <<< 16) - 1#128 : BitVec 128) = 0xffff#128 := (by decide); by_cases hk16 : k < 16
  · simp only [intToSimdLane, h16m, getLsbD_0xffff_64, getLsbD_0xffff_128, BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hk, hk16, decide_true, Bool.true_and, Bool.and_true]
    rw [show BitVec.ofInt 128 (Int.ofNat ((lane32 vn i).toNat / 65536)) = BitVec.ofNat 128 ((lane32 vn i).toNat / 65536) from rfl, BitVec.getLsbD_ofNat, show (lane32 vn i).toNat / 65536 = (lane32 vn i).toNat >>> 16 by omega, Nat.testBit_shiftRight, ← getLsbD_eq_testBit_toNat, Nat.add_comm]; simp [show k < 128 by omega]
  · simp [getLsbD_0xffff_64, hk16, BitVec.getLsbD_of_ge _ k (show 16 ≤ k by omega)]
private theorem evalShl4s_eq {r : RawId} (immh : BitVec 4) (immb : BitVec 3) (n sh : Nat) (vn : BitVec 128) (hk : SimdRawKey.ofRawId? r = some (.immShift true false immh immb 10#5)) (hv : simdImmShiftValid true false immh 10#5 = true) (hnz : (immh == 0#4) = false) (hn : (immh ++ immb).toNat = n) (hlo : 32 ≤ n) (hhi : n < 64) (hsh : n - 32 = sh) :
    arm64RawSimdEval r [.v128 vn] = some [.v128 (simdShl4s vn sh)] := by
  unfold arm64RawSimdEval; rw [hk]; simp only [hv, show simdImmShiftReadsRd true false 10#5 = false by decide, evalSimdImmShiftVal, hnz, hn, show ¬(n ≥ 64) by omega, show n ≥ 32 by omega, hsh, show (10#5 == 10#5) = true by decide, Bool.false_eq_true, Bool.not_true, Bool.and_false, Bool.not_false, Bool.true_and, ↓reduceIte, Option.map_some]
  exact some_v128_eq (map32_pack vn _ (fun a => a <<< sh) fun a => by apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [hk])
private theorem evalUshr8h_eq {r : RawId} (immh : BitVec 4) (immb : BitVec 3) (n sh : Nat) (vn : BitVec 128) (hk : SimdRawKey.ofRawId? r = some (.immShift true true immh immb 0#5)) (hv : simdImmShiftValid true true immh 0#5 = true) (hnz : (immh == 0#4) = false) (hn : (immh ++ immb).toNat = n) (hlo : 16 ≤ n) (hhi : n < 32) (hsh : 32 - n = sh) :
    arm64RawSimdEval r [.v128 vn] = some [.v128 (simdUshr8h vn sh)] := by
  unfold arm64RawSimdEval; rw [hk]; simp only [hv, show simdImmShiftReadsRd true true 0#5 = false by decide, evalSimdImmShiftVal, hnz, hn, show ¬(n ≥ 64) by omega, show ¬(n ≥ 32) by omega, show n ≥ 16 by omega, show 2 * 16 - n = sh by omega, show (0#5 == 20#5) = false by decide, show (0#5 == 0#5) = true by decide, Bool.false_eq_true, Bool.and_false, Bool.not_true, Bool.false_and, Bool.true_and, Bool.not_false, ↓reduceIte, Option.map_some]
  exact some_v128_eq (map16_pack vn _ (fun a => a >>> sh) fun a => by apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [hk, show sh + k < 128 by omega])
private theorem evalUshr4s_eq {r : RawId} (immh : BitVec 4) (immb : BitVec 3) (n sh : Nat) (vn : BitVec 128) (hk : SimdRawKey.ofRawId? r = some (.immShift true true immh immb 0#5)) (hv : simdImmShiftValid true true immh 0#5 = true) (hnz : (immh == 0#4) = false) (hn : (immh ++ immb).toNat = n) (hlo : 32 ≤ n) (hhi : n < 64) (hsh : 64 - n = sh) :
    arm64RawSimdEval r [.v128 vn] = some [.v128 (simdUshr4s vn sh)] := by
  unfold arm64RawSimdEval; rw [hk]; simp only [hv, show simdImmShiftReadsRd true true 0#5 = false by decide, evalSimdImmShiftVal, hnz, hn, show ¬(n ≥ 64) by omega, show n ≥ 32 by omega, show 2 * 32 - n = sh by omega, show (0#5 == 20#5) = false by decide, show (0#5 == 0#5) = true by decide, Bool.false_eq_true, Bool.and_false, Bool.not_true, Bool.false_and, Bool.true_and, Bool.not_false, ↓reduceIte, Option.map_some]
  exact some_v128_eq (map32_pack vn _ (fun a => a >>> sh) fun a => by apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [hk, show sh + k < 128 by omega])
private theorem evalSli4s_eq {r : RawId} (immh : BitVec 4) (immb : BitVec 3) (n sh : Nat) (vd vn : BitVec 128) (hk : SimdRawKey.ofRawId? r = some (.immShift true true immh immb 10#5)) (hv : simdImmShiftValid true true immh 10#5 = true) (hnz : (immh == 0#4) = false) (hn : (immh ++ immb).toNat = n) (hlo : 32 ≤ n) (hhi : n < 64) (hsh : n - 32 = sh) :
    arm64RawSimdEval r [.v128 vd, .v128 vn] = some [.v128 (simdSli4s vd vn sh)] := by
  unfold arm64RawSimdEval; rw [hk]; simp only [hv, show simdImmShiftReadsRd true true 10#5 = true by decide, evalSimdImmShiftVal, hnz, hn, show ¬(n ≥ 64) by omega, show n ≥ 32 by omega, hsh, show (1#128 <<< 32) - 1#128 = (0xffffffff#128 : BitVec 128) by decide, show (10#5 == 20#5) = false by decide, show (10#5 == 0#5) = false by decide, show (10#5 == 10#5) = true by decide, Bool.false_eq_true, Bool.and_false, Bool.not_true, Bool.false_and, Bool.true_and, Bool.or_true, Bool.not_false, ↓reduceIte, Option.map_some]
  refine some_v128_eq (zip32_pack vn vd _ (fun a d => (d &&& ((1#32 <<< sh) - 1#32)) ||| (a <<< sh)) fun a d => ?_); apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, getLsbD_0xffffffff_128 k, getLsbD_0xffffffff_128 (k - sh), getLsbD_low_mask sh (by omega) k hk, hk, show k < 128 by omega, show k - sh < 32 by omega, show k - sh < 128 by omega, decide_true, Bool.true_and, Bool.and_true]; by_cases hks : k < sh <;> simp [hks]
private theorem evalSli2d_eq {r : RawId} (immh : BitVec 4) (immb : BitVec 3) (n sh : Nat) (vd vn : BitVec 128) (hk : SimdRawKey.ofRawId? r = some (.immShift true true immh immb 10#5)) (hv : simdImmShiftValid true true immh 10#5 = true) (hnz : (immh == 0#4) = false) (hn : (immh ++ immb).toNat = n) (hlo : 64 ≤ n) (_hhi : n < 128) (hsh : n - 64 = sh) :
    arm64RawSimdEval r [.v128 vd, .v128 vn] = some [.v128 (simdSli2d vd vn sh)] := by
  unfold arm64RawSimdEval; rw [hk]; simp only [hv, show simdImmShiftReadsRd true true 10#5 = true by decide, evalSimdImmShiftVal, hnz, hn, show n ≥ 64 by omega, hsh, show (1#128 <<< 64) - 1#128 = (0xffffffffffffffff#128 : BitVec 128) by decide, show (10#5 == 20#5) = false by decide, show (10#5 == 0#5) = false by decide, show (10#5 == 10#5) = true by decide, Bool.false_eq_true, Bool.and_false, Bool.not_true, Bool.false_and, Bool.true_and, Bool.or_true, Bool.not_false, ↓reduceIte, Option.map_some]
  refine some_v128_eq (zip64_pack vn vd _ (fun a d => (d &&& ((1#64 <<< sh) - 1#64)) ||| (a <<< sh)) fun a d => ?_); apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, getLsbD_0xffffffffffffffff_128 k, getLsbD_0xffffffffffffffff_128 (k - sh), getLsbD_low_mask sh (by omega) k hk, hk, show k < 128 by omega, show k - sh < 64 by omega, show k - sh < 128 by omega, decide_true, Bool.true_and, Bool.and_true]; by_cases hks : k < sh <;> simp [hks]

theorem arm64RawSimdEval_shl4s_5 (vn : BitVec 128) : arm64RawSimdEval 0x64aa [.v128 vn] = some [.v128 (simdShl4s vn 5)] := evalShl4s_eq 4#4 5#3 37 5 vn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
theorem arm64RawSimdEval_shl4s_8 (vn : BitVec 128) : arm64RawSimdEval 0x650a [.v128 vn] = some [.v128 (simdShl4s vn 8)] := evalShl4s_eq 5#4 0#3 40 8 vn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
theorem arm64RawSimdEval_shl4s_10 (vn : BitVec 128) : arm64RawSimdEval 0x654a [.v128 vn] = some [.v128 (simdShl4s vn 10)] := evalShl4s_eq 5#4 2#3 42 10 vn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
theorem arm64RawSimdEval_shl4s_11 (vn : BitVec 128) : arm64RawSimdEval 0x656a [.v128 vn] = some [.v128 (simdShl4s vn 11)] := evalShl4s_eq 5#4 3#3 43 11 vn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
theorem arm64RawSimdEval_shl4s_16 (vn : BitVec 128) : arm64RawSimdEval 0x660a [.v128 vn] = some [.v128 (simdShl4s vn 16)] := evalShl4s_eq 6#4 0#3 48 16 vn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
theorem arm64RawSimdEval_shl4s_24 (vn : BitVec 128) : arm64RawSimdEval 0x670a [.v128 vn] = some [.v128 (simdShl4s vn 24)] := evalShl4s_eq 7#4 0#3 56 24 vn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
theorem arm64RawSimdEval_ushr8h_14 (vn : BitVec 128) : arm64RawSimdEval 0x7240 [.v128 vn] = some [.v128 (simdUshr8h vn 14)] := evalUshr8h_eq 2#4 2#3 18 14 vn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
theorem arm64RawSimdEval_ushr8h_12 (vn : BitVec 128) : arm64RawSimdEval 0x7280 [.v128 vn] = some [.v128 (simdUshr8h vn 12)] := evalUshr8h_eq 2#4 4#3 20 12 vn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
theorem arm64RawSimdEval_ushr8h_10 (vn : BitVec 128) : arm64RawSimdEval 0x72c0 [.v128 vn] = some [.v128 (simdUshr8h vn 10)] := evalUshr8h_eq 2#4 6#3 22 10 vn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
theorem arm64RawSimdEval_ushr8h_8 (vn : BitVec 128) : arm64RawSimdEval 0x7300 [.v128 vn] = some [.v128 (simdUshr8h vn 8)] := evalUshr8h_eq 3#4 0#3 24 8 vn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
theorem arm64RawSimdEval_ushr8h_6 (vn : BitVec 128) : arm64RawSimdEval 0x7340 [.v128 vn] = some [.v128 (simdUshr8h vn 6)] := evalUshr8h_eq 3#4 2#3 26 6 vn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
theorem arm64RawSimdEval_ushr8h_4 (vn : BitVec 128) : arm64RawSimdEval 0x7380 [.v128 vn] = some [.v128 (simdUshr8h vn 4)] := evalUshr8h_eq 3#4 4#3 28 4 vn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
theorem arm64RawSimdEval_ushr8h_2 (vn : BitVec 128) : arm64RawSimdEval 0x73c0 [.v128 vn] = some [.v128 (simdUshr8h vn 2)] := evalUshr8h_eq 3#4 6#3 30 2 vn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
theorem arm64RawSimdEval_ushr4s_11 (vn : BitVec 128) : arm64RawSimdEval 0x76a0 [.v128 vn] = some [.v128 (simdUshr4s vn 11)] := evalUshr4s_eq 6#4 5#3 53 11 vn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
theorem arm64RawSimdEval_ushr4s_10 (vn : BitVec 128) : arm64RawSimdEval 0x76c0 [.v128 vn] = some [.v128 (simdUshr4s vn 10)] := evalUshr4s_eq 6#4 6#3 54 10 vn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
theorem arm64RawSimdEval_ushr4s_6 (vn : BitVec 128) : arm64RawSimdEval 0x7740 [.v128 vn] = some [.v128 (simdUshr4s vn 6)] := evalUshr4s_eq 7#4 2#3 58 6 vn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
theorem arm64RawSimdEval_ushr4s_5 (vn : BitVec 128) : arm64RawSimdEval 0x7760 [.v128 vn] = some [.v128 (simdUshr4s vn 5)] := evalUshr4s_eq 7#4 3#3 59 5 vn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
theorem arm64RawSimdEval_ushr4s_1 (vn : BitVec 128) : arm64RawSimdEval 0x77e0 [.v128 vn] = some [.v128 (simdUshr4s vn 1)] := evalUshr4s_eq 7#4 7#3 63 1 vn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
theorem arm64RawSimdEval_sli4s_10 (vd vn : BitVec 128) : arm64RawSimdEval 0x754a [.v128 vd, .v128 vn] = some [.v128 (simdSli4s vd vn 10)] := evalSli4s_eq 5#4 2#3 42 10 vd vn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
theorem arm64RawSimdEval_sli4s_12 (vd vn : BitVec 128) : arm64RawSimdEval 0x758a [.v128 vd, .v128 vn] = some [.v128 (simdSli4s vd vn 12)] := evalSli4s_eq 5#4 4#3 44 12 vd vn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
theorem arm64RawSimdEval_sli2d_20 (vd vn : BitVec 128) : arm64RawSimdEval 0x7a8a [.v128 vd, .v128 vn] = some [.v128 (simdSli2d vd vn 20)] := evalSli2d_eq 10#4 4#3 84 20 vd vn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
theorem arm64RawSimdEval_sli2d_24 (vd vn : BitVec 128) : arm64RawSimdEval 0x7b0a [.v128 vd, .v128 vn] = some [.v128 (simdSli2d vd vn 24)] := evalSli2d_eq 11#4 0#3 88 24 vd vn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-! ### 2.8 Modified-Immediate `BIC` (`0xb11f`..`0xbbfc`) -/

theorem arm64RawSimdEval_modImm_bic {r : RawId} (cmode : BitVec 4) (imm8 : BitVec 8) {vd mask : BitVec 128}
    (hk : SimdRawKey.ofRawId? r = some (.modImmRmw true true cmode imm8)) (hv : simdModImmRmwValid cmode = true)
    (hm : ~~~(advSimdExpandImm true cmode imm8) ++ ~~~(advSimdExpandImm true cmode imm8) = mask) :
    arm64RawSimdEval r [.v128 vd] = some [.v128 (vd &&& mask)] := by
  unfold arm64RawSimdEval; rw [hk]; dsimp only; rw [hv]; simp only [evalSimdModImmRmwVal, ↓reduceIte, hm]
theorem arm64RawSimdEval_bic4s_0x1f (vd : BitVec 128) : arm64RawSimdEval 0xb11f [.v128 vd] = some [.v128 (vd &&& dup4x32 0xffffffe0#32)] := arm64RawSimdEval_modImm_bic 1#4 0x1f#8 (by decide) (by decide) (by decide)
theorem arm64RawSimdEval_bic4s_0xf8_lsl24 (vd : BitVec 128) : arm64RawSimdEval 0xb7f8 [.v128 vd] = some [.v128 (vd &&& dup4x32 0x07ffffff#32)] := arm64RawSimdEval_modImm_bic 7#4 0xf8#8 (by decide) (by decide) (by decide)
theorem arm64RawSimdEval_bic4s_0xfc_lsl24 (vd : BitVec 128) : arm64RawSimdEval 0xb7fc [.v128 vd] = some [.v128 (vd &&& dup4x32 0x03ffffff#32)] := arm64RawSimdEval_modImm_bic 7#4 0xfc#8 (by decide) (by decide) (by decide)
theorem arm64RawSimdEval_bic8h_0x0c (vd : BitVec 128) : arm64RawSimdEval 0xb90c [.v128 vd] = some [.v128 (vd &&& dup8x16 0xfff3#16)] := arm64RawSimdEval_modImm_bic 9#4 0x0c#8 (by decide) (by decide) (by decide)
theorem arm64RawSimdEval_bic8h_0x3c (vd : BitVec 128) : arm64RawSimdEval 0xb93c [.v128 vd] = some [.v128 (vd &&& dup8x16 0xffc3#16)] := arm64RawSimdEval_modImm_bic 9#4 0x3c#8 (by decide) (by decide) (by decide)
theorem arm64RawSimdEval_bic8h_0xfc (vd : BitVec 128) : arm64RawSimdEval 0xb9fc [.v128 vd] = some [.v128 (vd &&& dup8x16 0xff03#16)] := arm64RawSimdEval_modImm_bic 9#4 0xfc#8 (by decide) (by decide) (by decide)
theorem arm64RawSimdEval_bic8h_0x0d_lsl8 (vd : BitVec 128) : arm64RawSimdEval 0xbb0d [.v128 vd] = some [.v128 (vd &&& dup8x16 0xf2ff#16)] := arm64RawSimdEval_modImm_bic 11#4 0x0d#8 (by decide) (by decide) (by decide)
theorem arm64RawSimdEval_bic8h_0xf8_lsl8 (vd : BitVec 128) : arm64RawSimdEval 0xbbf8 [.v128 vd] = some [.v128 (vd &&& dup8x16 0x07ff#16)] := arm64RawSimdEval_modImm_bic 11#4 0xf8#8 (by decide) (by decide) (by decide)
theorem arm64RawSimdEval_bic8h_0xfc_lsl8 (vd : BitVec 128) : arm64RawSimdEval 0xbbfc [.v128 vd] = some [.v128 (vd &&& dup8x16 0x03ff#16)] := arm64RawSimdEval_modImm_bic 11#4 0xfc#8 (by decide) (by decide) (by decide)

/-! ## 3. Tier-1 `@[buf_isa_raw]` Steppers -/

section Tier1Steppers

variable {α : Type} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
  {argVars : List VarId} {rest : List PromotedOp} {env : List Val} {regs : RegEnv}
  {k : List Val → RegEnv → FuncM α} {m : BufMem} {Q : α → BufMem → Prop}

-- Note: `0x0383`/`0x03a3`/`0x03c3` (`EOR`/`BSL`/`BIT` 16B) reuse `Arm64RawStep`'s existing `@[buf_isa_raw]` entries.
@[buf_isa_raw 0x0104] theorem buf_step_isaRaw_v128ToScalar_w8 {v : BitVec 128} (hIns : envGetList env argVars = [.v128 v]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.int .w8 (v.truncate 8) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x0104 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_v128ToScalar_w8 v) hCont
@[buf_isa_raw 0x0105] theorem buf_step_isaRaw_v128ToScalar_w16 {v : BitVec 128} (hIns : envGetList env argVars = [.v128 v]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.int .w16 (v.truncate 16) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x0105 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_v128ToScalar_w16 v) hCont
@[buf_isa_raw 0x0106] theorem buf_step_isaRaw_v128ToScalar_w32 {v : BitVec 128} (hIns : envGetList env argVars = [.v128 v]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.int .w32 (v.truncate 32) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x0106 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_v128ToScalar_w32 v) hCont
@[buf_isa_raw 0x0107] theorem buf_step_isaRaw_v128ToScalar_w64 {v : BitVec 128} (hIns : envGetList env argVars = [.v128 v]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.int .w64 (v.truncate 64) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x0107 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_v128ToScalar_w64 v) hCont
@[buf_isa_raw 0x0111] theorem buf_step_isaRaw_fmovXFromD {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.int .w64 (vn.truncate 64) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x0111 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_fmovXFromD vn) hCont
@[buf_isa_raw 0x0137] theorem buf_step_isaRaw_simdReplicate_2d {v : BitVec 64} (hIns : envGetList env argVars = [.int .w64 v]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (dup2x64 v) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x0137 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_simdReplicate_2d v) hCont
@[buf_isa_raw 0x0327] theorem buf_step_isaRaw_cmge8h {vn vm : BitVec 128} (hIns : envGetList env argVars = [.v128 vn, .v128 vm]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdCmge8h vn vm) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x0327 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_cmge8h vn vm) hCont
@[buf_isa_raw 0x0370] theorem buf_step_isaRaw_add2d {vn vm : BitVec 128} (hIns : envGetList env argVars = [.v128 vn, .v128 vm]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdAdd2d vn vm) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x0370 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_add2d vn vm) hCont
@[buf_isa_raw 0x03a7] theorem buf_step_isaRaw_cmhs8h {vn vm : BitVec 128} (hIns : envGetList env argVars = [.v128 vn, .v128 vm]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdCmhs8h vn vm) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x03a7 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_cmhs8h vn vm) hCont
@[buf_isa_raw 0x03b2] theorem buf_step_isaRaw_mls8h {vd vn vm : BitVec 128} (hIns : envGetList env argVars = [.v128 vd, .v128 vn, .v128 vm]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdMls8h vd vn vm) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x03b2 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_mls8h vd vn vm) hCont
@[buf_isa_raw 0x0432] theorem buf_step_isaRaw_xtn4h {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdXtn4h vn) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x0432 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_xtn4h vn) hCont
@[buf_isa_raw 0x0520] theorem buf_step_isaRaw_rev64_8h {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdRev64_8h vn) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x0520 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_rev64_8h vn) hCont
@[buf_isa_raw 0x05ef] theorem buf_step_isaRaw_fneg2d {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdFneg2d vn) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x05ef argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_fneg2d vn) hCont
@[buf_isa_raw 0x073b] theorem buf_step_isaRaw_addv8h {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 ((simdAddv8h vn).zeroExtend 128) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x073b argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_addv8h vn) hCont
@[buf_isa_raw 0x07ba] theorem buf_step_isaRaw_uminv8h {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 ((simdUminv8h vn).zeroExtend 128) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x07ba argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_uminv8h vn) hCont
@[buf_isa_raw 0x0801] theorem buf_step_isaRaw_uzp1_8b {vn vm : BitVec 128} (hIns : envGetList env argVars = [.v128 vn, .v128 vm]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (pack16x8 fun i => if h : i.val < 4 then lane8 vn ⟨2 * i.val, by omega⟩ else if h2 : i.val < 8 then lane8 vm ⟨2 * (i.val - 4), by omega⟩ else 0#8) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x0801 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_uzp1_8b vn vm) hCont
@[buf_isa_raw 0x080b] theorem buf_step_isaRaw_zip1_4h {vn vm : BitVec 128} (hIns : envGetList env argVars = [.v128 vn, .v128 vm]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (((simdZip1_8h vn vm).truncate 64).zeroExtend 128) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x080b argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_zip1_4h vn vm) hCont
@[buf_isa_raw 0x0813] theorem buf_step_isaRaw_zip1_2s {vn vm : BitVec 128} (hIns : envGetList env argVars = [.v128 vn, .v128 vm]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (pack4x32 fun i => if i.val = 0 then lane32 vn 0 else if i.val = 1 then lane32 vm 0 else 0#32) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x0813 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_zip1_2s vn vm) hCont
@[buf_isa_raw 0x0829] theorem buf_step_isaRaw_uzp1_8h {vn vm : BitVec 128} (hIns : envGetList env argVars = [.v128 vn, .v128 vm]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdUzp1_8h vn vm) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x0829 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_uzp1_8h vn vm) hCont
@[buf_isa_raw 0x082b] theorem buf_step_isaRaw_zip1_8h {vn vm : BitVec 128} (hIns : envGetList env argVars = [.v128 vn, .v128 vm]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdZip1_8h vn vm) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x082b argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_zip1_8h vn vm) hCont
@[buf_isa_raw 0x082d] theorem buf_step_isaRaw_uzp2_8h {vn vm : BitVec 128} (hIns : envGetList env argVars = [.v128 vn, .v128 vm]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdUzp2_8h vn vm) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x082d argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_uzp2_8h vn vm) hCont
@[buf_isa_raw 0x082f] theorem buf_step_isaRaw_zip2_8h {vn vm : BitVec 128} (hIns : envGetList env argVars = [.v128 vn, .v128 vm]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdZip2_8h vn vm) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x082f argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_zip2_8h vn vm) hCont
@[buf_isa_raw 0x088a] theorem buf_step_isaRaw_tbl2_16b {t0 t1 vm : BitVec 128} (hIns : envGetList env argVars = [.v128 t0, .v128 t1, .v128 vm]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdTbl2_16b t0 t1 vm) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x088a argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_tbl2_16b t0 t1 vm) hCont
@[buf_isa_raw 0x08a9] theorem buf_step_isaRaw_dupScalar_b4 {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 ((lane8 vn 4).zeroExtend 128) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x08a9 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_dupScalar_b4 vn) hCont
@[buf_isa_raw 0x08aa] theorem buf_step_isaRaw_dupScalar_h2 {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 ((lane16 vn 2).zeroExtend 128) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x08aa argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_dupScalar_h2 vn) hCont
@[buf_isa_raw 0x08b8] theorem buf_step_isaRaw_dupScalar_d1 {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 ((lane64 vn 1).zeroExtend 128) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x08b8 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_dupScalar_d1 vn) hCont
@[buf_isa_raw 0x08b9] theorem buf_step_isaRaw_dupScalar_b12 {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 ((lane8 vn 12).zeroExtend 128) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x08b9 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_dupScalar_b12 vn) hCont
@[buf_isa_raw 0x0914] theorem buf_step_isaRaw_addhn4h {vn vm : BitVec 128} (hIns : envGetList env argVars = [.v128 vn, .v128 vm]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdAddhn4h vn vm) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x0914 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_addhn4h vn vm) hCont
@[buf_isa_raw 0x0958] theorem buf_step_isaRaw_umlal4s {vd vn vm : BitVec 128} (hIns : envGetList env argVars = [.v128 vd, .v128 vn, .v128 vm]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdUmlal4s vd vn vm) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x0958 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_umlal4s vd vn vm) hCont
@[buf_isa_raw 0x095c] theorem buf_step_isaRaw_umull4s {vn vm : BitVec 128} (hIns : envGetList env argVars = [.v128 vn, .v128 vm]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdUmull4s false vn vm) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x095c argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_umull4s vn vm) hCont
@[buf_isa_raw 0x0994] theorem buf_step_isaRaw_addhn2_8h {vd vn vm : BitVec 128} (hIns : envGetList env argVars = [.v128 vd, .v128 vn, .v128 vm]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdAddhn2_8h vd vn vm) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x0994 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_addhn2_8h vd vn vm) hCont
@[buf_isa_raw 0x09dc] theorem buf_step_isaRaw_umull2_4s {vn vm : BitVec 128} (hIns : envGetList env argVars = [.v128 vn, .v128 vm]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdUmull4s true vn vm) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x09dc argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_umull2_4s vn vm) hCont
@[buf_isa_raw 0x1021] theorem buf_step_isaRaw_dup4h {xn : BitVec 64} (hIns : envGetList env argVars = [.int .w64 xn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (dup4hLow (xn.truncate 16)) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x1021 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_dup4h xn) hCont
@[buf_isa_raw 0x1041] theorem buf_step_isaRaw_dup2s {xn : BitVec 64} (hIns : envGetList env argVars = [.int .w64 xn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (pack4x32 fun i => if i.val < 2 then xn.truncate 32 else 0#32) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x1041 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_dup2s xn) hCont
@[buf_isa_raw 0x1067] theorem buf_step_isaRaw_umov16_1 {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.int .w64 ((lane16 vn 1).zeroExtend 64) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x1067 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_umov16_1 vn) hCont
@[buf_isa_raw 0x10a7] theorem buf_step_isaRaw_umov16_2 {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.int .w64 ((lane16 vn 2).zeroExtend 64) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x10a7 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_umov16_2 vn) hCont
@[buf_isa_raw 0x10e7] theorem buf_step_isaRaw_umov16_3 {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.int .w64 ((lane16 vn 3).zeroExtend 64) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x10e7 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_umov16_3 vn) hCont
@[buf_isa_raw 0x1127] theorem buf_step_isaRaw_umov16_4 {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.int .w64 ((lane16 vn 4).zeroExtend 64) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x1127 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_umov16_4 vn) hCont
@[buf_isa_raw 0x1167] theorem buf_step_isaRaw_umov16_5 {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.int .w64 ((lane16 vn 5).zeroExtend 64) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x1167 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_umov16_5 vn) hCont
@[buf_isa_raw 0x11a7] theorem buf_step_isaRaw_umov16_6 {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.int .w64 ((lane16 vn 6).zeroExtend 64) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x11a7 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_umov16_6 vn) hCont
@[buf_isa_raw 0x11e7] theorem buf_step_isaRaw_umov16_7 {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.int .w64 ((lane16 vn 7).zeroExtend 64) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x11e7 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_umov16_7 vn) hCont
@[buf_isa_raw 0x1480] theorem buf_step_isaRaw_dup2d_0 {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (dup2x64 (lane64 vn 0)) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x1480 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_dup2d_0 vn) hCont
@[buf_isa_raw 0x1580] theorem buf_step_isaRaw_dup2d_1 {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (dup2x64 (lane64 vn 1)) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x1580 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_dup2d_1 vn) hCont
@[buf_isa_raw 0x1587] theorem buf_step_isaRaw_umov64_1 {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.int .w64 (lane64 vn 1) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x1587 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_umov64_1 vn) hCont
@[buf_isa_raw 0x4210] theorem buf_step_isaRaw_shrn4h_16 {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdShrn4h16 vn) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x4210 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_shrn4h_16 vn) hCont
@[buf_isa_raw 0x64aa] theorem buf_step_isaRaw_shl4s_5 {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdShl4s vn 5) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x64aa argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_shl4s_5 vn) hCont
@[buf_isa_raw 0x650a] theorem buf_step_isaRaw_shl4s_8 {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdShl4s vn 8) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x650a argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_shl4s_8 vn) hCont
@[buf_isa_raw 0x654a] theorem buf_step_isaRaw_shl4s_10 {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdShl4s vn 10) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x654a argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_shl4s_10 vn) hCont
@[buf_isa_raw 0x656a] theorem buf_step_isaRaw_shl4s_11 {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdShl4s vn 11) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x656a argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_shl4s_11 vn) hCont
@[buf_isa_raw 0x660a] theorem buf_step_isaRaw_shl4s_16 {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdShl4s vn 16) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x660a argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_shl4s_16 vn) hCont
@[buf_isa_raw 0x670a] theorem buf_step_isaRaw_shl4s_24 {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdShl4s vn 24) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x670a argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_shl4s_24 vn) hCont
@[buf_isa_raw 0x7240] theorem buf_step_isaRaw_ushr8h_14 {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdUshr8h vn 14) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x7240 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_ushr8h_14 vn) hCont
@[buf_isa_raw 0x7280] theorem buf_step_isaRaw_ushr8h_12 {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdUshr8h vn 12) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x7280 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_ushr8h_12 vn) hCont
@[buf_isa_raw 0x72c0] theorem buf_step_isaRaw_ushr8h_10 {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdUshr8h vn 10) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x72c0 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_ushr8h_10 vn) hCont
@[buf_isa_raw 0x7300] theorem buf_step_isaRaw_ushr8h_8 {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdUshr8h vn 8) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x7300 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_ushr8h_8 vn) hCont
@[buf_isa_raw 0x7340] theorem buf_step_isaRaw_ushr8h_6 {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdUshr8h vn 6) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x7340 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_ushr8h_6 vn) hCont
@[buf_isa_raw 0x7380] theorem buf_step_isaRaw_ushr8h_4 {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdUshr8h vn 4) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x7380 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_ushr8h_4 vn) hCont
@[buf_isa_raw 0x73c0] theorem buf_step_isaRaw_ushr8h_2 {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdUshr8h vn 2) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x73c0 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_ushr8h_2 vn) hCont
@[buf_isa_raw 0x754a] theorem buf_step_isaRaw_sli4s_10 {vd vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vd, .v128 vn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdSli4s vd vn 10) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x754a argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_sli4s_10 vd vn) hCont
@[buf_isa_raw 0x758a] theorem buf_step_isaRaw_sli4s_12 {vd vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vd, .v128 vn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdSli4s vd vn 12) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x758a argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_sli4s_12 vd vn) hCont
@[buf_isa_raw 0x76a0] theorem buf_step_isaRaw_ushr4s_11 {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdUshr4s vn 11) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x76a0 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_ushr4s_11 vn) hCont
@[buf_isa_raw 0x76c0] theorem buf_step_isaRaw_ushr4s_10 {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdUshr4s vn 10) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x76c0 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_ushr4s_10 vn) hCont
@[buf_isa_raw 0x7740] theorem buf_step_isaRaw_ushr4s_6 {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdUshr4s vn 6) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x7740 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_ushr4s_6 vn) hCont
@[buf_isa_raw 0x7760] theorem buf_step_isaRaw_ushr4s_5 {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdUshr4s vn 5) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x7760 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_ushr4s_5 vn) hCont
@[buf_isa_raw 0x77e0] theorem buf_step_isaRaw_ushr4s_1 {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdUshr4s vn 1) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x77e0 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_ushr4s_1 vn) hCont
@[buf_isa_raw 0x7a8a] theorem buf_step_isaRaw_sli2d_20 {vd vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vd, .v128 vn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdSli2d vd vn 20) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x7a8a argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_sli2d_20 vd vn) hCont
@[buf_isa_raw 0x7b0a] theorem buf_step_isaRaw_sli2d_24 {vd vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vd, .v128 vn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdSli2d vd vn 24) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x7b0a argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_sli2d_24 vd vn) hCont
@[buf_isa_raw 0xb11f] theorem buf_step_isaRaw_bic4s_0x1f {vd : BitVec 128} (hIns : envGetList env argVars = [.v128 vd]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (vd &&& dup4x32 0xffffffe0#32) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0xb11f argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_bic4s_0x1f vd) hCont
@[buf_isa_raw 0xb7f8] theorem buf_step_isaRaw_bic4s_0xf8_lsl24 {vd : BitVec 128} (hIns : envGetList env argVars = [.v128 vd]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (vd &&& dup4x32 0x07ffffff#32) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0xb7f8 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_bic4s_0xf8_lsl24 vd) hCont
@[buf_isa_raw 0xb7fc] theorem buf_step_isaRaw_bic4s_0xfc_lsl24 {vd : BitVec 128} (hIns : envGetList env argVars = [.v128 vd]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (vd &&& dup4x32 0x03ffffff#32) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0xb7fc argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_bic4s_0xfc_lsl24 vd) hCont
@[buf_isa_raw 0xb90c] theorem buf_step_isaRaw_bic8h_0x0c {vd : BitVec 128} (hIns : envGetList env argVars = [.v128 vd]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (vd &&& dup8x16 0xfff3#16) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0xb90c argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_bic8h_0x0c vd) hCont
@[buf_isa_raw 0xb93c] theorem buf_step_isaRaw_bic8h_0x3c {vd : BitVec 128} (hIns : envGetList env argVars = [.v128 vd]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (vd &&& dup8x16 0xffc3#16) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0xb93c argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_bic8h_0x3c vd) hCont
@[buf_isa_raw 0xb9fc] theorem buf_step_isaRaw_bic8h_0xfc {vd : BitVec 128} (hIns : envGetList env argVars = [.v128 vd]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (vd &&& dup8x16 0xff03#16) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0xb9fc argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_bic8h_0xfc vd) hCont
@[buf_isa_raw 0xbb0d] theorem buf_step_isaRaw_bic8h_0x0d_lsl8 {vd : BitVec 128} (hIns : envGetList env argVars = [.v128 vd]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (vd &&& dup8x16 0xf2ff#16) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0xbb0d argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_bic8h_0x0d_lsl8 vd) hCont
@[buf_isa_raw 0xbbf8] theorem buf_step_isaRaw_bic8h_0xf8_lsl8 {vd : BitVec 128} (hIns : envGetList env argVars = [.v128 vd]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (vd &&& dup8x16 0x07ff#16) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0xbbf8 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_bic8h_0xf8_lsl8 vd) hCont
@[buf_isa_raw 0xbbfc] theorem buf_step_isaRaw_bic8h_0xfc_lsl8 {vd : BitVec 128} (hIns : envGetList env argVars = [.v128 vd]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (vd &&& dup8x16 0x03ff#16) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0xbbfc argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_bic8h_0xfc_lsl8 vd) hCont

end Tier1Steppers
end
end LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SimdBridgesExt
