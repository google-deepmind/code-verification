/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs -- proof-setup: allow-public-import

/-!
# Inline Dual-Lane NEON `Keccak-f[1600]` Exact Hardware Round Algebra (`KyberSampleKeccak0a`)

Proves the `rfl`-exact 128-bit hardware round-lane identities `hwRoundLane_0..24` and 24-round fold
equations shared across all 16 inline `Keccak-f[1600]` loops (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak0a

open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (
  KeccakState keccakRoundConstants keccakRhoOffset laneGet keccakF1600Round keccakF1600
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  lane64 pack2x64 lane64_pack2x64
)
open LibsignalBinary.Proofs.Crypto.MlKem.SimdEval (
  simdAdd2d simdShl2d simdUsra2d
  lane64_simdAdd2d lane64_simdShl2d lane64_simdUsra2d
  lane64_xor lane64_and lane64_not ext_lane64
  shl_add_ushr_eq_rotateLeft add_self_add_ushr63_eq_rotateLeft1
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (
  dualLane lane64_dualLane
)

@[expose] def simdRol2d (vn : BitVec 128) (k : Nat) : BitVec 128 :=
  pack2x64 fun i => (lane64 vn i).rotateLeft k

@[simp] theorem lane64_simdRol2d (vn : BitVec 128) (k : Nat) (i : Fin 2) :
    lane64 (simdRol2d vn k) i = (lane64 vn i).rotateLeft k := by simp [simdRol2d]

@[expose] def hwRot1 (v : BitVec 128) : BitVec 128 := simdUsra2d (simdAdd2d v v) v 63
@[expose] def hwRot (v : BitVec 128) (k sc : Nat) : BitVec 128 := simdUsra2d (simdShl2d v k) v sc

private theorem lane64_hwRot1 (v : BitVec 128) (i : Fin 2) :
    lane64 (hwRot1 v) i = (lane64 v i).rotateLeft 1 := by
  unfold hwRot1
  simp only [lane64_simdUsra2d, lane64_simdAdd2d, add_self_add_ushr63_eq_rotateLeft1]

theorem simdUsra2d_shl_eq_rol (v : BitVec 128) {k : Nat} (hk0 : 0 < k) (hk64 : k < 64) :
    simdUsra2d (simdShl2d v k) v (64 - k) = simdRol2d v k := by
  apply ext_lane64 <;>
    simp only [lane64_simdUsra2d, lane64_simdShl2d, lane64_simdRol2d,
      shl_add_ushr_eq_rotateLeft _ hk0 hk64]

private theorem lane64_hwRot_2 (v : BitVec 128) (i : Fin 2) : lane64 (hwRot v 2 62) i = (lane64 v i).rotateLeft 2 := by
  unfold hwRot; rw [simdUsra2d_shl_eq_rol v (by decide) (by decide), lane64_simdRol2d]
private theorem lane64_hwRot_3 (v : BitVec 128) (i : Fin 2) : lane64 (hwRot v 3 61) i = (lane64 v i).rotateLeft 3 := by
  unfold hwRot; rw [simdUsra2d_shl_eq_rol v (by decide) (by decide), lane64_simdRol2d]
private theorem lane64_hwRot_6 (v : BitVec 128) (i : Fin 2) : lane64 (hwRot v 6 58) i = (lane64 v i).rotateLeft 6 := by
  unfold hwRot; rw [simdUsra2d_shl_eq_rol v (by decide) (by decide), lane64_simdRol2d]
private theorem lane64_hwRot_8 (v : BitVec 128) (i : Fin 2) : lane64 (hwRot v 8 56) i = (lane64 v i).rotateLeft 8 := by
  unfold hwRot; rw [simdUsra2d_shl_eq_rol v (by decide) (by decide), lane64_simdRol2d]
private theorem lane64_hwRot_10 (v : BitVec 128) (i : Fin 2) : lane64 (hwRot v 10 54) i = (lane64 v i).rotateLeft 10 := by
  unfold hwRot; rw [simdUsra2d_shl_eq_rol v (by decide) (by decide), lane64_simdRol2d]
private theorem lane64_hwRot_14 (v : BitVec 128) (i : Fin 2) : lane64 (hwRot v 14 50) i = (lane64 v i).rotateLeft 14 := by
  unfold hwRot; rw [simdUsra2d_shl_eq_rol v (by decide) (by decide), lane64_simdRol2d]
private theorem lane64_hwRot_15 (v : BitVec 128) (i : Fin 2) : lane64 (hwRot v 15 49) i = (lane64 v i).rotateLeft 15 := by
  unfold hwRot; rw [simdUsra2d_shl_eq_rol v (by decide) (by decide), lane64_simdRol2d]
private theorem lane64_hwRot_18 (v : BitVec 128) (i : Fin 2) : lane64 (hwRot v 18 46) i = (lane64 v i).rotateLeft 18 := by
  unfold hwRot; rw [simdUsra2d_shl_eq_rol v (by decide) (by decide), lane64_simdRol2d]
private theorem lane64_hwRot_20 (v : BitVec 128) (i : Fin 2) : lane64 (hwRot v 20 44) i = (lane64 v i).rotateLeft 20 := by
  unfold hwRot; rw [simdUsra2d_shl_eq_rol v (by decide) (by decide), lane64_simdRol2d]
private theorem lane64_hwRot_21 (v : BitVec 128) (i : Fin 2) : lane64 (hwRot v 21 43) i = (lane64 v i).rotateLeft 21 := by
  unfold hwRot; rw [simdUsra2d_shl_eq_rol v (by decide) (by decide), lane64_simdRol2d]
private theorem lane64_hwRot_25 (v : BitVec 128) (i : Fin 2) : lane64 (hwRot v 25 39) i = (lane64 v i).rotateLeft 25 := by
  unfold hwRot; rw [simdUsra2d_shl_eq_rol v (by decide) (by decide), lane64_simdRol2d]
private theorem lane64_hwRot_27 (v : BitVec 128) (i : Fin 2) : lane64 (hwRot v 27 37) i = (lane64 v i).rotateLeft 27 := by
  unfold hwRot; rw [simdUsra2d_shl_eq_rol v (by decide) (by decide), lane64_simdRol2d]
private theorem lane64_hwRot_28 (v : BitVec 128) (i : Fin 2) : lane64 (hwRot v 28 36) i = (lane64 v i).rotateLeft 28 := by
  unfold hwRot; rw [simdUsra2d_shl_eq_rol v (by decide) (by decide), lane64_simdRol2d]
private theorem lane64_hwRot_36 (v : BitVec 128) (i : Fin 2) : lane64 (hwRot v 36 28) i = (lane64 v i).rotateLeft 36 := by
  unfold hwRot; rw [simdUsra2d_shl_eq_rol v (by decide) (by decide), lane64_simdRol2d]
private theorem lane64_hwRot_39 (v : BitVec 128) (i : Fin 2) : lane64 (hwRot v 39 25) i = (lane64 v i).rotateLeft 39 := by
  unfold hwRot; rw [simdUsra2d_shl_eq_rol v (by decide) (by decide), lane64_simdRol2d]
private theorem lane64_hwRot_41 (v : BitVec 128) (i : Fin 2) : lane64 (hwRot v 41 23) i = (lane64 v i).rotateLeft 41 := by
  unfold hwRot; rw [simdUsra2d_shl_eq_rol v (by decide) (by decide), lane64_simdRol2d]
private theorem lane64_hwRot_43 (v : BitVec 128) (i : Fin 2) : lane64 (hwRot v 43 21) i = (lane64 v i).rotateLeft 43 := by
  unfold hwRot; rw [simdUsra2d_shl_eq_rol v (by decide) (by decide), lane64_simdRol2d]
private theorem lane64_hwRot_44 (v : BitVec 128) (i : Fin 2) : lane64 (hwRot v 44 20) i = (lane64 v i).rotateLeft 44 := by
  unfold hwRot; rw [simdUsra2d_shl_eq_rol v (by decide) (by decide), lane64_simdRol2d]
private theorem lane64_hwRot_45 (v : BitVec 128) (i : Fin 2) : lane64 (hwRot v 45 19) i = (lane64 v i).rotateLeft 45 := by
  unfold hwRot; rw [simdUsra2d_shl_eq_rol v (by decide) (by decide), lane64_simdRol2d]
private theorem lane64_hwRot_55 (v : BitVec 128) (i : Fin 2) : lane64 (hwRot v 55 9) i = (lane64 v i).rotateLeft 55 := by
  unfold hwRot; rw [simdUsra2d_shl_eq_rol v (by decide) (by decide), lane64_simdRol2d]
private theorem lane64_hwRot_56 (v : BitVec 128) (i : Fin 2) : lane64 (hwRot v 56 8) i = (lane64 v i).rotateLeft 56 := by
  unfold hwRot; rw [simdUsra2d_shl_eq_rol v (by decide) (by decide), lane64_simdRol2d]
private theorem lane64_hwRot_61 (v : BitVec 128) (i : Fin 2) : lane64 (hwRot v 61 3) i = (lane64 v i).rotateLeft 61 := by
  unfold hwRot; rw [simdUsra2d_shl_eq_rol v (by decide) (by decide), lane64_simdRol2d]
private theorem lane64_hwRot_62 (v : BitVec 128) (i : Fin 2) : lane64 (hwRot v 62 2) i = (lane64 v i).rotateLeft 62 := by
  unfold hwRot; rw [simdUsra2d_shl_eq_rol v (by decide) (by decide), lane64_simdRol2d]

@[simp] theorem lane64_dualLane_0 (s0 s1 : KeccakState) (idx : Nat) :
    lane64 (dualLane s0 s1 idx) ⟨0, by decide⟩ = s0.getD idx 0#64 := by simp [lane64_dualLane]

@[simp] theorem lane64_dualLane_1 (s0 s1 : KeccakState) (idx : Nat) :
    lane64 (dualLane s0 s1 idx) ⟨1, by decide⟩ = s1.getD idx 0#64 := by simp [lane64_dualLane]

@[simp] theorem lane64_pack2x64_const_0 (x : BitVec 64) :
    lane64 (pack2x64 fun _ => x) ⟨0, by decide⟩ = x := by simp [lane64_pack2x64]

@[simp] theorem lane64_pack2x64_const_1 (x : BitVec 64) :
    lane64 (pack2x64 fun _ => x) ⟨1, by decide⟩ = x := by simp [lane64_pack2x64]

private theorem bv64_rot0 (x : BitVec 64) : x.rotateLeft 0 = x := by
  ext i hi; simp

private theorem hw_col_eq (a b c d e : BitVec 64) :
    (((b ^^^ a) ^^^ (c ^^^ d)) ^^^ e) = ((((a ^^^ b) ^^^ c) ^^^ d) ^^^ e) := by
  rw [BitVec.xor_comm b a, ← BitVec.xor_assoc (a ^^^ b) c d]

private theorem hw_d_rot_left (cn cp : BitVec 64) :
    cn.rotateLeft 1 ^^^ cp = cp ^^^ cn.rotateLeft 1 := BitVec.xor_comm _ _

private theorem hw_a_comm (cp cn si : BitVec 64) :
    (cp ^^^ cn.rotateLeft 1) ^^^ si = si ^^^ (cp ^^^ cn.rotateLeft 1) := BitVec.xor_comm _ _

private theorem hw_chi_norm (b0 b1 b2 : BitVec 64) :
    (b2 &&& ~~~b1) ^^^ b0 = b0 ^^^ (~~~b1 &&& b2) := by
  rw [BitVec.and_comm b2 (~~~b1), BitVec.xor_comm]

private theorem hw_iota_norm (a0 b1 b2 rc : BitVec 64) :
    (b2 &&& ~~~b1) ^^^ (rc ^^^ a0) = (a0 ^^^ (~~~b1 &&& b2)) ^^^ rc := by
  rw [BitVec.and_comm b2 (~~~b1),
    BitVec.xor_comm rc a0, BitVec.xor_comm (~~~b1 &&& b2) (a0 ^^^ rc),
    BitVec.xor_assoc a0 rc _, BitVec.xor_comm rc (~~~b1 &&& b2),
    ← BitVec.xor_assoc a0 _ rc]

@[expose] def hwC0 (s0 s1 : KeccakState) : BitVec 128 :=
  (((dualLane s0 s1 5 ^^^ dualLane s0 s1 0) ^^^ (dualLane s0 s1 10 ^^^ dualLane s0 s1 15)) ^^^ dualLane s0 s1 20)
private theorem lane64_hwC0_0 (s0 s1 : KeccakState) :
    lane64 (hwC0 s0 s1) ⟨0, by decide⟩ = ((((s0.getD 0 0#64 ^^^ s0.getD 5 0#64) ^^^ s0.getD 10 0#64) ^^^ s0.getD 15 0#64) ^^^ s0.getD 20 0#64) := by
  unfold hwC0; simp only [lane64_xor, lane64_dualLane_0]; exact hw_col_eq _ _ _ _ _
private theorem lane64_hwC0_1 (s0 s1 : KeccakState) :
    lane64 (hwC0 s0 s1) ⟨1, by decide⟩ = ((((s1.getD 0 0#64 ^^^ s1.getD 5 0#64) ^^^ s1.getD 10 0#64) ^^^ s1.getD 15 0#64) ^^^ s1.getD 20 0#64) := by
  unfold hwC0; simp only [lane64_xor, lane64_dualLane_1]; exact hw_col_eq _ _ _ _ _
@[expose] def hwC1 (s0 s1 : KeccakState) : BitVec 128 :=
  (((dualLane s0 s1 6 ^^^ dualLane s0 s1 1) ^^^ (dualLane s0 s1 11 ^^^ dualLane s0 s1 16)) ^^^ dualLane s0 s1 21)
private theorem lane64_hwC1_0 (s0 s1 : KeccakState) :
    lane64 (hwC1 s0 s1) ⟨0, by decide⟩ = ((((s0.getD 1 0#64 ^^^ s0.getD 6 0#64) ^^^ s0.getD 11 0#64) ^^^ s0.getD 16 0#64) ^^^ s0.getD 21 0#64) := by
  unfold hwC1; simp only [lane64_xor, lane64_dualLane_0]; exact hw_col_eq _ _ _ _ _
private theorem lane64_hwC1_1 (s0 s1 : KeccakState) :
    lane64 (hwC1 s0 s1) ⟨1, by decide⟩ = ((((s1.getD 1 0#64 ^^^ s1.getD 6 0#64) ^^^ s1.getD 11 0#64) ^^^ s1.getD 16 0#64) ^^^ s1.getD 21 0#64) := by
  unfold hwC1; simp only [lane64_xor, lane64_dualLane_1]; exact hw_col_eq _ _ _ _ _
@[expose] def hwC2 (s0 s1 : KeccakState) : BitVec 128 :=
  (((dualLane s0 s1 7 ^^^ dualLane s0 s1 2) ^^^ (dualLane s0 s1 12 ^^^ dualLane s0 s1 17)) ^^^ dualLane s0 s1 22)
private theorem lane64_hwC2_0 (s0 s1 : KeccakState) :
    lane64 (hwC2 s0 s1) ⟨0, by decide⟩ = ((((s0.getD 2 0#64 ^^^ s0.getD 7 0#64) ^^^ s0.getD 12 0#64) ^^^ s0.getD 17 0#64) ^^^ s0.getD 22 0#64) := by
  unfold hwC2; simp only [lane64_xor, lane64_dualLane_0]; exact hw_col_eq _ _ _ _ _
private theorem lane64_hwC2_1 (s0 s1 : KeccakState) :
    lane64 (hwC2 s0 s1) ⟨1, by decide⟩ = ((((s1.getD 2 0#64 ^^^ s1.getD 7 0#64) ^^^ s1.getD 12 0#64) ^^^ s1.getD 17 0#64) ^^^ s1.getD 22 0#64) := by
  unfold hwC2; simp only [lane64_xor, lane64_dualLane_1]; exact hw_col_eq _ _ _ _ _
@[expose] def hwC3 (s0 s1 : KeccakState) : BitVec 128 :=
  (((dualLane s0 s1 8 ^^^ dualLane s0 s1 3) ^^^ (dualLane s0 s1 13 ^^^ dualLane s0 s1 18)) ^^^ dualLane s0 s1 23)
private theorem lane64_hwC3_0 (s0 s1 : KeccakState) :
    lane64 (hwC3 s0 s1) ⟨0, by decide⟩ = ((((s0.getD 3 0#64 ^^^ s0.getD 8 0#64) ^^^ s0.getD 13 0#64) ^^^ s0.getD 18 0#64) ^^^ s0.getD 23 0#64) := by
  unfold hwC3; simp only [lane64_xor, lane64_dualLane_0]; exact hw_col_eq _ _ _ _ _
private theorem lane64_hwC3_1 (s0 s1 : KeccakState) :
    lane64 (hwC3 s0 s1) ⟨1, by decide⟩ = ((((s1.getD 3 0#64 ^^^ s1.getD 8 0#64) ^^^ s1.getD 13 0#64) ^^^ s1.getD 18 0#64) ^^^ s1.getD 23 0#64) := by
  unfold hwC3; simp only [lane64_xor, lane64_dualLane_1]; exact hw_col_eq _ _ _ _ _
@[expose] def hwC4 (s0 s1 : KeccakState) : BitVec 128 :=
  (((dualLane s0 s1 9 ^^^ dualLane s0 s1 4) ^^^ (dualLane s0 s1 14 ^^^ dualLane s0 s1 19)) ^^^ dualLane s0 s1 24)
private theorem lane64_hwC4_0 (s0 s1 : KeccakState) :
    lane64 (hwC4 s0 s1) ⟨0, by decide⟩ = ((((s0.getD 4 0#64 ^^^ s0.getD 9 0#64) ^^^ s0.getD 14 0#64) ^^^ s0.getD 19 0#64) ^^^ s0.getD 24 0#64) := by
  unfold hwC4; simp only [lane64_xor, lane64_dualLane_0]; exact hw_col_eq _ _ _ _ _
private theorem lane64_hwC4_1 (s0 s1 : KeccakState) :
    lane64 (hwC4 s0 s1) ⟨1, by decide⟩ = ((((s1.getD 4 0#64 ^^^ s1.getD 9 0#64) ^^^ s1.getD 14 0#64) ^^^ s1.getD 19 0#64) ^^^ s1.getD 24 0#64) := by
  unfold hwC4; simp only [lane64_xor, lane64_dualLane_1]; exact hw_col_eq _ _ _ _ _

private theorem getD_ofFn {n : Nat} (f : Fin n → BitVec 64) (i : Nat)
    (hi : i < n := by decide) :
    (Array.ofFn f).getD i 0#64 = f ⟨i, hi⟩ := by simp [Array.getD, hi]

private theorem keccakF1600Round_getD_0 (s : KeccakState) (rc : BitVec 64) :
    (keccakF1600Round s rc).getD 0 0#64 = (((s.getD 0 0#64 ^^^ (((((s.getD 4 0#64 ^^^ s.getD 9 0#64) ^^^ s.getD 14 0#64) ^^^ s.getD 19 0#64) ^^^ s.getD 24 0#64) ^^^ (((((s.getD 1 0#64 ^^^ s.getD 6 0#64) ^^^ s.getD 11 0#64) ^^^ s.getD 16 0#64) ^^^ s.getD 21 0#64)).rotateLeft 1)).rotateLeft 0 ^^^ ((~~~(s.getD 6 0#64 ^^^ (((((s.getD 0 0#64 ^^^ s.getD 5 0#64) ^^^ s.getD 10 0#64) ^^^ s.getD 15 0#64) ^^^ s.getD 20 0#64) ^^^ (((((s.getD 2 0#64 ^^^ s.getD 7 0#64) ^^^ s.getD 12 0#64) ^^^ s.getD 17 0#64) ^^^ s.getD 22 0#64)).rotateLeft 1)).rotateLeft 44) &&& (s.getD 12 0#64 ^^^ (((((s.getD 1 0#64 ^^^ s.getD 6 0#64) ^^^ s.getD 11 0#64) ^^^ s.getD 16 0#64) ^^^ s.getD 21 0#64) ^^^ (((((s.getD 3 0#64 ^^^ s.getD 8 0#64) ^^^ s.getD 13 0#64) ^^^ s.getD 18 0#64) ^^^ s.getD 23 0#64)).rotateLeft 1)).rotateLeft 43)) ^^^ rc) := by
  simp (config := { decide := true }) only [keccakF1600Round, laneGet, keccakRhoOffset, getD_ofFn, ↓reduceIte]
private theorem keccakF1600Round_getD_1 (s : KeccakState) (rc : BitVec 64) :
    (keccakF1600Round s rc).getD 1 0#64 = ((s.getD 6 0#64 ^^^ (((((s.getD 0 0#64 ^^^ s.getD 5 0#64) ^^^ s.getD 10 0#64) ^^^ s.getD 15 0#64) ^^^ s.getD 20 0#64) ^^^ (((((s.getD 2 0#64 ^^^ s.getD 7 0#64) ^^^ s.getD 12 0#64) ^^^ s.getD 17 0#64) ^^^ s.getD 22 0#64)).rotateLeft 1)).rotateLeft 44 ^^^ ((~~~(s.getD 12 0#64 ^^^ (((((s.getD 1 0#64 ^^^ s.getD 6 0#64) ^^^ s.getD 11 0#64) ^^^ s.getD 16 0#64) ^^^ s.getD 21 0#64) ^^^ (((((s.getD 3 0#64 ^^^ s.getD 8 0#64) ^^^ s.getD 13 0#64) ^^^ s.getD 18 0#64) ^^^ s.getD 23 0#64)).rotateLeft 1)).rotateLeft 43) &&& (s.getD 18 0#64 ^^^ (((((s.getD 2 0#64 ^^^ s.getD 7 0#64) ^^^ s.getD 12 0#64) ^^^ s.getD 17 0#64) ^^^ s.getD 22 0#64) ^^^ (((((s.getD 4 0#64 ^^^ s.getD 9 0#64) ^^^ s.getD 14 0#64) ^^^ s.getD 19 0#64) ^^^ s.getD 24 0#64)).rotateLeft 1)).rotateLeft 21)) := by
  simp (config := { decide := true }) only [keccakF1600Round, laneGet, keccakRhoOffset, getD_ofFn, ↓reduceIte]
private theorem keccakF1600Round_getD_2 (s : KeccakState) (rc : BitVec 64) :
    (keccakF1600Round s rc).getD 2 0#64 = ((s.getD 12 0#64 ^^^ (((((s.getD 1 0#64 ^^^ s.getD 6 0#64) ^^^ s.getD 11 0#64) ^^^ s.getD 16 0#64) ^^^ s.getD 21 0#64) ^^^ (((((s.getD 3 0#64 ^^^ s.getD 8 0#64) ^^^ s.getD 13 0#64) ^^^ s.getD 18 0#64) ^^^ s.getD 23 0#64)).rotateLeft 1)).rotateLeft 43 ^^^ ((~~~(s.getD 18 0#64 ^^^ (((((s.getD 2 0#64 ^^^ s.getD 7 0#64) ^^^ s.getD 12 0#64) ^^^ s.getD 17 0#64) ^^^ s.getD 22 0#64) ^^^ (((((s.getD 4 0#64 ^^^ s.getD 9 0#64) ^^^ s.getD 14 0#64) ^^^ s.getD 19 0#64) ^^^ s.getD 24 0#64)).rotateLeft 1)).rotateLeft 21) &&& (s.getD 24 0#64 ^^^ (((((s.getD 3 0#64 ^^^ s.getD 8 0#64) ^^^ s.getD 13 0#64) ^^^ s.getD 18 0#64) ^^^ s.getD 23 0#64) ^^^ (((((s.getD 0 0#64 ^^^ s.getD 5 0#64) ^^^ s.getD 10 0#64) ^^^ s.getD 15 0#64) ^^^ s.getD 20 0#64)).rotateLeft 1)).rotateLeft 14)) := by
  simp (config := { decide := true }) only [keccakF1600Round, laneGet, keccakRhoOffset, getD_ofFn, ↓reduceIte]
private theorem keccakF1600Round_getD_3 (s : KeccakState) (rc : BitVec 64) :
    (keccakF1600Round s rc).getD 3 0#64 = ((s.getD 18 0#64 ^^^ (((((s.getD 2 0#64 ^^^ s.getD 7 0#64) ^^^ s.getD 12 0#64) ^^^ s.getD 17 0#64) ^^^ s.getD 22 0#64) ^^^ (((((s.getD 4 0#64 ^^^ s.getD 9 0#64) ^^^ s.getD 14 0#64) ^^^ s.getD 19 0#64) ^^^ s.getD 24 0#64)).rotateLeft 1)).rotateLeft 21 ^^^ ((~~~(s.getD 24 0#64 ^^^ (((((s.getD 3 0#64 ^^^ s.getD 8 0#64) ^^^ s.getD 13 0#64) ^^^ s.getD 18 0#64) ^^^ s.getD 23 0#64) ^^^ (((((s.getD 0 0#64 ^^^ s.getD 5 0#64) ^^^ s.getD 10 0#64) ^^^ s.getD 15 0#64) ^^^ s.getD 20 0#64)).rotateLeft 1)).rotateLeft 14) &&& (s.getD 0 0#64 ^^^ (((((s.getD 4 0#64 ^^^ s.getD 9 0#64) ^^^ s.getD 14 0#64) ^^^ s.getD 19 0#64) ^^^ s.getD 24 0#64) ^^^ (((((s.getD 1 0#64 ^^^ s.getD 6 0#64) ^^^ s.getD 11 0#64) ^^^ s.getD 16 0#64) ^^^ s.getD 21 0#64)).rotateLeft 1)).rotateLeft 0)) := by
  simp (config := { decide := true }) only [keccakF1600Round, laneGet, keccakRhoOffset, getD_ofFn, ↓reduceIte]
private theorem keccakF1600Round_getD_4 (s : KeccakState) (rc : BitVec 64) :
    (keccakF1600Round s rc).getD 4 0#64 = ((s.getD 24 0#64 ^^^ (((((s.getD 3 0#64 ^^^ s.getD 8 0#64) ^^^ s.getD 13 0#64) ^^^ s.getD 18 0#64) ^^^ s.getD 23 0#64) ^^^ (((((s.getD 0 0#64 ^^^ s.getD 5 0#64) ^^^ s.getD 10 0#64) ^^^ s.getD 15 0#64) ^^^ s.getD 20 0#64)).rotateLeft 1)).rotateLeft 14 ^^^ ((~~~(s.getD 0 0#64 ^^^ (((((s.getD 4 0#64 ^^^ s.getD 9 0#64) ^^^ s.getD 14 0#64) ^^^ s.getD 19 0#64) ^^^ s.getD 24 0#64) ^^^ (((((s.getD 1 0#64 ^^^ s.getD 6 0#64) ^^^ s.getD 11 0#64) ^^^ s.getD 16 0#64) ^^^ s.getD 21 0#64)).rotateLeft 1)).rotateLeft 0) &&& (s.getD 6 0#64 ^^^ (((((s.getD 0 0#64 ^^^ s.getD 5 0#64) ^^^ s.getD 10 0#64) ^^^ s.getD 15 0#64) ^^^ s.getD 20 0#64) ^^^ (((((s.getD 2 0#64 ^^^ s.getD 7 0#64) ^^^ s.getD 12 0#64) ^^^ s.getD 17 0#64) ^^^ s.getD 22 0#64)).rotateLeft 1)).rotateLeft 44)) := by
  simp (config := { decide := true }) only [keccakF1600Round, laneGet, keccakRhoOffset, getD_ofFn, ↓reduceIte]
private theorem keccakF1600Round_getD_5 (s : KeccakState) (rc : BitVec 64) :
    (keccakF1600Round s rc).getD 5 0#64 = ((s.getD 3 0#64 ^^^ (((((s.getD 2 0#64 ^^^ s.getD 7 0#64) ^^^ s.getD 12 0#64) ^^^ s.getD 17 0#64) ^^^ s.getD 22 0#64) ^^^ (((((s.getD 4 0#64 ^^^ s.getD 9 0#64) ^^^ s.getD 14 0#64) ^^^ s.getD 19 0#64) ^^^ s.getD 24 0#64)).rotateLeft 1)).rotateLeft 28 ^^^ ((~~~(s.getD 9 0#64 ^^^ (((((s.getD 3 0#64 ^^^ s.getD 8 0#64) ^^^ s.getD 13 0#64) ^^^ s.getD 18 0#64) ^^^ s.getD 23 0#64) ^^^ (((((s.getD 0 0#64 ^^^ s.getD 5 0#64) ^^^ s.getD 10 0#64) ^^^ s.getD 15 0#64) ^^^ s.getD 20 0#64)).rotateLeft 1)).rotateLeft 20) &&& (s.getD 10 0#64 ^^^ (((((s.getD 4 0#64 ^^^ s.getD 9 0#64) ^^^ s.getD 14 0#64) ^^^ s.getD 19 0#64) ^^^ s.getD 24 0#64) ^^^ (((((s.getD 1 0#64 ^^^ s.getD 6 0#64) ^^^ s.getD 11 0#64) ^^^ s.getD 16 0#64) ^^^ s.getD 21 0#64)).rotateLeft 1)).rotateLeft 3)) := by
  simp (config := { decide := true }) only [keccakF1600Round, laneGet, keccakRhoOffset, getD_ofFn, ↓reduceIte]
private theorem keccakF1600Round_getD_6 (s : KeccakState) (rc : BitVec 64) :
    (keccakF1600Round s rc).getD 6 0#64 = ((s.getD 9 0#64 ^^^ (((((s.getD 3 0#64 ^^^ s.getD 8 0#64) ^^^ s.getD 13 0#64) ^^^ s.getD 18 0#64) ^^^ s.getD 23 0#64) ^^^ (((((s.getD 0 0#64 ^^^ s.getD 5 0#64) ^^^ s.getD 10 0#64) ^^^ s.getD 15 0#64) ^^^ s.getD 20 0#64)).rotateLeft 1)).rotateLeft 20 ^^^ ((~~~(s.getD 10 0#64 ^^^ (((((s.getD 4 0#64 ^^^ s.getD 9 0#64) ^^^ s.getD 14 0#64) ^^^ s.getD 19 0#64) ^^^ s.getD 24 0#64) ^^^ (((((s.getD 1 0#64 ^^^ s.getD 6 0#64) ^^^ s.getD 11 0#64) ^^^ s.getD 16 0#64) ^^^ s.getD 21 0#64)).rotateLeft 1)).rotateLeft 3) &&& (s.getD 16 0#64 ^^^ (((((s.getD 0 0#64 ^^^ s.getD 5 0#64) ^^^ s.getD 10 0#64) ^^^ s.getD 15 0#64) ^^^ s.getD 20 0#64) ^^^ (((((s.getD 2 0#64 ^^^ s.getD 7 0#64) ^^^ s.getD 12 0#64) ^^^ s.getD 17 0#64) ^^^ s.getD 22 0#64)).rotateLeft 1)).rotateLeft 45)) := by
  simp (config := { decide := true }) only [keccakF1600Round, laneGet, keccakRhoOffset, getD_ofFn, ↓reduceIte]
private theorem keccakF1600Round_getD_7 (s : KeccakState) (rc : BitVec 64) :
    (keccakF1600Round s rc).getD 7 0#64 = ((s.getD 10 0#64 ^^^ (((((s.getD 4 0#64 ^^^ s.getD 9 0#64) ^^^ s.getD 14 0#64) ^^^ s.getD 19 0#64) ^^^ s.getD 24 0#64) ^^^ (((((s.getD 1 0#64 ^^^ s.getD 6 0#64) ^^^ s.getD 11 0#64) ^^^ s.getD 16 0#64) ^^^ s.getD 21 0#64)).rotateLeft 1)).rotateLeft 3 ^^^ ((~~~(s.getD 16 0#64 ^^^ (((((s.getD 0 0#64 ^^^ s.getD 5 0#64) ^^^ s.getD 10 0#64) ^^^ s.getD 15 0#64) ^^^ s.getD 20 0#64) ^^^ (((((s.getD 2 0#64 ^^^ s.getD 7 0#64) ^^^ s.getD 12 0#64) ^^^ s.getD 17 0#64) ^^^ s.getD 22 0#64)).rotateLeft 1)).rotateLeft 45) &&& (s.getD 22 0#64 ^^^ (((((s.getD 1 0#64 ^^^ s.getD 6 0#64) ^^^ s.getD 11 0#64) ^^^ s.getD 16 0#64) ^^^ s.getD 21 0#64) ^^^ (((((s.getD 3 0#64 ^^^ s.getD 8 0#64) ^^^ s.getD 13 0#64) ^^^ s.getD 18 0#64) ^^^ s.getD 23 0#64)).rotateLeft 1)).rotateLeft 61)) := by
  simp (config := { decide := true }) only [keccakF1600Round, laneGet, keccakRhoOffset, getD_ofFn, ↓reduceIte]
private theorem keccakF1600Round_getD_8 (s : KeccakState) (rc : BitVec 64) :
    (keccakF1600Round s rc).getD 8 0#64 = ((s.getD 16 0#64 ^^^ (((((s.getD 0 0#64 ^^^ s.getD 5 0#64) ^^^ s.getD 10 0#64) ^^^ s.getD 15 0#64) ^^^ s.getD 20 0#64) ^^^ (((((s.getD 2 0#64 ^^^ s.getD 7 0#64) ^^^ s.getD 12 0#64) ^^^ s.getD 17 0#64) ^^^ s.getD 22 0#64)).rotateLeft 1)).rotateLeft 45 ^^^ ((~~~(s.getD 22 0#64 ^^^ (((((s.getD 1 0#64 ^^^ s.getD 6 0#64) ^^^ s.getD 11 0#64) ^^^ s.getD 16 0#64) ^^^ s.getD 21 0#64) ^^^ (((((s.getD 3 0#64 ^^^ s.getD 8 0#64) ^^^ s.getD 13 0#64) ^^^ s.getD 18 0#64) ^^^ s.getD 23 0#64)).rotateLeft 1)).rotateLeft 61) &&& (s.getD 3 0#64 ^^^ (((((s.getD 2 0#64 ^^^ s.getD 7 0#64) ^^^ s.getD 12 0#64) ^^^ s.getD 17 0#64) ^^^ s.getD 22 0#64) ^^^ (((((s.getD 4 0#64 ^^^ s.getD 9 0#64) ^^^ s.getD 14 0#64) ^^^ s.getD 19 0#64) ^^^ s.getD 24 0#64)).rotateLeft 1)).rotateLeft 28)) := by
  simp (config := { decide := true }) only [keccakF1600Round, laneGet, keccakRhoOffset, getD_ofFn, ↓reduceIte]
private theorem keccakF1600Round_getD_9 (s : KeccakState) (rc : BitVec 64) :
    (keccakF1600Round s rc).getD 9 0#64 = ((s.getD 22 0#64 ^^^ (((((s.getD 1 0#64 ^^^ s.getD 6 0#64) ^^^ s.getD 11 0#64) ^^^ s.getD 16 0#64) ^^^ s.getD 21 0#64) ^^^ (((((s.getD 3 0#64 ^^^ s.getD 8 0#64) ^^^ s.getD 13 0#64) ^^^ s.getD 18 0#64) ^^^ s.getD 23 0#64)).rotateLeft 1)).rotateLeft 61 ^^^ ((~~~(s.getD 3 0#64 ^^^ (((((s.getD 2 0#64 ^^^ s.getD 7 0#64) ^^^ s.getD 12 0#64) ^^^ s.getD 17 0#64) ^^^ s.getD 22 0#64) ^^^ (((((s.getD 4 0#64 ^^^ s.getD 9 0#64) ^^^ s.getD 14 0#64) ^^^ s.getD 19 0#64) ^^^ s.getD 24 0#64)).rotateLeft 1)).rotateLeft 28) &&& (s.getD 9 0#64 ^^^ (((((s.getD 3 0#64 ^^^ s.getD 8 0#64) ^^^ s.getD 13 0#64) ^^^ s.getD 18 0#64) ^^^ s.getD 23 0#64) ^^^ (((((s.getD 0 0#64 ^^^ s.getD 5 0#64) ^^^ s.getD 10 0#64) ^^^ s.getD 15 0#64) ^^^ s.getD 20 0#64)).rotateLeft 1)).rotateLeft 20)) := by
  simp (config := { decide := true }) only [keccakF1600Round, laneGet, keccakRhoOffset, getD_ofFn, ↓reduceIte]
private theorem keccakF1600Round_getD_10 (s : KeccakState) (rc : BitVec 64) :
    (keccakF1600Round s rc).getD 10 0#64 = ((s.getD 1 0#64 ^^^ (((((s.getD 0 0#64 ^^^ s.getD 5 0#64) ^^^ s.getD 10 0#64) ^^^ s.getD 15 0#64) ^^^ s.getD 20 0#64) ^^^ (((((s.getD 2 0#64 ^^^ s.getD 7 0#64) ^^^ s.getD 12 0#64) ^^^ s.getD 17 0#64) ^^^ s.getD 22 0#64)).rotateLeft 1)).rotateLeft 1 ^^^ ((~~~(s.getD 7 0#64 ^^^ (((((s.getD 1 0#64 ^^^ s.getD 6 0#64) ^^^ s.getD 11 0#64) ^^^ s.getD 16 0#64) ^^^ s.getD 21 0#64) ^^^ (((((s.getD 3 0#64 ^^^ s.getD 8 0#64) ^^^ s.getD 13 0#64) ^^^ s.getD 18 0#64) ^^^ s.getD 23 0#64)).rotateLeft 1)).rotateLeft 6) &&& (s.getD 13 0#64 ^^^ (((((s.getD 2 0#64 ^^^ s.getD 7 0#64) ^^^ s.getD 12 0#64) ^^^ s.getD 17 0#64) ^^^ s.getD 22 0#64) ^^^ (((((s.getD 4 0#64 ^^^ s.getD 9 0#64) ^^^ s.getD 14 0#64) ^^^ s.getD 19 0#64) ^^^ s.getD 24 0#64)).rotateLeft 1)).rotateLeft 25)) := by
  simp (config := { decide := true }) only [keccakF1600Round, laneGet, keccakRhoOffset, getD_ofFn, ↓reduceIte]
private theorem keccakF1600Round_getD_11 (s : KeccakState) (rc : BitVec 64) :
    (keccakF1600Round s rc).getD 11 0#64 = ((s.getD 7 0#64 ^^^ (((((s.getD 1 0#64 ^^^ s.getD 6 0#64) ^^^ s.getD 11 0#64) ^^^ s.getD 16 0#64) ^^^ s.getD 21 0#64) ^^^ (((((s.getD 3 0#64 ^^^ s.getD 8 0#64) ^^^ s.getD 13 0#64) ^^^ s.getD 18 0#64) ^^^ s.getD 23 0#64)).rotateLeft 1)).rotateLeft 6 ^^^ ((~~~(s.getD 13 0#64 ^^^ (((((s.getD 2 0#64 ^^^ s.getD 7 0#64) ^^^ s.getD 12 0#64) ^^^ s.getD 17 0#64) ^^^ s.getD 22 0#64) ^^^ (((((s.getD 4 0#64 ^^^ s.getD 9 0#64) ^^^ s.getD 14 0#64) ^^^ s.getD 19 0#64) ^^^ s.getD 24 0#64)).rotateLeft 1)).rotateLeft 25) &&& (s.getD 19 0#64 ^^^ (((((s.getD 3 0#64 ^^^ s.getD 8 0#64) ^^^ s.getD 13 0#64) ^^^ s.getD 18 0#64) ^^^ s.getD 23 0#64) ^^^ (((((s.getD 0 0#64 ^^^ s.getD 5 0#64) ^^^ s.getD 10 0#64) ^^^ s.getD 15 0#64) ^^^ s.getD 20 0#64)).rotateLeft 1)).rotateLeft 8)) := by
  simp (config := { decide := true }) only [keccakF1600Round, laneGet, keccakRhoOffset, getD_ofFn, ↓reduceIte]
private theorem keccakF1600Round_getD_12 (s : KeccakState) (rc : BitVec 64) :
    (keccakF1600Round s rc).getD 12 0#64 = ((s.getD 13 0#64 ^^^ (((((s.getD 2 0#64 ^^^ s.getD 7 0#64) ^^^ s.getD 12 0#64) ^^^ s.getD 17 0#64) ^^^ s.getD 22 0#64) ^^^ (((((s.getD 4 0#64 ^^^ s.getD 9 0#64) ^^^ s.getD 14 0#64) ^^^ s.getD 19 0#64) ^^^ s.getD 24 0#64)).rotateLeft 1)).rotateLeft 25 ^^^ ((~~~(s.getD 19 0#64 ^^^ (((((s.getD 3 0#64 ^^^ s.getD 8 0#64) ^^^ s.getD 13 0#64) ^^^ s.getD 18 0#64) ^^^ s.getD 23 0#64) ^^^ (((((s.getD 0 0#64 ^^^ s.getD 5 0#64) ^^^ s.getD 10 0#64) ^^^ s.getD 15 0#64) ^^^ s.getD 20 0#64)).rotateLeft 1)).rotateLeft 8) &&& (s.getD 20 0#64 ^^^ (((((s.getD 4 0#64 ^^^ s.getD 9 0#64) ^^^ s.getD 14 0#64) ^^^ s.getD 19 0#64) ^^^ s.getD 24 0#64) ^^^ (((((s.getD 1 0#64 ^^^ s.getD 6 0#64) ^^^ s.getD 11 0#64) ^^^ s.getD 16 0#64) ^^^ s.getD 21 0#64)).rotateLeft 1)).rotateLeft 18)) := by
  simp (config := { decide := true }) only [keccakF1600Round, laneGet, keccakRhoOffset, getD_ofFn, ↓reduceIte]
private theorem keccakF1600Round_getD_13 (s : KeccakState) (rc : BitVec 64) :
    (keccakF1600Round s rc).getD 13 0#64 = ((s.getD 19 0#64 ^^^ (((((s.getD 3 0#64 ^^^ s.getD 8 0#64) ^^^ s.getD 13 0#64) ^^^ s.getD 18 0#64) ^^^ s.getD 23 0#64) ^^^ (((((s.getD 0 0#64 ^^^ s.getD 5 0#64) ^^^ s.getD 10 0#64) ^^^ s.getD 15 0#64) ^^^ s.getD 20 0#64)).rotateLeft 1)).rotateLeft 8 ^^^ ((~~~(s.getD 20 0#64 ^^^ (((((s.getD 4 0#64 ^^^ s.getD 9 0#64) ^^^ s.getD 14 0#64) ^^^ s.getD 19 0#64) ^^^ s.getD 24 0#64) ^^^ (((((s.getD 1 0#64 ^^^ s.getD 6 0#64) ^^^ s.getD 11 0#64) ^^^ s.getD 16 0#64) ^^^ s.getD 21 0#64)).rotateLeft 1)).rotateLeft 18) &&& (s.getD 1 0#64 ^^^ (((((s.getD 0 0#64 ^^^ s.getD 5 0#64) ^^^ s.getD 10 0#64) ^^^ s.getD 15 0#64) ^^^ s.getD 20 0#64) ^^^ (((((s.getD 2 0#64 ^^^ s.getD 7 0#64) ^^^ s.getD 12 0#64) ^^^ s.getD 17 0#64) ^^^ s.getD 22 0#64)).rotateLeft 1)).rotateLeft 1)) := by
  simp (config := { decide := true }) only [keccakF1600Round, laneGet, keccakRhoOffset, getD_ofFn, ↓reduceIte]
private theorem keccakF1600Round_getD_14 (s : KeccakState) (rc : BitVec 64) :
    (keccakF1600Round s rc).getD 14 0#64 = ((s.getD 20 0#64 ^^^ (((((s.getD 4 0#64 ^^^ s.getD 9 0#64) ^^^ s.getD 14 0#64) ^^^ s.getD 19 0#64) ^^^ s.getD 24 0#64) ^^^ (((((s.getD 1 0#64 ^^^ s.getD 6 0#64) ^^^ s.getD 11 0#64) ^^^ s.getD 16 0#64) ^^^ s.getD 21 0#64)).rotateLeft 1)).rotateLeft 18 ^^^ ((~~~(s.getD 1 0#64 ^^^ (((((s.getD 0 0#64 ^^^ s.getD 5 0#64) ^^^ s.getD 10 0#64) ^^^ s.getD 15 0#64) ^^^ s.getD 20 0#64) ^^^ (((((s.getD 2 0#64 ^^^ s.getD 7 0#64) ^^^ s.getD 12 0#64) ^^^ s.getD 17 0#64) ^^^ s.getD 22 0#64)).rotateLeft 1)).rotateLeft 1) &&& (s.getD 7 0#64 ^^^ (((((s.getD 1 0#64 ^^^ s.getD 6 0#64) ^^^ s.getD 11 0#64) ^^^ s.getD 16 0#64) ^^^ s.getD 21 0#64) ^^^ (((((s.getD 3 0#64 ^^^ s.getD 8 0#64) ^^^ s.getD 13 0#64) ^^^ s.getD 18 0#64) ^^^ s.getD 23 0#64)).rotateLeft 1)).rotateLeft 6)) := by
  simp (config := { decide := true }) only [keccakF1600Round, laneGet, keccakRhoOffset, getD_ofFn, ↓reduceIte]
private theorem keccakF1600Round_getD_15 (s : KeccakState) (rc : BitVec 64) :
    (keccakF1600Round s rc).getD 15 0#64 = ((s.getD 4 0#64 ^^^ (((((s.getD 3 0#64 ^^^ s.getD 8 0#64) ^^^ s.getD 13 0#64) ^^^ s.getD 18 0#64) ^^^ s.getD 23 0#64) ^^^ (((((s.getD 0 0#64 ^^^ s.getD 5 0#64) ^^^ s.getD 10 0#64) ^^^ s.getD 15 0#64) ^^^ s.getD 20 0#64)).rotateLeft 1)).rotateLeft 27 ^^^ ((~~~(s.getD 5 0#64 ^^^ (((((s.getD 4 0#64 ^^^ s.getD 9 0#64) ^^^ s.getD 14 0#64) ^^^ s.getD 19 0#64) ^^^ s.getD 24 0#64) ^^^ (((((s.getD 1 0#64 ^^^ s.getD 6 0#64) ^^^ s.getD 11 0#64) ^^^ s.getD 16 0#64) ^^^ s.getD 21 0#64)).rotateLeft 1)).rotateLeft 36) &&& (s.getD 11 0#64 ^^^ (((((s.getD 0 0#64 ^^^ s.getD 5 0#64) ^^^ s.getD 10 0#64) ^^^ s.getD 15 0#64) ^^^ s.getD 20 0#64) ^^^ (((((s.getD 2 0#64 ^^^ s.getD 7 0#64) ^^^ s.getD 12 0#64) ^^^ s.getD 17 0#64) ^^^ s.getD 22 0#64)).rotateLeft 1)).rotateLeft 10)) := by
  simp (config := { decide := true }) only [keccakF1600Round, laneGet, keccakRhoOffset, getD_ofFn, ↓reduceIte]
private theorem keccakF1600Round_getD_16 (s : KeccakState) (rc : BitVec 64) :
    (keccakF1600Round s rc).getD 16 0#64 = ((s.getD 5 0#64 ^^^ (((((s.getD 4 0#64 ^^^ s.getD 9 0#64) ^^^ s.getD 14 0#64) ^^^ s.getD 19 0#64) ^^^ s.getD 24 0#64) ^^^ (((((s.getD 1 0#64 ^^^ s.getD 6 0#64) ^^^ s.getD 11 0#64) ^^^ s.getD 16 0#64) ^^^ s.getD 21 0#64)).rotateLeft 1)).rotateLeft 36 ^^^ ((~~~(s.getD 11 0#64 ^^^ (((((s.getD 0 0#64 ^^^ s.getD 5 0#64) ^^^ s.getD 10 0#64) ^^^ s.getD 15 0#64) ^^^ s.getD 20 0#64) ^^^ (((((s.getD 2 0#64 ^^^ s.getD 7 0#64) ^^^ s.getD 12 0#64) ^^^ s.getD 17 0#64) ^^^ s.getD 22 0#64)).rotateLeft 1)).rotateLeft 10) &&& (s.getD 17 0#64 ^^^ (((((s.getD 1 0#64 ^^^ s.getD 6 0#64) ^^^ s.getD 11 0#64) ^^^ s.getD 16 0#64) ^^^ s.getD 21 0#64) ^^^ (((((s.getD 3 0#64 ^^^ s.getD 8 0#64) ^^^ s.getD 13 0#64) ^^^ s.getD 18 0#64) ^^^ s.getD 23 0#64)).rotateLeft 1)).rotateLeft 15)) := by
  simp (config := { decide := true }) only [keccakF1600Round, laneGet, keccakRhoOffset, getD_ofFn, ↓reduceIte]
private theorem keccakF1600Round_getD_17 (s : KeccakState) (rc : BitVec 64) :
    (keccakF1600Round s rc).getD 17 0#64 = ((s.getD 11 0#64 ^^^ (((((s.getD 0 0#64 ^^^ s.getD 5 0#64) ^^^ s.getD 10 0#64) ^^^ s.getD 15 0#64) ^^^ s.getD 20 0#64) ^^^ (((((s.getD 2 0#64 ^^^ s.getD 7 0#64) ^^^ s.getD 12 0#64) ^^^ s.getD 17 0#64) ^^^ s.getD 22 0#64)).rotateLeft 1)).rotateLeft 10 ^^^ ((~~~(s.getD 17 0#64 ^^^ (((((s.getD 1 0#64 ^^^ s.getD 6 0#64) ^^^ s.getD 11 0#64) ^^^ s.getD 16 0#64) ^^^ s.getD 21 0#64) ^^^ (((((s.getD 3 0#64 ^^^ s.getD 8 0#64) ^^^ s.getD 13 0#64) ^^^ s.getD 18 0#64) ^^^ s.getD 23 0#64)).rotateLeft 1)).rotateLeft 15) &&& (s.getD 23 0#64 ^^^ (((((s.getD 2 0#64 ^^^ s.getD 7 0#64) ^^^ s.getD 12 0#64) ^^^ s.getD 17 0#64) ^^^ s.getD 22 0#64) ^^^ (((((s.getD 4 0#64 ^^^ s.getD 9 0#64) ^^^ s.getD 14 0#64) ^^^ s.getD 19 0#64) ^^^ s.getD 24 0#64)).rotateLeft 1)).rotateLeft 56)) := by
  simp (config := { decide := true }) only [keccakF1600Round, laneGet, keccakRhoOffset, getD_ofFn, ↓reduceIte]
private theorem keccakF1600Round_getD_18 (s : KeccakState) (rc : BitVec 64) :
    (keccakF1600Round s rc).getD 18 0#64 = ((s.getD 17 0#64 ^^^ (((((s.getD 1 0#64 ^^^ s.getD 6 0#64) ^^^ s.getD 11 0#64) ^^^ s.getD 16 0#64) ^^^ s.getD 21 0#64) ^^^ (((((s.getD 3 0#64 ^^^ s.getD 8 0#64) ^^^ s.getD 13 0#64) ^^^ s.getD 18 0#64) ^^^ s.getD 23 0#64)).rotateLeft 1)).rotateLeft 15 ^^^ ((~~~(s.getD 23 0#64 ^^^ (((((s.getD 2 0#64 ^^^ s.getD 7 0#64) ^^^ s.getD 12 0#64) ^^^ s.getD 17 0#64) ^^^ s.getD 22 0#64) ^^^ (((((s.getD 4 0#64 ^^^ s.getD 9 0#64) ^^^ s.getD 14 0#64) ^^^ s.getD 19 0#64) ^^^ s.getD 24 0#64)).rotateLeft 1)).rotateLeft 56) &&& (s.getD 4 0#64 ^^^ (((((s.getD 3 0#64 ^^^ s.getD 8 0#64) ^^^ s.getD 13 0#64) ^^^ s.getD 18 0#64) ^^^ s.getD 23 0#64) ^^^ (((((s.getD 0 0#64 ^^^ s.getD 5 0#64) ^^^ s.getD 10 0#64) ^^^ s.getD 15 0#64) ^^^ s.getD 20 0#64)).rotateLeft 1)).rotateLeft 27)) := by
  simp (config := { decide := true }) only [keccakF1600Round, laneGet, keccakRhoOffset, getD_ofFn, ↓reduceIte]
private theorem keccakF1600Round_getD_19 (s : KeccakState) (rc : BitVec 64) :
    (keccakF1600Round s rc).getD 19 0#64 = ((s.getD 23 0#64 ^^^ (((((s.getD 2 0#64 ^^^ s.getD 7 0#64) ^^^ s.getD 12 0#64) ^^^ s.getD 17 0#64) ^^^ s.getD 22 0#64) ^^^ (((((s.getD 4 0#64 ^^^ s.getD 9 0#64) ^^^ s.getD 14 0#64) ^^^ s.getD 19 0#64) ^^^ s.getD 24 0#64)).rotateLeft 1)).rotateLeft 56 ^^^ ((~~~(s.getD 4 0#64 ^^^ (((((s.getD 3 0#64 ^^^ s.getD 8 0#64) ^^^ s.getD 13 0#64) ^^^ s.getD 18 0#64) ^^^ s.getD 23 0#64) ^^^ (((((s.getD 0 0#64 ^^^ s.getD 5 0#64) ^^^ s.getD 10 0#64) ^^^ s.getD 15 0#64) ^^^ s.getD 20 0#64)).rotateLeft 1)).rotateLeft 27) &&& (s.getD 5 0#64 ^^^ (((((s.getD 4 0#64 ^^^ s.getD 9 0#64) ^^^ s.getD 14 0#64) ^^^ s.getD 19 0#64) ^^^ s.getD 24 0#64) ^^^ (((((s.getD 1 0#64 ^^^ s.getD 6 0#64) ^^^ s.getD 11 0#64) ^^^ s.getD 16 0#64) ^^^ s.getD 21 0#64)).rotateLeft 1)).rotateLeft 36)) := by
  simp (config := { decide := true }) only [keccakF1600Round, laneGet, keccakRhoOffset, getD_ofFn, ↓reduceIte]
private theorem keccakF1600Round_getD_20 (s : KeccakState) (rc : BitVec 64) :
    (keccakF1600Round s rc).getD 20 0#64 = ((s.getD 2 0#64 ^^^ (((((s.getD 1 0#64 ^^^ s.getD 6 0#64) ^^^ s.getD 11 0#64) ^^^ s.getD 16 0#64) ^^^ s.getD 21 0#64) ^^^ (((((s.getD 3 0#64 ^^^ s.getD 8 0#64) ^^^ s.getD 13 0#64) ^^^ s.getD 18 0#64) ^^^ s.getD 23 0#64)).rotateLeft 1)).rotateLeft 62 ^^^ ((~~~(s.getD 8 0#64 ^^^ (((((s.getD 2 0#64 ^^^ s.getD 7 0#64) ^^^ s.getD 12 0#64) ^^^ s.getD 17 0#64) ^^^ s.getD 22 0#64) ^^^ (((((s.getD 4 0#64 ^^^ s.getD 9 0#64) ^^^ s.getD 14 0#64) ^^^ s.getD 19 0#64) ^^^ s.getD 24 0#64)).rotateLeft 1)).rotateLeft 55) &&& (s.getD 14 0#64 ^^^ (((((s.getD 3 0#64 ^^^ s.getD 8 0#64) ^^^ s.getD 13 0#64) ^^^ s.getD 18 0#64) ^^^ s.getD 23 0#64) ^^^ (((((s.getD 0 0#64 ^^^ s.getD 5 0#64) ^^^ s.getD 10 0#64) ^^^ s.getD 15 0#64) ^^^ s.getD 20 0#64)).rotateLeft 1)).rotateLeft 39)) := by
  simp (config := { decide := true }) only [keccakF1600Round, laneGet, keccakRhoOffset, getD_ofFn, ↓reduceIte]
private theorem keccakF1600Round_getD_21 (s : KeccakState) (rc : BitVec 64) :
    (keccakF1600Round s rc).getD 21 0#64 = ((s.getD 8 0#64 ^^^ (((((s.getD 2 0#64 ^^^ s.getD 7 0#64) ^^^ s.getD 12 0#64) ^^^ s.getD 17 0#64) ^^^ s.getD 22 0#64) ^^^ (((((s.getD 4 0#64 ^^^ s.getD 9 0#64) ^^^ s.getD 14 0#64) ^^^ s.getD 19 0#64) ^^^ s.getD 24 0#64)).rotateLeft 1)).rotateLeft 55 ^^^ ((~~~(s.getD 14 0#64 ^^^ (((((s.getD 3 0#64 ^^^ s.getD 8 0#64) ^^^ s.getD 13 0#64) ^^^ s.getD 18 0#64) ^^^ s.getD 23 0#64) ^^^ (((((s.getD 0 0#64 ^^^ s.getD 5 0#64) ^^^ s.getD 10 0#64) ^^^ s.getD 15 0#64) ^^^ s.getD 20 0#64)).rotateLeft 1)).rotateLeft 39) &&& (s.getD 15 0#64 ^^^ (((((s.getD 4 0#64 ^^^ s.getD 9 0#64) ^^^ s.getD 14 0#64) ^^^ s.getD 19 0#64) ^^^ s.getD 24 0#64) ^^^ (((((s.getD 1 0#64 ^^^ s.getD 6 0#64) ^^^ s.getD 11 0#64) ^^^ s.getD 16 0#64) ^^^ s.getD 21 0#64)).rotateLeft 1)).rotateLeft 41)) := by
  simp (config := { decide := true }) only [keccakF1600Round, laneGet, keccakRhoOffset, getD_ofFn, ↓reduceIte]
private theorem keccakF1600Round_getD_22 (s : KeccakState) (rc : BitVec 64) :
    (keccakF1600Round s rc).getD 22 0#64 = ((s.getD 14 0#64 ^^^ (((((s.getD 3 0#64 ^^^ s.getD 8 0#64) ^^^ s.getD 13 0#64) ^^^ s.getD 18 0#64) ^^^ s.getD 23 0#64) ^^^ (((((s.getD 0 0#64 ^^^ s.getD 5 0#64) ^^^ s.getD 10 0#64) ^^^ s.getD 15 0#64) ^^^ s.getD 20 0#64)).rotateLeft 1)).rotateLeft 39 ^^^ ((~~~(s.getD 15 0#64 ^^^ (((((s.getD 4 0#64 ^^^ s.getD 9 0#64) ^^^ s.getD 14 0#64) ^^^ s.getD 19 0#64) ^^^ s.getD 24 0#64) ^^^ (((((s.getD 1 0#64 ^^^ s.getD 6 0#64) ^^^ s.getD 11 0#64) ^^^ s.getD 16 0#64) ^^^ s.getD 21 0#64)).rotateLeft 1)).rotateLeft 41) &&& (s.getD 21 0#64 ^^^ (((((s.getD 0 0#64 ^^^ s.getD 5 0#64) ^^^ s.getD 10 0#64) ^^^ s.getD 15 0#64) ^^^ s.getD 20 0#64) ^^^ (((((s.getD 2 0#64 ^^^ s.getD 7 0#64) ^^^ s.getD 12 0#64) ^^^ s.getD 17 0#64) ^^^ s.getD 22 0#64)).rotateLeft 1)).rotateLeft 2)) := by
  simp (config := { decide := true }) only [keccakF1600Round, laneGet, keccakRhoOffset, getD_ofFn, ↓reduceIte]
private theorem keccakF1600Round_getD_23 (s : KeccakState) (rc : BitVec 64) :
    (keccakF1600Round s rc).getD 23 0#64 = ((s.getD 15 0#64 ^^^ (((((s.getD 4 0#64 ^^^ s.getD 9 0#64) ^^^ s.getD 14 0#64) ^^^ s.getD 19 0#64) ^^^ s.getD 24 0#64) ^^^ (((((s.getD 1 0#64 ^^^ s.getD 6 0#64) ^^^ s.getD 11 0#64) ^^^ s.getD 16 0#64) ^^^ s.getD 21 0#64)).rotateLeft 1)).rotateLeft 41 ^^^ ((~~~(s.getD 21 0#64 ^^^ (((((s.getD 0 0#64 ^^^ s.getD 5 0#64) ^^^ s.getD 10 0#64) ^^^ s.getD 15 0#64) ^^^ s.getD 20 0#64) ^^^ (((((s.getD 2 0#64 ^^^ s.getD 7 0#64) ^^^ s.getD 12 0#64) ^^^ s.getD 17 0#64) ^^^ s.getD 22 0#64)).rotateLeft 1)).rotateLeft 2) &&& (s.getD 2 0#64 ^^^ (((((s.getD 1 0#64 ^^^ s.getD 6 0#64) ^^^ s.getD 11 0#64) ^^^ s.getD 16 0#64) ^^^ s.getD 21 0#64) ^^^ (((((s.getD 3 0#64 ^^^ s.getD 8 0#64) ^^^ s.getD 13 0#64) ^^^ s.getD 18 0#64) ^^^ s.getD 23 0#64)).rotateLeft 1)).rotateLeft 62)) := by
  simp (config := { decide := true }) only [keccakF1600Round, laneGet, keccakRhoOffset, getD_ofFn, ↓reduceIte]
private theorem keccakF1600Round_getD_24 (s : KeccakState) (rc : BitVec 64) :
    (keccakF1600Round s rc).getD 24 0#64 = ((s.getD 21 0#64 ^^^ (((((s.getD 0 0#64 ^^^ s.getD 5 0#64) ^^^ s.getD 10 0#64) ^^^ s.getD 15 0#64) ^^^ s.getD 20 0#64) ^^^ (((((s.getD 2 0#64 ^^^ s.getD 7 0#64) ^^^ s.getD 12 0#64) ^^^ s.getD 17 0#64) ^^^ s.getD 22 0#64)).rotateLeft 1)).rotateLeft 2 ^^^ ((~~~(s.getD 2 0#64 ^^^ (((((s.getD 1 0#64 ^^^ s.getD 6 0#64) ^^^ s.getD 11 0#64) ^^^ s.getD 16 0#64) ^^^ s.getD 21 0#64) ^^^ (((((s.getD 3 0#64 ^^^ s.getD 8 0#64) ^^^ s.getD 13 0#64) ^^^ s.getD 18 0#64) ^^^ s.getD 23 0#64)).rotateLeft 1)).rotateLeft 62) &&& (s.getD 8 0#64 ^^^ (((((s.getD 2 0#64 ^^^ s.getD 7 0#64) ^^^ s.getD 12 0#64) ^^^ s.getD 17 0#64) ^^^ s.getD 22 0#64) ^^^ (((((s.getD 4 0#64 ^^^ s.getD 9 0#64) ^^^ s.getD 14 0#64) ^^^ s.getD 19 0#64) ^^^ s.getD 24 0#64)).rotateLeft 1)).rotateLeft 55)) := by
  simp (config := { decide := true }) only [keccakF1600Round, laneGet, keccakRhoOffset, getD_ofFn, ↓reduceIte]

theorem hwRoundLane_0 (s0 s1 : KeccakState) (rc : BitVec 64) :
    (((hwRot (((hwRot1 (hwC3 s0 s1)) ^^^ (hwC1 s0 s1)) ^^^ dualLane s0 s1 12) 43 21) &&& ~~~(hwRot (((hwRot1 (hwC2 s0 s1)) ^^^ (hwC0 s0 s1)) ^^^ dualLane s0 s1 6) 44 20)) ^^^ ((pack2x64 fun _ => rc) ^^^ (((hwC4 s0 s1) ^^^ (hwRot1 (hwC1 s0 s1))) ^^^ dualLane s0 s1 0))) = dualLane (keccakF1600Round s0 rc) (keccakF1600Round s1 rc) 0 := by
  apply ext_lane64 <;> simp only [keccakF1600Round_getD_0, lane64_hwRot1, lane64_hwRot_43, lane64_hwRot_44, lane64_hwC0_0, lane64_hwC1_0, lane64_hwC2_0, lane64_hwC3_0, lane64_hwC4_0, lane64_hwC0_1, lane64_hwC1_1, lane64_hwC2_1, lane64_hwC3_1, lane64_hwC4_1, lane64_xor, lane64_and, lane64_not, lane64_dualLane_0, lane64_dualLane_1, lane64_pack2x64_const_0, lane64_pack2x64_const_1, bv64_rot0, hw_iota_norm, hw_d_rot_left, hw_a_comm]
theorem hwRoundLane_1 (s0 s1 : KeccakState) (rc : BitVec 64) :
    (((hwRot (((hwRot1 (hwC4 s0 s1)) ^^^ (hwC2 s0 s1)) ^^^ dualLane s0 s1 18) 21 43) &&& ~~~(hwRot (((hwRot1 (hwC3 s0 s1)) ^^^ (hwC1 s0 s1)) ^^^ dualLane s0 s1 12) 43 21)) ^^^ (hwRot (((hwRot1 (hwC2 s0 s1)) ^^^ (hwC0 s0 s1)) ^^^ dualLane s0 s1 6) 44 20)) = dualLane (keccakF1600Round s0 rc) (keccakF1600Round s1 rc) 1 := by
  apply ext_lane64 <;> simp only [keccakF1600Round_getD_1, lane64_hwRot1, lane64_hwRot_21, lane64_hwRot_43, lane64_hwRot_44, lane64_hwC0_0, lane64_hwC1_0, lane64_hwC2_0, lane64_hwC3_0, lane64_hwC4_0, lane64_hwC0_1, lane64_hwC1_1, lane64_hwC2_1, lane64_hwC3_1, lane64_hwC4_1, lane64_xor, lane64_and, lane64_not, lane64_dualLane_0, lane64_dualLane_1, hw_chi_norm, hw_d_rot_left, hw_a_comm]
theorem hwRoundLane_2 (s0 s1 : KeccakState) (rc : BitVec 64) :
    (((hwRot (dualLane s0 s1 24 ^^^ ((hwC3 s0 s1) ^^^ (hwRot1 (hwC0 s0 s1)))) 14 50) &&& ~~~(hwRot (((hwRot1 (hwC4 s0 s1)) ^^^ (hwC2 s0 s1)) ^^^ dualLane s0 s1 18) 21 43)) ^^^ (hwRot (((hwRot1 (hwC3 s0 s1)) ^^^ (hwC1 s0 s1)) ^^^ dualLane s0 s1 12) 43 21)) = dualLane (keccakF1600Round s0 rc) (keccakF1600Round s1 rc) 2 := by
  apply ext_lane64 <;> simp only [keccakF1600Round_getD_2, lane64_hwRot1, lane64_hwRot_14, lane64_hwRot_21, lane64_hwRot_43, lane64_hwC0_0, lane64_hwC1_0, lane64_hwC2_0, lane64_hwC3_0, lane64_hwC4_0, lane64_hwC0_1, lane64_hwC1_1, lane64_hwC2_1, lane64_hwC3_1, lane64_hwC4_1, lane64_xor, lane64_and, lane64_not, lane64_dualLane_0, lane64_dualLane_1, hw_chi_norm, hw_d_rot_left, hw_a_comm]
theorem hwRoundLane_3 (s0 s1 : KeccakState) (rc : BitVec 64) :
    (((((hwC4 s0 s1) ^^^ (hwRot1 (hwC1 s0 s1))) ^^^ dualLane s0 s1 0) &&& ~~~(hwRot (dualLane s0 s1 24 ^^^ ((hwC3 s0 s1) ^^^ (hwRot1 (hwC0 s0 s1)))) 14 50)) ^^^ (hwRot (((hwRot1 (hwC4 s0 s1)) ^^^ (hwC2 s0 s1)) ^^^ dualLane s0 s1 18) 21 43)) = dualLane (keccakF1600Round s0 rc) (keccakF1600Round s1 rc) 3 := by
  apply ext_lane64 <;> simp only [keccakF1600Round_getD_3, lane64_hwRot1, lane64_hwRot_14, lane64_hwRot_21, lane64_hwC0_0, lane64_hwC1_0, lane64_hwC2_0, lane64_hwC3_0, lane64_hwC4_0, lane64_hwC0_1, lane64_hwC1_1, lane64_hwC2_1, lane64_hwC3_1, lane64_hwC4_1, lane64_xor, lane64_and, lane64_not, lane64_dualLane_0, lane64_dualLane_1, bv64_rot0, hw_chi_norm, hw_d_rot_left, hw_a_comm]
theorem hwRoundLane_4 (s0 s1 : KeccakState) (rc : BitVec 64) :
    (((hwRot (((hwRot1 (hwC2 s0 s1)) ^^^ (hwC0 s0 s1)) ^^^ dualLane s0 s1 6) 44 20) &&& ~~~(((hwC4 s0 s1) ^^^ (hwRot1 (hwC1 s0 s1))) ^^^ dualLane s0 s1 0)) ^^^ (hwRot (dualLane s0 s1 24 ^^^ ((hwC3 s0 s1) ^^^ (hwRot1 (hwC0 s0 s1)))) 14 50)) = dualLane (keccakF1600Round s0 rc) (keccakF1600Round s1 rc) 4 := by
  apply ext_lane64 <;> simp only [keccakF1600Round_getD_4, lane64_hwRot1, lane64_hwRot_14, lane64_hwRot_44, lane64_hwC0_0, lane64_hwC1_0, lane64_hwC2_0, lane64_hwC3_0, lane64_hwC4_0, lane64_hwC0_1, lane64_hwC1_1, lane64_hwC2_1, lane64_hwC3_1, lane64_hwC4_1, lane64_xor, lane64_and, lane64_not, lane64_dualLane_0, lane64_dualLane_1, bv64_rot0, hw_chi_norm, hw_d_rot_left, hw_a_comm]
theorem hwRoundLane_5 (s0 s1 : KeccakState) (rc : BitVec 64) :
    (((hwRot (((hwC4 s0 s1) ^^^ (hwRot1 (hwC1 s0 s1))) ^^^ dualLane s0 s1 10) 3 61) &&& ~~~(hwRot (((hwC3 s0 s1) ^^^ (hwRot1 (hwC0 s0 s1))) ^^^ dualLane s0 s1 9) 20 44)) ^^^ (hwRot (((hwRot1 (hwC4 s0 s1)) ^^^ (hwC2 s0 s1)) ^^^ dualLane s0 s1 3) 28 36)) = dualLane (keccakF1600Round s0 rc) (keccakF1600Round s1 rc) 5 := by
  apply ext_lane64 <;> simp only [keccakF1600Round_getD_5, lane64_hwRot1, lane64_hwRot_3, lane64_hwRot_20, lane64_hwRot_28, lane64_hwC0_0, lane64_hwC1_0, lane64_hwC2_0, lane64_hwC3_0, lane64_hwC4_0, lane64_hwC0_1, lane64_hwC1_1, lane64_hwC2_1, lane64_hwC3_1, lane64_hwC4_1, lane64_xor, lane64_and, lane64_not, lane64_dualLane_0, lane64_dualLane_1, hw_chi_norm, hw_d_rot_left, hw_a_comm]
theorem hwRoundLane_6 (s0 s1 : KeccakState) (rc : BitVec 64) :
    (((hwRot (((hwRot1 (hwC2 s0 s1)) ^^^ (hwC0 s0 s1)) ^^^ dualLane s0 s1 16) 45 19) &&& ~~~(hwRot (((hwC4 s0 s1) ^^^ (hwRot1 (hwC1 s0 s1))) ^^^ dualLane s0 s1 10) 3 61)) ^^^ (hwRot (((hwC3 s0 s1) ^^^ (hwRot1 (hwC0 s0 s1))) ^^^ dualLane s0 s1 9) 20 44)) = dualLane (keccakF1600Round s0 rc) (keccakF1600Round s1 rc) 6 := by
  apply ext_lane64 <;> simp only [keccakF1600Round_getD_6, lane64_hwRot1, lane64_hwRot_3, lane64_hwRot_20, lane64_hwRot_45, lane64_hwC0_0, lane64_hwC1_0, lane64_hwC2_0, lane64_hwC3_0, lane64_hwC4_0, lane64_hwC0_1, lane64_hwC1_1, lane64_hwC2_1, lane64_hwC3_1, lane64_hwC4_1, lane64_xor, lane64_and, lane64_not, lane64_dualLane_0, lane64_dualLane_1, hw_chi_norm, hw_d_rot_left, hw_a_comm]
theorem hwRoundLane_7 (s0 s1 : KeccakState) (rc : BitVec 64) :
    (((hwRot (((hwRot1 (hwC3 s0 s1)) ^^^ (hwC1 s0 s1)) ^^^ dualLane s0 s1 22) 61 3) &&& ~~~(hwRot (((hwRot1 (hwC2 s0 s1)) ^^^ (hwC0 s0 s1)) ^^^ dualLane s0 s1 16) 45 19)) ^^^ (hwRot (((hwC4 s0 s1) ^^^ (hwRot1 (hwC1 s0 s1))) ^^^ dualLane s0 s1 10) 3 61)) = dualLane (keccakF1600Round s0 rc) (keccakF1600Round s1 rc) 7 := by
  apply ext_lane64 <;> simp only [keccakF1600Round_getD_7, lane64_hwRot1, lane64_hwRot_3, lane64_hwRot_45, lane64_hwRot_61, lane64_hwC0_0, lane64_hwC1_0, lane64_hwC2_0, lane64_hwC3_0, lane64_hwC4_0, lane64_hwC0_1, lane64_hwC1_1, lane64_hwC2_1, lane64_hwC3_1, lane64_hwC4_1, lane64_xor, lane64_and, lane64_not, lane64_dualLane_0, lane64_dualLane_1, hw_chi_norm, hw_d_rot_left, hw_a_comm]
theorem hwRoundLane_8 (s0 s1 : KeccakState) (rc : BitVec 64) :
    (((hwRot (((hwRot1 (hwC4 s0 s1)) ^^^ (hwC2 s0 s1)) ^^^ dualLane s0 s1 3) 28 36) &&& ~~~(hwRot (((hwRot1 (hwC3 s0 s1)) ^^^ (hwC1 s0 s1)) ^^^ dualLane s0 s1 22) 61 3)) ^^^ (hwRot (((hwRot1 (hwC2 s0 s1)) ^^^ (hwC0 s0 s1)) ^^^ dualLane s0 s1 16) 45 19)) = dualLane (keccakF1600Round s0 rc) (keccakF1600Round s1 rc) 8 := by
  apply ext_lane64 <;> simp only [keccakF1600Round_getD_8, lane64_hwRot1, lane64_hwRot_28, lane64_hwRot_45, lane64_hwRot_61, lane64_hwC0_0, lane64_hwC1_0, lane64_hwC2_0, lane64_hwC3_0, lane64_hwC4_0, lane64_hwC0_1, lane64_hwC1_1, lane64_hwC2_1, lane64_hwC3_1, lane64_hwC4_1, lane64_xor, lane64_and, lane64_not, lane64_dualLane_0, lane64_dualLane_1, hw_chi_norm, hw_d_rot_left, hw_a_comm]
theorem hwRoundLane_9 (s0 s1 : KeccakState) (rc : BitVec 64) :
    (((hwRot (((hwC3 s0 s1) ^^^ (hwRot1 (hwC0 s0 s1))) ^^^ dualLane s0 s1 9) 20 44) &&& ~~~(hwRot (((hwRot1 (hwC4 s0 s1)) ^^^ (hwC2 s0 s1)) ^^^ dualLane s0 s1 3) 28 36)) ^^^ (hwRot (((hwRot1 (hwC3 s0 s1)) ^^^ (hwC1 s0 s1)) ^^^ dualLane s0 s1 22) 61 3)) = dualLane (keccakF1600Round s0 rc) (keccakF1600Round s1 rc) 9 := by
  apply ext_lane64 <;> simp only [keccakF1600Round_getD_9, lane64_hwRot1, lane64_hwRot_20, lane64_hwRot_28, lane64_hwRot_61, lane64_hwC0_0, lane64_hwC1_0, lane64_hwC2_0, lane64_hwC3_0, lane64_hwC4_0, lane64_hwC0_1, lane64_hwC1_1, lane64_hwC2_1, lane64_hwC3_1, lane64_hwC4_1, lane64_xor, lane64_and, lane64_not, lane64_dualLane_0, lane64_dualLane_1, hw_chi_norm, hw_d_rot_left, hw_a_comm]
theorem hwRoundLane_10 (s0 s1 : KeccakState) (rc : BitVec 64) :
    (((hwRot (((hwRot1 (hwC4 s0 s1)) ^^^ (hwC2 s0 s1)) ^^^ dualLane s0 s1 13) 25 39) &&& ~~~(hwRot (((hwRot1 (hwC3 s0 s1)) ^^^ (hwC1 s0 s1)) ^^^ dualLane s0 s1 7) 6 58)) ^^^ (hwRot1 (((hwRot1 (hwC2 s0 s1)) ^^^ (hwC0 s0 s1)) ^^^ dualLane s0 s1 1))) = dualLane (keccakF1600Round s0 rc) (keccakF1600Round s1 rc) 10 := by
  apply ext_lane64 <;> simp only [keccakF1600Round_getD_10, lane64_hwRot1, lane64_hwRot_6, lane64_hwRot_25, lane64_hwC0_0, lane64_hwC1_0, lane64_hwC2_0, lane64_hwC3_0, lane64_hwC4_0, lane64_hwC0_1, lane64_hwC1_1, lane64_hwC2_1, lane64_hwC3_1, lane64_hwC4_1, lane64_xor, lane64_and, lane64_not, lane64_dualLane_0, lane64_dualLane_1, hw_chi_norm, hw_d_rot_left, hw_a_comm]
theorem hwRoundLane_11 (s0 s1 : KeccakState) (rc : BitVec 64) :
    (((hwRot (dualLane s0 s1 19 ^^^ ((hwC3 s0 s1) ^^^ (hwRot1 (hwC0 s0 s1)))) 8 56) &&& ~~~(hwRot (((hwRot1 (hwC4 s0 s1)) ^^^ (hwC2 s0 s1)) ^^^ dualLane s0 s1 13) 25 39)) ^^^ (hwRot (((hwRot1 (hwC3 s0 s1)) ^^^ (hwC1 s0 s1)) ^^^ dualLane s0 s1 7) 6 58)) = dualLane (keccakF1600Round s0 rc) (keccakF1600Round s1 rc) 11 := by
  apply ext_lane64 <;> simp only [keccakF1600Round_getD_11, lane64_hwRot1, lane64_hwRot_6, lane64_hwRot_8, lane64_hwRot_25, lane64_hwC0_0, lane64_hwC1_0, lane64_hwC2_0, lane64_hwC3_0, lane64_hwC4_0, lane64_hwC0_1, lane64_hwC1_1, lane64_hwC2_1, lane64_hwC3_1, lane64_hwC4_1, lane64_xor, lane64_and, lane64_not, lane64_dualLane_0, lane64_dualLane_1, hw_chi_norm, hw_d_rot_left, hw_a_comm]
theorem hwRoundLane_12 (s0 s1 : KeccakState) (rc : BitVec 64) :
    (((hwRot (((hwC4 s0 s1) ^^^ (hwRot1 (hwC1 s0 s1))) ^^^ dualLane s0 s1 20) 18 46) &&& ~~~(hwRot (dualLane s0 s1 19 ^^^ ((hwC3 s0 s1) ^^^ (hwRot1 (hwC0 s0 s1)))) 8 56)) ^^^ (hwRot (((hwRot1 (hwC4 s0 s1)) ^^^ (hwC2 s0 s1)) ^^^ dualLane s0 s1 13) 25 39)) = dualLane (keccakF1600Round s0 rc) (keccakF1600Round s1 rc) 12 := by
  apply ext_lane64 <;> simp only [keccakF1600Round_getD_12, lane64_hwRot1, lane64_hwRot_8, lane64_hwRot_18, lane64_hwRot_25, lane64_hwC0_0, lane64_hwC1_0, lane64_hwC2_0, lane64_hwC3_0, lane64_hwC4_0, lane64_hwC0_1, lane64_hwC1_1, lane64_hwC2_1, lane64_hwC3_1, lane64_hwC4_1, lane64_xor, lane64_and, lane64_not, lane64_dualLane_0, lane64_dualLane_1, hw_chi_norm, hw_d_rot_left, hw_a_comm]
theorem hwRoundLane_13 (s0 s1 : KeccakState) (rc : BitVec 64) :
    (((hwRot1 (((hwRot1 (hwC2 s0 s1)) ^^^ (hwC0 s0 s1)) ^^^ dualLane s0 s1 1)) &&& ~~~(hwRot (((hwC4 s0 s1) ^^^ (hwRot1 (hwC1 s0 s1))) ^^^ dualLane s0 s1 20) 18 46)) ^^^ (hwRot (dualLane s0 s1 19 ^^^ ((hwC3 s0 s1) ^^^ (hwRot1 (hwC0 s0 s1)))) 8 56)) = dualLane (keccakF1600Round s0 rc) (keccakF1600Round s1 rc) 13 := by
  apply ext_lane64 <;> simp only [keccakF1600Round_getD_13, lane64_hwRot1, lane64_hwRot_8, lane64_hwRot_18, lane64_hwC0_0, lane64_hwC1_0, lane64_hwC2_0, lane64_hwC3_0, lane64_hwC4_0, lane64_hwC0_1, lane64_hwC1_1, lane64_hwC2_1, lane64_hwC3_1, lane64_hwC4_1, lane64_xor, lane64_and, lane64_not, lane64_dualLane_0, lane64_dualLane_1, hw_chi_norm, hw_d_rot_left, hw_a_comm]
theorem hwRoundLane_14 (s0 s1 : KeccakState) (rc : BitVec 64) :
    (((hwRot (((hwRot1 (hwC3 s0 s1)) ^^^ (hwC1 s0 s1)) ^^^ dualLane s0 s1 7) 6 58) &&& ~~~(hwRot1 (((hwRot1 (hwC2 s0 s1)) ^^^ (hwC0 s0 s1)) ^^^ dualLane s0 s1 1))) ^^^ (hwRot (((hwC4 s0 s1) ^^^ (hwRot1 (hwC1 s0 s1))) ^^^ dualLane s0 s1 20) 18 46)) = dualLane (keccakF1600Round s0 rc) (keccakF1600Round s1 rc) 14 := by
  apply ext_lane64 <;> simp only [keccakF1600Round_getD_14, lane64_hwRot1, lane64_hwRot_6, lane64_hwRot_18, lane64_hwC0_0, lane64_hwC1_0, lane64_hwC2_0, lane64_hwC3_0, lane64_hwC4_0, lane64_hwC0_1, lane64_hwC1_1, lane64_hwC2_1, lane64_hwC3_1, lane64_hwC4_1, lane64_xor, lane64_and, lane64_not, lane64_dualLane_0, lane64_dualLane_1, hw_chi_norm, hw_d_rot_left, hw_a_comm]
theorem hwRoundLane_15 (s0 s1 : KeccakState) (rc : BitVec 64) :
    (((hwRot (((hwRot1 (hwC2 s0 s1)) ^^^ (hwC0 s0 s1)) ^^^ dualLane s0 s1 11) 10 54) &&& ~~~(hwRot (((hwC4 s0 s1) ^^^ (hwRot1 (hwC1 s0 s1))) ^^^ dualLane s0 s1 5) 36 28)) ^^^ (hwRot (((hwC3 s0 s1) ^^^ (hwRot1 (hwC0 s0 s1))) ^^^ dualLane s0 s1 4) 27 37)) = dualLane (keccakF1600Round s0 rc) (keccakF1600Round s1 rc) 15 := by
  apply ext_lane64 <;> simp only [keccakF1600Round_getD_15, lane64_hwRot1, lane64_hwRot_10, lane64_hwRot_27, lane64_hwRot_36, lane64_hwC0_0, lane64_hwC1_0, lane64_hwC2_0, lane64_hwC3_0, lane64_hwC4_0, lane64_hwC0_1, lane64_hwC1_1, lane64_hwC2_1, lane64_hwC3_1, lane64_hwC4_1, lane64_xor, lane64_and, lane64_not, lane64_dualLane_0, lane64_dualLane_1, hw_chi_norm, hw_d_rot_left, hw_a_comm]
theorem hwRoundLane_16 (s0 s1 : KeccakState) (rc : BitVec 64) :
    (((hwRot (((hwRot1 (hwC3 s0 s1)) ^^^ (hwC1 s0 s1)) ^^^ dualLane s0 s1 17) 15 49) &&& ~~~(hwRot (((hwRot1 (hwC2 s0 s1)) ^^^ (hwC0 s0 s1)) ^^^ dualLane s0 s1 11) 10 54)) ^^^ (hwRot (((hwC4 s0 s1) ^^^ (hwRot1 (hwC1 s0 s1))) ^^^ dualLane s0 s1 5) 36 28)) = dualLane (keccakF1600Round s0 rc) (keccakF1600Round s1 rc) 16 := by
  apply ext_lane64 <;> simp only [keccakF1600Round_getD_16, lane64_hwRot1, lane64_hwRot_10, lane64_hwRot_15, lane64_hwRot_36, lane64_hwC0_0, lane64_hwC1_0, lane64_hwC2_0, lane64_hwC3_0, lane64_hwC4_0, lane64_hwC0_1, lane64_hwC1_1, lane64_hwC2_1, lane64_hwC3_1, lane64_hwC4_1, lane64_xor, lane64_and, lane64_not, lane64_dualLane_0, lane64_dualLane_1, hw_chi_norm, hw_d_rot_left, hw_a_comm]
theorem hwRoundLane_17 (s0 s1 : KeccakState) (rc : BitVec 64) :
    (((hwRot (((hwRot1 (hwC4 s0 s1)) ^^^ (hwC2 s0 s1)) ^^^ dualLane s0 s1 23) 56 8) &&& ~~~(hwRot (((hwRot1 (hwC3 s0 s1)) ^^^ (hwC1 s0 s1)) ^^^ dualLane s0 s1 17) 15 49)) ^^^ (hwRot (((hwRot1 (hwC2 s0 s1)) ^^^ (hwC0 s0 s1)) ^^^ dualLane s0 s1 11) 10 54)) = dualLane (keccakF1600Round s0 rc) (keccakF1600Round s1 rc) 17 := by
  apply ext_lane64 <;> simp only [keccakF1600Round_getD_17, lane64_hwRot1, lane64_hwRot_10, lane64_hwRot_15, lane64_hwRot_56, lane64_hwC0_0, lane64_hwC1_0, lane64_hwC2_0, lane64_hwC3_0, lane64_hwC4_0, lane64_hwC0_1, lane64_hwC1_1, lane64_hwC2_1, lane64_hwC3_1, lane64_hwC4_1, lane64_xor, lane64_and, lane64_not, lane64_dualLane_0, lane64_dualLane_1, hw_chi_norm, hw_d_rot_left, hw_a_comm]
theorem hwRoundLane_18 (s0 s1 : KeccakState) (rc : BitVec 64) :
    (((hwRot (((hwC3 s0 s1) ^^^ (hwRot1 (hwC0 s0 s1))) ^^^ dualLane s0 s1 4) 27 37) &&& ~~~(hwRot (((hwRot1 (hwC4 s0 s1)) ^^^ (hwC2 s0 s1)) ^^^ dualLane s0 s1 23) 56 8)) ^^^ (hwRot (((hwRot1 (hwC3 s0 s1)) ^^^ (hwC1 s0 s1)) ^^^ dualLane s0 s1 17) 15 49)) = dualLane (keccakF1600Round s0 rc) (keccakF1600Round s1 rc) 18 := by
  apply ext_lane64 <;> simp only [keccakF1600Round_getD_18, lane64_hwRot1, lane64_hwRot_15, lane64_hwRot_27, lane64_hwRot_56, lane64_hwC0_0, lane64_hwC1_0, lane64_hwC2_0, lane64_hwC3_0, lane64_hwC4_0, lane64_hwC0_1, lane64_hwC1_1, lane64_hwC2_1, lane64_hwC3_1, lane64_hwC4_1, lane64_xor, lane64_and, lane64_not, lane64_dualLane_0, lane64_dualLane_1, hw_chi_norm, hw_d_rot_left, hw_a_comm]
theorem hwRoundLane_19 (s0 s1 : KeccakState) (rc : BitVec 64) :
    (((hwRot (((hwC4 s0 s1) ^^^ (hwRot1 (hwC1 s0 s1))) ^^^ dualLane s0 s1 5) 36 28) &&& ~~~(hwRot (((hwC3 s0 s1) ^^^ (hwRot1 (hwC0 s0 s1))) ^^^ dualLane s0 s1 4) 27 37)) ^^^ (hwRot (((hwRot1 (hwC4 s0 s1)) ^^^ (hwC2 s0 s1)) ^^^ dualLane s0 s1 23) 56 8)) = dualLane (keccakF1600Round s0 rc) (keccakF1600Round s1 rc) 19 := by
  apply ext_lane64 <;> simp only [keccakF1600Round_getD_19, lane64_hwRot1, lane64_hwRot_27, lane64_hwRot_36, lane64_hwRot_56, lane64_hwC0_0, lane64_hwC1_0, lane64_hwC2_0, lane64_hwC3_0, lane64_hwC4_0, lane64_hwC0_1, lane64_hwC1_1, lane64_hwC2_1, lane64_hwC3_1, lane64_hwC4_1, lane64_xor, lane64_and, lane64_not, lane64_dualLane_0, lane64_dualLane_1, hw_chi_norm, hw_d_rot_left, hw_a_comm]
theorem hwRoundLane_20 (s0 s1 : KeccakState) (rc : BitVec 64) :
    (((hwRot (((hwC3 s0 s1) ^^^ (hwRot1 (hwC0 s0 s1))) ^^^ dualLane s0 s1 14) 39 25) &&& ~~~(hwRot (((hwRot1 (hwC4 s0 s1)) ^^^ (hwC2 s0 s1)) ^^^ dualLane s0 s1 8) 55 9)) ^^^ (hwRot (((hwRot1 (hwC3 s0 s1)) ^^^ (hwC1 s0 s1)) ^^^ dualLane s0 s1 2) 62 2)) = dualLane (keccakF1600Round s0 rc) (keccakF1600Round s1 rc) 20 := by
  apply ext_lane64 <;> simp only [keccakF1600Round_getD_20, lane64_hwRot1, lane64_hwRot_39, lane64_hwRot_55, lane64_hwRot_62, lane64_hwC0_0, lane64_hwC1_0, lane64_hwC2_0, lane64_hwC3_0, lane64_hwC4_0, lane64_hwC0_1, lane64_hwC1_1, lane64_hwC2_1, lane64_hwC3_1, lane64_hwC4_1, lane64_xor, lane64_and, lane64_not, lane64_dualLane_0, lane64_dualLane_1, hw_chi_norm, hw_d_rot_left, hw_a_comm]
theorem hwRoundLane_21 (s0 s1 : KeccakState) (rc : BitVec 64) :
    (((hwRot (((hwC4 s0 s1) ^^^ (hwRot1 (hwC1 s0 s1))) ^^^ dualLane s0 s1 15) 41 23) &&& ~~~(hwRot (((hwC3 s0 s1) ^^^ (hwRot1 (hwC0 s0 s1))) ^^^ dualLane s0 s1 14) 39 25)) ^^^ (hwRot (((hwRot1 (hwC4 s0 s1)) ^^^ (hwC2 s0 s1)) ^^^ dualLane s0 s1 8) 55 9)) = dualLane (keccakF1600Round s0 rc) (keccakF1600Round s1 rc) 21 := by
  apply ext_lane64 <;> simp only [keccakF1600Round_getD_21, lane64_hwRot1, lane64_hwRot_39, lane64_hwRot_41, lane64_hwRot_55, lane64_hwC0_0, lane64_hwC1_0, lane64_hwC2_0, lane64_hwC3_0, lane64_hwC4_0, lane64_hwC0_1, lane64_hwC1_1, lane64_hwC2_1, lane64_hwC3_1, lane64_hwC4_1, lane64_xor, lane64_and, lane64_not, lane64_dualLane_0, lane64_dualLane_1, hw_chi_norm, hw_d_rot_left, hw_a_comm]
theorem hwRoundLane_22 (s0 s1 : KeccakState) (rc : BitVec 64) :
    (((hwRot (((hwRot1 (hwC2 s0 s1)) ^^^ (hwC0 s0 s1)) ^^^ dualLane s0 s1 21) 2 62) &&& ~~~(hwRot (((hwC4 s0 s1) ^^^ (hwRot1 (hwC1 s0 s1))) ^^^ dualLane s0 s1 15) 41 23)) ^^^ (hwRot (((hwC3 s0 s1) ^^^ (hwRot1 (hwC0 s0 s1))) ^^^ dualLane s0 s1 14) 39 25)) = dualLane (keccakF1600Round s0 rc) (keccakF1600Round s1 rc) 22 := by
  apply ext_lane64 <;> simp only [keccakF1600Round_getD_22, lane64_hwRot1, lane64_hwRot_2, lane64_hwRot_39, lane64_hwRot_41, lane64_hwC0_0, lane64_hwC1_0, lane64_hwC2_0, lane64_hwC3_0, lane64_hwC4_0, lane64_hwC0_1, lane64_hwC1_1, lane64_hwC2_1, lane64_hwC3_1, lane64_hwC4_1, lane64_xor, lane64_and, lane64_not, lane64_dualLane_0, lane64_dualLane_1, hw_chi_norm, hw_d_rot_left, hw_a_comm]
theorem hwRoundLane_23 (s0 s1 : KeccakState) (rc : BitVec 64) :
    (((hwRot (((hwRot1 (hwC3 s0 s1)) ^^^ (hwC1 s0 s1)) ^^^ dualLane s0 s1 2) 62 2) &&& ~~~(hwRot (((hwRot1 (hwC2 s0 s1)) ^^^ (hwC0 s0 s1)) ^^^ dualLane s0 s1 21) 2 62)) ^^^ (hwRot (((hwC4 s0 s1) ^^^ (hwRot1 (hwC1 s0 s1))) ^^^ dualLane s0 s1 15) 41 23)) = dualLane (keccakF1600Round s0 rc) (keccakF1600Round s1 rc) 23 := by
  apply ext_lane64 <;> simp only [keccakF1600Round_getD_23, lane64_hwRot1, lane64_hwRot_2, lane64_hwRot_41, lane64_hwRot_62, lane64_hwC0_0, lane64_hwC1_0, lane64_hwC2_0, lane64_hwC3_0, lane64_hwC4_0, lane64_hwC0_1, lane64_hwC1_1, lane64_hwC2_1, lane64_hwC3_1, lane64_hwC4_1, lane64_xor, lane64_and, lane64_not, lane64_dualLane_0, lane64_dualLane_1, hw_chi_norm, hw_d_rot_left, hw_a_comm]
theorem hwRoundLane_24 (s0 s1 : KeccakState) (rc : BitVec 64) :
    (((hwRot (((hwRot1 (hwC4 s0 s1)) ^^^ (hwC2 s0 s1)) ^^^ dualLane s0 s1 8) 55 9) &&& ~~~(hwRot (((hwRot1 (hwC3 s0 s1)) ^^^ (hwC1 s0 s1)) ^^^ dualLane s0 s1 2) 62 2)) ^^^ (hwRot (((hwRot1 (hwC2 s0 s1)) ^^^ (hwC0 s0 s1)) ^^^ dualLane s0 s1 21) 2 62)) = dualLane (keccakF1600Round s0 rc) (keccakF1600Round s1 rc) 24 := by
  apply ext_lane64 <;> simp only [keccakF1600Round_getD_24, lane64_hwRot1, lane64_hwRot_2, lane64_hwRot_55, lane64_hwRot_62, lane64_hwC0_0, lane64_hwC1_0, lane64_hwC2_0, lane64_hwC3_0, lane64_hwC4_0, lane64_hwC0_1, lane64_hwC1_1, lane64_hwC2_1, lane64_hwC3_1, lane64_hwC4_1, lane64_xor, lane64_and, lane64_not, lane64_dualLane_0, lane64_dualLane_1, hw_chi_norm, hw_d_rot_left, hw_a_comm]

def keccakRoundsFrom (start : Nat) (s : KeccakState) : KeccakState :=
  (keccakRoundConstants.drop start).foldl keccakF1600Round s

theorem keccakRoundsFrom_zero (s : KeccakState) :
    keccakRoundsFrom 0 s = keccakF1600 s := by unfold keccakRoundsFrom keccakF1600; rfl

theorem keccakRoundConstants_drop_23 :
    keccakRoundConstants.drop 23 = [keccakRoundConstants.getD 23 0#64] := by decide

theorem keccakRoundConstants_drop_step {r : Nat} (hr : r < 23) :
    keccakRoundConstants.drop r =
      keccakRoundConstants.getD r 0#64 :: keccakRoundConstants.drop (r + 1) := by
  rcases (by omega :
      r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨
      r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15 ∨
      r = 16 ∨ r = 17 ∨ r = 18 ∨ r = 19 ∨ r = 20 ∨ r = 21 ∨ r = 22) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

attribute [local irreducible] keccakF1600Round in
theorem keccakRoundsFrom_23 (s : KeccakState) :
    keccakRoundsFrom 23 s = keccakF1600Round s (keccakRoundConstants.getD 23 0#64) := by
  unfold keccakRoundsFrom; rw [keccakRoundConstants_drop_23]; rfl

attribute [local irreducible] keccakF1600Round in
theorem keccakRoundsFrom_step {r : Nat} (hr : r < 23) (s : KeccakState) :
    keccakRoundsFrom r s =
      keccakRoundsFrom (r + 1) (keccakF1600Round s (keccakRoundConstants.getD r 0#64)) := by
  unfold keccakRoundsFrom; rw [keccakRoundConstants_drop_step hr]; rfl

theorem bne_8r_ne_0xc0 {r : Nat} (hr : r < 23)
    (h : (BitVec.ofNat 64 (8 * (r + 1)) != 0xc0#64) = false) : False := by
  rcases (by omega :
      r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨
      r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15 ∨
      r = 16 ∨ r = 17 ∨ r = 18 ∨ r = 19 ∨ r = 20 ∨ r = 21 ∨ r = 22) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> revert h <;> decide

end LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak0a
