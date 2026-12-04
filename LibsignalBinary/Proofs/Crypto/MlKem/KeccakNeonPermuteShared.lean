/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval

/-!
# Shared `.rodata` Round-Constant & Dual-Lane Congruence Helpers (`KeccakNeonPermuteShared`)

Provides the `.rodata` round-constant lookup (`roData_keccakRc_ptsTo`), loop counter/latch
steps (`bv64_eight_mul_succ`, `bne_0xc0_true_of_lt`, `bne_0xc0_false_23`), and `SimdRegs.mk` /
64-bit lane extensionality lemmas shared across all five `KeccakNeonPermute*` loop modules
(`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermuteShared

open Arm64 (mapSimdLanes zipSimdLanes)
open Carbon (SimdRegs ptsTo)
open Carbon.ObjLink (LinkPlacement RODataAtomLoaded)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (
  KeccakState keccakRoundConstants keccakF1600Round
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  lane64 pack2x64 lane64_pack2x64
)
open LibsignalBinary.Proofs.Crypto.MlKem.SimdEval (
  simdUsra2d lane64_simdAdd2d lane64_simdShl2d lane64_simdUsra2d
  zipSimdLanes_add_2d mapSimdLanes_shl_2d
  shl_add_ushr_eq_rotateLeft add_self_add_ushr63_eq_rotateLeft1 ext_lane64
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (
  keccakRcAtom dualLane lane64_dualLane keccakRcAtom_word64
)

theorem keccakRcAtom_slice_eq_leBytes64 {r : Nat} (hr : r < 24) :
    (keccakRcAtom.bytes.drop (8 * r)).take 8 =
      Arm64.leBytes64 (keccakRoundConstants.getD r 0#64) := by
  have hlen : keccakRcAtom.bytes.length = 192 := rfl
  rw [← Carbon.Pure.leBytes64_word64OfBytesLE (by omega), keccakRcAtom_word64 hr]

theorem roData_keccakRc_ptsTo (pl : LinkPlacement) {r : Nat} (hr : r < 24) :
    RODataAtomLoaded keccakRcAtom pl ⊢
      RODataAtomLoaded keccakRcAtom pl ∗
        ptsTo (pl.atomAddr keccakRcAtom.id + BitVec.ofNat 64 (8 * r)) .discarded
          (Arm64.leBytes64 (keccakRoundConstants.getD r 0#64)) := by
  conv => lhs; rw [Carbon.pers_dup (RODataAtomLoaded keccakRcAtom pl)]
  rw [← keccakRcAtom_slice_eq_leBytes64 hr]
  have hsize : keccakRcAtom.size = 192 := rfl
  exact Carbon.sepConj_mono_right _
    (Carbon.ObjLink.roDataAtomLoaded_extract_slice (atom := keccakRcAtom) (pl := pl)
      (off := 8 * r) (len := 8) (by omega) rfl rfl)

theorem bv64_eight_mul_succ (r : Nat) :
    BitVec.ofNat 64 (8 * r) + 8#64 = BitVec.ofNat 64 (8 * (r + 1)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_add_mod]
  omega

theorem bne_0xc0_true_of_lt {r : Nat} (hr : r + 1 < 24) :
    ((BitVec.ofNat 64 (8 * r) + 8#64) != 0xc0#64) = true := by
  rw [bv64_eight_mul_succ, bne_iff_ne]
  intro heq
  have ht := congrArg BitVec.toNat heq
  have hpow : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
  rw [BitVec.toNat_ofNat, show (0xc0#64 : BitVec 64).toNat = 192 from rfl] at ht
  omega

theorem bne_0xc0_false_23 :
    ((BitVec.ofNat 64 (8 * 23) + 8#64) != 0xc0#64) = false := by decide

theorem simd_ext_eq
    {a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7
     a8 b8 a9 b9 a10 b10 a11 b11 a12 b12 a13 b13 a14 b14 a15 b15
     a16 b16 a17 b17 a18 b18 a19 b19 a20 b20 a21 b21 a22 b22 a23 b23
     a24 b24 a25 b25 a26 b26 a27 b27 a28 b28 a29 b29 a30 b30 a31 b31 : BitVec 128}
    (h0 : a0 = b0) (h1 : a1 = b1) (h2 : a2 = b2) (h3 : a3 = b3)
    (h4 : a4 = b4) (h5 : a5 = b5) (h6 : a6 = b6) (h7 : a7 = b7)
    (h8 : a8 = b8) (h9 : a9 = b9) (h10 : a10 = b10) (h11 : a11 = b11)
    (h12 : a12 = b12) (h13 : a13 = b13) (h14 : a14 = b14) (h15 : a15 = b15)
    (h16 : a16 = b16) (h17 : a17 = b17) (h18 : a18 = b18) (h19 : a19 = b19)
    (h20 : a20 = b20) (h21 : a21 = b21) (h22 : a22 = b22) (h23 : a23 = b23)
    (h24 : a24 = b24) (h25 : a25 = b25) (h26 : a26 = b26) (h27 : a27 = b27)
    (h28 : a28 = b28) (h29 : a29 = b29) (h30 : a30 = b30) (h31 : a31 = b31) :
    SimdRegs.mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
        a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 =
      SimdRegs.mk b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
        b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 := by
  subst h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
    h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31
  rfl

theorem ext_lane64_forall {u v : BitVec 128}
    (h : ∀ i : Fin 2, LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 u i =
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 v i) : u = v :=
  ext_lane64 (h ⟨0, by decide⟩) (h ⟨1, by decide⟩)

theorem lane64_dualLane_ite (s0 s1 : KeccakState) (idx : Nat) (i : Fin 2) :
    LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 (dualLane s0 s1 idx) i =
      (if i.val = 0 then s0 else s1).getD idx 0#64 := by
  rcases i with ⟨_ | _ | n, hi⟩
  · simp [lane64_dualLane]
  · simp [lane64_dualLane]
  · omega

theorem lane64_dualLane_round (s0 s1 : KeccakState) (rc : BitVec 64) (idx : Nat) (i : Fin 2) :
    LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64
        (dualLane (keccakF1600Round s0 rc) (keccakF1600Round s1 rc) idx) i =
      (keccakF1600Round (if i.val = 0 then s0 else s1) rc).getD idx 0#64 := by
  rcases i with ⟨_ | _ | n, hi⟩
  · simp [lane64_dualLane]
  · simp [lane64_dualLane]
  · omega

theorem bv64_rot0 (x : BitVec 64) : x.rotateLeft 0 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp [hk]

theorem bv64_rotateLeft_xor (a b : BitVec 64) (k : Nat) :
    (a ^^^ b).rotateLeft k = a.rotateLeft k ^^^ b.rotateLeft k := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases h : i < k % 64 <;> simp [hi, h]

def stLane (s : KeccakState) (idx : Nat) : BitVec 64 :=
  s.getD idx 0#64

theorem getD_eq_stLane (s : KeccakState) (idx : Nat) :
    s.getD idx 0#64 = stLane s idx := by
  rfl

attribute [local irreducible] stLane

theorem lane64_dualLane_0 (s0 s1 : KeccakState) (idx : Nat) :
    lane64 (dualLane s0 s1 idx) ⟨0, by decide⟩ = s0.getD idx 0#64 := by
  simp [lane64_dualLane]

theorem lane64_dualLane_1 (s0 s1 : KeccakState) (idx : Nat) :
    lane64 (dualLane s0 s1 idx) ⟨1, by decide⟩ = s1.getD idx 0#64 := by
  simp [lane64_dualLane]

theorem simd_rot2d_1_add (v : BitVec 128) :
    simdUsra2d (zipSimdLanes true 64 v v (fun a b => a + b)) v 63 =
      pack2x64 (fun i => (lane64 v i).rotateLeft 1) := by
  apply ext_lane64 <;>
    simp [zipSimdLanes_add_2d, lane64_simdUsra2d, lane64_simdAdd2d,
      lane64_pack2x64, add_self_add_ushr63_eq_rotateLeft1]

private theorem simd_rot2d_shl (v : BitVec 128) {k s : Nat}
    (hk0 : 0 < k) (hk64 : k < 64) (hs : s = 64 - k) :
    simdUsra2d (mapSimdLanes true 64 v (fun lane => lane <<< k)) v s =
      pack2x64 (fun i => (lane64 v i).rotateLeft k) := by
  subst hs
  apply ext_lane64 <;>
    simp [mapSimdLanes_shl_2d, lane64_simdUsra2d, lane64_simdShl2d,
      lane64_pack2x64, shl_add_ushr_eq_rotateLeft _ hk0 hk64]

theorem simd_rot2d_1_shl (v : BitVec 128) :
    simdUsra2d (mapSimdLanes true 64 v (fun lane => lane <<< 1)) v 63 =
      pack2x64 (fun i => (lane64 v i).rotateLeft 1) :=
  simd_rot2d_shl v (by decide) (by decide) rfl

theorem simd_rot2d_2 (v : BitVec 128) :
    simdUsra2d (mapSimdLanes true 64 v (fun lane => lane <<< 2)) v 62 =
      pack2x64 (fun i => (lane64 v i).rotateLeft 2) :=
  simd_rot2d_shl v (by decide) (by decide) rfl

theorem simd_rot2d_3 (v : BitVec 128) :
    simdUsra2d (mapSimdLanes true 64 v (fun lane => lane <<< 3)) v 61 =
      pack2x64 (fun i => (lane64 v i).rotateLeft 3) :=
  simd_rot2d_shl v (by decide) (by decide) rfl

theorem simd_rot2d_6 (v : BitVec 128) :
    simdUsra2d (mapSimdLanes true 64 v (fun lane => lane <<< 6)) v 58 =
      pack2x64 (fun i => (lane64 v i).rotateLeft 6) :=
  simd_rot2d_shl v (by decide) (by decide) rfl

theorem simd_rot2d_8 (v : BitVec 128) :
    simdUsra2d (mapSimdLanes true 64 v (fun lane => lane <<< 8)) v 56 =
      pack2x64 (fun i => (lane64 v i).rotateLeft 8) :=
  simd_rot2d_shl v (by decide) (by decide) rfl

theorem simd_rot2d_10 (v : BitVec 128) :
    simdUsra2d (mapSimdLanes true 64 v (fun lane => lane <<< 10)) v 54 =
      pack2x64 (fun i => (lane64 v i).rotateLeft 10) :=
  simd_rot2d_shl v (by decide) (by decide) rfl

theorem simd_rot2d_14 (v : BitVec 128) :
    simdUsra2d (mapSimdLanes true 64 v (fun lane => lane <<< 14)) v 50 =
      pack2x64 (fun i => (lane64 v i).rotateLeft 14) :=
  simd_rot2d_shl v (by decide) (by decide) rfl

theorem simd_rot2d_15 (v : BitVec 128) :
    simdUsra2d (mapSimdLanes true 64 v (fun lane => lane <<< 15)) v 49 =
      pack2x64 (fun i => (lane64 v i).rotateLeft 15) :=
  simd_rot2d_shl v (by decide) (by decide) rfl

theorem simd_rot2d_18 (v : BitVec 128) :
    simdUsra2d (mapSimdLanes true 64 v (fun lane => lane <<< 18)) v 46 =
      pack2x64 (fun i => (lane64 v i).rotateLeft 18) :=
  simd_rot2d_shl v (by decide) (by decide) rfl

theorem simd_rot2d_20 (v : BitVec 128) :
    simdUsra2d (mapSimdLanes true 64 v (fun lane => lane <<< 20)) v 44 =
      pack2x64 (fun i => (lane64 v i).rotateLeft 20) :=
  simd_rot2d_shl v (by decide) (by decide) rfl

theorem simd_rot2d_21 (v : BitVec 128) :
    simdUsra2d (mapSimdLanes true 64 v (fun lane => lane <<< 21)) v 43 =
      pack2x64 (fun i => (lane64 v i).rotateLeft 21) :=
  simd_rot2d_shl v (by decide) (by decide) rfl

theorem simd_rot2d_25 (v : BitVec 128) :
    simdUsra2d (mapSimdLanes true 64 v (fun lane => lane <<< 25)) v 39 =
      pack2x64 (fun i => (lane64 v i).rotateLeft 25) :=
  simd_rot2d_shl v (by decide) (by decide) rfl

theorem simd_rot2d_27 (v : BitVec 128) :
    simdUsra2d (mapSimdLanes true 64 v (fun lane => lane <<< 27)) v 37 =
      pack2x64 (fun i => (lane64 v i).rotateLeft 27) :=
  simd_rot2d_shl v (by decide) (by decide) rfl

theorem simd_rot2d_28 (v : BitVec 128) :
    simdUsra2d (mapSimdLanes true 64 v (fun lane => lane <<< 28)) v 36 =
      pack2x64 (fun i => (lane64 v i).rotateLeft 28) :=
  simd_rot2d_shl v (by decide) (by decide) rfl

theorem simd_rot2d_36 (v : BitVec 128) :
    simdUsra2d (mapSimdLanes true 64 v (fun lane => lane <<< 36)) v 28 =
      pack2x64 (fun i => (lane64 v i).rotateLeft 36) :=
  simd_rot2d_shl v (by decide) (by decide) rfl

theorem simd_rot2d_39 (v : BitVec 128) :
    simdUsra2d (mapSimdLanes true 64 v (fun lane => lane <<< 39)) v 25 =
      pack2x64 (fun i => (lane64 v i).rotateLeft 39) :=
  simd_rot2d_shl v (by decide) (by decide) rfl

theorem simd_rot2d_41 (v : BitVec 128) :
    simdUsra2d (mapSimdLanes true 64 v (fun lane => lane <<< 41)) v 23 =
      pack2x64 (fun i => (lane64 v i).rotateLeft 41) :=
  simd_rot2d_shl v (by decide) (by decide) rfl

theorem simd_rot2d_43 (v : BitVec 128) :
    simdUsra2d (mapSimdLanes true 64 v (fun lane => lane <<< 43)) v 21 =
      pack2x64 (fun i => (lane64 v i).rotateLeft 43) :=
  simd_rot2d_shl v (by decide) (by decide) rfl

theorem simd_rot2d_44 (v : BitVec 128) :
    simdUsra2d (mapSimdLanes true 64 v (fun lane => lane <<< 44)) v 20 =
      pack2x64 (fun i => (lane64 v i).rotateLeft 44) :=
  simd_rot2d_shl v (by decide) (by decide) rfl

theorem simd_rot2d_45 (v : BitVec 128) :
    simdUsra2d (mapSimdLanes true 64 v (fun lane => lane <<< 45)) v 19 =
      pack2x64 (fun i => (lane64 v i).rotateLeft 45) :=
  simd_rot2d_shl v (by decide) (by decide) rfl

theorem simd_rot2d_55 (v : BitVec 128) :
    simdUsra2d (mapSimdLanes true 64 v (fun lane => lane <<< 55)) v 9 =
      pack2x64 (fun i => (lane64 v i).rotateLeft 55) :=
  simd_rot2d_shl v (by decide) (by decide) rfl

theorem simd_rot2d_56 (v : BitVec 128) :
    simdUsra2d (mapSimdLanes true 64 v (fun lane => lane <<< 56)) v 8 =
      pack2x64 (fun i => (lane64 v i).rotateLeft 56) :=
  simd_rot2d_shl v (by decide) (by decide) rfl

theorem simd_rot2d_61 (v : BitVec 128) :
    simdUsra2d (mapSimdLanes true 64 v (fun lane => lane <<< 61)) v 3 =
      pack2x64 (fun i => (lane64 v i).rotateLeft 61) :=
  simd_rot2d_shl v (by decide) (by decide) rfl

theorem simd_rot2d_62 (v : BitVec 128) :
    simdUsra2d (mapSimdLanes true 64 v (fun lane => lane <<< 62)) v 2 =
      pack2x64 (fun i => (lane64 v i).rotateLeft 62) :=
  simd_rot2d_shl v (by decide) (by decide) rfl

end LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermuteShared
