/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import

/-!
# Element & GPR Move AdvSIMD Bridges (`LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves`)

GPR/element `DUP`, `INS`, `UMOV`, `simdDupScalar`, and `FMOV` evaluator bridges for ML-KEM-768
Incremental verification (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves

open Arm64 (Reg VReg mapSimdLanes getSimdLane evalSimdDupScalar)
open AtomSep (MachineRegs)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  lane8 lane16 lane32 lane64 pack2x64 pack16x8 dup8x16 dup4hLow
  lane16_dup8x16 lane16_dup4hLow_lt4 lane16_dup4hLow_ge4 lane64_pack2x64 ext_lane16 ext_lane32
)
open LibsignalBinary.Proofs.Crypto.MlKem.SimdEval (
  ext_lane64 getLsbD_0xffffffffffffffff_128
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  simdZip1_2d dup4x32 dup2x64
  simdIns8 simdIns16 simdIns32 simdIns64
  lane32_dup4x32 lane64_dup2x64
  lane16_simdIns16 lane32_simdIns32
  pure_lane8_eq mask16_getLsbD mask32_getLsbD shr_and16_eq_zext shr_and32_eq_zext
  lane16_mapSimdLanes lane16_mapSimdLanes_false lane32_mapSimdLanes
)

private theorem some_writeVReg128_congr {pc : BitVec 64} {rb : MachineRegs} {rd : VReg}
    {u v : BitVec 128} (h : u = v) :
    (some (pc + 4#64, rb.writeVReg128 rd u) : Option (BitVec 64 × MachineRegs)) =
      some (pc + 4#64, rb.writeVReg128 rd v) := h ▸ rfl

@[elab_as_elim]
private theorem fin16_cases {P : Fin 16 → Prop}
    (h0  : P ⟨0, by decide⟩)  (h1  : P ⟨1, by decide⟩)  (h2  : P ⟨2, by decide⟩)  (h3  : P ⟨3, by decide⟩)
    (h4  : P ⟨4, by decide⟩)  (h5  : P ⟨5, by decide⟩)  (h6  : P ⟨6, by decide⟩)  (h7  : P ⟨7, by decide⟩)
    (h8  : P ⟨8, by decide⟩)  (h9  : P ⟨9, by decide⟩)  (h10 : P ⟨10, by decide⟩) (h11 : P ⟨11, by decide⟩)
    (h12 : P ⟨12, by decide⟩) (h13 : P ⟨13, by decide⟩) (h14 : P ⟨14, by decide⟩) (h15 : P ⟨15, by decide⟩)
    (i : Fin 16) : P i := by
  rcases i with ⟨n, hn⟩
  match n with
  | 0  => exact h0  | 1  => exact h1  | 2  => exact h2  | 3  => exact h3
  | 4  => exact h4  | 5  => exact h5  | 6  => exact h6  | 7  => exact h7
  | 8  => exact h8  | 9  => exact h9  | 10 => exact h10 | 11 => exact h11
  | 12 => exact h12 | 13 => exact h13 | 14 => exact h14 | 15 => exact h15
  | _ + 16 => omega

private theorem getLsbD_append8_lo {w : Nat} (hi : BitVec w) (lo : BitVec 8) {idx : Nat}
    (h : idx < 8) : (hi ++ lo).getLsbD idx = lo.getLsbD idx := by
  simp [BitVec.getLsbD_append, h]

private theorem getLsbD_append8_hi {w : Nat} (hi : BitVec w) (lo : BitVec 8) {m k : Nat} :
    (hi ++ lo).getLsbD (8 * (m + 1) + k) = hi.getLsbD (8 * m + k) := by
  simp only [BitVec.getLsbD_append, show ¬ (8 * (m + 1) + k < 8) by omega, ↓reduceIte]
  congr 1; omega

private theorem lane8_pack16x8 (f : Fin 16 → BitVec 8) (j : Fin 16) :
    lane8 (pack16x8 f) j = f j := by
  induction j using fin16_cases <;> (
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    dsimp only [pack16x8, lane8]
    rw [BitVec.getLsbD_extractLsb']
    simp only [hk, decide_true, Bool.true_and]
    repeat rw [getLsbD_append8_hi]
    rw [Nat.mul_zero, Nat.zero_add]
    try rw [getLsbD_append8_lo _ _ hk]
    rfl
  )

/-! ## 1. `DUP` Bridges -/

theorem evalPure_dup8h (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdInsDup true false 2#5 1#4 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (dup8x16 ((rb.readReg64 (Reg.fromZRBits rn)).truncate 16))) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdInsDupPure?]
  simp (config := { decide := true }) only [↓reduceIte]
  refine some_writeVReg128_congr ?_; apply ext_lane16; intro i
  change lane16 (mapSimdLanes true 16 0#128 (fun _ =>
    (rb.readReg64 (Reg.fromZRBits rn)).zeroExtend 128 &&& ((1#128 <<< 16) - 1#128))) i = _
  rw [lane16_mapSimdLanes, lane16_dup8x16, show ((1#128 <<< 16) - 1#128) = 0xffff#128 from rfl]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, mask16_getLsbD,
      BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth]
  simp [hk, show k < 64 by omega, show k < 128 by omega]

theorem evalPure_dup4h (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdInsDup false false 2#5 1#4 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (dup4hLow ((rb.readReg64 (Reg.fromZRBits rn)).truncate 16))) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdInsDupPure?]
  simp (config := { decide := true }) only [↓reduceIte]
  refine some_writeVReg128_congr ?_; apply ext_lane16; intro i
  change lane16 (mapSimdLanes false 16 0#128 (fun _ =>
    (rb.readReg64 (Reg.fromZRBits rn)).zeroExtend 128 &&& ((1#128 <<< 16) - 1#128))) i = _
  rw [lane16_mapSimdLanes_false, show ((1#128 <<< 16) - 1#128) = 0xffff#128 from rfl]
  by_cases hi4 : i.val < 4
  · simp only [hi4, ↓reduceIte, lane16_dup4hLow_lt4 _ _ hi4]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, mask16_getLsbD,
        BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth]
    simp [hk, show k < 64 by omega, show k < 128 by omega]
  · simp only [hi4, ↓reduceIte, lane16_dup4hLow_ge4 _ i (by omega)]

theorem evalPure_dup4s (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdInsDup true false 4#5 1#4 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (dup4x32 ((rb.readReg64 (Reg.fromZRBits rn)).truncate 32))) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdInsDupPure?]
  simp (config := { decide := true }) only [↓reduceIte]
  refine some_writeVReg128_congr ?_; apply ext_lane32; intro i
  change lane32 (mapSimdLanes true 32 0#128 (fun _ =>
    (rb.readReg64 (Reg.fromZRBits rn)).zeroExtend 128 &&& ((1#128 <<< 32) - 1#128))) i = _
  rw [lane32_mapSimdLanes, lane32_dup4x32, show ((1#128 <<< 32) - 1#128) = 0xffffffff#128 from rfl]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, mask32_getLsbD,
      BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth]
  simp [hk, show k < 64 by omega, show k < 128 by omega]

private theorem mapSimdLanes_64_const (c : BitVec 128) :
    mapSimdLanes true 64 0#128 (fun _ => c) =
      (c &&& 0xffffffffffffffff#128) ||| ((c &&& 0xffffffffffffffff#128) <<< 64) := by
  have hr : mapSimdLanes true 64 0#128 (fun _ => c) =
      (List.range 2).foldl (fun acc i =>
        acc ||| ((c &&& 0xffffffffffffffff#128) <<< (i * 64))) 0#128 := by
    dsimp only [mapSimdLanes]
    simp only [Std.Legacy.Range.forIn_eq_forIn_range']
    rfl
  rw [hr, show List.range 2 = [0, 1] from rfl]
  simp [List.foldl]

theorem evalPure_dup2d_0 (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdInsDup true false 8#5 0#4 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (dup2x64 (lane64 (rb.readVReg128 rn) 0))) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdInsDupPure?]
  simp (config := { decide := true }) only [↓reduceIte]
  refine some_writeVReg128_congr ?_
  rw [mapSimdLanes_64_const]
  dsimp only [getSimdLane]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [dup2x64, pack2x64, lane64, BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append,
    BitVec.getLsbD_extractLsb', show (1#128 <<< 64 - 1#128) = 0xffffffffffffffff#128 from rfl,
    getLsbD_0xffffffffffffffff_128, hk, decide_true, Bool.true_and]
  by_cases hk64 : k < 64 <;> simp [hk64, show k - 64 < 64 by omega]

theorem evalPure_dup2d_1 (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdInsDup true false 24#5 0#4 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (dup2x64 (lane64 (rb.readVReg128 rn) 1))) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdInsDupPure?]
  simp (config := { decide := true }) only [↓reduceIte]
  refine some_writeVReg128_congr ?_
  rw [mapSimdLanes_64_const]
  dsimp only [getSimdLane]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [dup2x64, pack2x64, lane64, BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append,
    BitVec.getLsbD_extractLsb', show (1#128 <<< 64 - 1#128) = 0xffffffffffffffff#128 from rfl,
    getLsbD_0xffffffffffffffff_128, hk, decide_true, Bool.true_and]
  by_cases hk64 : k < 64
  · simp [hk64, show 64 + k = k + 64 by omega]
  · simp [hk64, show k - 64 < 64 by omega, show 64 + (k - 64) = k by omega]

/-! ## 2. `INS`, `UMOV`, `simdDupScalar`, and `FMOV` Bridges -/

theorem evalPure_ins_b0 (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdInsDup true false 1#5 3#4 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd
        (simdIns8 (rb.readVReg128 rd) 0 ((rb.readReg64 (Reg.fromZRBits rn)).truncate 8))) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdInsDupPure?]
  simp (config := { decide := true }) only [↓reduceIte]
  refine some_writeVReg128_congr ?_
  rw [show (1#5 : BitVec 5).toNat >>> 1 * 8 = 0 from rfl]
  apply AtomSep.Pure.eq_of_lane8_eq; intro i hi
  rw [pure_lane8_eq _ ⟨i, hi⟩, pure_lane8_eq _ ⟨i, hi⟩]
  simp only [simdIns8, lane8_pack16x8, BitVec.shiftLeft_zero,
    show (1#128 <<< 8 - 1#128) = 0xff#128 from rfl]
  have hm8 : ∀ b : Nat, (0xff#128).getLsbD b = decide (b < 8) := by
    intro b; by_cases hb128 : b < 128
    · revert b hb128; decide
    · simp [BitVec.getLsbD_of_ge 0xff#128 b (by omega), show ¬ (b < 8) by omega]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  unfold lane8
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_not, BitVec.zeroExtend, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
    hm8, hk, decide_true, Bool.true_and]
  by_cases hi0 : i = 0
  · subst hi0
    simp [hk, show k < 64 by omega, show k < 128 by omega]
  · simp [hi0, hk, show ¬ (8 * i + k < 8) by omega, show 8 * i + k < 128 by omega]

private theorem ins_h_mask_eq (vd : BitVec 128) (w : BitVec 64) (c : Fin 8) :
    ((vd &&& ~~~(((1#128 <<< 16) - 1#128) <<< (c.val * 16))) |||
      (((w.zeroExtend 128) &&& ((1#128 <<< 16) - 1#128)) <<< (c.val * 16))) =
      simdIns16 vd c (w.truncate 16) := by
  apply ext_lane16; intro i
  rw [lane16_simdIns16, show ((1#128 <<< 16) - 1#128) = 0xffff#128 from rfl]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  have hb128 : 16 * i.val + k < 128 := by omega
  unfold lane16
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and,
      BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_and, mask16_getLsbD]
  by_cases hij : i = c
  · subst hij
    simp [hk, hb128, show ¬ (16 * i.val + k < i.val * 16) by omega,
      show 16 * i.val + k - i.val * 16 = k by omega, BitVec.truncate_eq_setWidth,
      BitVec.zeroExtend, show k < 64 by omega, show k < 128 by omega]
  · have hne : i.val ≠ c.val := fun h => hij (Fin.ext h)
    by_cases hlt : 16 * i.val + k < c.val * 16
    · simp only [hne, ↓reduceIte, BitVec.getLsbD_extractLsb']; simp [hk, hb128, hlt]
    · simp only [hne, ↓reduceIte, BitVec.getLsbD_extractLsb']
      simp [hk, hb128, hlt, show ¬ (16 * i.val + k - c.val * 16 < 16) by omega]

theorem evalPure_ins_h1 (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdInsDup true false 6#5 3#4 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd
        (simdIns16 (rb.readVReg128 rd) 1 ((rb.readReg64 (Reg.fromZRBits rn)).truncate 16))) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdInsDupPure?]
  simp (config := { decide := true }) only [↓reduceIte]
  exact some_writeVReg128_congr (ins_h_mask_eq (rb.readVReg128 rd) (rb.readReg64 (Reg.fromZRBits rn)) 1)

theorem evalPure_ins_h2 (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdInsDup true false 10#5 3#4 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd
        (simdIns16 (rb.readVReg128 rd) 2 ((rb.readReg64 (Reg.fromZRBits rn)).truncate 16))) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdInsDupPure?]
  simp (config := { decide := true }) only [↓reduceIte]
  exact some_writeVReg128_congr (ins_h_mask_eq (rb.readVReg128 rd) (rb.readReg64 (Reg.fromZRBits rn)) 2)

theorem evalPure_ins_h3 (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdInsDup true false 14#5 3#4 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd
        (simdIns16 (rb.readVReg128 rd) 3 ((rb.readReg64 (Reg.fromZRBits rn)).truncate 16))) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdInsDupPure?]
  simp (config := { decide := true }) only [↓reduceIte]
  exact some_writeVReg128_congr (ins_h_mask_eq (rb.readVReg128 rd) (rb.readReg64 (Reg.fromZRBits rn)) 3)

theorem evalPure_ins_v_h3_h3 (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdInsDup true true 14#5 6#4 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd
        (simdIns16 (rb.readVReg128 rd) 3 (lane16 (rb.readVReg128 rn) 3))) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdInsDupPure?]
  simp (config := { decide := true }) only [↓reduceIte]
  refine some_writeVReg128_congr ?_
  have hg : getSimdLane (rb.readVReg128 rn) 16 3 = (lane16 (rb.readVReg128 rn) 3).zeroExtend 128 :=
    shr_and16_eq_zext (rb.readVReg128 rn) 3
  rw [show (6#4 : BitVec 4).toNat >>> 1 = 3 from rfl, hg]
  have htr : (((lane16 (rb.readVReg128 rn) 3).zeroExtend 64).truncate 16) = lane16 (rb.readVReg128 rn) 3 := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp [BitVec.truncate_eq_setWidth, BitVec.zeroExtend, hk]
  have hext : ((lane16 (rb.readVReg128 rn) 3).zeroExtend 128) =
      (((lane16 (rb.readVReg128 rn) 3).zeroExtend 64).zeroExtend 128 &&& ((1#128 <<< 16) - 1#128)) := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [show ((1#128 <<< 16) - 1#128) = 0xffff#128 from rfl, BitVec.getLsbD_and, mask16_getLsbD]
    by_cases hk16 : k < 16
    · simp [BitVec.zeroExtend, hk, hk16]
    · simp [BitVec.zeroExtend, hk, hk16, BitVec.getLsbD_of_ge (lane16 (rb.readVReg128 rn) 3) k (by omega)]
  rw [show (14#5 : BitVec 5).toNat >>> 2 = 3 from rfl, hext]
  have hins := ins_h_mask_eq (rb.readVReg128 rd) ((lane16 (rb.readVReg128 rn) 3).zeroExtend 64) 3
  rw [htr] at hins
  exact hins

private theorem ins_v_s_eq (vd vn : BitVec 128) (c : Fin 4) :
    ((vd &&& ~~~(((1#128 <<< 32) - 1#128) <<< (c.val * 32))) |||
      ((getSimdLane vn 32 c.val) <<< (c.val * 32))) =
      simdIns32 vd c (lane32 vn c) := by
  dsimp only [getSimdLane]
  rw [show ((1#128 <<< 32) - 1#128) = 0xffffffff#128 from rfl, shr_and32_eq_zext vn c]
  apply ext_lane32; intro i
  rw [lane32_simdIns32]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  have hb128 : 32 * i.val + k < 128 := by omega
  unfold lane32
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and,
      BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft, mask32_getLsbD]
  by_cases hij : i = c
  · subst hij
    simp [hk, hb128, show ¬ (32 * i.val + k < i.val * 32) by omega,
      show 32 * i.val + k - i.val * 32 = k by omega, BitVec.zeroExtend, show k < 128 by omega]
  · have hne : i.val ≠ c.val := fun h => hij (Fin.ext h)
    by_cases hlt : 32 * i.val + k < c.val * 32
    · simp only [hne, ↓reduceIte, BitVec.getLsbD_extractLsb']; simp [hk, hb128, hlt]
    · simp only [hne, ↓reduceIte, BitVec.getLsbD_extractLsb']
      simp [hk, hb128, hlt, show ¬ (32 * i.val + k - c.val * 32 < 32) by omega]

theorem evalPure_ins_v_s1_s1 (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdInsDup true true 12#5 4#4 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd
        (simdIns32 (rb.readVReg128 rd) 1 (lane32 (rb.readVReg128 rn) 1))) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdInsDupPure?]
  simp (config := { decide := true }) only [↓reduceIte]
  exact some_writeVReg128_congr (ins_v_s_eq (rb.readVReg128 rd) (rb.readVReg128 rn) 1)

theorem evalPure_ins_v_s3_s3 (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdInsDup true true 28#5 12#4 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd
        (simdIns32 (rb.readVReg128 rd) 3 (lane32 (rb.readVReg128 rn) 3))) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdInsDupPure?]
  simp (config := { decide := true }) only [↓reduceIte]
  exact some_writeVReg128_congr (ins_v_s_eq (rb.readVReg128 rd) (rb.readVReg128 rn) 3)

theorem evalPure_ins_d1_d0 (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdInsDup true true 24#5 0#4 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd
        (simdZip1_2d (rb.readVReg128 rd) (rb.readVReg128 rn))) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdInsDupPure?]
  simp (config := { decide := true }) only [↓reduceIte]
  refine some_writeVReg128_congr ?_
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [getSimdLane, show ((1#128 <<< 64) - 1#128) = 0xffffffffffffffff#128 from rfl]
  simp only [simdZip1_2d, pack2x64, lane64, BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_append, hk, decide_true, Bool.true_and,
    getLsbD_0xffffffffffffffff_128]
  by_cases hk64 : k < 64 <;> simp [hk64, show k - 64 < 64 by omega]

theorem evalPure_ins_d1_d1 (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdInsDup true true 24#5 8#4 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd
        (simdIns64 (rb.readVReg128 rd) 1 (lane64 (rb.readVReg128 rn) 1))) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdInsDupPure?]
  simp (config := { decide := true }) only [↓reduceIte]
  refine some_writeVReg128_congr ?_
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [getSimdLane, show ((1#128 <<< 64) - 1#128) = 0xffffffffffffffff#128 from rfl]
  simp only [simdIns64, pack2x64, lane64, BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_append, hk, decide_true, Bool.true_and,
    getLsbD_0xffffffffffffffff_128]
  by_cases hk64 : k < 64
  · simp [hk64]
  · simp [hk64, show k - 64 < 64 by omega, show 64 + (k - 64) = k by omega]

theorem evalPure_umov_x_d1 (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdInsDup true false 24#5 7#4 rn rd) rb =
      some (pc + 4#64, rb.writeReg64 (Reg.fromZRBits rd) (lane64 (rb.readVReg128 rn) 1)) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdInsDupPure?, MachineRegs.writeReg64]
  simp (config := { decide := true }) only [↓reduceIte]
  refine congrArg (fun v => some (pc + 4#64, rb.writeReg .W64 (Reg.fromZRBits rd) v)) ?_
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [getSimdLane, show ((1#128 <<< 64) - 1#128) = 0xffffffffffffffff#128 from rfl,
      show (24#5 : BitVec 5).toNat >>> 4 * 64 = 64 from rfl]
  simp [lane64, BitVec.truncate_eq_setWidth, hk, show k < 128 by omega]

theorem evalPure_dupScalar_b4 (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdDupScalar 9#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd ((lane8 (rb.readVReg128 rn) 4).zeroExtend 128)) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdDupScalarPure?, evalSimdDupScalar, getSimdLane]
  simp (config := { decide := true }) only [↓reduceIte]
  refine some_writeVReg128_congr ?_
  have hm8 : ∀ b : Nat, ((1#128 <<< 8) - 1#128).getLsbD b = decide (b < 8) := by
    intro b; rw [show ((1#128 <<< 8) - 1#128) = 0xff#128 from rfl]
    by_cases hb128 : b < 128
    · revert b hb128; decide
    · simp [BitVec.getLsbD_of_ge 0xff#128 b (by omega), show ¬ (b < 8) by omega]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [show (9#5 : BitVec 5).toNat >>> 1 * 8 = 32 from rfl]
  simp only [lane8, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.zeroExtend,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', hm8, hk, decide_true, Bool.true_and]
  by_cases hk8 : k < 8 <;> simp [hk8]

theorem evalPure_dupScalar_b12 (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdDupScalar 25#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd ((lane8 (rb.readVReg128 rn) 12).zeroExtend 128)) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdDupScalarPure?, evalSimdDupScalar, getSimdLane]
  simp (config := { decide := true }) only [↓reduceIte]
  refine some_writeVReg128_congr ?_
  have hm8 : ∀ b : Nat, ((1#128 <<< 8) - 1#128).getLsbD b = decide (b < 8) := by
    intro b; rw [show ((1#128 <<< 8) - 1#128) = 0xff#128 from rfl]
    by_cases hb128 : b < 128
    · revert b hb128; decide
    · simp [BitVec.getLsbD_of_ge 0xff#128 b (by omega), show ¬ (b < 8) by omega]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [show (25#5 : BitVec 5).toNat >>> 1 * 8 = 96 from rfl]
  simp only [lane8, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.zeroExtend,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', hm8, hk, decide_true, Bool.true_and]
  by_cases hk8 : k < 8 <;> simp [hk8]

theorem evalPure_dupScalar_h2 (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdDupScalar 10#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd ((lane16 (rb.readVReg128 rn) 2).zeroExtend 128)) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdDupScalarPure?, evalSimdDupScalar]
  simp (config := { decide := true }) only [↓reduceIte]
  exact some_writeVReg128_congr (shr_and16_eq_zext (rb.readVReg128 rn) 2)

theorem evalPure_dupScalar_d1 (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdDupScalar 24#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd ((lane64 (rb.readVReg128 rn) 1).zeroExtend 128)) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdDupScalarPure?, evalSimdDupScalar, getSimdLane]
  simp (config := { decide := true }) only [↓reduceIte]
  refine some_writeVReg128_congr ?_
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [show ((1#128 <<< 64) - 1#128) = 0xffffffffffffffff#128 from rfl,
      show (24#5 : BitVec 5).toNat >>> 4 * 64 = 64 from rfl]
  simp only [lane64, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.zeroExtend,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', getLsbD_0xffffffffffffffff_128,
    hk, decide_true, Bool.true_and]
  by_cases hk64 : k < 64 <;> simp [hk64, Nat.add_comm]

theorem evalPure_fmov_s_w (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.fmovGprVec false 0#2 0#2 7#3 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (((rb.readReg64 (Reg.fromZRBits rn)).truncate 32).zeroExtend 128)) := rfl

theorem evalPure_fmov_w_s (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.fmovGprVec false 0#2 0#2 6#3 rn rd) rb =
      some (pc + 4#64, rb.writeReg64 (Reg.fromZRBits rd) (((rb.readVReg128 rn).truncate 32).zeroExtend 64)) := rfl

theorem evalPure_fmov_x_d (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.fmovGprVec true 1#2 0#2 6#3 rn rd) rb =
      some (pc + 4#64, rb.writeReg64 (Reg.fromZRBits rd) (lane64 (rb.readVReg128 rn) 0)) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalFmovGprVecPure?, MachineRegs.writeReg64]
  simp (config := { decide := true }) only [↓reduceIte]
  refine congrArg (fun v => some (pc + 4#64, rb.writeReg .W64 (Reg.fromZRBits rd) v)) ?_
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp [MachineRegs.readVReg64, lane64, BitVec.truncate_eq_setWidth, hk]

theorem evalMemReadAddr_ldrQ128_addr (pc : BitVec 64) (vt : VReg) (base : Reg)
    (imm addr : BitVec 64) (rb : MachineRegs) (haddr : rb.readReg64 base + imm = addr) :
    AtomSep.evalMemReadAddr? pc (.ldrSimd .Q128 vt (.Offset base imm)) rb =
      some (addr, 16) := by
  subst haddr; rfl

theorem evalMemReadFinish_ldrQ128_leBytes128 (pc : BitVec 64) (vt : VReg) (base : Reg)
    (imm : BitVec 64) (rb : MachineRegs) (val : BitVec 128) :
    AtomSep.evalMemReadFinish? pc (.ldrSimd .Q128 vt (.Offset base imm)) rb (Arm64.leBytes128 val) =
      some (pc + 4#64, rb.writeVReg128 vt val) := by
  dsimp only [AtomSep.evalMemReadFinish?, AtomSep.decodeSimdSizedPure,
    AtomSep.evalAddrModePure, AtomSep.applyAddrWritebackPure]
  rw [AtomSep.word128OfBytesLE_leBytes128]

theorem evalMemWrite_strQ128_addr (pc : BitVec 64) (vt : VReg) (base : Reg)
    (imm addr : BitVec 64) (rb : MachineRegs) (val : BitVec 128)
    (haddr : rb.readReg64 base + imm = addr) (hval : rb.readVReg128 vt = val) :
    AtomSep.evalMemWrite? pc (.strSimd .Q128 vt (.Offset base imm)) rb =
      some (addr, Arm64.leBytes128 val, pc + 4#64, rb) := by
  subst haddr hval; rfl

theorem leBytes128_len_eq (a b : BitVec 128) :
    (Arm64.leBytes128 a).length = (Arm64.leBytes128 b).length := by
  rw [AtomSep.length_leBytes128, AtomSep.length_leBytes128]

theorem evalPure_addReg64_lsl0 (pc : BitVec 64) (rd rn rm : Reg) (rb : MachineRegs)
    (hrd : rd ≠ .sp) (hrn : rn ≠ .sp) (hrm : rm ≠ .sp) :
    AtomSep.evalPureInstr? pc (.addSubShift .W64 .ADD rd rn rm .LSL 0) rb =
      some (pc + 4#64, rb.writeReg64 rd (rb.readReg64 rn + rb.readReg64 rm)) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalAddSubShiftPure, Arm64.shiftVal,
    Arm64.shift64, AtomSep.evalAddSubNoCarry, AtomSep.applyOptPState]
  rw [BitVec.shiftLeft_zero]
  cases rd <;> try contradiction
  all_goals (cases rn <;> try contradiction)
  all_goals (cases rm <;> try contradiction)
  all_goals rfl

theorem evalPure_addImm64_noshift (pc : BitVec 64) (rd rn : Reg) (imm12 : BitVec 12)
    (imm64 : BitVec 64) (rb : MachineRegs)
    (hrd : rd ≠ .sp) (himm : imm12.zeroExtend 64 = imm64) :
    AtomSep.evalPureInstr? pc (.addSubImm .W64 .ADD rd rn imm12 false) rb =
      some (pc + 4#64, rb.writeReg64 rd (rb.readReg64 rn + imm64)) := by
  subst himm
  cases rd <;> try contradiction
  all_goals (cases rn <;> rfl)

theorem evalPure_cmpImm64_noshift (pc : BitVec 64) (rn : Reg) (imm12 : BitVec 12)
    (imm64 : BitVec 64) (rb : MachineRegs) (himm : imm12.zeroExtend 64 = imm64) :
    AtomSep.evalPureInstr? pc (.addSubImm .W64 .SUBS .xzr rn imm12 false) rb =
      some (pc + 4#64, { rb with pstate := AtomSep.subPState (rb.readReg64 rn) imm64 }) := by
  subst himm
  cases rn <;> rfl

theorem evalMemReadAddr_ld1r2d_addr (pc : BitVec 64) (rn : Reg) (vt : VReg)
    (addr : BitVec 64) (rb : MachineRegs) (haddr : rb.readReg64 rn = addr) :
    AtomSep.evalMemReadAddr? pc (.simdLd1r true 3#2 rn false 31#5 vt) rb =
      some (addr, 8) := by
  subst haddr; rfl

private theorem ld1r_2d_pack_local (rc : BitVec 64) :
    mapSimdLanes true 64 0#128 (fun _ => rc.zeroExtend 128) = pack2x64 (fun _ => rc) := by
  have hr : mapSimdLanes true 64 0#128 (fun _ => rc.zeroExtend 128) =
      (List.range 2).foldl (fun acc i =>
        acc ||| (((rc.zeroExtend 128) &&& 0xffffffffffffffff#128) <<< (i * 64))) 0#128 := by
    dsimp only [mapSimdLanes]
    simp only [Std.Legacy.Range.forIn_eq_forIn_range']
    rfl
  rw [hr, show List.range 2 = [0, 1] from rfl]
  simp only [List.foldl]
  apply ext_lane64
  · rw [lane64_pack2x64]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp [-BitVec.getLsbD_eq_getElem, lane64, hk, show k < 128 by omega]
  · rw [lane64_pack2x64]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp [-BitVec.getLsbD_eq_getElem, lane64, hk, show k < 128 by omega,
      show 64 + k < 128 by omega, show ¬ (64 + k < 64) by omega]

theorem evalMemReadFinish_ld1r2d_leBytes64 (pc : BitVec 64) (rn : Reg) (vt : VReg)
    (rb : MachineRegs) (rc : BitVec 64) :
    AtomSep.evalMemReadFinish? pc (.simdLd1r true 3#2 rn false 31#5 vt) rb (Arm64.leBytes64 rc) =
      some (pc + 4#64, rb.writeVReg128 vt (pack2x64 (fun _ => rc))) := by
  dsimp only [AtomSep.evalMemReadFinish?, Arm64.MemWidth.ofBits, Arm64.MemWidth.bytes,
    AtomSep.decodeMemSizedPure]
  simp (config := { decide := true }) only [↓reduceIte]
  rw [AtomSep.word64OfBytesLE_leBytes64, ld1r_2d_pack_local]

/-! ## `O(log N)` Binary `WordTree` Cache for Multi-Hundred-Instruction Sub-Atoms -/

inductive WordTree where
  | leaf (w : BitVec 32)
  | node (even odd : WordTree)

@[expose] def WordTree.lookup : WordTree → Nat → BitVec 32
  | .leaf w, _ => w
  | .node even odd, idx =>
    if idx % 2 == 0 then even.lookup (idx / 2) else odd.lookup (idx / 2)

@[expose] def checkWordTree : List (BitVec 8) → Nat → WordTree → Bool
  | b0 :: b1 :: b2 :: b3 :: rest, base, t =>
    ((b3 ++ b2 ++ b1 ++ b0) == t.lookup base) && checkWordTree rest (base + 1) t
  | _, _, _ => true

theorem checkWordTree_lookup {bs : List (BitVec 8)} {t : WordTree} :
    ∀ (base k : Nat),
      checkWordTree bs base t = true →
      4 * k + 4 ≤ bs.length →
      Arm64.word32OfBytesLE bs (4 * k) = t.lookup (base + k)
  | base, 0, hchk, hbnd => by
    rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩ <;> simp at hbnd
    dsimp only [checkWordTree] at hchk
    rw [Bool.and_eq_true, beq_iff_eq] at hchk
    rw [Nat.add_zero]
    exact hchk.1
  | base, k + 1, hchk, hbnd => by
    rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩ <;> simp at hbnd
    dsimp only [checkWordTree] at hchk
    rw [Bool.and_eq_true] at hchk
    have ih := checkWordTree_lookup (bs := rest) (base + 1) k hchk.2 (by omega)
    have h4 : Arm64.word32OfBytesLE (b0 :: b1 :: b2 :: b3 :: rest) (4 * (k + 1)) =
        Arm64.word32OfBytesLE rest (4 * k) := by
      dsimp only [Arm64.word32OfBytesLE]
      have e3 : 4 * (k + 1) + 3 = (4 * k + 3) + 4 := by omega
      have e2 : 4 * (k + 1) + 2 = (4 * k + 2) + 4 := by omega
      have e1 : 4 * (k + 1) + 1 = (4 * k + 1) + 4 := by omega
      have e0 : 4 * (k + 1) = (4 * k) + 4 := by omega
      rw [e3, e2, e1, e0]; rfl
    rw [h4, ih, show base + (k + 1) = base + 1 + k by omega]

theorem decode_of_checkWordTree {bs : List (BitVec 8)} {t : WordTree}
    {k off : Nat} {w : BitVec 32} {inst : Arm64.Instr}
    (hchk : checkWordTree bs 0 t = true)
    (hoff : 4 * k = off)
    (hbnd : off + 4 ≤ bs.length)
    (hw : t.lookup k = w)
    (hdec : Arm64.decode w = some inst) :
    Arm64.decode (Arm64.word32OfBytesLE bs off) = some inst := by
  subst hoff
  have h1 := checkWordTree_lookup (bs := bs) (t := t) 0 k hchk hbnd
  rw [Nat.zero_add] at h1
  rw [h1]
  exact Eq.mp (congrArg (fun u => Arm64.decode u = some inst) hw.symm) hdec

end LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves
