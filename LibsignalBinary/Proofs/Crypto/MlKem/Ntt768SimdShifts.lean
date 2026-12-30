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
# Shift, Compare, & Unary AdvSIMD Evaluator Bridges (`LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdShifts`)

Parametric immediate shifts (`SSHR`, `USHR`, `SHL`, `USRA`, `SLI`, `SHRN`, `USHLL`), variable
shifts (`USHL`, `SSHL`), comparisons (`CMEQ`, `CMLT`, `CMHS`), and unary vector ops (`REV64`,
`FNEG`, `XTN`) for ML-KEM-768 Incremental verification (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdShifts

open Arm64 (VReg zipSimdLanes mapSimdLanes)
open AtomSep (MachineRegs)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  lane8 lane16 lane32 lane64 pack8x16 pack2x64 fin8_cases fin4_cases
  lane16_pack8x16 ext_lane16 ext_lane32
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdSshr8h simdUshr8h simdSshl8h simdUshl8h simdSshlElem16 simdUshlElem16
  simdSli4s simdSli2d simdCmeqZero8h simdCmltZero8h simdCmhs8h
  lane16_simdUshr8h lane32_simdSli4s lane64_simdSli2d
  lane16_simdCmeqZero8h lane16_simdCmltZero8h lane16_simdCmhs8h
)
open LibsignalBinary.Proofs.Crypto.MlKem.SimdEval (
  simdShl2d simdUsra2d simdXtn4h simdShrn4h16
  ext_lane64 mapSimdLanes_shl_2d getLsbD_0xffffffff_64
  evalSimdImmShiftPure?_sshr_8h evalSimdImmShiftPure?_usra_2d
  evalSimdImmShiftPure?_shrn_4h_16 evalSimdTwoRegMiscPure?_xtn_4h
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  simdShl4s simdUshr4s simdRev64_4s simdUshll8h0 simdUshl4h simdFneg2d
  lane32_simdShl4s lane32_simdUshr4s lane32_simdRev64_4s
  lane16_simdUshll8h0 lane16_simdUshl4h lane64_simdFneg2d
  mask16_getLsbD mask32_getLsbD mask64_getLsbD
  lane16_zipSimdLanes lane16_zipSimdLanes_false lane16_mapSimdLanes
  lane32_zipSimdLanes lane32_mapSimdLanes lane16_foldl8
)

theorem some_writeVReg128_congr {pc : BitVec 64} {rb : MachineRegs} {rd : VReg}
    {u v : BitVec 128} (h : u = v) :
    (some (pc + 4#64, rb.writeVReg128 rd u) : Option (BitVec 64 × MachineRegs)) =
      some (pc + 4#64, rb.writeVReg128 rd v) := h ▸ rfl

private theorem zipSimdLanes_64_eq (vn vm : BitVec 128) (f : BitVec 128 → BitVec 128 → BitVec 128) :
    zipSimdLanes true 64 vn vm f =
      ((f (vn &&& 0xffffffffffffffff#128) (vm &&& 0xffffffffffffffff#128)) &&& 0xffffffffffffffff#128) |||
      (((f ((vn >>> 64) &&& 0xffffffffffffffff#128) ((vm >>> 64) &&& 0xffffffffffffffff#128)) &&&
        0xffffffffffffffff#128) <<< 64) := by
  have hr : zipSimdLanes true 64 vn vm f =
      (List.range 2).foldl (fun acc i =>
        acc ||| (((f ((vn >>> (i * 64)) &&& 0xffffffffffffffff#128)
                     ((vm >>> (i * 64)) &&& 0xffffffffffffffff#128)) &&&
          0xffffffffffffffff#128) <<< (i * 64))) 0#128 := by
    dsimp only [zipSimdLanes]
    simp only [Std.Legacy.Range.forIn_eq_forIn_range']
    rfl
  rw [hr, show List.range 2 = [0, 1] from rfl]
  simp [List.foldl]

private theorem mapSimdLanes_64_eq (vn : BitVec 128) (f : BitVec 128 → BitVec 128) :
    mapSimdLanes true 64 vn f =
      ((f (vn &&& 0xffffffffffffffff#128)) &&& 0xffffffffffffffff#128) |||
      (((f ((vn >>> 64) &&& 0xffffffffffffffff#128)) &&& 0xffffffffffffffff#128) <<< 64) := by
  have hr : mapSimdLanes true 64 vn f =
      (List.range 2).foldl (fun acc i =>
        acc ||| (((f ((vn >>> (i * 64)) &&& 0xffffffffffffffff#128)) &&&
          0xffffffffffffffff#128) <<< (i * 64))) 0#128 := by
    dsimp only [mapSimdLanes]
    simp only [Std.Legacy.Range.forIn_eq_forIn_range']
    rfl
  rw [hr, show List.range 2 = [0, 1] from rfl]
  simp [List.foldl]

/-! ## 1. Parametric Immediate-Shift, `SLI`, `SHRN`, and `USHLL` Bridges -/

theorem evalPure_simdSshr8h (pc : BitVec 64) (immh : BitVec 4) (immb : BitVec 3)
    (rn rd : VReg) (rb : MachineRegs) (sh : Nat)
    (hbnd : decide (16 ≤ (immh ++ immb).toNat ∧ (immh ++ immb).toNat < 32) = true)
    (hsh : 32 - (immh ++ immb).toNat = sh) :
    AtomSep.evalPureInstr? pc (.simdImmShift true false immh immb 0#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdSshr8h (rb.readVReg128 rn) sh)) := by
  have ⟨h16, h32⟩ := of_decide_eq_true hbnd
  rw [← hsh]
  exact evalSimdImmShiftPure?_sshr_8h pc immh immb rn rd rb h16 h32

theorem evalPure_simdUshr8h (pc : BitVec 64) (immh : BitVec 4) (immb : BitVec 3)
    (rn rd : VReg) (rb : MachineRegs) (sh : Nat)
    (hbnd : decide (16 ≤ (immh ++ immb).toNat ∧ (immh ++ immb).toNat < 32) = true)
    (hsh : 32 - (immh ++ immb).toNat = sh) :
    AtomSep.evalPureInstr? pc (.simdImmShift true true immh immb 0#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdUshr8h (rb.readVReg128 rn) sh)) := by
  have ⟨h16, h32⟩ := of_decide_eq_true hbnd
  have himmh : immh = 2#4 ∨ immh = 3#4 := by clear * - hbnd; revert immh immb hbnd; decide
  have hn64 : ¬ (64 ≤ (immh ++ immb).toNat) := by omega
  have hn32 : ¬ (32 ≤ (immh ++ immb).toNat) := by omega
  have hlhs : AtomSep.evalPureInstr? pc (.simdImmShift true true immh immb 0#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd
        (mapSimdLanes true 16 (rb.readVReg128 rn) fun lane => lane >>> sh)) := by
    rcases himmh with rfl | rfl <;> {
      dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdImmShiftPure?]
      simp only [hn64, hn32, h16, hsh, ↓reduceIte]
      simp (config := { decide := true }) only [↓reduceIte]
    }
  rw [hlhs]; refine some_writeVReg128_congr ?_; apply ext_lane16; intro i
  rw [lane16_mapSimdLanes, lane16_simdUshr8h]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight]
  simp [BitVec.zeroExtend, hk, show sh + k < 128 by omega]

theorem evalPure_simdUshr4s (pc : BitVec 64) (immh : BitVec 4) (immb : BitVec 3)
    (rn rd : VReg) (rb : MachineRegs) (sh : Nat)
    (hbnd : decide (32 ≤ (immh ++ immb).toNat ∧ (immh ++ immb).toNat < 64) = true)
    (hsh : 64 - (immh ++ immb).toNat = sh) :
    AtomSep.evalPureInstr? pc (.simdImmShift true true immh immb 0#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdUshr4s (rb.readVReg128 rn) sh)) := by
  have ⟨h32, h64⟩ := of_decide_eq_true hbnd
  have himmh : immh = 4#4 ∨ immh = 5#4 ∨ immh = 6#4 ∨ immh = 7#4 := by
    clear * - hbnd; revert immh immb hbnd; decide
  have hn64 : ¬ (64 ≤ (immh ++ immb).toNat) := by omega
  have hlhs : AtomSep.evalPureInstr? pc (.simdImmShift true true immh immb 0#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd
        (mapSimdLanes true 32 (rb.readVReg128 rn) fun lane => lane >>> sh)) := by
    rcases himmh with rfl | rfl | rfl | rfl <;> {
      dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdImmShiftPure?]
      simp only [hn64, h32, hsh, ↓reduceIte]
      simp (config := { decide := true }) only [↓reduceIte]
    }
  rw [hlhs]; refine some_writeVReg128_congr ?_; apply ext_lane32; intro i
  rw [lane32_mapSimdLanes, lane32_simdUshr4s]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight]
  simp [BitVec.zeroExtend, hk, show sh + k < 128 by omega]

theorem evalPure_simdShl4s (pc : BitVec 64) (immh : BitVec 4) (immb : BitVec 3)
    (rn rd : VReg) (rb : MachineRegs) (sh : Nat)
    (hbnd : decide (32 ≤ (immh ++ immb).toNat ∧ (immh ++ immb).toNat < 64) = true)
    (hsh : (immh ++ immb).toNat - 32 = sh) :
    AtomSep.evalPureInstr? pc (.simdImmShift true false immh immb 10#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdShl4s (rb.readVReg128 rn) sh)) := by
  have ⟨h32, h64⟩ := of_decide_eq_true hbnd
  have himmh : immh = 4#4 ∨ immh = 5#4 ∨ immh = 6#4 ∨ immh = 7#4 := by
    clear * - hbnd; revert immh immb hbnd; decide
  have hn64 : ¬ (64 ≤ (immh ++ immb).toNat) := by omega
  have hlhs : AtomSep.evalPureInstr? pc (.simdImmShift true false immh immb 10#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd
        (mapSimdLanes true 32 (rb.readVReg128 rn) fun lane => lane <<< sh)) := by
    rcases himmh with rfl | rfl | rfl | rfl <;> {
      dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdImmShiftPure?]
      simp only [hn64, h32, hsh, ↓reduceIte]
      simp (config := { decide := true }) only [↓reduceIte]
    }
  rw [hlhs]; refine some_writeVReg128_congr ?_; apply ext_lane32; intro i
  rw [lane32_mapSimdLanes, lane32_simdShl4s]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft]
  by_cases hks : k < sh
  · simp [hk, hks]
  · simp [BitVec.zeroExtend, hk, hks, show k < 128 by omega, show k - sh < 128 by omega]

theorem evalPure_simdShl2d (pc : BitVec 64) (immh : BitVec 4) (immb : BitVec 3)
    (rn rd : VReg) (rb : MachineRegs) (sh : Nat)
    (hbnd : decide (64 ≤ (immh ++ immb).toNat) = true)
    (hsh : (immh ++ immb).toNat - 64 = sh) :
    AtomSep.evalPureInstr? pc (.simdImmShift true false immh immb 10#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdShl2d (rb.readVReg128 rn) sh)) := by
  have h64 := of_decide_eq_true hbnd
  have himmh : immh = 8#4 ∨ immh = 9#4 ∨ immh = 10#4 ∨ immh = 11#4 ∨
      immh = 12#4 ∨ immh = 13#4 ∨ immh = 14#4 ∨ immh = 15#4 := by
    clear * - hbnd; revert immh immb hbnd; decide
  have hlhs : AtomSep.evalPureInstr? pc (.simdImmShift true false immh immb 10#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd
        (mapSimdLanes true 64 (rb.readVReg128 rn) fun lane => lane <<< sh)) := by
    rcases himmh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> {
      dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdImmShiftPure?]
      simp only [h64, hsh, ↓reduceIte]
      simp (config := { decide := true }) only [↓reduceIte]
    }
  rw [hlhs]; exact some_writeVReg128_congr (mapSimdLanes_shl_2d (rb.readVReg128 rn) sh)

theorem evalPure_simdUsra2d (pc : BitVec 64) (immh : BitVec 4) (immb : BitVec 3)
    (rn rd : VReg) (rb : MachineRegs) (sh : Nat)
    (hhi : immh.getLsbD 3 = true)
    (hsh : 128 - (immh ++ immb).toNat = sh) :
    AtomSep.evalPureInstr? pc (.simdImmShift true true immh immb 2#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdUsra2d (rb.readVReg128 rd) (rb.readVReg128 rn) sh)) := by
  rw [← hsh]
  exact evalSimdImmShiftPure?_usra_2d pc immh immb rn rd rb hhi

private theorem pow2_sub_one_getLsbD_32 {sh k : Nat} (hsh : sh < 32) (hk : k < 32) :
    ((1#32 <<< sh) - 1#32).getLsbD k = decide (k < sh) := by
  have hf : ∀ (s c : Fin 32), ((1#32 <<< s.val) - 1#32).getLsbD c.val = decide (c.val < s.val) := by
    decide
  exact hf ⟨sh, hsh⟩ ⟨k, hk⟩

private theorem pow2_sub_one_getLsbD_64 {sh k : Nat} (hsh : sh < 64) (hk : k < 64) :
    ((1#64 <<< sh) - 1#64).getLsbD k = decide (k < sh) := by
  have hf : ∀ (s c : Fin 64), ((1#64 <<< s.val) - 1#64).getLsbD c.val = decide (c.val < s.val) := by
    decide
  exact hf ⟨sh, hsh⟩ ⟨k, hk⟩

theorem evalPure_simdSli4s (pc : BitVec 64) (immh : BitVec 4) (immb : BitVec 3)
    (rn rd : VReg) (rb : MachineRegs) (sh : Nat)
    (hbnd : decide (32 ≤ (immh ++ immb).toNat ∧ (immh ++ immb).toNat < 64) = true)
    (hsh : (immh ++ immb).toNat - 32 = sh) :
    AtomSep.evalPureInstr? pc (.simdImmShift true true immh immb 10#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdSli4s (rb.readVReg128 rd) (rb.readVReg128 rn) sh)) := by
  have ⟨h32, h64⟩ := of_decide_eq_true hbnd
  have hsh32 : sh < 32 := by omega
  have himmh : immh = 4#4 ∨ immh = 5#4 ∨ immh = 6#4 ∨ immh = 7#4 := by
    clear * - hbnd; revert immh immb hbnd; decide
  have hn64 : ¬ (64 ≤ (immh ++ immb).toNat) := by omega
  have hlhs : AtomSep.evalPureInstr? pc (.simdImmShift true true immh immb 10#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd
        (zipSimdLanes true 32 (rb.readVReg128 rn) (rb.readVReg128 rd) fun a d =>
          let m := ((1#128 <<< 32 - 1#128) <<< sh) &&& (1#128 <<< 32 - 1#128)
          (d &&& ~~~m) ||| (((a <<< sh) &&& (1#128 <<< 32 - 1#128)) &&& m))) := by
    rcases himmh with rfl | rfl | rfl | rfl <;> {
      dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdImmShiftPure?]
      simp only [hn64, h32, hsh, ↓reduceIte]
      simp (config := { decide := true }) only [↓reduceIte]
    }
  rw [hlhs]; refine some_writeVReg128_congr ?_; apply ext_lane32; intro i
  rw [lane32_zipSimdLanes, lane32_simdSli4s, show (1#128 <<< 32 - 1#128) = 0xffffffff#128 from rfl]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.zeroExtend, mask32_getLsbD, pow2_sub_one_getLsbD_32 hsh32 hk,
    hk, show k < 128 by omega, decide_true, Bool.true_and]
  by_cases hks : k < sh
  · simp [hks]
  · simp [hks, show k - sh < 32 by omega, show k - sh < 128 by omega]

theorem evalPure_simdSli2d (pc : BitVec 64) (immh : BitVec 4) (immb : BitVec 3)
    (rn rd : VReg) (rb : MachineRegs) (sh : Nat)
    (hbnd : decide (64 ≤ (immh ++ immb).toNat) = true)
    (hsh : (immh ++ immb).toNat - 64 = sh) :
    AtomSep.evalPureInstr? pc (.simdImmShift true true immh immb 10#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdSli2d (rb.readVReg128 rd) (rb.readVReg128 rn) sh)) := by
  have h64 := of_decide_eq_true hbnd
  have hlt128 : (immh ++ immb).toNat < 128 := (immh ++ immb).isLt
  have hsh64 : sh < 64 := by omega
  have himmh : immh = 8#4 ∨ immh = 9#4 ∨ immh = 10#4 ∨ immh = 11#4 ∨
      immh = 12#4 ∨ immh = 13#4 ∨ immh = 14#4 ∨ immh = 15#4 := by
    clear * - hbnd; revert immh immb hbnd; decide
  have hlhs : AtomSep.evalPureInstr? pc (.simdImmShift true true immh immb 10#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd
        (zipSimdLanes true 64 (rb.readVReg128 rn) (rb.readVReg128 rd) fun a d =>
          let m := ((1#128 <<< 64 - 1#128) <<< sh) &&& (1#128 <<< 64 - 1#128)
          (d &&& ~~~m) ||| (((a <<< sh) &&& (1#128 <<< 64 - 1#128)) &&& m))) := by
    rcases himmh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> {
      dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdImmShiftPure?]
      simp only [h64, hsh, ↓reduceIte]
      simp (config := { decide := true }) only [↓reduceIte]
    }
  rw [hlhs]; refine some_writeVReg128_congr ?_
  rw [zipSimdLanes_64_eq, show (1#128 <<< 64 - 1#128) = 0xffffffffffffffff#128 from rfl]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [simdSli2d, pack2x64, lane64, BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', mask64_getLsbD, hk,
    decide_true, Bool.true_and]
  by_cases hk64 : k < 64
  · simp only [hk64, ↓reduceIte, decide_true, Bool.true_and, Bool.and_true,
      pow2_sub_one_getLsbD_64 hsh64 hk64]
    by_cases hks : k < sh
    · simp [hks]
    · simp [hks, show k - sh < 64 by omega, show k - sh < 128 by omega]
  · have hk64' : k - 64 < 64 := by omega
    simp only [hk64, ↓reduceIte, decide_false, hk64',
      decide_true, Bool.true_and, pow2_sub_one_getLsbD_64 hsh64 hk64']
    by_cases hks : k - 64 < sh
    · simp [hks, show k - 64 < 128 by omega]
    · simp [hks, show k - 64 < 128 by omega, show k - 64 - sh < 64 by omega,
        show 64 + (k - 64 - sh) = k - sh by omega]

theorem evalPure_simdShrn4h16 (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdImmShift false false 2#4 0#3 16#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdShrn4h16 (rb.readVReg128 rn))) :=
  evalSimdImmShiftPure?_shrn_4h_16 pc rn rd rb

theorem evalPure_simdUshll8h0 (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdImmShift false true 1#4 0#3 20#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdUshll8h0 (rb.readVReg128 rn))) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdImmShiftPure?]
  simp (config := { decide := true }) only [↓reduceIte]
  refine some_writeVReg128_congr ?_
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  set v := rb.readVReg128 rn
  change (List.range 8).foldl
      (fun acc j => acc ||| (((((v.truncate 64 >>> (j * 8)) &&& 0xff#64).zeroExtend 128) <<< 0) <<< (j * 16)))
      0#128 = simdUshll8h0 v
  have hf :
      (List.range 8).foldl
        (fun acc j => acc ||| (((((v.truncate 64 >>> (j * 8)) &&& 0xff#64).zeroExtend 128) <<< 0) <<< (j * 16)))
        0#128 =
      (List.range 8).foldl
        (fun acc j => acc ||| (((((v.truncate 64 >>> (j * 8)) &&& 0xff#64).zeroExtend 128) &&& 0xffff#128) <<< (j * 16)))
        0#128 := by
    congr 1; funext acc j; congr 1; congr 1
    have hm8 : ∀ b : Nat, (0xff#64).getLsbD b = decide (b < 8) := by
      intro b; by_cases hb64 : b < 64
      · revert b hb64; decide
      · simp [BitVec.getLsbD_of_ge 0xff#64 b (by omega), show ¬ (b < 8) by omega]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [BitVec.shiftLeft_zero, BitVec.getLsbD_and, mask16_getLsbD, BitVec.zeroExtend,
        BitVec.getLsbD_setWidth, BitVec.getLsbD_and, hm8]
    by_cases hk8 : k < 8
    · simp [hk, hk8, show k < 16 by omega, show k < 64 by omega]
    · simp [hk, hk8]
  rw [hf]; apply ext_lane16; intro i
  rw [lane16_foldl8, lane16_simdUshll8h0]
  have hm8 : ∀ b : Nat, (0xff#64).getLsbD b = decide (b < 8) := by
    intro b; by_cases hb64 : b < 64
    · revert b hb64; decide
    · simp [BitVec.getLsbD_of_ge 0xff#64 b (by omega), show ¬ (b < 8) by omega]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_setWidth, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_and,
      BitVec.getLsbD_ushiftRight, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, hm8,
      BitVec.getLsbD_setWidth, lane8, BitVec.getLsbD_extractLsb']
  by_cases hk8 : k < 8
  · simp [hk, hk8, show k < 128 by omega,
      show i.val * 8 + k < 64 by omega, Nat.mul_comm]
  · simp [hk, hk8]

/-! ## 2. Variable Shifts (`USHL.8H`, `USHL.4H`, `SSHL.8H`) -/

private theorem zext128_truncate8_16 (x : BitVec 16) :
    (x.zeroExtend 128).truncate 8 = x.truncate 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp [BitVec.truncate_eq_setWidth, BitVec.zeroExtend, hk, show k < 16 by omega]

private theorem ushl_lane16_body (x m : BitVec 16) :
    (let shInt := (((m.zeroExtend 128).truncate 8).toInt);
      if shInt ≥ 0 then
        if shInt.toNat ≥ 16 then 0#128 else ((x.zeroExtend 128) <<< shInt.toNat) &&& (1#128 <<< 16 - 1#128)
      else
        if (-shInt).toNat ≥ 16 then 0#128 else (x.zeroExtend 128) >>> (-shInt).toNat).setWidth 16 =
      simdUshlElem16 x m := by
  dsimp only [simdUshlElem16]; rw [zext128_truncate8_16]
  set s := (m.truncate 8).toInt
  by_cases hs : s ≥ 0
  · simp only [hs, ↓reduceIte]
    by_cases ha : s.toNat ≥ 16
    · simp only [ha, ↓reduceIte]
      apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [hk]; omega
    · simp only [ha, ↓reduceIte]
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      rw [show ((1#128 <<< 16) - 1#128) = 0xffff#128 from rfl,
          BitVec.getLsbD_setWidth, BitVec.getLsbD_and, mask16_getLsbD,
          BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft]
      by_cases hks : k < s.toNat
      · simp [hk, hks]
      · simp [BitVec.zeroExtend, hk, hks, show k < 128 by omega,
          show k - s.toNat < 16 by omega, show k - s.toNat < 128 by omega]
  · simp only [hs, ↓reduceIte]
    by_cases ha : (-s).toNat ≥ 16
    · simp only [ha, ↓reduceIte]
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      simp [hk, BitVec.getLsbD_of_ge x ((-s).toNat + k) (by omega)]
    · simp only [ha, ↓reduceIte]
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight]
      simp [BitVec.zeroExtend, hk, show (-s).toNat + k < 128 by omega]

theorem evalPure_simdUshl8h (pc : BitVec 64) (rm rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdThreeSame true true 1#2 rm 8#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdUshl8h (rb.readVReg128 rn) (rb.readVReg128 rm))) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdThreeSamePure?]
  simp (config := { decide := true }) only [↓reduceIte]
  refine some_writeVReg128_congr ?_; apply ext_lane16; intro i
  rw [show (8 <<< (1#2 : BitVec 2).toNat) = 16 from rfl, lane16_zipSimdLanes]
  simp only [Bool.true_or, ↓reduceIte, simdUshl8h, lane16_pack8x16]
  exact ushl_lane16_body _ _

theorem evalPure_simdUshl4h (pc : BitVec 64) (rm rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdThreeSame false true 1#2 rm 8#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdUshl4h (rb.readVReg128 rn) (rb.readVReg128 rm))) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdThreeSamePure?]
  simp (config := { decide := true }) only [↓reduceIte]
  refine some_writeVReg128_congr ?_; apply ext_lane16; intro i
  rw [show (8 <<< (1#2 : BitVec 2).toNat) = 16 from rfl, lane16_zipSimdLanes_false, lane16_simdUshl4h]
  by_cases hi4 : i.val < 4
  · simp only [hi4, Bool.true_or, ↓reduceIte]
    exact ushl_lane16_body _ _
  · simp [hi4]

theorem evalPure_simdSshl8h (pc : BitVec 64) (rm rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdThreeSame true false 1#2 rm 8#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdSshl8h (rb.readVReg128 rn) (rb.readVReg128 rm))) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdThreeSamePure?]
  simp (config := { decide := true }) only [↓reduceIte]
  refine some_writeVReg128_congr ?_; apply ext_lane16; intro i
  rw [show (8 <<< (1#2 : BitVec 2).toNat) = 16 from rfl, lane16_zipSimdLanes]
  simp only [simdSshl8h, lane16_pack8x16, simdSshlElem16]
  rw [zext128_truncate8_16]
  set x := lane16 (rb.readVReg128 rn) i
  set s := ((lane16 (rb.readVReg128 rm) i).truncate 8).toInt
  have hmsb : (x.zeroExtend 128).getLsbD 15 = x.msb := by
    simp [BitVec.msb_eq_getLsbD_last, BitVec.zeroExtend]
  by_cases hs : s ≥ 0
  · simp only [hs, ↓reduceIte]
    by_cases ha : s.toNat ≥ 16
    · simp only [ha, ↓reduceIte]
      apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [hk]; omega
    · simp only [ha, ↓reduceIte]
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      rw [show ((1#128 <<< 16) - 1#128) = 0xffff#128 from rfl,
          BitVec.getLsbD_setWidth, BitVec.getLsbD_and, mask16_getLsbD,
          BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft]
      by_cases hks : k < s.toNat
      · simp [hk, hks]
      · simp [BitVec.zeroExtend, hk, hks, show k < 128 by omega,
          show k - s.toNat < 16 by omega, show k - s.toNat < 128 by omega]
  · simp only [hs, ↓reduceIte, Bool.false_or, hmsb]
    set a := (-s).toNat
    cases hsign : x.msb
    · simp only [Bool.not_false, ↓reduceIte]
      by_cases ha : a ≥ 16
      · simp only [ha, ↓reduceIte]
        apply BitVec.eq_of_getLsbD_eq; intro k hk
        rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_sshiftRight]
        simp [hk, hsign, show ¬ (a + k < 16) by omega]
      · simp only [ha, ↓reduceIte]
        apply BitVec.eq_of_getLsbD_eq; intro k hk
        rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_sshiftRight]
        by_cases hak : a + k < 16
        · simp [BitVec.zeroExtend, hk, hak, show ¬ (16 ≤ k) by omega, show a + k < 128 by omega]
        · simp [BitVec.zeroExtend, hk, hsign, hak, BitVec.getLsbD_of_ge x (a + k) (by omega),
            show ¬ (16 ≤ k) by omega, show a + k < 128 by omega]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases ha : a ≥ 16
      · simp only [ha, ↓reduceIte]
        apply BitVec.eq_of_getLsbD_eq; intro k hk
        rw [show ((1#128 <<< 16) - 1#128) = 0xffff#128 from rfl,
            BitVec.getLsbD_setWidth, mask16_getLsbD, BitVec.getLsbD_sshiftRight]
        simp [hk, hsign, show ¬ (16 ≤ k) by omega, show ¬ (a + k < 16) by omega]
      · simp only [ha, ↓reduceIte]
        apply BitVec.eq_of_getLsbD_eq; intro k hk
        rw [show ((1#128 <<< 16) - 1#128) = 0xffff#128 from rfl,
            BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_or,
            BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_sshiftRight,
            mask16_getLsbD]
        by_cases hak : a + k < 16
        · simp [BitVec.zeroExtend, hk, hak, show ¬ (16 ≤ k) by omega, show k < 128 by omega,
            show a + k < 128 by omega, show k < 16 - a by omega]
        · simp [BitVec.zeroExtend, hk, hsign, hak, show ¬ (16 ≤ k) by omega, show k < 128 by omega,
            show a + k < 128 by omega, show ¬ (k < 16 - a) by omega, show k - (16 - a) < 16 by omega]

/-! ## 3. Comparisons (`CMEQ`, `CMLT`, `CMHS`) & Unary Ops (`REV64`, `FNEG`, `XTN`) -/

theorem evalPure_simdCmeqZero8h (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdTwoRegMisc true false 1#2 9#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdCmeqZero8h (rb.readVReg128 rn))) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdTwoRegMiscPure?]
  simp (config := { decide := true }) only [↓reduceIte]
  refine some_writeVReg128_congr ?_; apply ext_lane16; intro i
  rw [show (8 <<< (1#2 : BitVec 2).toNat) = 16 from rfl, lane16_mapSimdLanes, lane16_simdCmeqZero8h]
  have hz : ((lane16 (rb.readVReg128 rn) i).zeroExtend 128 == 0#128) =
      (lane16 (rb.readVReg128 rn) i == 0#16) := by
    cases h : (lane16 (rb.readVReg128 rn) i == 0#16)
    · simp only [beq_eq_false_iff_ne] at h ⊢
      intro hc; apply h; simpa using congrArg (BitVec.truncate 16) hc
    · simp only [beq_iff_eq] at h ⊢; simp [h]
  rw [hz]; cases (lane16 (rb.readVReg128 rn) i == 0#16) <;> rfl

theorem evalPure_simdCmltZero8h (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdTwoRegMisc true false 1#2 10#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdCmltZero8h (rb.readVReg128 rn))) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdTwoRegMiscPure?]
  simp (config := { decide := true }) only [↓reduceIte]
  refine some_writeVReg128_congr ?_; apply ext_lane16; intro i
  rw [show (8 <<< (1#2 : BitVec 2).toNat) = 16 from rfl, lane16_mapSimdLanes, lane16_simdCmltZero8h]
  set x := lane16 (rb.readVReg128 rn) i
  have hmsb : (x.zeroExtend 128).getLsbD 15 = decide (x.toInt < 0) := by
    have h1 : (x.zeroExtend 128).getLsbD 15 = x.msb := by
      simp [BitVec.msb_eq_getLsbD_last, BitVec.zeroExtend]
    rw [h1, BitVec.msb_eq_toInt]
  by_cases hlt : x.toInt < 0
  · have hm : (x.zeroExtend 128).getLsbD 15 = true := by simpa [hlt] using hmsb
    rw [hm]; simp [hlt]
  · have hm : (x.zeroExtend 128).getLsbD 15 = false := by simpa [hlt] using hmsb
    rw [hm]; simp [hlt]

theorem evalPure_simdCmhs8h (pc : BitVec 64) (rm rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdThreeSame true true 1#2 rm 7#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdCmhs8h (rb.readVReg128 rn) (rb.readVReg128 rm))) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdThreeSamePure?]
  simp (config := { decide := true }) only [↓reduceIte]
  refine some_writeVReg128_congr ?_; apply ext_lane16; intro i
  rw [show (8 <<< (1#2 : BitVec 2).toNat) = 16 from rfl, lane16_zipSimdLanes, lane16_simdCmhs8h]
  set a := lane16 (rb.readVReg128 rn) i
  set b := lane16 (rb.readVReg128 rm) i
  have ha : (a.zeroExtend 128).toNat = a.toNat := by
    rw [BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := a.isLt; omega)]
  have hb : (b.zeroExtend 128).toNat = b.toNat := by
    rw [BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := b.isLt; omega)]
  have hule : BitVec.ule (b.zeroExtend 128) (a.zeroExtend 128) = decide (b.toNat ≤ a.toNat) := by
    simp [BitVec.ule, ha, hb]
  rw [hule]; by_cases hle : b.toNat ≤ a.toNat <;> simp [hle]

theorem evalPure_simdRev64_4s (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdTwoRegMisc true false 2#2 0#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdRev64_4s (rb.readVReg128 rn))) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdTwoRegMiscPure?]
  simp (config := { decide := true }) only [↓reduceIte]
  refine some_writeVReg128_congr ?_
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  set v := rb.readVReg128 rn
  change (((List.range 2).foldl
      (fun acc i => acc ||| (((v.extractLsb' 64 64 >>> (i * 32)) &&& 0xffffffff#64) <<< ((1 - i) * 32)))
      0#64) ++
    ((List.range 2).foldl
      (fun acc i => acc ||| (((v.truncate 64 >>> (i * 32)) &&& 0xffffffff#64) <<< ((1 - i) * 32)))
      0#64)) = simdRev64_4s v
  rw [show List.range 2 = [0, 1] from rfl]
  dsimp only [List.foldl]
  apply ext_lane32; intro i
  rw [lane32_simdRev64_4s]
  rcases i with ⟨_ | _ | _ | _ | n, hi⟩
  · apply BitVec.eq_of_getLsbD_eq; intro k hk
    unfold lane32; repeat rw [BitVec.getLsbD_extractLsb']
    rw [BitVec.getLsbD_append]
    simp [BitVec.truncate_eq_setWidth, hk, show k < 64 by omega, show 32 + k < 64 by omega]
  · apply BitVec.eq_of_getLsbD_eq; intro k hk
    unfold lane32; repeat rw [BitVec.getLsbD_extractLsb']
    rw [BitVec.getLsbD_append]
    simp [BitVec.truncate_eq_setWidth, hk,
      show 32 * 1 + k < 64 by omega, show ¬ (32 * 1 + k < 32) by omega]
  · apply BitVec.eq_of_getLsbD_eq; intro k hk
    unfold lane32; repeat rw [BitVec.getLsbD_extractLsb']
    rw [BitVec.getLsbD_append]
    simp [hk, show ¬ (32 * 2 + k < 64) by omega,
      show 32 * 2 + k - 64 = k by omega, show k < 64 by omega, show 32 + k < 64 by omega]
    congr 1; omega
  · apply BitVec.eq_of_getLsbD_eq; intro k hk
    unfold lane32; repeat rw [BitVec.getLsbD_extractLsb']
    rw [BitVec.getLsbD_append]
    simp [hk, show ¬ (32 * 3 + k < 64) by omega,
      show 32 * 3 + k - 64 = 32 + k by omega, show 32 + k < 64 by omega,
      show ¬ (32 + k < 32) by omega]
  · omega

theorem evalPure_simdFneg2d (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdTwoRegMisc true true 3#2 15#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdFneg2d (rb.readVReg128 rn))) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdTwoRegMiscPure?,
    Arm64.evalSimdTwoRegMiscExt, Arm64.evalSimdTwoRegMiscExtSatFlags]
  simp (config := { decide := true }) only [↓reduceIte]
  dsimp only [AtomSep.liftSimdSatResult?]
  refine some_writeVReg128_congr ?_
  rw [show (8 <<< (3#2 : BitVec 2).toNat) = 64 from rfl, mapSimdLanes_64_eq]
  have hs64 : ∀ b : Nat, b < 64 → (0x8000000000000000#64).getLsbD b = decide (b = 63) := by
    intro b hb; revert b hb; decide
  have hone128 : ∀ b : Nat, (1#128).getLsbD b = decide (b = 0) := by
    intro b; by_cases hb : b < 128
    · revert b hb; decide
    · simp [BitVec.getLsbD_of_ge 1#128 b (by omega), show b ≠ 0 by omega]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [simdFneg2d, pack2x64, lane64, BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', mask64_getLsbD, hone128,
    show (1#128 <<< (64 - 1)) = (1#128 <<< 63) from rfl, hk, decide_true, Bool.true_and]
  by_cases hk64 : k < 64
  · simp only [hk64, ↓reduceIte, decide_true, Bool.true_and, Bool.and_true, hs64 k hk64]
    by_cases hk63 : k < 63 <;> simp [hk63, show (k = 63) ↔ (¬ k < 63 ∧ k - 63 = 0) by omega]
  · have hk64' : k - 64 < 64 := by omega
    have hk128' : k - 64 < 128 := by omega
    have hadd : 64 + (k - 64) = k := by omega
    have hmul1 : 64 * (1 : Fin 2).val + (k - 64) = k := by omega
    simp only [hk64, ↓reduceIte, decide_false, Bool.and_false, Bool.false_or,
      Bool.not_false, hk64', hk128', decide_true, Bool.true_and, hadd, hmul1, hs64 (k - 64) hk64']
    by_cases hk63 : k - 64 < 63 <;>
      simp [hk63, show (k - 64 = 63) ↔ (¬ (k - 64 < 63) ∧ k - 64 - 63 = 0) by omega]

theorem evalPure_simdXtn4h (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdTwoRegMisc false false 1#2 18#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdXtn4h (rb.readVReg128 rn))) :=
  evalSimdTwoRegMiscPure?_xtn_4h pc rn rd rb

end LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdShifts
