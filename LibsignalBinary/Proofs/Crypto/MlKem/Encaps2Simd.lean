/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval

/-!
# Extended AdvSIMD Evaluator Bridges (`LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Simd`)

Completes closed-form `Carbon.evalPureInstr?` bridges (shifts, immediates, `CMEQ`/`CMLT #0`,
`REV64`, `ADDV`, `EXT`, `TBL`, permutes, widening `SMULL`/`SMLAL`, `DUP`, `INS`, `FMOV`) for
`mlkem768::incremental::encapsulate2` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Simd

open Arm64
open Carbon (MachineRegs)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  lane8 lane16 lane32 lane64 pack16x8 pack8x16 pack2x64 dup8x16
  lane16_pack8x16 lane32_pack4x32 lane16_dup8x16 ext_lane16 ext_lane32 fin8_cases fin4_cases
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdSshr8h simdSshl8h simdUshl8h simdSshlElem16 simdUshlElem16
  simdCmeqZero8h simdCmltZero8h simdTbl16b simdExt16b
  simdTrn1_8h simdTrn2_8h simdTrn1_4s simdTrn2_4s simdSmull4s simdSmlal4s
  lane16_not lane16_simdCmeqZero8h lane16_simdCmltZero8h
  lane16_simdTrn1_8h lane16_simdTrn2_8h lane32_simdTrn1_4s lane32_simdTrn2_4s
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common (simdAddv4h)
open LibsignalBinary.Proofs.Crypto.MlKem.SimdEval (
  getElem_0xffff_128 getLsbD_0xffffffffffffffff_128 evalSimdImmShiftPure?_sshr_8h
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2SimdBase (
  simdShl4s simdUshr4s simdRev64_4s simdUzp1_4s simdZip1_2d simdZip2_2d dup4x32 simdIns16
  lane32_simdShl4s lane32_simdUshr4s lane32_simdRev64_4s lane32_simdUzp1_4s
  lane64_simdZip1_2d lane64_simdZip2_2d lane32_dup4x32 lane16_simdIns16
  pure_lane8_eq pure_lane16_eq pure_lane32_eq pure_lane64_eq
  mask16_getLsbD mask32_getLsbD lane32_foldl4 shr_and16_eq_zext shr_and32_eq_zext
  lane16_zipSimdLanes lane16_mapSimdLanes lane32_mapSimdLanes simdLaneSInt16_zext
)

private theorem some_writeVReg128_congr {pc : BitVec 64} {rb : MachineRegs} {rd : VReg}
    {u v : BitVec 128} (h : u = v) :
    (some (pc + 4#64, rb.writeVReg128 rd u) : Option (BitVec 64 × MachineRegs)) =
      some (pc + 4#64, rb.writeVReg128 rd v) := h ▸ rfl

private theorem zext128_truncate8_16 (x : BitVec 16) :
    (x.zeroExtend 128).truncate 8 = x.truncate 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp [BitVec.truncate_eq_setWidth, BitVec.zeroExtend, hk, show k < 16 by omega]

theorem evalPure_simdUshl8h (pc : BitVec 64) (rm rn rd : VReg) (rb : MachineRegs) :
    Carbon.evalPureInstr? pc (.simdThreeSame true true 1#2 rm 8#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdUshl8h (rb.readVReg128 rn) (rb.readVReg128 rm))) := by
  dsimp only [Carbon.evalPureInstr?, Carbon.evalSimdThreeSamePure?]
  simp (config := { decide := true }) only [↓reduceIte]
  refine some_writeVReg128_congr ?_; apply ext_lane16; intro i
  have h16 : (8 <<< (1#2 : BitVec 2).toNat) = 16 := rfl
  rw [h16, lane16_zipSimdLanes]; simp only [simdUshl8h, lane16_pack8x16, simdUshlElem16]
  rw [zext128_truncate8_16]
  set x := lane16 (rb.readVReg128 rn) i
  set s := ((lane16 (rb.readVReg128 rm) i).truncate 8).toInt
  by_cases hs : s ≥ 0
  · simp only [hs, ↓reduceIte]
    by_cases ha : s.toNat ≥ 16
    · simp only [ha, ↓reduceIte]
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      simp [hk]; omega
    · simp only [ha, ↓reduceIte]
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      rw [show ((1#128 <<< 16) - 1#128) = 0xffff#128 from rfl]
      rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, mask16_getLsbD,
          BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft]
      by_cases hks : k < s.toNat
      · simp [hk, hks]
      · simp [BitVec.zeroExtend, hk, hks, show k < 128 by omega,
          show k - s.toNat < 16 by omega, show k - s.toNat < 128 by omega]
  · simp only [hs, ↓reduceIte, Bool.true_or]
    by_cases ha : (-s).toNat ≥ 16
    · simp only [ha, ↓reduceIte]
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      simp [hk, BitVec.getLsbD_of_ge x ((-s).toNat + k) (by omega)]
    · simp only [ha, ↓reduceIte]
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight]
      simp [BitVec.zeroExtend, hk, show (-s).toNat + k < 128 by omega]

theorem evalPure_simdSshl8h (pc : BitVec 64) (rm rn rd : VReg) (rb : MachineRegs) :
    Carbon.evalPureInstr? pc (.simdThreeSame true false 1#2 rm 8#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdSshl8h (rb.readVReg128 rn) (rb.readVReg128 rm))) := by
  dsimp only [Carbon.evalPureInstr?, Carbon.evalSimdThreeSamePure?]
  simp (config := { decide := true }) only [↓reduceIte]
  refine some_writeVReg128_congr ?_; apply ext_lane16; intro i
  have h16 : (8 <<< (1#2 : BitVec 2).toNat) = 16 := rfl
  rw [h16, lane16_zipSimdLanes]; simp only [simdSshl8h, lane16_pack8x16, simdSshlElem16]
  rw [zext128_truncate8_16]
  set x := lane16 (rb.readVReg128 rn) i
  set s := ((lane16 (rb.readVReg128 rm) i).truncate 8).toInt
  have hmsb : (x.zeroExtend 128).getLsbD 15 = x.msb := by
    simp [BitVec.msb_eq_getLsbD_last, BitVec.zeroExtend]
  by_cases hs : s ≥ 0
  · simp only [hs, ↓reduceIte]
    by_cases ha : s.toNat ≥ 16
    · simp only [ha, ↓reduceIte]
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      simp [hk]; omega
    · simp only [ha, ↓reduceIte]
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      rw [show ((1#128 <<< 16) - 1#128) = 0xffff#128 from rfl]
      rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, mask16_getLsbD,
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
        · simp [BitVec.zeroExtend, hk, hak,
            show ¬ (16 ≤ k) by omega, show a + k < 128 by omega]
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
        · simp [BitVec.zeroExtend, hk, hak,
            show ¬ (16 ≤ k) by omega, show k < 128 by omega,
            show a + k < 128 by omega, show k < 16 - a by omega]
        · simp [BitVec.zeroExtend, hk, hsign, hak,
            show ¬ (16 ≤ k) by omega, show k < 128 by omega,
            show a + k < 128 by omega, show ¬ (k < 16 - a) by omega,
            show k - (16 - a) < 16 by omega]

theorem evalPure_simdSshr8h_1 (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    Carbon.evalPureInstr? pc (.simdImmShift true false 3#4 7#3 0#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdSshr8h (rb.readVReg128 rn) 1)) :=
  evalSimdImmShiftPure?_sshr_8h pc 3#4 7#3 rn rd rb (by decide) (by decide)

theorem evalPure_simdSshr8h_11 (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    Carbon.evalPureInstr? pc (.simdImmShift true false 2#4 5#3 0#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdSshr8h (rb.readVReg128 rn) 11)) :=
  evalSimdImmShiftPure?_sshr_8h pc 2#4 5#3 rn rd rb (by decide) (by decide)

theorem evalPure_simdShl4s_4 (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    Carbon.evalPureInstr? pc (.simdImmShift true false 4#4 4#3 10#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdShl4s (rb.readVReg128 rn) 4)) := by
  dsimp only [Carbon.evalPureInstr?, Carbon.evalSimdImmShiftPure?]
  simp (config := { decide := true }) only [↓reduceIte]
  refine some_writeVReg128_congr ?_; apply ext_lane32; intro i
  change lane32 (mapSimdLanes true 32 (rb.readVReg128 rn) (fun lane => lane <<< 4)) i = _
  rw [lane32_mapSimdLanes, lane32_simdShl4s]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft]
  by_cases hk4 : k < 4
  · simp [hk, hk4]
  · simp [BitVec.zeroExtend, hk, hk4, show k < 128 by omega, show k - 4 < 128 by omega]

theorem evalPure_simdUshr4s_4 (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    Carbon.evalPureInstr? pc (.simdImmShift true true 7#4 4#3 0#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdUshr4s (rb.readVReg128 rn) 4)) := by
  dsimp only [Carbon.evalPureInstr?, Carbon.evalSimdImmShiftPure?]
  simp (config := { decide := true }) only [↓reduceIte]
  refine some_writeVReg128_congr ?_; apply ext_lane32; intro i
  change lane32 (mapSimdLanes true 32 (rb.readVReg128 rn) (fun lane => lane >>> 4)) i = _
  rw [lane32_mapSimdLanes, lane32_simdUshr4s]
  apply BitVec.eq_of_getElem_eq; intro k hk
  simp [BitVec.zeroExtend, show 4 + k < 128 by omega]

theorem evalPure_simdUshr4s_12 (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    Carbon.evalPureInstr? pc (.simdImmShift true true 6#4 4#3 0#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdUshr4s (rb.readVReg128 rn) 12)) := by
  dsimp only [Carbon.evalPureInstr?, Carbon.evalSimdImmShiftPure?]
  simp (config := { decide := true }) only [↓reduceIte]
  refine some_writeVReg128_congr ?_; apply ext_lane32; intro i
  change lane32 (mapSimdLanes true 32 (rb.readVReg128 rn) (fun lane => lane >>> 12)) i = _
  rw [lane32_mapSimdLanes, lane32_simdUshr4s]
  apply BitVec.eq_of_getElem_eq; intro k hk
  simp [BitVec.zeroExtend, show 12 + k < 128 by omega]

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

theorem evalPure_movi2d_zero (pc : BitVec 64) (rd : VReg) (rb : MachineRegs) :
    Carbon.evalPureInstr? pc (.simdImmShift true true 0#4 0#3 28#5 0#5 rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd 0#128) := rfl

private theorem pack8_eq_dup64 (h16 : BitVec 16) :
    (h16 ++ h16 ++ h16 ++ h16) ++ (h16 ++ h16 ++ h16 ++ h16) = dup8x16 h16 := by
  apply ext_lane16; intro i; rw [lane16_dup8x16]
  induction i using fin8_cases <;> (
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    unfold lane16; rw [BitVec.getLsbD_extractLsb']
    simp only [hk, decide_true, Bool.true_and]
    repeat (rw [BitVec.getLsbD_append]; split <;> try omega)
    exact congrArg h16.getLsbD (by omega)
  )

private theorem not_dup64_eq_dup8_not (h16 : BitVec 16) :
    (~~~(h16 ++ h16 ++ h16 ++ h16)) ++ (~~~(h16 ++ h16 ++ h16 ++ h16)) = dup8x16 (~~~h16) := by
  have hnot : ∀ u : BitVec 64, (~~~u) ++ (~~~u) = ~~~(u ++ u) := by
    intro u; apply BitVec.eq_of_getLsbD_eq; intro k hk
    conv_lhs => rw [BitVec.getLsbD_append]
    conv_rhs => rw [BitVec.getLsbD_not, BitVec.getLsbD_append]
    by_cases hk64 : k < 64
    · simp [hk, hk64]
    · simp [hk, hk64, show k - 64 < 64 by omega]
  rw [hnot, pack8_eq_dup64]
  apply ext_lane16; intro i; simp [lane16_not]

theorem evalPure_movi8h_16 (pc : BitVec 64) (op : Bool) (immb : BitVec 3)
    (rn rd : VReg) (rb : MachineRegs) (c16 : BitVec 16)
    (hc : (if op then ~~~((immb ++ rn : BitVec 8).zeroExtend 16)
           else (immb ++ rn : BitVec 8).zeroExtend 16) = c16) :
    Carbon.evalPureInstr? pc (.simdImmShift true op 0#4 immb 16#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (dup8x16 c16)) := by
  subst hc; cases op
  · dsimp only [Carbon.evalPureInstr?, Carbon.evalSimdImmShiftPure?]
    simp (config := { decide := true }) only [↓reduceIte]
    refine some_writeVReg128_congr ?_
    rw [show ((BitVec.extractLsb' 1 1 (BitVec.extractLsb' 1 4 16#5)).toNat * 8) = 0 from rfl,
        BitVec.shiftLeft_zero]
    exact pack8_eq_dup64 _
  · dsimp only [Carbon.evalPureInstr?, Carbon.evalSimdImmShiftPure?]
    simp (config := { decide := true }) only [↓reduceIte]
    refine some_writeVReg128_congr ?_
    dsimp only [Arm64.evalSimdModImmExt, Arm64.advSimdExpandImm]
    rw [show BitVec.extractLsb' 1 3 (BitVec.extractLsb' 1 4 16#5) = 4#3 from rfl]
    simp only [↓reduceIte]
    exact not_dup64_eq_dup8_not _

theorem evalPure_movi8h_20 (pc : BitVec 64) (op : Bool) (immb : BitVec 3)
    (rn rd : VReg) (rb : MachineRegs) (c16 : BitVec 16)
    (hc : (if op then ~~~(((immb ++ rn : BitVec 8).zeroExtend 16) <<< 8)
           else ((immb ++ rn : BitVec 8).zeroExtend 16) <<< 8) = c16) :
    Carbon.evalPureInstr? pc (.simdImmShift true op 0#4 immb 20#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (dup8x16 c16)) := by
  subst hc; cases op
  · dsimp only [Carbon.evalPureInstr?, Carbon.evalSimdImmShiftPure?]
    simp (config := { decide := true }) only [↓reduceIte]
    refine some_writeVReg128_congr ?_
    rw [show ((BitVec.extractLsb' 1 1 (BitVec.extractLsb' 1 4 20#5)).toNat * 8) = 8 from rfl]
    exact pack8_eq_dup64 _
  · dsimp only [Carbon.evalPureInstr?, Carbon.evalSimdImmShiftPure?]
    simp (config := { decide := true }) only [↓reduceIte]
    refine some_writeVReg128_congr ?_
    dsimp only [Arm64.evalSimdModImmExt, Arm64.advSimdExpandImm]
    rw [show BitVec.extractLsb' 1 3 (BitVec.extractLsb' 1 4 20#5) = 5#3 from rfl]
    simp only [↓reduceIte]
    exact not_dup64_eq_dup8_not _

theorem evalPure_mvni4s_msl16_3 (pc : BitVec 64) (rd : VReg) (rb : MachineRegs) :
    Carbon.evalPureInstr? pc (.simdImmShift true true 0#4 0#3 26#5 3#5 rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (dup4x32 0xfffc0000#32)) := rfl

theorem evalPure_bic8h_0xf0_lsl8 (pc : BitVec 64) (rd : VReg) (rb : MachineRegs) :
    Carbon.evalPureInstr? pc (.simdImmShift true true 0#4 7#3 22#5 16#5 rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (rb.readVReg128 rd &&& dup8x16 0x0fff#16)) := rfl

theorem evalPure_bic4s_0xf (pc : BitVec 64) (rd : VReg) (rb : MachineRegs) :
    Carbon.evalPureInstr? pc (.simdImmShift true true 0#4 0#3 2#5 15#5 rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (rb.readVReg128 rd &&& dup4x32 0xfffffff0#32)) := rfl

theorem evalPure_simdCmeqZero8h (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    Carbon.evalPureInstr? pc (.simdTwoRegMisc true false 1#2 9#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdCmeqZero8h (rb.readVReg128 rn))) := by
  dsimp only [Carbon.evalPureInstr?, Carbon.evalSimdTwoRegMiscPure?]
  simp (config := { decide := true }) only [↓reduceIte]
  refine some_writeVReg128_congr ?_; apply ext_lane16; intro i
  have h16 : (8 <<< (1#2 : BitVec 2).toNat) = 16 := rfl
  rw [h16, lane16_mapSimdLanes, lane16_simdCmeqZero8h]
  have hz : ((lane16 (rb.readVReg128 rn) i).zeroExtend 128 == 0#128) =
      (lane16 (rb.readVReg128 rn) i == 0#16) := by
    cases h : (lane16 (rb.readVReg128 rn) i == 0#16)
    · simp only [beq_eq_false_iff_ne] at h ⊢
      intro hc; apply h
      have := congrArg (BitVec.truncate 16) hc
      simpa using this
    · simp only [beq_iff_eq] at h ⊢; simp [h]
  rw [hz]; cases (lane16 (rb.readVReg128 rn) i == 0#16) <;> rfl

theorem evalPure_simdCmltZero8h (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    Carbon.evalPureInstr? pc (.simdTwoRegMisc true false 1#2 10#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdCmltZero8h (rb.readVReg128 rn))) := by
  dsimp only [Carbon.evalPureInstr?, Carbon.evalSimdTwoRegMiscPure?]
  simp (config := { decide := true }) only [↓reduceIte]
  refine some_writeVReg128_congr ?_; apply ext_lane16; intro i
  have h16 : (8 <<< (1#2 : BitVec 2).toNat) = 16 := rfl
  rw [h16, lane16_mapSimdLanes, lane16_simdCmltZero8h]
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

theorem evalPure_simdRev64_4s (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    Carbon.evalPureInstr? pc (.simdTwoRegMisc true false 2#2 0#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdRev64_4s (rb.readVReg128 rn))) := by
  dsimp only [Carbon.evalPureInstr?, Carbon.evalSimdTwoRegMiscPure?]
  simp (config := { decide := true }) only [↓reduceIte]
  refine some_writeVReg128_congr ?_; apply ext_lane32; intro i
  rw [lane32_simdRev64_4s]
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  rw [show [:64 / 8 <<< (2#2 : BitVec 2).toNat].size = 2 from rfl,
      show List.range' 0 2 1 = [0, 1] from rfl]
  dsimp [forIn, forIn', List.forIn', List.forIn'.loop, Id.run, Id.instMonad]
  induction i using fin4_cases <;> (
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    unfold lane32
    repeat rw [BitVec.getLsbD_extractLsb']
    rw [BitVec.getLsbD_append]
    split
    · first
      | omega
      | (simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
          BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
          SimdEval.getLsbD_0xffffffff_64]
         simp [hk, show k < 64 by omega, show 32 + k < 64 by omega, show ¬ (32 + k < 32) by omega])
    · first
      | omega
      | (simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
          BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb',
          SimdEval.getLsbD_0xffffffff_64]
         simp [hk, show k < 64 by omega, show 32 + k < 64 by omega, show ¬ (32 + k < 32) by omega,
          show 96 + k - 64 = 32 + k by omega]
         try exact congrArg (rb.readVReg128 rn).getLsbD (by omega))
  )

theorem evalPure_simdAddv4h (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    Carbon.evalPureInstr? pc (.simdAcrossLanes false false 1#2 27#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd ((simdAddv4h (rb.readVReg128 rn)).zeroExtend 128)) := by
  dsimp only [Carbon.evalPureInstr?, Carbon.evalSimdAcrossLanesPure?]
  simp (config := { decide := true }) only [↓reduceIte]
  refine some_writeVReg128_congr ?_
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  set v := rb.readVReg128 rn
  have hmask : ∀ x : BitVec 128, (x &&& ((1#128 <<< 16) - 1#128)) = (x.setWidth 16).zeroExtend 128 := by
    intro x; apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [show ((1#128 <<< 16) - 1#128) = 0xffff#128 from rfl]
    simp only [BitVec.getLsbD_and, mask16_getLsbD, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
      hk, decide_true, Bool.true_and]
    by_cases hk16 : k < 16
    · simp [hk16]
    · simp [hk16]
  change ((((0#128 + ((v >>> 0) &&& 0xffff#128)) + ((v >>> 16) &&& 0xffff#128)) +
      ((v >>> 32) &&& 0xffff#128)) + ((v >>> 48) &&& 0xffff#128)) &&& ((1#128 <<< 16) - 1#128) = _
  rw [hmask]; congr 1
  have hl0 : ((v >>> (0 * 16)) &&& 0xffff#128) = (lane16 v 0).zeroExtend 128 := shr_and16_eq_zext v 0
  have hl1 : ((v >>> (1 * 16)) &&& 0xffff#128) = (lane16 v 1).zeroExtend 128 := shr_and16_eq_zext v 1
  have hl2 : ((v >>> (2 * 16)) &&& 0xffff#128) = (lane16 v 2).zeroExtend 128 := shr_and16_eq_zext v 2
  have hl3 : ((v >>> (3 * 16)) &&& 0xffff#128) = (lane16 v 3).zeroExtend 128 := shr_and16_eq_zext v 3
  simp only [Nat.zero_mul, Nat.one_mul] at hl0 hl1
  rw [hl0, hl1, show (2 * 16 : Nat) = 32 from rfl] at *
  rw [hl2, show (3 * 16 : Nat) = 48 from rfl] at *
  rw [hl3, BitVec.zero_add]
  apply BitVec.eq_of_toNat_eq
  unfold simdAddv4h
  have h0 := (lane16 v 0).isLt; have h1 := (lane16 v 1).isLt
  have h2 := (lane16 v 2).isLt; have h3 := (lane16 v 3).isLt
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.zeroExtend]
  omega

private theorem lane8_pack16x8 (f : Fin 16 → BitVec 8) (j : Fin 16) :
    lane8 (pack16x8 f) j = f j := by
  induction j using fin16_cases <;> (
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    unfold pack16x8 lane8; rw [BitVec.getLsbD_extractLsb']
    simp only [hk, decide_true, Bool.true_and]
    repeat (rw [BitVec.getLsbD_append]; split <;> try omega)
    exact congrArg (f _).getLsbD (by omega)
  )

theorem evalPure_simdExt16b_8 (pc : BitVec 64) (rm rn rd : VReg) (rb : MachineRegs) :
    Carbon.evalPureInstr? pc (.simdExt true rm 8#4 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdExt16b (rb.readVReg128 rn) (rb.readVReg128 rm) 8)) := by
  dsimp only [Carbon.evalPureInstr?, Carbon.evalSimdExtPure?]
  simp (config := { decide := true }) only [↓reduceIte]
  refine some_writeVReg128_congr ?_
  apply Carbon.Pure.eq_of_lane8_eq; intro i hi
  change Carbon.Pure.lane8 (Carbon.Pure.simdExt (rb.readVReg128 rn) (rb.readVReg128 rm) 8) i = _
  rw [Carbon.Pure.lane8_simdExt _ _ 8 hi, pure_lane8_eq _ ⟨i, hi⟩]
  simp only [simdExt16b, lane8_pack16x8]
  by_cases hlt : i + 8 < 16
  · simp [hlt, pure_lane8_eq _ ⟨i + 8, hlt⟩]
  · have h3 : i - 8 < 16 := by omega
    have hsub : i + 8 - 16 = i - 8 := by omega
    simp only [hlt, ↓reduceDIte, ↓reduceIte, hsub, h3]
    exact pure_lane8_eq _ ⟨i - 8, h3⟩

theorem evalPure_simdTbl16b (pc : BitVec 64) (rm rn rd : VReg) (rb : MachineRegs) :
    Carbon.evalPureInstr? pc (.simdTbl true rm 0#2 false rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdTbl16b (rb.readVReg128 rn) (rb.readVReg128 rm))) := by
  dsimp only [Carbon.evalPureInstr?, Carbon.evalSimdTblPure?]
  rw [Carbon.evalSimdTblVal_tbl1]
  refine some_writeVReg128_congr ?_
  apply Carbon.Pure.eq_of_lane8_eq; intro i hi
  rw [Carbon.Pure.lane8_tbl1 _ _ hi, pure_lane8_eq _ ⟨i, hi⟩, pure_lane8_eq _ ⟨i, hi⟩]
  simp only [simdTbl16b, lane8_pack16x8]
  by_cases h16 : (lane8 (rb.readVReg128 rm) ⟨i, hi⟩).toNat < 16
  · simp only [h16, ↓reduceIte, ↓reduceDIte]
    exact pure_lane8_eq (rb.readVReg128 rn) ⟨_, h16⟩
  · simp [h16]

theorem evalPure_simdTrn1_8h (pc : BitVec 64) (rm rn rd : VReg) (rb : MachineRegs) :
    Carbon.evalPureInstr? pc (.simdPermute true 1#2 rm 2#3 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdTrn1_8h (rb.readVReg128 rn) (rb.readVReg128 rm))) := by
  dsimp only [Carbon.evalPureInstr?, Carbon.evalSimdPermutePure?]
  simp (config := { decide := true }) only [↓reduceIte]
  rw [Carbon.evalSimdPermuteVal_trn1_8h]
  refine some_writeVReg128_congr ?_; apply ext_lane16; intro i
  rw [← pure_lane16_eq, Carbon.Pure.lane16_trn1 _ _ i.isLt, lane16_simdTrn1_8h]
  induction i using fin8_cases <;> (
    simp (config := { decide := true }) only [↓reduceIte]
    rw [← pure_lane16_eq]
    exact congrArg (Carbon.Pure.lane16 _) rfl
  )

theorem evalPure_simdTrn2_8h (pc : BitVec 64) (rm rn rd : VReg) (rb : MachineRegs) :
    Carbon.evalPureInstr? pc (.simdPermute true 1#2 rm 6#3 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdTrn2_8h (rb.readVReg128 rn) (rb.readVReg128 rm))) := by
  dsimp only [Carbon.evalPureInstr?, Carbon.evalSimdPermutePure?]
  simp (config := { decide := true }) only [↓reduceIte]
  rw [Carbon.evalSimdPermuteVal_trn2_8h]
  refine some_writeVReg128_congr ?_; apply ext_lane16; intro i
  rw [← pure_lane16_eq, Carbon.Pure.lane16_trn2 _ _ i.isLt, lane16_simdTrn2_8h]
  induction i using fin8_cases <;> (
    simp (config := { decide := true }) only [↓reduceIte]
    rw [← pure_lane16_eq]
    exact congrArg (Carbon.Pure.lane16 _) rfl
  )

theorem evalPure_simdTrn1_4s (pc : BitVec 64) (rm rn rd : VReg) (rb : MachineRegs) :
    Carbon.evalPureInstr? pc (.simdPermute true 2#2 rm 2#3 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdTrn1_4s (rb.readVReg128 rn) (rb.readVReg128 rm))) := by
  dsimp only [Carbon.evalPureInstr?, Carbon.evalSimdPermutePure?]
  simp (config := { decide := true }) only [↓reduceIte]
  rw [Carbon.evalSimdPermuteVal_trn1_4s]
  refine some_writeVReg128_congr ?_; apply ext_lane32; intro i
  rw [← pure_lane32_eq, Carbon.Pure.lane32_trn1 _ _ i.isLt, lane32_simdTrn1_4s]
  induction i using fin4_cases <;> (
    simp (config := { decide := true }) only [↓reduceIte]
    rw [← pure_lane32_eq]
    exact congrArg (Carbon.Pure.lane32 _) rfl
  )

theorem evalPure_simdTrn2_4s (pc : BitVec 64) (rm rn rd : VReg) (rb : MachineRegs) :
    Carbon.evalPureInstr? pc (.simdPermute true 2#2 rm 6#3 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdTrn2_4s (rb.readVReg128 rn) (rb.readVReg128 rm))) := by
  dsimp only [Carbon.evalPureInstr?, Carbon.evalSimdPermutePure?]
  simp (config := { decide := true }) only [↓reduceIte]
  rw [Carbon.evalSimdPermuteVal_trn2_4s]
  refine some_writeVReg128_congr ?_; apply ext_lane32; intro i
  rw [← pure_lane32_eq, Carbon.Pure.lane32_trn2 _ _ i.isLt, lane32_simdTrn2_4s]
  induction i using fin4_cases <;> (
    simp (config := { decide := true }) only [↓reduceIte]
    rw [← pure_lane32_eq]
    exact congrArg (Carbon.Pure.lane32 _) rfl
  )

theorem evalPure_simdUzp1_4s (pc : BitVec 64) (rm rn rd : VReg) (rb : MachineRegs) :
    Carbon.evalPureInstr? pc (.simdPermute true 2#2 rm 1#3 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdUzp1_4s (rb.readVReg128 rn) (rb.readVReg128 rm))) := by
  dsimp only [Carbon.evalPureInstr?, Carbon.evalSimdPermutePure?]
  simp (config := { decide := true }) only [↓reduceIte]
  rw [Carbon.evalSimdPermuteVal_uzp1_4s]
  refine some_writeVReg128_congr ?_; apply ext_lane32; intro i
  rw [← pure_lane32_eq, Carbon.Pure.lane32_uzp1 _ _ i.isLt, lane32_simdUzp1_4s]
  induction i using fin4_cases <;> (
    simp (config := { decide := true }) only [↓reduceIte, ↓reduceDIte]
    rw [← pure_lane32_eq]
  )

theorem evalPure_simdZip1_2d (pc : BitVec 64) (rm rn rd : VReg) (rb : MachineRegs) :
    Carbon.evalPureInstr? pc (.simdPermute true 3#2 rm 3#3 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdZip1_2d (rb.readVReg128 rn) (rb.readVReg128 rm))) := by
  dsimp only [Carbon.evalPureInstr?, Carbon.evalSimdPermutePure?]
  simp (config := { decide := true }) only [↓reduceIte]
  rw [Carbon.evalSimdPermuteVal_zip1_2d]
  refine some_writeVReg128_congr ?_; apply Carbon.Pure.eq_of_lane64_eq; intro i hi
  rw [Carbon.Pure.lane64_zip1 _ _ hi, pure_lane64_eq _ ⟨i, hi⟩, lane64_simdZip1_2d]
  rcases i with _ | _ | i <;> try omega
  all_goals exact pure_lane64_eq _ ⟨0, by decide⟩

theorem evalPure_simdZip2_2d (pc : BitVec 64) (rm rn rd : VReg) (rb : MachineRegs) :
    Carbon.evalPureInstr? pc (.simdPermute true 3#2 rm 7#3 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdZip2_2d (rb.readVReg128 rn) (rb.readVReg128 rm))) := by
  dsimp only [Carbon.evalPureInstr?, Carbon.evalSimdPermutePure?]
  simp (config := { decide := true }) only [↓reduceIte]
  rw [Carbon.evalSimdPermuteVal_zip2_2d]
  refine some_writeVReg128_congr ?_; apply Carbon.Pure.eq_of_lane64_eq; intro i hi
  rw [Carbon.Pure.lane64_zip2 _ _ hi, pure_lane64_eq _ ⟨i, hi⟩, lane64_simdZip2_2d]
  rcases i with _ | _ | i <;> try omega
  all_goals exact pure_lane64_eq _ ⟨1, by decide⟩

private theorem simdLaneSInt32_zext (x : BitVec 32) :
    simdLaneSInt 32 (x.zeroExtend 128) = x.toInt := by
  dsimp only [simdLaneSInt, simdLaneUInt]
  have hand : (x.zeroExtend 128 &&& ((1#128 <<< 32) - 1#128)) = x.zeroExtend 128 := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [show ((1#128 <<< 32) - 1#128) = 0xffffffff#128 from rfl]
    simp only [BitVec.getLsbD_and, mask32_getLsbD, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
      hk, decide_true, Bool.true_and]
    by_cases hk32 : k < 32
    · simp [hk32]
    · simp [hk32, BitVec.getLsbD_of_ge x k (by omega)]
  have hbit : (x.zeroExtend 128).getLsbD 31 = x.msb := by
    simp [BitVec.msb_eq_getLsbD_last, BitVec.zeroExtend]
  rw [hand, hbit, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := x.isLt; omega)]
  simp only [BitVec.toInt_eq_msb_cond]
  cases x.msb <;> simp

private theorem setWidth32_intToSimdLane (z : Int) :
    (intToSimdLane 32 z).setWidth 32 = BitVec.ofInt 32 z := by
  have hmask : (intToSimdLane 32 z).setWidth 32 = (BitVec.ofInt 128 z).setWidth 32 := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [intToSimdLane, show ((1#128 <<< 32) - 1#128) = 0xffffffff#128 from rfl,
        BitVec.getLsbD_setWidth, BitVec.getLsbD_and, mask32_getLsbD, BitVec.getLsbD_setWidth]
    simp [hk, show k < 128 by omega]
  rw [hmask]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
  have hm := Int.emod_emod_of_dvd z (by decide : ((2 ^ 32 : Nat) : Int) ∣ ((2 ^ 128 : Nat) : Int))
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg z (by decide : ((2 ^ 128 : Nat) : Int) ≠ 0))
  rw [← hm, hn]; rfl

private theorem getSimdLane16_half (q : Bool) (v : BitVec 128) (i : Fin 4) :
    getSimdLane (if q then v >>> 64 else v) 16 i.val =
      (lane16 v (if q then ⟨4 + i.val, by omega⟩ else ⟨i.val, by omega⟩)).zeroExtend 128 := by
  cases q <;> (
    dsimp only [getSimdLane]
    induction i using fin4_cases <;> (
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      rw [show ((1#128 <<< 16) - 1#128) = 0xffff#128 from rfl]
      simp only [↓reduceIte, Bool.false_eq_true, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
        mask16_getLsbD, BitVec.zeroExtend, BitVec.getLsbD_setWidth, hk, decide_true, Bool.true_and]
      unfold lane16; rw [BitVec.getLsbD_extractLsb']
      by_cases hk16 : k < 16
      · simp only [hk16, decide_true, Bool.true_and, Bool.and_true]
        exact congrArg v.getLsbD (by omega)
      · simp [hk16]
    )
  )

theorem evalPure_simdSmull4s (pc : BitVec 64) (q : Bool) (rm rn rd : VReg) (rb : MachineRegs) :
    Carbon.evalPureInstr? pc (.simdThreeDiff q false 1#2 rm 12#4 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdSmull4s q (rb.readVReg128 rn) (rb.readVReg128 rm))) := by
  dsimp only [Carbon.evalPureInstr?, Carbon.evalSimdThreeDiffPure?, evalSimdThreeDiff]
  simp (config := { decide := true }) only [↓reduceIte]
  refine some_writeVReg128_congr ?_; apply ext_lane32; intro i
  have h16 : (8 <<< (1#2 : BitVec 2).toNat) = 16 := rfl
  have h32 : 2 * (8 <<< (1#2 : BitVec 2).toNat) = 32 := rfl
  have h4 : 64 / (8 <<< (1#2 : BitVec 2).toNat) = 4 := rfl
  rw [h4, h32, h16]
  have hf :
      (List.range 4).foldl (fun acc e => acc ||| (intToSimdLane 32 (
        simdLaneSInt 16 (getSimdLane (if q then rb.readVReg128 rn >>> 64 else rb.readVReg128 rn) 16 e) *
        simdLaneSInt 16 (getSimdLane (if q then rb.readVReg128 rm >>> 64 else rb.readVReg128 rm) 16 e)) <<< (e * 32))) 0#128 =
      (List.range 4).foldl (fun acc e => acc ||| (((intToSimdLane 32 (
        simdLaneSInt 16 (getSimdLane (if q then rb.readVReg128 rn >>> 64 else rb.readVReg128 rn) 16 e) *
        simdLaneSInt 16 (getSimdLane (if q then rb.readVReg128 rm >>> 64 else rb.readVReg128 rm) 16 e))) &&& 0xffffffff#128) <<< (e * 32))) 0#128 := by
    congr 1; funext acc e; simp [intToSimdLane, BitVec.and_assoc]
  rw [hf, lane32_foldl4, setWidth32_intToSimdLane,
      getSimdLane16_half q (rb.readVReg128 rn) i, getSimdLane16_half q (rb.readVReg128 rm) i,
      simdLaneSInt16_zext, simdLaneSInt16_zext]
  simp only [simdSmull4s, lane32_pack4x32]
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_mul, BitVec.toInt_signExtend_of_le (by decide),
      BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_ofInt]

theorem evalPure_simdSmlal4s (pc : BitVec 64) (q : Bool) (rm rn rd : VReg) (rb : MachineRegs) :
    Carbon.evalPureInstr? pc (.simdThreeDiff q false 1#2 rm 8#4 rn rd) rb =
      some (pc + 4#64,
        rb.writeVReg128 rd (simdSmlal4s q (rb.readVReg128 rd) (rb.readVReg128 rn) (rb.readVReg128 rm))) := by
  have hacc_cond : (q && (8#4 == 4#4 || 8#4 == 6#4) || 8#4 == 5#4 || 8#4 == 8#4 || 8#4 == 10#4) = true := by
    cases q <;> decide
  dsimp only [Carbon.evalPureInstr?, Carbon.evalSimdThreeDiffPure?, evalSimdThreeDiff]
  simp (config := { decide := true }) only [hacc_cond, ↓reduceIte]
  refine some_writeVReg128_congr ?_; apply ext_lane32; intro i
  have h16 : (8 <<< (1#2 : BitVec 2).toNat) = 16 := rfl
  have h32 : 2 * (8 <<< (1#2 : BitVec 2).toNat) = 32 := rfl
  have h4 : 64 / (8 <<< (1#2 : BitVec 2).toNat) = 4 := rfl
  rw [h4, h32, h16]
  have hf :
      (List.range 4).foldl (fun acc e => acc ||| (intToSimdLane 32 (
        simdLaneSInt 32 (getSimdLane (rb.readVReg128 rd) 32 e) +
        simdLaneSInt 16 (getSimdLane (if q then rb.readVReg128 rn >>> 64 else rb.readVReg128 rn) 16 e) *
        simdLaneSInt 16 (getSimdLane (if q then rb.readVReg128 rm >>> 64 else rb.readVReg128 rm) 16 e)) <<< (e * 32))) 0#128 =
      (List.range 4).foldl (fun acc e => acc ||| (((intToSimdLane 32 (
        simdLaneSInt 32 (getSimdLane (rb.readVReg128 rd) 32 e) +
        simdLaneSInt 16 (getSimdLane (if q then rb.readVReg128 rn >>> 64 else rb.readVReg128 rn) 16 e) *
        simdLaneSInt 16 (getSimdLane (if q then rb.readVReg128 rm >>> 64 else rb.readVReg128 rm) 16 e))) &&& 0xffffffff#128) <<< (e * 32))) 0#128 := by
    congr 1; funext acc e; simp [intToSimdLane, BitVec.and_assoc]
  have hget32 : getSimdLane (rb.readVReg128 rd) 32 i.val = (lane32 (rb.readVReg128 rd) i).zeroExtend 128 :=
    shr_and32_eq_zext (rb.readVReg128 rd) i
  rw [hf, lane32_foldl4, setWidth32_intToSimdLane, hget32,
      getSimdLane16_half q (rb.readVReg128 rn) i, getSimdLane16_half q (rb.readVReg128 rm) i,
      simdLaneSInt32_zext, simdLaneSInt16_zext, simdLaneSInt16_zext]
  simp only [simdSmlal4s, lane32_pack4x32]
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_add, BitVec.toInt_mul, BitVec.toInt_signExtend_of_le (by decide),
      BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_ofInt, Int.add_bmod_bmod]

theorem evalPure_dup8h (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    Carbon.evalPureInstr? pc (.simdInsDup true false 2#5 1#4 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (dup8x16 ((rb.readReg64 (Reg.fromZRBits rn)).truncate 16))) := by
  dsimp only [Carbon.evalPureInstr?, Carbon.evalSimdInsDupPure?]
  simp (config := { decide := true }) only [↓reduceIte]
  refine some_writeVReg128_congr ?_; apply ext_lane16; intro i
  change lane16 (mapSimdLanes true 16 0#128 (fun _ =>
    (rb.readReg64 (Reg.fromZRBits rn)).zeroExtend 128 &&& ((1#128 <<< 16) - 1#128))) i = _
  rw [lane16_mapSimdLanes, lane16_dup8x16, show ((1#128 <<< 16) - 1#128) = 0xffff#128 from rfl]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, mask16_getLsbD,
      BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth]
  simp [hk, show k < 64 by omega, show k < 128 by omega]

theorem evalPure_dup4s (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    Carbon.evalPureInstr? pc (.simdInsDup true false 4#5 1#4 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (dup4x32 ((rb.readReg64 (Reg.fromZRBits rn)).truncate 32))) := by
  dsimp only [Carbon.evalPureInstr?, Carbon.evalSimdInsDupPure?]
  simp (config := { decide := true }) only [↓reduceIte]
  refine some_writeVReg128_congr ?_; apply ext_lane32; intro i
  change lane32 (mapSimdLanes true 32 0#128 (fun _ =>
    (rb.readReg64 (Reg.fromZRBits rn)).zeroExtend 128 &&& ((1#128 <<< 32) - 1#128))) i = _
  rw [lane32_mapSimdLanes, lane32_dup4x32, show ((1#128 <<< 32) - 1#128) = 0xffffffff#128 from rfl]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, mask32_getLsbD,
      BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth]
  simp [hk, show k < 64 by omega, show k < 128 by omega]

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
    have hlt_f : ¬ (16 * i.val + k < i.val * 16) := by omega
    have hsub : 16 * i.val + k - i.val * 16 = k := by omega
    simp [hk, hb128, hlt_f, hsub, BitVec.truncate_eq_setWidth, BitVec.zeroExtend,
      show k < 64 by omega, show k < 128 by omega]
  · have hne : i.val ≠ c.val := fun h => hij (Fin.ext h)
    by_cases hlt : 16 * i.val + k < c.val * 16
    · simp only [hne, ↓reduceIte, BitVec.getLsbD_extractLsb']
      simp [hk, hb128, hlt]
    · have hge16 : ¬ (16 * i.val + k - c.val * 16 < 16) := by omega
      simp only [hne, ↓reduceIte, BitVec.getLsbD_extractLsb']
      simp [hk, hb128, hlt, hge16]

theorem evalPure_ins_h1 (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    Carbon.evalPureInstr? pc (.simdInsDup true false 6#5 3#4 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd
        (simdIns16 (rb.readVReg128 rd) 1 ((rb.readReg64 (Reg.fromZRBits rn)).truncate 16))) := by
  dsimp only [Carbon.evalPureInstr?, Carbon.evalSimdInsDupPure?]
  simp (config := { decide := true }) only [↓reduceIte]
  exact some_writeVReg128_congr (ins_h_mask_eq (rb.readVReg128 rd) (rb.readReg64 (Reg.fromZRBits rn)) 1)

theorem evalPure_ins_h2 (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    Carbon.evalPureInstr? pc (.simdInsDup true false 10#5 3#4 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd
        (simdIns16 (rb.readVReg128 rd) 2 ((rb.readReg64 (Reg.fromZRBits rn)).truncate 16))) := by
  dsimp only [Carbon.evalPureInstr?, Carbon.evalSimdInsDupPure?]
  simp (config := { decide := true }) only [↓reduceIte]
  exact some_writeVReg128_congr (ins_h_mask_eq (rb.readVReg128 rd) (rb.readReg64 (Reg.fromZRBits rn)) 2)

theorem evalPure_ins_h3 (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    Carbon.evalPureInstr? pc (.simdInsDup true false 14#5 3#4 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd
        (simdIns16 (rb.readVReg128 rd) 3 ((rb.readReg64 (Reg.fromZRBits rn)).truncate 16))) := by
  dsimp only [Carbon.evalPureInstr?, Carbon.evalSimdInsDupPure?]
  simp (config := { decide := true }) only [↓reduceIte]
  exact some_writeVReg128_congr (ins_h_mask_eq (rb.readVReg128 rd) (rb.readReg64 (Reg.fromZRBits rn)) 3)

theorem evalPure_ins_d1_d0 (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    Carbon.evalPureInstr? pc (.simdInsDup true true 24#5 0#4 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd
        (simdZip1_2d (rb.readVReg128 rd) (rb.readVReg128 rn))) := by
  dsimp only [Carbon.evalPureInstr?, Carbon.evalSimdInsDupPure?]
  simp (config := { decide := true }) only [↓reduceIte]
  refine some_writeVReg128_congr ?_
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [getSimdLane, show ((1#128 <<< 64) - 1#128) = 0xffffffffffffffff#128 from rfl]
  simp only [simdZip1_2d, pack2x64, lane64, BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_append, hk, decide_true, Bool.true_and,
    getLsbD_0xffffffffffffffff_128]
  by_cases hk64 : k < 64 <;> simp [hk64, show k - 64 < 64 by omega]

theorem evalPure_fmov_s_w (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    Carbon.evalPureInstr? pc (.fmovGprVec false 0#2 0#2 7#3 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (((rb.readReg64 (Reg.fromZRBits rn)).truncate 32).zeroExtend 128)) := rfl

theorem evalPure_fmov_w_s (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    Carbon.evalPureInstr? pc (.fmovGprVec false 0#2 0#2 6#3 rn rd) rb =
      some (pc + 4#64, rb.writeReg64 (Reg.fromZRBits rd) (((rb.readVReg128 rn).truncate 32).zeroExtend 64)) := rfl

end LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Simd
