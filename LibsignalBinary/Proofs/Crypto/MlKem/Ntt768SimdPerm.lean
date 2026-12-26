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
# Permute & Widening/Narrowing AdvSIMD Bridges (`LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdPerm`)

Across-lane sums (`ADDV.4H`, `ADDV.8H`), `EXT.16B #8`, 1- and 2-register `TBL.16B`, vector
permutes (`TRN1`/`TRN2`/`UZP1`/`UZP2`/`ZIP1`/`ZIP2`), and widening/narrowing `.simdThreeDiff`
(`SMULL`, `SMLAL`, `UMLAL`, `ADDHN`, `ADDHN2`) bridges for ML-KEM-768 Incremental verification
(`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdPerm

open Arm64 (VReg advSimdExpandImm getSimdLane simdLaneSInt simdLaneUInt intToSimdLane evalSimdThreeDiff)
open AtomSep (MachineRegs)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  lane8 lane16 lane32 lane64 pack8x16 pack4x32 pack2x64 pack16x8
  fin8_cases fin4_cases lane16_pack8x16 lane32_pack4x32 ext_lane16 ext_lane32
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdExt16b simdTbl16b
  simdTrn1_8h simdTrn2_8h simdTrn1_4s simdTrn2_4s
  simdUzp1_8h simdUzp2_8h simdZip1_8h simdZip2_8h
  simdSmull4s simdSmlal4s
  lane16_simdTrn1_8h lane16_simdTrn2_8h lane32_simdTrn1_4s lane32_simdTrn2_4s
  lane16_simdUzp1_8h lane16_simdUzp2_8h lane16_simdZip1_8h lane16_simdZip2_8h
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common (
  simdAddv4h simdAddv8h
)
open LibsignalBinary.Proofs.Crypto.MlKem.SimdEval (
  getLsbD_0xffff_64
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  simdUzp1_4s simdZip1_2d simdZip2_2d simdTbl2_16b
  simdAddhn4h simdAddhn2_8h simdUmlal4s
  lane32_simdUzp1_4s lane64_simdZip1_2d lane64_simdZip2_2d
  lane16_simdAddhn4h lane16_simdAddhn2_8h lane32_simdUmlal4s
  pure_lane8_eq pure_lane16_eq pure_lane32_eq pure_lane64_eq
  mask16_getLsbD mask32_getLsbD lane32_foldl4 shr_and16_eq_zext shr_and32_eq_zext
  simdLaneSInt16_zext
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

theorem lane8_pack16x8 (f : Fin 16 → BitVec 8) (j : Fin 16) :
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

/-! ## 1. Across-Lanes (`ADDV.4H`, `ADDV.8H`), `EXT.16B #8`, and 1/2-Reg `TBL.16B` -/

private theorem mask16_zext_eq (x : BitVec 128) :
    (x &&& ((1#128 <<< 16) - 1#128)) = (x.setWidth 16).zeroExtend 128 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [show ((1#128 <<< 16) - 1#128) = 0xffff#128 from rfl]
  simp only [BitVec.getLsbD_and, mask16_getLsbD, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
    hk, decide_true, Bool.true_and]
  by_cases hk16 : k < 16 <;> simp [hk16]

theorem evalPure_simdAddv4h (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdAcrossLanes false false 1#2 27#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd ((simdAddv4h (rb.readVReg128 rn)).zeroExtend 128)) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdAcrossLanesPure?]
  simp (config := { decide := true }) only [↓reduceIte]
  refine some_writeVReg128_congr ?_
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  set v := rb.readVReg128 rn
  change ((((0#128 + ((v >>> 0) &&& 0xffff#128)) + ((v >>> 16) &&& 0xffff#128)) +
      ((v >>> 32) &&& 0xffff#128)) + ((v >>> 48) &&& 0xffff#128)) &&& ((1#128 <<< 16) - 1#128) = _
  rw [mask16_zext_eq]; congr 1
  have hl0 : ((v >>> 0) &&& 0xffff#128) = (lane16 v 0).zeroExtend 128 := shr_and16_eq_zext v 0
  have hl1 : ((v >>> 16) &&& 0xffff#128) = (lane16 v 1).zeroExtend 128 := shr_and16_eq_zext v 1
  have hl2 : ((v >>> 32) &&& 0xffff#128) = (lane16 v 2).zeroExtend 128 := shr_and16_eq_zext v 2
  have hl3 : ((v >>> 48) &&& 0xffff#128) = (lane16 v 3).zeroExtend 128 := shr_and16_eq_zext v 3
  rw [hl0, hl1, hl2, hl3, BitVec.zero_add]
  apply BitVec.eq_of_toNat_eq; unfold simdAddv4h
  have h0 := (lane16 v 0).isLt; have h1 := (lane16 v 1).isLt
  have h2 := (lane16 v 2).isLt; have h3 := (lane16 v 3).isLt
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.zeroExtend]; omega

theorem evalPure_simdAddv8h (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdAcrossLanes true false 1#2 27#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd ((simdAddv8h (rb.readVReg128 rn)).zeroExtend 128)) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdAcrossLanesPure?]
  simp (config := { decide := true }) only [↓reduceIte]
  refine some_writeVReg128_congr ?_
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  set v := rb.readVReg128 rn
  change ((((((((0#128 + ((v >>> 0) &&& 0xffff#128)) + ((v >>> 16) &&& 0xffff#128)) +
      ((v >>> 32) &&& 0xffff#128)) + ((v >>> 48) &&& 0xffff#128)) +
      ((v >>> 64) &&& 0xffff#128)) + ((v >>> 80) &&& 0xffff#128)) +
      ((v >>> 96) &&& 0xffff#128)) + ((v >>> 112) &&& 0xffff#128)) &&& ((1#128 <<< 16) - 1#128) = _
  rw [mask16_zext_eq]; congr 1
  have hl0 : ((v >>> 0) &&& 0xffff#128) = (lane16 v 0).zeroExtend 128 := shr_and16_eq_zext v 0
  have hl1 : ((v >>> 16) &&& 0xffff#128) = (lane16 v 1).zeroExtend 128 := shr_and16_eq_zext v 1
  have hl2 : ((v >>> 32) &&& 0xffff#128) = (lane16 v 2).zeroExtend 128 := shr_and16_eq_zext v 2
  have hl3 : ((v >>> 48) &&& 0xffff#128) = (lane16 v 3).zeroExtend 128 := shr_and16_eq_zext v 3
  have hl4 : ((v >>> 64) &&& 0xffff#128) = (lane16 v 4).zeroExtend 128 := shr_and16_eq_zext v 4
  have hl5 : ((v >>> 80) &&& 0xffff#128) = (lane16 v 5).zeroExtend 128 := shr_and16_eq_zext v 5
  have hl6 : ((v >>> 96) &&& 0xffff#128) = (lane16 v 6).zeroExtend 128 := shr_and16_eq_zext v 6
  have hl7 : ((v >>> 112) &&& 0xffff#128) = (lane16 v 7).zeroExtend 128 := shr_and16_eq_zext v 7
  rw [hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, BitVec.zero_add]
  apply BitVec.eq_of_toNat_eq; unfold simdAddv8h
  have h0 := (lane16 v 0).isLt; have h1 := (lane16 v 1).isLt
  have h2 := (lane16 v 2).isLt; have h3 := (lane16 v 3).isLt
  have h4 := (lane16 v 4).isLt; have h5 := (lane16 v 5).isLt
  have h6 := (lane16 v 6).isLt; have h7 := (lane16 v 7).isLt
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.zeroExtend]; omega

theorem evalPure_simdExt16b_8 (pc : BitVec 64) (rm rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdExt true rm 8#4 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdExt16b (rb.readVReg128 rn) (rb.readVReg128 rm) 8)) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdExtPure?]
  simp (config := { decide := true }) only [↓reduceIte]
  refine some_writeVReg128_congr ?_
  apply AtomSep.Pure.eq_of_lane8_eq; intro i hi
  change AtomSep.Pure.lane8 (AtomSep.Pure.simdExt (rb.readVReg128 rn) (rb.readVReg128 rm) 8) i = _
  rw [AtomSep.Pure.lane8_simdExt _ _ 8 hi, pure_lane8_eq _ ⟨i, hi⟩]
  simp only [simdExt16b, lane8_pack16x8]
  by_cases hlt : i + 8 < 16
  · simp [hlt, pure_lane8_eq _ ⟨i + 8, hlt⟩]
  · have h3 : i - 8 < 16 := by omega
    have hsub : i + 8 - 16 = i - 8 := by omega
    simp only [hlt, ↓reduceDIte, ↓reduceIte, hsub, h3]
    exact pure_lane8_eq _ ⟨i - 8, h3⟩

theorem evalPure_simdTbl16b (pc : BitVec 64) (rm rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdTbl true rm 0#2 false rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdTbl16b (rb.readVReg128 rn) (rb.readVReg128 rm))) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdTblPure?]
  rw [AtomSep.evalSimdTblVal_tbl1]
  refine some_writeVReg128_congr ?_
  apply AtomSep.Pure.eq_of_lane8_eq; intro i hi
  rw [AtomSep.Pure.lane8_tbl1 _ _ hi, pure_lane8_eq _ ⟨i, hi⟩, pure_lane8_eq _ ⟨i, hi⟩]
  simp only [simdTbl16b, lane8_pack16x8]
  by_cases h16 : (lane8 (rb.readVReg128 rm) ⟨i, hi⟩).toNat < 16
  · simp only [h16, ↓reduceIte, ↓reduceDIte]
    exact pure_lane8_eq (rb.readVReg128 rn) ⟨_, h16⟩
  · simp [h16]

theorem evalPure_simdTbl2_16b (pc : BitVec 64) (rm rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdTbl true rm 1#2 false rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd
        (simdTbl2_16b (rb.readVReg128 rn) (rb.readVReg128 (rn + 1#5)) (rb.readVReg128 rm))) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdTblPure?]
  rw [AtomSep.evalSimdTblVal_tbl2]
  refine some_writeVReg128_congr ?_
  apply AtomSep.Pure.eq_of_lane8_eq; intro i hi
  rw [AtomSep.Pure.lane8_tbl2 _ _ _ hi, pure_lane8_eq _ ⟨i, hi⟩, pure_lane8_eq _ ⟨i, hi⟩]
  dsimp only [simdTbl2_16b]
  rw [lane8_pack16x8, show (1#2 == 0#2) = false from rfl]
  by_cases h16 : (lane8 (rb.readVReg128 rm) ⟨i, hi⟩).toNat < 16
  · simp only [h16, ↓reduceIte, ↓reduceDIte]
    exact pure_lane8_eq (rb.readVReg128 rn) ⟨_, h16⟩
  · by_cases h32 : (lane8 (rb.readVReg128 rm) ⟨i, hi⟩).toNat < 32
    · simp only [h16, h32, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
      exact pure_lane8_eq (rb.readVReg128 (rn + 1#5)) ⟨_, by omega⟩
    · simp only [h16, h32, ↓reduceIte, ↓reduceDIte]

/-! ## 2. Vector Permutes (`TRN1`, `TRN2`, `UZP1`, `UZP2`, `ZIP1`, `ZIP2`) -/

theorem evalPure_simdTrn1_8h (pc : BitVec 64) (rm rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdPermute true 1#2 rm 2#3 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdTrn1_8h (rb.readVReg128 rn) (rb.readVReg128 rm))) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdPermutePure?]
  rw [AtomSep.evalSimdPermuteVal_trn1_8h]
  refine some_writeVReg128_congr ?_; apply ext_lane16; intro i
  rw [← pure_lane16_eq, AtomSep.Pure.lane16_trn1 _ _ i.isLt, lane16_simdTrn1_8h]
  induction i using fin8_cases <;> exact pure_lane16_eq _ ⟨_, by decide⟩

theorem evalPure_simdTrn2_8h (pc : BitVec 64) (rm rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdPermute true 1#2 rm 6#3 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdTrn2_8h (rb.readVReg128 rn) (rb.readVReg128 rm))) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdPermutePure?]
  rw [AtomSep.evalSimdPermuteVal_trn2_8h]
  refine some_writeVReg128_congr ?_; apply ext_lane16; intro i
  rw [← pure_lane16_eq, AtomSep.Pure.lane16_trn2 _ _ i.isLt, lane16_simdTrn2_8h]
  induction i using fin8_cases <;> exact pure_lane16_eq _ ⟨_, by decide⟩

theorem evalPure_simdTrn1_4s (pc : BitVec 64) (rm rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdPermute true 2#2 rm 2#3 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdTrn1_4s (rb.readVReg128 rn) (rb.readVReg128 rm))) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdPermutePure?]
  rw [AtomSep.evalSimdPermuteVal_trn1_4s]
  refine some_writeVReg128_congr ?_; apply ext_lane32; intro i
  rw [← pure_lane32_eq, AtomSep.Pure.lane32_trn1 _ _ i.isLt, lane32_simdTrn1_4s]
  induction i using fin4_cases <;> exact pure_lane32_eq _ ⟨_, by decide⟩

theorem evalPure_simdTrn2_4s (pc : BitVec 64) (rm rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdPermute true 2#2 rm 6#3 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdTrn2_4s (rb.readVReg128 rn) (rb.readVReg128 rm))) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdPermutePure?]
  rw [AtomSep.evalSimdPermuteVal_trn2_4s]
  refine some_writeVReg128_congr ?_; apply ext_lane32; intro i
  rw [← pure_lane32_eq, AtomSep.Pure.lane32_trn2 _ _ i.isLt, lane32_simdTrn2_4s]
  induction i using fin4_cases <;> exact pure_lane32_eq _ ⟨_, by decide⟩

theorem evalPure_simdUzp1_8h (pc : BitVec 64) (rm rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdPermute true 1#2 rm 1#3 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdUzp1_8h (rb.readVReg128 rn) (rb.readVReg128 rm))) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdPermutePure?]
  rw [AtomSep.evalSimdPermuteVal_uzp1_8h]
  refine some_writeVReg128_congr ?_; apply ext_lane16; intro i
  rw [← pure_lane16_eq, AtomSep.Pure.lane16_uzp1 _ _ i.isLt, lane16_simdUzp1_8h]
  induction i using fin8_cases <;> exact pure_lane16_eq _ ⟨_, by decide⟩

theorem evalPure_simdUzp2_8h (pc : BitVec 64) (rm rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdPermute true 1#2 rm 5#3 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdUzp2_8h (rb.readVReg128 rn) (rb.readVReg128 rm))) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdPermutePure?]
  rw [AtomSep.evalSimdPermuteVal_uzp2_8h]
  refine some_writeVReg128_congr ?_; apply ext_lane16; intro i
  rw [← pure_lane16_eq, AtomSep.Pure.lane16_uzp2 _ _ i.isLt, lane16_simdUzp2_8h]
  induction i using fin8_cases <;> exact pure_lane16_eq _ ⟨_, by decide⟩

theorem evalPure_simdUzp1_4s (pc : BitVec 64) (rm rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdPermute true 2#2 rm 1#3 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdUzp1_4s (rb.readVReg128 rn) (rb.readVReg128 rm))) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdPermutePure?]
  rw [AtomSep.evalSimdPermuteVal_uzp1_4s]
  refine some_writeVReg128_congr ?_; apply ext_lane32; intro i
  rw [← pure_lane32_eq, AtomSep.Pure.lane32_uzp1 _ _ i.isLt, lane32_simdUzp1_4s]
  induction i using fin4_cases <;> exact pure_lane32_eq _ ⟨_, by decide⟩

theorem evalPure_simdZip1_8h (pc : BitVec 64) (rm rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdPermute true 1#2 rm 3#3 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdZip1_8h (rb.readVReg128 rn) (rb.readVReg128 rm))) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdPermutePure?]
  rw [AtomSep.evalSimdPermuteVal_zip1_8h]
  refine some_writeVReg128_congr ?_; apply ext_lane16; intro i
  rw [← pure_lane16_eq, AtomSep.Pure.lane16_zip1 _ _ i.isLt, lane16_simdZip1_8h]
  induction i using fin8_cases <;> exact pure_lane16_eq _ ⟨_, by decide⟩

theorem evalPure_simdZip2_8h (pc : BitVec 64) (rm rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdPermute true 1#2 rm 7#3 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdZip2_8h (rb.readVReg128 rn) (rb.readVReg128 rm))) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdPermutePure?]
  rw [AtomSep.evalSimdPermuteVal_zip2_8h]
  refine some_writeVReg128_congr ?_; apply ext_lane16; intro i
  rw [← pure_lane16_eq, AtomSep.Pure.lane16_zip2 _ _ i.isLt, lane16_simdZip2_8h]
  induction i using fin8_cases <;> exact pure_lane16_eq _ ⟨_, by decide⟩

theorem evalPure_simdZip1_2d (pc : BitVec 64) (rm rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdPermute true 3#2 rm 3#3 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdZip1_2d (rb.readVReg128 rn) (rb.readVReg128 rm))) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdPermutePure?]
  rw [AtomSep.evalSimdPermuteVal_zip1_2d]
  refine some_writeVReg128_congr ?_; apply AtomSep.Pure.eq_of_lane64_eq; intro i hi
  rw [AtomSep.Pure.lane64_zip1 _ _ hi, pure_lane64_eq _ ⟨i, hi⟩, lane64_simdZip1_2d]
  rcases i with _ | _ | i <;> try omega
  all_goals exact pure_lane64_eq _ ⟨0, by decide⟩

theorem evalPure_simdZip2_2d (pc : BitVec 64) (rm rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdPermute true 3#2 rm 7#3 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdZip2_2d (rb.readVReg128 rn) (rb.readVReg128 rm))) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdPermutePure?]
  rw [AtomSep.evalSimdPermuteVal_zip2_2d]
  refine some_writeVReg128_congr ?_; apply AtomSep.Pure.eq_of_lane64_eq; intro i hi
  rw [AtomSep.Pure.lane64_zip2 _ _ hi, pure_lane64_eq _ ⟨i, hi⟩, lane64_simdZip2_2d]
  rcases i with _ | _ | i <;> try omega
  all_goals exact pure_lane64_eq _ ⟨1, by decide⟩

/-! ## 3. Widening & Narrowing `.simdThreeDiff` (`SMULL`, `SMLAL`, `UMLAL`, `ADDHN`, `ADDHN2`) -/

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
  rw [hand, hbit, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide : 2 ^ 32 < 2 ^ 128))]
  simp only [BitVec.toInt_eq_msb_cond]
  cases x.msb <;> simp

private theorem simdLaneUInt16_zext (x : BitVec 16) :
    simdLaneUInt 16 (x.zeroExtend 128) = Int.ofNat x.toNat := by
  dsimp only [simdLaneUInt]
  have hand : (x.zeroExtend 128 &&& ((1#128 <<< 16) - 1#128)) = x.zeroExtend 128 := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [show ((1#128 <<< 16) - 1#128) = 0xffff#128 from rfl]
    simp only [BitVec.getLsbD_and, mask16_getLsbD, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
      hk, decide_true, Bool.true_and]
    by_cases hk16 : k < 16
    · simp [hk16]
    · simp [hk16, BitVec.getLsbD_of_ge x k (by omega)]
  rw [hand, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide : 2 ^ 16 < 2 ^ 128))]

private theorem simdLaneUInt32_zext (x : BitVec 32) :
    simdLaneUInt 32 (x.zeroExtend 128) = Int.ofNat x.toNat := by
  dsimp only [simdLaneUInt]
  have hand : (x.zeroExtend 128 &&& ((1#128 <<< 32) - 1#128)) = x.zeroExtend 128 := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [show ((1#128 <<< 32) - 1#128) = 0xffffffff#128 from rfl]
    simp only [BitVec.getLsbD_and, mask32_getLsbD, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
      hk, decide_true, Bool.true_and]
    by_cases hk32 : k < 32
    · simp [hk32]
    · simp [hk32, BitVec.getLsbD_of_ge x k (by omega)]
  rw [hand, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide : 2 ^ 32 < 2 ^ 128))]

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
    AtomSep.evalPureInstr? pc (.simdThreeDiff q false 1#2 rm 12#4 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdSmull4s q (rb.readVReg128 rn) (rb.readVReg128 rm))) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdThreeDiffPure?, evalSimdThreeDiff]
  simp (config := { decide := true }) only [↓reduceIte]
  refine some_writeVReg128_congr ?_; apply ext_lane32; intro i
  rw [show 64 / (8 <<< (1#2 : BitVec 2).toNat) = 4 from rfl,
      show 2 * (8 <<< (1#2 : BitVec 2).toNat) = 32 from rfl,
      show (8 <<< (1#2 : BitVec 2).toNat) = 16 from rfl]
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
    AtomSep.evalPureInstr? pc (.simdThreeDiff q false 1#2 rm 8#4 rn rd) rb =
      some (pc + 4#64,
        rb.writeVReg128 rd (simdSmlal4s q (rb.readVReg128 rd) (rb.readVReg128 rn) (rb.readVReg128 rm))) := by
  have hacc_cond : (q && (8#4 == 4#4 || 8#4 == 6#4) || 8#4 == 5#4 || 8#4 == 8#4 || 8#4 == 10#4) = true := by
    cases q <;> decide
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdThreeDiffPure?, evalSimdThreeDiff]
  simp (config := { decide := true }) only [hacc_cond, ↓reduceIte]
  refine some_writeVReg128_congr ?_; apply ext_lane32; intro i
  rw [show 64 / (8 <<< (1#2 : BitVec 2).toNat) = 4 from rfl,
      show 2 * (8 <<< (1#2 : BitVec 2).toNat) = 32 from rfl,
      show (8 <<< (1#2 : BitVec 2).toNat) = 16 from rfl]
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

theorem evalPure_simdUmlal4s (pc : BitVec 64) (rm rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdThreeDiff false true 1#2 rm 8#4 rn rd) rb =
      some (pc + 4#64,
        rb.writeVReg128 rd (simdUmlal4s (rb.readVReg128 rd) (rb.readVReg128 rn) (rb.readVReg128 rm))) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdThreeDiffPure?, evalSimdThreeDiff]
  simp (config := { decide := true }) only [↓reduceIte]
  refine some_writeVReg128_congr ?_; apply ext_lane32; intro i
  rw [show 64 / (8 <<< (1#2 : BitVec 2).toNat) = 4 from rfl,
      show 2 * (8 <<< (1#2 : BitVec 2).toNat) = 32 from rfl,
      show (8 <<< (1#2 : BitVec 2).toNat) = 16 from rfl]
  have hf :
      (List.range 4).foldl (fun acc e => acc ||| (intToSimdLane 32 (
        simdLaneUInt 32 (getSimdLane (rb.readVReg128 rd) 32 e) +
        simdLaneUInt 16 (getSimdLane (rb.readVReg128 rn) 16 e) *
        simdLaneUInt 16 (getSimdLane (rb.readVReg128 rm) 16 e)) <<< (e * 32))) 0#128 =
      (List.range 4).foldl (fun acc e => acc ||| (((intToSimdLane 32 (
        simdLaneUInt 32 (getSimdLane (rb.readVReg128 rd) 32 e) +
        simdLaneUInt 16 (getSimdLane (rb.readVReg128 rn) 16 e) *
        simdLaneUInt 16 (getSimdLane (rb.readVReg128 rm) 16 e))) &&& 0xffffffff#128) <<< (e * 32))) 0#128 := by
    congr 1; funext acc e; simp [intToSimdLane, BitVec.and_assoc]
  have hget32 : getSimdLane (rb.readVReg128 rd) 32 i.val = (lane32 (rb.readVReg128 rd) i).zeroExtend 128 :=
    shr_and32_eq_zext (rb.readVReg128 rd) i
  have hget16n : getSimdLane (rb.readVReg128 rn) 16 i.val =
      (lane16 (rb.readVReg128 rn) ⟨i.val, by omega⟩).zeroExtend 128 :=
    shr_and16_eq_zext (rb.readVReg128 rn) ⟨i.val, by omega⟩
  have hget16m : getSimdLane (rb.readVReg128 rm) 16 i.val =
      (lane16 (rb.readVReg128 rm) ⟨i.val, by omega⟩).zeroExtend 128 :=
    shr_and16_eq_zext (rb.readVReg128 rm) ⟨i.val, by omega⟩
  rw [hf, lane32_foldl4, setWidth32_intToSimdLane, hget32, hget16n, hget16m,
      simdLaneUInt32_zext, simdLaneUInt16_zext, simdLaneUInt16_zext, lane32_simdUmlal4s]
  apply BitVec.eq_of_toNat_eq
  set d := lane32 (rb.readVReg128 rd) i
  set a := lane16 (rb.readVReg128 rn) ⟨i.val, by omega⟩
  set b := lane16 (rb.readVReg128 rm) ⟨i.val, by omega⟩
  have ha32 : (a.zeroExtend 32).toNat = a.toNat := by
    rw [BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := a.isLt; omega)]
  have hb32 : (b.zeroExtend 32).toNat = b.toNat := by
    rw [BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := b.isLt; omega)]
  change (BitVec.ofNat 32 (d.toNat + a.toNat * b.toNat)).toNat = _
  rw [BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_mul, ha32, hb32, Nat.add_mod_mod]

private theorem addhn_narrow_eq (a b : BitVec 32) :
    (((intToSimdLane 32 (Int.ofNat a.toNat + Int.ofNat b.toNat + 0) >>> 16).truncate 64) &&& 0xffff#64) =
      (((a + b) >>> 16).truncate 16).zeroExtend 64 := by
  have hi : intToSimdLane 32 (Int.ofNat a.toNat + Int.ofNat b.toNat + 0) =
      (a + b).zeroExtend 128 := by
    have h1 : Int.ofNat a.toNat + Int.ofNat b.toNat + 0 = Int.ofNat (a.toNat + b.toNat) := by
      simp only [Int.add_zero]; rfl
    rw [h1, intToSimdLane, show ((1#128 <<< 32) - 1#128) = 0xffffffff#128 from rfl]
    change (BitVec.ofNat 128 (a.toNat + b.toNat)) &&& 0xffffffff#128 = (a + b).zeroExtend 128
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [BitVec.getLsbD_and, mask32_getLsbD, BitVec.zeroExtend, BitVec.getLsbD_setWidth]
    by_cases hk32 : k < 32
    · have hab : (a + b).getLsbD k = (BitVec.ofNat 128 (a.toNat + b.toNat)).getLsbD k := by
        rw [BitVec.getLsbD_eq_getElem hk32, BitVec.getLsbD_eq_getElem hk,
            BitVec.getElem_eq_testBit_toNat, BitVec.getElem_eq_testBit_toNat,
            BitVec.toNat_add, BitVec.toNat_ofNat,
            Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
        simp [hk32, hk]
      simp only [hk, hk32, decide_true, Bool.true_and, Bool.and_true, hab]
    · simp only [hk, hk32, decide_false, Bool.and_false,
        BitVec.getLsbD_of_ge (a + b) k (by omega)]
  rw [hi]; apply BitVec.eq_of_getLsbD_eq; intro k hk
  dsimp only [BitVec.zeroExtend, BitVec.truncate]
  simp only [BitVec.getLsbD_and, getLsbD_0xffff_64, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight, hk, decide_true, Bool.true_and]
  by_cases hk16 : k < 16
  · simp [hk16, show 16 + k < 32 by omega, show 16 + k < 128 by omega]
  · simp [hk16]

private theorem addhn_res64_lane16 (vn vm : BitVec 128) (j : Fin 4) :
    (((((0#64 ||| (((((lane32 vn 0 + lane32 vm 0) >>> 16).truncate 16).zeroExtend 64) <<< 0)) |||
      (((((lane32 vn 1 + lane32 vm 1) >>> 16).truncate 16).zeroExtend 64) <<< 16)) |||
      (((((lane32 vn 2 + lane32 vm 2) >>> 16).truncate 16).zeroExtend 64) <<< 32)) |||
      (((((lane32 vn 3 + lane32 vm 3) >>> 16).truncate 16).zeroExtend 64) <<< 48)).extractLsb'
        (16 * j.val) 16) =
      ((lane32 vn j + lane32 vm j) >>> 16).truncate 16 := by
  rcases j with ⟨_ | _ | _ | _ | n, hj⟩
  · apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp [BitVec.zeroExtend, hk, show k < 32 by omega,
      show k < 48 by omega, show k < 64 by omega]
  · apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp [BitVec.zeroExtend, hk, show ¬ (16 * 1 + k < 16) by omega,
      show 16 * 1 + k < 32 by omega, show 16 * 1 + k < 48 by omega, show 16 * 1 + k < 64 by omega]
  · apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp [BitVec.zeroExtend, hk, show ¬ (16 * 2 + k < 16) by omega,
      show ¬ (16 * 2 + k - 16 < 16) by omega, show ¬ (16 * 2 + k < 32) by omega,
      show 16 * 2 + k < 48 by omega, show 16 * 2 + k < 64 by omega]
  · apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp [BitVec.zeroExtend, hk, show ¬ (16 * 3 + k < 16) by omega,
      show ¬ (16 * 3 + k - 16 < 16) by omega, show ¬ (16 * 3 + k < 32) by omega,
      show ¬ (16 * 3 + k - 32 < 16) by omega, show ¬ (16 * 3 + k < 48) by omega,
      show 16 * 3 + k < 64 by omega]
  · omega

theorem evalPure_simdAddhn4h (pc : BitVec 64) (rm rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdThreeDiff false false 1#2 rm 4#4 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdAddhn4h (rb.readVReg128 rn) (rb.readVReg128 rm))) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdThreeDiffPure?, evalSimdThreeDiff]
  simp (config := { decide := true }) only [↓reduceIte]
  refine some_writeVReg128_congr ?_
  rw [show List.range (64 / (8 <<< (1#2 : BitVec 2).toNat)) = [0, 1, 2, 3] from rfl]
  simp only [List.foldl, show (8 <<< (1#2 : BitVec 2).toNat) = 16 from rfl,
    show (1#64 <<< 16 - 1#64) = 0xffff#64 from rfl,
    Nat.zero_mul, Nat.one_mul, show 2 * 16 = 32 from rfl, show 3 * 16 = 48 from rfl]
  have gn (c : Nat) (hc : c < 4) :
      getSimdLane (rb.readVReg128 rn) 32 c = (lane32 (rb.readVReg128 rn) ⟨c, hc⟩).zeroExtend 128 :=
    shr_and32_eq_zext (rb.readVReg128 rn) ⟨c, hc⟩
  have gm (c : Nat) (hc : c < 4) :
      getSimdLane (rb.readVReg128 rm) 32 c = (lane32 (rb.readVReg128 rm) ⟨c, hc⟩).zeroExtend 128 :=
    shr_and32_eq_zext (rb.readVReg128 rm) ⟨c, hc⟩
  rw [gn 0 (by decide), gn 1 (by decide), gn 2 (by decide), gn 3 (by decide),
      gm 0 (by decide), gm 1 (by decide), gm 2 (by decide), gm 3 (by decide)]
  simp only [simdLaneUInt32_zext, addhn_narrow_eq]
  apply ext_lane16; intro i; rw [lane16_simdAddhn4h]
  by_cases hi4 : i.val < 4
  · simp only [hi4, ↓reduceDIte]
    have hex : ∀ r64 : BitVec 64, lane16 (r64.zeroExtend 128) i = r64.extractLsb' (16 * i.val) 16 := by
      intro r64; apply BitVec.eq_of_getLsbD_eq; intro k hk
      simp [lane16, BitVec.zeroExtend, hk, show 16 * i.val + k < 64 by omega,
        show 16 * i.val + k < 128 by omega]
    rw [hex]; exact addhn_res64_lane16 (rb.readVReg128 rn) (rb.readVReg128 rm) ⟨i.val, hi4⟩
  · simp only [hi4, ↓reduceDIte]
    have hex0 : ∀ r64 : BitVec 64, lane16 (r64.zeroExtend 128) i = 0#16 := by
      intro r64; apply BitVec.eq_of_getLsbD_eq; intro k hk
      rw [lane16, BitVec.getLsbD_extractLsb', BitVec.zeroExtend, BitVec.getLsbD_setWidth]
      simp [hk, show 16 * i.val + k < 128 by omega,
        BitVec.getLsbD_of_ge r64 (16 * i.val + k) (by omega)]
    exact hex0 _

theorem evalPure_simdAddhn2_8h (pc : BitVec 64) (rm rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdThreeDiff true false 1#2 rm 4#4 rn rd) rb =
      some (pc + 4#64,
        rb.writeVReg128 rd (simdAddhn2_8h (rb.readVReg128 rd) (rb.readVReg128 rn) (rb.readVReg128 rm))) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdThreeDiffPure?, evalSimdThreeDiff]
  simp (config := { decide := true }) only [↓reduceIte]
  refine some_writeVReg128_congr ?_
  rw [show List.range (64 / (8 <<< (1#2 : BitVec 2).toNat)) = [0, 1, 2, 3] from rfl]
  simp only [List.foldl, show (8 <<< (1#2 : BitVec 2).toNat) = 16 from rfl,
    show (1#64 <<< 16 - 1#64) = 0xffff#64 from rfl,
    Nat.zero_mul, Nat.one_mul, show 2 * 16 = 32 from rfl, show 3 * 16 = 48 from rfl]
  have gn (c : Nat) (hc : c < 4) :
      getSimdLane (rb.readVReg128 rn) 32 c = (lane32 (rb.readVReg128 rn) ⟨c, hc⟩).zeroExtend 128 :=
    shr_and32_eq_zext (rb.readVReg128 rn) ⟨c, hc⟩
  have gm (c : Nat) (hc : c < 4) :
      getSimdLane (rb.readVReg128 rm) 32 c = (lane32 (rb.readVReg128 rm) ⟨c, hc⟩).zeroExtend 128 :=
    shr_and32_eq_zext (rb.readVReg128 rm) ⟨c, hc⟩
  rw [gn 0 (by decide), gn 1 (by decide), gn 2 (by decide), gn 3 (by decide),
      gm 0 (by decide), gm 1 (by decide), gm 2 (by decide), gm 3 (by decide)]
  simp only [simdLaneUInt32_zext, addhn_narrow_eq]
  apply ext_lane16; intro i; rw [lane16_simdAddhn2_8h]
  by_cases hi4 : i.val < 4
  · simp only [hi4, ↓reduceDIte]
    have hlo : ∀ r64 : BitVec 64,
        lane16 (r64 ++ (rb.readVReg128 rd).truncate 64) i = lane16 (rb.readVReg128 rd) i := by
      intro r64; apply BitVec.eq_of_getLsbD_eq; intro k hk
      rw [lane16, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, BitVec.truncate_eq_setWidth,
          lane16, BitVec.getLsbD_extractLsb']
      simp [hk, show 16 * i.val + k < 64 by omega]
    exact hlo _
  · simp only [hi4, ↓reduceDIte]
    have hex : ∀ r64 : BitVec 64, lane16 (r64 ++ (rb.readVReg128 rd).truncate 64) i =
        r64.extractLsb' (16 * (i.val - 4)) 16 := by
      intro r64; apply BitVec.eq_of_getLsbD_eq; intro k hk
      rw [lane16, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
      simp [hk, show ¬ (16 * i.val + k < 64) by omega,
        show 16 * i.val + k - 64 = 16 * (i.val - 4) + k by omega]
    rw [hex]; exact addhn_res64_lane16 (rb.readVReg128 rn) (rb.readVReg128 rm) ⟨i.val - 4, by omega⟩

/-! ## 4. Closed Modified-Immediate (`MOVI` / `MVNI` / `BIC #imm`) Bridges -/

/-- Recognized 128-bit `MOVI` / `MVNI` modified-immediate `(op, opc)` pairs (`immh = 0#4`). -/
@[expose] def isModImmConstOpc (op : Bool) (opc : BitVec 5) : Bool :=
  if !op then
    opc == 0#5 || opc == 4#5 || opc == 8#5 || opc == 12#5 ||
    opc == 16#5 || opc == 20#5 || opc == 24#5 || opc == 28#5
  else
    opc == 0#5 || opc == 4#5 || opc == 8#5 || opc == 12#5 ||
    opc == 16#5 || opc == 20#5 || opc == 24#5 || opc == 26#5 || opc == 28#5

/-- Closed 128-bit constant produced by `MOVI` / `MVNI` (`q = true`, `immh = 0#4`). -/
@[expose] def modImmConst128 (op : Bool) (immb : BitVec 3) (opc : BitVec 5) (rn : BitVec 5) :
    BitVec 128 :=
  let imm8 : BitVec 8 := immb ++ rn
  let cmode := opc.extractLsb' 1 4
  let d64 : BitVec 64 :=
    if !op && cmode == 0b1110#4 then
      imm8 ++ imm8 ++ imm8 ++ imm8 ++ imm8 ++ imm8 ++ imm8 ++ imm8
    else if op && cmode == 0b1110#4 then
      let b (i : Nat) : BitVec 8 := if imm8.getLsbD i then 0xff#8 else 0x00#8
      b 7 ++ b 6 ++ b 5 ++ b 4 ++ b 3 ++ b 2 ++ b 1 ++ b 0
    else if !op && (cmode &&& 0b1001#4) == 0b0000#4 then
      let sh := (cmode.extractLsb' 1 2).toNat * 8
      let w32 : BitVec 32 := (imm8.zeroExtend 32) <<< sh
      w32 ++ w32
    else if !op && (cmode &&& 0b1101#4) == 0b1000#4 then
      let sh := (cmode.extractLsb' 1 1).toNat * 8
      let h16 : BitVec 16 := (imm8.zeroExtend 16) <<< sh
      h16 ++ h16 ++ h16 ++ h16
    else
      let imm64 := advSimdExpandImm op cmode imm8
      if op then ~~~imm64 else imm64
  d64 ++ d64

theorem evalPure_simdModImm_const (pc : BitVec 64) (op : Bool) (immb : BitVec 3) (opc : BitVec 5)
    (rn rd : VReg) (rb : MachineRegs) (c128 : BitVec 128)
    (hopc : isModImmConstOpc op opc = true)
    (hc : modImmConst128 op immb opc rn = c128) :
    AtomSep.evalPureInstr? pc (.simdImmShift true op 0#4 immb opc rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd c128) := by
  subst hc
  cases op
  · have hcases : opc = 0#5 ∨ opc = 4#5 ∨ opc = 8#5 ∨ opc = 12#5 ∨
        opc = 16#5 ∨ opc = 20#5 ∨ opc = 24#5 ∨ opc = 28#5 := by
      clear * - hopc; revert opc hopc; decide
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · have hcases : opc = 0#5 ∨ opc = 4#5 ∨ opc = 8#5 ∨ opc = 12#5 ∨
        opc = 16#5 ∨ opc = 20#5 ∨ opc = 24#5 ∨ opc = 26#5 ∨ opc = 28#5 := by
      clear * - hopc; revert opc hopc; decide
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Recognized 128-bit `BIC #imm` modified-immediate `opc` values (`q = true`, `op = true`, `immh = 0#4`). -/
@[expose] def isModImmBicOpc (opc : BitVec 5) : Bool :=
  opc == 2#5 || opc == 6#5 || opc == 10#5 || opc == 14#5 || opc == 18#5 || opc == 22#5

/-- Closed 128-bit bitwise-AND mask produced by `BIC #imm` (`~~~imm64 ++ ~~~imm64`). -/
@[expose] def modImmBicMask128 (immb : BitVec 3) (opc : BitVec 5) (rn : BitVec 5) : BitVec 128 :=
  let d64 := ~~~(advSimdExpandImm true (opc.extractLsb' 1 4) (immb ++ rn))
  d64 ++ d64

theorem evalPure_simdModImm_bic128 (pc : BitVec 64) (immb : BitVec 3) (opc : BitVec 5)
    (rn rd : VReg) (rb : MachineRegs) (c128 : BitVec 128)
    (hopc : isModImmBicOpc opc = true)
    (hc : modImmBicMask128 immb opc rn = c128) :
    AtomSep.evalPureInstr? pc (.simdImmShift true true 0#4 immb opc rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (rb.readVReg128 rd &&& c128)) := by
  have hcases : opc = 2#5 ∨ opc = 6#5 ∨ opc = 10#5 ∨ opc = 14#5 ∨ opc = 18#5 ∨ opc = 22#5 := by
    clear * - hopc; revert opc hopc; decide
  subst hc
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

end LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdPerm
