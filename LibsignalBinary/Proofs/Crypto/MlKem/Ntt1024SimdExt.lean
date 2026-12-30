/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval

/-!
# Kyber-1024 AdvSIMD Table, Permute, Widening/Narrowing, & Element Move Bridges (`Ntt1024SimdExt`)

Closed-form `AtomSep.evalPureInstr?` bridges for `EXT.16B`, 1- and 2-register `TBL.16B`,
permutes (`TRN1`/`TRN2`, `UZP1`/`UZP2`, `ZIP1`/`ZIP2`), 3-diff widening/narrowing (`SMULL`,
`SMLAL`, `UMLAL`, `ADDHN`, `ADDHN2`), and element/GPR moves (`DUP`, `INS`, `UMOV`, `FMOV`)
(`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024SimdExt

open Arm64
open AtomSep (MachineRegs)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  lane8 lane16 lane32 lane64 pack16x8 pack8x16 pack4x32 pack2x64 dup8x16
  lane16_pack8x16 lane32_pack4x32 lane64_pack2x64 lane16_dup8x16
  ext_lane16 ext_lane32 fin8_cases fin4_cases
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdTbl16b simdExt16b
  simdTrn1_8h simdTrn2_8h simdTrn1_4s simdTrn2_4s
  simdUzp1_8h simdUzp2_8h simdZip1_8h simdZip2_8h
  simdSmull4s simdSmlal4s
  lane16_simdTrn1_8h lane16_simdTrn2_8h lane32_simdTrn1_4s lane32_simdTrn2_4s
  lane16_simdUzp1_8h lane16_simdUzp2_8h lane16_simdZip1_8h lane16_simdZip2_8h
)
open LibsignalBinary.Proofs.Crypto.MlKem.SimdEval (
  ext_lane64 getLsbD_0xffff_64 getLsbD_0xffffffffffffffff_128
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  simdUzp1_4s simdZip1_2d simdZip2_2d dup4x32 dup2x64
  simdIns8 simdIns16 simdIns32 simdIns64 simdTbl2_16b
  simdAddhn4h simdAddhn2_8h simdUmlal4s
  lane32_simdUzp1_4s lane64_simdZip1_2d lane64_simdZip2_2d
  lane32_dup4x32 lane64_dup2x64
  lane16_simdIns16 lane32_simdIns32 lane64_simdIns64
  lane16_simdAddhn4h lane16_simdAddhn2_8h lane32_simdUmlal4s
  pure_lane8_eq pure_lane16_eq pure_lane32_eq pure_lane64_eq
  mask16_getLsbD mask32_getLsbD lane32_foldl4 shr_and16_eq_zext shr_and32_eq_zext
  lane16_mapSimdLanes lane32_mapSimdLanes
  simdLaneSInt16_zext simdLaneUInt16_zext simdLaneUInt32_zext
)

private theorem some_writeVReg128_congr {pc : BitVec 64} {rb : MachineRegs} {rd : VReg}
    {u v : BitVec 128} (h : u = v) :
    (some (pc + 4#64, rb.writeVReg128 rd u) : Option (BitVec 64 × MachineRegs)) =
      some (pc + 4#64, rb.writeVReg128 rd v) := h ▸ rfl

private theorem getLsbD_append8_succ {m : Nat} (x : BitVec m) (a : BitVec 8) (n k : Nat) :
    (x ++ a).getLsbD (8 * (n + 1) + k) = x.getLsbD (8 * n + k) := by
  simp [BitVec.getLsbD_append, show ¬ (8 * (n + 1) + k < 8) by omega,
    show 8 * (n + 1) + k - 8 = 8 * n + k by omega]

private theorem getLsbD_append8_zero {m : Nat} (x : BitVec m) (a : BitVec 8) {k : Nat} (hk : k < 8) :
    (x ++ a).getLsbD k = a.getLsbD k := by
  simp [BitVec.getLsbD_append, hk]

set_option linter.unusedSimpArgs false in
private theorem lane8_pack16x8 (f : Fin 16 → BitVec 8) (j : Fin 16) :
    lane8 (pack16x8 f) j = f j := by
  rcases j with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n, hj⟩ <;> try omega
  all_goals
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    unfold pack16x8 lane8; rw [BitVec.getLsbD_extractLsb']
    simp only [hk, decide_true, Bool.true_and, getLsbD_append8_succ, Nat.mul_zero, Nat.zero_add]
    try rw [getLsbD_append8_zero _ _ hk]
    exact congrArg (fun v => v.getLsbD k) (congrArg f (Fin.ext rfl))

/-! ## 1. `EXT.16B`, `TBL.16B` (1-Reg), and `TBL.16B` (2-Reg) -/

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
  simp (config := { decide := true }) only [↓reduceIte]
  rw [AtomSep.evalSimdTblVal_tbl2]
  refine some_writeVReg128_congr ?_
  apply AtomSep.Pure.eq_of_lane8_eq; intro i hi
  rw [AtomSep.Pure.lane8_tbl2 _ _ _ hi, pure_lane8_eq _ ⟨i, hi⟩, pure_lane8_eq _ ⟨i, hi⟩]
  simp only [simdTbl2_16b, lane8_pack16x8]
  set k := (lane8 (rb.readVReg128 rm) ⟨i, hi⟩).toNat
  by_cases h16 : k < 16
  · simp only [h16, ↓reduceIte, ↓reduceDIte]
    exact pure_lane8_eq (rb.readVReg128 rn) ⟨k, h16⟩
  · by_cases h32 : k < 32
    · have hsub : k - 16 < 16 := by omega
      simp only [h16, h32, hsub, ↓reduceIte, ↓reduceDIte]
      exact pure_lane8_eq (rb.readVReg128 (rn + 1#5)) ⟨k - 16, hsub⟩
    · have hnsub : ¬ (k - 16 < 16) := by omega
      simp [h16, h32, hnsub]

/-! ## 2. Vector Permutes (`TRN1`, `TRN2`, `UZP1`, `UZP2`, `ZIP1`, `ZIP2`) -/

set_option linter.unusedSimpArgs false in
theorem evalPure_simdTrn1_8h (pc : BitVec 64) (rm rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdPermute true 1#2 rm 2#3 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdTrn1_8h (rb.readVReg128 rn) (rb.readVReg128 rm))) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdPermutePure?]
  simp (config := { decide := true }) only [↓reduceIte]; rw [AtomSep.evalSimdPermuteVal_trn1_8h]
  refine some_writeVReg128_congr ?_; apply AtomSep.Pure.eq_of_lane16_eq; intro i hi
  rw [AtomSep.Pure.lane16_trn1 _ _ hi, pure_lane16_eq (simdTrn1_8h _ _) ⟨i, hi⟩, lane16_simdTrn1_8h]
  by_cases hev : i % 2 = 0
  · simp only [hev, beq_self_eq_true, ↓reduceIte]
    rw [pure_lane16_eq (rb.readVReg128 rn) ⟨i, hi⟩]
    exact congrArg (lane16 (rb.readVReg128 rn)) (Fin.ext (by dsimp only; omega))
  · simp only [hev, beq_iff_eq, ↓reduceIte]
    rw [pure_lane16_eq (rb.readVReg128 rm) ⟨i - 1, by omega⟩]
    exact congrArg (lane16 (rb.readVReg128 rm)) (Fin.ext (by dsimp only; omega))

set_option linter.unusedSimpArgs false in
theorem evalPure_simdTrn2_8h (pc : BitVec 64) (rm rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdPermute true 1#2 rm 6#3 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdTrn2_8h (rb.readVReg128 rn) (rb.readVReg128 rm))) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdPermutePure?]
  simp (config := { decide := true }) only [↓reduceIte]; rw [AtomSep.evalSimdPermuteVal_trn2_8h]
  refine some_writeVReg128_congr ?_; apply AtomSep.Pure.eq_of_lane16_eq; intro i hi
  rw [AtomSep.Pure.lane16_trn2 _ _ hi, pure_lane16_eq (simdTrn2_8h _ _) ⟨i, hi⟩, lane16_simdTrn2_8h]
  by_cases hev : i % 2 = 0
  · simp only [hev, beq_self_eq_true, ↓reduceIte]
    rw [pure_lane16_eq (rb.readVReg128 rn) ⟨i + 1, by omega⟩]
    exact congrArg (lane16 (rb.readVReg128 rn)) (Fin.ext (by dsimp only; omega))
  · simp only [hev, beq_iff_eq, ↓reduceIte]
    rw [pure_lane16_eq (rb.readVReg128 rm) ⟨i, hi⟩]
    exact congrArg (lane16 (rb.readVReg128 rm)) (Fin.ext (by dsimp only; omega))

set_option linter.unusedSimpArgs false in
theorem evalPure_simdTrn1_4s (pc : BitVec 64) (rm rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdPermute true 2#2 rm 2#3 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdTrn1_4s (rb.readVReg128 rn) (rb.readVReg128 rm))) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdPermutePure?]
  simp (config := { decide := true }) only [↓reduceIte]; rw [AtomSep.evalSimdPermuteVal_trn1_4s]
  refine some_writeVReg128_congr ?_; apply AtomSep.Pure.eq_of_lane32_eq; intro i hi
  rw [AtomSep.Pure.lane32_trn1 _ _ hi, pure_lane32_eq (simdTrn1_4s _ _) ⟨i, hi⟩, lane32_simdTrn1_4s]
  by_cases hev : i % 2 = 0
  · simp only [hev, beq_self_eq_true, ↓reduceIte]
    rw [pure_lane32_eq (rb.readVReg128 rn) ⟨i, hi⟩]
    exact congrArg (lane32 (rb.readVReg128 rn)) (Fin.ext (by dsimp only; omega))
  · simp only [hev, beq_iff_eq, ↓reduceIte]
    rw [pure_lane32_eq (rb.readVReg128 rm) ⟨i - 1, by omega⟩]
    exact congrArg (lane32 (rb.readVReg128 rm)) (Fin.ext (by dsimp only; omega))

set_option linter.unusedSimpArgs false in
theorem evalPure_simdTrn2_4s (pc : BitVec 64) (rm rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdPermute true 2#2 rm 6#3 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdTrn2_4s (rb.readVReg128 rn) (rb.readVReg128 rm))) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdPermutePure?]
  simp (config := { decide := true }) only [↓reduceIte]; rw [AtomSep.evalSimdPermuteVal_trn2_4s]
  refine some_writeVReg128_congr ?_; apply AtomSep.Pure.eq_of_lane32_eq; intro i hi
  rw [AtomSep.Pure.lane32_trn2 _ _ hi, pure_lane32_eq (simdTrn2_4s _ _) ⟨i, hi⟩, lane32_simdTrn2_4s]
  by_cases hev : i % 2 = 0
  · simp only [hev, beq_self_eq_true, ↓reduceIte]
    rw [pure_lane32_eq (rb.readVReg128 rn) ⟨i + 1, by omega⟩]
    exact congrArg (lane32 (rb.readVReg128 rn)) (Fin.ext (by dsimp only; omega))
  · simp only [hev, beq_iff_eq, ↓reduceIte]
    rw [pure_lane32_eq (rb.readVReg128 rm) ⟨i, hi⟩]
    exact congrArg (lane32 (rb.readVReg128 rm)) (Fin.ext (by dsimp only; omega))

theorem evalPure_simdUzp1_8h (pc : BitVec 64) (rm rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdPermute true 1#2 rm 1#3 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdUzp1_8h (rb.readVReg128 rn) (rb.readVReg128 rm))) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdPermutePure?]
  simp (config := { decide := true }) only [↓reduceIte]; rw [AtomSep.evalSimdPermuteVal_uzp1_8h]
  refine some_writeVReg128_congr ?_; apply AtomSep.Pure.eq_of_lane16_eq; intro i hi
  rw [AtomSep.Pure.lane16_uzp1 _ _ hi, pure_lane16_eq _ ⟨i, hi⟩, lane16_simdUzp1_8h]
  by_cases h4 : i < 4
  · simp only [h4, ↓reduceIte, ↓reduceDIte]
    exact pure_lane16_eq (rb.readVReg128 rn) ⟨2 * i, by omega⟩
  · simp only [h4, ↓reduceIte, ↓reduceDIte]
    exact pure_lane16_eq (rb.readVReg128 rm) ⟨2 * (i - 4), by omega⟩

theorem evalPure_simdUzp2_8h (pc : BitVec 64) (rm rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdPermute true 1#2 rm 5#3 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdUzp2_8h (rb.readVReg128 rn) (rb.readVReg128 rm))) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdPermutePure?]
  simp (config := { decide := true }) only [↓reduceIte]; rw [AtomSep.evalSimdPermuteVal_uzp2_8h]
  refine some_writeVReg128_congr ?_; apply AtomSep.Pure.eq_of_lane16_eq; intro i hi
  rw [AtomSep.Pure.lane16_uzp2 _ _ hi, pure_lane16_eq _ ⟨i, hi⟩, lane16_simdUzp2_8h]
  by_cases h4 : i < 4
  · simp only [h4, ↓reduceIte, ↓reduceDIte]
    exact pure_lane16_eq (rb.readVReg128 rn) ⟨2 * i + 1, by omega⟩
  · simp only [h4, ↓reduceIte, ↓reduceDIte]
    exact pure_lane16_eq (rb.readVReg128 rm) ⟨2 * (i - 4) + 1, by omega⟩

theorem evalPure_simdUzp1_4s (pc : BitVec 64) (rm rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdPermute true 2#2 rm 1#3 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdUzp1_4s (rb.readVReg128 rn) (rb.readVReg128 rm))) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdPermutePure?]
  simp (config := { decide := true }) only [↓reduceIte]; rw [AtomSep.evalSimdPermuteVal_uzp1_4s]
  refine some_writeVReg128_congr ?_; apply AtomSep.Pure.eq_of_lane32_eq; intro i hi
  rw [AtomSep.Pure.lane32_uzp1 _ _ hi, pure_lane32_eq _ ⟨i, hi⟩, lane32_simdUzp1_4s]
  by_cases h2 : i < 2
  · simp only [h2, ↓reduceIte, ↓reduceDIte]
    exact pure_lane32_eq (rb.readVReg128 rn) ⟨2 * i, by omega⟩
  · simp only [h2, ↓reduceIte, ↓reduceDIte]
    exact pure_lane32_eq (rb.readVReg128 rm) ⟨2 * (i - 2), by omega⟩

set_option linter.unusedSimpArgs false in
theorem evalPure_simdZip1_8h (pc : BitVec 64) (rm rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdPermute true 1#2 rm 3#3 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdZip1_8h (rb.readVReg128 rn) (rb.readVReg128 rm))) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdPermutePure?]
  simp (config := { decide := true }) only [↓reduceIte]; rw [AtomSep.evalSimdPermuteVal_zip1_8h]
  refine some_writeVReg128_congr ?_; apply AtomSep.Pure.eq_of_lane16_eq; intro i hi
  rw [AtomSep.Pure.lane16_zip1 _ _ hi, pure_lane16_eq (simdZip1_8h _ _) ⟨i, hi⟩, lane16_simdZip1_8h]
  by_cases hev : i % 2 = 0
  · simp only [hev, beq_self_eq_true, ↓reduceIte]
    exact pure_lane16_eq (rb.readVReg128 rn) ⟨i / 2, by omega⟩
  · simp only [hev, beq_iff_eq, ↓reduceIte]
    exact pure_lane16_eq (rb.readVReg128 rm) ⟨i / 2, by omega⟩

set_option linter.unusedSimpArgs false in
theorem evalPure_simdZip2_8h (pc : BitVec 64) (rm rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdPermute true 1#2 rm 7#3 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdZip2_8h (rb.readVReg128 rn) (rb.readVReg128 rm))) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdPermutePure?]
  simp (config := { decide := true }) only [↓reduceIte]; rw [AtomSep.evalSimdPermuteVal_zip2_8h]
  refine some_writeVReg128_congr ?_; apply AtomSep.Pure.eq_of_lane16_eq; intro i hi
  rw [AtomSep.Pure.lane16_zip2 _ _ hi, pure_lane16_eq (simdZip2_8h _ _) ⟨i, hi⟩, lane16_simdZip2_8h]
  by_cases hev : i % 2 = 0
  · simp only [hev, beq_self_eq_true, ↓reduceIte]
    exact pure_lane16_eq (rb.readVReg128 rn) ⟨4 + i / 2, by omega⟩
  · simp only [hev, beq_iff_eq, ↓reduceIte]
    exact pure_lane16_eq (rb.readVReg128 rm) ⟨4 + i / 2, by omega⟩

theorem evalPure_simdZip1_2d (pc : BitVec 64) (rm rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdPermute true 3#2 rm 3#3 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdZip1_2d (rb.readVReg128 rn) (rb.readVReg128 rm))) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdPermutePure?]
  simp (config := { decide := true }) only [↓reduceIte]; rw [AtomSep.evalSimdPermuteVal_zip1_2d]
  refine some_writeVReg128_congr ?_; apply AtomSep.Pure.eq_of_lane64_eq; intro i hi
  rw [AtomSep.Pure.lane64_zip1 _ _ hi, pure_lane64_eq _ ⟨i, hi⟩, lane64_simdZip1_2d]
  rcases i with _ | _ | i <;> try omega
  all_goals exact pure_lane64_eq _ ⟨0, by decide⟩

theorem evalPure_simdZip2_2d (pc : BitVec 64) (rm rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdPermute true 3#2 rm 7#3 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdZip2_2d (rb.readVReg128 rn) (rb.readVReg128 rm))) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdPermutePure?]
  simp (config := { decide := true }) only [↓reduceIte]; rw [AtomSep.evalSimdPermuteVal_zip2_2d]
  refine some_writeVReg128_congr ?_; apply AtomSep.Pure.eq_of_lane64_eq; intro i hi
  rw [AtomSep.Pure.lane64_zip2 _ _ hi, pure_lane64_eq _ ⟨i, hi⟩, lane64_simdZip2_2d]
  rcases i with _ | _ | i <;> try omega
  all_goals exact pure_lane64_eq _ ⟨1, by decide⟩

/-! ## 3. Widening & Narrowing 3-Diff (`SMULL`, `SMLAL`, `UMLAL`, `ADDHN`, `ADDHN2`) -/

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

theorem evalPure_simdUmlal4s (pc : BitVec 64) (q : Bool) (rm rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdThreeDiff q true 1#2 rm 8#4 rn rd) rb =
      some (pc + 4#64,
        rb.writeVReg128 rd (simdUmlal4s q (rb.readVReg128 rd) (rb.readVReg128 rn) (rb.readVReg128 rm))) := by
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
        simdLaneUInt 32 (getSimdLane (rb.readVReg128 rd) 32 e) +
        simdLaneUInt 16 (getSimdLane (if q then rb.readVReg128 rn >>> 64 else rb.readVReg128 rn) 16 e) *
        simdLaneUInt 16 (getSimdLane (if q then rb.readVReg128 rm >>> 64 else rb.readVReg128 rm) 16 e)) <<< (e * 32))) 0#128 =
      (List.range 4).foldl (fun acc e => acc ||| (((intToSimdLane 32 (
        simdLaneUInt 32 (getSimdLane (rb.readVReg128 rd) 32 e) +
        simdLaneUInt 16 (getSimdLane (if q then rb.readVReg128 rn >>> 64 else rb.readVReg128 rn) 16 e) *
        simdLaneUInt 16 (getSimdLane (if q then rb.readVReg128 rm >>> 64 else rb.readVReg128 rm) 16 e))) &&& 0xffffffff#128) <<< (e * 32))) 0#128 := by
    congr 1; funext acc e; simp [intToSimdLane, BitVec.and_assoc]
  have hget32 : getSimdLane (rb.readVReg128 rd) 32 i.val = (lane32 (rb.readVReg128 rd) i).zeroExtend 128 :=
    shr_and32_eq_zext (rb.readVReg128 rd) i
  rw [hf, lane32_foldl4, setWidth32_intToSimdLane, hget32,
      getSimdLane16_half q (rb.readVReg128 rn) i, getSimdLane16_half q (rb.readVReg128 rm) i,
      simdLaneUInt32_zext, simdLaneUInt16_zext, simdLaneUInt16_zext]
  simp only [simdUmlal4s, lane32_pack4x32]
  apply BitVec.eq_of_toNat_eq
  set d := lane32 (rb.readVReg128 rd) i
  set idx : Fin 8 := if q then ⟨4 + i.val, by omega⟩ else ⟨i.val, by omega⟩
  set a := lane16 (rb.readVReg128 rn) idx
  set b := lane16 (rb.readVReg128 rm) idx
  have hcast : BitVec.ofInt 32 ((d.toNat : Int) + (a.toNat : Int) * (b.toNat : Int)) =
      BitVec.ofNat 32 (d.toNat + a.toNat * b.toNat) := by
    change BitVec.ofInt 32 (Int.ofNat (d.toNat + a.toNat * b.toNat)) = _
    rfl
  have ha32 : a.toNat < 2 ^ 32 := Nat.lt_trans a.isLt (by decide)
  have hb32 : b.toNat < 2 ^ 32 := Nat.lt_trans b.isLt (by decide)
  have hab32 : a.toNat * b.toNat < 2 ^ 32 := by
    change a.toNat * b.toNat < 2 ^ 16 * 2 ^ 16
    exact Nat.mul_lt_mul'' a.isLt b.isLt
  rw [hcast, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_mul,
      BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt ha32, Nat.mod_eq_of_lt hb32, Nat.mod_eq_of_lt hab32]

private theorem getSimdLane32_val (v : BitVec 128) (c : Fin 4) :
    getSimdLane v 32 c.val = (lane32 v c).zeroExtend 128 :=
  shr_and32_eq_zext v c

private theorem addhn_narrow_eq (a b : BitVec 32) :
    (((intToSimdLane 32 ((a.toNat : Int) + (b.toNat : Int) + 0) >>> 16).truncate 64) &&& 0xffff#64) =
      (((a + b) >>> 16).truncate 16).zeroExtend 64 := by
  have hint : intToSimdLane 32 ((a.toNat : Int) + (b.toNat : Int) + 0) = (a + b).zeroExtend 128 := by
    have hof : BitVec.ofInt 128 ((a.toNat : Int) + (b.toNat : Int) + 0) =
        BitVec.ofNat 128 (a.toNat + b.toNat) := by
      change BitVec.ofInt 128 (Int.ofNat (a.toNat + b.toNat)) = _; rfl
    dsimp only [intToSimdLane]; rw [hof, show ((1#128 <<< 32) - 1#128) = 0xffffffff#128 from rfl]
    apply BitVec.eq_of_toNat_eq
    have hand : (BitVec.ofNat 128 (a.toNat + b.toNat) &&& 0xffffffff#128).toNat =
        (a.toNat + b.toNat) % 2 ^ 32 := by
      rw [BitVec.toNat_and, BitVec.toNat_ofNat, show (0xffffffff#128).toNat = 2 ^ 32 - 1 from rfl,
          Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (by decide)]
    rw [hand, BitVec.toNat_setWidth, BitVec.toNat_add,
        Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))]
  rw [hint]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_and, getLsbD_0xffff_64, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth]
  by_cases hk16 : k < 16
  · simp [BitVec.truncate_eq_setWidth, BitVec.zeroExtend, hk, hk16,
      show 16 + k < 32 by omega, show 16 + k < 128 by omega]
  · simp [BitVec.truncate_eq_setWidth, BitVec.zeroExtend, hk, hk16]

set_option linter.unusedSimpArgs false in
theorem evalPure_simdAddhn4h (pc : BitVec 64) (rm rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdThreeDiff false false 1#2 rm 4#4 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdAddhn4h (rb.readVReg128 rn) (rb.readVReg128 rm))) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdThreeDiffPure?, evalSimdThreeDiff]
  simp (config := { decide := true }) only [↓reduceIte]
  refine some_writeVReg128_congr ?_
  rw [show 64 / (8 <<< (1#2 : BitVec 2).toNat) = 4 from rfl,
      show 2 * (8 <<< (1#2 : BitVec 2).toNat) = 32 from rfl,
      show (8 <<< (1#2 : BitVec 2).toNat) = 16 from rfl,
      show List.range 4 = [0, 1, 2, 3] from rfl]
  simp only [List.foldl, Nat.zero_mul, Nat.one_mul, show 2 * 16 = 32 from rfl,
    show 3 * 16 = 48 from rfl, BitVec.shiftLeft_zero, BitVec.zero_or,
    show (1#64 <<< 16 - 1#64) = 0xffff#64 from rfl,
    getSimdLane32_val (rb.readVReg128 rn) ⟨0, by decide⟩, getSimdLane32_val (rb.readVReg128 rn) ⟨1, by decide⟩,
    getSimdLane32_val (rb.readVReg128 rn) ⟨2, by decide⟩, getSimdLane32_val (rb.readVReg128 rn) ⟨3, by decide⟩,
    getSimdLane32_val (rb.readVReg128 rm) ⟨0, by decide⟩, getSimdLane32_val (rb.readVReg128 rm) ⟨1, by decide⟩,
    getSimdLane32_val (rb.readVReg128 rm) ⟨2, by decide⟩, getSimdLane32_val (rb.readVReg128 rm) ⟨3, by decide⟩,
    simdLaneUInt32_zext, addhn_narrow_eq]
  have hge16 : ∀ (u : BitVec 16) (m : Nat), 16 ≤ m → u.getLsbD m = false :=
    fun u m hm => BitVec.getLsbD_of_ge u m hm
  apply ext_lane16; intro i; rw [lane16_simdAddhn4h]
  induction i using fin8_cases <;> (
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    unfold lane16; rw [BitVec.getLsbD_extractLsb']
    try simp only [Nat.reduceMul, Nat.reduceAdd, ↓reduceDIte]
    simp [BitVec.zeroExtend, hk, show k < 32 by omega, show k < 48 by omega,
      show k < 64 by omega, show k < 128 by omega,
      show ¬ (16 + k < 16) by omega, show 16 + k < 32 by omega, show 16 + k < 48 by omega,
      show 16 + k < 64 by omega, show 16 + k < 128 by omega,
      show ¬ (32 + k < 16) by omega, show ¬ (32 + k < 32) by omega, show 32 + k < 48 by omega,
      show 32 + k < 64 by omega, show 32 + k < 128 by omega,
      show ¬ (48 + k < 16) by omega, show ¬ (48 + k < 32) by omega, show ¬ (48 + k < 48) by omega,
      show 48 + k < 64 by omega, show 48 + k < 128 by omega,
      show 64 + k < 128 by omega, show ¬ (80 + k < 64) by omega, show 80 + k < 128 by omega,
      show ¬ (96 + k < 64) by omega, show 96 + k < 128 by omega,
      show ¬ (112 + k < 64) by omega, show 112 + k < 128 by omega,
      show 32 + k - 16 = 16 + k by omega, show 48 + k - 16 = 32 + k by omega,
      show 48 + k - 32 = 16 + k by omega,
      hge16 _ (32 + k) (by omega), hge16 _ (48 + k) (by omega), hge16 _ (64 + k) (by omega),
      hge16 _ (80 + k) (by omega), hge16 _ (96 + k) (by omega), hge16 _ (112 + k) (by omega)]
  )

set_option linter.unusedSimpArgs false in
theorem evalPure_simdAddhn2_8h (pc : BitVec 64) (rm rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdThreeDiff true false 1#2 rm 4#4 rn rd) rb =
      some (pc + 4#64,
        rb.writeVReg128 rd (simdAddhn2_8h (rb.readVReg128 rd) (rb.readVReg128 rn) (rb.readVReg128 rm))) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdThreeDiffPure?, evalSimdThreeDiff]
  simp (config := { decide := true }) only [↓reduceIte]
  refine some_writeVReg128_congr ?_
  rw [show 64 / (8 <<< (1#2 : BitVec 2).toNat) = 4 from rfl,
      show 2 * (8 <<< (1#2 : BitVec 2).toNat) = 32 from rfl,
      show (8 <<< (1#2 : BitVec 2).toNat) = 16 from rfl,
      show List.range 4 = [0, 1, 2, 3] from rfl]
  simp only [List.foldl, Nat.zero_mul, Nat.one_mul, show 2 * 16 = 32 from rfl,
    show 3 * 16 = 48 from rfl, BitVec.shiftLeft_zero, BitVec.zero_or,
    show (1#64 <<< 16 - 1#64) = 0xffff#64 from rfl,
    getSimdLane32_val (rb.readVReg128 rn) ⟨0, by decide⟩, getSimdLane32_val (rb.readVReg128 rn) ⟨1, by decide⟩,
    getSimdLane32_val (rb.readVReg128 rn) ⟨2, by decide⟩, getSimdLane32_val (rb.readVReg128 rn) ⟨3, by decide⟩,
    getSimdLane32_val (rb.readVReg128 rm) ⟨0, by decide⟩, getSimdLane32_val (rb.readVReg128 rm) ⟨1, by decide⟩,
    getSimdLane32_val (rb.readVReg128 rm) ⟨2, by decide⟩, getSimdLane32_val (rb.readVReg128 rm) ⟨3, by decide⟩,
    simdLaneUInt32_zext, addhn_narrow_eq]
  have hge16 : ∀ (u : BitVec 16) (m : Nat), 16 ≤ m → u.getLsbD m = false :=
    fun u m hm => BitVec.getLsbD_of_ge u m hm
  apply ext_lane16; intro i; rw [lane16_simdAddhn2_8h]
  induction i using fin8_cases <;> (
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    unfold lane16; rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    try simp only [Nat.reduceMul, Nat.reduceAdd, ↓reduceDIte]
    try rw [BitVec.getLsbD_extractLsb']
    simp [BitVec.truncate_eq_setWidth, BitVec.zeroExtend, hk,
      show k < 32 by omega, show k < 48 by omega, show k < 64 by omega, show k < 128 by omega,
      show 16 + k < 32 by omega, show 16 + k < 48 by omega,
      show 16 + k < 64 by omega, show 16 + k < 128 by omega,
      show 32 + k < 48 by omega, show 32 + k < 64 by omega, show 32 + k < 128 by omega,
      show 48 + k < 64 by omega, show 48 + k < 128 by omega,
      show ¬ (64 + k < 64) by omega, show 64 + k < 128 by omega, show 64 + k - 64 = k by omega,
      show ¬ (80 + k < 64) by omega, show 80 + k < 128 by omega, show 80 + k - 64 = 16 + k by omega,
      show ¬ (96 + k < 64) by omega, show 96 + k < 128 by omega, show 96 + k - 64 = 32 + k by omega,
      show ¬ (112 + k < 64) by omega, show 112 + k < 128 by omega, show 112 + k - 64 = 48 + k by omega,
      show ¬ (16 + k < 16) by omega, show ¬ (32 + k < 16) by omega, show ¬ (32 + k < 32) by omega,
      show ¬ (48 + k < 16) by omega, show ¬ (48 + k < 32) by omega, show ¬ (48 + k < 48) by omega,
      show 32 + k - 16 = 16 + k by omega, show 48 + k - 16 = 32 + k by omega,
      show 48 + k - 32 = 16 + k by omega,
      hge16 _ (32 + k) (by omega), hge16 _ (48 + k) (by omega)]
  )

/-! ## 4. `DUP`, `INS`, `UMOV`, and `FMOV` Element/GPR Moves -/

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

theorem evalPure_dup2d_d0 (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdInsDup true false 8#5 0#4 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (dup2x64 (lane64 (rb.readVReg128 rn) 0))) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdInsDupPure?]
  simp (config := { decide := true }) only [↓reduceIte]
  refine some_writeVReg128_congr ?_
  have hm : mapSimdLanes true 64 0#128 (fun _ => getSimdLane (rb.readVReg128 rn) 64 0) =
      (List.range 2).foldl (fun acc i => acc ||| ((getSimdLane (rb.readVReg128 rn) 64 0 &&&
        0xffffffffffffffff#128) <<< (i * 64))) 0#128 := by
    dsimp only [mapSimdLanes]; simp only [Std.Legacy.Range.forIn_eq_forIn_range']; rfl
  rw [show (8#5 : BitVec 5).toNat >>> 4 = 0 from rfl, hm, show List.range 2 = [0, 1] from rfl]
  simp only [List.foldl, getSimdLane, Nat.zero_mul, Nat.one_mul, BitVec.ushiftRight_zero,
    BitVec.shiftLeft_zero, BitVec.zero_or, show (1#128 <<< 64 - 1#128) = 0xffffffffffffffff#128 from rfl]
  apply ext_lane64 <;> {
    rw [lane64_dup2x64]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp [-BitVec.getLsbD_eq_getElem, lane64, hk, show k < 128 by omega,
      show 64 + k < 128 by omega, show ¬ (64 + k < 64) by omega]
  }

theorem evalPure_dup2d_d1 (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdInsDup true false 24#5 0#4 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (dup2x64 (lane64 (rb.readVReg128 rn) 1))) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdInsDupPure?]
  simp (config := { decide := true }) only [↓reduceIte]
  refine some_writeVReg128_congr ?_
  have hm : mapSimdLanes true 64 0#128 (fun _ => getSimdLane (rb.readVReg128 rn) 64 1) =
      (List.range 2).foldl (fun acc i => acc ||| ((getSimdLane (rb.readVReg128 rn) 64 1 &&&
        0xffffffffffffffff#128) <<< (i * 64))) 0#128 := by
    dsimp only [mapSimdLanes]; simp only [Std.Legacy.Range.forIn_eq_forIn_range']; rfl
  rw [show (24#5 : BitVec 5).toNat >>> 4 = 1 from rfl, hm, show List.range 2 = [0, 1] from rfl]
  simp only [List.foldl, getSimdLane, Nat.zero_mul, Nat.one_mul,
    BitVec.shiftLeft_zero, BitVec.zero_or, show (1#128 <<< 64 - 1#128) = 0xffffffffffffffff#128 from rfl]
  apply ext_lane64 <;> {
    rw [lane64_dup2x64]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp [-BitVec.getLsbD_eq_getElem, lane64, hk, show k < 128 by omega,
      show 64 + k < 128 by omega, show ¬ (64 + k < 64) by omega]
  }

theorem evalPure_dupScalar_d1 (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdDupScalar 24#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd ((lane64 (rb.readVReg128 rn) 1).zeroExtend 128)) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdDupScalarPure?, evalSimdDupScalar]
  simp (config := { decide := true }) only [↓reduceIte]
  refine some_writeVReg128_congr ?_
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [getSimdLane, show (24#5 : BitVec 5).toNat >>> 4 = 1 from rfl, Nat.one_mul,
      show ((1#128 <<< 64) - 1#128) = 0xffffffffffffffff#128 from rfl,
      BitVec.getLsbD_and, getLsbD_0xffffffffffffffff_128, BitVec.getLsbD_ushiftRight]
  by_cases hk64 : k < 64
  · simp [lane64, BitVec.zeroExtend, hk, hk64]
  · simp [BitVec.zeroExtend, hk, hk64]
    exact BitVec.getLsbD_of_ge _ k (by omega)

private theorem ins_h_mask_eq (vd : BitVec 128) (w : BitVec 64) (c : Fin 8) :
    ((vd &&& ~~~(((1#128 <<< 16) - 1#128) <<< (c.val * 16))) |||
      (((w.zeroExtend 128) &&& ((1#128 <<< 16) - 1#128)) <<< (c.val * 16))) =
      simdIns16 vd c.val (w.truncate 16) := by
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
    · simp only [hne, ↓reduceIte, BitVec.getLsbD_extractLsb']; simp [hk, hb128, hlt]
    · have hge16 : ¬ (16 * i.val + k - c.val * 16 < 16) := by omega
      simp only [hne, ↓reduceIte, BitVec.getLsbD_extractLsb']; simp [hk, hb128, hlt, hge16]

theorem evalPure_ins_h (pc : BitVec 64) (imm5 : BitVec 5) (rn rd : VReg) (rb : MachineRegs)
    (c : Fin 8) (himm : imm5 = BitVec.ofNat 5 (4 * c.val + 2)) :
    AtomSep.evalPureInstr? pc (.simdInsDup true false imm5 3#4 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd
        (simdIns16 (rb.readVReg128 rd) c.val ((rb.readReg64 (Reg.fromZRBits rn)).truncate 16))) := by
  subst himm
  rcases c with ⟨_ | _ | _ | _ | _ | _ | _ | _ | n, hc⟩ <;> try omega
  · change AtomSep.evalPureInstr? pc (.simdInsDup true false 2#5 3#4 rn rd) rb = _
    dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdInsDupPure?]
    simp (config := { decide := true }) only [↓reduceIte]
    exact some_writeVReg128_congr (ins_h_mask_eq (rb.readVReg128 rd) (rb.readReg64 (Reg.fromZRBits rn)) ⟨0, by decide⟩)
  · change AtomSep.evalPureInstr? pc (.simdInsDup true false 6#5 3#4 rn rd) rb = _
    dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdInsDupPure?]
    simp (config := { decide := true }) only [↓reduceIte]
    exact some_writeVReg128_congr (ins_h_mask_eq (rb.readVReg128 rd) (rb.readReg64 (Reg.fromZRBits rn)) ⟨1, by decide⟩)
  · change AtomSep.evalPureInstr? pc (.simdInsDup true false 10#5 3#4 rn rd) rb = _
    dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdInsDupPure?]
    simp (config := { decide := true }) only [↓reduceIte]
    exact some_writeVReg128_congr (ins_h_mask_eq (rb.readVReg128 rd) (rb.readReg64 (Reg.fromZRBits rn)) ⟨2, by decide⟩)
  · change AtomSep.evalPureInstr? pc (.simdInsDup true false 14#5 3#4 rn rd) rb = _
    dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdInsDupPure?]
    simp (config := { decide := true }) only [↓reduceIte]
    exact some_writeVReg128_congr (ins_h_mask_eq (rb.readVReg128 rd) (rb.readReg64 (Reg.fromZRBits rn)) ⟨3, by decide⟩)
  · change AtomSep.evalPureInstr? pc (.simdInsDup true false 18#5 3#4 rn rd) rb = _
    dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdInsDupPure?]
    simp (config := { decide := true }) only [↓reduceIte]
    exact some_writeVReg128_congr (ins_h_mask_eq (rb.readVReg128 rd) (rb.readReg64 (Reg.fromZRBits rn)) ⟨4, by decide⟩)
  · change AtomSep.evalPureInstr? pc (.simdInsDup true false 22#5 3#4 rn rd) rb = _
    dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdInsDupPure?]
    simp (config := { decide := true }) only [↓reduceIte]
    exact some_writeVReg128_congr (ins_h_mask_eq (rb.readVReg128 rd) (rb.readReg64 (Reg.fromZRBits rn)) ⟨5, by decide⟩)
  · change AtomSep.evalPureInstr? pc (.simdInsDup true false 26#5 3#4 rn rd) rb = _
    dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdInsDupPure?]
    simp (config := { decide := true }) only [↓reduceIte]
    exact some_writeVReg128_congr (ins_h_mask_eq (rb.readVReg128 rd) (rb.readReg64 (Reg.fromZRBits rn)) ⟨6, by decide⟩)
  · change AtomSep.evalPureInstr? pc (.simdInsDup true false 30#5 3#4 rn rd) rb = _
    dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdInsDupPure?]
    simp (config := { decide := true }) only [↓reduceIte]
    exact some_writeVReg128_congr (ins_h_mask_eq (rb.readVReg128 rd) (rb.readReg64 (Reg.fromZRBits rn)) ⟨7, by decide⟩)

set_option linter.unusedSimpArgs false in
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
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hk, decide_true, Bool.true_and,
    getLsbD_0xffffffffffffffff_128, Nat.zero_mul, BitVec.ushiftRight_zero]
  by_cases hk64 : k < 64 <;> simp [hk64, show k - 64 < 64 by omega]

set_option linter.unusedSimpArgs false in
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
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hk, decide_true, Bool.true_and,
    getLsbD_0xffffffffffffffff_128, Nat.one_mul]
  by_cases hk64 : k < 64
  · simp [hk64]
  · simp [hk64, show k - 64 < 64 by omega, show 64 + (k - 64) = k by omega]

set_option linter.unusedSimpArgs false in
theorem evalPure_ins_s1_s1 (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdInsDup true true 12#5 4#4 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd
        (simdIns32 (rb.readVReg128 rd) 1 (lane32 (rb.readVReg128 rn) 1))) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdInsDupPure?]
  simp (config := { decide := true }) only [↓reduceIte]
  refine some_writeVReg128_congr ?_; apply ext_lane32; intro i
  rw [lane32_simdIns32, getSimdLane, show ((1#128 <<< 32) - 1#128) = 0xffffffff#128 from rfl]
  induction i using fin4_cases <;> {
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    unfold lane32; rw [BitVec.getLsbD_extractLsb']
    simp only [Fin.val_zero, Fin.val_one, show (2 : Fin 4).val = 2 from rfl,
      show (3 : Fin 4).val = 3 from rfl, Nat.reduceMul, Nat.reduceAdd, ↓reduceIte,
      BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight, mask32_getLsbD, hk, decide_true, Bool.true_and]
    try rw [BitVec.getLsbD_extractLsb']
    simp [hk, show k < 32 by omega, show k < 128 by omega,
      show 32 + k < 128 by omega, show ¬ (32 + k < 32) by omega,
      show 64 + k < 128 by omega, show ¬ (64 + k < 32) by omega, show ¬ (64 + k - 32 < 32) by omega,
      show 96 + k < 128 by omega, show ¬ (96 + k < 32) by omega, show ¬ (96 + k - 32 < 32) by omega]
  }

set_option linter.unusedSimpArgs false in
theorem evalPure_ins_s3_s3 (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdInsDup true true 28#5 12#4 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd
        (simdIns32 (rb.readVReg128 rd) 3 (lane32 (rb.readVReg128 rn) 3))) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdInsDupPure?]
  simp (config := { decide := true }) only [↓reduceIte]
  refine some_writeVReg128_congr ?_; apply ext_lane32; intro i
  rw [lane32_simdIns32, getSimdLane, show ((1#128 <<< 32) - 1#128) = 0xffffffff#128 from rfl]
  induction i using fin4_cases <;> {
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    unfold lane32; rw [BitVec.getLsbD_extractLsb']
    simp only [Fin.val_zero, Fin.val_one, show (2 : Fin 4).val = 2 from rfl,
      show (3 : Fin 4).val = 3 from rfl, Nat.reduceMul, Nat.reduceAdd, ↓reduceIte,
      BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight, mask32_getLsbD, hk, decide_true, Bool.true_and]
    try rw [BitVec.getLsbD_extractLsb']
    simp [hk, show k < 96 by omega, show k < 128 by omega,
      show 32 + k < 96 by omega, show 32 + k < 128 by omega,
      show 64 + k < 96 by omega, show 64 + k < 128 by omega,
      show 96 + k < 128 by omega, show ¬ (96 + k < 96) by omega]
  }

set_option linter.unusedSimpArgs false in
theorem evalPure_umov_w_h (pc : BitVec 64) (imm5 : BitVec 5) (rn rd : VReg) (rb : MachineRegs)
    (c : Fin 8) (himm : imm5 = BitVec.ofNat 5 (4 * c.val + 2)) :
    AtomSep.evalPureInstr? pc (.simdInsDup false false imm5 7#4 rn rd) rb =
      some (pc + 4#64, rb.writeReg64 (Reg.fromZRBits rd) ((lane16 (rb.readVReg128 rn) c).zeroExtend 64)) := by
  subst himm
  induction c using fin8_cases <;> {
    dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdInsDupPure?, MachineRegs.writeReg]
    simp (config := { decide := true }) only [↓reduceIte]
    congr 2; congr 1
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [getSimdLane, show ((1#128 <<< 16) - 1#128) = 0xffff#128 from rfl]
    by_cases hk16 : k < 16
    · simp [lane16, BitVec.truncate_eq_setWidth, BitVec.zeroExtend, hk, hk16,
        show k < 32 by omega, show k < 64 by omega, show k < 128 by omega]
    · simp [BitVec.truncate_eq_setWidth, BitVec.zeroExtend, mask16_getLsbD, hk, hk16]
      exact BitVec.getLsbD_of_ge _ k (by omega)
  }

theorem evalPure_umov_x_d1 (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdInsDup true false 24#5 7#4 rn rd) rb =
      some (pc + 4#64, rb.writeReg64 (Reg.fromZRBits rd) (lane64 (rb.readVReg128 rn) 1)) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdInsDupPure?, MachineRegs.writeReg]
  simp (config := { decide := true }) only [↓reduceIte]
  congr 2; congr 1
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [getSimdLane, show ((1#128 <<< 64) - 1#128) = 0xffffffffffffffff#128 from rfl]
  simp [lane64, BitVec.truncate_eq_setWidth, hk, show k < 128 by omega]

theorem evalPure_fmov_s_w (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.fmovGprVec false 0#2 0#2 7#3 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (((rb.readReg64 (Reg.fromZRBits rn)).truncate 32).zeroExtend 128)) := rfl

theorem evalPure_fmov_w_s (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.fmovGprVec false 0#2 0#2 6#3 rn rd) rb =
      some (pc + 4#64, rb.writeReg64 (Reg.fromZRBits rd) (((rb.readVReg128 rn).truncate 32).zeroExtend 64)) := rfl

theorem evalPure_fmov_x_d (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.fmovGprVec true 1#2 0#2 6#3 rn rd) rb =
      some (pc + 4#64, rb.writeReg64 (Reg.fromZRBits rd) (lane64 (rb.readVReg128 rn) 0)) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalFmovGprVecPure?, MachineRegs.readVReg64]
  simp (config := { decide := true }) only [↓reduceIte]
  congr 2

end LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024SimdExt
