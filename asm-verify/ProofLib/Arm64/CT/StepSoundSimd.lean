/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.CT.StepSoundAlu

/-!
# Single-Step CT Soundness — Bitwise `FMOV` & AdvSIMD/Crypto (`ProofLib.Arm64.CT.StepSoundSimd`)

- **Layer / Role**: Untrusted AArch64 constant-time lifting metatheory (`prooflib-arm64`,
  `Role::Proof`, `0 TCB`).
- **Purpose**: Proves `StepCtOk` for bitwise GPR↔SIMD `FMOV (general)` and all constant-time
  AdvSIMD / Cryptographic Extension ALU instructions accepted by `checkInstr`.
-/

set_option autoImplicit false

public section

namespace ProofLib.Arm64.CT

open _root_.Arm64 _root_.Arm64.Process Specs.Dsl

private theorem p_true_of_check' {cov p : Bool} (h : ((!cov && !p) = true) → False) (hcov : cov = false) :
    p = true := by
  cases p <;> simp [hcov] at h ⊢

private theorem p_true_of_check_fpsr_cov {cov touches p : Bool}
    (h : (((!cov || touches) && !p) = true) → False) (hcov : cov = false) : p = true := by
  cases p <;> simp [hcov] at h ⊢

private theorem p_true_of_check_fpsr_touch {cov touches p : Bool}
    (h : (((!cov || touches) && !p) = true) → False) (ht : touches = true) : p = true := by
  cases p <;> simp [ht] at h ⊢

private theorem evalSimdImmShiftNonZeroExtSatFlags_eq_none (q op : Bool) (immh : BitVec 4)
    (immb : BitVec 3) (opc : BitVec 5) (vn : BitVec 128)
    (h : simdImmShiftTouchesFpsr q op immh opc = false) :
    evalSimdImmShiftNonZeroExtSatFlags q op immh immb opc vn = none := by
  simp only [simdImmShiftTouchesFpsr, Bool.or_eq_false_iff] at h
  rcases h with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  simp only [evalSimdImmShiftNonZeroExtSatFlags, h1, h2, h3, h4, Bool.false_eq_true, ↓reduceIte]

private theorem evalSimdThreeSameExtSatFlags_eq_none (q u : Bool) (size : BitVec 2)
    (opc : BitVec 5) (vn vm : BitVec 128)
    (h : simdThreeSameTouchesFpsr q size opc = false) :
    evalSimdThreeSameExtSatFlags q u size opc vn vm = none := by
  simp only [simdThreeSameTouchesFpsr, Bool.or_eq_false_iff] at h
  rcases h with ⟨⟨h1, h2⟩, h3⟩
  simp only [evalSimdThreeSameExtSatFlags, h1, h2, h3, Bool.false_eq_true, ↓reduceIte]

private theorem evalSimdTwoRegMiscExtSatFlags_eq_none (q u : Bool) (size : BitVec 2)
    (opc : BitVec 5) (vd vn : BitVec 128)
    (h : simdTwoRegMiscTouchesFpsr q u size opc = false) :
    evalSimdTwoRegMiscExtSatFlags q u size opc vd vn = none := by
  simp only [simdTwoRegMiscTouchesFpsr, Bool.or_eq_false_iff] at h
  rcases h with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  simp only [evalSimdTwoRegMiscExtSatFlags, h1, h2, h3, h4, Bool.false_eq_true, ↓reduceIte]

private theorem simdImmShiftDirectMovi_not_orrBic (op : Bool) (opc : BitVec 5)
    (h : simdImmShiftDirectMovi op opc = true) :
    ((opc.extractLsb' 1 4 &&& 0b1001#4) == 0b0001#4 ||
     (opc.extractLsb' 1 4 &&& 0b1101#4) == 0b1001#4) = false := by
  revert op opc h
  decide

private theorem writeReg32_both_simd {lr₁ lr₂ : BitVec 64} {abs : AbsState} {s₁ s₂ : State}
    (h : LowEqv lr₁ lr₂ abs s₁ s₂) (r : Reg) (isPub : Bool) (v₁ v₂ : BitVec 32)
    (hv : isPub = true → v₁ = v₂) :
    LowEqv lr₁ lr₂ (abs.setReg r isPub) (s₁.writeReg32 r v₁) (s₂.writeReg32 r v₂) :=
  h.writeReg64_both r isPub (v₁.zeroExtend 64) (v₂.zeroExtend 64) (fun hp => by rw [hv hp])

private theorem writeVReg32_both_simd {lr₁ lr₂ : BitVec 64} {abs : AbsState} {s₁ s₂ : State}
    (h : LowEqv lr₁ lr₂ abs s₁ s₂) (v : VReg) (isPub : Bool) (x₁ x₂ : BitVec 32)
    (hx : isPub = true → x₁ = x₂) :
    LowEqv lr₁ lr₂ (abs.setVreg v isPub) (s₁.writeVReg32 v x₁) (s₂.writeVReg32 v x₂) :=
  h.writeVReg128_both v isPub (x₁.zeroExtend 128) (x₂.zeroExtend 128) (fun hp => by rw [hx hp])

private theorem writeVReg64_both_simd {lr₁ lr₂ : BitVec 64} {abs : AbsState} {s₁ s₂ : State}
    (h : LowEqv lr₁ lr₂ abs s₁ s₂) (v : VReg) (isPub : Bool) (x₁ x₂ : BitVec 64)
    (hx : isPub = true → x₁ = x₂) :
    LowEqv lr₁ lr₂ (abs.setVreg v isPub) (s₁.writeVReg64 v x₁) (s₂.writeVReg64 v x₂) :=
  h.writeVReg128_both v isPub (x₁.zeroExtend 128) (x₂.zeroExtend 128) (fun hp => by rw [hx hp])

private theorem readVReg32_eq {lr₁ lr₂ : BitVec 64} {abs : AbsState} {s₁ s₂ : State}
    (h : LowEqv lr₁ lr₂ abs s₁ s₂) {v : VReg} (hv : abs.isVregPub v = true) :
    s₁.readVReg32 v = s₂.readVReg32 v := by
  simp [CpuState.readVReg32, h.readVReg128_eq hv]

private theorem readVReg64_eq {lr₁ lr₂ : BitVec 64} {abs : AbsState} {s₁ s₂ : State}
    (h : LowEqv lr₁ lr₂ abs s₁ s₂) {v : VReg} (hv : abs.isVregPub v = true) :
    s₁.readVReg64 v = s₂.readVReg64 v := by
  simp [CpuState.readVReg64, h.readVReg128_eq hv]

theorem checkInstr_sound_simd {model : LeakageModel} {prog : Program}
    {lr₁ lr₂ : BitVec 64} {abs : AbsState} {s₁ s₂ : State}
    {inst : Instr} {eff : InstrEffect}
    (h : LowEqv lr₁ lr₂ abs s₁ s₂)
    (hf₁ : prog.fetchState s₁ = some inst)
    (hf₂ : prog.fetchState s₂ = some inst)
    (hrun₁ : (execInstPure inst s₁).status = .Running)
    (hrun₂ : (execInstPure inst s₂).status = .Running)
    (hchk : checkInstr model abs inst = some eff) :
    match inst with
    | .fmovGprVec .. | .simdInsDup .. | .simdImmShift .. | .simdThreeSame ..
    | .simdTwoRegMisc .. | .simdAcrossLanes .. | .simdPermute .. | .simdExt ..
    | .simdAddpScalar .. | .simdDupScalar .. | .simdShlScalar .. | .simdPmull ..
    | .simdThreeDiff .. | .aes .. | .cryptoSha2Reg .. | .cryptoSha3Reg ..
    | .cryptoSha512Reg2 .. | .cryptoSha512Reg3 .. | .cryptoSha3FourReg ..
    | .cryptoXar .. =>
      StepCtOk model prog lr₁ lr₂ inst eff s₁ s₂
    | _ => True := by
  cases inst with
  | fmovGprVec sf ftype rmode opcode rn rd =>
    simp only [checkInstr] at hchk
    by_cases hbw : fmovGprVecIsBitwise sf ftype rmode opcode = true
    · simp only [hbw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
      have hb₁ : instEffectsBase s₁ (execInstPure (.fmovGprVec sf ftype rmode opcode rn rd) s₁)
          (.fmovGprVec sf ftype rmode opcode rn rd) = [] := by
        simp [instEffectsBase, hbw]
      have hb₂ : instEffectsBase s₂ (execInstPure (.fmovGprVec sf ftype rmode opcode rn rd) s₂)
          (.fmovGprVec sf ftype rmode opcode rn rd) = [] := by
        simp [instEffectsBase, hbw]
      by_cases hop6 : opcode == 0b110#3
      · simp only [hop6, ↓reduceIte] at hchk
        split at hchk
        · cases hchk
        · rename_i hguard; simp only [Option.some.injEq] at hchk; subst hchk
          obtain ⟨hvt, heq⟩ := pure_stepEffects_ok h hf₁ hf₂ hb₁ hb₂ fun _ hcov => by
            have hp := p_true_of_check' hguard hcov
            simp [nonDitDataVals, hop6, readVReg32_eq h hp, readVReg64_eq h hp, h.readVReg128_eq hp]
          refine ⟨(by intro hc; cases hc), rfl, hvt, heq, ?_⟩
          simp only [execInstPure, hop6, ↓reduceIte] at hrun₁ hrun₂ ⊢
          by_cases h1 : (!sf && ftype == 0b00#2 && rmode == 0b00#2) = true
          · simp only [h1, ↓reduceIte]
            exact ⟨rfl, (writeReg32_both_simd h _ _ _ _ (fun hp => readVReg32_eq h hp)).advancePC_both⟩
          · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hrun₁ hrun₂ ⊢
            by_cases h2 : (sf && ftype == 0b01#2 && rmode == 0b00#2) = true
            · simp only [h2, ↓reduceIte]
              exact ⟨rfl, (h.writeReg64_both _ _ _ _ (fun hp => readVReg64_eq h hp)).advancePC_both⟩
            · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hrun₁ hrun₂ ⊢
              by_cases h3 : (sf && ftype == 0b10#2 && rmode == 0b01#2) = true
              · simp only [h3, ↓reduceIte]
                exact ⟨rfl, (h.writeReg64_both _ _ _ _ (fun hp => by rw [h.readVReg128_eq hp])).advancePC_both⟩
              · simp [h3] at hrun₁
      · simp only [hop6, Bool.false_eq_true, ↓reduceIte] at hchk
        by_cases hop7 : opcode == 0b111#3
        · simp only [hop7, ↓reduceIte] at hchk
          by_cases hhi : (sf && ftype == 0b10#2 && rmode == 0b01#2) = true
          · simp only [hhi, ↓reduceIte] at hchk
            split at hchk
            · cases hchk
            · rename_i hguard; simp only [Option.some.injEq] at hchk; subst hchk
              obtain ⟨hvt, heq⟩ := pure_stepEffects_ok h hf₁ hf₂ hb₁ hb₂ fun _ hcov => by
                have hp := p_true_of_check' hguard hcov
                simp only [Bool.and_eq_true] at hp
                simp [nonDitDataVals, hop6, hop7, h.readReg32_eq hp.1, h.readReg64_eq hp.1,
                  h.readVReg128_eq hp.2]
              refine ⟨(by intro hc; cases hc), rfl, hvt, heq, ?_⟩
              have h1 : (!sf && ftype == 0b00#2 && rmode == 0b00#2) = false := by
                simp only [Bool.and_eq_true] at hhi; simp [hhi.1.1]
              have h2 : (sf && ftype == 0b01#2 && rmode == 0b00#2) = false := by
                simp only [Bool.and_eq_true, beq_iff_eq] at hhi; simp [hhi.1.2]
              simp only [execInstPure, hop6, hop7, h1, h2, hhi, Bool.false_eq_true, ↓reduceIte]
              refine ⟨rfl, (h.writeVReg128_both rd _ _ _ fun hp => ?_).advancePC_both⟩
              simp only [Bool.and_eq_true] at hp
              rw [h.readReg64_eq hp.1, h.readVReg128_eq hp.2]
          · simp only [hhi, Bool.false_eq_true, ↓reduceIte] at hchk
            split at hchk
            · cases hchk
            · rename_i hguard; simp only [Option.some.injEq] at hchk; subst hchk
              obtain ⟨hvt, heq⟩ := pure_stepEffects_ok h hf₁ hf₂ hb₁ hb₂ fun _ hcov => by
                have hp := p_true_of_check' hguard hcov
                simp [nonDitDataVals, hop6, hop7, hhi, h.readReg32_eq hp, h.readReg64_eq hp]
              refine ⟨(by intro hc; cases hc), rfl, hvt, heq, ?_⟩
              simp only [execInstPure, hop6, hop7, hhi, Bool.false_eq_true, ↓reduceIte] at hrun₁ hrun₂ ⊢
              by_cases h1 : (!sf && ftype == 0b00#2 && rmode == 0b00#2) = true
              · simp only [h1, ↓reduceIte]
                exact ⟨rfl, (writeVReg32_both_simd h rd _ _ _ (fun hp => h.readReg32_eq hp)).advancePC_both⟩
              · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hrun₁ hrun₂ ⊢
                by_cases h2 : (sf && ftype == 0b01#2 && rmode == 0b00#2) = true
                · simp only [h2, ↓reduceIte]
                  exact ⟨rfl, (writeVReg64_both_simd h rd _ _ _ (fun hp => h.readReg64_eq hp)).advancePC_both⟩
                · simp [h2] at hrun₁
        · simp [hop7] at hchk
    · simp [hbw] at hchk
  | simdInsDup q op imm5 imm4 rn rd =>
    simp only [checkInstr] at hchk
    by_cases hval : simdInsDupIsValid q op imm5 imm4 = true
    · simp only [hval, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
      have hb₁ : instEffectsBase s₁ (execInstPure (.simdInsDup q op imm5 imm4 rn rd) s₁)
          (.simdInsDup q op imm5 imm4 rn rd) = [] := by simp [instEffectsBase, hval]
      have hb₂ : instEffectsBase s₂ (execInstPure (.simdInsDup q op imm5 imm4 rn rd) s₂)
          (.simdInsDup q op imm5 imm4 rn rd) = [] := by simp [instEffectsBase, hval]
      simp only [execInstPure] at hrun₁ hrun₂
      by_cases hi0 : (imm5.extractLsb' 0 4 == 0#4) = true
      · simp [hi0] at hrun₁
      · simp only [hi0, Bool.false_eq_true, ↓reduceIte] at hrun₁ hrun₂
        by_cases hmov : (!op && (imm4 == 0b0111#4 || imm4 == 0b0101#4)) = true
        · simp only [hmov, ↓reduceIte] at hchk
          split at hchk
          · cases hchk
          · rename_i hguard; simp only [Option.some.injEq] at hchk; subst hchk
            obtain ⟨hvt, heq⟩ := pure_stepEffects_ok h hf₁ hf₂ hb₁ hb₂ fun _ hcov => by
              have hp := p_true_of_check' hguard hcov
              simp only [Bool.and_eq_true] at hp
              simp [nonDitDataVals, hval, h.readReg64_eq hp.1.2, vregWords_eq_of_pub h hp.1.1,
                vregWords_eq_of_pub h hp.2]
            refine ⟨(by intro hc; cases hc), rfl, hvt, heq, ?_⟩
            simp only [execInstPure, hi0, Bool.false_eq_true, ↓reduceIte]
            have hopF : op = false := by simp only [Bool.and_eq_true, Bool.not_eq_true'] at hmov; exact hmov.1
            have h4ne1 : (imm4 == 0b0001#4) = false := by
              simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hmov
              rcases hmov.2 with rfl | rfl <;> rfl
            have h4ne0 : (imm4 == 0b0000#4) = false := by
              simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hmov
              rcases hmov.2 with rfl | rfl <;> rfl
            have h4ne3 : (imm4 == 0b0011#4) = false := by
              simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hmov
              rcases hmov.2 with rfl | rfl <;> rfl
            simp only [hopF, h4ne1, h4ne0, h4ne3, Bool.not_false, Bool.true_and, Bool.false_and,
              Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hrun₁ hrun₂ ⊢
            generalize (if (imm5.extractLsb' 0 1) == 1#1 then (8 : Nat)
              else if (imm5.extractLsb' 0 2) == 2#2 then 16
              else if (imm5.extractLsb' 0 3) == 4#3 then 32
              else 64) = esize at hrun₁ hrun₂ ⊢
            by_cases hc1 : (imm4 == 0b0111#4 && ((q && esize == 64) || (!q && decide (esize < 64)))) = true
            · simp only [hc1, ↓reduceIte]
              exact ⟨rfl, (h.writeReg_both _ _ _ _ _ (fun hp => by rw [h.readVReg128_eq hp])).advancePC_both⟩
            · simp only [hc1, Bool.false_eq_true, ↓reduceIte] at hrun₁ hrun₂ ⊢
              by_cases hc2 : (imm4 == 0b0101#4 && ((q && decide (esize < 64)) || (!q && decide (esize < 32)))) = true
              · simp only [hc2, ↓reduceIte]
                exact ⟨rfl, (h.writeReg_both _ _ _ _ _ (fun hp => by rw [h.readVReg128_eq hp])).advancePC_both⟩
              · simp [hc2] at hrun₁
        · simp only [hmov, Bool.false_eq_true, ↓reduceIte] at hchk
          by_cases hdupG : (!op && imm4 == 0b0001#4) = true
          · simp only [hdupG, ↓reduceIte] at hchk
            split at hchk
            · cases hchk
            · rename_i hguard; simp only [Option.some.injEq] at hchk; subst hchk
              obtain ⟨hvt, heq⟩ := pure_stepEffects_ok h hf₁ hf₂ hb₁ hb₂ fun _ hcov => by
                have hp := p_true_of_check' hguard hcov
                simp only [Bool.and_eq_true] at hp
                simp [nonDitDataVals, hval, h.readReg64_eq hp.1.1, vregWords_eq_of_pub h hp.1.2,
                  vregWords_eq_of_pub h hp.2]
              refine ⟨(by intro hc; cases hc), rfl, hvt, heq, ?_⟩
              simp only [execInstPure, hi0, Bool.false_eq_true, ↓reduceIte]
              have hopF : op = false := by simp only [Bool.and_eq_true, Bool.not_eq_true'] at hdupG; exact hdupG.1
              have h4eq : imm4 = 0b0001#4 := by simp only [Bool.and_eq_true, beq_iff_eq] at hdupG; exact hdupG.2
              subst hopF; subst h4eq
              simp only [Bool.not_false, beq_self_eq_true, Bool.true_and] at hrun₁ ⊢
              generalize (if (imm5.extractLsb' 0 1) == 1#1 then (8 : Nat)
                else if (imm5.extractLsb' 0 2) == 2#2 then 16
                else if (imm5.extractLsb' 0 3) == 4#3 then 32
                else 64) = esize at hrun₁ ⊢
              by_cases hsz : (!(esize == 64 && !q)) = true
              · simp only [hsz, ↓reduceIte]
                exact ⟨rfl, (h.writeVReg128_both rd _ _ _ (fun hp => by rw [h.readReg64_eq hp])).advancePC_both⟩
              · simp [hsz] at hrun₁
          · simp only [hdupG, Bool.false_eq_true, ↓reduceIte] at hchk
            by_cases hdupV : (!op && imm4 == 0b0000#4) = true
            · simp only [hdupV, ↓reduceIte] at hchk
              split at hchk
              · cases hchk
              · rename_i hguard; simp only [Option.some.injEq] at hchk; subst hchk
                obtain ⟨hvt, heq⟩ := pure_stepEffects_ok h hf₁ hf₂ hb₁ hb₂ fun _ hcov => by
                  have hp := p_true_of_check' hguard hcov
                  simp only [Bool.and_eq_true] at hp
                  simp [nonDitDataVals, hval, h.readReg64_eq hp.1.2, vregWords_eq_of_pub h hp.1.1,
                    vregWords_eq_of_pub h hp.2]
                refine ⟨(by intro hc; cases hc), rfl, hvt, heq, ?_⟩
                simp only [execInstPure, hi0, Bool.false_eq_true, ↓reduceIte]
                have hopF : op = false := by simp only [Bool.and_eq_true, Bool.not_eq_true'] at hdupV; exact hdupV.1
                have h4eq : imm4 = 0b0000#4 := by simp only [Bool.and_eq_true, beq_iff_eq] at hdupV; exact hdupV.2
                subst hopF; subst h4eq
                simp only [Bool.not_false, beq_self_eq_true, Bool.true_and,
                  show (0b0000#4 == 0b0001#4) = false by decide, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hrun₁ ⊢
                generalize (if (imm5.extractLsb' 0 1) == 1#1 then (8 : Nat)
                  else if (imm5.extractLsb' 0 2) == 2#2 then 16
                  else if (imm5.extractLsb' 0 3) == 4#3 then 32
                  else 64) = esize at hrun₁ ⊢
                by_cases hsz : (!(esize == 64 && !q)) = true
                · simp only [hsz, ↓reduceIte]
                  exact ⟨rfl, (h.writeVReg128_both rd _ _ _ (fun hp => by rw [h.readVReg128_eq hp])).advancePC_both⟩
                · simp [hsz] at hrun₁
            · simp only [hdupV, Bool.false_eq_true, ↓reduceIte] at hchk
              by_cases hinsG : (q && !op && imm4 == 0b0011#4) = true
              · simp only [hinsG, ↓reduceIte] at hchk
                split at hchk
                · cases hchk
                · rename_i hguard; simp only [Option.some.injEq] at hchk; subst hchk
                  obtain ⟨hvt, heq⟩ := pure_stepEffects_ok h hf₁ hf₂ hb₁ hb₂ fun _ hcov => by
                    have hp := p_true_of_check' hguard hcov
                    simp only [Bool.and_eq_true] at hp
                    simp [nonDitDataVals, hval, h.readReg64_eq hp.1.1, vregWords_eq_of_pub h hp.2,
                      vregWords_eq_of_pub h hp.1.2]
                  refine ⟨(by intro hc; cases hc), rfl, hvt, heq, ?_⟩
                  simp only [execInstPure, hi0, Bool.false_eq_true, ↓reduceIte]
                  have hqT : q = true := by simp only [Bool.and_eq_true] at hinsG; exact hinsG.1.1
                  have hopF : op = false := by simp only [Bool.and_eq_true, Bool.not_eq_true'] at hinsG; exact hinsG.1.2
                  have h4eq : imm4 = 0b0011#4 := by simp only [Bool.and_eq_true, beq_iff_eq] at hinsG; exact hinsG.2
                  subst hqT; subst hopF; subst h4eq
                  simp only [Bool.not_false, beq_self_eq_true, Bool.true_and,
                    show (0b0011#4 == 0b0001#4) = false by decide,
                    show (0b0011#4 == 0b0000#4) = false by decide,
                    Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                  refine ⟨rfl, (h.writeVReg128_both rd _ _ _ fun hp => ?_).advancePC_both⟩
                  simp only [Bool.and_eq_true] at hp
                  rw [h.readReg64_eq hp.1, h.readVReg128_eq hp.2]
              · simp only [hinsG, Bool.false_eq_true, ↓reduceIte] at hchk
                by_cases hinsV : (q && op) = true
                · simp only [hinsV, ↓reduceIte] at hchk
                  split at hchk
                  · cases hchk
                  · rename_i hguard; simp only [Option.some.injEq] at hchk; subst hchk
                    have hqT : q = true := by simp only [Bool.and_eq_true] at hinsV; exact hinsV.1
                    have hopT : op = true := by simp only [Bool.and_eq_true] at hinsV; exact hinsV.2
                    subst hqT; subst hopT
                    obtain ⟨hvt, heq⟩ := pure_stepEffects_ok h hf₁ hf₂ hb₁ hb₂ fun _ hcov => by
                      have hp := p_true_of_check' hguard hcov
                      simp only [Bool.and_eq_true] at hp
                      simp [nonDitDataVals, hval, vregWords_eq_of_pub h hp.1, vregWords_eq_of_pub h hp.2]
                    refine ⟨(by intro hc; cases hc), rfl, hvt, heq, ?_⟩
                    simp only [execInstPure, hi0, Bool.not_true, Bool.false_and, Bool.and_false,
                      Bool.true_and, Bool.false_eq_true, ↓reduceIte]
                    refine ⟨rfl, (h.writeVReg128_both rd _ _ _ fun hp => ?_).advancePC_both⟩
                    simp only [Bool.and_eq_true] at hp
                    rw [h.readVReg128_eq hp.1, h.readVReg128_eq hp.2]
                · simp [hinsV] at hchk
    · simp [hval] at hchk
  | simdImmShift q op immh immb opc rn rd =>
    simp only [checkInstr] at hchk
    by_cases hvt_op : (simdImmShiftOpTiming q op immh opc == .varTime) = true
    · simp [hvt_op] at hchk
    · simp only [hvt_op, Bool.false_eq_true, ↓reduceIte] at hchk
      have hb₁ : instEffectsBase s₁ (execInstPure (.simdImmShift q op immh immb opc rn rd) s₁)
          (.simdImmShift q op immh immb opc rn rd) = [] := by simp [instEffectsBase, hvt_op]
      have hb₂ : instEffectsBase s₂ (execInstPure (.simdImmShift q op immh immb opc rn rd) s₂)
          (.simdImmShift q op immh immb opc rn rd) = [] := by simp [instEffectsBase, hvt_op]
      by_cases h0 : (immh == 0#4) = true
      · simp only [h0, ↓reduceIte] at hchk
        by_cases hdm : simdImmShiftDirectMovi op opc = true
        · simp only [hdm, ↓reduceIte, Bool.not_true, Bool.and_false, Bool.false_eq_true,
            Option.some.injEq] at hchk
          subst hchk
          obtain ⟨hvt, heq⟩ := pure_stepEffects_ok h hf₁ hf₂ hb₁ hb₂ fun _ _ => by
            simp [nonDitDataVals, hvt_op, h0, simdImmShiftDirectMovi_not_orrBic op opc hdm]
          refine ⟨(by intro hc; cases hc), rfl, hvt, heq, ?_⟩
          have hop0 : opc.getLsbD 0 = false := by
            simp only [simdImmShiftDirectMovi, Bool.and_eq_true, Bool.not_eq_true'] at hdm; exact hdm.1
          simp only [execInstPure, h0, hop0, Bool.false_eq_true, ↓reduceIte] at hrun₁ hrun₂ ⊢
          by_cases hc1 : (!op && opc.extractLsb' 1 4 == 0b1110#4) = true
          · simp only [hc1, ↓reduceIte]
            exact ⟨rfl, (h.writeVReg128_both rd _ _ _ (fun _ => rfl)).advancePC_both⟩
          · simp only [hc1]
            by_cases hc2 : (op && opc.extractLsb' 1 4 == 0b1110#4) = true
            · simp only [hc2, ↓reduceIte]
              exact ⟨rfl, (h.writeVReg128_both rd _ _ _ (fun _ => rfl)).advancePC_both⟩
            · simp only [hc2]
              by_cases hc3 : (!op && (opc.extractLsb' 1 4 &&& 0b1001#4) == 0b0000#4) = true
              · simp only [hc3, ↓reduceIte]
                exact ⟨rfl, (h.writeVReg128_both rd _ _ _ (fun _ => rfl)).advancePC_both⟩
              · simp only [hc3]
                have hc4 : (!op && (opc.extractLsb' 1 4 &&& 0b1101#4) == 0b1000#4) = true := by
                  simp only [simdImmShiftDirectMovi, hop0, Bool.not_false, Bool.true_and,
                    Bool.or_eq_true] at hdm
                  rcases hdm with ((h' | h') | h') | h'
                  · exact absurd h' hc1
                  · exact absurd h' hc2
                  · exact absurd h' hc3
                  · exact h'
                simp only [hc4, ↓reduceIte]
                exact ⟨rfl, (h.writeVReg128_both rd _ _ _ (fun _ => rfl)).advancePC_both⟩
        · simp only [hdm, Bool.false_eq_true, ↓reduceIte] at hchk
          split at hchk
          · cases hchk
          · rename_i hguard; simp only [Option.some.injEq] at hchk; subst hchk
            obtain ⟨hvt, heq⟩ := pure_stepEffects_ok h hf₁ hf₂ hb₁ hb₂ fun _ hcov => by
              have hp := p_true_of_check_fpsr_cov hguard hcov
              simp only [nonDitDataVals, hvt_op, h0, Bool.false_eq_true, ↓reduceIte]
              split
              · exact vregWords_eq_of_pub h hp
              · rfl
            refine ⟨(by intro hc; cases hc), rfl, hvt, heq, ?_⟩
            simp only [execInstPure, h0, ↓reduceIte] at hrun₁ hrun₂ ⊢
            by_cases hop0 : opc.getLsbD 0 = true
            · simp only [hop0, ↓reduceIte] at hrun₁ hrun₂ ⊢
              exact lowEqv_applySimdResult h rd _ _ _ hrun₁ hrun₂ fun hp => by rw [h.readVReg128_eq hp]
            · have hop0F : opc.getLsbD 0 = false := Bool.eq_false_iff.mpr hop0
              have hdmF : simdImmShiftDirectMovi op opc = false := Bool.eq_false_iff.mpr hdm
              simp only [simdImmShiftDirectMovi, hop0F, Bool.not_false, Bool.true_and,
                Bool.or_eq_false_iff] at hdmF
              simp only [hop0F, hdmF.1.1.1, hdmF.1.1.2, hdmF.1.2, hdmF.2,
                Bool.false_eq_true, ↓reduceIte] at hrun₁ hrun₂ ⊢
              exact lowEqv_applySimdResult h rd _ _ _ hrun₁ hrun₂ fun hp => by rw [h.readVReg128_eq hp]
      · have h0F : (immh == 0#4) = false := Bool.eq_false_iff.mpr h0
        have hne0 : (immh != 0#4) = true := by simp [bne, h0F]
        simp only [h0F, hne0, Bool.false_eq_true, Bool.true_and, ↓reduceIte] at hchk
        cases hguard : ((!ditCovers model abs (.simdImmShift q op immh immb opc rn rd) ||
            simdImmShiftTouchesFpsr q op immh opc) &&
            !(abs.isVregPub rn && abs.isVregPub rd)) with
        | true => rw [hguard] at hchk; simp at hchk
        | false =>
          rw [hguard] at hchk
          simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hchk; subst hchk
          obtain ⟨hvt, heq⟩ := pure_stepEffects_ok h hf₁ hf₂ hb₁ hb₂ fun _ hcov => by
            have hp : (abs.isVregPub rn && abs.isVregPub rd) = true := by
              rw [hcov] at hguard
              cases hb : (abs.isVregPub rn && abs.isVregPub rd)
              · simp [hb] at hguard
              · rfl
            simp only [Bool.and_eq_true] at hp
            simp only [nonDitDataVals, hvt_op, h0, Bool.false_eq_true, ↓reduceIte]
            rw [vregWords_eq_of_pub h hp.1, vregWords_eq_of_pub h hp.2]
          refine ⟨(by intro hc; cases hc), rfl, hvt, heq, ?_⟩
          simp only [execInstPure, h0F, Bool.false_eq_true, ↓reduceIte] at hrun₁ hrun₂ ⊢
          cases hc1 : (!op && opc == 0b01010#5 && !(immh.getLsbD 3 && !q)) with
          | true =>
            simp only [↓reduceIte]
            refine ⟨rfl, (h.writeVReg128_both rd _ _ _ fun hp => ?_).advancePC_both⟩
            simp only [Bool.and_eq_true] at hp; rw [h.readVReg128_eq hp.1]
          | false =>
            simp only [hc1, Bool.false_eq_true, ↓reduceIte] at hrun₁ hrun₂ ⊢
            cases hc2 : (op && opc == 0b10100#5 && !immh.getLsbD 3) with
            | true =>
              simp only [↓reduceIte]
              refine ⟨rfl, (h.writeVReg128_both rd _ _ _ fun hp => ?_).advancePC_both⟩
              simp only [Bool.and_eq_true] at hp; rw [h.readVReg128_eq hp.1]
            | false =>
              simp only [hc2, Bool.false_eq_true, ↓reduceIte] at hrun₁ hrun₂ ⊢
              cases hc3 : (op && opc == 0b00000#5 && !(immh.getLsbD 3 && !q)) with
              | true =>
                simp only [↓reduceIte]
                refine ⟨rfl, (h.writeVReg128_both rd _ _ _ fun hp => ?_).advancePC_both⟩
                simp only [Bool.and_eq_true] at hp; rw [h.readVReg128_eq hp.1]
              | false =>
                simp only [hc3, Bool.false_eq_true, ↓reduceIte] at hrun₁ hrun₂ ⊢
                cases hc4 : (op && (opc == 0b01000#5 || opc == 0b01010#5) && !(immh.getLsbD 3 && !q)) with
                | true =>
                  simp only [↓reduceIte]
                  refine ⟨rfl, (h.writeVReg128_both rd _ _ _ fun hp => ?_).advancePC_both⟩
                  simp only [Bool.and_eq_true] at hp; rw [h.readVReg128_eq hp.1, h.readVReg128_eq hp.2]
                | false =>
                  simp only [hc4, Bool.false_eq_true, ↓reduceIte] at hrun₁ hrun₂ ⊢
                  refine lowEqv_applySimdSatResult h rd _ _ _ _ _ hrun₁ hrun₂ (fun hp => ?_) ?_
                  · simp only [Bool.and_eq_true] at hp; rw [h.readVReg128_eq hp.1, h.readVReg128_eq hp.2]
                  · cases htf : simdImmShiftTouchesFpsr q op immh opc with
                    | false =>
                      rw [evalSimdImmShiftNonZeroExtSatFlags_eq_none q op immh immb opc _ htf,
                          evalSimdImmShiftNonZeroExtSatFlags_eq_none q op immh immb opc _ htf]
                    | true =>
                      have hp : (abs.isVregPub rn && abs.isVregPub rd) = true := by
                        rw [htf] at hguard
                        cases hb : (abs.isVregPub rn && abs.isVregPub rd)
                        · simp [hb] at hguard
                        · rfl
                      simp only [Bool.and_eq_true] at hp
                      rw [h.readVReg128_eq hp.1]
  | simdThreeSame q u size rm opc rn rd =>
    simp only [checkInstr] at hchk
    by_cases hvt_op : (simdThreeSameOpTiming q u size opc == .varTime) = true
    · simp [hvt_op] at hchk
    · simp only [hvt_op, Bool.false_eq_true, ↓reduceIte] at hchk
      have hb₁ : instEffectsBase s₁ (execInstPure (.simdThreeSame q u size rm opc rn rd) s₁)
          (.simdThreeSame q u size rm opc rn rd) = [] := by simp [instEffectsBase, hvt_op]
      have hb₂ : instEffectsBase s₂ (execInstPure (.simdThreeSame q u size rm opc rn rd) s₂)
          (.simdThreeSame q u size rm opc rn rd) = [] := by simp [instEffectsBase, hvt_op]
      split at hchk
      · cases hchk
      · rename_i hguard; simp only [Option.some.injEq] at hchk; subst hchk
        obtain ⟨hvt, heq⟩ := pure_stepEffects_ok h hf₁ hf₂ hb₁ hb₂ fun _ hcov => by
          have hp := p_true_of_check_fpsr_cov hguard hcov
          simp only [Bool.and_eq_true] at hp
          simp [nonDitDataVals, hvt_op, vregWords_eq_of_pub h hp.1.1,
            vregWords_eq_of_pub h hp.1.2, vregWords_eq_of_pub h hp.2]
        refine ⟨(by intro hc; cases hc), rfl, hvt, heq, ?_⟩
        simp only [execInstPure] at hrun₁ hrun₂ ⊢
        have h3eq : (abs.isVregPub rn && abs.isVregPub rm && abs.isVregPub rd) = true →
            s₁.readVReg128 rn = s₂.readVReg128 rn ∧
            s₁.readVReg128 rm = s₂.readVReg128 rm ∧
            s₁.readVReg128 rd = s₂.readVReg128 rd := by
          intro hp; simp only [Bool.and_eq_true] at hp
          exact ⟨h.readVReg128_eq hp.1.1, h.readVReg128_eq hp.1.2, h.readVReg128_eq hp.2⟩
        have hsatEq : evalSimdThreeSameExtSatFlags q u size opc (s₁.readVReg128 rn) (s₁.readVReg128 rm) =
            evalSimdThreeSameExtSatFlags q u size opc (s₂.readVReg128 rn) (s₂.readVReg128 rm) := by
          cases htf : simdThreeSameTouchesFpsr q size opc with
          | false =>
            rw [evalSimdThreeSameExtSatFlags_eq_none q u size opc _ _ htf,
                evalSimdThreeSameExtSatFlags_eq_none q u size opc _ _ htf]
          | true =>
            obtain ⟨hn, hm, _⟩ := h3eq (p_true_of_check_fpsr_touch hguard htf)
            rw [hn, hm]
        cases h1 : (opc == 0b00011#5) with
        | true =>
          simp only [h1, ↓reduceIte] at hrun₁ hrun₂ ⊢
          match u, size with
          | false, 0b00#2 | false, 0b01#2 | false, 0b10#2 | false, 0b11#2
          | true, 0b00#2 | true, 0b01#2 =>
            exact ⟨rfl, (h.writeVReg128_both rd _ _ _ fun hp => by
              obtain ⟨hn, hm, hd⟩ := h3eq hp; simp [hn, hm, hd]).advancePC_both⟩
          | true, 0b10#2 | true, 0b11#2 =>
            exact lowEqv_applySimdSatResult h rd _ _ _ _ _ hrun₁ hrun₂ (fun hp => by
              obtain ⟨hn, hm, hd⟩ := h3eq hp; simp [hn, hm, hd]) hsatEq
        | false =>
          simp only [h1, Bool.false_eq_true, ↓reduceIte] at hrun₁ hrun₂ ⊢
          cases h2 : (size == 0b11#2 && !q) with
          | true =>
            simp only [h2, ↓reduceIte] at hrun₁ hrun₂ ⊢
            exact lowEqv_applySimdSatResult h rd _ _ _ _ _ hrun₁ hrun₂ (fun hp => by
              obtain ⟨hn, hm, hd⟩ := h3eq hp; simp [hn, hm, hd]) hsatEq
          | false =>
            simp only [h2, Bool.false_eq_true, ↓reduceIte] at hrun₁ hrun₂ ⊢
            cases h3 : (opc == 0b10000#5) with
            | true =>
              simp only [↓reduceIte]
              exact ⟨rfl, (h.writeVReg128_both rd _ _ _ fun hp => by
                obtain ⟨hn, hm, _⟩ := h3eq hp; rw [hn, hm]).advancePC_both⟩
            | false =>
              simp only [h3, Bool.false_eq_true, ↓reduceIte] at hrun₁ hrun₂ ⊢
              cases h4 : (opc == 0b10001#5) with
              | true =>
                simp only [↓reduceIte]
                exact ⟨rfl, (h.writeVReg128_both rd _ _ _ fun hp => by
                  obtain ⟨hn, hm, _⟩ := h3eq hp; rw [hn, hm]).advancePC_both⟩
              | false =>
                simp only [h4, Bool.false_eq_true, ↓reduceIte] at hrun₁ hrun₂ ⊢
                cases h5 : (opc == 0b00111#5) with
                | true =>
                  simp only [↓reduceIte]
                  exact ⟨rfl, (h.writeVReg128_both rd _ _ _ fun hp => by
                    obtain ⟨hn, hm, _⟩ := h3eq hp; rw [hn, hm]).advancePC_both⟩
                | false =>
                  simp only [h5, Bool.false_eq_true, ↓reduceIte] at hrun₁ hrun₂ ⊢
                  cases h6 : (opc == 0b00110#5) with
                  | true =>
                    simp only [↓reduceIte]
                    exact ⟨rfl, (h.writeVReg128_both rd _ _ _ fun hp => by
                      obtain ⟨hn, hm, _⟩ := h3eq hp; rw [hn, hm]).advancePC_both⟩
                  | false =>
                    simp only [h6, Bool.false_eq_true, ↓reduceIte] at hrun₁ hrun₂ ⊢
                    cases h7 : (opc == 0b01000#5) with
                    | true =>
                      simp only [↓reduceIte]
                      exact ⟨rfl, (h.writeVReg128_both rd _ _ _ fun hp => by
                        obtain ⟨hn, hm, _⟩ := h3eq hp; rw [hn, hm]).advancePC_both⟩
                    | false =>
                      simp only [h7, Bool.false_eq_true, ↓reduceIte] at hrun₁ hrun₂ ⊢
                      cases h8 : (!u && opc == 0b10111#5) with
                      | true =>
                        simp only [↓reduceIte]
                        exact ⟨rfl, (h.writeVReg128_both rd _ _ _ fun hp => by
                          obtain ⟨hn, hm, _⟩ := h3eq hp; rw [hn, hm]).advancePC_both⟩
                      | false =>
                        simp only [h8, Bool.false_eq_true, ↓reduceIte] at hrun₁ hrun₂ ⊢
                        exact lowEqv_applySimdSatResult h rd _ _ _ _ _ hrun₁ hrun₂ (fun hp => by
                          obtain ⟨hn, hm, hd⟩ := h3eq hp; simp [hn, hm, hd]) hsatEq
  | aes op rd rn =>
    have hf : s₁.cpu.aes = true := by
      cases hc : s₁.cpu.aes with
      | false => simp [execInstPure, hc, CpuState.setStatus] at hrun₁
      | true => rfl
    have hf₂' : s₂.cpu.aes = true := h.cpu_eq ▸ hf
    simp only [checkInstr] at hchk
    split at hchk
    · cases hchk
    · rename_i hguard; simp only [Option.some.injEq] at hchk; subst hchk
      obtain ⟨hvt, heq⟩ := pure_stepEffects_ok h hf₁ hf₂
        (by simp [instEffectsBase, hf]) (by simp [instEffectsBase, hf₂']) fun _ hcov => by
        have hp := p_true_of_check' hguard hcov
        simp only [Bool.and_eq_true] at hp
        simp [nonDitDataVals, vregWords_eq_of_pub h hp.1, vregWords_eq_of_pub h hp.2]
      refine ⟨(by intro hc; cases hc), rfl, hvt, heq, ?_⟩
      simp only [execInstPure, hf, hf₂', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      refine ⟨rfl, (h.writeVReg128_both rd _ _ _ fun hp => ?_).advancePC_both⟩
      simp only [Bool.and_eq_true] at hp; rw [h.readVReg128_eq hp.1, h.readVReg128_eq hp.2]
  | simdPmull q is64 rm rn rd =>
    have hf : (is64 && !s₁.cpu.pmullEnabled) = false := by
      cases hc : (is64 && !s₁.cpu.pmullEnabled) with
      | true => simp [execInstPure, hc, CpuState.setStatus] at hrun₁
      | false => rfl
    have hf₂' : (is64 && !s₂.cpu.pmullEnabled) = false := h.cpu_eq ▸ hf
    have hpm₁ : (!is64 || s₁.cpu.pmullEnabled) = true := by cases is64 <;> simp_all
    have hpm₂ : (!is64 || s₂.cpu.pmullEnabled) = true := h.cpu_eq ▸ hpm₁
    simp only [checkInstr] at hchk
    split at hchk
    · cases hchk
    · rename_i hguard; simp only [Option.some.injEq] at hchk; subst hchk
      obtain ⟨hvt, heq⟩ := pure_stepEffects_ok h hf₁ hf₂
        (by simp [instEffectsBase, hpm₁]) (by simp [instEffectsBase, hpm₂]) fun _ hcov => by
        have hp := p_true_of_check' hguard hcov
        simp only [Bool.and_eq_true] at hp
        simp [nonDitDataVals, vregWords_eq_of_pub h hp.1, vregWords_eq_of_pub h hp.2]
      refine ⟨(by intro hc; cases hc), rfl, hvt, heq, ?_⟩
      simp only [execInstPure, hf, hf₂', Bool.false_eq_true, ↓reduceIte]
      refine ⟨rfl, (h.writeVReg128_both rd _ _ _ fun hp => ?_).advancePC_both⟩
      simp only [Bool.and_eq_true] at hp; rw [h.readVReg128_eq hp.1, h.readVReg128_eq hp.2]
  | cryptoXar rm imm6 rn rd =>
    have hf : s₁.cpu.sha3 = true := by
      cases hc : s₁.cpu.sha3 with
      | false => simp [execInstPure, hc, CpuState.setStatus] at hrun₁
      | true => rfl
    have hf₂' : s₂.cpu.sha3 = true := h.cpu_eq ▸ hf
    simp only [checkInstr] at hchk
    split at hchk
    · cases hchk
    · rename_i hguard; simp only [Option.some.injEq] at hchk; subst hchk
      obtain ⟨hvt, heq⟩ := pure_stepEffects_ok h hf₁ hf₂
        (by simp [instEffectsBase, hf]) (by simp [instEffectsBase, hf₂']) fun _ hcov => by
        have hp := p_true_of_check' hguard hcov
        simp only [Bool.and_eq_true] at hp
        simp [nonDitDataVals, vregWords_eq_of_pub h hp.1, vregWords_eq_of_pub h hp.2]
      refine ⟨(by intro hc; cases hc), rfl, hvt, heq, ?_⟩
      simp only [execInstPure, hf, hf₂', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      refine ⟨rfl, (h.writeVReg128_both rd _ _ _ fun hp => ?_).advancePC_both⟩
      simp only [Bool.and_eq_true] at hp; rw [h.readVReg128_eq hp.1, h.readVReg128_eq hp.2]
  | cryptoSha512Reg2 rn rd =>
    have hf : s₁.cpu.sha512Enabled = true := by
      cases hc : s₁.cpu.sha512Enabled with
      | false => simp [execInstPure, hc, CpuState.setStatus] at hrun₁
      | true => rfl
    have hf₂' : s₂.cpu.sha512Enabled = true := h.cpu_eq ▸ hf
    simp only [checkInstr] at hchk
    split at hchk
    · cases hchk
    · rename_i hguard; simp only [Option.some.injEq] at hchk; subst hchk
      obtain ⟨hvt, heq⟩ := pure_stepEffects_ok h hf₁ hf₂
        (by simp [instEffectsBase, hf]) (by simp [instEffectsBase, hf₂']) fun _ hcov => by
        have hp := p_true_of_check' hguard hcov
        simp only [Bool.and_eq_true] at hp
        simp [nonDitDataVals, vregWords_eq_of_pub h hp.1, vregWords_eq_of_pub h hp.2]
      refine ⟨(by intro hc; cases hc), rfl, hvt, heq, ?_⟩
      simp only [execInstPure, hf, hf₂', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      refine ⟨rfl, (h.writeVReg128_both rd _ _ _ fun hp => ?_).advancePC_both⟩
      simp only [Bool.and_eq_true] at hp; rw [h.readVReg128_eq hp.1, h.readVReg128_eq hp.2]
  | cryptoSha512Reg3 opc rm rn rd =>
    have hf : (if opc == 3#2 then s₁.cpu.sha3 else s₁.cpu.sha512Enabled) = true := by
      cases hop : (opc == 3#2) with
      | true =>
        cases hc : s₁.cpu.sha3 with
        | false => simp [execInstPure, hop, hc, CpuState.setStatus] at hrun₁
        | true => simp
      | false =>
        cases hc : s₁.cpu.sha512Enabled with
        | false => simp [execInstPure, bne, hop, hc, CpuState.setStatus] at hrun₁
        | true => simp
    have hf₂' : (if opc == 3#2 then s₂.cpu.sha3 else s₂.cpu.sha512Enabled) = true := h.cpu_eq ▸ hf
    simp only [checkInstr] at hchk
    split at hchk
    · cases hchk
    · rename_i hguard; simp only [Option.some.injEq] at hchk; subst hchk
      obtain ⟨hvt, heq⟩ := pure_stepEffects_ok h hf₁ hf₂
        (by cases hop : (opc == 3#2) <;> simp [instEffectsBase, hop] at hf ⊢ <;> simp [hf])
        (by cases hop : (opc == 3#2) <;> simp [instEffectsBase, hop] at hf₂' ⊢ <;> simp [hf₂'])
        fun _ hcov => by
        have hp := p_true_of_check' hguard hcov
        simp only [Bool.and_eq_true] at hp
        simp [nonDitDataVals, vregWords_eq_of_pub h hp.1.1,
          vregWords_eq_of_pub h hp.1.2, vregWords_eq_of_pub h hp.2]
      refine ⟨(by intro hc; cases hc), rfl, hvt, heq, ?_⟩
      have hex₁ : execInstPure (.cryptoSha512Reg3 opc rm rn rd) s₁ =
          (s₁.writeVReg128 rd (evalCryptoSha512Reg3 opc (s₁.readVReg128 rd) (s₁.readVReg128 rn) (s₁.readVReg128 rm))).advancePC := by
        cases hop : (opc == 3#2) <;> simp [execInstPure, bne, hop] at hf ⊢ <;> simp [hf]
      have hex₂ : execInstPure (.cryptoSha512Reg3 opc rm rn rd) s₂ =
          (s₂.writeVReg128 rd (evalCryptoSha512Reg3 opc (s₂.readVReg128 rd) (s₂.readVReg128 rn) (s₂.readVReg128 rm))).advancePC := by
        cases hop : (opc == 3#2) <;> simp [execInstPure, bne, hop] at hf₂' ⊢ <;> simp [hf₂']
      rw [hex₁, hex₂]
      refine ⟨rfl, (h.writeVReg128_both rd _ _ _ fun hp => ?_).advancePC_both⟩
      simp only [Bool.and_eq_true] at hp
      rw [h.readVReg128_eq hp.1.1, h.readVReg128_eq hp.1.2, h.readVReg128_eq hp.2]
  | cryptoSha3FourReg isBcax rm ra rn rd =>
    have hf : s₁.cpu.sha3 = true := by
      cases hc : s₁.cpu.sha3 with
      | false => simp [execInstPure, hc, CpuState.setStatus] at hrun₁
      | true => rfl
    have hf₂' : s₂.cpu.sha3 = true := h.cpu_eq ▸ hf
    simp only [checkInstr] at hchk
    split at hchk
    · cases hchk
    · rename_i hguard; simp only [Option.some.injEq] at hchk; subst hchk
      obtain ⟨hvt, heq⟩ := pure_stepEffects_ok h hf₁ hf₂
        (by simp [instEffectsBase, hf]) (by simp [instEffectsBase, hf₂']) fun _ hcov => by
        have hp := p_true_of_check' hguard hcov
        simp only [Bool.and_eq_true] at hp
        simp [nonDitDataVals, vregWords_eq_of_pub h hp.1.1,
          vregWords_eq_of_pub h hp.1.2, vregWords_eq_of_pub h hp.2]
      refine ⟨(by intro hc; cases hc), rfl, hvt, heq, ?_⟩
      simp only [execInstPure, hf, hf₂', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      refine ⟨rfl, (h.writeVReg128_both rd _ _ _ fun hp => ?_).advancePC_both⟩
      simp only [Bool.and_eq_true] at hp
      rw [h.readVReg128_eq hp.1.1, h.readVReg128_eq hp.1.2, h.readVReg128_eq hp.2]
  | cryptoSha2Reg opc rn rd =>
    have h1 : ((opc == 0#5 || opc == 1#5) && !s₁.cpu.sha1) = false := by
      cases hc : ((opc == 0#5 || opc == 1#5) && !s₁.cpu.sha1) with
      | true => simp [execInstPure, hc, CpuState.setStatus] at hrun₁
      | false => rfl
    have h2 : (opc == 2#5 && !s₁.cpu.sha256) = false := by
      cases hc : (opc == 2#5 && !s₁.cpu.sha256) with
      | true => simp [execInstPure, h1, hc, CpuState.setStatus] at hrun₁
      | false => rfl
    have h1' : ((opc == 0#5 || opc == 1#5) && !s₂.cpu.sha1) = false := h.cpu_eq ▸ h1
    have h2' : (opc == 2#5 && !s₂.cpu.sha256) = false := h.cpu_eq ▸ h2
    simp only [checkInstr] at hchk
    split at hchk
    · cases hchk
    · rename_i hguard; simp only [Option.some.injEq] at hchk; subst hchk
      obtain ⟨hvt, heq⟩ := pure_stepEffects_ok h hf₁ hf₂
        (by simp [instEffectsBase, h1, h2]) (by simp [instEffectsBase, h1', h2']) fun _ hcov => by
        have hp := p_true_of_check' hguard hcov
        simp only [Bool.and_eq_true] at hp
        simp [nonDitDataVals, vregWords_eq_of_pub h hp.1, vregWords_eq_of_pub h hp.2]
      refine ⟨(by intro hc; cases hc), rfl, hvt, heq, ?_⟩
      simp only [execInstPure, h1, h2, h1', h2', Bool.false_eq_true, ↓reduceIte] at hrun₁ hrun₂ ⊢
      exact lowEqv_applySimdResult h rd _ _ _ hrun₁ hrun₂ fun hp => by
        simp only [Bool.and_eq_true] at hp; rw [h.readVReg128_eq hp.1, h.readVReg128_eq hp.2]
  | cryptoSha3Reg opc rm rn rd =>
    have h1 : ((opc == 0#3 || opc == 1#3 || opc == 2#3 || opc == 3#3) && !s₁.cpu.sha1) = false := by
      cases hc : ((opc == 0#3 || opc == 1#3 || opc == 2#3 || opc == 3#3) && !s₁.cpu.sha1) with
      | true => simp [execInstPure, hc, CpuState.setStatus] at hrun₁
      | false => rfl
    have h2 : ((opc == 4#3 || opc == 5#3 || opc == 6#3) && !s₁.cpu.sha256) = false := by
      cases hc : ((opc == 4#3 || opc == 5#3 || opc == 6#3) && !s₁.cpu.sha256) with
      | true => simp [execInstPure, h1, hc, CpuState.setStatus] at hrun₁
      | false => rfl
    have h1' : ((opc == 0#3 || opc == 1#3 || opc == 2#3 || opc == 3#3) && !s₂.cpu.sha1) = false := h.cpu_eq ▸ h1
    have h2' : ((opc == 4#3 || opc == 5#3 || opc == 6#3) && !s₂.cpu.sha256) = false := h.cpu_eq ▸ h2
    simp only [checkInstr] at hchk
    split at hchk
    · cases hchk
    · rename_i hguard; simp only [Option.some.injEq] at hchk; subst hchk
      obtain ⟨hvt, heq⟩ := pure_stepEffects_ok h hf₁ hf₂
        (by simp [instEffectsBase, h1, h2]) (by simp [instEffectsBase, h1', h2']) fun _ hcov => by
        have hp := p_true_of_check' hguard hcov
        simp only [Bool.and_eq_true] at hp
        simp [nonDitDataVals, vregWords_eq_of_pub h hp.1.1,
          vregWords_eq_of_pub h hp.1.2, vregWords_eq_of_pub h hp.2]
      refine ⟨(by intro hc; cases hc), rfl, hvt, heq, ?_⟩
      simp only [execInstPure, h1, h2, h1', h2', Bool.false_eq_true, ↓reduceIte] at hrun₁ hrun₂ ⊢
      exact lowEqv_applySimdResult h rd _ _ _ hrun₁ hrun₂ fun hp => by
        simp only [Bool.and_eq_true] at hp
        rw [h.readVReg128_eq hp.1.1, h.readVReg128_eq hp.1.2, h.readVReg128_eq hp.2]
  | simdAddpScalar rn rd =>
    simp only [checkInstr] at hchk
    split at hchk
    · cases hchk
    · rename_i hguard; simp only [Option.some.injEq] at hchk; subst hchk
      obtain ⟨hvt, heq⟩ := pure_stepEffects_ok h hf₁ hf₂ rfl rfl fun _ hcov => by
        have hp := p_true_of_check' hguard hcov
        simp [nonDitDataVals, vregWords_eq_of_pub h hp]
      refine ⟨(by intro hc; cases hc), rfl, hvt, heq, ?_⟩
      exact ⟨rfl, (writeVReg64_both_simd h rd _ _ _ (fun hp => by rw [h.readVReg128_eq hp])).advancePC_both⟩
  | simdDupScalar imm5 rn rd =>
    simp only [checkInstr] at hchk
    split at hchk
    · cases hchk
    · rename_i hguard; simp only [Option.some.injEq] at hchk; subst hchk
      obtain ⟨hvt, heq⟩ := pure_stepEffects_ok h hf₁ hf₂ rfl rfl fun _ hcov => by
        have hp := p_true_of_check' hguard hcov
        simp [nonDitDataVals, vregWords_eq_of_pub h hp]
      refine ⟨(by intro hc; cases hc), rfl, hvt, heq, ?_⟩
      simp only [execInstPure] at hrun₁ ⊢
      split at hrun₁
      · simp at hrun₁
      · rename_i hc; simp only [hc]
        exact ⟨rfl, (h.writeVReg128_both rd _ _ _ (fun hp => by rw [h.readVReg128_eq hp])).advancePC_both⟩
  | simdShlScalar shift rn rd =>
    simp only [checkInstr] at hchk
    split at hchk
    · cases hchk
    · rename_i hguard; simp only [Option.some.injEq] at hchk; subst hchk
      obtain ⟨hvt, heq⟩ := pure_stepEffects_ok h hf₁ hf₂ rfl rfl fun _ hcov => by
        have hp := p_true_of_check' hguard hcov
        simp [nonDitDataVals, vregWords_eq_of_pub h hp]
      refine ⟨(by intro hc; cases hc), rfl, hvt, heq, ?_⟩
      exact ⟨rfl, (writeVReg64_both_simd h rd _ _ _ (fun hp => by rw [readVReg64_eq h hp])).advancePC_both⟩
  | simdThreeDiff q u size rm opc rn rd =>
    simp only [checkInstr] at hchk
    by_cases hvt_op : (simdThreeDiffOpTiming size opc == .varTime) = true
    · simp [hvt_op] at hchk
    · simp only [hvt_op, Bool.false_eq_true, ↓reduceIte] at hchk
      have hb₁ : instEffectsBase s₁ (execInstPure (.simdThreeDiff q u size rm opc rn rd) s₁)
          (.simdThreeDiff q u size rm opc rn rd) = [] := by simp [instEffectsBase, hvt_op]
      have hb₂ : instEffectsBase s₂ (execInstPure (.simdThreeDiff q u size rm opc rn rd) s₂)
          (.simdThreeDiff q u size rm opc rn rd) = [] := by simp [instEffectsBase, hvt_op]
      split at hchk
      · cases hchk
      · rename_i hguard; simp only [Option.some.injEq] at hchk; subst hchk
        obtain ⟨hvt, heq⟩ := pure_stepEffects_ok h hf₁ hf₂ hb₁ hb₂ fun _ hcov => by
          have hp := p_true_of_check' hguard hcov
          simp only [Bool.and_eq_true] at hp
          simp [nonDitDataVals, hvt_op, vregWords_eq_of_pub h hp.1.1,
            vregWords_eq_of_pub h hp.1.2, vregWords_eq_of_pub h hp.2]
        refine ⟨(by intro hc; cases hc), rfl, hvt, heq, ?_⟩
        simp only [execInstPure] at hrun₁ ⊢
        split at hrun₁
        · simp at hrun₁
        · rename_i hc; simp only [hc]
          refine ⟨rfl, (h.writeVReg128_both rd _ _ _ fun hp => ?_).advancePC_both⟩
          simp only [Bool.and_eq_true] at hp
          rw [h.readVReg128_eq hp.1.1, h.readVReg128_eq hp.1.2, h.readVReg128_eq hp.2]
  | simdExt q rm imm4 rn rd =>
    simp only [checkInstr] at hchk
    by_cases hval : simdExtIsValid q imm4 = true
    · simp only [hval, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
      have hb₁ : instEffectsBase s₁ (execInstPure (.simdExt q rm imm4 rn rd) s₁)
          (.simdExt q rm imm4 rn rd) = [] := by simp [instEffectsBase, hval]
      have hb₂ : instEffectsBase s₂ (execInstPure (.simdExt q rm imm4 rn rd) s₂)
          (.simdExt q rm imm4 rn rd) = [] := by simp [instEffectsBase, hval]
      split at hchk
      · cases hchk
      · rename_i hguard; simp only [Option.some.injEq] at hchk; subst hchk
        obtain ⟨hvt, heq⟩ := pure_stepEffects_ok h hf₁ hf₂ hb₁ hb₂ fun _ hcov => by
          have hp := p_true_of_check' hguard hcov
          simp only [Bool.and_eq_true] at hp
          simp [nonDitDataVals, hval, vregWords_eq_of_pub h hp.1, vregWords_eq_of_pub h hp.2]
        refine ⟨(by intro hc; cases hc), rfl, hvt, heq, ?_⟩
        simp only [execInstPure] at hrun₁ ⊢
        split at hrun₁
        · simp at hrun₁
        · rename_i hc; simp only [hc]
          cases q
          · refine ⟨rfl, (h.writeVReg128_both rd _ _ _ fun hp => ?_).advancePC_both⟩
            simp only [Bool.and_eq_true] at hp; rw [h.readVReg128_eq hp.1, h.readVReg128_eq hp.2]
          · refine ⟨rfl, (h.writeVReg128_both rd _ _ _ fun hp => ?_).advancePC_both⟩
            simp only [Bool.and_eq_true] at hp; rw [h.readVReg128_eq hp.1, h.readVReg128_eq hp.2]
    · simp [hval] at hchk
  | simdTwoRegMisc q u size opc rn rd =>
    simp only [checkInstr] at hchk
    by_cases hvt_op : (simdTwoRegMiscOpTiming q u size opc == .varTime) = true
    · simp [hvt_op] at hchk
    · simp only [hvt_op, Bool.false_eq_true, ↓reduceIte] at hchk
      have hb₁ : instEffectsBase s₁ (execInstPure (.simdTwoRegMisc q u size opc rn rd) s₁)
          (.simdTwoRegMisc q u size opc rn rd) = [] := by simp [instEffectsBase, hvt_op]
      have hb₂ : instEffectsBase s₂ (execInstPure (.simdTwoRegMisc q u size opc rn rd) s₂)
          (.simdTwoRegMisc q u size opc rn rd) = [] := by simp [instEffectsBase, hvt_op]
      split at hchk
      · cases hchk
      · rename_i hguard; simp only [Option.some.injEq] at hchk; subst hchk
        obtain ⟨hvt, heq⟩ := pure_stepEffects_ok h hf₁ hf₂ hb₁ hb₂ fun _ hcov => by
          have hp := p_true_of_check_fpsr_cov hguard hcov
          simp only [Bool.and_eq_true] at hp
          simp [nonDitDataVals, hvt_op, vregWords_eq_of_pub h hp.1, vregWords_eq_of_pub h hp.2]
        refine ⟨(by intro hc; cases hc), rfl, hvt, heq, ?_⟩
        simp only [execInstPure] at hrun₁ hrun₂ ⊢
        have h2eq : (abs.isVregPub rn && abs.isVregPub rd) = true →
            s₁.readVReg128 rn = s₂.readVReg128 rn ∧ s₁.readVReg128 rd = s₂.readVReg128 rd := by
          intro hp; simp only [Bool.and_eq_true] at hp
          exact ⟨h.readVReg128_eq hp.1, h.readVReg128_eq hp.2⟩
        by_cases h1 : (!u && opc == 0b00000#5 && size != 0b11#2) = true
        · simp only [h1, ↓reduceIte]
          exact ⟨rfl, (h.writeVReg128_both rd _ _ _ fun hp => by rw [(h2eq hp).1]).advancePC_both⟩
        · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hrun₁ hrun₂ ⊢
          by_cases h2 : (u && opc == 0b00000#5 && decide (size.toNat < 2)) = true
          · simp only [h2, ↓reduceIte]
            exact ⟨rfl, (h.writeVReg128_both rd _ _ _ fun hp => by rw [(h2eq hp).1]).advancePC_both⟩
          · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hrun₁ hrun₂ ⊢
            by_cases h3 : (!u && opc == 0b01000#5 && !(size == 0b11#2 && !q)) = true
            · simp only [h3, ↓reduceIte]
              exact ⟨rfl, (h.writeVReg128_both rd _ _ _ fun hp => by rw [(h2eq hp).1]).advancePC_both⟩
            · simp only [h3, Bool.false_eq_true, ↓reduceIte] at hrun₁ hrun₂ ⊢
              by_cases h4 : (u && opc == 0b01000#5 && !(size == 0b11#2 && !q)) = true
              · simp only [h4, ↓reduceIte]
                exact ⟨rfl, (h.writeVReg128_both rd _ _ _ fun hp => by rw [(h2eq hp).1]).advancePC_both⟩
              · simp only [h4, Bool.false_eq_true, ↓reduceIte] at hrun₁ hrun₂ ⊢
                by_cases h5 : (!u && opc == 0b01001#5 && !(size == 0b11#2 && !q)) = true
                · simp only [h5, ↓reduceIte]
                  exact ⟨rfl, (h.writeVReg128_both rd _ _ _ fun hp => by rw [(h2eq hp).1]).advancePC_both⟩
                · simp only [h5, Bool.false_eq_true, ↓reduceIte] at hrun₁ hrun₂ ⊢
                  by_cases h6 : (u && opc == 0b01001#5 && !(size == 0b11#2 && !q)) = true
                  · simp only [h6, ↓reduceIte]
                    exact ⟨rfl, (h.writeVReg128_both rd _ _ _ fun hp => by rw [(h2eq hp).1]).advancePC_both⟩
                  · simp only [h6, Bool.false_eq_true, ↓reduceIte] at hrun₁ hrun₂ ⊢
                    by_cases h7 : (!u && opc == 0b01010#5 && !(size == 0b11#2 && !q)) = true
                    · simp only [h7, ↓reduceIte]
                      exact ⟨rfl, (h.writeVReg128_both rd _ _ _ fun hp => by rw [(h2eq hp).1]).advancePC_both⟩
                    · simp only [h7, Bool.false_eq_true, ↓reduceIte] at hrun₁ hrun₂ ⊢
                      by_cases h8 : (u && opc == 0b00101#5 && size == 0b00#2) = true
                      · simp only [h8, ↓reduceIte]
                        exact ⟨rfl, (h.writeVReg128_both rd _ _ _ fun hp => by rw [(h2eq hp).1]).advancePC_both⟩
                      · simp only [h8, Bool.false_eq_true, ↓reduceIte] at hrun₁ hrun₂ ⊢
                        by_cases h9 : (!u && opc == 0b00101#5 && size == 0b00#2) = true
                        · simp only [h9, ↓reduceIte]
                          exact ⟨rfl, (h.writeVReg128_both rd _ _ _ fun hp => by rw [(h2eq hp).1]).advancePC_both⟩
                        · simp only [h9, Bool.false_eq_true, ↓reduceIte] at hrun₁ hrun₂ ⊢
                          refine lowEqv_applySimdSatResult h rd _ _ _ _ _ hrun₁ hrun₂ (fun hp => by
                            obtain ⟨hn, hd⟩ := h2eq hp; simp [hn, hd]) ?_
                          cases htf : simdTwoRegMiscTouchesFpsr q u size opc with
                          | false =>
                            rw [evalSimdTwoRegMiscExtSatFlags_eq_none q u size opc _ _ htf,
                                evalSimdTwoRegMiscExtSatFlags_eq_none q u size opc _ _ htf]
                          | true =>
                            obtain ⟨hn, hd⟩ := h2eq (p_true_of_check_fpsr_touch hguard htf)
                            rw [hn, hd]
  | simdAcrossLanes q u size opc rn rd =>
    simp only [checkInstr] at hchk
    by_cases hvt_op : (simdAcrossLanesOpTiming q u size opc == .varTime) = true
    · simp [hvt_op] at hchk
    · simp only [hvt_op, Bool.false_eq_true, ↓reduceIte] at hchk
      have hb₁ : instEffectsBase s₁ (execInstPure (.simdAcrossLanes q u size opc rn rd) s₁)
          (.simdAcrossLanes q u size opc rn rd) = [] := by simp [instEffectsBase, hvt_op]
      have hb₂ : instEffectsBase s₂ (execInstPure (.simdAcrossLanes q u size opc rn rd) s₂)
          (.simdAcrossLanes q u size opc rn rd) = [] := by simp [instEffectsBase, hvt_op]
      split at hchk
      · cases hchk
      · rename_i hguard; simp only [Option.some.injEq] at hchk; subst hchk
        obtain ⟨hvt, heq⟩ := pure_stepEffects_ok h hf₁ hf₂ hb₁ hb₂ fun _ hcov => by
          have hp := p_true_of_check' hguard hcov
          simp [nonDitDataVals, hvt_op, vregWords_eq_of_pub h hp]
        refine ⟨(by intro hc; cases hc), rfl, hvt, heq, ?_⟩
        simp only [execInstPure] at hrun₁ hrun₂ ⊢
        by_cases h1 : (u && opc == 0b01010#5 && !(size == 0b10#2 && !q) && size != 0b11#2) = true
        · simp only [h1, ↓reduceIte]
          exact ⟨rfl, (h.writeVReg128_both rd _ _ _ fun hp => by rw [h.readVReg128_eq hp]).advancePC_both⟩
        · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hrun₁ hrun₂ ⊢
          by_cases h2 : (opc == 0b01100#5 || opc == 0b11100#5 || opc == 0b01111#5 || opc == 0b11111#5) = true
          · simp [h2] at hrun₁
          · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hrun₁ hrun₂ ⊢
            by_cases h3 : ((size == 0b10#2 && !q) || size == 0b11#2) = true
            · simp [h3] at hrun₁
            · simp only [h3, Bool.false_eq_true, ↓reduceIte] at hrun₁ hrun₂ ⊢
              by_cases h4 : (opc == 0b00011#5 || (!u && opc == 0b11011#5)) = true
              · simp only [h4, ↓reduceIte]
                exact ⟨rfl, (h.writeVReg128_both rd _ _ _ fun hp => by rw [h.readVReg128_eq hp]).advancePC_both⟩
              · simp only [h4, Bool.false_eq_true, ↓reduceIte] at hrun₁ hrun₂ ⊢
                by_cases h5 : (opc == 0b01010#5 || opc == 0b11010#5) = true
                · simp only [h5, ↓reduceIte]
                  exact ⟨rfl, (h.writeVReg128_both rd _ _ _ fun hp => by rw [h.readVReg128_eq hp]).advancePC_both⟩
                · simp [h5] at hrun₁
  | simdPermute q size rm opcode rn rd =>
    simp only [checkInstr] at hchk
    by_cases hval : simdPermuteIsValid q size opcode = true
    · simp only [hval, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
      have hb₁ : instEffectsBase s₁ (execInstPure (.simdPermute q size rm opcode rn rd) s₁)
          (.simdPermute q size rm opcode rn rd) = [] := by simp [instEffectsBase, hval]
      have hb₂ : instEffectsBase s₂ (execInstPure (.simdPermute q size rm opcode rn rd) s₂)
          (.simdPermute q size rm opcode rn rd) = [] := by simp [instEffectsBase, hval]
      split at hchk
      · cases hchk
      · rename_i hguard; simp only [Option.some.injEq] at hchk; subst hchk
        obtain ⟨hvt, heq⟩ := pure_stepEffects_ok h hf₁ hf₂ hb₁ hb₂ fun _ hcov => by
          have hp := p_true_of_check' hguard hcov
          simp only [Bool.and_eq_true] at hp
          simp [nonDitDataVals, hval, vregWords_eq_of_pub h hp.1, vregWords_eq_of_pub h hp.2]
        refine ⟨(by intro hc; cases hc), rfl, hvt, heq, ?_⟩
        simp only [execInstPure] at hrun₁ hrun₂ ⊢
        split at hrun₁
        · rename_i h1; simp only [h1, ↓reduceIte]
          refine ⟨rfl, (h.writeVReg128_both rd _ _ _ fun hp => ?_).advancePC_both⟩
          simp only [Bool.and_eq_true] at hp; rw [h.readVReg128_eq hp.1, h.readVReg128_eq hp.2]
        · rename_i h1; simp only [h1] at hrun₂ ⊢
          split at hrun₁
          · rename_i h2; simp only [h2, ↓reduceIte]
            refine ⟨rfl, (h.writeVReg128_both rd _ _ _ fun hp => ?_).advancePC_both⟩
            simp only [Bool.and_eq_true] at hp; rw [h.readVReg128_eq hp.1, h.readVReg128_eq hp.2]
          · simp at hrun₁
    · simp [hval] at hchk
  | _ => trivial

end ProofLib.Arm64.CT

end
