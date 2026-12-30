/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.ABI.V2.Unwind
public import ProofLib.Arm64.V4.Arm64Abi
public import ProofLib.Arm64.V4.Arm64AtomTypes
public import ProofLib.Arm64.V4.Arm64Rules
public import ProofLib.Arm64.V4.Arm64RulesMemExt
public import ProofLib.Arm64.V4.Arm64StackProbe
public import ProofLib.Arm64.Core.Lo12Reloc
public import ProofLib.Arm64.Core.ObjUnit
public import ProofLib.Arm64.V4.Arm64AtomBridge.Checkers

import ProofLib.Arm64.BV.Decode
import ProofLib.Core.V4.L1.Prologue
import ProofLib.Core.V4.WP.Algebra
import ProofLib.Arm64.Effects.Hoare
import ProofLib.Core.IPM.Dsl
import ProofLib.Arm64.Logic.World
import ProofLib.Arm64.Sep.Tactics
import ProofLib.Arm64.V4.Arm64AtomBridge.FastRemEq
import ProofLib.Arm64.V4.Arm64AtomBridge.FastNonRelocEq
import ProofLib.Arm64.V4.Arm64AtomBridge.FastBlockEq
import ProofLib.Arm64.V4.Arm64AtomBridge.FastLoop

/-!
# `Arm64AtomBridge.FastNoTpidr`

Fused `noTpidr` block-loop soundness and fast-check wrapper theorems.
-/

set_option autoImplicit false

namespace ProofLib.Arm64.V4

open _root_.Arm64
open ProofLib.V4
open ProofLib.V4.L1
open AtomSep
open AtomSep.ObjLink
open AtomSep.ABI.V2
open AtomSep.Effects
open AtomSep.IPM

private theorem checkArm64AtomNonRelocStepFast_forbid_mono
    (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (localBaseOff : Option Int) (anyBlkD64 : Bool)
    (n curOff : Nat) (w : BitVec 32) (remRest : List (BitVec 8))
    (insn : Instr) (st : Arm64StepState) (freeSlots : List Int)
    (d64Spills : List (Arm64Loc × Int)) (remOps : List Op) :
    (∀ st' fs' d64' opsRest,
      checkArm64AtomNonRelocStepFast atom ccTable cc hints localBaseOff anyBlkD64
        true n curOff w remRest insn st freeSlots d64Spills remOps =
        .step1 st' fs' d64' opsRest →
      checkArm64AtomNonRelocStepFast atom ccTable cc hints localBaseOff anyBlkD64
        false n curOff w remRest insn st freeSlots d64Spills remOps =
        .step1 st' fs' d64' opsRest ∧
      insnUsesTpidr insn = false) ∧
    (∀ remRest20 st' opsRest,
      checkArm64AtomNonRelocStepFast atom ccTable cc hints localBaseOff anyBlkD64
        true n curOff w remRest insn st freeSlots d64Spills remOps =
        .probe5 remRest20 st' opsRest →
      checkArm64AtomNonRelocStepFast atom ccTable cc hints localBaseOff anyBlkD64
        false n curOff w remRest insn st freeSlots d64Spills remOps =
        .probe5 remRest20 st' opsRest ∧
      insnUsesTpidr insn = false ∧
      checkArm64AtomStackProbeFast atom cc localBaseOff curOff remRest insn st remOps =
        some (remRest20, st', opsRest)) ∧
    (∀ extra remAfter st' fs',
      checkArm64AtomNonRelocStepFast atom ccTable cc hints localBaseOff anyBlkD64
        true n curOff w remRest insn st freeSlots d64Spills remOps =
        .goMulti extra remAfter st' fs' →
      checkArm64AtomNonRelocStepFast atom ccTable cc hints localBaseOff anyBlkD64
        false n curOff w remRest insn st freeSlots d64Spills remOps =
        .goMulti extra remAfter st' fs' ∧
      insnUsesTpidr insn = false ∧
      checkArm64AtomGoMultiInsnFast atom cc curOff n remRest insn st freeSlots =
        some (extra, st', fs', remAfter)) := by
  cases insn with
  | system isBrk imm16 =>
      refine ⟨?_, ?_, ?_⟩
      · intro st' fs' d64' opsRest h
        dsimp only [checkArm64AtomNonRelocStepFast] at h ⊢
        split at h
        · cases h
        · rename_i hF
          have hNotSvc : ¬ (isBrk = false ∧ imm16 = 0#16) := by
            rintro ⟨rfl, rfl⟩
            simp at hF
          have hCondFalse : ((!isBrk && imm16 == 0#16) && (false || (w != AtomSep.svc0InstrWord))) = false := by
            cases isBrk
            · have hNe : imm16 ≠ 0#16 := fun hi => hNotSvc ⟨rfl, hi⟩
              simp [beq_false_of_ne hNe]
            · rfl
          have hNoTp : insnUsesTpidr (.system isBrk imm16) = false := by
            unfold insnUsesTpidr; split <;> simp_all
          simp only [hCondFalse, Bool.false_eq_true, ↓reduceIte]
          exact ⟨h, hNoTp⟩
      · intro remRest20 st' opsRest h
        dsimp only [checkArm64AtomNonRelocStepFast] at h
        split at h
        · cases h
        · cases hF : checkArm64AtomNoRelocStepFast cc localBaseOff (.system isBrk imm16) st freeSlots remOps hints.reqCpu <;>
            simp only [hF, reduceCtorEq] at h
      · intro extra remAfter st' fs' h
        dsimp only [checkArm64AtomNonRelocStepFast] at h
        split at h
        · cases h
        · cases hF : checkArm64AtomNoRelocStepFast cc localBaseOff (.system isBrk imm16) st freeSlots remOps hints.reqCpu <;>
            simp only [hF, reduceCtorEq] at h
  | sysReg isRead sysreg rt =>
      refine ⟨?_, ?_, ?_⟩
      · intro st' fs' d64' opsRest h
        dsimp only [checkArm64AtomNonRelocStepFast] at h ⊢
        split at h
        · cases h
        · rename_i hF
          have hNotTp : ¬ (isRead = true ∧ sysreg = 0x5e82#15) := by
            rintro ⟨rfl, rfl⟩
            simp at hF
          have hNoTp : insnUsesTpidr (.sysReg isRead sysreg rt) = false := by
            unfold insnUsesTpidr; split <;> simp_all
          refine ⟨?_, hNoTp⟩
          split
          · simp_all
          · exact h
      · intro remRest20 st' opsRest h
        dsimp only [checkArm64AtomNonRelocStepFast] at h
        split at h
        · cases h
        · cases hF : findArm64InsnSplitFast .erased cc 0#64 (.sysReg isRead sysreg rt) st remOps <;>
            simp only [hF, reduceCtorEq] at h
      · intro extra remAfter st' fs' h
        dsimp only [checkArm64AtomNonRelocStepFast] at h
        split at h
        · cases h
        · cases hF : findArm64InsnSplitFast .erased cc 0#64 (.sysReg isRead sysreg rt) st remOps <;>
            simp only [hF, reduceCtorEq] at h
  | addSubImm w' op rd rn imm12 shift12 =>
      refine ⟨fun _ _ _ _ h => ⟨h, rfl⟩, ?_, ?_⟩
      · intro remRest20 st' opsRest h
        refine ⟨h, rfl, ?_⟩
        cases w' with
        | W32 => simp only [checkArm64AtomNonRelocStepFast] at h; split at h <;> cases h
        | W64 =>
        cases rn with
        | gpr _ | xzr => simp only [checkArm64AtomNonRelocStepFast] at h; split at h <;> cases h
        | sp =>
        cases op with
        | ADDS | SUBS => simp only [checkArm64AtomNonRelocStepFast] at h; split at h <;> cases h
        | ADD =>
            cases rd with
            | sp | xzr => simp only [checkArm64AtomNonRelocStepFast] at h; split at h <;> cases h
            | gpr _ =>
                simp only [checkArm64AtomNonRelocStepFast] at h
                split at h
                · cases h
                · split at h <;> cases h
        | SUB =>
            cases rd with
            | sp | xzr => simp only [checkArm64AtomNonRelocStepFast] at h; split at h <;> cases h
            | gpr r =>
            cases shift12 with
            | false =>
                simp only [checkArm64AtomNonRelocStepFast] at h
                split at h
                · cases h
                · split at h
                  · cases h
                  · split at h <;> cases h
            | true =>
                simp only [checkArm64AtomNonRelocStepFast] at h
                cases hP : checkArm64AtomStackProbeFast atom cc localBaseOff curOff remRest
                    (.addSubImm .W64 .SUB (.gpr r) .sp imm12 true) st remOps with
                | some res => rw [hP] at h; cases h; rfl
                | none =>
                    rw [hP] at h; dsimp only at h
                    split at h
                    · cases h
                    · split at h
                      · cases h
                      · split at h <;> cases h
      · intro extra remAfter st' fs' h
        refine ⟨h, rfl, ?_⟩
        cases w' with
        | W32 => simp only [checkArm64AtomNonRelocStepFast] at h; split at h <;> cases h
        | W64 =>
        cases rn with
        | gpr _ | xzr => simp only [checkArm64AtomNonRelocStepFast] at h; split at h <;> cases h
        | sp =>
        cases op with
        | ADDS | SUBS => simp only [checkArm64AtomNonRelocStepFast] at h; split at h <;> cases h
        | ADD =>
            cases rd with
            | sp | xzr => simp only [checkArm64AtomNonRelocStepFast] at h; split at h <;> cases h
            | gpr _ =>
                simp only [checkArm64AtomNonRelocStepFast] at h
                split at h
                · cases h
                · split at h <;> cases h
        | SUB =>
            cases rd with
            | sp | xzr => simp only [checkArm64AtomNonRelocStepFast] at h; split at h <;> cases h
            | gpr r =>
            cases shift12 with
            | false =>
                simp only [checkArm64AtomNonRelocStepFast] at h
                by_cases hr : r = 20#5
                · subst hr
                  simp only [beq_self_eq_true, ↓reduceIte] at h
                  cases hGM : checkArm64AtomGoMultiInsnFast atom cc curOff n remRest
                      (.addSubImm .W64 .SUB (.gpr 20#5) .sp imm12 false) st freeSlots with
                  | some res => rw [hGM] at h; cases h; rfl
                  | none =>
                      rw [hGM] at h; dsimp only at h
                      split at h
                      · cases h
                      · split at h <;> cases h
                · simp only [beq_false_of_ne hr, Bool.false_eq_true, ↓reduceIte] at h
                  split at h
                  · cases h
                  · split at h <;> cases h
            | true =>
                simp only [checkArm64AtomNonRelocStepFast] at h
                cases hP : checkArm64AtomStackProbeFast atom cc localBaseOff curOff remRest
                    (.addSubImm .W64 .SUB (.gpr r) .sp imm12 true) st remOps with
                | some res => rw [hP] at h; cases h
                | none =>
                    rw [hP] at h; dsimp only at h
                    by_cases hr : r = 20#5
                    · subst hr
                      simp only [beq_self_eq_true, ↓reduceIte] at h
                      cases hGM : checkArm64AtomGoMultiInsnFast atom cc curOff n remRest
                          (.addSubImm .W64 .SUB (.gpr 20#5) .sp imm12 true) st freeSlots with
                      | some res => rw [hGM] at h; cases h; rfl
                      | none =>
                          rw [hGM] at h; dsimp only at h
                          split at h
                          · cases h
                          · split at h <;> cases h
                    · simp only [beq_false_of_ne hr, Bool.false_eq_true, ↓reduceIte] at h
                      split at h
                      · cases h
                      · split at h <;> cases h
  | moveWide w' op rd imm16 hw =>
      refine ⟨fun _ _ _ _ h => ⟨h, rfl⟩, ?_, ?_⟩
      · intro _ _ _ h
        dsimp only [checkArm64AtomNonRelocStepFast] at h
        repeat (first | split at h | cases h)
      · intro extra remAfter st' fs' h
        refine ⟨h, rfl, ?_⟩
        cases w' with
        | W32 =>
            cases op with
            | MOVK | MOVZ | MOVN => simp only [checkArm64AtomNonRelocStepFast] at h; split at h <;> cases h
        | W64 =>
        cases op with
        | MOVK | MOVN => simp only [checkArm64AtomNonRelocStepFast] at h; split at h <;> cases h
        | MOVZ =>
            cases rd with
            | sp | xzr => simp only [checkArm64AtomNonRelocStepFast] at h; split at h <;> cases h
            | gpr r =>
                simp only [checkArm64AtomNonRelocStepFast] at h
                by_cases hr : r = 27#5
                · subst hr
                  simp only [beq_self_eq_true, ↓reduceIte] at h
                  cases hGM : checkArm64AtomGoMultiInsnFast atom cc curOff n remRest
                      (.moveWide .W64 .MOVZ (.gpr 27#5) imm16 hw) st freeSlots with
                  | some res => rw [hGM] at h; cases h; rfl
                  | none => rw [hGM] at h; dsimp only at h; split at h <;> cases h
                · simp only [beq_false_of_ne hr, Bool.false_eq_true, ↓reduceIte] at h
                  split at h <;> cases h
  | _ =>
      refine ⟨fun _ _ _ _ h => ⟨h, rfl⟩, ?_, ?_⟩
      · intro _ _ _ h
        dsimp only [checkArm64AtomNonRelocStepFast] at h
        repeat (first | split at h | cases h)
      · intro _ _ _ _ h
        dsimp only [checkArm64AtomNonRelocStepFast] at h
        repeat (first | split at h | cases h)


private theorem checkArm64AtomBlockInsnsFastLoop_forbid_mono (atom : CodeAtom)
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc) (hints : Arm64AtomHints)
    (mcfg0 : MachCFG Instr) (initFreeSlots : List Int)
    (entryLocs : BlockId → LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap Arm64Loc) (blkRetState : BlockId → SavedLocState)
    (localBaseOff : Option Int) (anyBlkD64 : Bool) (term : Term) :
    ∀ (count curOff : Nat) (prevW? : Option (BitVec 32)) (remBytes : List (BitVec 8))
      (st : Arm64StepState) (freeSlots : List Int)
      (d64Spills : List (Arm64Loc × Int)) (remOps : List Op),
      checkArm64AtomBlockInsnsFastLoop atom ccTable cc hints mcfg0 initFreeSlots
        entryLocs blkSpOff blkSaved blkRetState localBaseOff anyBlkD64 true term
        count curOff prevW? remBytes st freeSlots d64Spills remOps = true →
      checkArm64AtomBlockInsnsFastLoop atom ccTable cc hints mcfg0 initFreeSlots
        entryLocs blkSpOff blkSaved blkRetState localBaseOff anyBlkD64 false term
        count curOff prevW? remBytes st freeSlots d64Spills remOps = true := by
  intro count
  induction count using Nat.strongRecOn with
  | ind count ih =>
  cases count with
  | zero => intro _ _ _ _ _ _ _ h; exact h
  | succ n =>
      intro curOff prevW? remBytes st freeSlots d64Spills remOps h
      unfold checkArm64AtomBlockInsnsFastLoop at h ⊢
      cases hRel : relocSiteAt atom.relocs curOff with
      | some r =>
          simp only [hRel] at h ⊢
          split at h
          · rename_i hc; simp [hc] at h ⊢; exact h
          · rename_i hc; simp only [hc]
            split at h
            · rename_i hc2; simp only [hc2, ↓reduceIte]
              split at h
              · rename_i hc3; simp only [hc3, ↓reduceIte]; exact h
              · rename_i hc3; simp only [hc3]
                cases hS : checkArm64AtomSingleAdrpRem atom cc hints curOff r prevW?
                    (word32OfRem remBytes) (word32OfRem (remBytes.drop 4)) st remOps with
                | some res =>
                    simp only [hS] at h ⊢
                    exact ih n (by omega) _ _ _ _ _ _ _ h
                | none =>
                    simp only [hS] at h ⊢
                    cases n with
                    | zero => cases h
                    | succ n' =>
                        cases remOps with
                        | nil => cases h
                        | cons op opsRest =>
                            dsimp only at h ⊢
                            cases hAA : checkArm64AtomAdrpAddRem atom cc hints curOff r remBytes
                                (word32OfRem remBytes) (word32OfRem (remBytes.drop 4)) st op with
                            | some st' =>
                                simp only [hAA] at h ⊢
                                exact ih n' (by omega) _ _ _ _ _ _ _ h
                            | none => simp [hAA] at h
            · rename_i hc2; simp only [hc2]
              split at h
              · rename_i hc3; simp only [hc3, ↓reduceIte]
                cases h1 : checkArm64AtomSingleAddLo12Rem atom cc hints curOff r prevW?
                    (word32OfRem remBytes) (word32OfRem (remBytes.drop 4)) st remOps with
                | some res => simp only [h1] at h ⊢; exact ih n (by omega) _ _ _ _ _ _ _ h
                | none =>
                    simp only [h1] at h ⊢
                    cases h2 : checkArm64AtomStandaloneRelocRem atom cc hints curOff r prevW?
                        (word32OfRem remBytes) (word32OfRem (remBytes.drop 4)) st remOps with
                    | some res => simp only [h2] at h ⊢; exact ih n (by omega) _ _ _ _ _ _ _ h
                    | none => simp [h2] at h
              · rename_i hc3; simp only [hc3]
                split at h
                · rename_i hc4; simp only [hc4, ↓reduceIte]
                  cases h1 : checkArm64AtomLdstLo12Rem atom cc hints curOff r prevW?
                      (word32OfRem remBytes) (word32OfRem (remBytes.drop 4)) st remOps with
                  | some res => simp only [h1] at h ⊢; exact ih n (by omega) _ _ _ _ _ _ _ h
                  | none =>
                      simp only [h1] at h ⊢
                      cases h2 : checkArm64AtomLdstLo12ExtRem atom cc hints curOff r prevW?
                          (word32OfRem remBytes) (word32OfRem (remBytes.drop 4)) st remOps with
                      | some res => simp only [h2] at h ⊢; exact ih n (by omega) _ _ _ _ _ _ _ h
                      | none =>
                          simp only [h2] at h ⊢
                          cases h3 : checkArm64AtomStandaloneRelocRem atom cc hints curOff r prevW?
                              (word32OfRem remBytes) (word32OfRem (remBytes.drop 4)) st remOps with
                          | some res => simp only [h3] at h ⊢; exact ih n (by omega) _ _ _ _ _ _ _ h
                          | none => simp [h3] at h
                · rename_i hc4; simp only [hc4]
                  split at h
                  · rename_i hc5; simp only [hc5, ↓reduceIte]
                    cases h1 : checkArm64AtomAdrpGotRem atom cc hints curOff r prevW?
                        (word32OfRem remBytes) (word32OfRem (remBytes.drop 4)) st remOps with
                    | some res => simp only [h1] at h ⊢; exact ih n (by omega) _ _ _ _ _ _ _ h
                    | none =>
                        simp only [h1] at h ⊢
                        cases h2 : checkArm64AtomSingleAdrpRem atom cc hints curOff r prevW?
                            (word32OfRem remBytes) (word32OfRem (remBytes.drop 4)) st remOps with
                        | some res => simp only [h2] at h ⊢; exact ih n (by omega) _ _ _ _ _ _ _ h
                        | none =>
                            simp only [h2] at h ⊢
                            cases n with
                            | zero => cases h
                            | succ n' =>
                                cases h3 : checkArm64AtomGotPairRem atom cc hints curOff
                                    (word32OfRem remBytes) (word32OfRem (remBytes.drop 4)) st remOps with
                                | some res => simp only [h3] at h ⊢; exact ih n' (by omega) _ _ _ _ _ _ _ h
                                | none => simp [h3] at h
                  · rename_i hc5; simp only [hc5]
                    split at h
                    · rename_i hc6; simp only [hc6, ↓reduceIte]
                      cases h1 : checkArm64AtomGotLdrRem atom cc hints curOff r prevW?
                          (word32OfRem remBytes) (word32OfRem (remBytes.drop 4)) st remOps with
                      | some res => simp only [h1] at h ⊢; exact ih n (by omega) _ _ _ _ _ _ _ h
                      | none =>
                          simp only [h1] at h ⊢
                          cases h2 : checkArm64AtomLdstLo12ExtRem atom cc hints curOff r prevW?
                              (word32OfRem remBytes) (word32OfRem (remBytes.drop 4)) st remOps with
                          | some res => simp only [h2] at h ⊢; exact ih n (by omega) _ _ _ _ _ _ _ h
                          | none => simp [h2] at h
                    · rename_i hc6; simp only [hc6]
                      split at h
                      · rename_i hc7; simp only [hc7, ↓reduceIte]
                        match n, remOps, h with
                        | n' + 3, op :: opsRest, h =>
                            dsimp only at h ⊢
                            cases hT : checkArm64AtomTlsDesc atom cc hints curOff st op with
                            | some st' => simp only [hT] at h ⊢; exact ih n' (by omega) _ _ _ _ _ _ _ h
                            | none => simp [hT] at h
                        | 0, _, h | 1, _, h | 2, _, h | _ + 3, [], h => cases h
                      · rename_i hc7; simp only [hc7]
                        cases hC : checkArm64AtomCall26OpsRem ccTable cc hints curOff r
                            (word32OfRem remBytes) st remOps with
                        | some res => simp only [hC] at h ⊢; exact ih n (by omega) _ _ _ _ _ _ _ h
                        | none => simp [hC] at h
      | none =>
          simp only [hRel] at h ⊢
          match remBytes, h with
          | b0 :: b1 :: b2 :: b3 :: remRest, h =>
              dsimp only at h ⊢
              cases hDec : _root_.Arm64.decode (b3 ++ b2 ++ b1 ++ b0) with
              | none => simp [hDec] at h
              | some insn =>
                  simp only [hDec] at h ⊢
                  cases n with
                  | zero =>
                      dsimp only at h ⊢
                      cases hBad : checkArm64AtomBadInsn true (b3 ++ b2 ++ b1 ++ b0) insn with
                      | true => simp [hBad] at h
                      | false =>
                          have hBadF := checkArm64AtomBadInsn_mono hBad
                          simp only [hBad, Bool.false_eq_true, ↓reduceIte] at h
                          simp only [hBadF, Bool.false_eq_true, ↓reduceIte]
                          cases hT1 : checkArm64AtomTailBrFast ccTable cc hints curOff insn st remOps term with
                          | true => simp only [hT1, ↓reduceIte] at h ⊢; exact h
                          | false =>
                              simp only [hT1, Bool.false_eq_true, ↓reduceIte] at h ⊢
                              cases hT2 : checkArm64AtomSwitchFast atom hints mcfg0 entryLocs blkSpOff blkSaved blkRetState
                                  curOff insn st remOps term with
                              | true => simp only [hT2, ↓reduceIte] at h ⊢; exact h
                              | false =>
                                  simp only [hT2, Bool.false_eq_true, ↓reduceIte] at h ⊢
                                  cases hT3 : checkArm64Term cc mcfg0 entryLocs blkSpOff blkSaved blkRetState
                                      (BitVec.ofNat 64 curOff) insn st remOps term with
                                  | true => simp only [hT3, ↓reduceIte] at h ⊢; exact h
                                  | false =>
                                      simp only [hT3, Bool.false_eq_true, ↓reduceIte] at h ⊢
                                      cases hStep : checkArm64AtomNonRelocStepFast atom ccTable cc hints
                                          localBaseOff anyBlkD64 true 0 curOff (b3 ++ b2 ++ b1 ++ b0)
                                          remRest insn st freeSlots d64Spills remOps with
                                      | step1 st' fs' d64' opsRest =>
                                          have hStepF := (checkArm64AtomNonRelocStepFast_forbid_mono
                                            atom ccTable cc hints localBaseOff anyBlkD64 0 curOff
                                            (b3 ++ b2 ++ b1 ++ b0) remRest insn st freeSlots d64Spills remOps).1
                                            st' fs' d64' opsRest hStep
                                          simp only [hStep] at h
                                          simp only [hStepF.1]
                                          exact ih 0 (by omega) _ _ _ _ _ _ _ h
                                      | probe5 _ _ _ => simp [hStep] at h
                                      | goMulti _ _ _ _ => simp [hStep] at h
                                      | fail => simp [hStep] at h
                  | succ m =>
                      dsimp only at h ⊢
                      cases hStep : checkArm64AtomNonRelocStepFast atom ccTable cc hints
                          localBaseOff anyBlkD64 true (m + 1) curOff (b3 ++ b2 ++ b1 ++ b0)
                          remRest insn st freeSlots d64Spills remOps with
                      | step1 st' fs' d64' opsRest =>
                          have hStepF := (checkArm64AtomNonRelocStepFast_forbid_mono
                            atom ccTable cc hints localBaseOff anyBlkD64 (m + 1) curOff
                            (b3 ++ b2 ++ b1 ++ b0) remRest insn st freeSlots d64Spills remOps).1
                            st' fs' d64' opsRest hStep
                          simp only [hStep] at h
                          simp only [hStepF.1]
                          exact ih (m + 1) (by omega) _ _ _ _ _ _ _ h
                      | probe5 remRest20 st' opsRest =>
                          have hStepF := (checkArm64AtomNonRelocStepFast_forbid_mono
                            atom ccTable cc hints localBaseOff anyBlkD64 (m + 1) curOff
                            (b3 ++ b2 ++ b1 ++ b0) remRest insn st freeSlots d64Spills remOps).2.1
                            remRest20 st' opsRest hStep
                          simp only [hStep] at h
                          simp only [hStepF.1]
                          match m, h with
                          | n' + 3, h => exact ih n' (by omega) _ _ _ _ _ _ _ h
                          | 0, h | 1, h | 2, h => cases h
                      | goMulti extra remAfter st' fs' =>
                          have hStepF := (checkArm64AtomNonRelocStepFast_forbid_mono
                            atom ccTable cc hints localBaseOff anyBlkD64 (m + 1) curOff
                            (b3 ++ b2 ++ b1 ++ b0) remRest insn st freeSlots d64Spills remOps).2.2
                            extra remAfter st' fs' hStep
                          simp only [hStep] at h
                          simp only [hStepF.1]
                          match extra, m, h with
                          | 1, n', h => exact ih n' (by omega) _ _ _ _ _ _ _ h
                          | 2, n' + 1, h => exact ih n' (by omega) _ _ _ _ _ _ _ h
                          | 3, n' + 2, h => exact ih n' (by omega) _ _ _ _ _ _ _ h
                          | 4, n' + 3, h => exact ih n' (by omega) _ _ _ _ _ _ _ h
                          | 0, _, h | 2, 0, h | 3, 0, h | 3, 1, h | 4, 0, h | 4, 1, h | 4, 2, h | _ + 5, _, h => cases h
                      | fail => simp [hStep] at h
          | [], h | [_], h | [_, _], h | [_, _, _], h => cases h

private theorem matchJumpTableLoad?_noTpidr {insn : Instr} {res}
    (h : matchJumpTableLoad? insn = some res) : insnUsesTpidr insn = false := by
  unfold matchJumpTableLoad? at h
  split at h <;> first | cases h | rfl

private theorem matchJumpTableMid?_noTpidr {i2 i3 : Instr} {res}
    (h : matchJumpTableMid? i2 i3 = some res) :
    insnUsesTpidr i2 = false ∧ insnUsesTpidr i3 = false := by
  unfold matchJumpTableMid? at h
  split at h
  · cases h3 : matchJumpTableLoad? i3 with
    | none => simp [h3] at h
    | some _ => exact ⟨rfl, matchJumpTableLoad?_noTpidr h3⟩
  · cases h2 : matchJumpTableLoad? i2 with
    | none => simp [h2] at h
    | some _ => exact ⟨matchJumpTableLoad?_noTpidr h2, rfl⟩
  · cases h

private theorem matchJumpTableAdd?_noTpidr {k : JumpTableLoadKind} {insn : Instr} {res}
    (h : matchJumpTableAdd? k insn = some res) : insnUsesTpidr insn = false := by
  unfold matchJumpTableAdd? at h
  split at h <;> first | cases h | rfl

private theorem checkArm64AtomJumpTableRem_noTpidr (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (mcfg0 : MachCFG Instr)
    (entryLocs : BlockId → LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap Arm64Loc) (blkRetState : BlockId → SavedLocState)
    (curOff : Nat) (remBytes : List (BitVec 8)) (w0 w1 : BitVec 32)
    (st : Arm64StepState) (term : Term)
    (hRem : remBytes = atom.bytes.drop curOff)
    (hw0 : w0 = word32OfBytesLE atom.bytes curOff)
    (hw1 : w1 = word32OfBytesLE atom.bytes (curOff + 4))
    (hAl : curOff % 4 = 0)
    (hJt : checkArm64AtomJumpTableRem atom cc hints mcfg0 entryLocs blkSpOff blkSaved blkRetState
      curOff remBytes w0 w1 st term = true) :
    (relaxableAdrpAddAt atom curOff).isSome = true ∧
    checkAtomNoTpidrBlockInsnsSlow atom 4 (curOff + 8) = true := by
  unfold checkArm64AtomJumpTableRem at hJt
  cases term with
  | switch scrut arms defTgt =>
      cases defTgt with
      | some _ => cases hJt
      | none =>
          dsimp only at hJt
          cases hFind : hints.jumpTablesExt.find? (fun jt => jt.off == curOff) with
          | none => simp [hFind] at hJt
          | some d =>
              simp only [hFind] at hJt
              cases hRel : relaxableAdrpAddWords atom.relocs curOff w0 w1 with
              | none => simp [hRel] at hJt
              | some pair =>
                  rcases pair with ⟨tblRdBits, r1⟩
                  simp only [hRel] at hJt
                  have hRelaxAt : relaxableAdrpAddAt atom curOff = some (tblRdBits, r1) := by
                    rw [← relaxableAdrpAddWords_eq atom curOff hw0 hw1, hRel]
                  cases hDr : hints.dataRefs.find? (fun dr =>
                      (dr.sym == d.tblSym) && (dr.symAddend == d.tblAddend) &&
                      (dr.target == r1.target) && (dr.addend == r1.addend)) with
                  | none => simp [hDr] at hJt
                  | some _ =>
                      simp only [hDr] at hJt
                      split at hJt
                      · cases hJt
                      · rename_i hNotBadLen
                        have hLen24 : curOff + 24 ≤ atom.bytes.length := by
                          simp only [Bool.not_eq_true', Bool.and_eq_false_iff] at hNotBadLen
                          have h24 : hasAtLeastBytes 24 remBytes = true := by
                            cases hHB : hasAtLeastBytes 24 remBytes with
                            | true => rfl
                            | false => simp [hAl, hHB] at hNotBadLen
                          rw [hasAtLeastBytes_drop (by omega) hRem, decide_eq_true_eq] at h24
                          exact h24
                        split at hJt
                        · cases hJt
                        · rename_i hNoRels
                          have hR8 : relocSiteAt atom.relocs (curOff + 8) = none := by
                            cases h : relocSiteAt atom.relocs (curOff + 8) with
                            | none => rfl
                            | some _ => simp [h] at hNoRels
                          have hR12 : relocSiteAt atom.relocs (curOff + 12) = none := by
                            cases h : relocSiteAt atom.relocs (curOff + 12) with
                            | none => rfl
                            | some _ => simp [h] at hNoRels
                          have hR16 : relocSiteAt atom.relocs (curOff + 16) = none := by
                            cases h : relocSiteAt atom.relocs (curOff + 16) with
                            | none => rfl
                            | some _ => simp [h] at hNoRels
                          have hR20 : relocSiteAt atom.relocs (curOff + 20) = none := by
                            cases h : relocSiteAt atom.relocs (curOff + 20) with
                            | none => rfl
                            | some _ => simp [h] at hNoRels
                          have hDrop8 : remBytes.drop 8 = atom.bytes.drop (curOff + 8) := by
                            rw [hRem, List.drop_drop, Nat.add_comm]
                          have hDrop12 : (remBytes.drop 8).drop 4 = atom.bytes.drop (curOff + 12) := by
                            rw [hDrop8, List.drop_drop]
                          have hDrop16 : ((remBytes.drop 8).drop 4).drop 4 = atom.bytes.drop (curOff + 16) := by
                            rw [hDrop12, List.drop_drop]
                          have hDrop20 : (((remBytes.drop 8).drop 4).drop 4).drop 4 = atom.bytes.drop (curOff + 20) := by
                            rw [hDrop16, List.drop_drop]
                          have hw2 : word32OfRem (remBytes.drop 8) = word32OfBytesLE atom.bytes (curOff + 8) :=
                            word32OfRem_eq hDrop8
                          have hw3 : word32OfRem ((remBytes.drop 8).drop 4) = word32OfBytesLE atom.bytes (curOff + 12) :=
                            word32OfRem_eq hDrop12
                          have hw4 : word32OfRem (((remBytes.drop 8).drop 4).drop 4) = word32OfBytesLE atom.bytes (curOff + 16) :=
                            word32OfRem_eq hDrop16
                          have hw5 : word32OfRem ((((remBytes.drop 8).drop 4).drop 4).drop 4) = word32OfBytesLE atom.bytes (curOff + 20) :=
                            word32OfRem_eq hDrop20
                          unfold checkArm64AtomJumpTableTail at hJt
                          rw [hw2, hw3, hw4, hw5] at hJt
                          split at hJt
                          · rename_i i2 i3 i4 brRn hd2 hd3 hd4 hd5
                            cases hMid : matchJumpTableMid? i2 i3 with
                            | none => simp [hMid] at hJt
                            | some midRes =>
                                simp only [hMid] at hJt
                                cases hAdd : matchJumpTableAdd? midRes.2.1 i4 with
                                | none => simp [hAdd] at hJt
                                | some _ =>
                                    have ⟨hi2, hi3⟩ := matchJumpTableMid?_noTpidr hMid
                                    have hi4 := matchJumpTableAdd?_noTpidr hAdd
                                    refine ⟨by simp [hRelaxAt], ?_⟩
                                    unfold checkAtomNoTpidrBlockInsnsSlow
                                    have hB8 : (curOff + 8) % 4 = 0 ∧ curOff + 8 + 4 ≤ atom.bytes.length := by omega
                                    simp only [hR8, decide_eq_true hB8, Bool.not_true, Bool.false_eq_true,
                                      ↓reduceIte, hd2, hi2, Bool.not_false, Bool.true_and]
                                    unfold checkAtomNoTpidrBlockInsnsSlow
                                    have hB12 : (curOff + 12) % 4 = 0 ∧ curOff + 12 + 4 ≤ atom.bytes.length := by omega
                                    have hOff12 : curOff + 8 + 4 = curOff + 12 := by omega
                                    rw [hOff12]
                                    simp only [hR12, decide_eq_true hB12, Bool.not_true, Bool.false_eq_true,
                                      ↓reduceIte, hd3, hi3, Bool.not_false, Bool.true_and]
                                    unfold checkAtomNoTpidrBlockInsnsSlow
                                    have hB16 : (curOff + 16) % 4 = 0 ∧ curOff + 16 + 4 ≤ atom.bytes.length := by omega
                                    have hOff16 : curOff + 12 + 4 = curOff + 16 := by omega
                                    rw [hOff16]
                                    simp only [hR16, decide_eq_true hB16, Bool.not_true, Bool.false_eq_true,
                                      ↓reduceIte, hd4, hi4, Bool.not_false, Bool.true_and]
                                    unfold checkAtomNoTpidrBlockInsnsSlow
                                    have hB20 : (curOff + 20) % 4 = 0 ∧ curOff + 20 + 4 ≤ atom.bytes.length := by omega
                                    have hOff20 : curOff + 16 + 4 = curOff + 20 := by omega
                                    rw [hOff20]
                                    simp only [hR20, decide_eq_true hB20, Bool.not_true, Bool.false_eq_true,
                                      ↓reduceIte, hd5, insnUsesTpidr, Bool.not_false, Bool.true_and]
                                    rfl
                          · cases hJt
  | _ => cases hJt

private theorem takeWord32LE?_some_of_drop {bs rem rem' : List (BitVec 8)} {off : Nat} {w : BitVec 32}
    (hRem : rem = bs.drop off) (hTake : takeWord32LE? rem = some (w, rem')) :
    off + 4 ≤ bs.length ∧ w = word32OfBytesLE bs off ∧ rem' = bs.drop (off + 4) := by
  by_cases hLe : off + 4 ≤ bs.length
  · have hEq := (takeWord32LE?_of_drop hRem).1 hLe
    rw [hEq] at hTake
    cases hTake
    exact ⟨hLe, rfl, rfl⟩
  · have hEq := (takeWord32LE?_of_drop hRem).2 hLe
    rw [hEq] at hTake
    cases hTake

private theorem checkArm64AtomStackProbeFast_noTpidr (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (localBaseOff : Option Int) (curOff : Nat) (remRest remRest20 : List (BitVec 8))
    (insn : Instr) (st st' : Arm64StepState) (remOps opsRest : List Op)
    (hRemRest : remRest = atom.bytes.drop (curOff + 4))
    (hAl : curOff % 4 = 0)
    (hPF : checkArm64AtomStackProbeFast atom cc localBaseOff curOff remRest insn st remOps =
      some (remRest20, st', opsRest)) :
    remRest20 = atom.bytes.drop (curOff + 20) ∧
    ∀ n', checkAtomNoTpidrBlockInsnsSlow atom n' (curOff + 20) = true →
      checkAtomNoTpidrBlockInsnsSlow atom (n' + 4) (curOff + 4) = true := by
  unfold checkArm64AtomStackProbeFast at hPF
  split at hPF
  · rename_i limReg totalPages lb
    cases ht1 : takeWord32LE? remRest with
    | none => simp [ht1] at hPF
    | some p1 =>
        rcases p1 with ⟨w1, r8⟩
        simp only [ht1] at hPF
        have ⟨hB1, hw1, hr8⟩ := takeWord32LE?_some_of_drop hRemRest ht1
        cases ht2 : takeWord32LE? r8 with
        | none => simp [ht2] at hPF
        | some p2 =>
            rcases p2 with ⟨w2, r12⟩
            simp only [ht2] at hPF
            have hr8' : r8 = atom.bytes.drop (curOff + 8) := by simpa [Nat.add_assoc] using hr8
            have ⟨hB2, hw2, hr12⟩ := takeWord32LE?_some_of_drop hr8' ht2
            cases ht3 : takeWord32LE? r12 with
            | none => simp [ht3] at hPF
            | some p3 =>
                rcases p3 with ⟨w3, r16⟩
                simp only [ht3] at hPF
                have hr12' : r12 = atom.bytes.drop (curOff + 12) := by simpa [Nat.add_assoc] using hr12
                have ⟨hB3, hw3, hr16⟩ := takeWord32LE?_some_of_drop hr12' ht3
                cases ht4 : takeWord32LE? r16 with
                | none => simp [ht4] at hPF
                | some p4 =>
                    rcases p4 with ⟨w4, r20⟩
                    simp only [ht4] at hPF
                    have hr16' : r16 = atom.bytes.drop (curOff + 16) := by simpa [Nat.add_assoc] using hr16
                    have ⟨hB4, hw4, hr20⟩ := takeWord32LE?_some_of_drop hr16' ht4
                    split at hPF
                    · rename_i hNoRels
                      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hNoRels
                      rcases hNoRels with ⟨⟨⟨hR4, hR8⟩, hR12⟩, hR16⟩
                      cases hLoop : checkArm64StackProbeLoopWords cc lb
                          (.addSubImm .W64 .SUB (.gpr limReg) .sp totalPages true)
                          w1 w2 w3 w4 st remOps with
                      | none => simp [hLoop] at hPF
                      | some res =>
                          simp only [hLoop, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hPF
                          have hR20Eq : remRest20 = atom.bytes.drop (curOff + 20) := by
                            rw [← hPF.1]; simpa [Nat.add_assoc] using hr20
                          unfold checkArm64StackProbeLoopWords at hLoop
                          dsimp only at hLoop
                          split at hLoop
                          · split at hLoop
                            · split at hLoop
                              · split at hLoop
                                · rename_i stepPages hd1
                                  split at hLoop
                                  · split at hLoop
                                    · rename_i hMid4
                                      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hMid4
                                      rcases hMid4 with ⟨hMid, hd4⟩
                                      refine ⟨hR20Eq, ?_⟩
                                      intro n' hTail
                                      have hB4' : (curOff + 4) % 4 = 0 ∧ curOff + 4 + 4 ≤ atom.bytes.length := by omega
                                      have hB8' : (curOff + 8) % 4 = 0 ∧ curOff + 8 + 4 ≤ atom.bytes.length := by omega
                                      have hB12' : (curOff + 12) % 4 = 0 ∧ curOff + 12 + 4 ≤ atom.bytes.length := by omega
                                      have hB16' : (curOff + 16) % 4 = 0 ∧ curOff + 16 + 4 ≤ atom.bytes.length := by omega
                                      have hO8 : curOff + 4 + 4 = curOff + 8 := by omega
                                      have hO12 : curOff + 8 + 4 = curOff + 12 := by omega
                                      have hO16 : curOff + 12 + 4 = curOff + 16 := by omega
                                      have hO20 : curOff + 16 + 4 = curOff + 20 := by omega
                                      rw [hw1] at hd1; rw [hw2, hw3] at hMid; rw [hw4] at hd4
                                      unfold checkAtomNoTpidrBlockInsnsSlow
                                      simp only [hR4, decide_eq_true hB4', Bool.not_true, Bool.false_eq_true,
                                        ↓reduceIte, hd1, insnUsesTpidr, Bool.not_false, Bool.true_and, hO8]
                                      rcases hMid with ⟨hd2, hd3⟩ | ⟨hd2, hd3⟩
                                      · unfold checkAtomNoTpidrBlockInsnsSlow
                                        simp only [hR8, decide_eq_true hB8', Bool.not_true, Bool.false_eq_true,
                                          ↓reduceIte, hd2, insnUsesTpidr, Bool.not_false, Bool.true_and, hO12]
                                        unfold checkAtomNoTpidrBlockInsnsSlow
                                        simp only [hR12, decide_eq_true hB12', Bool.not_true, Bool.false_eq_true,
                                          ↓reduceIte, hd3, insnUsesTpidr, Bool.not_false, Bool.true_and, hO16]
                                        unfold checkAtomNoTpidrBlockInsnsSlow
                                        simp only [hR16, decide_eq_true hB16', Bool.not_true, Bool.false_eq_true,
                                          ↓reduceIte, hd4, insnUsesTpidr, Bool.not_false, Bool.true_and, hO20]
                                        exact hTail
                                      · unfold checkAtomNoTpidrBlockInsnsSlow
                                        simp only [hR8, decide_eq_true hB8', Bool.not_true, Bool.false_eq_true,
                                          ↓reduceIte, hd2, insnUsesTpidr, Bool.not_false, Bool.true_and, hO12]
                                        unfold checkAtomNoTpidrBlockInsnsSlow
                                        simp only [hR12, decide_eq_true hB12', Bool.not_true, Bool.false_eq_true,
                                          ↓reduceIte, hd3, insnUsesTpidr, Bool.not_false, Bool.true_and, hO16]
                                        unfold checkAtomNoTpidrBlockInsnsSlow
                                        simp only [hR16, decide_eq_true hB16', Bool.not_true, Bool.false_eq_true,
                                          ↓reduceIte, hd4, insnUsesTpidr, Bool.not_false, Bool.true_and, hO20]
                                        exact hTail
                                    · cases hLoop
                                  · cases hLoop
                                · cases hLoop
                              · cases hLoop
                            · cases hLoop
                          · cases hLoop
                    · cases hPF
  · cases hPF

private theorem decodeNoRelocAt_step_noTpidr {atom : CodeAtom} {off n : Nat} {insn : Instr}
    (hDec : decodeNoRelocAt atom off = some insn)
    (hNoTp : insnUsesTpidr insn = false)
    (hNext : checkAtomNoTpidrBlockInsnsSlow atom n (off + 4) = true) :
    checkAtomNoTpidrBlockInsnsSlow atom (n + 1) off = true := by
  unfold decodeNoRelocAt at hDec
  split at hDec
  · rename_i hc
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, decide_eq_true_eq] at hc
    unfold checkAtomNoTpidrBlockInsnsSlow
    simp only [hc.1, decide_eq_true hc.2, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      hDec, hNoTp, Bool.not_false, Bool.true_and, hNext]
  · cases hDec

private theorem checkArm64AtomGoMultiInsnFast_noTpidr (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (curOff n extra : Nat) (remRest remAfter : List (BitVec 8))
    (insn0 : Instr) (st st' : Arm64StepState) (freeSlots fs' : List Int)
    (hRemRest : remRest = atom.bytes.drop (curOff + 4))
    (hAl : curOff % 4 = 0)
    (hGM : checkArm64AtomGoMultiInsnFast atom cc curOff n remRest insn0 st freeSlots =
      some (extra, st', fs', remAfter)) :
    remAfter = atom.bytes.drop (curOff + 4 * (extra + 1)) ∧
    ∀ n', checkAtomNoTpidrBlockInsnsSlow atom n' (curOff + 4 * (extra + 1)) = true →
      checkAtomNoTpidrBlockInsnsSlow atom (n' + extra) (curOff + 4) = true := by
  have hEq := checkArm64AtomGoMultiInsnFast_eq_slow atom cc curOff n remRest insn0 st freeSlots hRemRest hAl
  rw [hGM] at hEq
  rcases hEq with ⟨hSlow, hRemA, _⟩
  refine ⟨hRemA, fun n' hTail => ?_⟩
  have hO8 : curOff + 4 + 4 = curOff + 8 := by omega
  have hO12 : curOff + 8 + 4 = curOff + 12 := by omega
  have hO16 : curOff + 12 + 4 = curOff + 16 := by omega
  have hO20 : curOff + 16 + 4 = curOff + 20 := by omega
  unfold checkArm64AtomGoMultiInsn at hSlow
  cases insn0 with
  | moveWide w op rd imm16 hw =>
      cases w <;> cases op <;> cases rd <;> try cases hSlow
      rename_i r
      by_cases hr : r = 27#5
      · subst hr
        cases n with
        | zero => cases hSlow
        | succ n0 =>
            dsimp only at hSlow
            cases h1 : decodeNoRelocAt atom (curOff + 4) with
            | none => simp [h1] at hSlow
            | some i1 =>
                simp only [h1] at hSlow
                cases hE1 : checkArm64AtomGoLargeEpilogue cc (.moveWide .W64 .MOVZ (.gpr 27#5) imm16 hw) i1 st with
                | some _ =>
                    simp only [hE1] at hSlow; cases hSlow
                    have hNoTp1 : insnUsesTpidr i1 = false := by
                      cases i1 with
                      | sysReg _ _ _ | system _ _ => simp [checkArm64AtomGoLargeEpilogue, checkArm64AtomGoLargeEpilogueTail] at hE1
                      | _ => rfl
                    exact decodeNoRelocAt_step_noTpidr h1 hNoTp1 (by simpa [hO8] using hTail)
                | none =>
                    simp only [hE1] at hSlow
                    split at hSlow
                    · cases h2 : decodeNoRelocAt atom (curOff + 8) with
                      | none => simp [h2] at hSlow
                      | some i2 =>
                          simp only [h2] at hSlow
                          cases hE2 : checkArm64AtomGoLargeEpilogueMovk cc (.moveWide .W64 .MOVZ (.gpr 27#5) imm16 hw) i1 i2 st with
                          | some _ =>
                              simp only [hE2] at hSlow; cases hSlow
                              have hNoTp1 : insnUsesTpidr i1 = false := by
                                cases i1 with
                                | sysReg _ _ _ | system _ _ => simp [checkArm64AtomGoLargeEpilogueMovk] at hE2
                                | _ => rfl
                              have hNoTp2 : insnUsesTpidr i2 = false := by
                                cases i2 with
                                | sysReg _ _ _ | system _ _ =>
                                    simp only [checkArm64AtomGoLargeEpilogueMovk, checkArm64AtomGoLargeEpilogueTail] at hE2
                                    split at hE2 <;> cases hE2
                                | _ => rfl
                              exact decodeNoRelocAt_step_noTpidr h1 hNoTp1 (by
                                rw [hO8]
                                exact decodeNoRelocAt_step_noTpidr h2 hNoTp2 (by simpa [hO12] using hTail))
                          | none =>
                              simp only [hE2] at hSlow
                              split at hSlow
                              · cases h3 : decodeNoRelocAt atom (curOff + 12) with
                                | none => simp [h3] at hSlow
                                | some i3 =>
                                    simp only [h3] at hSlow
                                    cases hP1 : checkArm64AtomGoLargePrologue cc (.moveWide .W64 .MOVZ (.gpr 27#5) imm16 hw) i1 i2 i3 st freeSlots with
                                    | some _ =>
                                        simp only [hP1] at hSlow; cases hSlow
                                        have hNoTp1 : insnUsesTpidr i1 = false := by
                                          cases i1 with
                                          | sysReg _ _ _ | system _ _ => simp [checkArm64AtomGoLargePrologue, checkArm64AtomGoLargePrologueTail] at hP1
                                          | _ => rfl
                                        have hNoTp2 : insnUsesTpidr i2 = false := by
                                          cases i2 with
                                          | sysReg _ _ _ | system _ _ =>
                                              simp only [checkArm64AtomGoLargePrologue, checkArm64AtomGoLargePrologueTail] at hP1
                                              first | cases hP1 | (split at hP1 <;> cases hP1)
                                          | _ => rfl
                                        have hNoTp3 : insnUsesTpidr i3 = false := by
                                          cases i3 with
                                          | sysReg _ _ _ | system _ _ =>
                                              simp only [checkArm64AtomGoLargePrologue, checkArm64AtomGoLargePrologueTail] at hP1
                                              first | cases hP1 | (split at hP1 <;> cases hP1)
                                          | _ => rfl
                                        exact decodeNoRelocAt_step_noTpidr h1 hNoTp1 (by
                                          rw [hO8]
                                          exact decodeNoRelocAt_step_noTpidr h2 hNoTp2 (by
                                            rw [hO12]
                                            exact decodeNoRelocAt_step_noTpidr h3 hNoTp3 (by simpa [hO16] using hTail)))
                                    | none =>
                                        simp only [hP1] at hSlow
                                        split at hSlow
                                        · cases h4 : decodeNoRelocAt atom (curOff + 16) with
                                          | none => simp [h4] at hSlow
                                          | some i4 =>
                                              simp only [h4] at hSlow
                                              cases hP2 : checkArm64AtomGoLargePrologueMovk cc (.moveWide .W64 .MOVZ (.gpr 27#5) imm16 hw) i1 i2 i3 i4 st freeSlots with
                                              | none => simp [hP2] at hSlow
                                              | some _ =>
                                                  simp only [hP2] at hSlow; cases hSlow
                                                  have hNoTp1 : insnUsesTpidr i1 = false := by
                                                    cases i1 with
                                                    | sysReg _ _ _ | system _ _ => simp [checkArm64AtomGoLargePrologueMovk] at hP2
                                                    | _ => rfl
                                                  have hNoTp2 : insnUsesTpidr i2 = false := by
                                                    cases i2 with
                                                    | sysReg _ _ _ | system _ _ =>
                                                        simp only [checkArm64AtomGoLargePrologueMovk, checkArm64AtomGoLargePrologueTail] at hP2
                                                        split at hP2 <;> cases hP2
                                                    | _ => rfl
                                                  have hNoTp3 : insnUsesTpidr i3 = false := by
                                                    cases i3 with
                                                    | sysReg _ _ _ | system _ _ =>
                                                        simp only [checkArm64AtomGoLargePrologueMovk, checkArm64AtomGoLargePrologueTail] at hP2
                                                        split at hP2 <;> cases hP2
                                                    | _ => rfl
                                                  have hNoTp4 : insnUsesTpidr i4 = false := by
                                                    cases i4 with
                                                    | sysReg _ _ _ | system _ _ =>
                                                        simp only [checkArm64AtomGoLargePrologueMovk, checkArm64AtomGoLargePrologueTail] at hP2
                                                        split at hP2 <;> cases hP2
                                                    | _ => rfl
                                                  exact decodeNoRelocAt_step_noTpidr h1 hNoTp1 (by
                                                    rw [hO8]
                                                    exact decodeNoRelocAt_step_noTpidr h2 hNoTp2 (by
                                                      rw [hO12]
                                                      exact decodeNoRelocAt_step_noTpidr h3 hNoTp3 (by
                                                        rw [hO16]
                                                        exact decodeNoRelocAt_step_noTpidr h4 hNoTp4 (by simpa [hO20] using hTail))))
                                        · cases hSlow
                              · cases hSlow
                    · cases hSlow
      · simp [hr] at hSlow
  | addSubImm w op rd rn imm12 shift12 =>
      cases w with
      | W32 => cases hSlow
      | W64 =>
      cases op with
      | ADD | ADDS | SUBS => cases hSlow
      | SUB =>
      cases rd with
      | sp | xzr => cases hSlow
      | gpr r =>
      cases rn with
      | gpr _ | xzr => simp at hSlow
      | sp =>
      by_cases hr : r = 20#5
      · subst hr
        cases n with
        | zero => cases hSlow
        | succ n1 =>
        cases n1 with
        | zero => cases hSlow
        | succ n0 =>
            dsimp only at hSlow
            cases h1 : decodeNoRelocAt atom (curOff + 4) with
            | none => simp [h1] at hSlow
            | some i1 =>
                cases h2 : decodeNoRelocAt atom (curOff + 8) with
                | none => simp [h1, h2] at hSlow
                | some i2 =>
                    simp only [h1, h2] at hSlow
                    cases hM : checkArm64AtomGoMedPrologue cc (.addSubImm .W64 .SUB (.gpr 20#5) .sp imm12 shift12) i1 i2 st freeSlots with
                    | none => simp [hM] at hSlow
                    | some _ =>
                        simp only [hM] at hSlow; cases hSlow
                        have hNoTp1 : insnUsesTpidr i1 = false := by
                          cases i1 with
                          | sysReg _ _ _ | system _ _ => simp [checkArm64AtomGoMedPrologue] at hM
                          | _ => rfl
                        have hNoTp2 : insnUsesTpidr i2 = false := by
                          cases i2 with
                          | sysReg _ _ _ | system _ _ =>
                              simp only [checkArm64AtomGoMedPrologue] at hM
                              first | cases hM | (split at hM <;> cases hM)
                          | _ => rfl
                        exact decodeNoRelocAt_step_noTpidr h1 hNoTp1 (by
                          rw [hO8]
                          exact decodeNoRelocAt_step_noTpidr h2 hNoTp2 (by simpa [hO12] using hTail))
      · simp [hr] at hSlow
  | _ => cases hSlow

private theorem checkArm64AtomBlockInsnsFastLoop_noTpidr_sound (atom : CodeAtom)
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc) (hints : Arm64AtomHints)
    (mcfg0 : MachCFG Instr) (initFreeSlots : List Int)
    (entryLocs : BlockId → LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap Arm64Loc) (blkRetState : BlockId → SavedLocState)
    (localBaseOff : Option Int) (anyBlkD64 : Bool) (term : Term) :
    ∀ (count curOff : Nat) (prevW? : Option (BitVec 32)) (remBytes : List (BitVec 8))
      (st : Arm64StepState) (freeSlots : List Int)
      (d64Spills : List (Arm64Loc × Int)) (remOps : List Op),
      (count ≠ 0 → remBytes = atom.bytes.drop curOff) →
      (count ≠ 0 → curOff % 4 = 0) →
      checkArm64AtomBlockInsnsFastLoop atom ccTable cc hints mcfg0 initFreeSlots
        entryLocs blkSpOff blkSaved blkRetState localBaseOff anyBlkD64 true term
        count curOff prevW? remBytes st freeSlots d64Spills remOps = true →
      checkAtomNoTpidrBlockInsnsSlow atom count curOff = true := by
  intro count
  induction count using Nat.strongRecOn with
  | ind count ih =>
  cases count with
  | zero => intro _ _ _ _ _ _ _ _ _ _; rfl
  | succ n =>
      intro curOff prevW? remBytes st freeSlots d64Spills remOps hRem0 hAl h
      have hRem : remBytes = atom.bytes.drop curOff := hRem0 (Nat.succ_ne_zero n)
      have hOffAl : curOff % 4 = 0 := hAl (Nat.succ_ne_zero n)
      have hDrop4 : remBytes.drop 4 = atom.bytes.drop (curOff + 4) := by
        rw [hRem, List.drop_drop, Nat.add_comm]
      have hDrop8 : (remBytes.drop 4).drop 4 = atom.bytes.drop (curOff + 8) := by
        rw [hDrop4, List.drop_drop]
      have hDrop12 : remBytes.drop 12 = atom.bytes.drop (curOff + 12) := by
        rw [hRem, List.drop_drop, Nat.add_comm]
      have hDrop16 : (remBytes.drop 12).drop 4 = atom.bytes.drop (curOff + 16) := by
        rw [hDrop12, List.drop_drop]
      have hw0 : word32OfRem remBytes = word32OfBytesLE atom.bytes curOff := word32OfRem_eq hRem
      have hw1 : word32OfRem (remBytes.drop 4) = word32OfBytesLE atom.bytes (curOff + 4) := word32OfRem_eq hDrop4
      unfold checkArm64AtomBlockInsnsFastLoop at h
      unfold checkAtomNoTpidrBlockInsnsSlow
      cases hRel : relocSiteAt atom.relocs curOff with
      | some r =>
          simp only [hRel] at h ⊢
          split at h
          · rename_i hJump
            simp only [hJump, ↓reduceIte]
            simp only [Bool.and_eq_true] at h
            exact h.1.1
          · rename_i hNotJump
            simp only [hNotJump]
            split at h
            · rename_i hAdrp
              simp only [hAdrp, ↓reduceIte]
              split at h
              · rename_i hJtCond
                simp only [Bool.and_eq_true, beq_iff_eq] at hJtCond
                rcases hJtCond with ⟨⟨hN5, _⟩, hJt⟩
                have ⟨hRelSome, hSlow4⟩ := checkArm64AtomJumpTableRem_noTpidr atom cc hints mcfg0
                  entryLocs blkSpOff blkSaved blkRetState curOff remBytes
                  (word32OfRem remBytes) (word32OfRem (remBytes.drop 4)) st term
                  hRem hw0 hw1 hOffAl hJt
                cases hRA : relaxableAdrpAddAt atom curOff with
                | none => simp [hRA] at hRelSome
                | some _ =>
                    subst hN5
                    exact hSlow4
              · cases hS : checkArm64AtomSingleAdrpRem atom cc hints curOff r prevW?
                    (word32OfRem remBytes) (word32OfRem (remBytes.drop 4)) st remOps with
                | some res =>
                    simp only [hS] at h
                    have hStand : isStandaloneRelocOffsetRem atom curOff r prevW?
                        (word32OfRem remBytes) (word32OfRem (remBytes.drop 4)) = true := by
                      unfold checkArm64AtomSingleAdrpRem at hS
                      split at hS
                      · split at hS
                        · rename_i hc; exact (Bool.and_eq_true _ _).mp hc |>.2
                        · cases hS
                      · cases hS
                    have hKind : r.kind = .adrpHi21 := beq_iff_eq.mp hAdrp
                    have hRelaxNone : relaxableAdrpAddAt atom curOff = none := by
                      simp only [isStandaloneRelocOffsetRem, hKind, Option.isNone_iff_eq_none] at hStand
                      rw [← relaxableAdrpAddWords_eq atom curOff hw0 hw1]
                      exact hStand
                    simp only [hRelaxNone]
                    exact ih n (by omega) (curOff + 4) (some (word32OfRem remBytes))
                      (remBytes.drop 4) res.1 freeSlots d64Spills res.2
                      (fun _ => hDrop4) (fun _ => by omega) h
                | none =>
                    simp only [hS] at h
                    cases n with
                    | zero => cases h
                    | succ n' =>
                        cases remOps with
                        | nil => cases h
                        | cons op opsRest =>
                            dsimp only at h
                            cases hAA : checkArm64AtomAdrpAddRem atom cc hints curOff r remBytes
                                (word32OfRem remBytes) (word32OfRem (remBytes.drop 4)) st op with
                            | none => simp [hAA] at h
                            | some st' =>
                                simp only [hAA] at h
                                have hTail := ih n' (by omega) (curOff + 8)
                                  (some (word32OfRem (remBytes.drop 4)))
                                  ((remBytes.drop 4).drop 4) st' freeSlots d64Spills opsRest
                                  (fun _ => hDrop8) (fun _ => by omega) h
                                have hR2 : ∃ r2, relocSiteAt atom.relocs (curOff + 4) = some r2 ∧
                                    r2.kind = .addLo12 := by
                                  unfold checkArm64AtomAdrpAddRem at hAA
                                  split at hAA
                                  · cases hAA
                                  · cases hSite : relocSiteAt atom.relocs (curOff + 4) with
                                    | none => simp [hSite] at hAA
                                    | some r2 =>
                                        simp only [hSite] at hAA
                                        split at hAA
                                        · rename_i hc
                                          simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at hc
                                          exact ⟨r2, rfl, hc.2.1⟩
                                        · cases hAA
                                cases relaxableAdrpAddAt atom curOff with
                                | some _ => exact hTail
                                | none =>
                                    rcases hR2 with ⟨r2, hSite, hK2⟩
                                    unfold checkAtomNoTpidrBlockInsnsSlow
                                    have hO8 : curOff + 4 + 4 = curOff + 8 := by omega
                                    simp [hSite, hK2, hO8, hTail]
            · rename_i hNotAdrp
              simp only [hNotAdrp]
              split at h
              · cases h1 : checkArm64AtomSingleAddLo12Rem atom cc hints curOff r prevW?
                    (word32OfRem remBytes) (word32OfRem (remBytes.drop 4)) st remOps with
                | some res =>
                    simp only [h1] at h
                    exact ih n (by omega) (curOff + 4) _ (remBytes.drop 4) res.1 freeSlots d64Spills res.2
                      (fun _ => hDrop4) (fun _ => by omega) h
                | none =>
                    simp only [h1] at h
                    cases h2 : checkArm64AtomStandaloneRelocRem atom cc hints curOff r prevW?
                        (word32OfRem remBytes) (word32OfRem (remBytes.drop 4)) st remOps with
                    | some res =>
                        simp only [h2] at h
                        exact ih n (by omega) (curOff + 4) _ (remBytes.drop 4) res.1 freeSlots d64Spills res.2
                          (fun _ => hDrop4) (fun _ => by omega) h
                    | none => simp [h2] at h
              · split at h
                · cases h1 : checkArm64AtomLdstLo12Rem atom cc hints curOff r prevW?
                      (word32OfRem remBytes) (word32OfRem (remBytes.drop 4)) st remOps with
                  | some res =>
                      simp only [h1] at h
                      exact ih n (by omega) (curOff + 4) _ (remBytes.drop 4) res.1 freeSlots d64Spills res.2
                        (fun _ => hDrop4) (fun _ => by omega) h
                  | none =>
                      simp only [h1] at h
                      cases h2 : checkArm64AtomLdstLo12ExtRem atom cc hints curOff r prevW?
                          (word32OfRem remBytes) (word32OfRem (remBytes.drop 4)) st remOps with
                      | some res =>
                          simp only [h2] at h
                          exact ih n (by omega) (curOff + 4) _ (remBytes.drop 4) res.1 freeSlots d64Spills res.2
                            (fun _ => hDrop4) (fun _ => by omega) h
                      | none =>
                          simp only [h2] at h
                          cases h3 : checkArm64AtomStandaloneRelocRem atom cc hints curOff r prevW?
                              (word32OfRem remBytes) (word32OfRem (remBytes.drop 4)) st remOps with
                          | some res =>
                              simp only [h3] at h
                              exact ih n (by omega) (curOff + 4) _ (remBytes.drop 4) res.1 freeSlots d64Spills res.2
                                (fun _ => hDrop4) (fun _ => by omega) h
                          | none => simp [h3] at h
                · split at h
                  · cases h1 : checkArm64AtomAdrpGotRem atom cc hints curOff r prevW?
                        (word32OfRem remBytes) (word32OfRem (remBytes.drop 4)) st remOps with
                    | some res =>
                        simp only [h1] at h
                        exact ih n (by omega) (curOff + 4) _ (remBytes.drop 4) res.1 freeSlots d64Spills res.2
                          (fun _ => hDrop4) (fun _ => by omega) h
                    | none =>
                        simp only [h1] at h
                        cases h2 : checkArm64AtomSingleAdrpRem atom cc hints curOff r prevW?
                            (word32OfRem remBytes) (word32OfRem (remBytes.drop 4)) st remOps with
                        | some res =>
                            simp only [h2] at h
                            exact ih n (by omega) (curOff + 4) _ (remBytes.drop 4) res.1 freeSlots d64Spills res.2
                              (fun _ => hDrop4) (fun _ => by omega) h
                        | none =>
                            simp only [h2] at h
                            cases n with
                            | zero => cases h
                            | succ n' =>
                                cases hGP : checkArm64AtomGotPairRem atom cc hints curOff
                                    (word32OfRem remBytes) (word32OfRem (remBytes.drop 4)) st remOps with
                                | none => simp [hGP] at h
                                | some res =>
                                    simp only [hGP] at h
                                    have hTail := ih n' (by omega) (curOff + 8) _
                                      ((remBytes.drop 4).drop 4) res.1 freeSlots d64Spills res.2
                                      (fun _ => hDrop8) (fun _ => by omega) h
                                    have hR2 : ∃ r2, relocSiteAt atom.relocs (curOff + 4) = some r2 ∧
                                        r2.kind = .ld64GotLo12Nc := by
                                      unfold checkArm64AtomGotPairRem at hGP
                                      split at hGP
                                      · cases hW : relaxableGotPairWords atom.relocs curOff
                                            (word32OfRem remBytes) (word32OfRem (remBytes.drop 4)) with
                                        | none => simp [hW] at hGP
                                        | some _ =>
                                            unfold relaxableGotPairWords at hW
                                            cases hS0 : relocSiteAt atom.relocs curOff with
                                            | none => simp [hS0] at hW
                                            | some r0 =>
                                                simp only [hS0] at hW
                                                split at hW
                                                · cases hW
                                                · cases hS1 : relocSiteAt atom.relocs (curOff + 4) with
                                                  | none => simp [hS1] at hW
                                                  | some r2 =>
                                                      simp only [hS1] at hW
                                                      split at hW
                                                      · rename_i hc
                                                        simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at hc
                                                        exact ⟨r2, rfl, hc.1⟩
                                                      · cases hW
                                      · cases hGP
                                    rcases hR2 with ⟨r2, hSite, hK2⟩
                                    unfold checkAtomNoTpidrBlockInsnsSlow
                                    have hO8 : curOff + 4 + 4 = curOff + 8 := by omega
                                    simp [hSite, hK2, hO8, hTail]
                  · split at h
                    · cases h1 : checkArm64AtomGotLdrRem atom cc hints curOff r prevW?
                          (word32OfRem remBytes) (word32OfRem (remBytes.drop 4)) st remOps with
                      | some res =>
                          simp only [h1] at h
                          exact ih n (by omega) (curOff + 4) _ (remBytes.drop 4) res.1 freeSlots d64Spills res.2
                            (fun _ => hDrop4) (fun _ => by omega) h
                      | none =>
                          simp only [h1] at h
                          cases h2 : checkArm64AtomLdstLo12ExtRem atom cc hints curOff r prevW?
                              (word32OfRem remBytes) (word32OfRem (remBytes.drop 4)) st remOps with
                          | some res =>
                              simp only [h2] at h
                              exact ih n (by omega) (curOff + 4) _ (remBytes.drop 4) res.1 freeSlots d64Spills res.2
                                (fun _ => hDrop4) (fun _ => by omega) h
                          | none => simp [h2] at h
                    · split at h
                      · match n, remOps, h with
                        | n' + 3, op :: opsRest, h =>
                            dsimp only at h
                            cases hTD : checkArm64AtomTlsDesc atom cc hints curOff st op with
                            | none => simp [hTD] at h
                            | some st' =>
                                simp only [hTD] at h
                                have hTail := ih n' (by omega) (curOff + 16) _
                                  ((remBytes.drop 12).drop 4) st' freeSlots d64Spills opsRest
                                  (fun _ => hDrop16) (fun _ => by omega) h
                                have hSeq : ∃ r1 r2 r3,
                                    relocSiteAt atom.relocs (curOff + 4) = some r1 ∧ r1.kind = .tlsdescLd64Lo12 ∧
                                    relocSiteAt atom.relocs (curOff + 8) = some r2 ∧ r2.kind = .tlsdescAddLo12 ∧
                                    relocSiteAt atom.relocs (curOff + 12) = some r3 ∧ r3.kind = .tlsdescCall := by
                                  unfold checkArm64AtomTlsDesc at hTD
                                  split at hTD
                                  · cases hS : tlsDescSeqAt atom curOff with
                                    | none => simp [hS] at hTD
                                    | some _ =>
                                        unfold tlsDescSeqAt at hS
                                        split at hS
                                        · rename_i r0 r1 r2 r3 hs0 hs1 hs2 hs3
                                          split at hS
                                          · rename_i hc
                                            simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at hc
                                            exact ⟨r1, r2, r3, hs1, hc.2.1, hs2, hc.2.2.1, hs3, hc.2.2.2.1⟩
                                          · cases hS
                                        · cases hS
                                  · cases hTD
                                rcases hSeq with ⟨r1, r2, r3, hs1, hk1, hs2, hk2, hs3, hk3⟩
                                have hO8 : curOff + 4 + 4 = curOff + 8 := by omega
                                have hO12 : curOff + 8 + 4 = curOff + 12 := by omega
                                have hO16 : curOff + 12 + 4 = curOff + 16 := by omega
                                unfold checkAtomNoTpidrBlockInsnsSlow
                                simp [hs1, hk1, hO8]
                                unfold checkAtomNoTpidrBlockInsnsSlow
                                simp [hs2, hk2, hO12]
                                unfold checkAtomNoTpidrBlockInsnsSlow
                                simp [hs3, hk3, hO16]
                                exact hTail
                        | 0, _, h | 1, _, h | 2, _, h | _ + 3, [], h => cases h
                      · cases hC : checkArm64AtomCall26OpsRem ccTable cc hints curOff r
                            (word32OfRem remBytes) st remOps with
                        | some res =>
                            simp only [hC] at h
                            exact ih n (by omega) (curOff + 4) _ (remBytes.drop 4) res.1 freeSlots d64Spills res.2
                              (fun _ => hDrop4) (fun _ => by omega) h
                        | none => simp [hC] at h
      | none =>
          simp only [hRel] at h ⊢
          match remBytes, hRem, h with
          | [], _, h | [_], _, h | [_, _], _, h | [_, _, _], _, h => cases h
          | b0 :: b1 :: b2 :: b3 :: remRest, hRem, h =>
              have hDrop : atom.bytes.drop curOff = b0 :: b1 :: b2 :: b3 :: remRest := hRem.symm
              have hBound : curOff % 4 = 0 ∧ curOff + 4 ≤ atom.bytes.length := by
                have hLen := congrArg List.length hDrop
                simp only [List.length_drop, List.length_cons] at hLen
                exact ⟨hOffAl, by omega⟩
              have hWord : b3 ++ b2 ++ b1 ++ b0 = word32OfBytesLE atom.bytes curOff :=
                (word32OfBytesLE_of_drop_cons4 hDrop).symm
              have hRemRest : remRest = atom.bytes.drop (curOff + 4) := by
                have h4 := congrArg (List.drop 4) hDrop
                simpa only [List.drop_drop, List.drop_succ_cons, List.drop_zero, Nat.add_comm] using h4.symm
              dsimp only at h
              rw [hWord] at h
              simp only [decide_eq_true hBound, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              cases hDec : _root_.Arm64.decode (word32OfBytesLE atom.bytes curOff) with
              | none => simp [hDec] at h
              | some insn =>
                  simp only [hDec] at h ⊢
                  cases n with
                  | zero =>
                      dsimp only at h
                      cases hBad : checkArm64AtomBadInsn true (word32OfBytesLE atom.bytes curOff) insn with
                      | true => simp [hBad] at h
                      | false =>
                          have hNoTp := insnUsesTpidr_false_of_badInsn_true hBad
                          simp [hNoTp, checkAtomNoTpidrBlockInsnsSlow]
                  | succ m =>
                      dsimp only at h
                      cases hStep : checkArm64AtomNonRelocStepFast atom ccTable cc hints
                          localBaseOff anyBlkD64 true (m + 1) curOff (word32OfBytesLE atom.bytes curOff)
                          remRest insn st freeSlots d64Spills remOps with
                      | step1 st' fs' d64' opsRest =>
                          have hNoTp := ((checkArm64AtomNonRelocStepFast_forbid_mono
                            atom ccTable cc hints localBaseOff anyBlkD64 (m + 1) curOff
                            (word32OfBytesLE atom.bytes curOff) remRest insn st freeSlots d64Spills remOps).1
                            st' fs' d64' opsRest hStep).2
                          simp only [hStep] at h
                          have hTail := ih (m + 1) (by omega) (curOff + 4) _ remRest st' fs' d64' opsRest
                            (fun _ => hRemRest) (fun _ => by omega) h
                          simp [hNoTp, hTail]
                      | probe5 remRest20 st' opsRest =>
                          have hP := (checkArm64AtomNonRelocStepFast_forbid_mono
                            atom ccTable cc hints localBaseOff anyBlkD64 (m + 1) curOff
                            (word32OfBytesLE atom.bytes curOff) remRest insn st freeSlots d64Spills remOps).2.1
                            remRest20 st' opsRest hStep
                          have hNoTp := hP.2.1
                          have hPF := hP.2.2
                          have ⟨hRem20, hSlow4⟩ := checkArm64AtomStackProbeFast_noTpidr atom cc
                            localBaseOff curOff remRest remRest20 insn st st' remOps opsRest
                            hRemRest hOffAl hPF
                          simp only [hStep] at h
                          match m, h with
                          | n' + 3, h =>
                              have hTail := ih n' (by omega) (curOff + 20) none remRest20 st'
                                freeSlots d64Spills opsRest (fun _ => hRem20) (fun _ => by omega) h
                              have hStep4 := hSlow4 n' hTail
                              simp [hNoTp, hStep4]
                          | 0, h | 1, h | 2, h => cases h
                      | goMulti extra remAfter st' fs' =>
                          have hG := (checkArm64AtomNonRelocStepFast_forbid_mono
                            atom ccTable cc hints localBaseOff anyBlkD64 (m + 1) curOff
                            (word32OfBytesLE atom.bytes curOff) remRest insn st freeSlots d64Spills remOps).2.2
                            extra remAfter st' fs' hStep
                          have hNoTp := hG.2.1
                          have hGMF := hG.2.2
                          have ⟨hRemA, hSlowExtra⟩ := checkArm64AtomGoMultiInsnFast_noTpidr atom cc
                            curOff (m + 1) extra remRest remAfter insn st st' freeSlots fs'
                            hRemRest hOffAl hGMF
                          simp only [hStep] at h
                          match extra, m, h, hRemA, hSlowExtra with
                          | 1, n', h, hRemA, hSlowExtra =>
                              have hTail := ih n' (by omega) (curOff + 8) none remAfter st'
                                fs' d64Spills remOps (fun _ => by simpa using hRemA) (fun _ => by omega) h
                              have hStepE := hSlowExtra n' (by simpa using hTail)
                              simp [hNoTp, hStepE]
                          | 2, n' + 1, h, hRemA, hSlowExtra =>
                              have hTail := ih n' (by omega) (curOff + 12) none remAfter st'
                                fs' d64Spills remOps (fun _ => by simpa using hRemA) (fun _ => by omega) h
                              have hStepE := hSlowExtra n' (by simpa using hTail)
                              simp [hNoTp, hStepE]
                          | 3, n' + 2, h, hRemA, hSlowExtra =>
                              have hTail := ih n' (by omega) (curOff + 16) none remAfter st'
                                fs' d64Spills remOps (fun _ => by simpa using hRemA) (fun _ => by omega) h
                              have hStepE := hSlowExtra n' (by simpa using hTail)
                              simp [hNoTp, hStepE]
                          | 4, n' + 3, h, hRemA, hSlowExtra =>
                              have hTail := ih n' (by omega) (curOff + 20) none remAfter st'
                                fs' d64Spills remOps (fun _ => by simpa using hRemA) (fun _ => by omega) h
                              have hStepE := hSlowExtra n' (by simpa using hTail)
                              simp [hNoTp, hStepE]
                          | 0, _, h, _, _ | 2, 0, h, _, _ | 3, 0, h, _, _ | 3, 1, h, _, _
                          | 4, 0, h, _, _ | 4, 1, h, _, _ | 4, 2, h, _, _ | _ + 5, _, h, _, _ => cases h
                      | fail => simp [hStep] at h

private theorem checkArm64AtomBlockInsnsWith_to_plain (atom : CodeAtom)
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc) (hints : Arm64AtomHints)
    (mcfg0 : MachCFG Instr) (initFreeSlots : List Int) (term : Term)
    (count curOff : Nat) (st : Arm64StepState) (freeSlots : List Int)
    (d64Spills : List (Arm64Loc × Int)) (remOps : List Op)
    (h : checkArm64AtomBlockInsnsWith atom ccTable cc hints mcfg0 initFreeSlots
      (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.entryLocs).getD [])
      (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.spOff).getD 0)
      (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.saved).getD [])
      (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.retState).getD .inReg)
      (some (frameChunksLocalBaseOffAt hints.frameBaseOff hints.chunks))
      (hints.blocks.any fun b => !b.d64Spills.isEmpty)
      true term count curOff st freeSlots d64Spills remOps = true) :
    checkArm64AtomBlockInsns atom ccTable cc hints mcfg0 initFreeSlots term
      count curOff st freeSlots d64Spills remOps = true := by
  unfold checkArm64AtomBlockInsnsWith at h
  unfold checkArm64AtomBlockInsns
  split at h
  · rename_i hc; simp only [hc, ↓reduceIte]
    exact checkArm64AtomBlockInsnsFastLoop_forbid_mono atom ccTable cc hints mcfg0 initFreeSlots
      _ _ _ _ _ _ term 0 curOff none [] st freeSlots d64Spills remOps h
  · rename_i hc; simp only [hc]
    split at h
    · cases h
    · rename_i hc2; simp only [hc2]
      split at h
      · rename_i hc3; simp only [hc3, ↓reduceIte]
        exact checkArm64AtomBlockInsnsFastLoop_forbid_mono atom ccTable cc hints mcfg0 initFreeSlots
          _ _ _ _ _ _ term count curOff _ _ st freeSlots d64Spills remOps h
      · rename_i hc3; simp only [hc3, ↓reduceIte]
        exact checkArm64AtomBlockInsnsFastLoop_forbid_mono atom ccTable cc hints mcfg0 initFreeSlots
          _ _ _ _ _ _ term count curOff _ _ st freeSlots d64Spills remOps h

private theorem checkArm64AtomBlockInsnsWith_to_noTpidr (atom : CodeAtom)
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc) (hints : Arm64AtomHints)
    (mcfg0 : MachCFG Instr) (initFreeSlots : List Int)
    (entryLocs : BlockId → LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap Arm64Loc) (blkRetState : BlockId → SavedLocState)
    (localBaseOff : Option Int) (anyBlkD64 : Bool) (term : Term)
    (count curOff : Nat) (st : Arm64StepState) (freeSlots : List Int)
    (d64Spills : List (Arm64Loc × Int)) (remOps : List Op)
    (h : checkArm64AtomBlockInsnsWith atom ccTable cc hints mcfg0 initFreeSlots
      entryLocs blkSpOff blkSaved blkRetState localBaseOff anyBlkD64
      true term count curOff st freeSlots d64Spills remOps = true) :
    checkAtomNoTpidrBlockInsns atom count curOff = true := by
  rw [checkAtomNoTpidrBlockInsns_eq_true_iff]
  unfold checkArm64AtomBlockInsnsWith at h
  split at h
  · rename_i hZero
    have hZ : count = 0 := beq_iff_eq.mp hZero
    subst hZ
    exact ⟨Or.inl rfl, rfl⟩
  · split at h
    · cases h
    · rename_i hNotAl
      have hAl : curOff % 4 = 0 := by
        cases hD : decide (curOff % 4 = 0) with
        | true => exact of_decide_eq_true hD
        | false => simp [hD] at hNotAl
      refine ⟨Or.inr hAl, ?_⟩
      split at h
      · rename_i hGe
        have hRem : (atom.bytes.drop (curOff - 4)).drop 4 = atom.bytes.drop curOff := by
          rw [List.drop_drop]; congr 1; omega
        exact checkArm64AtomBlockInsnsFastLoop_noTpidr_sound atom ccTable cc hints mcfg0 initFreeSlots
          entryLocs blkSpOff blkSaved blkRetState localBaseOff anyBlkD64 term
          count curOff _ _ st freeSlots d64Spills remOps (fun _ => hRem) (fun _ => hAl) h
      · exact checkArm64AtomBlockInsnsFastLoop_noTpidr_sound atom ccTable cc hints mcfg0 initFreeSlots
          entryLocs blkSpOff blkSaved blkRetState localBaseOff anyBlkD64 term
          count curOff _ _ st freeSlots d64Spills remOps (fun _ => rfl) (fun _ => hAl) h

private theorem checkArm64AtomBlocksAuxNoTpidr_to_aux (atom : CodeAtom)
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc) (hints : Arm64AtomHints)
    (mcfg0 : MachCFG Instr) (initFreeSlots : List Int) :
    ∀ (hs : List Arm64AtomBlockHint) (bs : List V4Block),
      checkArm64AtomBlocksAuxNoTpidr atom ccTable cc hints mcfg0 initFreeSlots
        (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.entryLocs).getD [])
        (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.spOff).getD 0)
        (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.saved).getD [])
        (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.retState).getD .inReg)
        (some (frameChunksLocalBaseOffAt hints.frameBaseOff hints.chunks))
        (hints.blocks.any fun b => !b.d64Spills.isEmpty)
        hs bs = true →
      checkArm64AtomBlocksAux atom ccTable cc hints mcfg0 initFreeSlots hs bs = true
  | [], [], _ => rfl
  | h :: hs, b :: bs, hAll => by
      simp only [checkArm64AtomBlocksAuxNoTpidr, checkArm64AtomBlocksAux, Bool.and_eq_true] at hAll ⊢
      refine ⟨?_, checkArm64AtomBlocksAuxNoTpidr_to_aux atom ccTable cc hints mcfg0 initFreeSlots hs bs hAll.2⟩
      have hb := hAll.1
      unfold checkArm64AtomBlockWith at hb
      unfold checkArm64AtomBlock
      split at hb
      · rename_i hc; simp only [hc, ↓reduceIte]; exact hb
      · rename_i hc; simp only [hc]
        split at hb
        · cases hb
        · rename_i hc2; simp only [hc2]
          cases hU : checkArm64AtomUndefLocs cc h.undefLocs
              { locMap := h.entryLocs, spOffset := h.spOff, savedMap := h.saved,
                retState := h.retState, spills := hints.spills } b.ops with
          | none => simp [hU] at hb
          | some res =>
              simp only [hU] at hb ⊢
              exact checkArm64AtomBlockInsnsWith_to_plain atom ccTable cc hints mcfg0 initFreeSlots
                b.term h.insnsLen h.off res.1 h.freeSlots h.d64Spills res.2 hb
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

private theorem checkArm64AtomBlocksAuxNoTpidr_to_noTpidr (atom : CodeAtom)
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc) (hints : Arm64AtomHints)
    (mcfg0 : MachCFG Instr) (initFreeSlots : List Int)
    (entryLocs : BlockId → LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap Arm64Loc) (blkRetState : BlockId → SavedLocState)
    (localBaseOff : Option Int) (anyBlkD64 : Bool) :
    ∀ (hs : List Arm64AtomBlockHint) (bs : List V4Block),
      checkArm64AtomBlocksAuxNoTpidr atom ccTable cc hints mcfg0 initFreeSlots
        entryLocs blkSpOff blkSaved blkRetState localBaseOff anyBlkD64 hs bs = true →
      (hs.all fun bh => if bh.dead then true else checkAtomNoTpidrBlockInsns atom bh.insnsLen bh.off) = true
  | [], [], _ => rfl
  | h :: hs, b :: bs, hAll => by
      simp only [checkArm64AtomBlocksAuxNoTpidr, List.all_cons, Bool.and_eq_true] at hAll ⊢
      refine ⟨?_, checkArm64AtomBlocksAuxNoTpidr_to_noTpidr atom ccTable cc hints mcfg0 initFreeSlots
        entryLocs blkSpOff blkSaved blkRetState localBaseOff anyBlkD64 hs bs hAll.2⟩
      have hb := hAll.1
      unfold checkArm64AtomBlockWith at hb
      cases hDead : h.dead with
      | true => rfl
      | false =>
          simp only [hDead, Bool.false_eq_true, ↓reduceIte] at hb ⊢
          split at hb
          · cases hb
          · cases hU : checkArm64AtomUndefLocs cc h.undefLocs
                { locMap := h.entryLocs, spOffset := h.spOff, savedMap := h.saved,
                  retState := h.retState, spills := hints.spills } b.ops with
            | none => simp [hU] at hb
            | some res =>
                simp only [hU] at hb
                exact checkArm64AtomBlockInsnsWith_to_noTpidr atom ccTable cc hints mcfg0 initFreeSlots
                  entryLocs blkSpOff blkSaved blkRetState localBaseOff anyBlkD64
                  b.term h.insnsLen h.off res.1 h.freeSlots h.d64Spills res.2 hb
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

public section

/-- Combine two adjacent single-pass `NoTpidr` checked block slices `[start, start + m)` and
    `[start + m, start + m + n)` into `[start, start + m + n)`. -/
theorem checkArm64AtomBlocksSliceNoTpidr_append (atom : CodeAtom)
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (start m n : Nat)
    (h1 : checkArm64AtomBlocksSliceNoTpidr atom ccTable cc hints fn start m = true)
    (h2 : checkArm64AtomBlocksSliceNoTpidr atom ccTable cc hints fn (start + m) n = true) :
    checkArm64AtomBlocksSliceNoTpidr atom ccTable cc hints fn start (m + n) = true := by
  have hTakeDrop : ∀ {α : Type} (xs : List α),
      (xs.drop start).take (m + n) = (xs.drop start).take m ++ (xs.drop (start + m)).take n := by
    intro α xs
    rw [List.take_add, List.drop_drop, Nat.add_comm]
  unfold checkArm64AtomBlocksSliceNoTpidr at h1 h2 ⊢
  rw [hTakeDrop hints.blocks, hTakeDrop fn.blocks]
  exact checkArm64AtomBlocksAuxSuperFast_append atom ccTable cc hints fn.entry
    (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks)
    (IdxTree.ofList hints.blocks) (RelocIndex.ofList atom.relocs)
    (@PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc)
    (some (frameChunksLocalBaseOffAt hints.frameBaseOff hints.chunks))
    (hints.blocks.any fun b => !b.d64Spills.isEmpty) true
    ((hints.blocks.drop start).take m) ((hints.blocks.drop (start + m)).take n)
    ((fn.blocks.drop start).take m) ((fn.blocks.drop (start + m)).take n)
    (cursorValid_init atom.bytes) h1 h2

/-- Reassemble `checkArm64Atom` from `checkArm64AtomHeader` and a full
    `checkArm64AtomBlocksSliceNoTpidr`. -/
theorem checkArm64Atom_of_header_and_blocksNoTpidr (atom : CodeAtom)
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hHdr : checkArm64AtomHeader atom ccTable hints fn = true)
    (hBlks : checkArm64AtomBlocksSliceNoTpidr atom ccTable cc hints fn 0 hints.blocks.length = true) :
    checkArm64Atom atom ccTable hints fn = true := by
  unfold checkArm64AtomHeader at hHdr
  rw [hcc] at hHdr
  have hLen : hints.blocks.length = fn.blocks.length := by
    have h := hHdr
    unfold checkArm64AtomHeaderFor at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact h.1.2
  unfold checkArm64AtomBlocksSliceNoTpidr at hBlks
  rw [List.drop_zero, List.drop_zero, List.take_length, hLen, List.take_length] at hBlks
  have hNoTpidr := checkArm64AtomBlocksAuxSuperFast_to_noTpidrAux atom ccTable cc hints fn.entry
    (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks)
    (some (frameChunksLocalBaseOffAt hints.frameBaseOff hints.chunks))
    (hints.blocks.any fun b => !b.d64Spills.isEmpty) (0, none, atom.bytes) hints.blocks fn.blocks
    (cursorValid_init atom.bytes) hBlks
  unfold checkArm64Atom
  rw [hcc, Bool.and_eq_true]
  exact ⟨hHdr, checkArm64AtomBlocksAuxNoTpidr_to_aux atom ccTable cc hints
    (mcfgOfBase 0#64 fn.entry hints.blocks)
    (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks)
    hints.blocks fn.blocks hNoTpidr⟩

/-- Reassemble `checkArm64AtomAt` from `checkArm64AtomHeaderAt` and a full
    `checkArm64AtomBlocksSliceNoTpidr`. -/
theorem checkArm64AtomAt_of_header_and_blocksNoTpidr (atom : CodeAtom)
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hHdr : checkArm64AtomHeaderAt atom ccTable hints fn = true)
    (hBlks : checkArm64AtomBlocksSliceNoTpidr atom ccTable cc hints fn 0 hints.blocks.length = true) :
    checkArm64AtomAt atom ccTable hints fn = true := by
  unfold checkArm64AtomHeaderAt at hHdr
  rw [hcc] at hHdr
  have hLen : hints.blocks.length = fn.blocks.length := by
    have h := hHdr
    unfold checkArm64AtomHeaderForAt at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact h.1.2
  unfold checkArm64AtomBlocksSliceNoTpidr at hBlks
  rw [List.drop_zero, List.drop_zero, List.take_length, hLen, List.take_length] at hBlks
  have hNoTpidr := checkArm64AtomBlocksAuxSuperFast_to_noTpidrAux atom ccTable cc hints fn.entry
    (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks)
    (some (frameChunksLocalBaseOffAt hints.frameBaseOff hints.chunks))
    (hints.blocks.any fun b => !b.d64Spills.isEmpty) (0, none, atom.bytes) hints.blocks fn.blocks
    (cursorValid_init atom.bytes) hBlks
  unfold checkArm64AtomAt checkArm64AtomAtOff
  rw [hcc, Bool.and_eq_true]
  exact ⟨hHdr, checkArm64AtomBlocksAuxNoTpidr_to_aux atom ccTable cc hints
    (mcfgOfBase 0#64 fn.entry hints.blocks)
    (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks)
    hints.blocks fn.blocks hNoTpidr⟩

/-- Derive `checkAtomNoTpidr` directly from a full `checkArm64AtomBlocksSliceNoTpidr`
    without re-decoding the atom. -/
theorem checkAtomNoTpidr_of_blocksNoTpidr (atom : CodeAtom)
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn)
    (hLen : hints.blocks.length = fn.blocks.length)
    (hBlks : checkArm64AtomBlocksSliceNoTpidr atom ccTable cc hints fn 0 hints.blocks.length = true) :
    checkAtomNoTpidr atom hints = true := by
  unfold checkArm64AtomBlocksSliceNoTpidr at hBlks
  rw [List.drop_zero, List.drop_zero, List.take_length, hLen, List.take_length] at hBlks
  have hNoTpidr := checkArm64AtomBlocksAuxSuperFast_to_noTpidrAux atom ccTable cc hints fn.entry
    (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks)
    (some (frameChunksLocalBaseOffAt hints.frameBaseOff hints.chunks))
    (hints.blocks.any fun b => !b.d64Spills.isEmpty) (0, none, atom.bytes) hints.blocks fn.blocks
    (cursorValid_init atom.bytes) hBlks
  exact checkArm64AtomBlocksAuxNoTpidr_to_noTpidr atom ccTable cc hints
    (mcfgOfBase 0#64 fn.entry hints.blocks)
    (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks)
    _ _ _ _ _ _ hints.blocks fn.blocks hNoTpidr

/-- Derive `checkArm64Atom` from single-pass `checkArm64AtomNoTpidrFast`. -/
theorem checkArm64Atom_of_noTpidrFast (atom : CodeAtom)
    (ccTable : CallConvTable Arm64Loc) (hints : Arm64AtomHints) (fn : V4Fn)
    (h : checkArm64AtomNoTpidrFast atom ccTable hints fn = true) :
    checkArm64Atom atom ccTable hints fn = true := by
  unfold checkArm64AtomNoTpidrFast at h
  unfold checkArm64Atom
  cases hcc : ccTable.lookup fn.cc with
  | none => simp [hcc] at h
  | some cc =>
      simp only [hcc, Bool.and_eq_true] at h ⊢
      have hNoTpidr := checkArm64AtomBlocksAuxSuperFast_to_noTpidrAux atom ccTable cc hints fn.entry
        (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks)
        (some (frameChunksLocalBaseOffAt hints.frameBaseOff hints.chunks))
        (hints.blocks.any fun b => !b.d64Spills.isEmpty) (0, none, atom.bytes) hints.blocks fn.blocks
        (cursorValid_init atom.bytes) h.2
      exact ⟨h.1, checkArm64AtomBlocksAuxNoTpidr_to_aux atom ccTable cc hints
        (mcfgOfBase 0#64 fn.entry hints.blocks)
        (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks)
        hints.blocks fn.blocks hNoTpidr⟩

/-- Derive `checkAtomNoTpidr` from single-pass `checkArm64AtomNoTpidrFast`. -/
theorem checkAtomNoTpidr_of_noTpidrFast (atom : CodeAtom)
    (ccTable : CallConvTable Arm64Loc) (hints : Arm64AtomHints) (fn : V4Fn)
    (h : checkArm64AtomNoTpidrFast atom ccTable hints fn = true) :
    checkAtomNoTpidr atom hints = true := by
  unfold checkArm64AtomNoTpidrFast at h
  cases hcc : ccTable.lookup fn.cc with
  | none => simp [hcc] at h
  | some cc =>
      simp only [hcc, Bool.and_eq_true] at h
      have hNoTpidr := checkArm64AtomBlocksAuxSuperFast_to_noTpidrAux atom ccTable cc hints fn.entry
        (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks)
        (some (frameChunksLocalBaseOffAt hints.frameBaseOff hints.chunks))
        (hints.blocks.any fun b => !b.d64Spills.isEmpty) (0, none, atom.bytes) hints.blocks fn.blocks
        (cursorValid_init atom.bytes) h.2
      exact checkArm64AtomBlocksAuxNoTpidr_to_noTpidr atom ccTable cc hints
        (mcfgOfBase 0#64 fn.entry hints.blocks)
        (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks)
        _ _ _ _ _ _ hints.blocks fn.blocks hNoTpidr

/-- Derive `checkArm64AtomAt` from single-pass `checkArm64AtomNoTpidrAtFast`. -/
theorem checkArm64AtomAt_of_noTpidrAtFast (atom : CodeAtom)
    (ccTable : CallConvTable Arm64Loc) (hints : Arm64AtomHints) (fn : V4Fn)
    (h : checkArm64AtomNoTpidrAtFast atom ccTable hints fn = true) :
    checkArm64AtomAt atom ccTable hints fn = true := by
  unfold checkArm64AtomNoTpidrAtFast at h
  unfold checkArm64AtomAt checkArm64AtomAtOff
  cases hcc : ccTable.lookup fn.cc with
  | none => simp [hcc] at h
  | some cc =>
      simp only [hcc, Bool.and_eq_true] at h ⊢
      have hNoTpidr := checkArm64AtomBlocksAuxSuperFast_to_noTpidrAux atom ccTable cc hints fn.entry
        (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks)
        (some (frameChunksLocalBaseOffAt hints.frameBaseOff hints.chunks))
        (hints.blocks.any fun b => !b.d64Spills.isEmpty) (0, none, atom.bytes) hints.blocks fn.blocks
        (cursorValid_init atom.bytes) h.2
      exact ⟨h.1, checkArm64AtomBlocksAuxNoTpidr_to_aux atom ccTable cc hints
        (mcfgOfBase 0#64 fn.entry hints.blocks)
        (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks)
        hints.blocks fn.blocks hNoTpidr⟩

/-- Derive `checkAtomNoTpidr` from single-pass `checkArm64AtomNoTpidrAtFast`. -/
theorem checkAtomNoTpidr_of_noTpidrAtFast (atom : CodeAtom)
    (ccTable : CallConvTable Arm64Loc) (hints : Arm64AtomHints) (fn : V4Fn)
    (h : checkArm64AtomNoTpidrAtFast atom ccTable hints fn = true) :
    checkAtomNoTpidr atom hints = true := by
  unfold checkArm64AtomNoTpidrAtFast at h
  cases hcc : ccTable.lookup fn.cc with
  | none => simp [hcc] at h
  | some cc =>
      simp only [hcc, Bool.and_eq_true] at h
      have hNoTpidr := checkArm64AtomBlocksAuxSuperFast_to_noTpidrAux atom ccTable cc hints fn.entry
        (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks)
        (some (frameChunksLocalBaseOffAt hints.frameBaseOff hints.chunks))
        (hints.blocks.any fun b => !b.d64Spills.isEmpty) (0, none, atom.bytes) hints.blocks fn.blocks
        (cursorValid_init atom.bytes) h.2
      exact checkArm64AtomBlocksAuxNoTpidr_to_noTpidr atom ccTable cc hints
        (mcfgOfBase 0#64 fn.entry hints.blocks)
        (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks)
        _ _ _ _ _ _ hints.blocks fn.blocks hNoTpidr

/-- Reassemble `checkArm64AtomCpu` from `checkArm64AtomHeaderCpu` and a full
    `checkArm64AtomBlocksSliceNoTpidr`. -/
theorem checkArm64AtomCpu_of_header_and_blocksNoTpidr (atom : CodeAtom)
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hHdr : checkArm64AtomHeaderCpu atom ccTable hints fn = true)
    (hBlks : checkArm64AtomBlocksSliceNoTpidr atom ccTable cc hints fn 0 hints.blocks.length = true) :
    checkArm64AtomCpu atom ccTable hints fn = true := by
  unfold checkArm64AtomHeaderCpu at hHdr
  rw [hcc] at hHdr
  have hLen : hints.blocks.length = fn.blocks.length := by
    have h := hHdr
    unfold checkArm64AtomHeaderForCpu at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact h.1.2
  unfold checkArm64AtomBlocksSliceNoTpidr at hBlks
  rw [List.drop_zero, List.drop_zero, List.take_length, hLen, List.take_length] at hBlks
  have hNoTpidr := checkArm64AtomBlocksAuxSuperFast_to_noTpidrAux atom ccTable cc hints fn.entry
    (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks)
    (some (frameChunksLocalBaseOffAt hints.frameBaseOff hints.chunks))
    (hints.blocks.any fun b => !b.d64Spills.isEmpty) (0, none, atom.bytes) hints.blocks fn.blocks
    (cursorValid_init atom.bytes) hBlks
  unfold checkArm64AtomCpu
  rw [hcc, Bool.and_eq_true]
  exact ⟨hHdr, checkArm64AtomBlocksAuxNoTpidr_to_aux atom ccTable cc hints
    (mcfgOfBase 0#64 fn.entry hints.blocks)
    (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks)
    hints.blocks fn.blocks hNoTpidr⟩

/-- Reassemble `checkArm64AtomAtCpu` from `checkArm64AtomHeaderAtCpu` and a full
    `checkArm64AtomBlocksSliceNoTpidr`. -/
theorem checkArm64AtomAtCpu_of_header_and_blocksNoTpidr (atom : CodeAtom)
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hHdr : checkArm64AtomHeaderAtCpu atom ccTable hints fn = true)
    (hBlks : checkArm64AtomBlocksSliceNoTpidr atom ccTable cc hints fn 0 hints.blocks.length = true) :
    checkArm64AtomAtCpu atom ccTable hints fn = true := by
  unfold checkArm64AtomHeaderAtCpu at hHdr
  rw [hcc] at hHdr
  have hLen : hints.blocks.length = fn.blocks.length := by
    have h := hHdr
    unfold checkArm64AtomHeaderForAtCpu at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact h.1.2
  unfold checkArm64AtomBlocksSliceNoTpidr at hBlks
  rw [List.drop_zero, List.drop_zero, List.take_length, hLen, List.take_length] at hBlks
  have hNoTpidr := checkArm64AtomBlocksAuxSuperFast_to_noTpidrAux atom ccTable cc hints fn.entry
    (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks)
    (some (frameChunksLocalBaseOffAt hints.frameBaseOff hints.chunks))
    (hints.blocks.any fun b => !b.d64Spills.isEmpty) (0, none, atom.bytes) hints.blocks fn.blocks
    (cursorValid_init atom.bytes) hBlks
  unfold checkArm64AtomAtCpu checkArm64AtomAtOffCpu
  rw [hcc, Bool.and_eq_true]
  exact ⟨hHdr, checkArm64AtomBlocksAuxNoTpidr_to_aux atom ccTable cc hints
    (mcfgOfBase 0#64 fn.entry hints.blocks)
    (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks)
    hints.blocks fn.blocks hNoTpidr⟩

/-- Derive `checkArm64AtomCpu` from single-pass `checkArm64AtomNoTpidrFastCpu`. -/
theorem checkArm64AtomCpu_of_noTpidrFastCpu (atom : CodeAtom)
    (ccTable : CallConvTable Arm64Loc) (hints : Arm64AtomHints) (fn : V4Fn)
    (h : checkArm64AtomNoTpidrFastCpu atom ccTable hints fn = true) :
    checkArm64AtomCpu atom ccTable hints fn = true := by
  unfold checkArm64AtomNoTpidrFastCpu at h
  unfold checkArm64AtomCpu
  cases hcc : ccTable.lookup fn.cc with
  | none => simp [hcc] at h
  | some cc =>
      simp only [hcc, Bool.and_eq_true] at h ⊢
      have hNoTpidr := checkArm64AtomBlocksAuxSuperFast_to_noTpidrAux atom ccTable cc hints fn.entry
        (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks)
        (some (frameChunksLocalBaseOffAt hints.frameBaseOff hints.chunks))
        (hints.blocks.any fun b => !b.d64Spills.isEmpty) (0, none, atom.bytes) hints.blocks fn.blocks
        (cursorValid_init atom.bytes) h.2
      exact ⟨h.1, checkArm64AtomBlocksAuxNoTpidr_to_aux atom ccTable cc hints
        (mcfgOfBase 0#64 fn.entry hints.blocks)
        (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks)
        hints.blocks fn.blocks hNoTpidr⟩

/-- Derive `checkAtomNoTpidr` from single-pass `checkArm64AtomNoTpidrFastCpu`. -/
theorem checkAtomNoTpidr_of_noTpidrFastCpu (atom : CodeAtom)
    (ccTable : CallConvTable Arm64Loc) (hints : Arm64AtomHints) (fn : V4Fn)
    (h : checkArm64AtomNoTpidrFastCpu atom ccTable hints fn = true) :
    checkAtomNoTpidr atom hints = true := by
  unfold checkArm64AtomNoTpidrFastCpu at h
  cases hcc : ccTable.lookup fn.cc with
  | none => simp [hcc] at h
  | some cc =>
      simp only [hcc, Bool.and_eq_true] at h
      have hNoTpidr := checkArm64AtomBlocksAuxSuperFast_to_noTpidrAux atom ccTable cc hints fn.entry
        (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks)
        (some (frameChunksLocalBaseOffAt hints.frameBaseOff hints.chunks))
        (hints.blocks.any fun b => !b.d64Spills.isEmpty) (0, none, atom.bytes) hints.blocks fn.blocks
        (cursorValid_init atom.bytes) h.2
      exact checkArm64AtomBlocksAuxNoTpidr_to_noTpidr atom ccTable cc hints
        (mcfgOfBase 0#64 fn.entry hints.blocks)
        (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks)
        _ _ _ _ _ _ hints.blocks fn.blocks hNoTpidr

/-- Derive `checkArm64AtomAtCpu` from single-pass `checkArm64AtomNoTpidrAtFastCpu`. -/
theorem checkArm64AtomAtCpu_of_noTpidrAtFastCpu (atom : CodeAtom)
    (ccTable : CallConvTable Arm64Loc) (hints : Arm64AtomHints) (fn : V4Fn)
    (h : checkArm64AtomNoTpidrAtFastCpu atom ccTable hints fn = true) :
    checkArm64AtomAtCpu atom ccTable hints fn = true := by
  unfold checkArm64AtomNoTpidrAtFastCpu at h
  unfold checkArm64AtomAtCpu checkArm64AtomAtOffCpu
  cases hcc : ccTable.lookup fn.cc with
  | none => simp [hcc] at h
  | some cc =>
      simp only [hcc, Bool.and_eq_true] at h ⊢
      have hNoTpidr := checkArm64AtomBlocksAuxSuperFast_to_noTpidrAux atom ccTable cc hints fn.entry
        (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks)
        (some (frameChunksLocalBaseOffAt hints.frameBaseOff hints.chunks))
        (hints.blocks.any fun b => !b.d64Spills.isEmpty) (0, none, atom.bytes) hints.blocks fn.blocks
        (cursorValid_init atom.bytes) h.2
      exact ⟨h.1, checkArm64AtomBlocksAuxNoTpidr_to_aux atom ccTable cc hints
        (mcfgOfBase 0#64 fn.entry hints.blocks)
        (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks)
        hints.blocks fn.blocks hNoTpidr⟩

/-- Derive `checkAtomNoTpidr` from single-pass `checkArm64AtomNoTpidrAtFastCpu`. -/
theorem checkAtomNoTpidr_of_noTpidrAtFastCpu (atom : CodeAtom)
    (ccTable : CallConvTable Arm64Loc) (hints : Arm64AtomHints) (fn : V4Fn)
    (h : checkArm64AtomNoTpidrAtFastCpu atom ccTable hints fn = true) :
    checkAtomNoTpidr atom hints = true := by
  unfold checkArm64AtomNoTpidrAtFastCpu at h
  cases hcc : ccTable.lookup fn.cc with
  | none => simp [hcc] at h
  | some cc =>
      simp only [hcc, Bool.and_eq_true] at h
      have hNoTpidr := checkArm64AtomBlocksAuxSuperFast_to_noTpidrAux atom ccTable cc hints fn.entry
        (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks)
        (some (frameChunksLocalBaseOffAt hints.frameBaseOff hints.chunks))
        (hints.blocks.any fun b => !b.d64Spills.isEmpty) (0, none, atom.bytes) hints.blocks fn.blocks
        (cursorValid_init atom.bytes) h.2
      exact checkArm64AtomBlocksAuxNoTpidr_to_noTpidr atom ccTable cc hints
        (mcfgOfBase 0#64 fn.entry hints.blocks)
        (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks)
        _ _ _ _ _ _ hints.blocks fn.blocks hNoTpidr


end -- public section

end ProofLib.Arm64.V4
