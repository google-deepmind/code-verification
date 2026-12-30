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

/-!
# `Arm64AtomBridge.FastBlockEq`

Block-loop fast/slow checker equivalence theorems.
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

private theorem checkArm64AtomNonRelocStepSlowRef_probe5_rem
    {atom : CodeAtom} {ccTable : CallConvTable Arm64Loc} {cc : CallConv Arm64Loc}
    {hints : Arm64AtomHints} {localBaseOff : Option Int} {anyBlkD64 : Bool}
    {n curOff : Nat} {w : BitVec 32} {insn : Instr} {st : Arm64StepState}
    {freeSlots : List Int} {d64Spills : List (Arm64Loc × Int)} {remOps : List Op}
    {remRest20 : List (BitVec 8)} {st' : Arm64StepState} {opsRest : List Op}
    (h : checkArm64AtomNonRelocStepSlowRef atom ccTable cc hints localBaseOff anyBlkD64
      n curOff w insn st freeSlots d64Spills remOps = .probe5 remRest20 st' opsRest) :
    remRest20 = atom.bytes.drop (curOff + 20) := by
  unfold checkArm64AtomNonRelocStepSlowRef at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h; rfl
        · repeat (first | split at h | cases h)

private theorem checkArm64AtomNonRelocStepSlowRef_goMulti_rem
    {atom : CodeAtom} {ccTable : CallConvTable Arm64Loc} {cc : CallConv Arm64Loc}
    {hints : Arm64AtomHints} {localBaseOff : Option Int} {anyBlkD64 : Bool}
    {n curOff : Nat} {w : BitVec 32} {insn : Instr} {st : Arm64StepState}
    {freeSlots : List Int} {d64Spills : List (Arm64Loc × Int)} {remOps : List Op}
    {extra : Nat} {remAfter : List (BitVec 8)} {st' : Arm64StepState} {fs' : List Int}
    (h : checkArm64AtomNonRelocStepSlowRef atom ccTable cc hints localBaseOff anyBlkD64
      n curOff w insn st freeSlots d64Spills remOps = .goMulti extra remAfter st' fs') :
    remAfter = atom.bytes.drop (curOff + 4 * (extra + 1)) := by
  unfold checkArm64AtomNonRelocStepSlowRef at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · have hAfterD64 :
              (match checkArm64AtomGoMultiInsn atom cc curOff n insn st freeSlots with
               | some (extra, st', fs') =>
                   NonRelocStepRes.goMulti extra (atom.bytes.drop (curOff + 4 * (extra + 1))) st' fs'
               | none =>
                   match checkArm64AtomNoRelocStep cc localBaseOff insn st freeSlots remOps hints.reqCpu with
                   | some (st', fs', opsRest) => .step1 st' fs' d64Spills opsRest
                   | none =>
                       match checkArm64AtomMixedStep cc localBaseOff insn st freeSlots remOps with
                       | some (st', fs', opsRest) => .step1 st' fs' d64Spills opsRest
                       | none =>
                           match checkArm64FramePtrSetup cc insn st [] with
                           | some st' => .step1 st' freeSlots d64Spills remOps
                           | none =>
                               match checkArm64AtomGoFramePtrSetup cc insn st with
                               | some st' => .step1 st' freeSlots d64Spills remOps
                               | none => .fail) = .goMulti extra remAfter st' fs' →
              remAfter = atom.bytes.drop (curOff + 4 * (extra + 1)) := by
            intro h2
            split at h2
            · cases h2; rfl
            · split at h2
              · cases h2
              · split at h2
                · cases h2
                · split at h2
                  · cases h2
                  · split at h2 <;> cases h2
          dsimp only [checkArm64AtomD64Step] at h
          cases hUse : (!d64Spills.isEmpty || anyBlkD64) with
          | true =>
              simp only [hUse, ↓reduceIte] at h
              cases hP : checkArm64AtomD64Prologue insn st freeSlots d64Spills with
              | some res => rw [hP] at h; cases h
              | none =>
                  rw [hP] at h; dsimp only at h
                  cases hE : checkArm64AtomD64Epilogue cc insn st freeSlots d64Spills with
                  | some res => rw [hE] at h; cases h
                  | none => rw [hE] at h; exact hAfterD64 h
          | false =>
              simp only [hUse, Bool.false_eq_true, ↓reduceIte] at h
              cases hS : checkArm64AtomStpD64Spill insn st freeSlots with
              | some res => rw [hS] at h; cases h
              | none =>
                  rw [hS] at h; dsimp only at h
                  cases hL : checkArm64AtomLdpD64Reload insn st freeSlots with
                  | some res => rw [hL] at h; cases h
                  | none =>
                      rw [hL] at h; dsimp only at h
                      cases hP : checkArm64AtomD64Prologue insn st freeSlots d64Spills with
                      | some res => rw [hP] at h; cases h
                      | none =>
                          rw [hP] at h; dsimp only at h
                          cases hE : checkArm64AtomD64Epilogue cc insn st freeSlots d64Spills with
                          | some res => rw [hE] at h; cases h
                          | none => rw [hE] at h; exact hAfterD64 h

private theorem checkArm64AtomBlockInsnsFastLoop_eq_slow (atom : CodeAtom)
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc) (hints : Arm64AtomHints)
    (mcfg0 : MachCFG Instr) (initFreeSlots : List Int) (term : Term) :
    ∀ (count curOff : Nat) (prevW? : Option (BitVec 32)) (remBytes : List (BitVec 8))
      (st : Arm64StepState) (freeSlots : List Int)
      (d64Spills : List (Arm64Loc × Int)) (remOps : List Op),
      (count ≠ 0 → remBytes = atom.bytes.drop curOff) →
      (count ≠ 0 → ∀ pw, prevW? = some pw →
        4 ≤ curOff ∧ pw = word32OfBytesLE atom.bytes (curOff - 4)) →
      (count ≠ 0 → curOff % 4 = 0) →
      checkArm64AtomBlockInsnsFastLoop atom ccTable cc hints mcfg0 initFreeSlots
        (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.entryLocs).getD [])
        (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.spOff).getD 0)
        (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.saved).getD [])
        (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.retState).getD .inReg)
        (some (frameChunksLocalBaseOffAt hints.frameBaseOff hints.chunks))
        (hints.blocks.any fun b => !b.d64Spills.isEmpty)
        false term count curOff prevW? remBytes st freeSlots d64Spills remOps =
      checkArm64AtomBlockInsnsSlow atom ccTable cc hints mcfg0 initFreeSlots
        term count curOff st freeSlots d64Spills remOps := by
  intro count
  induction count using Nat.strongRecOn with
  | ind count ih =>
  cases count with
  | zero => intro _ _ _ _ _ _ _ _ _ _; rfl
  | succ n =>
      intro curOff prevW? remBytes st freeSlots d64Spills remOps hRem0 hPrev0 hAl
      have hRem : remBytes = atom.bytes.drop curOff := hRem0 (Nat.succ_ne_zero n)
      have hPrev : ∀ pw, prevW? = some pw →
          4 ≤ curOff ∧ pw = word32OfBytesLE atom.bytes (curOff - 4) :=
        hPrev0 (Nat.succ_ne_zero n)
      have hOffAl : curOff % 4 = 0 := hAl (Nat.succ_ne_zero n)
      have hDrop4 : remBytes.drop 4 = atom.bytes.drop (curOff + 4) := by
        rw [hRem, List.drop_drop, Nat.add_comm]
      have hDrop8 : (remBytes.drop 4).drop 4 = atom.bytes.drop (curOff + 8) := by
        rw [hDrop4, List.drop_drop]
      have hDrop12 : remBytes.drop 12 = atom.bytes.drop (curOff + 12) := by
        rw [hRem, List.drop_drop, Nat.add_comm]
      have hDrop16 : (remBytes.drop 12).drop 4 = atom.bytes.drop (curOff + 16) := by
        rw [hDrop12, List.drop_drop]
      have hw0 : word32OfRem remBytes = word32OfBytesLE atom.bytes curOff :=
        word32OfRem_eq hRem
      have hw1 : word32OfRem (remBytes.drop 4) = word32OfBytesLE atom.bytes (curOff + 4) :=
        word32OfRem_eq hDrop4
      have hw12 : word32OfRem (remBytes.drop 12) = word32OfBytesLE atom.bytes (curOff + 12) :=
        word32OfRem_eq hDrop12
      have hPrevNext4 : ∀ pw, some (word32OfRem remBytes) = some pw →
          4 ≤ curOff + 4 ∧ pw = word32OfBytesLE atom.bytes (curOff + 4 - 4) := by
        intro pw hEq
        cases hEq
        exact ⟨by omega, by simpa using hw0⟩
      have hPrevNext8 : ∀ pw, some (word32OfRem (remBytes.drop 4)) = some pw →
          4 ≤ curOff + 8 ∧ pw = word32OfBytesLE atom.bytes (curOff + 8 - 4) := by
        intro pw hEq
        cases hEq
        exact ⟨by omega, by simpa using hw1⟩
      have hPrevNext16 : ∀ pw, some (word32OfRem (remBytes.drop 12)) = some pw →
          4 ≤ curOff + 16 ∧ pw = word32OfBytesLE atom.bytes (curOff + 16 - 4) := by
        intro pw hEq
        cases hEq
        exact ⟨by omega, by simpa using hw12⟩
      unfold checkArm64AtomBlockInsnsFastLoop checkArm64AtomBlockInsnsSlow
      cases hRel : relocSiteAt atom.relocs curOff with
      | some r =>
          dsimp only
          split
          · rw [checkArm64AtomTailJump26Rem_eq atom ccTable cc hints initFreeSlots curOff r st
              freeSlots remOps term hw0]
          · split
            · rw [checkArm64AtomJumpTableRem_eq atom cc hints mcfg0 curOff st term hRem hw0 hw1]
              split
              · rfl
              · rw [checkArm64AtomSingleAdrpRem_eq atom cc hints curOff r st remOps hRel hPrev hw0 hw1]
                cases checkArm64AtomSingleAdrp atom cc hints curOff st remOps with
                | some res =>
                    exact ih n (by omega) (curOff + 4) (some (word32OfRem remBytes))
                      (remBytes.drop 4) res.1 freeSlots d64Spills res.2
                      (fun _ => hDrop4) (fun _ => hPrevNext4) (fun _ => by omega)
                | none =>
                    cases n with
                    | zero => rfl
                    | succ n' =>
                        cases remOps with
                        | nil => rfl
                        | cons op opsRest =>
                            dsimp only
                            rw [checkArm64AtomAdrpAddRem_eq atom cc hints curOff r st op hRem hw0 hw1]
                            cases checkArm64AtomAdrpAdd atom cc hints curOff r st op with
                            | some st' =>
                                exact ih n' (by omega) (curOff + 8)
                                  (some (word32OfRem (remBytes.drop 4)))
                                  ((remBytes.drop 4).drop 4) st' freeSlots d64Spills opsRest
                                  (fun _ => hDrop8) (fun _ => hPrevNext8) (fun _ => by omega)
                            | none => rfl
            · split
              · rw [checkArm64AtomSingleAddLo12Rem_eq atom cc hints curOff r st remOps hRel hPrev hw0 hw1]
                cases checkArm64AtomSingleAddLo12 atom cc hints curOff st remOps with
                | some res =>
                    exact ih n (by omega) (curOff + 4) (some (word32OfRem remBytes))
                      (remBytes.drop 4) res.1 freeSlots d64Spills res.2
                      (fun _ => hDrop4) (fun _ => hPrevNext4) (fun _ => by omega)
                | none =>
                    rw [checkArm64AtomStandaloneRelocRem_eq atom cc hints curOff r st remOps hRel hPrev hw0 hw1]
                    cases checkArm64AtomStandaloneReloc atom cc hints curOff r st remOps with
                    | some res =>
                        exact ih n (by omega) (curOff + 4) (some (word32OfRem remBytes))
                          (remBytes.drop 4) res.1 freeSlots d64Spills res.2
                          (fun _ => hDrop4) (fun _ => hPrevNext4) (fun _ => by omega)
                    | none => rfl
              · split
                · rw [checkArm64AtomLdstLo12Rem_eq atom cc hints curOff r st remOps hRel hPrev hw0 hw1]
                  cases checkArm64AtomLdstLo12 atom cc hints curOff st remOps with
                  | some res =>
                      exact ih n (by omega) (curOff + 4) (some (word32OfRem remBytes))
                        (remBytes.drop 4) res.1 freeSlots d64Spills res.2
                        (fun _ => hDrop4) (fun _ => hPrevNext4) (fun _ => by omega)
                  | none =>
                      rw [checkArm64AtomLdstLo12ExtRem_eq atom cc hints curOff r st remOps hRel hPrev hw0 hw1]
                      cases checkArm64AtomLdstLo12Ext atom cc hints curOff st remOps with
                      | some res =>
                          exact ih n (by omega) (curOff + 4) (some (word32OfRem remBytes))
                            (remBytes.drop 4) res.1 freeSlots d64Spills res.2
                            (fun _ => hDrop4) (fun _ => hPrevNext4) (fun _ => by omega)
                      | none =>
                          rw [checkArm64AtomStandaloneRelocRem_eq atom cc hints curOff r st remOps hRel hPrev hw0 hw1]
                          cases checkArm64AtomStandaloneReloc atom cc hints curOff r st remOps with
                          | some res =>
                              exact ih n (by omega) (curOff + 4) (some (word32OfRem remBytes))
                                (remBytes.drop 4) res.1 freeSlots d64Spills res.2
                                (fun _ => hDrop4) (fun _ => hPrevNext4) (fun _ => by omega)
                          | none => rfl
                · split
                  · rw [checkArm64AtomAdrpGotRem_eq atom cc hints curOff r st remOps hRel hPrev hw0 hw1]
                    cases checkArm64AtomAdrpGot atom cc hints curOff st remOps with
                    | some res =>
                        exact ih n (by omega) (curOff + 4) (some (word32OfRem remBytes))
                          (remBytes.drop 4) res.1 freeSlots d64Spills res.2
                          (fun _ => hDrop4) (fun _ => hPrevNext4) (fun _ => by omega)
                    | none =>
                        rw [checkArm64AtomSingleAdrpRem_eq atom cc hints curOff r st remOps hRel hPrev hw0 hw1]
                        cases checkArm64AtomSingleAdrp atom cc hints curOff st remOps with
                        | some res =>
                            exact ih n (by omega) (curOff + 4) (some (word32OfRem remBytes))
                              (remBytes.drop 4) res.1 freeSlots d64Spills res.2
                              (fun _ => hDrop4) (fun _ => hPrevNext4) (fun _ => by omega)
                        | none =>
                            cases n with
                            | zero => rfl
                            | succ n' =>
                                rw [checkArm64AtomGotPairRem_eq atom cc hints curOff st remOps hw0 hw1]
                                cases checkArm64AtomGotPair atom cc hints curOff st remOps with
                                | some res =>
                                    exact ih n' (by omega) (curOff + 8)
                                      (some (word32OfRem (remBytes.drop 4)))
                                      ((remBytes.drop 4).drop 4) res.1 freeSlots d64Spills res.2
                                      (fun _ => hDrop8) (fun _ => hPrevNext8) (fun _ => by omega)
                                | none => rfl
                  · split
                    · rw [checkArm64AtomGotLdrRem_eq atom cc hints curOff r st remOps hRel hPrev hw0 hw1]
                      cases checkArm64AtomGotLdr atom cc hints curOff st remOps with
                      | some res =>
                          exact ih n (by omega) (curOff + 4) (some (word32OfRem remBytes))
                            (remBytes.drop 4) res.1 freeSlots d64Spills res.2
                            (fun _ => hDrop4) (fun _ => hPrevNext4) (fun _ => by omega)
                      | none =>
                          rw [checkArm64AtomLdstLo12ExtRem_eq atom cc hints curOff r st remOps hRel hPrev hw0 hw1]
                          cases checkArm64AtomLdstLo12Ext atom cc hints curOff st remOps with
                          | some res =>
                              exact ih n (by omega) (curOff + 4) (some (word32OfRem remBytes))
                                (remBytes.drop 4) res.1 freeSlots d64Spills res.2
                                (fun _ => hDrop4) (fun _ => hPrevNext4) (fun _ => by omega)
                          | none => rfl
                    · split
                      · match n, remOps with
                        | n' + 3, op :: opsRest =>
                            dsimp only
                            cases checkArm64AtomTlsDesc atom cc hints curOff st op with
                            | some st' =>
                                exact ih n' (by omega) (curOff + 16)
                                  (some (word32OfRem (remBytes.drop 12)))
                                  ((remBytes.drop 12).drop 4) st' freeSlots d64Spills opsRest
                                  (fun _ => hDrop16) (fun _ => hPrevNext16) (fun _ => by omega)
                            | none => rfl
                        | 0, _ | 1, _ | 2, _ | _ + 3, [] => rfl
                      · rw [checkArm64AtomCall26OpsRem_eq atom ccTable cc hints curOff r st remOps hRel hw0]
                        cases checkArm64AtomCall26Ops atom ccTable cc hints curOff st remOps with
                        | some res =>
                            exact ih n (by omega) (curOff + 4) (some (word32OfRem remBytes))
                              (remBytes.drop 4) res.1 freeSlots d64Spills res.2
                              (fun _ => hDrop4) (fun _ => hPrevNext4) (fun _ => by omega)
                        | none => rfl
      | none =>
          dsimp only
          have hShort : remBytes.length < 4 →
              (if !(decide (curOff % 4 = 0 ∧ curOff + 4 ≤ atom.bytes.length)) then false
               else
                 let w := word32OfBytesLE atom.bytes curOff
                 match _root_.Arm64.decode w with
                 | none => false
                 | some insn =>
                     if (insn == .system false 0#16) && (w != AtomSep.svc0InstrWord) then false
                     else if n == 0 && checkArm64AtomTailBr ccTable cc hints curOff insn st remOps term then
                       permSlots freeSlots initFreeSlots && d64Spills.isEmpty
                     else if n == 0 &&
                         checkArm64AtomSwitch atom hints mcfg0
                           (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.entryLocs).getD [])
                           (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.spOff).getD 0)
                           (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.saved).getD [])
                           (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.retState).getD .inReg)
                           curOff insn st remOps term then
                       checkTermFreeSlots hints.blocks initFreeSlots freeSlots term &&
                       checkTermD64Spills hints.blocks d64Spills term
                     else if n == 0 &&
                         checkArm64Term cc mcfg0
                           (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.entryLocs).getD [])
                           (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.spOff).getD 0)
                           (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.saved).getD [])
                           (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.retState).getD .inReg)
                           (BitVec.ofNat 64 curOff) insn st remOps term then
                       checkTermFreeSlots hints.blocks initFreeSlots freeSlots term &&
                       checkTermD64Spills hints.blocks d64Spills term
                     else
                       match checkArm64AtomSelfCallOpt atom ccTable cc hints curOff insn st remOps with
                       | some (st', opsRest) =>
                           checkArm64AtomBlockInsnsSlow atom ccTable cc hints mcfg0 initFreeSlots term
                             n (curOff + 4) st' freeSlots d64Spills opsRest
                       | none =>
                           match checkArm64AtomBlrOrSelfAdr atom ccTable cc hints curOff insn st remOps with
                           | some (st', opsRest) =>
                               checkArm64AtomBlockInsnsSlow atom ccTable cc hints mcfg0 initFreeSlots term
                                 n (curOff + 4) st' freeSlots d64Spills opsRest
                           | none =>
                              match checkArm64AtomStackProbeSlow atom cc
                                  (some (frameChunksLocalBaseOffAt hints.frameBaseOff hints.chunks))
                                  curOff insn st remOps with
                              | some (st', opsRest) =>
                                  match (generalizing := false) n with
                                  | n' + 4 =>
                                      checkArm64AtomBlockInsnsSlow atom ccTable cc hints mcfg0 initFreeSlots term
                                        n' (curOff + 20) st' freeSlots d64Spills opsRest
                                  | _ => false
                              | none =>
                               match checkArm64AtomD64Step cc (hints.blocks.any fun b => !b.d64Spills.isEmpty) insn st freeSlots d64Spills with
                               | some (st', fs', d64') =>
                                   checkArm64AtomBlockInsnsSlow atom ccTable cc hints mcfg0 initFreeSlots term
                                     n (curOff + 4) st' fs' d64' remOps
                               | none =>
                                   match checkArm64AtomGoMultiInsn atom cc curOff n insn st freeSlots with
                                   | some (extra, st', fs') =>
                                       match (generalizing := false) extra, n with
                                       | 1, n' + 1 =>
                                           checkArm64AtomBlockInsnsSlow atom ccTable cc hints mcfg0 initFreeSlots term
                                             n' (curOff + 8) st' fs' d64Spills remOps
                                       | 2, n' + 2 =>
                                           checkArm64AtomBlockInsnsSlow atom ccTable cc hints mcfg0 initFreeSlots term
                                             n' (curOff + 12) st' fs' d64Spills remOps
                                       | 3, n' + 3 =>
                                           checkArm64AtomBlockInsnsSlow atom ccTable cc hints mcfg0 initFreeSlots term
                                             n' (curOff + 16) st' fs' d64Spills remOps
                                       | 4, n' + 4 =>
                                           checkArm64AtomBlockInsnsSlow atom ccTable cc hints mcfg0 initFreeSlots term
                                             n' (curOff + 20) st' fs' d64Spills remOps
                                       | _, _ => false
                                   | none =>
                                       match checkArm64AtomNoRelocStep cc
                                           (some (frameChunksLocalBaseOffAt hints.frameBaseOff hints.chunks))
                                           insn st freeSlots remOps hints.reqCpu with
                                       | some (st', fs', opsRest) =>
                                           checkArm64AtomBlockInsnsSlow atom ccTable cc hints mcfg0 initFreeSlots term
                                             n (curOff + 4) st' fs' d64Spills opsRest
                                       | none =>
                                           match checkArm64AtomMixedStep cc
                                               (some (frameChunksLocalBaseOffAt hints.frameBaseOff hints.chunks))
                                               insn st freeSlots remOps with
                                           | some (st', fs', opsRest) =>
                                               checkArm64AtomBlockInsnsSlow atom ccTable cc hints mcfg0 initFreeSlots term
                                                 n (curOff + 4) st' fs' d64Spills opsRest
                                           | none =>
                                               match checkArm64FramePtrSetup cc insn st [] with
                                               | some st' =>
                                                   checkArm64AtomBlockInsnsSlow atom ccTable cc hints mcfg0 initFreeSlots term
                                                     n (curOff + 4) st' freeSlots d64Spills remOps
                                               | none =>
                                                   match checkArm64AtomGoFramePtrSetup cc insn st with
                                                   | some st' =>
                                                       checkArm64AtomBlockInsnsSlow atom ccTable cc hints mcfg0 initFreeSlots term
                                                         n (curOff + 4) st' freeSlots d64Spills remOps
                                                   | none => false) = false := by
            intro hLt
            rw [hRem, List.length_drop] at hLt
            have hNot : ¬ (curOff % 4 = 0 ∧ curOff + 4 ≤ atom.bytes.length) := by omega
            simp [hNot]
          match remBytes, hRem, hShort with
          | [], _, hShort => exact (hShort (by simp)).symm
          | [_], _, hShort => exact (hShort (by simp)).symm
          | [_, _], _, hShort => exact (hShort (by simp)).symm
          | [_, _, _], _, hShort => exact (hShort (by simp)).symm
          | b0 :: b1 :: b2 :: b3 :: remRest, hRem, _ =>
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
              simp only [decide_eq_true hBound, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hWord]
              cases _root_.Arm64.decode (word32OfBytesLE atom.bytes curOff) with
              | none => rfl
              | some insn =>
                  dsimp only
                  have hStepEq := checkArm64AtomNonRelocStepFast_eq_slow atom ccTable cc hints
                    (some (frameChunksLocalBaseOffAt hints.frameBaseOff hints.chunks))
                    (hints.blocks.any fun b => !b.d64Spills.isEmpty)
                    n curOff (word32OfBytesLE atom.bytes curOff) remRest insn st freeSlots d64Spills remOps
                    hRemRest hOffAl
                  have hTailBrEq :
                      checkArm64AtomTailBrFast ccTable cc hints curOff insn st remOps term =
                      checkArm64AtomTailBr ccTable cc hints curOff insn st remOps term := by
                    cases hGo : hints.goFpRedZone <;> cases insn <;>
                      simp [checkArm64AtomTailBrFast, checkArm64AtomTailBr, hGo]
                  have hSwitchEq :
                      checkArm64AtomSwitchFast atom hints mcfg0
                        (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.entryLocs).getD [])
                        (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.spOff).getD 0)
                        (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.saved).getD [])
                        (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.retState).getD .inReg)
                        curOff insn st remOps term =
                      checkArm64AtomSwitch atom hints mcfg0
                        (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.entryLocs).getD [])
                        (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.spOff).getD 0)
                        (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.saved).getD [])
                        (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.retState).getD .inReg)
                        curOff insn st remOps term := by
                    cases insn <;> rfl
                  have hSlowFold :
                      (match checkArm64AtomNonRelocStepSlowRef atom ccTable cc hints
                          (some (frameChunksLocalBaseOffAt hints.frameBaseOff hints.chunks))
                          (hints.blocks.any fun b => !b.d64Spills.isEmpty)
                          n curOff (word32OfBytesLE atom.bytes curOff) insn st freeSlots d64Spills remOps with
                       | .step1 st' fs' d64' opsRest =>
                           checkArm64AtomBlockInsnsSlow atom ccTable cc hints mcfg0 initFreeSlots term
                             n (curOff + 4) st' fs' d64' opsRest
                       | .probe5 _ st' opsRest =>
                           match (generalizing := false) n with
                           | n' + 4 =>
                               checkArm64AtomBlockInsnsSlow atom ccTable cc hints mcfg0 initFreeSlots term
                                 n' (curOff + 20) st' freeSlots d64Spills opsRest
                           | _ => false
                       | .goMulti extra _ st' fs' =>
                           match (generalizing := false) extra, n with
                           | 1, n' + 1 =>
                               checkArm64AtomBlockInsnsSlow atom ccTable cc hints mcfg0 initFreeSlots term
                                 n' (curOff + 8) st' fs' d64Spills remOps
                           | 2, n' + 2 =>
                               checkArm64AtomBlockInsnsSlow atom ccTable cc hints mcfg0 initFreeSlots term
                                 n' (curOff + 12) st' fs' d64Spills remOps
                           | 3, n' + 3 =>
                               checkArm64AtomBlockInsnsSlow atom ccTable cc hints mcfg0 initFreeSlots term
                                 n' (curOff + 16) st' fs' d64Spills remOps
                           | 4, n' + 4 =>
                               checkArm64AtomBlockInsnsSlow atom ccTable cc hints mcfg0 initFreeSlots term
                                 n' (curOff + 20) st' fs' d64Spills remOps
                           | _, _ => false
                       | .fail => false) =
                      (if (insn == .system false 0#16) && (word32OfBytesLE atom.bytes curOff != AtomSep.svc0InstrWord) then false
                       else
                         match checkArm64AtomSelfCallOpt atom ccTable cc hints curOff insn st remOps with
                         | some (st', opsRest) =>
                             checkArm64AtomBlockInsnsSlow atom ccTable cc hints mcfg0 initFreeSlots term
                               n (curOff + 4) st' freeSlots d64Spills opsRest
                         | none =>
                             match checkArm64AtomBlrOrSelfAdr atom ccTable cc hints curOff insn st remOps with
                             | some (st', opsRest) =>
                                 checkArm64AtomBlockInsnsSlow atom ccTable cc hints mcfg0 initFreeSlots term
                                   n (curOff + 4) st' freeSlots d64Spills opsRest
                             | none =>
                                match checkArm64AtomStackProbeSlow atom cc
                                    (some (frameChunksLocalBaseOffAt hints.frameBaseOff hints.chunks))
                                    curOff insn st remOps with
                                | some (st', opsRest) =>
                                    match (generalizing := false) n with
                                    | n' + 4 =>
                                        checkArm64AtomBlockInsnsSlow atom ccTable cc hints mcfg0 initFreeSlots term
                                          n' (curOff + 20) st' freeSlots d64Spills opsRest
                                    | _ => false
                                | none =>
                                 match checkArm64AtomD64Step cc (hints.blocks.any fun b => !b.d64Spills.isEmpty) insn st freeSlots d64Spills with
                                 | some (st', fs', d64') =>
                                     checkArm64AtomBlockInsnsSlow atom ccTable cc hints mcfg0 initFreeSlots term
                                       n (curOff + 4) st' fs' d64' remOps
                                 | none =>
                                     match checkArm64AtomGoMultiInsn atom cc curOff n insn st freeSlots with
                                     | some (extra, st', fs') =>
                                         match (generalizing := false) extra, n with
                                         | 1, n' + 1 =>
                                             checkArm64AtomBlockInsnsSlow atom ccTable cc hints mcfg0 initFreeSlots term
                                               n' (curOff + 8) st' fs' d64Spills remOps
                                         | 2, n' + 2 =>
                                             checkArm64AtomBlockInsnsSlow atom ccTable cc hints mcfg0 initFreeSlots term
                                               n' (curOff + 12) st' fs' d64Spills remOps
                                         | 3, n' + 3 =>
                                             checkArm64AtomBlockInsnsSlow atom ccTable cc hints mcfg0 initFreeSlots term
                                               n' (curOff + 16) st' fs' d64Spills remOps
                                         | 4, n' + 4 =>
                                             checkArm64AtomBlockInsnsSlow atom ccTable cc hints mcfg0 initFreeSlots term
                                               n' (curOff + 20) st' fs' d64Spills remOps
                                         | _, _ => false
                                     | none =>
                                         match checkArm64AtomNoRelocStep cc
                                             (some (frameChunksLocalBaseOffAt hints.frameBaseOff hints.chunks))
                                             insn st freeSlots remOps hints.reqCpu with
                                         | some (st', fs', opsRest) =>
                                             checkArm64AtomBlockInsnsSlow atom ccTable cc hints mcfg0 initFreeSlots term
                                               n (curOff + 4) st' fs' d64Spills opsRest
                                         | none =>
                                             match checkArm64AtomMixedStep cc
                                                 (some (frameChunksLocalBaseOffAt hints.frameBaseOff hints.chunks))
                                                 insn st freeSlots remOps with
                                             | some (st', fs', opsRest) =>
                                                 checkArm64AtomBlockInsnsSlow atom ccTable cc hints mcfg0 initFreeSlots term
                                                   n (curOff + 4) st' fs' d64Spills opsRest
                                             | none =>
                                                 match checkArm64FramePtrSetup cc insn st [] with
                                                 | some st' =>
                                                     checkArm64AtomBlockInsnsSlow atom ccTable cc hints mcfg0 initFreeSlots term
                                                       n (curOff + 4) st' freeSlots d64Spills remOps
                                                 | none =>
                                                     match checkArm64AtomGoFramePtrSetup cc insn st with
                                                     | some st' =>
                                                         checkArm64AtomBlockInsnsSlow atom ccTable cc hints mcfg0 initFreeSlots term
                                                           n (curOff + 4) st' freeSlots d64Spills remOps
                                                     | none => false) := by
                    dsimp only [checkArm64AtomNonRelocStepSlowRef]
                    by_cases hBad : ((insn == .system false 0#16) && (word32OfBytesLE atom.bytes curOff != AtomSep.svc0InstrWord)) = true
                    · simp only [hBad, ↓reduceIte]
                    · simp only [hBad, Bool.false_eq_true, ↓reduceIte]
                      cases checkArm64AtomSelfCallOpt atom ccTable cc hints curOff insn st remOps with
                      | some _ => rfl
                      | none =>
                          cases checkArm64AtomBlrOrSelfAdr atom ccTable cc hints curOff insn st remOps with
                          | some _ => rfl
                          | none =>
                              cases checkArm64AtomStackProbeSlow atom cc
                                  (some (frameChunksLocalBaseOffAt hints.frameBaseOff hints.chunks))
                                  curOff insn st remOps with
                              | some _ => rfl
                              | none =>
                                  cases checkArm64AtomD64Step cc (hints.blocks.any fun b => !b.d64Spills.isEmpty) insn st freeSlots d64Spills with
                                  | some _ => rfl
                                  | none =>
                                      cases checkArm64AtomGoMultiInsn atom cc curOff n insn st freeSlots with
                                      | some _ => rfl
                                      | none =>
                                          cases checkArm64AtomNoRelocStep cc
                                              (some (frameChunksLocalBaseOffAt hints.frameBaseOff hints.chunks))
                                              insn st freeSlots remOps hints.reqCpu with
                                          | some _ => rfl
                                          | none =>
                                              cases checkArm64AtomMixedStep cc
                                                  (some (frameChunksLocalBaseOffAt hints.frameBaseOff hints.chunks))
                                                  insn st freeSlots remOps with
                                              | some _ => rfl
                                              | none =>
                                                  cases checkArm64FramePtrSetup cc insn st [] with
                                                  | some _ => rfl
                                                  | none =>
                                                      cases checkArm64AtomGoFramePtrSetup cc insn st <;> rfl
                  cases n with
                  | zero =>
                      dsimp only
                      rw [checkArm64AtomBadInsn_false, hTailBrEq, hSwitchEq]
                      simp only [beq_self_eq_true, Bool.true_and]
                      split
                      · rfl
                      · rename_i hNotBad
                        split
                        · rfl
                        · split
                          · rfl
                          · split
                            · rfl
                            · simp only [hNotBad] at hSlowFold
                              refine Eq.trans ?_ hSlowFold
                              rw [hStepEq]
                              cases checkArm64AtomNonRelocStepSlowRef atom ccTable cc hints
                                  (some (frameChunksLocalBaseOffAt hints.frameBaseOff hints.chunks))
                                  (hints.blocks.any fun b => !b.d64Spills.isEmpty)
                                  0 curOff (word32OfBytesLE atom.bytes curOff) insn st freeSlots d64Spills remOps with
                              | step1 st' fs' d64' opsRest =>
                                  exact ih 0 (by omega) (curOff + 4) (some (word32OfBytesLE atom.bytes curOff))
                                    remRest st' fs' d64' opsRest
                                    (fun h => False.elim (h rfl)) (fun h => False.elim (h rfl)) (fun h => False.elim (h rfl))
                              | probe5 _ _ _ => rfl
                              | goMulti extra _ _ _ =>
                                  cases extra with
                                  | zero => rfl
                                  | succ e1 =>
                                      cases e1 with
                                      | zero => rfl
                                      | succ e2 =>
                                          cases e2 with
                                          | zero => rfl
                                          | succ e3 =>
                                              cases e3 with
                                              | zero => rfl
                                              | succ e4 => cases e4 <;> rfl
                              | fail => rfl
                  | succ m =>
                      dsimp only
                      have hSuccNe : ((m + 1 == 0) : Bool) = false := rfl
                      simp only [hSuccNe, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                      refine Eq.trans ?_ hSlowFold
                      rw [hStepEq]
                      cases hSlowRes : checkArm64AtomNonRelocStepSlowRef atom ccTable cc hints
                          (some (frameChunksLocalBaseOffAt hints.frameBaseOff hints.chunks))
                          (hints.blocks.any fun b => !b.d64Spills.isEmpty)
                          (m + 1) curOff (word32OfBytesLE atom.bytes curOff) insn st freeSlots d64Spills remOps with
                      | step1 st' fs' d64' opsRest =>
                          exact ih (m + 1) (by omega) (curOff + 4) (some (word32OfBytesLE atom.bytes curOff))
                            remRest st' fs' d64' opsRest
                            (fun _ => hRemRest) (fun _ _ hEq => by cases hEq; exact ⟨by omega, by simp⟩) (fun _ => by omega)
                      | probe5 remRest20 st' opsRest =>
                          have hRem20 := checkArm64AtomNonRelocStepSlowRef_probe5_rem hSlowRes
                          cases m with
                          | zero => rfl
                          | succ m1 =>
                          cases m1 with
                          | zero => rfl
                          | succ m2 =>
                          cases m2 with
                          | zero => rfl
                          | succ n' =>
                              exact ih n' (by omega) (curOff + 20) none remRest20 st'
                                freeSlots d64Spills opsRest (fun _ => hRem20)
                                (fun _ _ h => by cases h) (fun _ => by omega)
                      | goMulti extra remAfter st' fs' =>
                          have hRemA := checkArm64AtomNonRelocStepSlowRef_goMulti_rem hSlowRes
                          cases extra with
                          | zero => rfl
                          | succ e1 =>
                          cases e1 with
                          | zero =>
                              exact ih m (by omega) (curOff + 8) none remAfter st'
                                fs' d64Spills remOps (fun _ => by simpa using hRemA)
                                (fun _ _ h => by cases h) (fun _ => by omega)
                          | succ e2 =>
                          cases e2 with
                          | zero =>
                              cases m with
                              | zero => rfl
                              | succ n' =>
                                  exact ih n' (by omega) (curOff + 12) none remAfter st'
                                    fs' d64Spills remOps (fun _ => by simpa using hRemA)
                                    (fun _ _ h => by cases h) (fun _ => by omega)
                          | succ e3 =>
                          cases e3 with
                          | zero =>
                              cases m with
                              | zero => rfl
                              | succ m1 =>
                              cases m1 with
                              | zero => rfl
                              | succ n' =>
                                  exact ih n' (by omega) (curOff + 16) none remAfter st'
                                    fs' d64Spills remOps (fun _ => by simpa using hRemA)
                                    (fun _ _ h => by cases h) (fun _ => by omega)
                          | succ e4 =>
                          cases e4 with
                          | zero =>
                              cases m with
                              | zero => rfl
                              | succ m1 =>
                              cases m1 with
                              | zero => rfl
                              | succ m2 =>
                              cases m2 with
                              | zero => rfl
                              | succ n' =>
                                  exact ih n' (by omega) (curOff + 20) none remAfter st'
                                    fs' d64Spills remOps (fun _ => by simpa using hRemA)
                                    (fun _ _ h => by cases h) (fun _ => by omega)
                          | succ _ => rfl
                      | fail => rfl

public section

theorem checkArm64AtomBlockInsnsFast_eq_slow (atom : CodeAtom)
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc) (hints : Arm64AtomHints)
    (mcfg0 : MachCFG Instr) (initFreeSlots : List Int) (term : Term) :
    ∀ (count curOff : Nat) (remBytes : List (BitVec 8)) (st : Arm64StepState)
      (freeSlots : List Int) (d64Spills : List (Arm64Loc × Int)) (remOps : List Op),
      remBytes = atom.bytes.drop curOff →
      (count ≠ 0 → curOff % 4 = 0) →
      checkArm64AtomBlockInsnsFast atom ccTable cc hints mcfg0 initFreeSlots
        (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.entryLocs).getD [])
        (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.spOff).getD 0)
        (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.saved).getD [])
        (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.retState).getD .inReg)
        (some (frameChunksLocalBaseOffAt hints.frameBaseOff hints.chunks))
        (hints.blocks.any fun b => !b.d64Spills.isEmpty)
        term count curOff remBytes st freeSlots d64Spills remOps =
      checkArm64AtomBlockInsnsSlow atom ccTable cc hints mcfg0 initFreeSlots
        term count curOff st freeSlots d64Spills remOps := by
  intro count curOff remBytes st freeSlots d64Spills remOps hRem hAl
  exact checkArm64AtomBlockInsnsFastLoop_eq_slow atom ccTable cc hints mcfg0 initFreeSlots term
    count curOff none remBytes st freeSlots d64Spills remOps
    (fun _ => hRem) (fun _ _ h => by cases h) hAl

theorem checkArm64AtomBlockInsns_eq_true_iff (atom : CodeAtom)
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc) (hints : Arm64AtomHints)
    (mcfg0 : MachCFG Instr) (initFreeSlots : List Int) (term : Term)
    (count curOff : Nat) (st : Arm64StepState) (freeSlots : List Int)
    (d64Spills : List (Arm64Loc × Int)) (remOps : List Op) :
    checkArm64AtomBlockInsns atom ccTable cc hints mcfg0 initFreeSlots term
      count curOff st freeSlots d64Spills remOps = true ↔
    (count = 0 ∨ curOff % 4 = 0) ∧
    checkArm64AtomBlockInsnsSlow atom ccTable cc hints mcfg0 initFreeSlots term
      count curOff st freeSlots d64Spills remOps = true := by
  unfold checkArm64AtomBlockInsns
  by_cases hZero : count = 0
  · subst hZero
    simp only [beq_self_eq_true, ↓reduceIte, true_or, true_and]
    rw [checkArm64AtomBlockInsnsFastLoop_eq_slow atom ccTable cc hints mcfg0 initFreeSlots term
      0 curOff none [] st freeSlots d64Spills remOps
      (fun h => False.elim (h rfl)) (fun h => False.elim (h rfl)) (fun h => False.elim (h rfl))]
  · have hNe : (count == 0) = false := beq_false_of_ne hZero
    simp only [hNe, Bool.false_eq_true, ↓reduceIte, hZero, false_or]
    by_cases hAl : curOff % 4 = 0
    · rw [decide_eq_true hAl]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hAl, true_and]
      by_cases hGe : 4 ≤ curOff
      · simp only [hGe, ↓reduceIte]
        have hRem : (atom.bytes.drop (curOff - 4)).drop 4 = atom.bytes.drop curOff := by
          rw [List.drop_drop]; congr 1; omega
        have hPrev : ∀ pw, some (word32OfRem (atom.bytes.drop (curOff - 4))) = some pw →
            4 ≤ curOff ∧ pw = word32OfBytesLE atom.bytes (curOff - 4) := by
          intro pw hEq
          cases hEq
          exact ⟨hGe, word32OfRem_eq rfl⟩
        rw [checkArm64AtomBlockInsnsFastLoop_eq_slow atom ccTable cc hints mcfg0 initFreeSlots term
          count curOff (some (word32OfRem (atom.bytes.drop (curOff - 4))))
          ((atom.bytes.drop (curOff - 4)).drop 4) st freeSlots d64Spills remOps
          (fun _ => hRem) (fun _ => hPrev) (fun _ => hAl)]
      · simp only [hGe, ↓reduceIte]
        rw [checkArm64AtomBlockInsnsFastLoop_eq_slow atom ccTable cc hints mcfg0 initFreeSlots term
          count curOff none (atom.bytes.drop curOff) st freeSlots d64Spills remOps
          (fun _ => rfl) (fun _ _ h => by cases h) (fun _ => hAl)]
    · simp [hAl]

theorem checkAtomNoTpidrBlockInsnsFast_eq_slow (atom : CodeAtom) :
    ∀ (count curOff : Nat) (remBytes : List (BitVec 8)),
      remBytes = atom.bytes.drop curOff →
      (count ≠ 0 → curOff % 4 = 0) →
      checkAtomNoTpidrBlockInsnsFast atom count curOff remBytes =
      checkAtomNoTpidrBlockInsnsSlow atom count curOff := by
  intro count
  induction count using Nat.strongRecOn with
  | ind count ih =>
  cases count with
  | zero => intro _ _ _ _; rfl
  | succ n =>
      intro curOff remBytes hRem hAl
      have hOffAl : curOff % 4 = 0 := hAl (Nat.succ_ne_zero n)
      have hDrop4 : remBytes.drop 4 = atom.bytes.drop (curOff + 4) := by
        rw [hRem, List.drop_drop, Nat.add_comm]
      have hDrop8 : remBytes.drop 8 = atom.bytes.drop (curOff + 8) := by
        rw [hRem, List.drop_drop, Nat.add_comm]
      unfold checkAtomNoTpidrBlockInsnsFast checkAtomNoTpidrBlockInsnsSlow
      cases relocSiteAt atom.relocs curOff with
      | some r =>
          dsimp only
          split
          · rfl
          · split
            · rw [relaxableAdrpAddWords_eq atom curOff (word32OfRem_eq hRem) (word32OfRem_eq hDrop4)]
              cases relaxableAdrpAddAt atom curOff with
              | some _ =>
                  cases n with
                  | zero => rfl
                  | succ n' => exact ih n' (by omega) (curOff + 8) (remBytes.drop 8) hDrop8 (fun _ => by omega)
              | none => exact ih n (by omega) (curOff + 4) (remBytes.drop 4) hDrop4 (fun _ => by omega)
            · exact ih n (by omega) (curOff + 4) (remBytes.drop 4) hDrop4 (fun _ => by omega)
      | none =>
          dsimp only
          have hShort : remBytes.length < 4 →
              (if !(decide (curOff % 4 = 0 ∧ curOff + 4 ≤ atom.bytes.length)) then false
               else
                 match _root_.Arm64.decode (word32OfBytesLE atom.bytes curOff) with
                 | none => false
                 | some insn => !insnUsesTpidr insn && checkAtomNoTpidrBlockInsnsSlow atom n (curOff + 4)) = false := by
            intro hLt
            rw [hRem, List.length_drop] at hLt
            have hNot : ¬ (curOff % 4 = 0 ∧ curOff + 4 ≤ atom.bytes.length) := by omega
            simp [hNot]
          match remBytes, hRem, hShort with
          | [], _, hShort => exact (hShort (by simp)).symm
          | [_], _, hShort => exact (hShort (by simp)).symm
          | [_, _], _, hShort => exact (hShort (by simp)).symm
          | [_, _, _], _, hShort => exact (hShort (by simp)).symm
          | b0 :: b1 :: b2 :: b3 :: remRest, hRem, _ =>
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
              simp only [decide_eq_true hBound, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hWord]
              cases _root_.Arm64.decode (word32OfBytesLE atom.bytes curOff) with
              | none => rfl
              | some insn =>
                  dsimp only
                  rw [ih n (by omega) (curOff + 4) remRest hRemRest (fun _ => by omega)]

theorem checkAtomNoTpidrBlockInsns_eq_true_iff (atom : CodeAtom) (count curOff : Nat) :
    checkAtomNoTpidrBlockInsns atom count curOff = true ↔
    (count = 0 ∨ curOff % 4 = 0) ∧ checkAtomNoTpidrBlockInsnsSlow atom count curOff = true := by
  unfold checkAtomNoTpidrBlockInsns
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨hAl, hFast⟩
    refine ⟨hAl, ?_⟩
    rw [← checkAtomNoTpidrBlockInsnsFast_eq_slow atom count curOff (atom.bytes.drop curOff) rfl
      (fun hNe => hAl.resolve_left hNe)]
    exact hFast
  · rintro ⟨hAl, hSlow⟩
    refine ⟨hAl, ?_⟩
    rw [checkAtomNoTpidrBlockInsnsFast_eq_slow atom count curOff (atom.bytes.drop curOff) rfl
      (fun hNe => hAl.resolve_left hNe)]
    exact hSlow

end -- public section

public section

theorem checkAtomNoMrsTpidrBlockInsnsFast_eq_slow (atom : CodeAtom) :
    ∀ (count curOff : Nat) (remBytes : List (BitVec 8)),
      remBytes = atom.bytes.drop curOff →
      (count ≠ 0 → curOff % 4 = 0) →
      checkAtomNoMrsTpidrBlockInsnsFast atom count curOff remBytes =
      checkAtomNoMrsTpidrBlockInsnsSlow atom count curOff := by
  intro count
  induction count using Nat.strongRecOn with
  | ind count ih =>
  cases count with
  | zero => intro _ _ _ _; rfl
  | succ n =>
      intro curOff remBytes hRem hAl
      have hOffAl : curOff % 4 = 0 := hAl (Nat.succ_ne_zero n)
      have hDrop4 : remBytes.drop 4 = atom.bytes.drop (curOff + 4) := by
        rw [hRem, List.drop_drop, Nat.add_comm]
      have hDrop8 : remBytes.drop 8 = atom.bytes.drop (curOff + 8) := by
        rw [hRem, List.drop_drop, Nat.add_comm]
      unfold checkAtomNoMrsTpidrBlockInsnsFast checkAtomNoMrsTpidrBlockInsnsSlow
      cases relocSiteAt atom.relocs curOff with
      | some r =>
          dsimp only
          split
          · rfl
          · split
            · rw [relaxableAdrpAddWords_eq atom curOff (word32OfRem_eq hRem) (word32OfRem_eq hDrop4)]
              cases relaxableAdrpAddAt atom curOff with
              | some _ =>
                  cases n with
                  | zero => rfl
                  | succ n' => exact ih n' (by omega) (curOff + 8) (remBytes.drop 8) hDrop8 (fun _ => by omega)
              | none => exact ih n (by omega) (curOff + 4) (remBytes.drop 4) hDrop4 (fun _ => by omega)
            · exact ih n (by omega) (curOff + 4) (remBytes.drop 4) hDrop4 (fun _ => by omega)
      | none =>
          dsimp only
          have hShort : remBytes.length < 4 →
              (if !(decide (curOff % 4 = 0 ∧ curOff + 4 ≤ atom.bytes.length)) then false
               else
                 match _root_.Arm64.decode (word32OfBytesLE atom.bytes curOff) with
                 | none => false
                 | some insn => !insnReadsTpidr insn && checkAtomNoMrsTpidrBlockInsnsSlow atom n (curOff + 4)) = false := by
            intro hLt
            rw [hRem, List.length_drop] at hLt
            have hNot : ¬ (curOff % 4 = 0 ∧ curOff + 4 ≤ atom.bytes.length) := by omega
            simp [hNot]
          match remBytes, hRem, hShort with
          | [], _, hShort => exact (hShort (by simp)).symm
          | [_], _, hShort => exact (hShort (by simp)).symm
          | [_, _], _, hShort => exact (hShort (by simp)).symm
          | [_, _, _], _, hShort => exact (hShort (by simp)).symm
          | b0 :: b1 :: b2 :: b3 :: remRest, hRem, _ =>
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
              simp only [decide_eq_true hBound, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hWord]
              cases _root_.Arm64.decode (word32OfBytesLE atom.bytes curOff) with
              | none => rfl
              | some insn =>
                  dsimp only
                  rw [ih n (by omega) (curOff + 4) remRest hRemRest (fun _ => by omega)]

theorem checkAtomNoMrsTpidrBlockInsns_eq_true_iff (atom : CodeAtom) (count curOff : Nat) :
    checkAtomNoMrsTpidrBlockInsns atom count curOff = true ↔
    (count = 0 ∨ curOff % 4 = 0) ∧ checkAtomNoMrsTpidrBlockInsnsSlow atom count curOff = true := by
  unfold checkAtomNoMrsTpidrBlockInsns
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨hAl, hFast⟩
    refine ⟨hAl, ?_⟩
    rw [← checkAtomNoMrsTpidrBlockInsnsFast_eq_slow atom count curOff (atom.bytes.drop curOff) rfl
      (fun hNe => hAl.resolve_left hNe)]
    exact hFast
  · rintro ⟨hAl, hSlow⟩
    refine ⟨hAl, ?_⟩
    rw [checkAtomNoMrsTpidrBlockInsnsFast_eq_slow atom count curOff (atom.bytes.drop curOff) rfl
      (fun hNe => hAl.resolve_left hNe)]
    exact hSlow

theorem checkAtomNoMrsTpidrBlockInsnsSlow_of_noTpidr (atom : CodeAtom) :
    ∀ (count curOff : Nat),
      checkAtomNoTpidrBlockInsnsSlow atom count curOff = true →
      checkAtomNoMrsTpidrBlockInsnsSlow atom count curOff = true := by
  intro count
  induction count using Nat.strongRecOn with
  | ind count ih =>
  cases count with
  | zero => intro _ _; rfl
  | succ n =>
      intro curOff h
      unfold checkAtomNoTpidrBlockInsnsSlow at h
      unfold checkAtomNoMrsTpidrBlockInsnsSlow
      cases hRel : relocSiteAt atom.relocs curOff with
      | some r =>
          simp only [hRel] at h ⊢
          by_cases hj : (r.kind == .jump26) = true
          · simp only [hj, ↓reduceIte] at h ⊢; exact h
          · have hjf : (r.kind == .jump26) = false := Bool.eq_false_iff.mpr hj
            simp only [hjf, Bool.false_eq_true, ↓reduceIte] at h ⊢
            by_cases ha : (r.kind == .adrpHi21) = true
            · simp only [ha, ↓reduceIte] at h ⊢
              cases hAdrp : relaxableAdrpAddAt atom curOff with
              | some p =>
                  simp only [hAdrp] at h ⊢
                  cases n with
                  | zero => exact h
                  | succ n' => exact ih n' (by omega) (curOff + 8) h
              | none =>
                  simp only [hAdrp] at h ⊢
                  exact ih n (by omega) (curOff + 4) h
            · have haf : (r.kind == .adrpHi21) = false := Bool.eq_false_iff.mpr ha
              simp only [haf, Bool.false_eq_true, ↓reduceIte] at h ⊢
              exact ih n (by omega) (curOff + 4) h
      | none =>
          simp only [hRel] at h ⊢
          by_cases hb : curOff % 4 = 0 ∧ curOff + 4 ≤ atom.bytes.length
          · have hbt : decide (curOff % 4 = 0 ∧ curOff + 4 ≤ atom.bytes.length) = true := decide_eq_true hb
            simp only [hbt, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
            cases hDec : _root_.Arm64.decode (word32OfBytesLE atom.bytes curOff) with
            | none => simp only [hDec] at h; cases h
            | some insn =>
                simp only [hDec, Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
                exact ⟨insnReadsTpidr_false_of_insnUsesTpidr_false h.1,
                  ih n (by omega) (curOff + 4) h.2⟩
          · have hbf : decide (curOff % 4 = 0 ∧ curOff + 4 ≤ atom.bytes.length) = false := decide_eq_false hb
            simp only [hbf, Bool.not_false, ↓reduceIte] at h; cases h

theorem checkAtomNoMrsTpidrBlockInsns_of_noTpidr (atom : CodeAtom) (count curOff : Nat)
    (h : checkAtomNoTpidrBlockInsns atom count curOff = true) :
    checkAtomNoMrsTpidrBlockInsns atom count curOff = true := by
  rw [checkAtomNoTpidrBlockInsns_eq_true_iff] at h
  rw [checkAtomNoMrsTpidrBlockInsns_eq_true_iff]
  exact ⟨h.1, checkAtomNoMrsTpidrBlockInsnsSlow_of_noTpidr atom count curOff h.2⟩

theorem checkAtomNoMrsTpidr_of_checkAtomNoTpidr (atom : CodeAtom) (hints : Arm64AtomHints)
    (h : checkAtomNoTpidr atom hints = true) :
    checkAtomNoMrsTpidr atom hints = true := by
  unfold checkAtomNoTpidr at h
  unfold checkAtomNoMrsTpidr
  rw [List.all_eq_true] at h ⊢
  intro bh hbh
  have hb := h bh hbh
  cases hDead : bh.dead with
  | true => simp
  | false =>
      simp only [hDead, Bool.false_eq_true, ↓reduceIte] at hb ⊢
      exact checkAtomNoMrsTpidrBlockInsns_of_noTpidr atom bh.insnsLen bh.off hb

end -- public section

end ProofLib.Arm64.V4
