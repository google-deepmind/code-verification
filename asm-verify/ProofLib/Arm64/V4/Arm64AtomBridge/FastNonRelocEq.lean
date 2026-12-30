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

/-!
# `Arm64AtomBridge.FastNonRelocEq`

Equivalence theorems connecting fast non-reloc step checkers to slow checkers.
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

public section

theorem takeWord32LE?_of_drop {bs rem : List (BitVec 8)} {off : Nat}
    (h : rem = bs.drop off) :
    (off + 4 ≤ bs.length →
      takeWord32LE? rem = some (word32OfBytesLE bs off, bs.drop (off + 4))) ∧
    (¬ off + 4 ≤ bs.length → takeWord32LE? rem = none) := by
  subst h
  cases hDrop : bs.drop off with
  | nil =>
      have hL : ¬ off + 4 ≤ bs.length := by
        have := congrArg List.length hDrop; simp at this; omega
      exact ⟨fun h => False.elim (hL h), fun _ => rfl⟩
  | cons b0 r0 =>
      cases r0 with
      | nil =>
          have hL : ¬ off + 4 ≤ bs.length := by
            have := congrArg List.length hDrop; simp at this; omega
          exact ⟨fun h => False.elim (hL h), fun _ => rfl⟩
      | cons b1 r1 =>
          cases r1 with
          | nil =>
              have hL : ¬ off + 4 ≤ bs.length := by
                have := congrArg List.length hDrop; simp at this; omega
              exact ⟨fun h => False.elim (hL h), fun _ => rfl⟩
          | cons b2 r2 =>
              cases r2 with
              | nil =>
                  have hL : ¬ off + 4 ≤ bs.length := by
                    have := congrArg List.length hDrop; simp at this; omega
                  exact ⟨fun h => False.elim (hL h), fun _ => rfl⟩
              | cons b3 rest =>
                  have hL : off + 4 ≤ bs.length := by
                    have := congrArg List.length hDrop; simp at this; omega
                  have hW := word32OfBytesLE_of_drop_cons4 hDrop
                  have hRest : rest = bs.drop (off + 4) := by
                    have := congrArg (List.drop 4) hDrop
                    simpa [List.drop_drop, Nat.add_assoc] using this.symm
                  exact ⟨fun _ => by simp [takeWord32LE?, hW, hRest], fun h => False.elim (h hL)⟩

end -- public section

private theorem checkArm64AtomStackProbeFast_eq_slow (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (localBaseOff : Option Int) (curOff : Nat) (remRest : List (BitVec 8))
    (insn : _root_.Arm64.Instr) (st : Arm64StepState) (remOps : List Op)
    (hRemRest : remRest = atom.bytes.drop (curOff + 4)) :
    (match checkArm64AtomStackProbeFast atom cc localBaseOff curOff remRest insn st remOps with
     | some (remRest20, st', opsRest) =>
         checkArm64AtomStackProbeSlow atom cc localBaseOff curOff insn st remOps = some (st', opsRest) ∧
         remRest20 = atom.bytes.drop (curOff + 20)
     | none =>
         checkArm64AtomStackProbeSlow atom cc localBaseOff curOff insn st remOps = none) := by
  unfold checkArm64AtomStackProbeFast checkArm64AtomStackProbeSlow
  cases insn with
  | addSubImm w op rd rn imm12 shift12 =>
      cases w <;> cases op <;> cases rd <;> cases rn <;> cases shift12 <;> try rfl
      cases localBaseOff with
      | none => rfl
      | some lb =>
          dsimp only
          by_cases hLen20 : curOff + 20 ≤ atom.bytes.length
          · have h1 := (takeWord32LE?_of_drop hRemRest).1 (by omega)
            have h2 := (takeWord32LE?_of_drop (bs := atom.bytes) (off := curOff + 8) rfl).1 (by omega)
            have h3 := (takeWord32LE?_of_drop (bs := atom.bytes) (off := curOff + 12) rfl).1 (by omega)
            have h4 := (takeWord32LE?_of_drop (bs := atom.bytes) (off := curOff + 16) rfl).1 (by omega)
            have h8 : curOff + 4 + 4 = curOff + 8 := by omega
            have h12 : curOff + 8 + 4 = curOff + 12 := by omega
            have h16 : curOff + 12 + 4 = curOff + 16 := by omega
            have h20 : curOff + 16 + 4 = curOff + 20 := by omega
            rw [h8] at h1; rw [h12] at h2; rw [h16] at h3; rw [h20] at h4
            simp only [h1, h2, h3, h4, hLen20, decide_true, Bool.true_and]
            by_cases hRelOk :
                ((relocSiteAt atom.relocs (curOff + 4)).isNone &&
                 (relocSiteAt atom.relocs (curOff + 8)).isNone &&
                 (relocSiteAt atom.relocs (curOff + 12)).isNone &&
                 (relocSiteAt atom.relocs (curOff + 16)).isNone) = true
            · simp only [hRelOk, ↓reduceIte]
              cases checkArm64StackProbeLoopWords cc lb
                    (.addSubImm .W64 .SUB (.gpr _) .sp imm12 true)
                    (word32OfBytesLE atom.bytes (curOff + 4))
                    (word32OfBytesLE atom.bytes (curOff + 8))
                    (word32OfBytesLE atom.bytes (curOff + 12))
                    (word32OfBytesLE atom.bytes (curOff + 16)) st remOps with
              | none => rfl
              | some p => exact ⟨rfl, rfl⟩
            · simp only [hRelOk, Bool.false_eq_true, ↓reduceIte]
          · simp only [hLen20, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            by_cases h8 : curOff + 8 ≤ atom.bytes.length
            · have t1 := (takeWord32LE?_of_drop hRemRest).1 (by omega)
              have h8e : curOff + 4 + 4 = curOff + 8 := by omega
              rw [h8e] at t1; simp only [t1]
              by_cases h12 : curOff + 12 ≤ atom.bytes.length
              · have t2 := (takeWord32LE?_of_drop (bs := atom.bytes) (off := curOff + 8) rfl).1 (by omega)
                have h12e : curOff + 8 + 4 = curOff + 12 := by omega
                rw [h12e] at t2; simp only [t2]
                by_cases h16 : curOff + 16 ≤ atom.bytes.length
                · have t3 := (takeWord32LE?_of_drop (bs := atom.bytes) (off := curOff + 12) rfl).1 (by omega)
                  have h16e : curOff + 12 + 4 = curOff + 16 := by omega
                  rw [h16e] at t3; simp only [t3]
                  have t4 := (takeWord32LE?_of_drop (bs := atom.bytes) (off := curOff + 16) rfl).2 (by omega)
                  simp only [t4]
                · have t3 := (takeWord32LE?_of_drop (bs := atom.bytes) (off := curOff + 12) rfl).2 (by omega)
                  simp only [t3]
              · have t2 := (takeWord32LE?_of_drop (bs := atom.bytes) (off := curOff + 8) rfl).2 (by omega)
                simp only [t2]
            · have t1 := (takeWord32LE?_of_drop hRemRest).2 (by omega)
              simp only [t1]
  | _ => rfl

private theorem decodeNoRelocAtFast_eq (atom : CodeAtom) (off : Nat) (bs : List (BitVec 8))
    (hBs : bs = atom.bytes.drop off) (hAl : off % 4 = 0) :
    match decodeNoRelocAtFast atom off bs with
    | some (i, tail) =>
        decodeNoRelocAt atom off = some i ∧ tail = atom.bytes.drop (off + 4)
    | none => decodeNoRelocAt atom off = none := by
  unfold decodeNoRelocAtFast decodeNoRelocAt
  cases hRel : (relocSiteAt atom.relocs off).isNone with
  | false => simp
  | true =>
      simp only [↓reduceIte, Bool.true_and]
      have hShort : bs.length < 4 →
          (if decide (off % 4 = 0 ∧ off + 4 ≤ atom.bytes.length) then
            _root_.Arm64.decode (word32OfBytesLE atom.bytes off) else none) = none := by
        intro hLt
        rw [hBs, List.length_drop] at hLt
        have hNot : ¬ (off % 4 = 0 ∧ off + 4 ≤ atom.bytes.length) := by omega
        simp [hNot]
      match bs, hBs, hShort with
      | [], _, hShort => exact hShort (by simp)
      | [_], _, hShort => exact hShort (by simp)
      | [_, _], _, hShort => exact hShort (by simp)
      | [_, _, _], _, hShort => exact hShort (by simp)
      | b0 :: b1 :: b2 :: b3 :: tail, hBs, _ =>
          have hDrop : atom.bytes.drop off = b0 :: b1 :: b2 :: b3 :: tail := hBs.symm
          have hBound : off % 4 = 0 ∧ off + 4 ≤ atom.bytes.length := by
            have hLen := congrArg List.length hDrop
            simp only [List.length_drop, List.length_cons] at hLen
            exact ⟨hAl, by omega⟩
          have hWord : b3 ++ b2 ++ b1 ++ b0 = word32OfBytesLE atom.bytes off :=
            (word32OfBytesLE_of_drop_cons4 hDrop).symm
          have hTail : tail = atom.bytes.drop (off + 4) := by
            have h4 := congrArg (List.drop 4) hDrop
            simpa only [List.drop_drop, List.drop_succ_cons, List.drop_zero, Nat.add_comm] using h4.symm
          dsimp only
          rw [hWord]
          simp only [decide_eq_true hBound, ↓reduceIte]
          cases _root_.Arm64.decode (word32OfBytesLE atom.bytes off) with
          | none => rfl
          | some i => exact ⟨rfl, hTail⟩

public section

theorem checkArm64AtomGoMultiInsnFast_eq_slow (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (curOff n : Nat) (remRest : List (BitVec 8)) (insn0 : Instr) (st : Arm64StepState)
    (freeSlots : List Int)
    (hRemRest : remRest = atom.bytes.drop (curOff + 4))
    (hAl : curOff % 4 = 0) :
    match checkArm64AtomGoMultiInsnFast atom cc curOff n remRest insn0 st freeSlots with
    | some (extra, st', fs', remAfter) =>
        checkArm64AtomGoMultiInsn atom cc curOff n insn0 st freeSlots = some (extra, st', fs') ∧
        remAfter = atom.bytes.drop (curOff + 4 * (extra + 1)) ∧
        (extra = 1 ∨ extra = 2 ∨ extra = 3 ∨ extra = 4)
    | none =>
        checkArm64AtomGoMultiInsn atom cc curOff n insn0 st freeSlots = none := by
  unfold checkArm64AtomGoMultiInsnFast checkArm64AtomGoMultiInsn
  cases insn0 with
  | moveWide w op rd imm16 hw =>
      cases w <;> cases op <;> cases rd <;> try rfl
      rename_i r
      by_cases hr : r = 27#5
      · subst hr
        cases n with
        | zero => rfl
        | succ n0 =>
            dsimp only
            have h1 := decodeNoRelocAtFast_eq atom (curOff + 4) remRest hRemRest (by omega)
            cases hF1 : decodeNoRelocAtFast atom (curOff + 4) remRest with
            | none => simp only [hF1] at h1 ⊢; rw [h1]
            | some p1 =>
                rcases p1 with ⟨insn1, tail1⟩
                simp only [hF1] at h1 ⊢
                rcases h1 with ⟨hD1, hT1⟩
                have hO8 : curOff + 4 + 4 = curOff + 8 := by omega
                rw [hO8] at hT1
                rw [hD1]
                cases hE1 : checkArm64AtomGoLargeEpilogue cc (.moveWide .W64 .MOVZ (.gpr 27#5) imm16 hw) insn1 st with
                | some st' =>
                    simp [hE1, hT1]
                | none =>
                    simp only [hE1]
                    by_cases hN2 : 2 ≤ n0 + 1
                    · simp only [hN2, ↓reduceIte]
                      have h2 := decodeNoRelocAtFast_eq atom (curOff + 8) tail1 hT1 (by omega)
                      cases hF2 : decodeNoRelocAtFast atom (curOff + 8) tail1 with
                      | none => simp only [hF2] at h2 ⊢; rw [h2]
                      | some p2 =>
                          rcases p2 with ⟨insn2, tail2⟩
                          simp only [hF2] at h2 ⊢
                          rcases h2 with ⟨hD2, hT2⟩
                          have hO12 : curOff + 8 + 4 = curOff + 12 := by omega
                          rw [hO12] at hT2
                          rw [hD2]
                          cases hE2 : checkArm64AtomGoLargeEpilogueMovk cc
                              (.moveWide .W64 .MOVZ (.gpr 27#5) imm16 hw) insn1 insn2 st with
                          | some st' =>
                              simp [hE2, hT2]
                          | none =>
                              simp only [hE2]
                              by_cases hN3 : 3 ≤ n0 + 1
                              · simp only [hN3, ↓reduceIte]
                                have h3 := decodeNoRelocAtFast_eq atom (curOff + 12) tail2 hT2 (by omega)
                                cases hF3 : decodeNoRelocAtFast atom (curOff + 12) tail2 with
                                | none => simp only [hF3] at h3 ⊢; rw [h3]
                                | some p3 =>
                                    rcases p3 with ⟨insn3, tail3⟩
                                    simp only [hF3] at h3 ⊢
                                    rcases h3 with ⟨hD3, hT3⟩
                                    have hO16 : curOff + 12 + 4 = curOff + 16 := by omega
                                    rw [hO16] at hT3
                                    rw [hD3]
                                    cases hP3 : checkArm64AtomGoLargePrologue cc
                                        (.moveWide .W64 .MOVZ (.gpr 27#5) imm16 hw)
                                        insn1 insn2 insn3 st freeSlots with
                                    | some res =>
                                        simp [hP3, hT3]
                                    | none =>
                                        simp only [hP3]
                                        by_cases hN4 : 4 ≤ n0 + 1
                                        · simp only [hN4, ↓reduceIte]
                                          have h4 := decodeNoRelocAtFast_eq atom (curOff + 16) tail3 hT3 (by omega)
                                          cases hF4 : decodeNoRelocAtFast atom (curOff + 16) tail3 with
                                          | none => simp only [hF4] at h4 ⊢; rw [h4]
                                          | some p4 =>
                                              rcases p4 with ⟨insn4, tail4⟩
                                              simp only [hF4] at h4 ⊢
                                              rcases h4 with ⟨hD4, hT4⟩
                                              have hO20 : curOff + 16 + 4 = curOff + 20 := by omega
                                              rw [hO20] at hT4
                                              rw [hD4]
                                              cases hP4 : checkArm64AtomGoLargePrologueMovk cc
                                                  (.moveWide .W64 .MOVZ (.gpr 27#5) imm16 hw)
                                                  insn1 insn2 insn3 insn4 st freeSlots with
                                              | some res =>
                                                  simp [hP4, hT4]
                                              | none => simp only [hP4]
                                        · simp only [hN4, ↓reduceIte]
                              · simp only [hN3, ↓reduceIte]
                    · simp only [hN2, ↓reduceIte]
      · simp [hr]
  | addSubImm w op rd rn imm12 shift12 =>
      cases w with
      | W32 => rfl
      | W64 =>
      cases op with
      | ADD | ADDS | SUBS => rfl
      | SUB =>
      cases rd with
      | sp | xzr => rfl
      | gpr r =>
      cases rn with
      | gpr _ | xzr => simp
      | sp =>
      by_cases hr : r = 20#5
      · subst hr
        match n with
        | 0 | 1 => rfl
        | n0 + 2 =>
            dsimp only
            have h1 := decodeNoRelocAtFast_eq atom (curOff + 4) remRest hRemRest (by omega)
            cases hF1 : decodeNoRelocAtFast atom (curOff + 4) remRest with
            | none => simp only [hF1] at h1 ⊢; rw [h1]
            | some p1 =>
                rcases p1 with ⟨insn1, tail1⟩
                simp only [hF1] at h1 ⊢
                rcases h1 with ⟨hD1, hT1⟩
                have hO8 : curOff + 4 + 4 = curOff + 8 := by omega
                rw [hO8] at hT1
                rw [hD1]
                have h2 := decodeNoRelocAtFast_eq atom (curOff + 8) tail1 hT1 (by omega)
                cases hF2 : decodeNoRelocAtFast atom (curOff + 8) tail1 with
                | none => simp only [hF2] at h2 ⊢; rw [h2]
                | some p2 =>
                    rcases p2 with ⟨insn2, tail2⟩
                    simp only [hF2] at h2 ⊢
                    rcases h2 with ⟨hD2, hT2⟩
                    have hO12 : curOff + 8 + 4 = curOff + 12 := by omega
                    rw [hO12] at hT2
                    rw [hD2]
                    cases hM : checkArm64AtomGoMedPrologue cc
                        (.addSubImm .W64 .SUB (.gpr 20#5) .sp imm12 shift12)
                        insn1 insn2 st freeSlots with
                    | some res =>
                        simp [hM, hT2]
                    | none => simp only [hM]
      · simp [hr]
  | _ => rfl

end -- public section

private theorem findArm64MemExtInsnSplitAux_none_of'
    (cc : CallConv Arm64Loc) (localBaseOff? : Option Int)
    (insn : Instr) (st : Arm64StepState)
    (hNone : ∀ pref, checkArm64MemExtInsn cc localBaseOff? insn st pref = none) :
    ∀ revPref ops, findArm64MemExtInsnSplitAux cc localBaseOff? insn st revPref ops = none
  | _, [] => by simp [findArm64MemExtInsnSplitAux, hNone]
  | revPref, op :: more => by
      simp only [findArm64MemExtInsnSplitAux, hNone]
      exact findArm64MemExtInsnSplitAux_none_of' cc localBaseOff? insn st hNone (op :: revPref) more

private theorem findArm64MemExtInsnSplit_none_of'
    (cc : CallConv Arm64Loc) (localBaseOff? : Option Int)
    (insn : Instr) (st : Arm64StepState) (ops : List Op)
    (hNone : ∀ pref, checkArm64MemExtInsn cc localBaseOff? insn st pref = none) :
    findArm64MemExtInsnSplit cc localBaseOff? insn st ops = none :=
  findArm64MemExtInsnSplitAux_none_of' cc localBaseOff? insn st hNone [] ops

private theorem checkArm64AtomNoRelocStepFast_eq (cc : CallConv Arm64Loc)
    (localBaseOff? : Option Int) (insn : Instr) (st : Arm64StepState)
    (freeSlots : List Int) (remOps : List Op)
    (reqCpu : _root_.Arm64.CpuProfile := .baseline) :
    checkArm64AtomNoRelocStepFast cc localBaseOff? insn st freeSlots remOps reqCpu =
    checkArm64AtomNoRelocStep cc localBaseOff? insn st freeSlots remOps reqCpu := by
  by_cases hF : AtomSep.instrSupportedBy reqCpu insn = false
  · rw [show checkArm64AtomNoRelocStep cc localBaseOff? insn st freeSlots remOps reqCpu = none by
      simp [checkArm64AtomNoRelocStep, hF]]
    have hBaseFalse : AtomSep.instrSupportedBy .baseline insn = false := by
      cases h : AtomSep.instrSupportedBy .baseline insn
      · rfl
      · have hT := AtomSep.instrSupportedBy_of_baseline h reqCpu; rw [hT] at hF; cases hF
    cases insn <;>
      first
      | (exfalso; exact Bool.noConfusion hBaseFalse)
      | rfl
      | (dsimp only [checkArm64AtomNoRelocStepFast]; simp only [hF, Bool.not_false, ↓reduceIte])
  have hBase : AtomSep.instrSupportedBy reqCpu insn = true := by
    cases h : AtomSep.instrSupportedBy reqCpu insn
    · exact absurd h hF
    · rfl
  have hSpNone : ∀ (i : Instr), (∀ lb, checkArm64AtomSpFlagsStep cc lb i st remOps = none) →
      (localBaseOff?.bind fun lb => checkArm64AtomSpFlagsStep cc lb i st remOps) = none := by
    intro i hi; cases localBaseOff? with | none => rfl | some lb => exact hi lb
  have hBindNone : (localBaseOff?.bind (fun (_ : Int) => (none : Option (Arm64StepState × List Op)))) = none := by
    cases localBaseOff? <;> rfl
  have hDirect :
      checkArm64PrologueStpSpill cc insn st = none →
      checkArm64PrologueStrSpill cc insn st = none →
      checkArm64EpilogueLdpReload cc insn st = none →
      checkArm64EpilogueLdrReload cc insn st = none →
      checkArm64AtomSvc cc insn st remOps = none →
      insnPcIrrel insn = true →
      (∀ pref, checkArm64MemExtInsn cc localBaseOff? insn st pref = none) →
      findArm64StxrInsnSplit cc insn st remOps = none →
      checkArm64AtomMovkUndef cc insn st remOps = none →
      (∀ lb, checkArm64AtomSpFlagsStep cc lb insn st remOps = none) →
      (match findArm64InsnSplitFast .erased cc 0#64 insn st remOps with
       | some (st', _, ops2) => some (st', freeSlots, ops2)
       | none => none) =
      checkArm64AtomNoRelocStep cc localBaseOff? insn st freeSlots remOps reqCpu := by
    intro h1 h2 h3 h4 h5 h6 h7 _h8 h9 h10
    simp only [checkArm64AtomNoRelocStep, hBase, Bool.not_true, Bool.false_eq_true,
      h1, h2, h3, h4, h5, h6, ↓reduceIte,
      findArm64InsnSplitFast_eq, findArm64MemExtInsnSplit_none_of' _ _ _ _ _ h7, h9,
      hSpNone insn h10]
    cases findArm64InsnSplitFast .erased cc 0#64 insn st remOps <;> rfl
  have hDirectMemExt :
      checkArm64PrologueStpSpill cc insn st = none →
      checkArm64PrologueStrSpill cc insn st = none →
      checkArm64EpilogueLdpReload cc insn st = none →
      checkArm64EpilogueLdrReload cc insn st = none →
      checkArm64AtomSvc cc insn st remOps = none →
      insnPcIrrel insn = true →
      findArm64StxrInsnSplit cc insn st remOps = none →
      checkArm64AtomMovkUndef cc insn st remOps = none →
      (∀ lb, checkArm64AtomSpFlagsStep cc lb insn st remOps = none) →
      (match findArm64InsnSplitFast .erased cc 0#64 insn st remOps with
       | some (st', _, ops2) => some (st', freeSlots, ops2)
       | none =>
           match findArm64MemExtInsnSplit cc localBaseOff? insn st remOps with
           | some (st', _, ops2) => some (st', freeSlots, ops2)
           | none => none) =
      checkArm64AtomNoRelocStep cc localBaseOff? insn st freeSlots remOps reqCpu := by
    intro h1 h2 h3 h4 h5 h6 _h8 h9 h10
    simp only [checkArm64AtomNoRelocStep, hBase, Bool.not_true, Bool.false_eq_true,
      h1, h2, h3, h4, h5, h6, ↓reduceIte,
      findArm64InsnSplitFast_eq, h9, hSpNone insn h10]
    cases findArm64InsnSplitFast .erased cc 0#64 insn st remOps <;>
      (try cases findArm64MemExtInsnSplit cc localBaseOff? insn st remOps) <;> rfl
  cases insn with
  | adr _ _ _ => rfl
  | stp w rt1 rt2 addr =>
      cases w with
      | W64 =>
          have hSp := hSpNone (.stp .W64 rt1 rt2 addr) (fun _ => rfl)
          simp only [checkArm64AtomNoRelocStepFast, checkArm64AtomNoRelocStep,
            hBase, Bool.not_true, Bool.false_eq_true,
            checkArm64PrologueStrSpill, checkArm64EpilogueLdpReload, checkArm64EpilogueLdrReload,
            checkArm64AtomSvc, insnPcIrrel, ↓reduceIte, findArm64InsnSplitFast_eq,
            checkArm64AtomMovkUndef, hSp]
      | W32 =>
          exact hDirectMemExt rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl)
  | ldp w signed rt1 rt2 addr =>
      cases w with
      | W32 => exact hDirectMemExt rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl)
      | W64 =>
          cases signed with
          | false =>
              have hSp := hSpNone (.ldp .W64 false rt1 rt2 addr) (fun _ => rfl)
              simp only [checkArm64AtomNoRelocStepFast, checkArm64AtomNoRelocStep,
            hBase, Bool.not_true, Bool.false_eq_true,
                checkArm64PrologueStpSpill, checkArm64PrologueStrSpill, checkArm64EpilogueLdrReload,
                checkArm64AtomSvc, insnPcIrrel, ↓reduceIte, findArm64InsnSplitFast_eq,
                checkArm64AtomMovkUndef, hSp]
          | true =>
              exact hDirect rfl rfl rfl rfl rfl rfl
                (fun _ => by cases localBaseOff? with | none => rfl | some _ => simp only [checkArm64MemExtInsn, checkSpAllocaAddrInsn, checkSpAllocaMemInsn, ite_self])
                rfl rfl (fun _ => rfl)
  | str sz rt addr =>
      cases addr with
      | Offset rn imm | UnscaledOffset rn imm =>
          cases rn with
          | sp =>
              cases sz with
              | X64 =>
                  simp only [checkArm64AtomNoRelocStepFast, checkArm64AtomNoRelocStep,
            hBase, Bool.not_true, Bool.false_eq_true,
                    checkArm64PrologueStpSpill, checkArm64EpilogueLdpReload, checkArm64EpilogueLdrReload,
                    checkArm64AtomSvc, insnPcIrrel, ↓reduceIte, findArm64InsnSplitFast_eq,
                    checkArm64AtomMovkUndef, checkArm64AtomSpFlagsStep,
                    Bool.not_false, hBindNone]
              | _ => exact hDirectMemExt rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl)
          | gpr _ | xzr =>
              cases sz <;>
                exact hDirect rfl rfl rfl rfl rfl rfl
                  (fun _ => by cases localBaseOff? with | none => rfl | some _ => simp only [checkArm64MemExtInsn, checkSpAllocaAddrInsn, checkSpAllocaMemInsn, ite_self])
                  rfl rfl (fun _ => rfl)
      | PreIndex rn imm =>
          cases rn with
          | sp =>
              cases sz with
              | X64 =>
                  have hM := findArm64MemExtInsnSplit_none_of' cc localBaseOff?
                    (.str .X64 rt (.PreIndex .sp imm)) st remOps
                    (fun _ => by cases localBaseOff? with | none => rfl | some _ => simp only [checkArm64MemExtInsn, checkSpAllocaAddrInsn, checkSpAllocaMemInsn, ite_self])
                  have hSp := hSpNone (.str .X64 rt (.PreIndex .sp imm)) (fun _ => rfl)
                  simp only [checkArm64AtomNoRelocStepFast, checkArm64AtomNoRelocStep,
            hBase, Bool.not_true, Bool.false_eq_true,
                    checkArm64PrologueStpSpill, checkArm64EpilogueLdpReload, checkArm64EpilogueLdrReload,
                    checkArm64AtomSvc, insnPcIrrel, ↓reduceIte, findArm64InsnSplitFast_eq,
                    checkArm64AtomMovkUndef, hM, hSp]
              | _ =>
                  exact hDirect rfl rfl rfl rfl rfl rfl
                    (fun _ => by cases localBaseOff? with | none => rfl | some _ => simp only [checkArm64MemExtInsn, checkSpAllocaAddrInsn, checkSpAllocaMemInsn, ite_self])
                    rfl rfl (fun _ => rfl)
          | gpr _ | xzr =>
              cases sz <;>
                exact hDirect rfl rfl rfl rfl rfl rfl
                  (fun _ => by cases localBaseOff? with | none => rfl | some _ => simp only [checkArm64MemExtInsn, checkSpAllocaAddrInsn, checkSpAllocaMemInsn, ite_self])
                  rfl rfl (fun _ => rfl)
      | PostIndex rn imm =>
          cases rn with
          | sp => cases sz <;> exact hDirectMemExt rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl)
          | gpr _ | xzr =>
              cases sz <;>
                exact hDirect rfl rfl rfl rfl rfl rfl
                  (fun _ => by cases localBaseOff? with | none => rfl | some _ => simp only [checkArm64MemExtInsn, checkSpAllocaAddrInsn, checkSpAllocaMemInsn, ite_self])
                  rfl rfl (fun _ => rfl)
      | RegOffset _ _ _ _ =>
          cases sz <;>
            exact hDirect rfl rfl rfl rfl rfl rfl
              (fun _ => by cases localBaseOff? with | none => rfl | some _ => simp only [checkArm64MemExtInsn, checkSpAllocaAddrInsn, checkSpAllocaMemInsn, ite_self])
              rfl rfl (fun _ => rfl)
  | ldr w sz signed rt addr =>
      cases addr with
      | Offset rn imm | UnscaledOffset rn imm =>
          cases rn with
          | sp =>
              cases w with
              | W64 =>
                  cases sz with
                  | X64 =>
                      cases signed with
                      | false =>
                          simp only [checkArm64AtomNoRelocStepFast, checkArm64AtomNoRelocStep,
            hBase, Bool.not_true, Bool.false_eq_true,
                            checkArm64PrologueStpSpill, checkArm64PrologueStrSpill,
                            checkArm64EpilogueLdpReload, checkArm64AtomSvc, insnPcIrrel, ↓reduceIte,
                            findArm64InsnSplitFast_eq, checkArm64AtomMovkUndef,
                            checkArm64AtomSpFlagsStep, Bool.not_false, hBindNone]
                      | true => exact hDirectMemExt rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl)
                  | _ => exact hDirectMemExt rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl)
              | W32 => exact hDirectMemExt rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl)
          | gpr _ | xzr =>
              cases w <;> cases sz <;> cases signed <;>
                exact hDirect rfl rfl rfl rfl rfl rfl
                  (fun _ => by cases localBaseOff? with | none => rfl | some _ => simp only [checkArm64MemExtInsn, checkSpAllocaAddrInsn, checkSpAllocaMemInsn, ite_self])
                  rfl rfl (fun _ => rfl)
      | PostIndex rn imm =>
          cases rn with
          | sp =>
              cases w with
              | W64 =>
                  cases sz with
                  | X64 =>
                      cases signed with
                      | false =>
                          have hM := findArm64MemExtInsnSplit_none_of' cc localBaseOff?
                            (.ldr .W64 .X64 false rt (.PostIndex .sp imm)) st remOps
                            (fun _ => by cases localBaseOff? with | none => rfl | some _ => simp only [checkArm64MemExtInsn, checkSpAllocaAddrInsn, checkSpAllocaMemInsn, ite_self])
                          have hSp := hSpNone (.ldr .W64 .X64 false rt (.PostIndex .sp imm)) (fun _ => rfl)
                          simp only [checkArm64AtomNoRelocStepFast, checkArm64AtomNoRelocStep,
            hBase, Bool.not_true, Bool.false_eq_true,
                            checkArm64PrologueStpSpill, checkArm64PrologueStrSpill,
                            checkArm64EpilogueLdpReload, checkArm64AtomSvc, insnPcIrrel, ↓reduceIte,
                            findArm64InsnSplitFast_eq, checkArm64AtomMovkUndef, hM, hSp]
                      | true =>
                          exact hDirect rfl rfl rfl rfl rfl rfl
                            (fun _ => by cases localBaseOff? with | none => rfl | some _ => simp only [checkArm64MemExtInsn, checkSpAllocaAddrInsn, checkSpAllocaMemInsn, ite_self])
                            rfl rfl (fun _ => rfl)
                  | _ =>
                      exact hDirect rfl rfl rfl rfl rfl rfl
                        (fun _ => by cases localBaseOff? with | none => rfl | some _ => simp only [checkArm64MemExtInsn, checkSpAllocaAddrInsn, checkSpAllocaMemInsn, ite_self])
                        rfl rfl (fun _ => rfl)
              | W32 =>
                  exact hDirect rfl rfl rfl rfl rfl rfl
                    (fun _ => by cases localBaseOff? with | none => rfl | some _ => simp only [checkArm64MemExtInsn, checkSpAllocaAddrInsn, checkSpAllocaMemInsn, ite_self])
                    rfl rfl (fun _ => rfl)
          | gpr _ | xzr =>
              cases w <;> cases sz <;> cases signed <;>
                exact hDirect rfl rfl rfl rfl rfl rfl
                  (fun _ => by cases localBaseOff? with | none => rfl | some _ => simp only [checkArm64MemExtInsn, checkSpAllocaAddrInsn, checkSpAllocaMemInsn, ite_self])
                  rfl rfl (fun _ => rfl)
      | PreIndex _ _ | RegOffset _ _ _ _ =>
          cases w <;> cases sz <;> cases signed <;>
            exact hDirect rfl rfl rfl rfl rfl rfl
              (fun _ => by cases localBaseOff? with | none => rfl | some _ => simp only [checkArm64MemExtInsn, checkSpAllocaAddrInsn, checkSpAllocaMemInsn, ite_self])
              rfl rfl (fun _ => rfl)
  | system isBrk imm16 =>
      have hM := findArm64MemExtInsnSplit_none_of' cc localBaseOff?
        (.system isBrk imm16) st remOps
        (fun _ => by cases localBaseOff? with | none => rfl | some _ => simp only [checkArm64MemExtInsn, checkSpAllocaAddrInsn, checkSpAllocaMemInsn, ite_self])
      have hSp := hSpNone (.system isBrk imm16) (fun _ => rfl)
      simp only [checkArm64AtomNoRelocStepFast, checkArm64AtomNoRelocStep,
            hBase, Bool.not_true, Bool.false_eq_true,
        checkArm64PrologueStpSpill, checkArm64PrologueStrSpill, checkArm64EpilogueLdpReload,
        checkArm64EpilogueLdrReload, insnPcIrrel, ↓reduceIte, findArm64InsnSplitFast_eq,
        checkArm64AtomMovkUndef, hM, hSp]
  | addSubImm w op rd rn imm12 shift12 =>
      cases w with
      | W32 =>
          exact hDirect rfl rfl rfl rfl rfl rfl
            (fun _ => by cases localBaseOff? <;> simp [checkArm64MemExtInsn, checkSpAllocaAddrInsn, checkSpAllocaMemInsn])
            rfl rfl (fun _ => rfl)
      | W64 =>
          cases rn with
          | sp =>
              simp only [checkArm64AtomNoRelocStepFast, checkArm64AtomNoRelocStep,
            hBase, Bool.not_true, Bool.false_eq_true,
                checkArm64PrologueStpSpill, checkArm64PrologueStrSpill, checkArm64EpilogueLdpReload,
                checkArm64EpilogueLdrReload, checkArm64AtomSvc, insnPcIrrel, ↓reduceIte,
                findArm64InsnSplitFast_eq, checkArm64AtomMovkUndef]
          | gpr _ | xzr =>
              exact hDirect rfl rfl rfl rfl rfl rfl
                (fun _ => by cases localBaseOff? <;> simp [checkArm64MemExtInsn, checkSpAllocaAddrInsn, checkSpAllocaMemInsn])
                rfl rfl (fun _ => by cases op <;> rfl)
  | addSubExt w op rd rn rm ext amt =>
      cases w with
      | W32 =>
          exact hDirect rfl rfl rfl rfl rfl rfl
            (fun _ => by cases localBaseOff? with | none => rfl | some _ => simp only [checkArm64MemExtInsn, checkSpAllocaAddrInsn, checkSpAllocaMemInsn, ite_self])
            rfl rfl (fun _ => rfl)
      | W64 =>
          cases rn with
          | sp =>
              have hM := findArm64MemExtInsnSplit_none_of' cc localBaseOff?
                (.addSubExt .W64 op rd .sp rm ext amt) st remOps
                (fun _ => by cases localBaseOff? with | none => rfl | some _ => simp only [checkArm64MemExtInsn, checkSpAllocaAddrInsn, checkSpAllocaMemInsn, ite_self])
              simp only [checkArm64AtomNoRelocStepFast, checkArm64AtomNoRelocStep,
            hBase, Bool.not_true, Bool.false_eq_true,
                checkArm64PrologueStpSpill, checkArm64PrologueStrSpill, checkArm64EpilogueLdpReload,
                checkArm64EpilogueLdrReload, checkArm64AtomSvc, insnPcIrrel, ↓reduceIte,
                findArm64InsnSplitFast_eq, checkArm64AtomMovkUndef, hM]
          | gpr _ | xzr =>
              exact hDirect rfl rfl rfl rfl rfl rfl
                (fun _ => by cases localBaseOff? with | none => rfl | some _ => simp only [checkArm64MemExtInsn, checkSpAllocaAddrInsn, checkSpAllocaMemInsn, ite_self])
                rfl rfl (fun _ => by cases op <;> rfl)
  | ldrSimd _ _ addr | strSimd _ _ addr | ldpSimd _ _ _ addr | stpSimd _ _ _ addr =>
      cases addr with
      | Offset rn _ | UnscaledOffset rn _ =>
          cases rn with
          | sp => exact hDirectMemExt rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl)
          | gpr _ | xzr =>
              exact hDirect rfl rfl rfl rfl rfl rfl
                (fun _ => by cases localBaseOff? with | none => rfl | some _ => simp only [checkArm64MemExtInsn, checkSpAllocaAddrInsn, checkSpAllocaMemInsn, ite_self])
                rfl rfl (fun _ => rfl)
      | PreIndex _ _ | PostIndex _ _ | RegOffset _ _ _ _ =>
          exact hDirect rfl rfl rfl rfl rfl rfl
            (fun _ => by cases localBaseOff? with | none => rfl | some _ => simp only [checkArm64MemExtInsn, checkSpAllocaAddrInsn, checkSpAllocaMemInsn, ite_self])
            rfl rfl (fun _ => rfl)
  | stxr sz rel rs rn rt =>
      have hM := findArm64MemExtInsnSplit_none_of' cc localBaseOff?
        (.stxr sz rel rs rn rt) st remOps
        (fun _ => by cases localBaseOff? with | none => rfl | some _ => simp only [checkArm64MemExtInsn, checkSpAllocaAddrInsn, checkSpAllocaMemInsn, ite_self])
      have hSp := hSpNone (.stxr sz rel rs rn rt) (fun _ => rfl)
      simp only [checkArm64AtomNoRelocStepFast, checkArm64AtomNoRelocStep,
            hBase, Bool.not_true, Bool.false_eq_true,
        checkArm64PrologueStpSpill, checkArm64PrologueStrSpill, checkArm64EpilogueLdpReload,
        checkArm64EpilogueLdrReload, checkArm64AtomSvc, insnPcIrrel, ↓reduceIte,
        findArm64InsnSplitFast_eq, checkArm64AtomMovkUndef, hM, hSp]
  | moveWide w op rd imm16 hw =>
      cases op with
      | MOVK =>
          have hM := findArm64MemExtInsnSplit_none_of' cc localBaseOff?
            (.moveWide w .MOVK rd imm16 hw) st remOps
            (fun _ => by cases localBaseOff? with | none => rfl | some _ => simp only [checkArm64MemExtInsn, checkSpAllocaAddrInsn, checkSpAllocaMemInsn, ite_self])
          have hSp := hSpNone (.moveWide w .MOVK rd imm16 hw) (fun _ => rfl)
          simp only [checkArm64AtomNoRelocStepFast, checkArm64AtomNoRelocStep,
            hBase, Bool.not_true, Bool.false_eq_true,
            checkArm64PrologueStpSpill, checkArm64PrologueStrSpill, checkArm64EpilogueLdpReload,
            checkArm64EpilogueLdrReload, checkArm64AtomSvc, insnPcIrrel, ↓reduceIte,
            findArm64InsnSplitFast_eq, checkArm64AtomMovkUndef, hM, hSp]
          split
          · rfl
          · split
            · split
              · split <;> rfl
              · rfl
            · rfl
      | _ =>
          exact hDirect rfl rfl rfl rfl rfl rfl
            (fun _ => by cases localBaseOff? with | none => rfl | some _ => simp only [checkArm64MemExtInsn, checkSpAllocaAddrInsn, checkSpAllocaMemInsn, ite_self])
            rfl rfl (fun _ => rfl)
  | _ =>
      dsimp only [checkArm64AtomNoRelocStepFast]
      simp only [hBase, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact hDirect rfl rfl rfl rfl rfl rfl
        (fun _ => by cases localBaseOff? with | none => rfl | some _ => simp only [checkArm64MemExtInsn, checkSpAllocaAddrInsn, checkSpAllocaMemInsn, ite_self])
        rfl rfl (fun _ => rfl)

public section

theorem checkArm64AtomBadInsn_false (w : BitVec 32) (insn : Instr) :
    checkArm64AtomBadInsn false w insn =
      ((insn == .system false 0#16) && (w != AtomSep.svc0InstrWord)) := by
  by_cases h : insn = .system false 0#16
  · subst h; simp [checkArm64AtomBadInsn]
  · have hNe : (insn == .system false 0#16) = false := beq_false_of_ne h
    rw [hNe, Bool.false_and]
    cases insn with
    | system isBrk imm16 =>
        cases isBrk
        · have hImm : imm16 ≠ 0#16 := fun heq => h (heq ▸ rfl)
          simp [checkArm64AtomBadInsn, beq_false_of_ne hImm]
        · rfl
    | sysReg _ _ _ => simp [checkArm64AtomBadInsn]
    | _ => rfl

theorem checkArm64AtomBadInsn_mono {w : BitVec 32} {insn : Instr}
    (h : checkArm64AtomBadInsn true w insn = false) :
    checkArm64AtomBadInsn false w insn = false := by
  cases insn with
  | system isBrk imm16 =>
      simp only [checkArm64AtomBadInsn] at h ⊢
      split at h <;> simp_all
  | sysReg _ _ _ => simp [checkArm64AtomBadInsn]
  | _ => rfl

theorem insnUsesTpidr_false_of_badInsn_true {w : BitVec 32} {insn : Instr}
    (h : checkArm64AtomBadInsn true w insn = false) : insnUsesTpidr insn = false := by
  cases insn with
  | system isBrk imm16 =>
      cases isBrk
      · by_cases hi : imm16 = 0#16
        · subst hi; simp [checkArm64AtomBadInsn] at h
        · unfold insnUsesTpidr; split <;> simp_all
      · rfl
  | sysReg isRead sysreg rt =>
      cases isRead
      · rfl
      · by_cases hs : sysreg = 0x5e82#15
        · subst hs; simp [checkArm64AtomBadInsn] at h
        · unfold insnUsesTpidr; split <;> simp_all
  | _ => rfl

@[expose] def checkArm64AtomNonRelocStepSlowRef
    (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (localBaseOff : Option Int) (anyBlkD64 : Bool)
    (n curOff : Nat) (w : BitVec 32) (insn : Instr) (st : Arm64StepState) (freeSlots : List Int)
    (d64Spills : List (Arm64Loc × Int)) (remOps : List Op) : NonRelocStepRes :=
  if (insn == .system false 0#16) && (w != AtomSep.svc0InstrWord) then .fail
  else
    match checkArm64AtomSelfCallOpt atom ccTable cc hints curOff insn st remOps with
    | some (st', opsRest) => .step1 st' freeSlots d64Spills opsRest
    | none =>
        match checkArm64AtomBlrOrSelfAdr atom ccTable cc hints curOff insn st remOps with
        | some (st', opsRest) => .step1 st' freeSlots d64Spills opsRest
        | none =>
            match checkArm64AtomStackProbeSlow atom cc localBaseOff curOff insn st remOps with
            | some (st', opsRest) => .probe5 (atom.bytes.drop (curOff + 20)) st' opsRest
            | none =>
                match checkArm64AtomD64Step cc anyBlkD64 insn st freeSlots d64Spills with
                | some (st', fs', d64') => .step1 st' fs' d64' remOps
                | none =>
                    match checkArm64AtomGoMultiInsn atom cc curOff n insn st freeSlots with
                    | some (extra, st', fs') =>
                        .goMulti extra (atom.bytes.drop (curOff + 4 * (extra + 1))) st' fs'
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
                                    | none => .fail

theorem checkArm64AtomNonRelocStepFast_eq_slow
    (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (localBaseOff : Option Int) (anyBlkD64 : Bool)
    (n curOff : Nat) (w : BitVec 32) (remRest : List (BitVec 8))
    (insn : Instr) (st : Arm64StepState) (freeSlots : List Int)
    (d64Spills : List (Arm64Loc × Int)) (remOps : List Op)
    (hRemRest : remRest = atom.bytes.drop (curOff + 4))
    (hAl : curOff % 4 = 0) :
    checkArm64AtomNonRelocStepFast atom ccTable cc hints localBaseOff anyBlkD64
      false n curOff w remRest insn st freeSlots d64Spills remOps =
    checkArm64AtomNonRelocStepSlowRef atom ccTable cc hints localBaseOff anyBlkD64
      n curOff w insn st freeSlots d64Spills remOps := by
  have hNoReloc := checkArm64AtomNoRelocStepFast_eq cc localBaseOff insn st freeSlots remOps hints.reqCpu
  have hCommon :
      ((insn == .system false 0#16) && (w != AtomSep.svc0InstrWord)) = false →
      checkArm64AtomSelfCallOpt atom ccTable cc hints curOff insn st remOps = none →
      (∀ op, checkArm64AtomBlr ccTable cc hints curOff insn st op = none) →
      (∀ op, checkArm64AtomSelfAdr atom cc hints curOff insn st op = none) →
      checkArm64AtomStackProbeSlow atom cc localBaseOff curOff insn st remOps = none →
      checkArm64AtomD64Prologue insn st freeSlots d64Spills = none →
      checkArm64AtomD64Epilogue cc insn st freeSlots d64Spills = none →
      checkArm64AtomStpD64Spill insn st freeSlots = none →
      checkArm64AtomLdpD64Reload insn st freeSlots = none →
      checkArm64AtomGoMultiInsn atom cc curOff n insn st freeSlots = none →
      checkArm64AtomMixedStep cc localBaseOff insn st freeSlots remOps = none →
      checkArm64FramePtrSetup cc insn st [] = none →
      checkArm64AtomGoFramePtrSetup cc insn st = none →
      (match checkArm64AtomNoRelocStepFast cc localBaseOff insn st freeSlots remOps hints.reqCpu with
       | some (st', fs', opsRest) => .step1 st' fs' d64Spills opsRest
       | none => .fail) =
      checkArm64AtomNonRelocStepSlowRef atom ccTable cc hints localBaseOff anyBlkD64
        n curOff w insn st freeSlots d64Spills remOps := by
    intro hBad hSelf hBlr hAdr hProbe hD64P hD64E hStpD hLdpD hGoM hMix hFp hGoFp
    have hBlrAdr :
        checkArm64AtomBlrOrSelfAdr atom ccTable cc hints curOff insn st remOps = none := by
      cases remOps with
      | nil => rfl
      | cons op _ => simp [checkArm64AtomBlrOrSelfAdr, hBlr op, hAdr op]
    simp only [checkArm64AtomNonRelocStepSlowRef, checkArm64AtomD64Step, hBad, Bool.false_eq_true, ↓reduceIte,
      hSelf, hBlrAdr, hProbe, hD64P, hD64E, hStpD, hLdpD, hGoM, hNoReloc, hMix, hFp, hGoFp, ite_self]
  have hDirectCommon :
      ((insn == .system false 0#16) && (w != AtomSep.svc0InstrWord)) = false →
      checkArm64AtomSelfCallOpt atom ccTable cc hints curOff insn st remOps = none →
      (∀ op, checkArm64AtomBlr ccTable cc hints curOff insn st op = none) →
      (∀ op, checkArm64AtomSelfAdr atom cc hints curOff insn st op = none) →
      checkArm64AtomStackProbeSlow atom cc localBaseOff curOff insn st remOps = none →
      checkArm64AtomD64Prologue insn st freeSlots d64Spills = none →
      checkArm64AtomD64Epilogue cc insn st freeSlots d64Spills = none →
      checkArm64AtomStpD64Spill insn st freeSlots = none →
      checkArm64AtomLdpD64Reload insn st freeSlots = none →
      checkArm64AtomGoMultiInsn atom cc curOff n insn st freeSlots = none →
      checkArm64AtomMixedStep cc localBaseOff insn st freeSlots remOps = none →
      checkArm64FramePtrSetup cc insn st [] = none →
      checkArm64AtomGoFramePtrSetup cc insn st = none →
      checkArm64AtomNoRelocStepFast cc localBaseOff insn st freeSlots remOps hints.reqCpu =
        (match findArm64InsnSplitFast .erased cc 0#64 insn st remOps with
         | some (st', _, ops2) => some (st', freeSlots, ops2)
         | none => none) →
      (match findArm64InsnSplitFast .erased cc 0#64 insn st remOps with
       | some (st', _, opsRest) => .step1 st' freeSlots d64Spills opsRest
       | none => .fail) =
      checkArm64AtomNonRelocStepSlowRef atom ccTable cc hints localBaseOff anyBlkD64
        n curOff w insn st freeSlots d64Spills remOps := by
    intro h1 h2 h3 h4 h5 h6 h7 h8 h9 hGoM h10 h11 hGoFp hNR
    rw [← hCommon h1 h2 h3 h4 h5 h6 h7 h8 h9 hGoM h10 h11 hGoFp, hNR]
    cases findArm64InsnSplitFast .erased cc 0#64 insn st remOps <;> rfl
  have hMixNone : ∀ (i : Instr),
      (∀ rt1 rt2 addr, i ≠ .stp .W64 rt1 rt2 addr) →
      (∀ rt1 rt2 addr, i ≠ .ldp .W64 false rt1 rt2 addr) →
      checkArm64AtomMixedStep cc localBaseOff i st freeSlots remOps = none := by
    intro i hStp hLdp
    cases localBaseOff with
    | none => rfl
    | some lb =>
        have h1 : checkArm64MixedStpSpill cc lb i st remOps = none := by
          unfold checkArm64MixedStpSpill
          split
          · rfl
          · cases i with
            | stp w rt1 rt2 addr =>
                cases w with
                | W64 => exact False.elim (hStp rt1 rt2 addr rfl)
                | W32 => rfl
            | _ => rfl
        have h2 : checkArm64MixedLdpReload cc lb i st remOps = none := by
          unfold checkArm64MixedLdpReload
          split
          · rfl
          · cases i with
            | ldp w s rt1 rt2 addr =>
                cases w with
                | W64 =>
                    cases s with
                    | false => exact False.elim (hLdp rt1 rt2 addr rfl)
                    | true => rfl
                | W32 => rfl
            | _ => rfl
        simp [checkArm64AtomMixedStep, h1, h2]
  have hNotSys : ∀ (i : Instr), (∀ b imm, i ≠ .system b imm) →
      ((i == .system false 0#16) && (w != AtomSep.svc0InstrWord)) = false := by
    intro i hi
    have hNe : i ≠ .system false 0#16 := hi false 0#16
    simp [beq_false_of_ne hNe]
  cases insn with
  | system isBrk imm16 =>
      have hBadEq := checkArm64AtomBadInsn_false w (.system isBrk imm16)
      have hBadSimp :
          (!isBrk && imm16 == 0#16 && (false || (w != AtomSep.svc0InstrWord))) =
            ((Instr.system isBrk imm16 == .system false 0#16) && (w != AtomSep.svc0InstrWord)) := by
        rw [← hBadEq]
        cases isBrk <;> by_cases hi : imm16 = 0#16 <;> simp [checkArm64AtomBadInsn, hi]
      dsimp only [checkArm64AtomNonRelocStepFast]
      rw [hBadSimp]
      split
      · rename_i hT
        simp [checkArm64AtomNonRelocStepSlowRef, hT]
      · rename_i hF
        exact hCommon (Bool.eq_false_iff.mpr hF) rfl (fun _ => rfl) (fun _ => rfl) rfl rfl rfl rfl rfl rfl
          (hMixNone _ (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)) rfl rfl
  | sysReg isRead sysreg rt =>
      dsimp only [checkArm64AtomNonRelocStepFast]
      by_cases hBase : AtomSep.instrSupportedBy hints.reqCpu (.sysReg isRead sysreg rt) = true
      · simp only [Bool.false_and, Bool.false_or, hBase, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact hDirectCommon (hNotSys _ (fun _ _ h => by cases h)) rfl (fun _ => rfl) (fun _ => rfl)
          rfl rfl rfl rfl rfl rfl (hMixNone _ (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)) rfl rfl
          (by dsimp only [checkArm64AtomNoRelocStepFast]; simp only [hBase, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rfl)
      · have hF : AtomSep.instrSupportedBy hints.reqCpu (.sysReg isRead sysreg rt) = false := Bool.eq_false_iff.mpr hBase
        simp only [Bool.false_and, Bool.false_or, hF, Bool.not_false, ↓reduceIte]
        rw [← hCommon (hNotSys _ (fun _ _ h => by cases h)) rfl (fun _ => rfl) (fun _ => rfl)
          rfl rfl rfl rfl rfl rfl (hMixNone _ (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)) rfl rfl]
        simp only [checkArm64AtomNoRelocStepFast, hF, Bool.not_false, ↓reduceIte]
  | bl disp =>
      have hBad := hNotSys (.bl disp) (fun _ _ h => by cases h)
      have hMix := hMixNone (.bl disp) (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
      simp only [checkArm64AtomNonRelocStepFast, checkArm64AtomNonRelocStepSlowRef, checkArm64AtomD64Step, hBad,
        Bool.false_eq_true, ↓reduceIte, checkArm64AtomSelfCallOpt, checkArm64AtomStackProbeSlow,
        checkArm64AtomD64Prologue, checkArm64PrologueStpSimdD64Spill, checkArm64PrologueStrSimdD64Spill,
        checkArm64AtomD64Epilogue, checkArm64EpilogueLdpSimdD64Reload, checkArm64EpilogueLdrSimdD64Reload,
        checkArm64AtomStpD64Spill, checkArm64AtomLdpD64Reload, checkArm64AtomGoMultiInsn,
        hMix, checkArm64FramePtrSetup, checkArm64AtomGoFramePtrSetup,
        ← hNoReloc, checkArm64AtomNoRelocStepFast, ite_self]
      cases remOps with
      | nil => cases findArm64InsnSplitFast .erased cc 0#64 (.bl disp) st [] <;> rfl
      | cons op opsRest =>
          simp only [checkArm64AtomBlrOrSelfAdr, checkArm64AtomBlr, checkArm64AtomSelfAdr, Option.map_none]
          cases checkArm64AtomSelfCall atom ccTable cc hints curOff disp st op with
          | some _ => rfl
          | none => cases findArm64InsnSplitFast .erased cc 0#64 (.bl disp) st (op :: opsRest) <;> rfl
  | blr rn =>
      have hBad := hNotSys (.blr rn) (fun _ _ h => by cases h)
      have hMix := hMixNone (.blr rn) (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
      simp only [checkArm64AtomNonRelocStepFast, checkArm64AtomNonRelocStepSlowRef, checkArm64AtomD64Step, hBad,
        Bool.false_eq_true, ↓reduceIte, checkArm64AtomSelfCallOpt, checkArm64AtomStackProbeSlow,
        checkArm64AtomD64Prologue, checkArm64PrologueStpSimdD64Spill, checkArm64PrologueStrSimdD64Spill,
        checkArm64AtomD64Epilogue, checkArm64EpilogueLdpSimdD64Reload, checkArm64EpilogueLdrSimdD64Reload,
        checkArm64AtomStpD64Spill, checkArm64AtomLdpD64Reload, checkArm64AtomGoMultiInsn,
        hMix, checkArm64FramePtrSetup, checkArm64AtomGoFramePtrSetup,
        ← hNoReloc, checkArm64AtomNoRelocStepFast, ite_self]
      cases remOps with
      | nil => cases findArm64InsnSplitFast .erased cc 0#64 (.blr rn) st [] <;> rfl
      | cons op opsRest =>
          simp only [checkArm64AtomBlrOrSelfAdr, checkArm64AtomSelfAdr, Option.map_none]
          cases checkArm64AtomBlr ccTable cc hints curOff (.blr rn) st op with
          | some _ => rfl
          | none => cases findArm64InsnSplitFast .erased cc 0#64 (.blr rn) st (op :: opsRest) <;> rfl
  | adr page rd offset =>
      have hBad := hNotSys (.adr page rd offset) (fun _ _ h => by cases h)
      have hMix := hMixNone (.adr page rd offset) (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
      simp only [checkArm64AtomNonRelocStepFast, checkArm64AtomNonRelocStepSlowRef, checkArm64AtomD64Step, hBad,
        Bool.false_eq_true, ↓reduceIte, checkArm64AtomSelfCallOpt, checkArm64AtomStackProbeSlow,
        checkArm64AtomD64Prologue, checkArm64PrologueStpSimdD64Spill, checkArm64PrologueStrSimdD64Spill,
        checkArm64AtomD64Epilogue, checkArm64EpilogueLdpSimdD64Reload, checkArm64EpilogueLdrSimdD64Reload,
        checkArm64AtomStpD64Spill, checkArm64AtomLdpD64Reload, checkArm64AtomGoMultiInsn,
        hMix, checkArm64FramePtrSetup, checkArm64AtomGoFramePtrSetup,
        ← hNoReloc, checkArm64AtomNoRelocStepFast, ite_self]
      cases page with
      | true =>
          cases remOps with
          | nil => rfl
          | cons op opsRest => simp [checkArm64AtomBlrOrSelfAdr, checkArm64AtomBlr, checkArm64AtomSelfAdr]
      | false =>
          cases remOps with
          | nil => rfl
          | cons op opsRest =>
              simp only [checkArm64AtomBlrOrSelfAdr, checkArm64AtomBlr, Bool.not_false, ↓reduceIte]
              cases checkArm64AtomSelfAdr atom cc hints curOff (.adr false rd offset) st op <;> rfl
  | addSubImm w op rd rn imm12 shift12 =>
      have hBad := hNotSys (.addSubImm w op rd rn imm12 shift12) (fun _ _ h => by cases h)
      have hMix := hMixNone (.addSubImm w op rd rn imm12 shift12) (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
      have hProbeEq := checkArm64AtomStackProbeFast_eq_slow atom cc localBaseOff curOff remRest
        (.addSubImm w op rd rn imm12 shift12) st remOps hRemRest
      have hGoMultiEq := checkArm64AtomGoMultiInsnFast_eq_slow atom cc curOff n remRest
        (.addSubImm w op rd rn imm12 shift12) st freeSlots hRemRest hAl
      cases w with
      | W32 =>
          exact hDirectCommon hBad rfl (fun _ => rfl) (fun _ => rfl) rfl rfl rfl rfl rfl rfl hMix rfl rfl rfl
      | W64 =>
          cases rn with
          | gpr _ | xzr =>
              exact hDirectCommon hBad rfl (fun _ => rfl) (fun _ => rfl)
                (by cases op <;> cases rd <;> cases shift12 <;> cases localBaseOff <;> rfl)
                rfl rfl rfl rfl
                (by unfold checkArm64AtomGoMultiInsn; cases op <;> cases rd <;> simp)
                hMix (by unfold checkArm64FramePtrSetup; split <;> first | rfl | (rename_i heq; cases heq))
                (by cases op <;> cases rd <;> simp [checkArm64AtomGoFramePtrSetup]) rfl
          | sp =>
              cases op with
              | SUB =>
                  cases rd with
                  | gpr r =>
                      have hBlrAdr :
                          checkArm64AtomBlrOrSelfAdr atom ccTable cc hints curOff (.addSubImm .W64 .SUB (.gpr r) .sp imm12 shift12) st remOps = none := by
                        cases remOps <;> rfl
                      have hGoMultiStep :
                          ((match (if r == 20#5 then
                              checkArm64AtomGoMultiInsnFast atom cc curOff n remRest
                                (.addSubImm .W64 .SUB (.gpr r) .sp imm12 shift12) st freeSlots
                            else none) with
                           | some (extra, st', fs', remAfter) => NonRelocStepRes.goMulti extra remAfter st' fs'
                           | none =>
                               match checkArm64AtomNoRelocStepFast cc localBaseOff
                                   (.addSubImm .W64 .SUB (.gpr r) .sp imm12 shift12) st freeSlots remOps hints.reqCpu with
                               | some (st', fs', opsRest) => NonRelocStepRes.step1 st' fs' d64Spills opsRest
                               | none =>
                                   match checkArm64AtomGoFramePtrSetup cc
                                       (.addSubImm .W64 .SUB (.gpr r) .sp imm12 shift12) st with
                                   | some st' => NonRelocStepRes.step1 st' freeSlots d64Spills remOps
                                   | none => NonRelocStepRes.fail) : NonRelocStepRes) =
                          (match checkArm64AtomGoMultiInsn atom cc curOff n
                              (.addSubImm .W64 .SUB (.gpr r) .sp imm12 shift12) st freeSlots with
                           | some (extra, st', fs') =>
                               NonRelocStepRes.goMulti extra (atom.bytes.drop (curOff + 4 * (extra + 1))) st' fs'
                           | none =>
                               match checkArm64AtomNoRelocStepFast cc localBaseOff
                                   (.addSubImm .W64 .SUB (.gpr r) .sp imm12 shift12) st freeSlots remOps hints.reqCpu with
                               | some (st', fs', opsRest) => NonRelocStepRes.step1 st' fs' d64Spills opsRest
                               | none =>
                                   match checkArm64AtomGoFramePtrSetup cc
                                       (.addSubImm .W64 .SUB (.gpr r) .sp imm12 shift12) st with
                                   | some st' => NonRelocStepRes.step1 st' freeSlots d64Spills remOps
                                   | none => NonRelocStepRes.fail) := by
                        by_cases hr : r = 20#5
                        · subst hr
                          simp only [beq_self_eq_true, ↓reduceIte]
                          cases hGMF : checkArm64AtomGoMultiInsnFast atom cc curOff n remRest
                              (.addSubImm .W64 .SUB (.gpr 20#5) .sp imm12 shift12) st freeSlots with
                          | some res =>
                              rcases res with ⟨extra, st', fs', remAfter⟩
                              simp only [hGMF] at hGoMultiEq
                              rcases hGoMultiEq with ⟨hGMS, hRemA, _⟩
                              simp [hGMS, hRemA]
                          | none =>
                              simp only [hGMF] at hGoMultiEq
                              simp only [hGoMultiEq]
                        · have hNe : (r == 20#5) = false := beq_false_of_ne hr
                          have hGMNone : checkArm64AtomGoMultiInsn atom cc curOff n
                              (.addSubImm .W64 .SUB (.gpr r) .sp imm12 shift12) st freeSlots = none := by
                            unfold checkArm64AtomGoMultiInsn
                            simp [hr]
                          simp [hNe, hGMNone]
                      cases shift12 with
                      | true =>
                          simp only [checkArm64AtomNonRelocStepFast, checkArm64AtomNonRelocStepSlowRef, checkArm64AtomD64Step,
                            hBad, Bool.false_eq_true, ↓reduceIte, checkArm64AtomSelfCallOpt, hBlrAdr,
                            checkArm64AtomD64Prologue, checkArm64PrologueStpSimdD64Spill, checkArm64PrologueStrSimdD64Spill,
                            checkArm64AtomD64Epilogue, checkArm64EpilogueLdpSimdD64Reload, checkArm64EpilogueLdrSimdD64Reload,
                            checkArm64AtomStpD64Spill, checkArm64AtomLdpD64Reload, hMix, checkArm64FramePtrSetup,
                            ← hNoReloc, ite_self]
                          cases hPF : checkArm64AtomStackProbeFast atom cc localBaseOff curOff remRest
                              (.addSubImm .W64 .SUB (.gpr r) .sp imm12 true) st remOps with
                          | some res =>
                              rcases res with ⟨remRest20, st', opsRest⟩
                              simp only [hPF] at hProbeEq
                              rcases hProbeEq with ⟨hPS, hRem20⟩
                              simp [hPS, hRem20]
                          | none =>
                              simp only [hPF] at hProbeEq
                              simp only [hProbeEq]
                              exact hGoMultiStep
                      | false =>
                          have hProbeNone : checkArm64AtomStackProbeSlow atom cc localBaseOff curOff
                              (.addSubImm .W64 .SUB (.gpr r) .sp imm12 false) st remOps = none := by
                            cases localBaseOff <;> rfl
                          simp only [checkArm64AtomNonRelocStepFast, checkArm64AtomNonRelocStepSlowRef, checkArm64AtomD64Step,
                            hBad, Bool.false_eq_true, ↓reduceIte, checkArm64AtomSelfCallOpt, hBlrAdr,
                            hProbeNone, checkArm64AtomD64Prologue, checkArm64PrologueStpSimdD64Spill,
                            checkArm64PrologueStrSimdD64Spill, checkArm64AtomD64Epilogue,
                            checkArm64EpilogueLdpSimdD64Reload, checkArm64EpilogueLdrSimdD64Reload,
                            checkArm64AtomStpD64Spill, checkArm64AtomLdpD64Reload, hMix,
                            checkArm64FramePtrSetup, ← hNoReloc, ite_self]
                          exact hGoMultiStep
                  | sp | xzr =>
                      exact hCommon hBad rfl (fun _ => rfl) (fun _ => rfl)
                        (by cases shift12 <;> cases localBaseOff <;> rfl) rfl rfl rfl rfl rfl hMix rfl rfl
              | ADD =>
                  cases rd with
                  | gpr r =>
                      have hBlrAdr :
                          checkArm64AtomBlrOrSelfAdr atom ccTable cc hints curOff (.addSubImm .W64 .ADD (.gpr r) .sp imm12 shift12) st remOps = none := by
                        cases remOps <;> rfl
                      have hProbeNone : checkArm64AtomStackProbeSlow atom cc localBaseOff curOff
                          (.addSubImm .W64 .ADD (.gpr r) .sp imm12 shift12) st remOps = none := by
                        cases shift12 <;> cases localBaseOff <;> rfl
                      simp only [checkArm64AtomNonRelocStepFast, checkArm64AtomNonRelocStepSlowRef, checkArm64AtomD64Step,
                        hBad, Bool.false_eq_true, ↓reduceIte, checkArm64AtomSelfCallOpt, hBlrAdr,
                        hProbeNone, checkArm64AtomD64Prologue, checkArm64PrologueStpSimdD64Spill,
                        checkArm64PrologueStrSimdD64Spill, checkArm64AtomD64Epilogue,
                        checkArm64EpilogueLdpSimdD64Reload, checkArm64EpilogueLdrSimdD64Reload,
                        checkArm64AtomStpD64Spill, checkArm64AtomLdpD64Reload, checkArm64AtomGoMultiInsn,
                        hMix, checkArm64AtomGoFramePtrSetup, ← hNoReloc, ite_self]
                      cases checkArm64FramePtrSetup cc (.addSubImm .W64 .ADD (.gpr r) .sp imm12 shift12) st [] <;>
                        (try cases checkArm64AtomNoRelocStepFast cc localBaseOff (.addSubImm .W64 .ADD (.gpr r) .sp imm12 shift12) st freeSlots remOps hints.reqCpu) <;> rfl
                  | sp | xzr =>
                      exact hCommon hBad rfl (fun _ => rfl) (fun _ => rfl)
                        (by cases shift12 <;> cases localBaseOff <;> rfl) rfl rfl rfl rfl rfl hMix rfl rfl
              | ADDS | SUBS =>
                  exact hCommon hBad rfl (fun _ => rfl) (fun _ => rfl)
                    (by cases rd <;> cases shift12 <;> cases localBaseOff <;> rfl) rfl rfl rfl rfl rfl hMix rfl rfl
  | addSubExt w op rd rn rm ext amt =>
      have hBad := hNotSys (.addSubExt w op rd rn rm ext amt) (fun _ _ h => by cases h)
      have hMix := hMixNone (.addSubExt w op rd rn rm ext amt) (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
      cases w with
      | W32 =>
          exact hDirectCommon hBad rfl (fun _ => rfl) (fun _ => rfl) rfl rfl rfl rfl rfl rfl hMix rfl rfl rfl
      | W64 =>
          cases rn with
          | sp =>
              exact hCommon hBad rfl (fun _ => rfl) (fun _ => rfl) rfl rfl rfl rfl rfl rfl hMix rfl rfl
          | gpr _ | xzr =>
              exact hDirectCommon hBad rfl (fun _ => rfl) (fun _ => rfl) rfl rfl rfl rfl rfl rfl hMix rfl rfl rfl
  | stpSimd sz vt1 vt2 addr =>
      have hBad := hNotSys (.stpSimd sz vt1 vt2 addr) (fun _ _ h => by cases h)
      have hMix := hMixNone (.stpSimd sz vt1 vt2 addr) (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
      cases sz with
      | D64 =>
          have hBlrAdr :
              checkArm64AtomBlrOrSelfAdr atom ccTable cc hints curOff (.stpSimd .D64 vt1 vt2 addr) st remOps = none := by cases remOps <;> rfl
          simp only [checkArm64AtomNonRelocStepFast, checkArm64AtomNonRelocStepSlowRef, checkArm64AtomD64Step,
            hBad, Bool.false_eq_true, ↓reduceIte, checkArm64AtomSelfCallOpt, hBlrAdr,
            checkArm64AtomStackProbeSlow, checkArm64AtomD64Epilogue,
            checkArm64EpilogueLdpSimdD64Reload, checkArm64EpilogueLdrSimdD64Reload,
            checkArm64AtomLdpD64Reload, checkArm64AtomGoMultiInsn,
            hMix, checkArm64FramePtrSetup, checkArm64AtomGoFramePtrSetup, ← hNoReloc]
          by_cases hTrack : (!d64Spills.isEmpty || anyBlkD64) = true
          · simp only [hTrack, ↓reduceIte]
            cases checkArm64AtomD64Prologue (.stpSimd .D64 vt1 vt2 addr) st freeSlots d64Spills <;> rfl
          · simp only [hTrack]
            cases checkArm64AtomStpD64Spill (.stpSimd .D64 vt1 vt2 addr) st freeSlots with
            | some _ => rfl
            | none => cases checkArm64AtomD64Prologue (.stpSimd .D64 vt1 vt2 addr) st freeSlots d64Spills <;> rfl
      | _ =>
          cases addr with
          | Offset rn _ | UnscaledOffset rn _ =>
              cases rn with
              | sp => exact hCommon hBad rfl (fun _ => rfl) (fun _ => rfl) rfl rfl rfl rfl rfl rfl hMix rfl rfl
              | gpr _ | xzr => exact hDirectCommon hBad rfl (fun _ => rfl) (fun _ => rfl) rfl rfl rfl rfl rfl rfl hMix rfl rfl rfl
          | PreIndex _ _ | PostIndex _ _ | RegOffset _ _ _ _ =>
              exact hDirectCommon hBad rfl (fun _ => rfl) (fun _ => rfl) rfl rfl rfl rfl rfl rfl hMix rfl rfl rfl
  | ldpSimd sz vt1 vt2 addr =>
      have hBad := hNotSys (.ldpSimd sz vt1 vt2 addr) (fun _ _ h => by cases h)
      have hMix := hMixNone (.ldpSimd sz vt1 vt2 addr) (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
      cases sz with
      | D64 =>
          have hBlrAdr :
              checkArm64AtomBlrOrSelfAdr atom ccTable cc hints curOff (.ldpSimd .D64 vt1 vt2 addr) st remOps = none := by cases remOps <;> rfl
          simp only [checkArm64AtomNonRelocStepFast, checkArm64AtomNonRelocStepSlowRef, checkArm64AtomD64Step,
            hBad, Bool.false_eq_true, ↓reduceIte, checkArm64AtomSelfCallOpt, hBlrAdr,
            checkArm64AtomStackProbeSlow, checkArm64AtomD64Prologue,
            checkArm64PrologueStpSimdD64Spill, checkArm64PrologueStrSimdD64Spill,
            checkArm64AtomStpD64Spill, checkArm64AtomGoMultiInsn,
            hMix, checkArm64FramePtrSetup, checkArm64AtomGoFramePtrSetup, ← hNoReloc]
          by_cases hTrack : (!d64Spills.isEmpty || anyBlkD64) = true <;> simp only [hTrack, ↓reduceIte]
          · cases checkArm64AtomD64Epilogue cc (.ldpSimd .D64 vt1 vt2 addr) st freeSlots d64Spills <;>
              (try cases checkArm64AtomNoRelocStepFast cc localBaseOff (.ldpSimd .D64 vt1 vt2 addr) st freeSlots remOps hints.reqCpu) <;> rfl
          · cases checkArm64AtomLdpD64Reload (.ldpSimd .D64 vt1 vt2 addr) st freeSlots with
            | some _ => rfl
            | none =>
                cases checkArm64AtomD64Epilogue cc (.ldpSimd .D64 vt1 vt2 addr) st freeSlots d64Spills <;>
                  (try cases checkArm64AtomNoRelocStepFast cc localBaseOff (.ldpSimd .D64 vt1 vt2 addr) st freeSlots remOps hints.reqCpu) <;> rfl
      | _ =>
          cases addr with
          | Offset rn _ | UnscaledOffset rn _ =>
              cases rn with
              | sp => exact hCommon hBad rfl (fun _ => rfl) (fun _ => rfl) rfl rfl rfl rfl rfl rfl hMix rfl rfl
              | gpr _ | xzr => exact hDirectCommon hBad rfl (fun _ => rfl) (fun _ => rfl) rfl rfl rfl rfl rfl rfl hMix rfl rfl rfl
          | PreIndex _ _ | PostIndex _ _ | RegOffset _ _ _ _ =>
              exact hDirectCommon hBad rfl (fun _ => rfl) (fun _ => rfl) rfl rfl rfl rfl rfl rfl hMix rfl rfl rfl
  | strSimd sz vt addr =>
      have hBad := hNotSys (.strSimd sz vt addr) (fun _ _ h => by cases h)
      have hMix := hMixNone (.strSimd sz vt addr) (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
      cases sz with
      | D64 =>
          have hBlrAdr :
              checkArm64AtomBlrOrSelfAdr atom ccTable cc hints curOff (.strSimd .D64 vt addr) st remOps = none := by cases remOps <;> rfl
          simp only [checkArm64AtomNonRelocStepFast, checkArm64AtomNonRelocStepSlowRef, checkArm64AtomD64Step,
            hBad, Bool.false_eq_true, ↓reduceIte, checkArm64AtomSelfCallOpt, hBlrAdr,
            checkArm64AtomStackProbeSlow, checkArm64AtomD64Epilogue,
            checkArm64EpilogueLdpSimdD64Reload, checkArm64EpilogueLdrSimdD64Reload,
            checkArm64AtomStpD64Spill, checkArm64AtomLdpD64Reload, checkArm64AtomGoMultiInsn,
            hMix, checkArm64FramePtrSetup, checkArm64AtomGoFramePtrSetup,
            ← hNoReloc, ite_self]
          cases checkArm64AtomD64Prologue (.strSimd .D64 vt addr) st freeSlots d64Spills <;> rfl
      | _ =>
          cases addr with
          | Offset rn _ | UnscaledOffset rn _ =>
              cases rn with
              | sp => exact hCommon hBad rfl (fun _ => rfl) (fun _ => rfl) rfl rfl rfl rfl rfl rfl hMix rfl rfl
              | gpr _ | xzr => exact hDirectCommon hBad rfl (fun _ => rfl) (fun _ => rfl) rfl rfl rfl rfl rfl rfl hMix rfl rfl rfl
          | PreIndex _ _ | PostIndex _ _ | RegOffset _ _ _ _ =>
              exact hDirectCommon hBad rfl (fun _ => rfl) (fun _ => rfl) rfl rfl rfl rfl rfl rfl hMix rfl rfl rfl
  | ldrSimd sz vt addr =>
      have hBad := hNotSys (.ldrSimd sz vt addr) (fun _ _ h => by cases h)
      have hMix := hMixNone (.ldrSimd sz vt addr) (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
      cases sz with
      | D64 =>
          have hBlrAdr :
              checkArm64AtomBlrOrSelfAdr atom ccTable cc hints curOff (.ldrSimd .D64 vt addr) st remOps = none := by cases remOps <;> rfl
          simp only [checkArm64AtomNonRelocStepFast, checkArm64AtomNonRelocStepSlowRef, checkArm64AtomD64Step,
            hBad, Bool.false_eq_true, ↓reduceIte, checkArm64AtomSelfCallOpt, hBlrAdr,
            checkArm64AtomStackProbeSlow, checkArm64AtomD64Prologue,
            checkArm64PrologueStpSimdD64Spill, checkArm64PrologueStrSimdD64Spill,
            checkArm64AtomStpD64Spill, checkArm64AtomLdpD64Reload, checkArm64AtomGoMultiInsn,
            hMix, checkArm64FramePtrSetup, checkArm64AtomGoFramePtrSetup,
            ← hNoReloc, ite_self]
          cases checkArm64AtomD64Epilogue cc (.ldrSimd .D64 vt addr) st freeSlots d64Spills <;>
            (try cases checkArm64AtomNoRelocStepFast cc localBaseOff (.ldrSimd .D64 vt addr) st freeSlots remOps hints.reqCpu) <;> rfl
      | _ =>
          cases addr with
          | Offset rn _ | UnscaledOffset rn _ =>
              cases rn with
              | sp => exact hCommon hBad rfl (fun _ => rfl) (fun _ => rfl) rfl rfl rfl rfl rfl rfl hMix rfl rfl
              | gpr _ | xzr => exact hDirectCommon hBad rfl (fun _ => rfl) (fun _ => rfl) rfl rfl rfl rfl rfl rfl hMix rfl rfl rfl
          | PreIndex _ _ | PostIndex _ _ | RegOffset _ _ _ _ =>
              exact hDirectCommon hBad rfl (fun _ => rfl) (fun _ => rfl) rfl rfl rfl rfl rfl rfl hMix rfl rfl rfl
  | stp w rt1 rt2 addr =>
      have hBad := hNotSys (.stp w rt1 rt2 addr) (fun _ _ h => by cases h)
      cases w with
      | W64 =>
          have hBlrAdr :
              checkArm64AtomBlrOrSelfAdr atom ccTable cc hints curOff (.stp .W64 rt1 rt2 addr) st remOps = none := by cases remOps <;> rfl
          simp only [checkArm64AtomNonRelocStepFast, checkArm64AtomNonRelocStepSlowRef, checkArm64AtomD64Step,
            hBad, Bool.false_eq_true, ↓reduceIte, checkArm64AtomSelfCallOpt, hBlrAdr,
            checkArm64AtomStackProbeSlow, checkArm64AtomD64Prologue,
            checkArm64PrologueStpSimdD64Spill, checkArm64PrologueStrSimdD64Spill,
            checkArm64AtomD64Epilogue, checkArm64EpilogueLdpSimdD64Reload,
            checkArm64EpilogueLdrSimdD64Reload, checkArm64AtomStpD64Spill,
            checkArm64AtomLdpD64Reload, checkArm64AtomGoMultiInsn,
            checkArm64FramePtrSetup, checkArm64AtomGoFramePtrSetup, ← hNoReloc, ite_self]
          cases checkArm64AtomNoRelocStepFast cc localBaseOff (.stp .W64 rt1 rt2 addr) st freeSlots remOps hints.reqCpu <;>
            (try cases checkArm64AtomMixedStep cc localBaseOff (.stp .W64 rt1 rt2 addr) st freeSlots remOps) <;> rfl
      | W32 =>
          exact hCommon hBad rfl (fun _ => rfl) (fun _ => rfl) rfl rfl rfl rfl rfl rfl
            (hMixNone (.stp .W32 rt1 rt2 addr) (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)) rfl rfl
  | ldp w signed rt1 rt2 addr =>
      have hBad := hNotSys (.ldp w signed rt1 rt2 addr) (fun _ _ h => by cases h)
      cases w with
      | W64 =>
          cases signed with
          | false =>
              have hBlrAdr :
                  checkArm64AtomBlrOrSelfAdr atom ccTable cc hints curOff (.ldp .W64 false rt1 rt2 addr) st remOps = none := by cases remOps <;> rfl
              simp only [checkArm64AtomNonRelocStepFast, checkArm64AtomNonRelocStepSlowRef, checkArm64AtomD64Step,
                hBad, Bool.false_eq_true, ↓reduceIte, checkArm64AtomSelfCallOpt, hBlrAdr,
                checkArm64AtomStackProbeSlow, checkArm64AtomD64Prologue,
                checkArm64PrologueStpSimdD64Spill, checkArm64PrologueStrSimdD64Spill,
                checkArm64AtomD64Epilogue, checkArm64EpilogueLdpSimdD64Reload,
                checkArm64EpilogueLdrSimdD64Reload, checkArm64AtomStpD64Spill,
                checkArm64AtomLdpD64Reload, checkArm64AtomGoMultiInsn,
                checkArm64FramePtrSetup, checkArm64AtomGoFramePtrSetup, ← hNoReloc, ite_self]
              cases checkArm64AtomNoRelocStepFast cc localBaseOff (.ldp .W64 false rt1 rt2 addr) st freeSlots remOps hints.reqCpu <;>
                (try cases checkArm64AtomMixedStep cc localBaseOff (.ldp .W64 false rt1 rt2 addr) st freeSlots remOps) <;> rfl
          | true =>
              exact hCommon hBad rfl (fun _ => rfl) (fun _ => rfl) rfl rfl rfl rfl rfl rfl
                (hMixNone (.ldp .W64 true rt1 rt2 addr) (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)) rfl rfl
      | W32 =>
          exact hCommon hBad rfl (fun _ => rfl) (fun _ => rfl) rfl rfl rfl rfl rfl rfl
            (hMixNone (.ldp .W32 signed rt1 rt2 addr) (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)) rfl rfl
  | str sz rt addr =>
      have hBad := hNotSys (.str sz rt addr) (fun _ _ h => by cases h)
      have hMix := hMixNone (.str sz rt addr) (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
      cases addr with
      | Offset rn _ | UnscaledOffset rn _ | PreIndex rn _ | PostIndex rn _ =>
          cases rn with
          | sp => exact hCommon hBad rfl (fun _ => rfl) (fun _ => rfl) rfl rfl rfl rfl rfl rfl hMix rfl rfl
          | gpr _ | xzr => exact hDirectCommon hBad rfl (fun _ => rfl) (fun _ => rfl) rfl rfl rfl rfl rfl rfl hMix rfl rfl rfl
      | RegOffset _ _ _ _ =>
          exact hDirectCommon hBad rfl (fun _ => rfl) (fun _ => rfl) rfl rfl rfl rfl rfl rfl hMix rfl rfl rfl
  | ldr w sz signed rt addr =>
      have hBad := hNotSys (.ldr w sz signed rt addr) (fun _ _ h => by cases h)
      have hMix := hMixNone (.ldr w sz signed rt addr) (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
      cases addr with
      | Offset rn _ | UnscaledOffset rn _ | PostIndex rn _ =>
          cases rn with
          | sp => exact hCommon hBad rfl (fun _ => rfl) (fun _ => rfl) rfl rfl rfl rfl rfl rfl hMix rfl rfl
          | gpr _ | xzr => exact hDirectCommon hBad rfl (fun _ => rfl) (fun _ => rfl) rfl rfl rfl rfl rfl rfl hMix rfl rfl rfl
      | PreIndex _ _ | RegOffset _ _ _ _ =>
          exact hDirectCommon hBad rfl (fun _ => rfl) (fun _ => rfl) rfl rfl rfl rfl rfl rfl hMix rfl rfl rfl
  | stxr _ _ _ _ _ =>
      exact hCommon (hNotSys _ (fun _ _ h => by cases h)) rfl (fun _ => rfl) (fun _ => rfl)
        rfl rfl rfl rfl rfl rfl (hMixNone _ (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)) rfl rfl
  | moveWide w op rd imm16 hw =>
      have hBad := hNotSys (.moveWide w op rd imm16 hw) (fun _ _ h => by cases h)
      have hMix := hMixNone (.moveWide w op rd imm16 hw) (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
      cases w with
      | W32 =>
          cases op with
          | MOVK => exact hCommon hBad rfl (fun _ => rfl) (fun _ => rfl) rfl rfl rfl rfl rfl rfl hMix rfl rfl
          | _ => exact hDirectCommon hBad rfl (fun _ => rfl) (fun _ => rfl) rfl rfl rfl rfl rfl rfl hMix rfl rfl rfl
      | W64 =>
          cases op with
          | MOVK => exact hCommon hBad rfl (fun _ => rfl) (fun _ => rfl) rfl rfl rfl rfl rfl rfl hMix rfl rfl
          | MOVN => exact hDirectCommon hBad rfl (fun _ => rfl) (fun _ => rfl) rfl rfl rfl rfl rfl rfl hMix rfl rfl rfl
          | MOVZ =>
              cases rd with
              | sp | xzr =>
                  exact hDirectCommon hBad rfl (fun _ => rfl) (fun _ => rfl) rfl rfl rfl rfl rfl rfl hMix rfl rfl rfl
              | gpr r =>
                  have hGoMultiEq := checkArm64AtomGoMultiInsnFast_eq_slow atom cc curOff n remRest
                    (.moveWide .W64 .MOVZ (.gpr r) imm16 hw) st freeSlots hRemRest hAl
                  have hBlrAdr :
                      checkArm64AtomBlrOrSelfAdr atom ccTable cc hints curOff (.moveWide .W64 .MOVZ (.gpr r) imm16 hw) st remOps = none := by cases remOps <;> rfl
                  simp only [checkArm64AtomNonRelocStepFast, checkArm64AtomNonRelocStepSlowRef, checkArm64AtomD64Step,
                    hBad, Bool.false_eq_true, ↓reduceIte, checkArm64AtomSelfCallOpt, hBlrAdr,
                    checkArm64AtomStackProbeSlow, checkArm64AtomD64Prologue,
                    checkArm64PrologueStpSimdD64Spill, checkArm64PrologueStrSimdD64Spill,
                    checkArm64AtomD64Epilogue, checkArm64EpilogueLdpSimdD64Reload,
                    checkArm64EpilogueLdrSimdD64Reload, checkArm64AtomStpD64Spill,
                    checkArm64AtomLdpD64Reload, hMix, checkArm64FramePtrSetup,
                    checkArm64AtomGoFramePtrSetup, ← hNoReloc, checkArm64AtomNoRelocStepFast, ite_self]
                  by_cases hr : r = 27#5
                  · subst hr
                    simp only [beq_self_eq_true, ↓reduceIte]
                    cases hGMF : checkArm64AtomGoMultiInsnFast atom cc curOff n remRest
                        (.moveWide .W64 .MOVZ (.gpr 27#5) imm16 hw) st freeSlots with
                    | some res =>
                        rcases res with ⟨extra, st', fs', remAfter⟩
                        simp only [hGMF] at hGoMultiEq
                        rcases hGoMultiEq with ⟨hGMS, hRemA, _⟩
                        simp [hGMS, hRemA]
                    | none =>
                        simp only [hGMF] at hGoMultiEq
                        simp only [hGoMultiEq]
                        cases findArm64InsnSplitFast .erased cc 0#64 (.moveWide .W64 .MOVZ (.gpr 27#5) imm16 hw) st remOps <;> rfl
                  · have hNe : (r == 27#5) = false := beq_false_of_ne hr
                    have hGMNone : checkArm64AtomGoMultiInsn atom cc curOff n
                        (.moveWide .W64 .MOVZ (.gpr r) imm16 hw) st freeSlots = none := by
                      unfold checkArm64AtomGoMultiInsn
                      simp [hr]
                    simp only [hNe, hGMNone, Bool.false_eq_true, ↓reduceIte]
                    cases findArm64InsnSplitFast .erased cc 0#64 (.moveWide .W64 .MOVZ (.gpr r) imm16 hw) st remOps <;> rfl
  | _ =>
      dsimp only [checkArm64AtomNonRelocStepFast]
      split
      · rename_i hNotBase
        rw [← hCommon (hNotSys _ (fun _ _ h => by cases h)) rfl (fun _ => rfl) (fun _ => rfl)
          rfl rfl rfl rfl rfl rfl (hMixNone _ (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)) rfl rfl]
        dsimp only [checkArm64AtomNoRelocStepFast]
        rw [ite_eq_left_of_eq_true _ _ (eq_true hNotBase)]
      · rename_i hNotBase
        exact hDirectCommon (hNotSys _ (fun _ _ h => by cases h)) rfl (fun _ => rfl) (fun _ => rfl)
          rfl rfl rfl rfl rfl rfl (hMixNone _ (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)) rfl rfl
          (by dsimp only [checkArm64AtomNoRelocStepFast]; exact ite_eq_right_of_eq_false _ _ (eq_false hNotBase))

end -- public section

end ProofLib.Arm64.V4
