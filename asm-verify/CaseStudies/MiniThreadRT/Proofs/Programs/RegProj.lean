/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.BV.Regs
public import ProofLib.Arm64.Concurrent.Lib.SpinLock
import ProofLib.Arm64.BV.EvalPure

/-!
# O(1) Register Projection Lemmas for `MachineRegs`

Linear-size rewrite lemmas for projecting fields out of chains of `MachineRegs.writeReg64`,
`MachineRegs.writeReg`, and `MachineRegs.setPState` without unfolding `MachineRegs.writeGpr` into
nested 35-field `MachineRegs.mk` constructors. Unfolding `writeGpr` across an `N`-step register
update chain inside `simp` builds `O(35^N)` proof trees that blow up external kernel checkers.
-/

set_option autoImplicit false

namespace CaseStudies.MiniThreadRT.Proofs.Programs.RegProj

open Arm64 AtomSep ProofLib.Arm64.Concurrent.Lib

public section

private theorem writeReg64_readGpr (rb : MachineRegs) (r : Reg) (v : BitVec 64)
    (i : BitVec 5) (hi : i ≠ 31#5) :
    (rb.writeReg64 r v).readGpr i = if r = .gpr i then v else rb.readGpr i := by
  cases r with
  | sp =>
    rw [ite_eq_right (fun h => by cases h)]
    change ({ rb with sp := v }).readGpr i = rb.readGpr i
    unfold MachineRegs.readGpr
    split <;> rfl
  | xzr =>
    rw [ite_eq_right (fun h => by cases h)]; rfl
  | gpr idx =>
    change (rb.writeGpr idx v).readGpr i = if Reg.gpr idx = Reg.gpr i then v else rb.readGpr i
    rw [MachineRegs.readGpr_writeGpr]
    by_cases h31 : (idx == 31#5) = true
    · have hidx : idx = 31#5 := eq_of_beq h31
      subst hidx
      have hne : Reg.gpr 31#5 ≠ Reg.gpr i := fun h => hi (Reg.gpr.inj h).symm
      simp only [h31, ↓reduceIte, hne]
    · simp only [h31, Bool.false_eq_true, ↓reduceIte]
      by_cases heq : i = idx
      · subst heq; simp only [↓reduceIte]
      · have hne : Reg.gpr idx ≠ Reg.gpr i := fun h => heq (Reg.gpr.inj h).symm
        simp only [heq, hne, ↓reduceIte]

public theorem writeReg64_sp (rb : MachineRegs) (r : Reg) (v : BitVec 64) :
    (rb.writeReg64 r v).sp = if r = .sp then v else rb.sp := by
  cases r with
  | sp => rfl
  | xzr => rfl
  | gpr idx =>
    rw [ite_eq_right (fun h => by cases h)]
    change (rb.writeGpr idx v).sp = rb.sp
    unfold MachineRegs.writeGpr
    split <;> rfl

public theorem writeReg64_pstate (rb : MachineRegs) (r : Reg) (v : BitVec 64) :
    (rb.writeReg64 r v).pstate = rb.pstate := by
  cases r with
  | sp => rfl
  | xzr => rfl
  | gpr idx =>
    change (rb.writeGpr idx v).pstate = rb.pstate
    unfold MachineRegs.writeGpr
    split <;> rfl

public theorem writeReg64_xzr (rb : MachineRegs) (v : BitVec 64) :
    rb.writeReg64 .xzr v = rb := by cases rb; rfl

public theorem addWithCarry64_sub_pstate (a b : BitVec 64) :
    (AsmCore.AddWithCarry64 a (~~~b) true).2 = AtomSep.subPState a b := rfl

public theorem writeReg64_x0  (rb : MachineRegs) (r : Reg) (v : BitVec 64) : (rb.writeReg64 r v).x0  = if r = .x0  then v else rb.x0  := writeReg64_readGpr rb r v 0#5  (by decide)
public theorem writeReg64_x1  (rb : MachineRegs) (r : Reg) (v : BitVec 64) : (rb.writeReg64 r v).x1  = if r = .x1  then v else rb.x1  := writeReg64_readGpr rb r v 1#5  (by decide)
public theorem writeReg64_x2  (rb : MachineRegs) (r : Reg) (v : BitVec 64) : (rb.writeReg64 r v).x2  = if r = .x2  then v else rb.x2  := writeReg64_readGpr rb r v 2#5  (by decide)
public theorem writeReg64_x3  (rb : MachineRegs) (r : Reg) (v : BitVec 64) : (rb.writeReg64 r v).x3  = if r = .x3  then v else rb.x3  := writeReg64_readGpr rb r v 3#5  (by decide)
public theorem writeReg64_x4  (rb : MachineRegs) (r : Reg) (v : BitVec 64) : (rb.writeReg64 r v).x4  = if r = .x4  then v else rb.x4  := writeReg64_readGpr rb r v 4#5  (by decide)
public theorem writeReg64_x5  (rb : MachineRegs) (r : Reg) (v : BitVec 64) : (rb.writeReg64 r v).x5  = if r = .x5  then v else rb.x5  := writeReg64_readGpr rb r v 5#5  (by decide)
public theorem writeReg64_x6  (rb : MachineRegs) (r : Reg) (v : BitVec 64) : (rb.writeReg64 r v).x6  = if r = .x6  then v else rb.x6  := writeReg64_readGpr rb r v 6#5  (by decide)
public theorem writeReg64_x7  (rb : MachineRegs) (r : Reg) (v : BitVec 64) : (rb.writeReg64 r v).x7  = if r = .x7  then v else rb.x7  := writeReg64_readGpr rb r v 7#5  (by decide)
public theorem writeReg64_x8  (rb : MachineRegs) (r : Reg) (v : BitVec 64) : (rb.writeReg64 r v).x8  = if r = .x8  then v else rb.x8  := writeReg64_readGpr rb r v 8#5  (by decide)
public theorem writeReg64_x9  (rb : MachineRegs) (r : Reg) (v : BitVec 64) : (rb.writeReg64 r v).x9  = if r = .x9  then v else rb.x9  := writeReg64_readGpr rb r v 9#5  (by decide)
public theorem writeReg64_x10 (rb : MachineRegs) (r : Reg) (v : BitVec 64) : (rb.writeReg64 r v).x10 = if r = .x10 then v else rb.x10 := writeReg64_readGpr rb r v 10#5 (by decide)
public theorem writeReg64_x11 (rb : MachineRegs) (r : Reg) (v : BitVec 64) : (rb.writeReg64 r v).x11 = if r = .x11 then v else rb.x11 := writeReg64_readGpr rb r v 11#5 (by decide)
public theorem writeReg64_x12 (rb : MachineRegs) (r : Reg) (v : BitVec 64) : (rb.writeReg64 r v).x12 = if r = .x12 then v else rb.x12 := writeReg64_readGpr rb r v 12#5 (by decide)
public theorem writeReg64_x13 (rb : MachineRegs) (r : Reg) (v : BitVec 64) : (rb.writeReg64 r v).x13 = if r = .x13 then v else rb.x13 := writeReg64_readGpr rb r v 13#5 (by decide)
public theorem writeReg64_x14 (rb : MachineRegs) (r : Reg) (v : BitVec 64) : (rb.writeReg64 r v).x14 = if r = .x14 then v else rb.x14 := writeReg64_readGpr rb r v 14#5 (by decide)
public theorem writeReg64_x15 (rb : MachineRegs) (r : Reg) (v : BitVec 64) : (rb.writeReg64 r v).x15 = if r = .x15 then v else rb.x15 := writeReg64_readGpr rb r v 15#5 (by decide)
public theorem writeReg64_x16 (rb : MachineRegs) (r : Reg) (v : BitVec 64) : (rb.writeReg64 r v).x16 = if r = .x16 then v else rb.x16 := writeReg64_readGpr rb r v 16#5 (by decide)
public theorem writeReg64_x17 (rb : MachineRegs) (r : Reg) (v : BitVec 64) : (rb.writeReg64 r v).x17 = if r = .x17 then v else rb.x17 := writeReg64_readGpr rb r v 17#5 (by decide)
public theorem writeReg64_x18 (rb : MachineRegs) (r : Reg) (v : BitVec 64) : (rb.writeReg64 r v).x18 = if r = .x18 then v else rb.x18 := writeReg64_readGpr rb r v 18#5 (by decide)
public theorem writeReg64_x19 (rb : MachineRegs) (r : Reg) (v : BitVec 64) : (rb.writeReg64 r v).x19 = if r = .x19 then v else rb.x19 := writeReg64_readGpr rb r v 19#5 (by decide)
public theorem writeReg64_x20 (rb : MachineRegs) (r : Reg) (v : BitVec 64) : (rb.writeReg64 r v).x20 = if r = .x20 then v else rb.x20 := writeReg64_readGpr rb r v 20#5 (by decide)
public theorem writeReg64_x21 (rb : MachineRegs) (r : Reg) (v : BitVec 64) : (rb.writeReg64 r v).x21 = if r = .x21 then v else rb.x21 := writeReg64_readGpr rb r v 21#5 (by decide)
public theorem writeReg64_x22 (rb : MachineRegs) (r : Reg) (v : BitVec 64) : (rb.writeReg64 r v).x22 = if r = .x22 then v else rb.x22 := writeReg64_readGpr rb r v 22#5 (by decide)
public theorem writeReg64_x23 (rb : MachineRegs) (r : Reg) (v : BitVec 64) : (rb.writeReg64 r v).x23 = if r = .x23 then v else rb.x23 := writeReg64_readGpr rb r v 23#5 (by decide)
public theorem writeReg64_x24 (rb : MachineRegs) (r : Reg) (v : BitVec 64) : (rb.writeReg64 r v).x24 = if r = .x24 then v else rb.x24 := writeReg64_readGpr rb r v 24#5 (by decide)
public theorem writeReg64_x25 (rb : MachineRegs) (r : Reg) (v : BitVec 64) : (rb.writeReg64 r v).x25 = if r = .x25 then v else rb.x25 := writeReg64_readGpr rb r v 25#5 (by decide)
public theorem writeReg64_x26 (rb : MachineRegs) (r : Reg) (v : BitVec 64) : (rb.writeReg64 r v).x26 = if r = .x26 then v else rb.x26 := writeReg64_readGpr rb r v 26#5 (by decide)
public theorem writeReg64_x27 (rb : MachineRegs) (r : Reg) (v : BitVec 64) : (rb.writeReg64 r v).x27 = if r = .x27 then v else rb.x27 := writeReg64_readGpr rb r v 27#5 (by decide)
public theorem writeReg64_x28 (rb : MachineRegs) (r : Reg) (v : BitVec 64) : (rb.writeReg64 r v).x28 = if r = .x28 then v else rb.x28 := writeReg64_readGpr rb r v 28#5 (by decide)
public theorem writeReg64_x29 (rb : MachineRegs) (r : Reg) (v : BitVec 64) : (rb.writeReg64 r v).x29 = if r = .x29 then v else rb.x29 := writeReg64_readGpr rb r v 29#5 (by decide)
public theorem writeReg64_x30 (rb : MachineRegs) (r : Reg) (v : BitVec 64) : (rb.writeReg64 r v).x30 = if r = .x30 then v else rb.x30 := writeReg64_readGpr rb r v 30#5 (by decide)

-- Proved via `cases rb; rfl` (rather than bare `rfl`) so `simp` does not classify these as
-- `rfl`-theorems and elide them into bare `Eq.refl`, which would force external checkers like
-- `nanoda` to WHNF-unfold nested `let`-bound `MachineRegs` chains into `BitVec.ofNat` reductions.
public theorem setPState_sp     (rb : MachineRegs) (ps : PState) : (rb.setPState ps).sp     = rb.sp     := by cases rb; rfl
public theorem setPState_pstate (rb : MachineRegs) (ps : PState) : (rb.setPState ps).pstate = ps        := by cases rb; rfl
public theorem setPState_x0     (rb : MachineRegs) (ps : PState) : (rb.setPState ps).x0     = rb.x0     := by cases rb; rfl
public theorem setPState_x1     (rb : MachineRegs) (ps : PState) : (rb.setPState ps).x1     = rb.x1     := by cases rb; rfl
public theorem setPState_x2     (rb : MachineRegs) (ps : PState) : (rb.setPState ps).x2     = rb.x2     := by cases rb; rfl
public theorem setPState_x3     (rb : MachineRegs) (ps : PState) : (rb.setPState ps).x3     = rb.x3     := by cases rb; rfl
public theorem setPState_x4     (rb : MachineRegs) (ps : PState) : (rb.setPState ps).x4     = rb.x4     := by cases rb; rfl
public theorem setPState_x5     (rb : MachineRegs) (ps : PState) : (rb.setPState ps).x5     = rb.x5     := by cases rb; rfl
public theorem setPState_x6     (rb : MachineRegs) (ps : PState) : (rb.setPState ps).x6     = rb.x6     := by cases rb; rfl
public theorem setPState_x7     (rb : MachineRegs) (ps : PState) : (rb.setPState ps).x7     = rb.x7     := by cases rb; rfl
public theorem setPState_x8     (rb : MachineRegs) (ps : PState) : (rb.setPState ps).x8     = rb.x8     := by cases rb; rfl
public theorem setPState_x9     (rb : MachineRegs) (ps : PState) : (rb.setPState ps).x9     = rb.x9     := by cases rb; rfl
public theorem setPState_x10    (rb : MachineRegs) (ps : PState) : (rb.setPState ps).x10    = rb.x10    := by cases rb; rfl
public theorem setPState_x11    (rb : MachineRegs) (ps : PState) : (rb.setPState ps).x11    = rb.x11    := by cases rb; rfl
public theorem setPState_x12    (rb : MachineRegs) (ps : PState) : (rb.setPState ps).x12    = rb.x12    := by cases rb; rfl
public theorem setPState_x13    (rb : MachineRegs) (ps : PState) : (rb.setPState ps).x13    = rb.x13    := by cases rb; rfl
public theorem setPState_x14    (rb : MachineRegs) (ps : PState) : (rb.setPState ps).x14    = rb.x14    := by cases rb; rfl
public theorem setPState_x15    (rb : MachineRegs) (ps : PState) : (rb.setPState ps).x15    = rb.x15    := by cases rb; rfl
public theorem setPState_x16    (rb : MachineRegs) (ps : PState) : (rb.setPState ps).x16    = rb.x16    := by cases rb; rfl
public theorem setPState_x17    (rb : MachineRegs) (ps : PState) : (rb.setPState ps).x17    = rb.x17    := by cases rb; rfl
public theorem setPState_x18    (rb : MachineRegs) (ps : PState) : (rb.setPState ps).x18    = rb.x18    := by cases rb; rfl
public theorem setPState_x19    (rb : MachineRegs) (ps : PState) : (rb.setPState ps).x19    = rb.x19    := by cases rb; rfl
public theorem setPState_x20    (rb : MachineRegs) (ps : PState) : (rb.setPState ps).x20    = rb.x20    := by cases rb; rfl
public theorem setPState_x21    (rb : MachineRegs) (ps : PState) : (rb.setPState ps).x21    = rb.x21    := by cases rb; rfl
public theorem setPState_x22    (rb : MachineRegs) (ps : PState) : (rb.setPState ps).x22    = rb.x22    := by cases rb; rfl
public theorem setPState_x23    (rb : MachineRegs) (ps : PState) : (rb.setPState ps).x23    = rb.x23    := by cases rb; rfl
public theorem setPState_x24    (rb : MachineRegs) (ps : PState) : (rb.setPState ps).x24    = rb.x24    := by cases rb; rfl
public theorem setPState_x25    (rb : MachineRegs) (ps : PState) : (rb.setPState ps).x25    = rb.x25    := by cases rb; rfl
public theorem setPState_x26    (rb : MachineRegs) (ps : PState) : (rb.setPState ps).x26    = rb.x26    := by cases rb; rfl
public theorem setPState_x27    (rb : MachineRegs) (ps : PState) : (rb.setPState ps).x27    = rb.x27    := by cases rb; rfl
public theorem setPState_x28    (rb : MachineRegs) (ps : PState) : (rb.setPState ps).x28    = rb.x28    := by cases rb; rfl
public theorem setPState_x29    (rb : MachineRegs) (ps : PState) : (rb.setPState ps).x29    = rb.x29    := by cases rb; rfl
public theorem setPState_x30    (rb : MachineRegs) (ps : PState) : (rb.setPState ps).x30    = rb.x30    := by cases rb; rfl

public theorem writeReg_W64 (rb : MachineRegs) (r : Reg) (v : BitVec 64) :
    rb.writeReg .W64 r v = rb.writeReg64 r v := by cases rb; rfl
public theorem writeReg_W32 (rb : MachineRegs) (r : Reg) (v : BitVec 64) :
    rb.writeReg .W32 r v = rb.writeReg64 r ((v.truncate 32).zeroExtend 64) := by cases rb; rfl
public theorem readReg_W64 (rb : MachineRegs) (r : Reg) :
    rb.readReg .W64 r = rb.readReg64 r := by cases rb; rfl
public theorem readReg_W32 (rb : MachineRegs) (r : Reg) :
    rb.readReg .W32 r = ((rb.readReg64 r).truncate 32).zeroExtend 64 := by cases rb; rfl
public theorem readReg64_sp  (rb : MachineRegs) : rb.readReg64 .sp  = rb.sp  := by cases rb; rfl
public theorem readReg64_xzr (rb : MachineRegs) : rb.readReg64 .xzr = 0#64   := by cases rb; rfl
public theorem readReg64_x0  (rb : MachineRegs) : rb.readReg64 .x0  = rb.x0  := by cases rb; rfl
public theorem readReg64_x1  (rb : MachineRegs) : rb.readReg64 .x1  = rb.x1  := by cases rb; rfl
public theorem readReg64_x2  (rb : MachineRegs) : rb.readReg64 .x2  = rb.x2  := by cases rb; rfl
public theorem readReg64_x3  (rb : MachineRegs) : rb.readReg64 .x3  = rb.x3  := by cases rb; rfl
public theorem readReg64_x4  (rb : MachineRegs) : rb.readReg64 .x4  = rb.x4  := by cases rb; rfl
public theorem readReg64_x5  (rb : MachineRegs) : rb.readReg64 .x5  = rb.x5  := by cases rb; rfl
public theorem readReg64_x6  (rb : MachineRegs) : rb.readReg64 .x6  = rb.x6  := by cases rb; rfl
public theorem readReg64_x7  (rb : MachineRegs) : rb.readReg64 .x7  = rb.x7  := by cases rb; rfl
public theorem readReg64_x8  (rb : MachineRegs) : rb.readReg64 .x8  = rb.x8  := by cases rb; rfl
public theorem readReg64_x9  (rb : MachineRegs) : rb.readReg64 .x9  = rb.x9  := by cases rb; rfl
public theorem readReg64_x10 (rb : MachineRegs) : rb.readReg64 .x10 = rb.x10 := by cases rb; rfl
public theorem readReg64_x11 (rb : MachineRegs) : rb.readReg64 .x11 = rb.x11 := by cases rb; rfl
public theorem readReg64_x12 (rb : MachineRegs) : rb.readReg64 .x12 = rb.x12 := by cases rb; rfl
public theorem readReg64_x13 (rb : MachineRegs) : rb.readReg64 .x13 = rb.x13 := by cases rb; rfl
public theorem readReg64_x14 (rb : MachineRegs) : rb.readReg64 .x14 = rb.x14 := by cases rb; rfl
public theorem readReg64_x15 (rb : MachineRegs) : rb.readReg64 .x15 = rb.x15 := by cases rb; rfl
public theorem readReg64_x16 (rb : MachineRegs) : rb.readReg64 .x16 = rb.x16 := by cases rb; rfl
public theorem readReg64_x17 (rb : MachineRegs) : rb.readReg64 .x17 = rb.x17 := by cases rb; rfl
public theorem readReg64_x18 (rb : MachineRegs) : rb.readReg64 .x18 = rb.x18 := by cases rb; rfl
public theorem readReg64_x19 (rb : MachineRegs) : rb.readReg64 .x19 = rb.x19 := by cases rb; rfl
public theorem readReg64_x20 (rb : MachineRegs) : rb.readReg64 .x20 = rb.x20 := by cases rb; rfl
public theorem readReg64_x21 (rb : MachineRegs) : rb.readReg64 .x21 = rb.x21 := by cases rb; rfl
public theorem readReg64_x22 (rb : MachineRegs) : rb.readReg64 .x22 = rb.x22 := by cases rb; rfl
public theorem readReg64_x23 (rb : MachineRegs) : rb.readReg64 .x23 = rb.x23 := by cases rb; rfl
public theorem readReg64_x24 (rb : MachineRegs) : rb.readReg64 .x24 = rb.x24 := by cases rb; rfl
public theorem readReg64_x25 (rb : MachineRegs) : rb.readReg64 .x25 = rb.x25 := by cases rb; rfl
public theorem readReg64_x26 (rb : MachineRegs) : rb.readReg64 .x26 = rb.x26 := by cases rb; rfl
public theorem readReg64_x27 (rb : MachineRegs) : rb.readReg64 .x27 = rb.x27 := by cases rb; rfl
public theorem readReg64_x28 (rb : MachineRegs) : rb.readReg64 .x28 = rb.x28 := by cases rb; rfl
public theorem readReg64_x29 (rb : MachineRegs) : rb.readReg64 .x29 = rb.x29 := by cases rb; rfl
public theorem readReg64_x30 (rb : MachineRegs) : rb.readReg64 .x30 = rb.x30 := by cases rb; rfl

public theorem preservesCalleeRegs_writeReg64 (rb : MachineRegs) {r : Reg} (v : BitVec 64)
    (hr : r ≠ .x19 ∧ r ≠ .x20 ∧ r ≠ .x21 ∧ r ≠ .x22 ∧ r ≠ .x23 ∧ r ≠ .x24 ∧
          r ≠ .x25 ∧ r ≠ .x26 ∧ r ≠ .x27 ∧ r ≠ .x28 ∧ r ≠ .x29 ∧ r ≠ .x30 ∧ r ≠ .sp) :
    PreservesCalleeRegs rb (rb.writeReg64 r v) := by
  rcases hr with ⟨h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, hsp⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [writeReg64_x19, ite_eq_right h19]
  · rw [writeReg64_x20, ite_eq_right h20]
  · rw [writeReg64_x21, ite_eq_right h21]
  · rw [writeReg64_x22, ite_eq_right h22]
  · rw [writeReg64_x23, ite_eq_right h23]
  · rw [writeReg64_x24, ite_eq_right h24]
  · rw [writeReg64_x25, ite_eq_right h25]
  · rw [writeReg64_x26, ite_eq_right h26]
  · rw [writeReg64_x27, ite_eq_right h27]
  · rw [writeReg64_x28, ite_eq_right h28]
  · rw [writeReg64_x29, ite_eq_right h29]
  · rw [writeReg64_x30, ite_eq_right h30]
  · rw [writeReg64_sp,  ite_eq_right hsp]

public theorem preservesCalleeRegs_setPState (rb : MachineRegs) (ps : PState) :
    PreservesCalleeRegs rb (rb.setPState ps) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public theorem preservesCalleeRegs_pstate_upd (rb : MachineRegs) (ps : PState) :
    PreservesCalleeRegs rb { rb with pstate := ps } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public theorem readReg32_eq (rb : MachineRegs) (r : Reg) :
    rb.readReg32 r = (rb.readReg64 r).truncate 32 := rfl

macro "reg_proj" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.writeReg64_xzr,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.writeReg64_sp,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.writeReg64_pstate,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.writeReg64_x0,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.writeReg64_x1,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.writeReg64_x2,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.writeReg64_x3,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.writeReg64_x4,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.writeReg64_x5,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.writeReg64_x6,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.writeReg64_x7,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.writeReg64_x8,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.writeReg64_x9,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.writeReg64_x10,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.writeReg64_x11,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.writeReg64_x12,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.writeReg64_x13,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.writeReg64_x14,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.writeReg64_x15,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.writeReg64_x16,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.writeReg64_x17,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.writeReg64_x18,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.writeReg64_x19,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.writeReg64_x20,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.writeReg64_x21,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.writeReg64_x22,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.writeReg64_x23,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.writeReg64_x24,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.writeReg64_x25,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.writeReg64_x26,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.writeReg64_x27,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.writeReg64_x28,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.writeReg64_x29,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.writeReg64_x30,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.setPState_sp,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.setPState_pstate,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.setPState_x0,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.setPState_x1,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.setPState_x2,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.setPState_x3,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.setPState_x4,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.setPState_x5,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.setPState_x6,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.setPState_x7,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.setPState_x8,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.setPState_x9,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.setPState_x10,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.setPState_x11,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.setPState_x12,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.setPState_x13,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.setPState_x14,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.setPState_x15,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.setPState_x16,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.setPState_x17,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.setPState_x18,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.setPState_x19,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.setPState_x20,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.setPState_x21,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.setPState_x22,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.setPState_x23,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.setPState_x24,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.setPState_x25,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.setPState_x26,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.setPState_x27,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.setPState_x28,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.setPState_x29,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.setPState_x30,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.writeReg_W64,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.writeReg_W32,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.readReg_W64,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.readReg_W32,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.readReg64_sp,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.readReg64_xzr,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.readReg64_x0,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.readReg64_x1,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.readReg64_x2,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.readReg64_x3,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.readReg64_x4,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.readReg64_x5,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.readReg64_x6,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.readReg64_x7,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.readReg64_x8,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.readReg64_x9,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.readReg64_x10,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.readReg64_x11,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.readReg64_x12,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.readReg64_x13,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.readReg64_x14,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.readReg64_x15,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.readReg64_x16,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.readReg64_x17,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.readReg64_x18,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.readReg64_x19,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.readReg64_x20,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.readReg64_x21,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.readReg64_x22,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.readReg64_x23,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.readReg64_x24,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.readReg64_x25,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.readReg64_x26,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.readReg64_x27,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.readReg64_x28,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.readReg64_x29,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.readReg64_x30,
    CaseStudies.MiniThreadRT.Proofs.Programs.RegProj.readReg32_eq,
    Arm64.Reg.gpr.injEq, BitVec.reduceEq, reduceCtorEq, ↓reduceIte, and_self, $xs,*])

-- Smoke test: 8-deep writeReg64 chain + PreservesCalleeRegs projects in O(N) without unfolding writeGpr
private example (rb : MachineRegs) (v1 v2 v3 v4 v5 v6 v7 v8 : BitVec 64) :
    let rb1 := rb.writeReg64 .x0 v1
    let rb2 := rb1.writeReg64 .x1 v2
    let rb3 := rb2.writeReg64 .x2 v3
    let rb4 := rb3.writeReg64 .x3 v4
    let rb5 := rb4.writeReg64 .x19 v5
    let rb6 := rb5.writeReg64 .x20 v6
    let rb7 := rb6.writeReg64 .x21 v7
    let rb8 := rb7.writeReg64 .x22 v8
    rb8.x19 = v5 ∧ rb8.sp = rb.sp ∧ rb8.readReg64 .x21 = v7 ∧ PreservesCalleeRegs rb rb4 := by
  intro rb1 rb2 rb3 rb4 rb5 rb6 rb7 rb8
  refine ⟨?_, ?_, ?_, ?_⟩
  · reg_proj [rb8, rb7, rb6, rb5]
  · reg_proj [rb8, rb7, rb6, rb5, rb4, rb3, rb2, rb1]
  · reg_proj [rb8, rb7]
  · reg_proj [PreservesCalleeRegs, rb4, rb3, rb2, rb1]

end

end CaseStudies.MiniThreadRT.Proofs.Programs.RegProj
