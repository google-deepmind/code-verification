/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Process
public import ProofLib.Arm64.Core.MtWpUnified
public import ProofLib.Arm64.Concurrent.Lib.Ghost
public import ProofLib.Arm64.Concurrent.Lib.Steps
public import ProofLib.Arm64.Concurrent.Lib.SpscRing
public import CaseStudies.MiniThreadRT.Proofs.Programs.ProdconsQueueMemSteps
public import CaseStudies.MiniThreadRT.Proofs.Programs.ProdconsQueueDefs
import ProofLib.Arm64.Concurrent.Lib.Ipm
import ProofLib.Core.BV.Bitfield

/-!
# Generic Pure-Instruction & Block Stepping Helpers for `prodcons_queue`

Provides `wpStop_pure_step_later` (for `mt_loeb` back-edges), `wpStop_pure_seq` (for
straight-line pure blocks), and generic `evalPureWord?_*` lemmas parameterized by `Arm64.decode`.
-/

set_option autoImplicit false
local stepindex Nat

namespace CaseStudies.MiniThreadRT.Proofs.Programs.ProdconsQueue

open AsmCore AsmCore.Process Arm64 Arm64.Process
open AtomSep AtomSep.MtIris
open ProofLib.Arm64.Concurrent.Lib
open Iris Iris.BI

/-! ## 1. `wpStop` Later-Stripping Step & Sequential Pure-Block Stepper -/

/-- Pure step that strips one `▷` from the continuation (for `mt_loeb` back-edges). -/
public theorem wpStop_pure_step_later {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc pc' : BitVec 64} {word : BitVec 32} {rb rb' : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (heval : evalPureWord? pc word rb = some (pc', rb')) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          ▷ (regsOwnAt tid rb' -∗ wpStop prog stop tid E pc')) ⊢
      wpStop prog stop tid E pc := by
  mt_start as ⟨#hw, ⟨#htr, ⟨hr, hk⟩⟩⟩
  mt_apply (entails_cut (A := iprop(emp))
    (Ipm.wpStop_step_pure_later_ipm (prog := prog) (stop := stop) (tid := tid) (E := E) halign heval))
  mt_splitl []; · mt_frame
  mt_intro hstep
  mt_specialize hstep with hw hr htr
  mt_apply hstep
  mt_next
  mt_intro _ hr'
  mt_specialize hk with hr'
  mt_exact hk

/-- Evaluate a contiguous slice of `n` pure instructions starting at `base + 4 * i`.
    The final instruction may branch anywhere; earlier instructions advance by `+4`. -/
@[expose] public def evalPureSeq (base : BitVec 64) (ws : List (BitVec 32)) :
    Nat → Nat → MachineRegs → Option (BitVec 64 × MachineRegs)
  | i, 0, rb => some (base + BitVec.ofNat 64 (4 * i), rb)
  | i, n + 1, rb =>
    match ws[i]? with
    | none => none
    | some w =>
      match evalPureWord? (base + BitVec.ofNat 64 (4 * i)) w rb with
      | none => none
      | some (pc1, rb1) =>
        if n = 0 then some (pc1, rb1)
        else if pc1 = base + BitVec.ofNat 64 (4 * (i + 1)) then
          evalPureSeq base ws (i + 1) n rb1
        else none

private theorem mod4_add_mul4 {base : BitVec 64} (hb : base.toNat % 4 = 0) (i : Nat) :
    (base + BitVec.ofNat 64 (4 * i)).toNat % 4 = 0 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have hpow : (2 ^ 64) % 4 = 0 := by decide
  omega

public theorem wpStop_pure_seq {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {base : BitVec 64} {ws : List (BitVec 32)}
    (i : Nat) (n : Nat) {pc' : BitVec 64} {rb rb' : MachineRegs}
    (hbase : base.toNat % 4 = 0)
    (heval : evalPureSeq base ws i n rb = some (pc', rb')) :
    iprop(codeWords (Extra := Extra) base ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          (regsOwnAt tid rb' -∗ wpStop prog stop tid E pc')) ⊢
      wpStop prog stop tid E (base + BitVec.ofNat 64 (4 * i)) := by
  induction n generalizing i rb with
  | zero =>
    simp only [evalPureSeq, Option.some.injEq, Prod.mk.injEq] at heval
    rcases heval with ⟨rfl, rfl⟩
    mt_start as ⟨_, ⟨_, ⟨hr, hk⟩⟩⟩
    mt_specialize hk with hr; mt_exact hk
  | succ n ih =>
    unfold evalPureSeq at heval
    cases hget : ws[i]? with
    | none => simp [hget] at heval
    | some w =>
      simp only [hget] at heval
      cases hev1 : evalPureWord? (base + BitVec.ofNat 64 (4 * i)) w rb with
      | none => simp [hev1] at heval
      | some p1 =>
        rcases p1 with ⟨pc1, rb1⟩
        simp only [hev1] at heval
        mt_start as ⟨#hCode, ⟨#hTr, ⟨hR, hk⟩⟩⟩
        mt_apply (wpStop_pure_step (pc := base + BitVec.ofNat 64 (4 * i)) (pc' := pc1)
          (word := w) (rb := rb) (rb' := rb1) (mod4_add_mul4 hbase i) hev1)
        mt_splitl []; · mt_apply (codeWords_lookup (pc := base) (ws := ws) i hget rfl); mt_exact hCode
        mt_splitl []; · mt_exact hTr
        mt_splitl [hR]; · mt_exact hR
        mt_intro hR
        by_cases hn0 : n = 0
        · subst hn0
          simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at heval
          rcases heval with ⟨rfl, rfl⟩
          mt_specialize hk with hR; mt_exact hk
        · simp only [hn0, ↓reduceIte] at heval
          split at heval
          · rename_i hpc1
            rw [hpc1]
            mt_apply (ih (i + 1) (rb := rb1) heval)
            mt_splitl []; · mt_exact hCode
            mt_splitl []; · mt_exact hTr
            mt_splitl [hR]; · mt_exact hR
            mt_exact hk
          · simp at heval

public theorem evalPureSeq_one {base pc' : BitVec 64} {ws : List (BitVec 32)}
    {i : Nat} {w : BitVec 32} {rb rb' : MachineRegs}
    (hget : ws[i]? = some w)
    (h1 : evalPureWord? (base + BitVec.ofNat 64 (4 * i)) w rb = some (pc', rb')) :
    evalPureSeq base ws i 1 rb = some (pc', rb') := by
  simp [evalPureSeq, hget, h1]

public theorem evalPureSeq_cons {base pc1 pc' : BitVec 64} {ws : List (BitVec 32)}
    {i n : Nat} {w : BitVec 32} {rb rb1 rb' : MachineRegs}
    (hget : ws[i]? = some w)
    (h1 : evalPureWord? (base + BitVec.ofNat 64 (4 * i)) w rb = some (pc1, rb1))
    (hpc1 : pc1 = base + BitVec.ofNat 64 (4 * (i + 1)))
    (hrest : evalPureSeq base ws (i + 1) (n + 1) rb1 = some (pc', rb')) :
    evalPureSeq base ws i (n + 2) rb = some (pc', rb') := by
  unfold evalPureSeq
  simp [hget, h1, hpc1, hrest]

/-! ## 2. Generic `evalPureWord?` Rules (Zero Record Blowup) -/

public theorem evalWord_nop {pc : BitVec 64} {w : BitVec 32} {rb : MachineRegs}
    (hdec : Arm64.decode w = some .nop) :
    evalPureWord? pc w rb = some (pc + 4#64, rb) := by
  simp [evalPureWord?, hdec, isPureRegInstr, evalPureInstr?]

public theorem evalWord_adr {pc off : BitVec 64} {w : BitVec 32} {rd : Reg} {rb : MachineRegs}
    (hdec : Arm64.decode w = some (.adr false rd off)) :
    evalPureWord? pc w rb = some (pc + 4#64, rb.writeReg64 rd (pc + off)) := by
  simp only [evalPureWord?, hdec, isPureRegInstr, evalPureInstr?, ↓reduceIte]
  rfl

public theorem evalWord_adrp {pc off : BitVec 64} {w : BitVec 32} {rd : Reg} {rb : MachineRegs}
    (hdec : Arm64.decode w = some (.adr true rd off)) :
    evalPureWord? pc w rb = some (pc + 4#64, rb.writeReg64 rd ((pc &&& ~~~0xfff#64) + off)) := by
  simp only [evalPureWord?, hdec, isPureRegInstr, evalPureInstr?, ↓reduceIte]
  rfl

public theorem evalWord_mov64 {pc : BitVec 64} {w : BitVec 32} {rd rm : Reg} {rb : MachineRegs}
    (hdec : Arm64.decode w = some (.logicalShift .W64 .ORR rd .xzr rm .LSL 0)) :
    evalPureWord? pc w rb = some (pc + 4#64, rb.writeReg64 rd (rb.readReg64 rm)) := by
  simp only [evalPureWord?, hdec, isPureRegInstr, evalPureInstr?, ↓reduceIte,
    evalLogicalShiftPure, evalLogicalPure, Arm64.shiftVal, Arm64.shift64, applyOptPState,
    MachineRegs.readReg, MachineRegs.writeReg]
  have hxzr : rb.readReg64 .xzr = 0#64 := rfl
  simp [hxzr]

public theorem evalWord_movz32 {pc : BitVec 64} {w : BitVec 32} {rd : Reg}
    {imm : BitVec 16} {hw : Nat} {rb : MachineRegs}
    (hdec : Arm64.decode w = some (.moveWide .W32 .MOVZ rd imm hw)) :
    evalPureWord? pc w rb =
      some (pc + 4#64, rb.writeReg32 rd ((imm.zeroExtend 64 <<< hw).truncate 32)) := by
  simp only [evalPureWord?, hdec, isPureRegInstr, evalPureInstr?, ↓reduceIte,
    evalMoveWidePure, MachineRegs.writeReg, MachineRegs.writeReg32]

public theorem evalWord_addImm64 {pc : BitVec 64} {w : BitVec 32} {rd rn : Reg}
    {imm : BitVec 12} {sh : Bool} {rb : MachineRegs}
    (hdec : Arm64.decode w = some (.addSubImm .W64 .ADD rd rn imm sh)) :
    evalPureWord? pc w rb =
      some (pc + 4#64, rb.writeReg64 rd
        (rb.readReg64 rn + (if sh then imm.zeroExtend 64 <<< 12 else imm.zeroExtend 64))) := by
  simp [evalPureWord?, hdec, isPureRegInstr, evalPureInstr?, evalAddSubImmPure, evalAddSubNoCarry,
    applyOptPState, MachineRegs.readReg, MachineRegs.writeReg]

public theorem evalWord_subImm64 {pc : BitVec 64} {w : BitVec 32} {rd rn : Reg}
    {imm : BitVec 12} {sh : Bool} {rb : MachineRegs}
    (hdec : Arm64.decode w = some (.addSubImm .W64 .SUB rd rn imm sh)) :
    evalPureWord? pc w rb =
      some (pc + 4#64, rb.writeReg64 rd
        (rb.readReg64 rn - (if sh then imm.zeroExtend 64 <<< 12 else imm.zeroExtend 64))) := by
  simp [evalPureWord?, hdec, isPureRegInstr, evalPureInstr?, evalAddSubImmPure, evalAddSubNoCarry,
    applyOptPState, MachineRegs.readReg, MachineRegs.writeReg]

public theorem evalWord_addImm32 {pc : BitVec 64} {w : BitVec 32} {rd rn : Reg}
    {imm : BitVec 12} {rb : MachineRegs}
    (hdec : Arm64.decode w = some (.addSubImm .W32 .ADD rd rn imm false)) :
    evalPureWord? pc w rb =
      some (pc + 4#64, rb.writeReg32 rd ((rb.readReg64 rn).truncate 32 + imm.zeroExtend 32)) := by
  simp only [evalPureWord?, hdec, isPureRegInstr, evalPureInstr?, Bool.false_eq_true, ↓reduceIte,
    evalAddSubImmPure, evalAddSubNoCarry, applyOptPState, MachineRegs.readReg, MachineRegs.readReg32,
    MachineRegs.writeReg, MachineRegs.writeReg32]
  congr 2; congr 1; bv_omega

public theorem evalWord_subImm32 {pc : BitVec 64} {w : BitVec 32} {rd rn : Reg}
    {imm : BitVec 12} {rb : MachineRegs}
    (hdec : Arm64.decode w = some (.addSubImm .W32 .SUB rd rn imm false)) :
    evalPureWord? pc w rb =
      some (pc + 4#64, rb.writeReg32 rd ((rb.readReg64 rn).truncate 32 - imm.zeroExtend 32)) := by
  simp only [evalPureWord?, hdec, isPureRegInstr, evalPureInstr?, Bool.false_eq_true, ↓reduceIte,
    evalAddSubImmPure, evalAddSubNoCarry, applyOptPState, MachineRegs.readReg, MachineRegs.readReg32,
    MachineRegs.writeReg, MachineRegs.writeReg32]
  congr 2; congr 1; bv_omega

public theorem evalWord_addShift64 {pc : BitVec 64} {w : BitVec 32} {rd rn rm : Reg}
    {amt : Nat} {rb : MachineRegs}
    (hdec : Arm64.decode w = some (.addSubShift .W64 .ADD rd rn rm .LSL amt)) (hamt : amt < 64) :
    evalPureWord? pc w rb =
      some (pc + 4#64, rb.writeReg64 rd (rb.readReg64 rn + (rb.readReg64 rm <<< amt))) := by
  simp only [evalPureWord?, hdec, isPureRegInstr, evalPureInstr?, ↓reduceIte, evalAddSubShiftPure,
    evalAddSubNoCarry, Arm64.shiftVal, Arm64.shift64, applyOptPState, MachineRegs.readReg,
    MachineRegs.writeReg, Nat.mod_eq_of_lt hamt]

public theorem evalWord_subShift64 {pc : BitVec 64} {w : BitVec 32} {rd rn rm : Reg}
    {amt : Nat} {rb : MachineRegs}
    (hdec : Arm64.decode w = some (.addSubShift .W64 .SUB rd rn rm .LSL amt)) (hamt : amt < 64) :
    evalPureWord? pc w rb =
      some (pc + 4#64, rb.writeReg64 rd (rb.readReg64 rn - (rb.readReg64 rm <<< amt))) := by
  simp only [evalPureWord?, hdec, isPureRegInstr, evalPureInstr?, ↓reduceIte, evalAddSubShiftPure,
    evalAddSubNoCarry, Arm64.shiftVal, Arm64.shift64, applyOptPState, MachineRegs.readReg,
    MachineRegs.writeReg, Nat.mod_eq_of_lt hamt]

public theorem evalWord_eorShift64 {pc : BitVec 64} {w : BitVec 32} {rd rn rm : Reg}
    {rb : MachineRegs}
    (hdec : Arm64.decode w = some (.logicalShift .W64 .EOR rd rn rm .LSL 0)) :
    evalPureWord? pc w rb =
      some (pc + 4#64, rb.writeReg64 rd (rb.readReg64 rn ^^^ rb.readReg64 rm)) := by
  simp only [evalPureWord?, hdec, isPureRegInstr, evalPureInstr?, Bool.false_eq_true, ↓reduceIte,
    evalLogicalShiftPure, evalLogicalPure, Arm64.shiftVal, Arm64.shift64, applyOptPState,
    MachineRegs.readReg, MachineRegs.writeReg, Nat.zero_mod, BitVec.shiftLeft_zero]

public theorem evalWord_cmpReg64 {pc : BitVec 64} {w : BitVec 32} {rn rm : Reg}
    {rb : MachineRegs}
    (hdec : Arm64.decode w = some (.addSubShift .W64 .SUBS .xzr rn rm .LSL 0)) :
    evalPureWord? pc w rb =
      some (pc + 4#64, rb.setPState (subPState (rb.readReg64 rn) (rb.readReg64 rm))) := by
  simp only [evalPureWord?, hdec, isPureRegInstr, evalPureInstr?, ↓reduceIte,
    evalAddSubShiftPure, evalAddSubNoCarry, Arm64.shiftVal, Arm64.shift64, applyOptPState,
    MachineRegs.readReg, MachineRegs.writeReg]
  have hxzr : ∀ v, rb.writeReg64 .xzr v = rb := fun _ => rfl
  simp [hxzr]

public theorem evalWord_cmpReg64_lsr8 {pc : BitVec 64} {w : BitVec 32} {rn rm : Reg}
    {rb : MachineRegs}
    (hdec : Arm64.decode w = some (.addSubShift .W64 .SUBS .xzr rn rm .LSR 8)) :
    evalPureWord? pc w rb =
      some (pc + 4#64, rb.setPState (subPState (rb.readReg64 rn) (rb.readReg64 rm >>> 8))) := by
  simp only [evalPureWord?, hdec, isPureRegInstr, evalPureInstr?, ↓reduceIte,
    evalAddSubShiftPure, evalAddSubNoCarry, Arm64.shiftVal, Arm64.shift64, applyOptPState,
    MachineRegs.readReg, MachineRegs.writeReg]
  have hxzr : ∀ v, rb.writeReg64 .xzr v = rb := fun _ => rfl
  simp [hxzr]

public theorem evalWord_cmpImm32 {pc : BitVec 64} {w : BitVec 32} {rn : Reg}
    {imm : BitVec 12} {rb : MachineRegs}
    (hdec : Arm64.decode w = some (.addSubImm .W32 .SUBS .xzr rn imm false)) :
    evalPureWord? pc w rb =
      some (pc + 4#64, rb.setPState (subPState ((rb.readReg64 rn).truncate 32) (imm.zeroExtend 32))) := by
  simp only [evalPureWord?, hdec, isPureRegInstr, evalPureInstr?, ↓reduceIte,
    evalAddSubImmPure, evalAddSubNoCarry, applyOptPState, MachineRegs.readReg,
    MachineRegs.readReg32, MachineRegs.writeReg]
  have hxzr : ∀ v, rb.writeReg64 .xzr v = rb := fun _ => rfl
  have hz : ∀ x : BitVec 32, (x.zeroExtend 64).truncate 32 = x := fun _ => by bv_omega
  have hi : (imm.zeroExtend 64).truncate 32 = imm.zeroExtend 32 := by bv_omega
  simp [hxzr, hz, hi]

public theorem evalWord_b {pc off : BitVec 64} {w : BitVec 32} {rb : MachineRegs}
    (hdec : Arm64.decode w = some (.b off)) :
    evalPureWord? pc w rb = some (pc + off, rb) := by
  simp [evalPureWord?, hdec, isPureRegInstr, evalPureInstr?]

public theorem evalWord_bl {pc off : BitVec 64} {w : BitVec 32} {rb : MachineRegs}
    (hdec : Arm64.decode w = some (.bl off)) :
    evalPureWord? pc w rb = some (pc + off, rb.writeReg64 .x30 (pc + 4#64)) := by
  simp [evalPureWord?, hdec, isPureRegInstr, evalPureInstr?]

public theorem evalWord_ret {pc : BitVec 64} {w : BitVec 32} {rb : MachineRegs}
    (hdec : Arm64.decode w = some (.ret .x30)) :
    evalPureWord? pc w rb = some (rb.x30, rb) := by
  simp only [evalPureWord?, hdec, isPureRegInstr, evalPureInstr?, ↓reduceIte]
  rfl

public theorem evalWord_bCond {pc off : BitVec 64} {w : BitVec 32} {cc : CondCode} {rb : MachineRegs}
    (hdec : Arm64.decode w = some (.bCond cc off)) :
    evalPureWord? pc w rb = some (if ConditionHolds cc rb.pstate then pc + off else pc + 4#64, rb) := by
  simp [evalPureWord?, hdec, isPureRegInstr, evalPureInstr?]

public theorem evalWord_cbnz32 {pc off : BitVec 64} {w : BitVec 32} {rt : Reg} {rb : MachineRegs}
    (hdec : Arm64.decode w = some (.cbz .W32 true rt off)) :
    evalPureWord? pc w rb =
      some (if (rb.readReg64 rt).truncate 32 ≠ 0#32 then pc + off else pc + 4#64, rb) := by
  simp only [evalPureWord?, hdec, isPureRegInstr, evalPureInstr?, ↓reduceIte,
    MachineRegs.readReg, MachineRegs.readReg32]
  have hiff : ((rb.readReg64 rt).truncate 32).zeroExtend 64 = 0#64 ↔
      (rb.readReg64 rt).truncate 32 = 0#32 := by
    constructor <;> (intro h; bv_omega)
  by_cases h : (rb.readReg64 rt).truncate 32 = 0#32
  · simp [h]
  · have h64 : ((rb.readReg64 rt).truncate 32).zeroExtend 64 ≠ 0#64 := fun h' => h (hiff.mp h')
    simp [h, h64]

public theorem evalWord_csel64 {pc : BitVec 64} {w : BitVec 32} {rd rn rm : Reg}
    {cc : CondCode} {rb : MachineRegs}
    (hdec : Arm64.decode w = some (.condSelect .W64 .CSEL rd rn rm cc)) :
    evalPureWord? pc w rb =
      some (pc + 4#64, rb.writeReg64 rd
        (if ConditionHolds cc rb.pstate then rb.readReg64 rn else rb.readReg64 rm)) := by
  simp [evalPureWord?, hdec, isPureRegInstr, evalPureInstr?, evalCondSelectPure,
    MachineRegs.readReg, MachineRegs.writeReg]

public theorem evalWord_csinc32 {pc : BitVec 64} {w : BitVec 32} {rd rn rm : Reg}
    {cc : CondCode} {rb : MachineRegs}
    (hdec : Arm64.decode w = some (.condSelect .W32 .CSINC rd rn rm cc)) :
    evalPureWord? pc w rb =
      some (pc + 4#64, rb.writeReg32 rd
        (if ConditionHolds cc rb.pstate then (rb.readReg64 rn).truncate 32
         else (rb.readReg64 rm).truncate 32 + 1#32)) := by
  simp only [evalPureWord?, hdec, isPureRegInstr, evalPureInstr?, ↓reduceIte,
    evalCondSelectPure, MachineRegs.readReg, MachineRegs.readReg32, MachineRegs.writeReg,
    MachineRegs.writeReg32]
  cases ConditionHolds cc rb.pstate <;> (simp only [Bool.false_eq_true, ↓reduceIte]; congr 2; congr 1; bv_omega)

public theorem evalWord_lsl8_64 {pc : BitVec 64} {w : BitVec 32} {rd rn : Reg} {rb : MachineRegs}
    (hdec : Arm64.decode w = some (.bitfield .W64 .UBFM rd rn 56 55)) :
    evalPureWord? pc w rb =
      some (pc + 4#64, rb.writeReg64 rd (rb.readReg64 rn <<< 8)) := by
  simp only [evalPureWord?, hdec, isPureRegInstr, evalPureInstr?, ↓reduceIte,
    evalBitfieldPure, MachineRegs.readReg, MachineRegs.writeReg]
  rw [AtomSep.BV.evalBitfield_W64_UBFM_lsl _ _ 56 55 8 (by omega) rfl rfl]

public theorem evalWord_lsr8_64 {pc : BitVec 64} {w : BitVec 32} {rd rn : Reg} {rb : MachineRegs}
    (hdec : Arm64.decode w = some (.bitfield .W64 .UBFM rd rn 8 63)) :
    evalPureWord? pc w rb =
      some (pc + 4#64, rb.writeReg64 rd (rb.readReg64 rn >>> 8)) := by
  simp only [evalPureWord?, hdec, isPureRegInstr, evalPureInstr?, ↓reduceIte,
    evalBitfieldPure, MachineRegs.readReg, MachineRegs.writeReg]
  rw [AtomSep.BV.evalBitfield_W64_UBFM_lsr _ _ 8 (by omega)]

end CaseStudies.MiniThreadRT.Proofs.Programs.ProdconsQueue
