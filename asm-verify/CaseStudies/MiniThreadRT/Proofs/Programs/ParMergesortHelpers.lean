/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.MiniThreadRT.Proofs.Programs.ParMergesortStepRules

import ProofLib.Arm64.Concurrent.Lib.Ipm
import Iris.BI.DerivedLaws

/-!
# Placement-Generic Subroutine Specifications and Slot Bundle for `par_mergesort`

Provides:
1. Placement-generic specifications for `is_sorted_u64` and `eq_u64`.
2. Recursive slot-ownership bundle (`slotCount`, `parStackNeed`, `slotEntry`, `slotBundle`,
   `slotBundle_of_bss`) partitioning `g_wgs[0..15)`, `g_args[0..15)`, and `g_stacks[0..15)`
   across the 4-level parallel fork-join tree.
-/

set_option autoImplicit false
set_option maxRecDepth 200000
local stepindex Nat

namespace CaseStudies.MiniThreadRT.Proofs.Programs.ParMergesort

open Arm64 Arm64.Process AsmCore AsmCore.Process
open AtomSep (MachineRegs)
open AtomSep.MtIris
open ProofLib.Arm64.Concurrent.Lib
open ProofLib.Arm64.Concurrent.Lib.Ipm
open CaseStudies.MiniThreadRT.Proofs.Pure
open CaseStudies.MiniThreadRT.Proofs.Runtime
open Iris Iris.BI

/-! ## 1. `is_sorted_u64` and `eq_u64` Specifications -/

/-- Exact 14 machine words of `is_sorted_u64` (0 relocations). -/
@[expose] public def isSortedU64Words : List (BitVec 32) :=
  [ 0xf100083f#32, 0x54000123#32, 0xd1000428#32, 0x91002009#32,
    0xa97fad2a#32, 0xeb0b015f#32, 0x540000c8#32, 0xf1000508#32,
    0x91002129#32, 0x54ffff61#32, 0x52800020#32, 0xd65f03c0#32,
    0x2a1f03e0#32, 0xd65f03c0#32 ]

/-- Exact 11 machine words of `eq_u64` (0 relocations). -/
@[expose] public def eqU64Words : List (BitVec 32) :=
  [ 0xb40000e2#32, 0xf8408408#32, 0xf8408429#32, 0xeb09011f#32,
    0x540000a1#32, 0xf1000442#32, 0x54ffff61#32, 0x52800020#32,
    0xd65f03c0#32, 0x2a1f03e0#32, 0xd65f03c0#32 ]

private theorem is_sorted_u64_ret1 {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {fnAddr : BitVec 64} {rb : MachineRegs}
    (halign : fnAddr.toNat % 4 = 0) :
    iprop(codeWords (Extra := Extra) fnAddr isSortedU64Words ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb' ∧ rb'.x0 = 1#64⌝ -∗
            regsOwnAt tid rb' -∗ wpStop prog stop tid E rb.x30)) ⊢
      wpStop prog stop tid E (fnAddr + 0x28#64) := by
  mt_start as ⟨#hCode, ⟨#hEr, ⟨hR, hK⟩⟩⟩
  let rb1 : MachineRegs := { rb with x0 := 1#64 }
  have hev0 : evalPureWord? (fnAddr + BitVec.ofNat 64 (4 * 10)) 0x52800020#32 rb =
      some (fnAddr + 0x2c#64, rb1) := by
    dsimp only [evalPureWord?]
    rw [(by decide : Arm64.decode 0x52800020#32 = some (.moveWide .W32 .MOVZ .x0 1#16 0))]
    simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalMoveWidePure,
      MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr, rb1,
      show fnAddr + BitVec.ofNat 64 (4 * 10) + 4#64 = fnAddr + 0x2c#64 by bv_omega]
  have hev1 : evalPureWord? (fnAddr + BitVec.ofNat 64 (4 * 11)) 0xd65f03c0#32 rb1 =
      some (rb.x30, rb1) := by
    dsimp only [evalPureWord?]
    rw [(by decide : Arm64.decode 0xd65f03c0#32 = some (.ret .x30))]
    simp [isPureRegInstr, AtomSep.evalPureInstr?, MachineRegs.readReg64, MachineRegs.readGpr, rb1]
  rw [show fnAddr + 0x28#64 = fnAddr + BitVec.ofNat 64 (4 * 10) by bv_omega]
  mt_apply (wpStop_pure_at fnAddr isSortedU64Words 10 rb (mod4_add halign (by decide)) rfl hev0)
  mt_frame; mt_intro hR
  rw [show fnAddr + 0x2c#64 = fnAddr + BitVec.ofNat 64 (4 * 11) by bv_omega]
  mt_apply (wpStop_pure_at fnAddr isSortedU64Words 11 rb1 (mod4_add halign (by decide)) rfl hev1)
  mt_frame; mt_intro hR
  mt_specialize hK with %rb1
  mt_apply (entails_cut (pure_intro (PROP := MtIPropFor Extra)
    (⟨PreservesCalleeRegs.refl rb, rfl⟩ : PreservesCalleeRegs rb rb1 ∧ rb1.x0 = 1#64)))
  mt_splitl []; · mt_frame
  · mt_intro hP; mt_specialize hK with hP hR; mt_exact hK

private theorem is_sorted_u64_loop_sorted {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {fnAddr : BitVec 64} {dq : DFrac}
    (halign : fnAddr.toNat % 4 = 0) :
    ∀ (ys : List (BitVec 64)) (prev : BitVec 64) (p : BitVec 64) (rb : MachineRegs),
      ys ≠ [] → 8 * (ys.length + 1) < 2 ^ 64 →
      isSortedU64 (prev :: ys) = true →
      rb.x8 = BitVec.ofNat 64 ys.length → rb.x9 = p + 8#64 →
      iprop(codeWords (Extra := Extra) fnAddr isSortedU64Words ∗ erasedTrace ∗ regsOwnAt tid rb ∗
            ptsTo64 p dq prev ∗ ptsToU64s (p + 8#64) dq ys ∗
            (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb' ∧ rb'.x0 = 1#64⌝ -∗
              regsOwnAt tid rb' -∗ ptsTo64 p dq prev -∗ ptsToU64s (p + 8#64) dq ys -∗
              wpStop prog stop tid E rb.x30)) ⊢
        wpStop prog stop tid E (fnAddr + 0x10#64) := by
  intro ys; induction ys with
  | nil => intro _ _ _ hne; exact absurd rfl hne
  | cons y rest ih =>
    intro prev p rb _ hbound hsorted hx8 hx9
    simp only [isSortedU64, Bool.and_eq_true] at hsorted
    obtain ⟨hle, hrest⟩ := hsorted
    rw [ptsToU64s_cons (p + 8#64) dq y rest (by simp at hbound ⊢; omega)]
    mt_start as ⟨#hCode, ⟨#hEr, ⟨hR, ⟨hPrev, ⟨⟨hY, hRest⟩, hK⟩⟩⟩⟩⟩
    have hdecLdp : Arm64.decode 0xa97fad2a#32 = some (.ldp .W64 false .x10 .x11 (.Offset .x9 (-8#64))) := by
      decide
    have heaLdp : rb.readReg64 .x9 + (-8#64) = p := by
      simp [MachineRegs.readReg64, MachineRegs.readGpr, hx9]; bv_omega
    mt_apply (wpStop_step_one (wpOneStep_ldp64_offset (v1 := prev) (v2 := y) (dq := dq)
      (mod4_add halign (by decide)) hdecLdp (by intro h; cases h) heaLdp))
    mt_splitl [hR, hPrev, hY]
    · mt_frame
      mt_apply (codeWords_lookup (pc := fnAddr) (addr := fnAddr + 0x10#64) (ws := isSortedU64Words)
        4 rfl (by bv_omega))
      mt_exact hCode
    · mt_modintro; mt_intro ⟨hR, ⟨hPrev, hY⟩⟩
      let rb1 : MachineRegs := { rb with x10 := prev, x11 := y }
      have hrb1 : (rb.writeReg64 .x10 prev).writeReg64 .x11 y = rb1 := by
        simp [MachineRegs.writeReg64, MachineRegs.writeGpr, rb1]
      rw [hrb1]
      let fl1 := AtomSep.subPState prev y
      let rb2 : MachineRegs := { rb1 with pstate := fl1 }
      have hev5 : evalPureWord? (fnAddr + BitVec.ofNat 64 (4 * 5)) 0xeb0b015f#32 rb1 =
          some (fnAddr + 0x18#64, rb2) := by
        dsimp only [evalPureWord?]
        rw [(by decide : Arm64.decode 0xeb0b015f#32 = some (.addSubShift .W64 .SUBS .xzr .x10 .x11 .LSL 0))]
        simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalAddSubShiftPure,
          Arm64.shiftVal, Arm64.shift64, AtomSep.evalAddSubNoCarry, AtomSep.applyOptPState,
          MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr, MachineRegs.writeReg,
          MachineRegs.writeReg64, MachineRegs.setPState, rb1, rb2, fl1,
          show fnAddr + BitVec.ofNat 64 (4 * 5) + 4#64 = fnAddr + 0x18#64 by bv_omega]
      rw [show fnAddr + 0x10#64 + 4#64 = fnAddr + BitVec.ofNat 64 (4 * 5) by bv_omega]
      mt_apply (wpStop_pure_at fnAddr isSortedU64Words 5 rb1 (mod4_add halign (by decide)) rfl hev5)
      mt_frame; mt_intro hR
      have hnotHi : AsmCore.ConditionHolds .HI fl1 = false := by
        simp only [AsmCore.ConditionHolds, fl1, AtomSep.subPState_c, AtomSep.subPState_z,
          BitVec.ule, decide_eq_true_eq] at hle ⊢
        by_cases heq : prev = y
        · simp [heq]
        · have hne : prev.toNat ≠ y.toNat := fun h => heq (BitVec.eq_of_toNat_eq h)
          have hlt : ¬ (y ≤ prev) := by
            intro hge; have := BitVec.le_def.mp hge; omega
          simp [hlt]
      have hev6 : evalPureWord? (fnAddr + BitVec.ofNat 64 (4 * 6)) 0x540000c8#32 rb2 =
          some (fnAddr + 0x1c#64, rb2) := by
        dsimp only [evalPureWord?]
        rw [(by decide : Arm64.decode 0x540000c8#32 = some (.bCond .HI 0x18#64))]
        simp [isPureRegInstr, AtomSep.evalPureInstr?, rb2, hnotHi,
          show fnAddr + BitVec.ofNat 64 (4 * 6) + 4#64 = fnAddr + 0x1c#64 by bv_omega]
      rw [show fnAddr + 0x18#64 = fnAddr + BitVec.ofNat 64 (4 * 6) by bv_omega]
      mt_apply (wpStop_pure_at fnAddr isSortedU64Words 6 rb2 (mod4_add halign (by decide)) rfl hev6)
      mt_frame; mt_intro hR
      let fl2 := AtomSep.subPState (BitVec.ofNat 64 (rest.length + 1)) 1#64
      let rb3 : MachineRegs := { rb2 with x8 := BitVec.ofNat 64 rest.length, pstate := fl2 }
      have hsub1 : BitVec.ofNat 64 (rest.length + 1) - 1#64 = BitVec.ofNat 64 rest.length := by
        rw [BitVec.ofNat_add]; bv_omega
      have hev7 : evalPureWord? (fnAddr + BitVec.ofNat 64 (4 * 7)) 0xf1000508#32 rb2 =
          some (fnAddr + 0x20#64, rb3) := by
        dsimp only [evalPureWord?]
        rw [(by decide : Arm64.decode 0xf1000508#32 = some (.addSubImm .W64 .SUBS .x8 .x8 1#12 false))]
        simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure,
          AtomSep.evalAddSubNoCarry, AtomSep.applyOptPState, MachineRegs.readReg,
          MachineRegs.readReg64, MachineRegs.readGpr, MachineRegs.writeReg, MachineRegs.writeReg64,
          MachineRegs.writeGpr, MachineRegs.setPState, rb2, rb1, rb3, fl2, hx8, hsub1,
          show fnAddr + BitVec.ofNat 64 (4 * 7) + 4#64 = fnAddr + 0x20#64 by bv_omega]
      rw [show fnAddr + 0x1c#64 = fnAddr + BitVec.ofNat 64 (4 * 7) by bv_omega]
      mt_apply (wpStop_pure_at fnAddr isSortedU64Words 7 rb2 (mod4_add halign (by decide)) rfl hev7)
      mt_frame; mt_intro hR
      let rb4 : MachineRegs := { rb3 with x9 := p + 8#64 + 8#64 }
      have hev8 : evalPureWord? (fnAddr + BitVec.ofNat 64 (4 * 8)) 0x91002129#32 rb3 =
          some (fnAddr + 0x24#64, rb4) := by
        dsimp only [evalPureWord?]
        rw [(by decide : Arm64.decode 0x91002129#32 = some (.addSubImm .W64 .ADD .x9 .x9 8#12 false))]
        simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure,
          AtomSep.evalAddSubNoCarry, AtomSep.applyOptPState, MachineRegs.readReg,
          MachineRegs.readReg64, MachineRegs.readGpr, MachineRegs.writeReg, MachineRegs.writeReg64,
          MachineRegs.writeGpr, rb3, rb2, rb1, rb4, hx9,
          show fnAddr + BitVec.ofNat 64 (4 * 8) + 4#64 = fnAddr + 0x24#64 by bv_omega]
      rw [show fnAddr + 0x20#64 = fnAddr + BitVec.ofNat 64 (4 * 8) by bv_omega]
      mt_apply (wpStop_pure_at fnAddr isSortedU64Words 8 rb3 (mod4_add halign (by decide)) rfl hev8)
      mt_frame; mt_intro hR
      cases rest with
      | nil =>
        have hcond0 : AsmCore.ConditionHolds .NE fl2 = false := by
          simp [AsmCore.ConditionHolds, fl2, AtomSep.subPState_z]
        have hev9 : evalPureWord? (fnAddr + BitVec.ofNat 64 (4 * 9)) 0x54ffff61#32 rb4 =
            some (fnAddr + 0x28#64, rb4) := by
          dsimp only [evalPureWord?]
          rw [(by decide : Arm64.decode 0x54ffff61#32 = some (.bCond .NE (-0x14#64)))]
          simp [isPureRegInstr, AtomSep.evalPureInstr?, rb4, rb3, hcond0,
            show fnAddr + BitVec.ofNat 64 (4 * 9) + 4#64 = fnAddr + 0x28#64 by bv_omega]
        rw [show fnAddr + 0x24#64 = fnAddr + BitVec.ofNat 64 (4 * 9) by bv_omega]
        mt_apply (wpStop_pure_at fnAddr isSortedU64Words 9 rb4 (mod4_add halign (by decide)) rfl hev9)
        mt_frame; mt_intro hR
        mt_apply (is_sorted_u64_ret1 (rb := rb4) halign)
        mt_frame; mt_intro %rb' %hp hR'
        mt_specialize hK with %rb'
        mt_apply (entails_cut (pure_intro (PROP := MtIPropFor Extra)
          (⟨PreservesCalleeRegs.trans (PreservesCalleeRegs.refl rb) hp.1, hp.2⟩ :
            PreservesCalleeRegs rb rb' ∧ rb'.x0 = 1#64)))
        mt_splitl []; · mt_frame
        · mt_intro hP; mt_specialize hK with hP hR' hPrev
          mt_apply hK; mt_frame
      | cons z zs =>
        have hne1 : BitVec.ofNat 64 (zs.length + 1 + 1) ≠ 1#64 := fun heq => by
          have h := congrArg BitVec.toNat heq
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp at hbound; omega)] at h
          change zs.length + 1 + 1 = 1 at h; omega
        have hcond1 : AsmCore.ConditionHolds .NE fl2 = true := by
          simp [AsmCore.ConditionHolds, fl2, AtomSep.subPState_z, beq_false_of_ne hne1]
        have hev9 : evalPureWord? (fnAddr + BitVec.ofNat 64 (4 * 9)) 0x54ffff61#32 rb4 =
            some (fnAddr + 0x10#64, rb4) := by
          dsimp only [evalPureWord?]
          rw [(by decide : Arm64.decode 0x54ffff61#32 = some (.bCond .NE (-0x14#64)))]
          simp only [isPureRegInstr, AtomSep.evalPureInstr?, show rb4.pstate = fl2 from rfl,
            hcond1, ↓reduceIte,
            show fnAddr + BitVec.ofNat 64 (4 * 9) + (-0x14#64) = fnAddr + 0x10#64 by bv_omega]
        rw [show fnAddr + 0x24#64 = fnAddr + BitVec.ofNat 64 (4 * 9) by bv_omega]
        mt_apply (wpStop_pure_at fnAddr isSortedU64Words 9 rb4 (mod4_add halign (by decide)) rfl hev9)
        mt_frame; mt_intro hR
        mt_apply (ih y (p + 8#64) rb4 (List.cons_ne_nil _ _) (by simp at hbound ⊢; omega)
          hrest rfl rfl)
        mt_frame; mt_intro %rb' %hp hR' hY' hRest'
        mt_specialize hK with %rb'
        mt_apply (entails_cut (pure_intro (PROP := MtIPropFor Extra)
          (⟨PreservesCalleeRegs.trans (PreservesCalleeRegs.refl rb) hp.1, hp.2⟩ :
            PreservesCalleeRegs rb rb' ∧ rb'.x0 = 1#64)))
        mt_splitl []; · mt_frame
        · mt_intro hP; mt_specialize hK with hP hR' hPrev
          mt_apply hK; mt_frame

/-- Placement-generic `MtWpUnified` specification for `is_sorted_u64(a, n)` on a sorted array. -/
public theorem is_sorted_u64_spec {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {fnAddr a : BitVec 64} {dq : DFrac}
    {xs : List (BitVec 64)} {rb : MachineRegs}
    (halign : fnAddr.toNat % 4 = 0) (hbound : 8 * xs.length < 2 ^ 64)
    (hsorted : isSortedU64 xs = true)
    (hx0 : rb.x0 = a) (hx1 : rb.x1 = BitVec.ofNat 64 xs.length) :
    iprop(codeWords (Extra := Extra) fnAddr isSortedU64Words ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          ptsToU64s a dq xs ∗
          (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb' ∧ rb'.x0 = 1#64⌝ -∗
            regsOwnAt tid rb' -∗ ptsToU64s a dq xs -∗ wpStop prog stop tid E rb.x30)) ⊢
      wpStop prog stop tid E fnAddr := by
  mt_start as ⟨#hCode, ⟨#hEr, ⟨hR, ⟨hA, hK⟩⟩⟩⟩
  let fl0 := AtomSep.subPState (BitVec.ofNat 64 xs.length) 2#64
  let rb1 : MachineRegs := { rb with pstate := fl0 }
  have hev0 : evalPureWord? (fnAddr + BitVec.ofNat 64 (4 * 0)) 0xf100083f#32 rb =
      some (fnAddr + 4#64, rb1) := by
    dsimp only [evalPureWord?]
    rw [(by decide : Arm64.decode 0xf100083f#32 = some (.addSubImm .W64 .SUBS .xzr .x1 2#12 false))]
    simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure,
      AtomSep.evalAddSubNoCarry, AtomSep.applyOptPState, MachineRegs.readReg,
      MachineRegs.readReg64, MachineRegs.readGpr, MachineRegs.writeReg, MachineRegs.writeReg64,
      MachineRegs.setPState, rb1, fl0, hx1]
  mt_apply (wpStop_pc_eq (by bv_omega : fnAddr = fnAddr + BitVec.ofNat 64 (4 * 0)))
  mt_apply (wpStop_pure_at fnAddr isSortedU64Words 0 rb (mod4_add halign (by decide)) rfl hev0)
  mt_frame; mt_intro hR
  by_cases hlt2 : xs.length < 2
  · have hcc : AsmCore.ConditionHolds .CC fl0 = true := by
      simp only [AsmCore.ConditionHolds, fl0, AtomSep.subPState_c]
      have hnl : ¬ (2#64 ≤ BitVec.ofNat 64 xs.length) := by
        intro hle
        have h := BitVec.le_def.mp hle
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : xs.length < 2 ^ 64)] at h
        omega
      simp [hnl]
    have hev1 : evalPureWord? (fnAddr + BitVec.ofNat 64 (4 * 1)) 0x54000123#32 rb1 =
        some (fnAddr + 0x28#64, rb1) := by
      dsimp only [evalPureWord?]
      rw [(by decide : Arm64.decode 0x54000123#32 = some (.bCond .CC 0x24#64))]
      simp [isPureRegInstr, AtomSep.evalPureInstr?, rb1, hcc,
        show fnAddr + BitVec.ofNat 64 (4 * 1) + 0x24#64 = fnAddr + 0x28#64 by bv_omega]
    rw [show fnAddr + 4#64 = fnAddr + BitVec.ofNat 64 (4 * 1) by bv_omega]
    mt_apply (wpStop_pure_at fnAddr isSortedU64Words 1 rb1 (mod4_add halign (by decide)) rfl hev1)
    mt_frame; mt_intro hR
    mt_apply (is_sorted_u64_ret1 (rb := rb1) halign)
    mt_frame; mt_intro %rb' %hp hR'
    mt_specialize hK with %rb'
    mt_apply (entails_cut (pure_intro (PROP := MtIPropFor Extra)
      (⟨PreservesCalleeRegs.trans (PreservesCalleeRegs.refl rb) hp.1, hp.2⟩ :
        PreservesCalleeRegs rb rb' ∧ rb'.x0 = 1#64)))
    mt_splitl []; · mt_frame
    · mt_intro hP; mt_specialize hK with hP hR' hA; mt_exact hK
  · cases xs with
    | nil => simp at hlt2
    | cons x rest =>
      have hrestNe : rest ≠ [] := by intro h; subst h; simp at hlt2
      have hcc : AsmCore.ConditionHolds .CC fl0 = false := by
        simp only [AsmCore.ConditionHolds, fl0, AtomSep.subPState_c, BitVec.le_def,
          BitVec.toNat_ofNat, List.length_cons]
        simp only [List.length_cons] at hbound hlt2
        rw [Nat.mod_eq_of_lt (by omega : rest.length + 1 < 2 ^ 64)]
        simp [show 2 ≤ rest.length + 1 by omega]
      have hev1 : evalPureWord? (fnAddr + BitVec.ofNat 64 (4 * 1)) 0x54000123#32 rb1 =
          some (fnAddr + 8#64, rb1) := by
        dsimp only [evalPureWord?]
        rw [(by decide : Arm64.decode 0x54000123#32 = some (.bCond .CC 0x24#64))]
        simp [isPureRegInstr, AtomSep.evalPureInstr?, rb1, hcc,
          show fnAddr + BitVec.ofNat 64 (4 * 1) + 4#64 = fnAddr + 8#64 by bv_omega]
      rw [show fnAddr + 4#64 = fnAddr + BitVec.ofNat 64 (4 * 1) by bv_omega]
      mt_apply (wpStop_pure_at fnAddr isSortedU64Words 1 rb1 (mod4_add halign (by decide)) rfl hev1)
      mt_frame; mt_intro hR
      let rb2 : MachineRegs := { rb1 with x8 := BitVec.ofNat 64 rest.length }
      have hsub1 : BitVec.ofNat 64 (rest.length + 1) - 1#64 = BitVec.ofNat 64 rest.length := by
        rw [BitVec.ofNat_add]; bv_omega
      have hev2 : evalPureWord? (fnAddr + BitVec.ofNat 64 (4 * 2)) 0xd1000428#32 rb1 =
          some (fnAddr + 0x0c#64, rb2) := by
        dsimp only [evalPureWord?]
        rw [(by decide : Arm64.decode 0xd1000428#32 = some (.addSubImm .W64 .SUB .x8 .x1 1#12 false))]
        simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure,
          AtomSep.evalAddSubNoCarry, AtomSep.applyOptPState, MachineRegs.readReg,
          MachineRegs.readReg64, MachineRegs.readGpr, MachineRegs.writeReg, MachineRegs.writeReg64,
          MachineRegs.writeGpr, rb1, rb2, hx1, hsub1,
          show fnAddr + BitVec.ofNat 64 (4 * 2) + 4#64 = fnAddr + 0x0c#64 by bv_omega]
      rw [show fnAddr + 8#64 = fnAddr + BitVec.ofNat 64 (4 * 2) by bv_omega]
      mt_apply (wpStop_pure_at fnAddr isSortedU64Words 2 rb1 (mod4_add halign (by decide)) rfl hev2)
      mt_frame; mt_intro hR
      let rb3 : MachineRegs := { rb2 with x9 := a + 8#64 }
      have hev3 : evalPureWord? (fnAddr + BitVec.ofNat 64 (4 * 3)) 0x91002009#32 rb2 =
          some (fnAddr + 0x10#64, rb3) := by
        dsimp only [evalPureWord?]
        rw [(by decide : Arm64.decode 0x91002009#32 = some (.addSubImm .W64 .ADD .x9 .x0 8#12 false))]
        simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure,
          AtomSep.evalAddSubNoCarry, AtomSep.applyOptPState, MachineRegs.readReg,
          MachineRegs.readReg64, MachineRegs.readGpr, MachineRegs.writeReg, MachineRegs.writeReg64,
          MachineRegs.writeGpr, rb2, rb1, rb3, hx0,
          show fnAddr + BitVec.ofNat 64 (4 * 3) + 4#64 = fnAddr + 0x10#64 by bv_omega]
      rw [show fnAddr + 0x0c#64 = fnAddr + BitVec.ofNat 64 (4 * 3) by bv_omega]
      mt_apply (wpStop_pure_at fnAddr isSortedU64Words 3 rb2 (mod4_add halign (by decide)) rfl hev3)
      mt_frame; mt_intro hR
      mt_apply (entails_cut (entails_of_eq (ptsToU64s_cons a dq x rest (by simp at hbound ⊢; omega))))
      mt_splitl [hA]; · mt_exact hA
      · mt_intro ⟨hX, hRest⟩
        mt_apply (is_sorted_u64_loop_sorted (dq := dq) halign rest x a rb3 hrestNe
          (by simp at hbound ⊢; omega) hsorted rfl rfl)
        mt_frame; mt_intro %rb' %hp hR' hX' hRest'
        mt_specialize hK with %rb'
        mt_apply (entails_cut (pure_intro (PROP := MtIPropFor Extra)
          (⟨PreservesCalleeRegs.trans (PreservesCalleeRegs.refl rb) hp.1, hp.2⟩ :
            PreservesCalleeRegs rb rb' ∧ rb'.x0 = 1#64)))
        mt_splitl []; · mt_frame
        · mt_intro hP; mt_specialize hK with hP hR'
          mt_apply hK
          mt_apply (entails_of_eq (ptsToU64s_cons a dq x rest (by simp at hbound ⊢; omega)).symm)
          mt_frame

private theorem eq_u64_ret1 {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {fnAddr : BitVec 64} {rb : MachineRegs}
    (halign : fnAddr.toNat % 4 = 0) :
    iprop(codeWords (Extra := Extra) fnAddr eqU64Words ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb' ∧ rb'.x0 = 1#64⌝ -∗
            regsOwnAt tid rb' -∗ wpStop prog stop tid E rb.x30)) ⊢
      wpStop prog stop tid E (fnAddr + 0x1c#64) := by
  mt_start as ⟨#hCode, ⟨#hEr, ⟨hR, hK⟩⟩⟩
  let rb1 : MachineRegs := { rb with x0 := 1#64 }
  have hev7 : evalPureWord? (fnAddr + BitVec.ofNat 64 (4 * 7)) 0x52800020#32 rb =
      some (fnAddr + 0x20#64, rb1) := by
    dsimp only [evalPureWord?]
    rw [(by decide : Arm64.decode 0x52800020#32 = some (.moveWide .W32 .MOVZ .x0 1#16 0))]
    simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalMoveWidePure,
      MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr, rb1,
      show fnAddr + BitVec.ofNat 64 (4 * 7) + 4#64 = fnAddr + 0x20#64 by bv_omega]
  have hev8 : evalPureWord? (fnAddr + BitVec.ofNat 64 (4 * 8)) 0xd65f03c0#32 rb1 =
      some (rb.x30, rb1) := by
    dsimp only [evalPureWord?]
    rw [(by decide : Arm64.decode 0xd65f03c0#32 = some (.ret .x30))]
    simp [isPureRegInstr, AtomSep.evalPureInstr?, MachineRegs.readReg64, MachineRegs.readGpr, rb1]
  rw [show fnAddr + 0x1c#64 = fnAddr + BitVec.ofNat 64 (4 * 7) by bv_omega]
  mt_apply (wpStop_pure_at fnAddr eqU64Words 7 rb (mod4_add halign (by decide)) rfl hev7)
  mt_frame; mt_intro hR
  rw [show fnAddr + 0x20#64 = fnAddr + BitVec.ofNat 64 (4 * 8) by bv_omega]
  mt_apply (wpStop_pure_at fnAddr eqU64Words 8 rb1 (mod4_add halign (by decide)) rfl hev8)
  mt_frame; mt_intro hR
  mt_specialize hK with %rb1
  mt_apply (entails_cut (pure_intro (PROP := MtIPropFor Extra)
    (⟨PreservesCalleeRegs.refl rb, rfl⟩ : PreservesCalleeRegs rb rb1 ∧ rb1.x0 = 1#64)))
  mt_splitl []; · mt_frame
  · mt_intro hP; mt_specialize hK with hP hR; mt_exact hK

private theorem eq_u64_loop_eq {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {fnAddr : BitVec 64} {dq1 dq2 : DFrac}
    (halign : fnAddr.toNat % 4 = 0) :
    ∀ (xs : List (BitVec 64)) (a b : BitVec 64) (rb : MachineRegs),
      xs ≠ [] → 8 * xs.length < 2 ^ 64 →
      rb.x0 = a → rb.x1 = b → rb.x2 = BitVec.ofNat 64 xs.length →
      iprop(codeWords (Extra := Extra) fnAddr eqU64Words ∗ erasedTrace ∗ regsOwnAt tid rb ∗
            ptsToU64s a dq1 xs ∗ ptsToU64s b dq2 xs ∗
            (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb' ∧ rb'.x0 = 1#64⌝ -∗
              regsOwnAt tid rb' -∗ (ptsToU64s a dq1 xs ∗ ptsToU64s b dq2 xs) -∗
              wpStop prog stop tid E rb.x30)) ⊢
        wpStop prog stop tid E (fnAddr + 4#64) := by
  intro xs; induction xs with
  | nil => intro _ _ _ hne; exact absurd rfl hne
  | cons x rest ih =>
    intro a b rb _ hbound hx0 hx1 hx2
    rw [ptsToU64s_cons a dq1 x rest (by simp at hbound ⊢; omega),
        ptsToU64s_cons b dq2 x rest (by simp at hbound ⊢; omega)]
    mt_start as ⟨#hCode, ⟨#hEr, ⟨hR, ⟨⟨hA0, hAT⟩, ⟨⟨hB0, hBT⟩, hK⟩⟩⟩⟩⟩
    mt_apply (wpStop_step_one (wpOneStep_ldr64_postIdx (v := x) (dq := dq1)
      (mod4_add halign (by decide))
      (by decide : Arm64.decode 0xf8408408#32 = some (.ldr .W64 .W64 false .x8 (.PostIndex .x0 8#64)))
      (by intro h; cases h) hx0))
    mt_splitl [hR, hA0]
    · mt_frame
      mt_apply (codeWords_lookup (pc := fnAddr) (addr := fnAddr + 4#64) (ws := eqU64Words)
        1 rfl (by bv_omega))
      mt_exact hCode
    · mt_modintro; mt_intro ⟨hR, hA0⟩
      let rb1 : MachineRegs := { rb with x0 := a + 8#64, x8 := x }
      have hrb1 : (rb.writeReg64 .x0 (a + 8#64)).writeReg64 .x8 x = rb1 := by
        simp [MachineRegs.writeReg64, MachineRegs.writeGpr, rb1]
      rw [hrb1, show fnAddr + 4#64 + 4#64 = fnAddr + 8#64 by bv_omega]
      mt_apply (wpStop_step_one (wpOneStep_ldr64_postIdx (ea := b) (v := x) (dq := dq2) (rb := rb1)
        (mod4_add halign (by decide))
        (by decide : Arm64.decode 0xf8408429#32 = some (.ldr .W64 .W64 false .x9 (.PostIndex .x1 8#64)))
        (by intro h; cases h) (by simp [MachineRegs.readReg64, MachineRegs.readGpr, rb1, hx1])))
      mt_splitl [hR, hB0]
      · mt_frame
        mt_apply (codeWords_lookup (pc := fnAddr) (addr := fnAddr + 8#64) (ws := eqU64Words)
          2 rfl (by bv_omega))
        mt_exact hCode
      · mt_modintro; mt_intro ⟨hR, hB0⟩
        let rb2 : MachineRegs := { rb1 with x1 := b + 8#64, x9 := x }
        have hrb2 : (rb1.writeReg64 .x1 (b + 8#64)).writeReg64 .x9 x = rb2 := by
          simp [MachineRegs.writeReg64, MachineRegs.writeGpr, rb2]
        rw [hrb2]
        let fl1 := AtomSep.subPState x x
        let rb3 : MachineRegs := { rb2 with pstate := fl1 }
        have hev3 : evalPureWord? (fnAddr + BitVec.ofNat 64 (4 * 3)) 0xeb09011f#32 rb2 =
            some (fnAddr + 0x10#64, rb3) := by
          dsimp only [evalPureWord?]
          rw [(by decide : Arm64.decode 0xeb09011f#32 = some (.addSubShift .W64 .SUBS .xzr .x8 .x9 .LSL 0))]
          simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalAddSubShiftPure,
            Arm64.shiftVal, Arm64.shift64, AtomSep.evalAddSubNoCarry, AtomSep.applyOptPState,
            MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr, MachineRegs.writeReg,
            MachineRegs.writeReg64, MachineRegs.setPState, rb2, rb1, rb3, fl1,
            show fnAddr + BitVec.ofNat 64 (4 * 3) + 4#64 = fnAddr + 0x10#64 by bv_omega]
        rw [show fnAddr + 8#64 + 4#64 = fnAddr + BitVec.ofNat 64 (4 * 3) by bv_omega]
        mt_apply (wpStop_pure_at fnAddr eqU64Words 3 rb2 (mod4_add halign (by decide)) rfl hev3)
        mt_frame; mt_intro hR
        have hne_f : AsmCore.ConditionHolds .NE fl1 = false := by
          simp [AsmCore.ConditionHolds, fl1, AtomSep.subPState_z]
        have hev4 : evalPureWord? (fnAddr + BitVec.ofNat 64 (4 * 4)) 0x540000a1#32 rb3 =
            some (fnAddr + 0x14#64, rb3) := by
          dsimp only [evalPureWord?]
          rw [(by decide : Arm64.decode 0x540000a1#32 = some (.bCond .NE 0x14#64))]
          simp [isPureRegInstr, AtomSep.evalPureInstr?, rb3, hne_f,
            show fnAddr + BitVec.ofNat 64 (4 * 4) + 4#64 = fnAddr + 0x14#64 by bv_omega]
        rw [show fnAddr + 0x10#64 = fnAddr + BitVec.ofNat 64 (4 * 4) by bv_omega]
        mt_apply (wpStop_pure_at fnAddr eqU64Words 4 rb3 (mod4_add halign (by decide)) rfl hev4)
        mt_frame; mt_intro hR
        let fl2 := AtomSep.subPState (BitVec.ofNat 64 (rest.length + 1)) 1#64
        let rb4 : MachineRegs := { rb3 with x2 := BitVec.ofNat 64 rest.length, pstate := fl2 }
        have hsub1 : BitVec.ofNat 64 (rest.length + 1) - 1#64 = BitVec.ofNat 64 rest.length := by
          rw [BitVec.ofNat_add]; bv_omega
        have hev5 : evalPureWord? (fnAddr + BitVec.ofNat 64 (4 * 5)) 0xf1000442#32 rb3 =
            some (fnAddr + 0x18#64, rb4) := by
          dsimp only [evalPureWord?]
          rw [(by decide : Arm64.decode 0xf1000442#32 = some (.addSubImm .W64 .SUBS .x2 .x2 1#12 false))]
          simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure,
            AtomSep.evalAddSubNoCarry, AtomSep.applyOptPState, MachineRegs.readReg,
            MachineRegs.readReg64, MachineRegs.readGpr, MachineRegs.writeReg, MachineRegs.writeReg64,
            MachineRegs.writeGpr, MachineRegs.setPState, rb3, rb2, rb1, rb4, fl2, hx2, hsub1,
            show fnAddr + BitVec.ofNat 64 (4 * 5) + 4#64 = fnAddr + 0x18#64 by bv_omega]
        rw [show fnAddr + 0x14#64 = fnAddr + BitVec.ofNat 64 (4 * 5) by bv_omega]
        mt_apply (wpStop_pure_at fnAddr eqU64Words 5 rb3 (mod4_add halign (by decide)) rfl hev5)
        mt_frame; mt_intro hR
        cases rest with
        | nil =>
          have hcond0 : AsmCore.ConditionHolds .NE fl2 = false := by
            simp [AsmCore.ConditionHolds, fl2, AtomSep.subPState_z]
          have hev6 : evalPureWord? (fnAddr + BitVec.ofNat 64 (4 * 6)) 0x54ffff61#32 rb4 =
              some (fnAddr + 0x1c#64, rb4) := by
            dsimp only [evalPureWord?]
            rw [(by decide : Arm64.decode 0x54ffff61#32 = some (.bCond .NE (-0x14#64)))]
            simp [isPureRegInstr, AtomSep.evalPureInstr?, rb4, hcond0,
              show fnAddr + BitVec.ofNat 64 (4 * 6) + 4#64 = fnAddr + 0x1c#64 by bv_omega]
          rw [show fnAddr + 0x18#64 = fnAddr + BitVec.ofNat 64 (4 * 6) by bv_omega]
          mt_apply (wpStop_pure_at fnAddr eqU64Words 6 rb4 (mod4_add halign (by decide)) rfl hev6)
          mt_frame; mt_intro hR
          mt_apply (eq_u64_ret1 (rb := rb4) halign)
          mt_frame; mt_intro %rb' %hp hR'
          mt_specialize hK with %rb'
          mt_apply (entails_cut (pure_intro (PROP := MtIPropFor Extra)
            (⟨PreservesCalleeRegs.trans (PreservesCalleeRegs.refl rb) hp.1, hp.2⟩ :
              PreservesCalleeRegs rb rb' ∧ rb'.x0 = 1#64)))
          mt_splitl []; · mt_frame
          · mt_intro hP; mt_specialize hK with hP hR'
            mt_apply hK; mt_frame
        | cons y ys =>
          have hne1 : BitVec.ofNat 64 (ys.length + 1 + 1) ≠ 1#64 := fun heq => by
            have h := congrArg BitVec.toNat heq
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp at hbound; omega)] at h
            change ys.length + 1 + 1 = 1 at h; omega
          have hcond1 : AsmCore.ConditionHolds .NE fl2 = true := by
            simp [AsmCore.ConditionHolds, fl2, AtomSep.subPState_z, beq_false_of_ne hne1]
          have hev6 : evalPureWord? (fnAddr + BitVec.ofNat 64 (4 * 6)) 0x54ffff61#32 rb4 =
              some (fnAddr + 4#64, rb4) := by
            dsimp only [evalPureWord?]
            rw [(by decide : Arm64.decode 0x54ffff61#32 = some (.bCond .NE (-0x14#64)))]
            simp only [isPureRegInstr, AtomSep.evalPureInstr?, show rb4.pstate = fl2 from rfl,
              hcond1, ↓reduceIte,
              show fnAddr + BitVec.ofNat 64 (4 * 6) + (-0x14#64) = fnAddr + 4#64 by bv_omega]
          rw [show fnAddr + 0x18#64 = fnAddr + BitVec.ofNat 64 (4 * 6) by bv_omega]
          mt_apply (wpStop_pure_at fnAddr eqU64Words 6 rb4 (mod4_add halign (by decide)) rfl hev6)
          mt_frame; mt_intro hR
          mt_apply (ih (a + 8#64) (b + 8#64) rb4 (List.cons_ne_nil _ _)
            (by simp at hbound ⊢; omega) rfl rfl rfl)
          mt_frame; mt_intro %rb' %hp hR' ⟨hAT', hBT'⟩
          mt_specialize hK with %rb'
          mt_apply (entails_cut (pure_intro (PROP := MtIPropFor Extra)
            (⟨PreservesCalleeRegs.trans (PreservesCalleeRegs.refl rb) hp.1, hp.2⟩ :
              PreservesCalleeRegs rb rb' ∧ rb'.x0 = 1#64)))
          mt_splitl []; · mt_frame
          · mt_intro hP; mt_specialize hK with hP hR'
            mt_apply hK; mt_frame

/-- Placement-generic `MtWpUnified` specification for `eq_u64(a, b, n)` on equal arrays. -/
public theorem eq_u64_spec {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {fnAddr a b : BitVec 64} {dq1 dq2 : DFrac}
    {xs : List (BitVec 64)} {rb : MachineRegs}
    (halign : fnAddr.toNat % 4 = 0) (hbound : 8 * xs.length < 2 ^ 64)
    (hx0 : rb.x0 = a) (hx1 : rb.x1 = b) (hx2 : rb.x2 = BitVec.ofNat 64 xs.length) :
    iprop(codeWords (Extra := Extra) fnAddr eqU64Words ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          ptsToU64s a dq1 xs ∗ ptsToU64s b dq2 xs ∗
          (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb' ∧ rb'.x0 = 1#64⌝ -∗
            regsOwnAt tid rb' -∗ ptsToU64s a dq1 xs -∗ ptsToU64s b dq2 xs -∗
            wpStop prog stop tid E rb.x30)) ⊢
      wpStop prog stop tid E fnAddr := by
  mt_start as ⟨#hCode, ⟨#hEr, ⟨hR, ⟨hA, ⟨hB, hK⟩⟩⟩⟩⟩
  mt_apply (wpStop_pc_eq (by bv_omega : fnAddr = fnAddr + BitVec.ofNat 64 (4 * 0)))
  cases xs with
  | nil =>
    have hev0 : evalPureWord? (fnAddr + BitVec.ofNat 64 (4 * 0)) 0xb40000e2#32 rb =
        some (fnAddr + 0x1c#64, rb) := by
      dsimp only [evalPureWord?]
      rw [(by decide : Arm64.decode 0xb40000e2#32 = some (.cbz .W64 false .x2 0x1c#64))]
      simp [isPureRegInstr, AtomSep.evalPureInstr?, MachineRegs.readReg, MachineRegs.readReg64,
        MachineRegs.readGpr, hx2]
    mt_apply (wpStop_pure_at fnAddr eqU64Words 0 rb (mod4_add halign (by decide)) rfl hev0)
    mt_frame; mt_intro hR
    mt_apply (eq_u64_ret1 (rb := rb) halign)
    mt_frame; mt_intro %rb' %hp hR'
    mt_specialize hK with %rb'
    mt_apply (entails_cut (pure_intro (PROP := MtIPropFor Extra) hp))
    mt_splitl []; · mt_frame
    · mt_intro hP; mt_specialize hK with hP hR' hA hB; mt_exact hK
  | cons x rest =>
    have hnz : BitVec.ofNat 64 (rest.length + 1) ≠ 0#64 := fun heq => by
      have h := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp at hbound; omega)] at h
      change rest.length + 1 = 0 at h; omega
    have hev0 : evalPureWord? (fnAddr + BitVec.ofNat 64 (4 * 0)) 0xb40000e2#32 rb =
        some (fnAddr + 4#64, rb) := by
      dsimp only [evalPureWord?]
      rw [(by decide : Arm64.decode 0xb40000e2#32 = some (.cbz .W64 false .x2 0x1c#64))]
      simp [isPureRegInstr, AtomSep.evalPureInstr?, MachineRegs.readReg, MachineRegs.readReg64,
        MachineRegs.readGpr, hx2, beq_false_of_ne hnz]
    mt_apply (wpStop_pure_at fnAddr eqU64Words 0 rb (mod4_add halign (by decide)) rfl hev0)
    mt_frame; mt_intro hR
    mt_apply (eq_u64_loop_eq (dq1 := dq1) (dq2 := dq2) halign (x :: rest) a b rb
      (List.cons_ne_nil _ _) hbound hx0 hx1 hx2)
    mt_frame
    mt_intro %rb' %hp hR' ⟨hA', hB'⟩
    mt_specialize hK with %rb'
    mt_apply (entails_cut (pure_intro (PROP := MtIPropFor Extra) hp))
    mt_splitl []; · mt_frame
    · mt_intro hP; mt_specialize hK with hP hR' hA' hB'; mt_exact hK

/-! ## 2. Recursive Slot-Ownership Bundle (`g_wgs`, `g_args`, `g_stacks`) -/

/-- Number of worker slots needed by `par_mergesort` at recursion depth `depth`:
    `15, 7, 3, 1, 0` for `depth = 0, 1, 2, 3, 4`. -/
@[expose] public def slotCount (depth : Nat) : Nat :=
  if depth < 4 then 2 ^ (4 - depth) - 1 else 0

/-- Stack bytes required below `rb.sp` by `par_mergesort` at `(n, depth)` (`depth ≤ 4`):
    up to `5 - depth` active 96-byte frames plus `sortStackNeed n` for leaf `mt_sort_u64`. -/
@[expose] public def parStackNeed (n depth : Nat) : Nat :=
  96 * (5 - depth) + sortStackNeed n

/-- Exclusive ownership of slot `slot`: `g_wgs[slot]` (4B), `g_args[slot]` (40B), and
    `g_stacks[slot]` (8192B). -/
public def slotEntry {Extra : Nat → Iris.GFunctor}
    (gWgs gArgs gStacks : BitVec 64) (slot : Nat) : MtIPropFor Extra :=
  iprop((∃ w : BitVec 32, ptsTo32 (gWgs + BitVec.ofNat 64 (4 * slot)) (.own 1) w) ∗
        (∃ bs : List (BitVec 8), ⌜bs.length = 40⌝ ∗
          ptsToBytes (gArgs + BitVec.ofNat 64 (40 * slot)) (.own 1) bs) ∗
        (∃ sb : List (BitVec 8), ⌜sb.length = 8192⌝ ∗
          ptsToBytes (gStacks + BitVec.ofNat 64 (8192 * slot)) (.own 1) sb))

public theorem slotEntry_eq {Extra : Nat → Iris.GFunctor}
    (gWgs gArgs gStacks : BitVec 64) (slot : Nat) :
    slotEntry (Extra := Extra) gWgs gArgs gStacks slot =
      iprop((∃ w : BitVec 32, ptsTo32 (gWgs + BitVec.ofNat 64 (4 * slot)) (.own 1) w) ∗
            (∃ bs : List (BitVec 8), ⌜bs.length = 40⌝ ∗
              ptsToBytes (gArgs + BitVec.ofNat 64 (40 * slot)) (.own 1) bs) ∗
            (∃ sb : List (BitVec 8), ⌜sb.length = 8192⌝ ∗
              ptsToBytes (gStacks + BitVec.ofNat 64 (8192 * slot)) (.own 1) sb)) := by
  unfold slotEntry; rfl

/-- Exclusive ownership of contiguous slots `[slot .. slot + count)`. -/
public def slotBundle {Extra : Nat → Iris.GFunctor}
    (gWgs gArgs gStacks : BitVec 64) : Nat → Nat → MtIPropFor Extra
  | _, 0 => iprop(emp)
  | slot, c + 1 => iprop(slotEntry gWgs gArgs gStacks slot ∗ slotBundle gWgs gArgs gStacks (slot + 1) c)

public theorem slotBundle_split {Extra : Nat → Iris.GFunctor}
    (gWgs gArgs gStacks : BitVec 64) (slot a b : Nat) :
    slotBundle (Extra := Extra) gWgs gArgs gStacks slot (a + b) ⊣⊢
      iprop(slotBundle gWgs gArgs gStacks slot a ∗ slotBundle gWgs gArgs gStacks (slot + a) b) := by
  induction a generalizing slot with
  | zero =>
    simp only [Nat.zero_add, Nat.add_zero, slotBundle]
    exact emp_sep.symm
  | succ k ih =>
    rw [show k + 1 + b = (k + b) + 1 by omega, slotBundle, slotBundle]
    refine (sep_congr .rfl (ih (slot + 1))).trans ?_
    rw [show slot + 1 + k = slot + (k + 1) by omega]
    exact sep_assoc.symm

public theorem slotCount_par_eq {depth : Nat} (hd : depth < 4) :
    slotCount depth = 1 + (slotCount (depth + 1) + slotCount (depth + 1)) := by
  have hd_cases : depth = 0 ∨ depth = 1 ∨ depth = 2 ∨ depth = 3 := by omega
  rcases hd_cases with rfl | rfl | rfl | rfl <;> decide

public theorem slotCount_succ_add_one {depth : Nat} (hd : depth < 4) :
    1 + slotCount (depth + 1) = 2 ^ (3 - depth) := by
  have hd_cases : depth = 0 ∨ depth = 1 ∨ depth = 2 ∨ depth = 3 := by omega
  rcases hd_cases with rfl | rfl | rfl | rfl <;> decide

public theorem slotBundle_par_split {Extra : Nat → Iris.GFunctor}
    (gWgs gArgs gStacks : BitVec 64) {depth : Nat} (hd : depth < 4) (slot : Nat) :
    slotBundle (Extra := Extra) gWgs gArgs gStacks slot (slotCount depth) ⊢
      iprop(slotEntry gWgs gArgs gStacks slot ∗
            slotBundle gWgs gArgs gStacks (slot + 1) (slotCount (depth + 1)) ∗
            slotBundle gWgs gArgs gStacks (slot + 2 ^ (3 - depth)) (slotCount (depth + 1))) := by
  rw [slotCount_par_eq hd, Nat.add_comm 1, slotBundle]
  refine sep_mono .rfl ?_
  refine (slotBundle_split gWgs gArgs gStacks (slot + 1) (slotCount (depth + 1))
    (slotCount (depth + 1))).mp.trans ?_
  rw [show slot + 1 + slotCount (depth + 1) = slot + 2 ^ (3 - depth) by
    have := slotCount_succ_add_one hd; omega]

private theorem slotBundle_of_bss_aux {Extra : Nat → Iris.GFunctor}
    (gWgs gArgs gStacks : BitVec 64) :
    ∀ (k slot : Nat), 8192 * k ≤ 2 ^ 64 →
      iprop(ptsToBytes (Extra := Extra) (gWgs + BitVec.ofNat 64 (4 * slot)) (.own 1)
              (List.replicate (4 * k) 0#8) ∗
            ptsToBytes (gArgs + BitVec.ofNat 64 (40 * slot)) (.own 1)
              (List.replicate (40 * k) 0#8) ∗
            ptsToBytes (gStacks + BitVec.ofNat 64 (8192 * slot)) (.own 1)
              (List.replicate (8192 * k) 0#8)) ⊢
        slotBundle gWgs gArgs gStacks slot k := by
  intro k; induction k with
  | zero =>
    intro slot _
    simp only [Nat.mul_zero, List.replicate_zero, ptsToBytes_nil, slotBundle]
    mt_start as _; mt_frame
  | succ m ih =>
    intro slot hbound
    rw [show 4 * (m + 1) = 4 + 4 * m by omega,
        show 40 * (m + 1) = 40 + 40 * m by omega,
        show 8192 * (m + 1) = 8192 + 8192 * m by omega,
        ptsToBytes_replicate_split _ (.own 1) 0#8 4 (4 * m) (by omega),
        ptsToBytes_replicate_split _ (.own 1) 0#8 40 (40 * m) (by omega),
        ptsToBytes_replicate_split _ (.own 1) 0#8 8192 (8192 * m) (by omega),
        ptsTo32_zero_of_ptsToBytes_replicate4]
    have ha1 : gWgs + BitVec.ofNat 64 (4 * slot) + 4#64 = gWgs + BitVec.ofNat 64 (4 * (slot + 1)) := by
      rw [BitVec.add_assoc]; congr 1; bv_omega
    have ha2 : gArgs + BitVec.ofNat 64 (40 * slot) + 40#64 = gArgs + BitVec.ofNat 64 (40 * (slot + 1)) := by
      rw [BitVec.add_assoc]; congr 1; bv_omega
    have ha3 : gStacks + BitVec.ofNat 64 (8192 * slot) + 8192#64 = gStacks + BitVec.ofNat 64 (8192 * (slot + 1)) := by
      rw [BitVec.add_assoc]; congr 1; bv_omega
    rw [ha1, ha2, ha3]
    mt_start as ⟨⟨hW0, hWR⟩, ⟨⟨hA0, hAR⟩, ⟨hS0, hSR⟩⟩⟩
    unfold slotBundle slotEntry
    mt_splitl [hW0, hA0, hS0]
    · mt_splitl [hW0]
      · mt_exists 0#32; mt_exact hW0
      · mt_splitl [hA0]
        · mt_exists (List.replicate 40 0#8); mt_splitl []; · mt_pure; exact List.length_replicate
          · mt_exact hA0
        · mt_exists (List.replicate 8192 0#8); mt_splitl []; · mt_pure; exact List.length_replicate
          · mt_exact hS0
    · mt_apply (ih (slot + 1) (by omega))
      mt_splitl [hWR]; · mt_exact hWR
      · mt_splitl [hAR]; · mt_exact hAR
        · mt_exact hSR

/-- Build `slotBundle gWgs gArgs gStacks 0 15` from the zero-initialized `.bss` arrays
    `g_wgs` (60B), `g_args` (600B), and `g_stacks` (122880B). -/
public theorem slotBundle_of_bss {Extra : Nat → Iris.GFunctor}
    (gWgs gArgs gStacks : BitVec 64) :
    iprop(ptsToBytes (Extra := Extra) gWgs (.own 1) (List.replicate 60 0#8) ∗
          ptsToBytes gArgs (.own 1) (List.replicate 600 0#8) ∗
          ptsToBytes gStacks (.own 1) (List.replicate 122880 0#8)) ⊢
      slotBundle gWgs gArgs gStacks 0 15 := by
  have h := slotBundle_of_bss_aux (Extra := Extra) gWgs gArgs gStacks 15 0 (by decide)
  simp only [Nat.mul_zero, BitVec.add_zero] at h
  rw [show 4 * 15 = 60 from rfl, show 40 * 15 = 600 from rfl,
      show 8192 * 15 = 122880 from rfl] at h
  exact h

end CaseStudies.MiniThreadRT.Proofs.Programs.ParMergesort
