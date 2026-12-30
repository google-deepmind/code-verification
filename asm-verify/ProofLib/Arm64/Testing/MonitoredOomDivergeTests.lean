/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Process
public import ProofLib.Arm64.Logic.Core
public import ProofLib.Arm64.Core.ObjUnit
import ProofLib.Arm64

/-!
# Regression Tests for Monitored OOM Partial Adequacy, `partialStopMon` `ElfInit` Wrappers, & `MtSteps` Loop Divergence

Kernel-checked regression tests exercising:
1. OOM partial adequacy (`elf_loadState_partial_adequacy_oom_at`,
   `elfPartialRunsTo_of_loadState_execAt_oom_at`, and
   `elfPartialRunsTo_of_loadState_reaches_oom_partialStopMon`) requiring zero `hmon_oom` and
   zero `hmon` side-conditions.
2. Bounded `ElfInit` `partialStopMon` wrappers (`elfPartialRunsTo_of_loadState_execAt_partialStopMon_at`
   and `elfPartialRunsTo_of_loadState_reaches_partialStopMon`) requiring zero `hmon` side-conditions.
3. Multi-threaded `MtSteps` divergence exposed from `ExecAt`/`Reaches.stop_diverge_loop_*_mt`
   and monitor-aware `stopMon_diverge_loop_partialStopMon`, composing directly with
   `elf_loadState_adequacy_or_stop_mt_fsTree_at` and `elfPartialRunsTo_of_loadState_reaches_oom_partialStopMon`.
4. Standard-axiom-only verification (`propext`, `Classical.choice`, `Quot.sound`) via
   `#guard_msgs in #print axioms`.
-/

set_option autoImplicit false

namespace AtomSep.Testing.MonitoredOomDiverge

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ObjLink

/-- Minimal two-instruction AArch64 spin atom (`mov sp, sp; b #-4`). -/
@[expose] public def widgetMtSpinAtom : CodeAtom :=
  { id := { unit := "widget_mt_spin.o", idx := 0 }
    align := 4
    bytes := [0x910003ff#32, 0x17ffffff#32].flatMap Arm64.leBytes32
    relocs := [] }

/-- Test 1a: OOM partial adequacy via `elfPartialRunsTo_of_loadState_execAt_oom_at` requires zero
    `hmon_oom` hypothesis. -/
public theorem test_oom_partial_adequacy_execAt_zero_hmon_oom
    (g : VaGranularity)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {onStop : ProcessInputs → State → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hexec : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      (oomAllowed ∗ fullStateWorldAt g s0 ∗ stopAllowed (onStop inputs)) ⊢
        ExecAt (post inputs) img.entry)
    (hstop_part : ∀ inputs (u : State) (mu : MtState) (mon : Bool),
      pre inputs → IsSingleThreadMonOf mu u mon → u.status = .Running → onStop inputs u →
      ProcessPartialRunsTo Program.pureMem mu (post inputs) (fun _ => True)) :
    ElfPartialRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem :=
  AtomSep.Process.elfPartialRunsTo_of_loadState_execAt_oom_at g
    hparse hbrk hvalid hexec hstop_part

/-- info: 'AtomSep.Testing.MonitoredOomDiverge.test_oom_partial_adequacy_execAt_zero_hmon_oom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms test_oom_partial_adequacy_execAt_zero_hmon_oom

/-- Test 1b: OOM partial adequacy via `elfPartialRunsTo_of_loadState_reaches_oom_partialStopMon`
    and `elfPartialRunsTo_of_loadState_execAt_oom_partialStopMon_at` requires zero `hmon` and
    zero `hmon_oom`. -/
public theorem test_oom_partial_adequacy_reaches_partialStopMon_zero_hmon
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hrun : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      Reaches (post inputs) img.entry
        (oomAllowed ∗ fullStateWorld s0 ∗ stopAllowedMon (partialStopMon (post inputs)))
        (fun _ => ⌜False⌝)) :
    ElfPartialRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem :=
  AtomSep.Process.elfPartialRunsTo_of_loadState_reaches_oom_partialStopMon
    hparse hbrk hvalid hrun

/-- info: 'AtomSep.Testing.MonitoredOomDiverge.test_oom_partial_adequacy_reaches_partialStopMon_zero_hmon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms test_oom_partial_adequacy_reaches_partialStopMon_zero_hmon

/-- Test 2: Bounded `ElfInit` `partialStopMon` wrappers require zero `hmon` hypothesis. -/
public theorem test_bounded_elfPartialRunsTo_partialStopMon_zero_hmon
    (g : VaGranularity)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → MtState → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hrun : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      Reaches (post inputs) img.entry
        (fullStateWorldAt g s0 ∗ stopAllowedMon (partialStopMon (post inputs)))
        (fun _ => ⌜False⌝)) :
    ElfPartialRunsTo elfBytes pre post oom Program.pureMem :=
  AtomSep.Process.elfPartialRunsTo_of_loadState_reaches_partialStopMon_at g
    hparse hbrk hvalid hrun

/-- info: 'AtomSep.Testing.MonitoredOomDiverge.test_bounded_elfPartialRunsTo_partialStopMon_zero_hmon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms test_bounded_elfPartialRunsTo_partialStopMon_zero_hmon

private theorem widgetMtSpinAtom_reaches_mid (pl : LinkPlacement) (rb0 : MachineRegs) :
    Reaches (fun _ => False) (pl.atomAddr widgetMtSpinAtom.id)
      (CodeAtomLoaded widgetMtSpinAtom pl ∗ regsOwn rb0)
      (fun pc => ⌜pc = pl.atomAddr widgetMtSpinAtom.id + 4#64⌝ ∗
        (CodeAtomLoaded widgetMtSpinAtom pl ∗ regsOwn rb0)) := by
  sym_step
  apply Reaches.mono_pre _ (Reaches.refl_post _ _ _)
  refine pure_sepConj_intro_left rfl ?_
  have hrb : ({ rb0 with sp := rb0.sp } : MachineRegs) = rb0 := rfl
  rw [hrb]
  sep_frame

private theorem widgetMtSpinAtom_reaches_back (pl : LinkPlacement) (rb0 : MachineRegs) :
    Reaches (fun _ => False) (pl.atomAddr widgetMtSpinAtom.id + 4#64)
      (CodeAtomLoaded widgetMtSpinAtom pl ∗ regsOwn rb0)
      (fun pc => ⌜pc = pl.atomAddr widgetMtSpinAtom.id⌝ ∗
        (CodeAtomLoaded widgetMtSpinAtom pl ∗ regsOwn rb0)) := by
  sym_branch
  have h0 : pl.atomAddr widgetMtSpinAtom.id + 0#64 = pl.atomAddr widgetMtSpinAtom.id :=
    BitVec.add_zero _
  rw [h0]
  apply Reaches.mono_pre _ (Reaches.refl_post _ _ _)
  refine pure_sepConj_intro_left rfl ?_
  have hrb : ({ rb0 with sp := rb0.sp } : MachineRegs) = rb0 := rfl
  rw [hrb]
  sep_frame

/-- Test 3a: `Reaches.stop_diverge_loop_regs_mt` exposes unconditional `MtSteps` divergence
    directly from single-threaded `Reaches (fun _ => False)` loop premises, with zero
    `exclMonOwn` hypothesis. -/
public theorem test_stop_diverge_loop_regs_mt_spin
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (rb0 : MachineRegs)
    (post : BitVec 64 → SepProp) :
    let pc0 := pl.atomAddr widgetMtSpinAtom.id
    let P_entry := CodeAtomLoaded widgetMtSpinAtom pl ∗ regsOwn rb0
    let onStop : State → Prop := fun u =>
      u.status = .Running ∧ u.pc = pc0 ∧ MachineRegs.ofState u = rb0 ∧
      (∀ mu mon, IsSingleThreadMonOf mu u mon →
        ∀ msf, MtSteps Program.pureMem mu msf → msf.procStatus = .Running)
    Reaches onExit pc0 (stopAllowed onStop ∗ P_entry) post := by
  intro pc0 P_entry onStop
  refine Reaches.stop_diverge_loop_regs_mt (rb := rb0)
    (Inv := fun _ => P_entry) (Mid := fun _ => P_entry)
    (pc_hdr := pc0) (pc_mid := fun _ => pc0 + 4#64)
    post (sepConj_elim_right _ _)
    (Reaches.mono_pre (pure_sepConj_intro_left rfl Entails.rfl)
      (Reaches.refl_post (fun _ => False) pc0 (fun pc => ⌜pc = pc0⌝ ∗ P_entry)))
    (fun _ => widgetMtSpinAtom_reaches_mid pl rb0)
    (fun _ => widgetMtSpinAtom_reaches_back pl rb0)
    (fun _ hEq => by
      have h4 : (4#64 : BitVec 64) = 0#64 := by bv_omega
      revert h4; decide)
    (fun u hrun hpc hrb hdiv => ⟨hrun, hpc, hrb, hdiv⟩)

/-- info: 'AtomSep.Testing.MonitoredOomDiverge.test_stop_diverge_loop_regs_mt_spin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms test_stop_diverge_loop_regs_mt_spin

/-- Test 3b: `Reaches.stopMon_diverge_loop_partialStopMon` closes a diverging loop under
    `stopAllowedMon (partialStopMon onExit)`, composing cleanly with zero-`hmon`
    `elfPartialRunsTo_of_loadState_reaches_oom_partialStopMon`. -/
public theorem test_stopMon_diverge_loop_partialStopMon_oom_elf
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hloaded : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      ∃ pl : LinkPlacement,
        img.entry = pl.atomAddr widgetMtSpinAtom.id ∧
        (memPool s0.mem (fun _ => true) ⊢ CodeAtomLoaded widgetMtSpinAtom pl)) :
    ElfPartialRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem := by
  refine AtomSep.Process.elfPartialRunsTo_of_loadState_reaches_oom_partialStopMon
    hparse hbrk hvalid (fun inputs s0 hpre hs0 => ?_)
  obtain ⟨pl, hentry, hmem⟩ := hloaded inputs s0 hpre hs0
  rw [hentry]
  let pc0 := pl.atomAddr widgetMtSpinAtom.id
  let rb0 := MachineRegs.ofState s0
  let P_entry := CodeAtomLoaded widgetMtSpinAtom pl ∗ regsOwn rb0
  have hspin : Reaches (post inputs) pc0
      (stopAllowedMon (partialStopMon (post inputs)) ∗ P_entry) (fun _ => ⌜False⌝) :=
    Reaches.stopMon_diverge_loop_partialStopMon
      (Inv := fun _ => P_entry) (Mid := fun _ => P_entry)
      (pc_hdr := pc0) (pc_mid := fun _ => pc0 + 4#64)
      (fun _ => ⌜False⌝)
      (Reaches.mono_pre (pure_sepConj_intro_left rfl Entails.rfl)
      (Reaches.refl_post (fun _ => False) pc0 (fun pc => ⌜pc = pc0⌝ ∗ P_entry)))
      (fun _ => widgetMtSpinAtom_reaches_mid pl rb0)
      (fun _ => widgetMtSpinAtom_reaches_back pl rb0)
      (fun _ hEq => by
        have h4 : (4#64 : BitVec 64) = 0#64 := by bv_omega
        revert h4; decide)
  refine Reaches.mono_pre ?_ hspin
  rw [fullStateWorld_eq, stateBaseWorld_eq]
  have hcarve :
      (oomAllowed ∗
        (stdinStream s0.fs.stdin ∗
          fdOwn 1#64 .full stdioOutFdEntry ∗
          fdOwn 2#64 .full stdioOutFdEntry ∗
          regsOwn rb0 ∗
          tpidrOwn .full s0.tpidrEl0 ∗
          brkOwn s0.brkStart s0.brk ∗
          physMem s0.physMemAvail ∗
          fdCredit (countFreeDynamicFds s0.fs) ∗
          vaSlots (countFreeVaSlots s0.mem) ∗
          sigActionsOwn s0.sigActions ∗
          sigAltStackOwn s0.sigAltStack ∗
          sigMaskOwn s0.sigMask ∗
          sigPendingOwn s0.sigPending ∗
          stdoutStream (ProcessOutcome.traceStreamBytes .stdout s0.trace) ∗
          stderrStream (ProcessOutcome.traceStreamBytes .stderr s0.trace) ∗
          fsEntries .full s0.fs.entries ∗
          memPool s0.mem (fun _ => true)) ∗
        stopAllowedMon (partialStopMon (post inputs))) ⊢
      (oomAllowed ∗
        (stdinStream s0.fs.stdin ∗
          fdOwn 1#64 .full stdioOutFdEntry ∗
          fdOwn 2#64 .full stdioOutFdEntry ∗
          regsOwn rb0 ∗
          tpidrOwn .full s0.tpidrEl0 ∗
          brkOwn s0.brkStart s0.brk ∗
          physMem s0.physMemAvail ∗
          fdCredit (countFreeDynamicFds s0.fs) ∗
          vaSlots (countFreeVaSlots s0.mem) ∗
          sigActionsOwn s0.sigActions ∗
          sigAltStackOwn s0.sigAltStack ∗
          sigMaskOwn s0.sigMask ∗
          sigPendingOwn s0.sigPending ∗
          stdoutStream (ProcessOutcome.traceStreamBytes .stdout s0.trace) ∗
          stderrStream (ProcessOutcome.traceStreamBytes .stderr s0.trace) ∗
          fsEntries .full s0.fs.entries ∗
          CodeAtomLoaded widgetMtSpinAtom pl) ∗
        stopAllowedMon (partialStopMon (post inputs))) := by
    refine sepConj_mono Entails.rfl (sepConj_mono ?_ Entails.rfl)
    refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
      (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
        (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
          (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
            (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
              (sepConj_mono Entails.rfl hmem)))))))))))))))
  exact hcarve.trans (by dsimp only [P_entry]; sep_frame)

/-- info: 'AtomSep.Testing.MonitoredOomDiverge.test_stopMon_diverge_loop_partialStopMon_oom_elf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms test_stopMon_diverge_loop_partialStopMon_oom_elf

end AtomSep.Testing.MonitoredOomDiverge
