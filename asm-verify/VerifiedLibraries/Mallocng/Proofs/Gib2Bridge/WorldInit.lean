/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Process.StaticCarve
import ProofLib.Arm64.Sep.Tactics

/-!
# `.gib2` Static-Carve World Initialization (`VerifiedLibraries.Mallocng.Proofs.Gib2Bridge.WorldInit`)

Reusable whole-ELF initial separation-logic world theorems at `VaGranularity.gib2`
(`130,800` `vaSlotsAt .gib2`) and arbitrary `VaGranularity`, bridging `<stem>_carve_static`
from `elab_static_carve` into `fullStateWorldAt` with or without signal-state resources.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Mallocng.Gib2Bridge

open Arm64 Arm64.Process AtomSep AtomSep.Process

public section

/-- Whole-ELF initial separation-logic world at `VaGranularity.gib2` (`130,800` `vaSlotsAt .gib2`),
    retaining `sigAltStackOwn {}` and dropping `sigActionsOwn`/`sigMaskOwn`/`sigPendingOwn`. -/
@[expose] def WorldInitGib2Ok (elfBytes : List (BitVec 8))
    (LoadedCtx WritableInit : SepProp) : Prop :=
  ∀ {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    {entry phdrVaddr : BitVec 64} {ePhnum : Nat},
    ElfImage.parse elfBytes = .ok img →
    img.entry = entry →
    img.phdrVaddr = phdrVaddr →
    img.phent = 56 →
    img.phnum = ePhnum →
    img.brkStart.toNat ≤ STACK_BASE_MIN →
    inputs.Valid →
    img.loadState inputs = .ok s0 →
    fullStateWorldAt .gib2 s0 ⊢
      |==> (LoadedCtx ∗
            regsOwn (initMachineRegs s0.sp) ∗
            ExecveStackLayout s0.sp inputs phdrVaddr 56 ePhnum entry ∗
            StackBelow s0.sp (s0.sp.toNat - execveStackBaseNat inputs) ∗
            WritableInit ∗
            tpidrOwn .full 0#64 ∗
            brkOwn img.brkStart img.brkStart ∗
            physMem inputs.init.physMemAvail ∗
            fdCredit (FsState.maxOpenFds - 3) ∗
            vaSlotsAt .gib2 130800 ∗
            sigAltStackOwn {} ∗
            stdinStream inputs.stdin ∗
            fdOwn 1#64 .full stdioOutFdEntry ∗
            fdOwn 2#64 .full stdioOutFdEntry ∗
            stdoutStream [] ∗
            stderrStream [] ∗
            fsEntries .full (initFsState inputs).entries)

/-- Construct `WorldInitGib2Ok` directly from `<stem>_carve_static` (dropping unused signal tables). -/
theorem worldInitGib2_of_carve {elfBytes : List (BitVec 8)}
    {LoadedCtx WritableInit : SepProp}
    (hcarve : ∀ {img : ElfImage} {inputs : ProcessInputs} {s0 : State},
      ElfImage.parse elfBytes = .ok img →
      img.loadState inputs = .ok s0 →
      memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
        |==> (LoadedCtx ∗ WritableInit)) :
    WorldInitGib2Ok elfBytes LoadedCtx WritableInit := by
  intro img inputs s0 entry phdrVaddr ePhnum hparse hentry hphdr hphent hphnum hbrk hvalid hload
  have hinit := loadState_world_init_with_sigs_at .gib2 hvalid hbrk hload
  rw [hphdr, hphent, hphnum, hentry] at hinit
  have hsup : VaGranularity.gib2.initSupply = 130800 := rfl
  rw [hsup] at hinit
  refine Entails.trans hinit (bupd_bind ?_)
  refine Entails.trans
    (Q := memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ∗
          (regsOwn (initMachineRegs s0.sp) ∗
           ExecveStackLayout s0.sp inputs phdrVaddr 56 ePhnum entry ∗
           StackBelow s0.sp (s0.sp.toNat - execveStackBaseNat inputs) ∗
           tpidrOwn .full 0#64 ∗
           brkOwn img.brkStart img.brkStart ∗
           physMem inputs.init.physMemAvail ∗
           fdCredit (FsState.maxOpenFds - 3) ∗
           vaSlotsAt .gib2 130800 ∗
           sigAltStackOwn {} ∗
           stdinStream inputs.stdin ∗
           fdOwn 1#64 .full stdioOutFdEntry ∗
           fdOwn 2#64 .full stdioOutFdEntry ∗
           stdoutStream [] ∗
           stderrStream [] ∗
           fsEntries .full (initFsState inputs).entries))
    (by sep_frame) ?_
  refine Entails.trans (sepConj_mono (hcarve hparse hload) Entails.rfl) ?_
  refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
  sep_perm

/-- Construct the full signal-preserving initial world at arbitrary `g : VaGranularity`
    from `<stem>_carve_static`. -/
theorem world_init_with_sigs_of_carve_static_at (g : VaGranularity)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {s0 : State}
    {LoadedCtx WritableInit : SepProp}
    {entry phdrVaddr : BitVec 64} {ePhnum : Nat}
    (hcarve : ElfImage.parse elfBytes = .ok img → img.loadState inputs = .ok s0 →
      memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
        |==> (LoadedCtx ∗ WritableInit))
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hentry : img.entry = entry)
    (hphdr : img.phdrVaddr = phdrVaddr)
    (hphent : img.phent = 56)
    (hphnum : img.phnum = ePhnum)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : inputs.Valid)
    (hload : img.loadState inputs = .ok s0) :
    fullStateWorldAt g s0 ⊢
      |==> (LoadedCtx ∗
            regsOwn (initMachineRegs s0.sp) ∗
            ExecveStackLayout s0.sp inputs phdrVaddr 56 ePhnum entry ∗
            StackBelow s0.sp (s0.sp.toNat - execveStackBaseNat inputs) ∗
            WritableInit ∗
            tpidrOwn .full 0#64 ∗
            brkOwn img.brkStart img.brkStart ∗
            physMem inputs.init.physMemAvail ∗
            fdCredit (FsState.maxOpenFds - 3) ∗
            vaSlotsAt g g.initSupply ∗
            sigActionsOwn (fun _ => {}) ∗
            sigAltStackOwn {} ∗
            sigMaskOwn 0#64 ∗
            sigPendingOwn 0#64 ∗
            stdinStream inputs.stdin ∗
            fdOwn 1#64 .full stdioOutFdEntry ∗
            fdOwn 2#64 .full stdioOutFdEntry ∗
            stdoutStream [] ∗
            stderrStream [] ∗
            fsEntries .full (initFsState inputs).entries) := by
  have hinit := loadState_world_init_with_sigs_at g hvalid hbrk hload
  rw [hphdr, hphent, hphnum, hentry] at hinit
  refine Entails.trans hinit (bupd_bind ?_)
  refine Entails.trans
    (Q := memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ∗
          (regsOwn (initMachineRegs s0.sp) ∗
           ExecveStackLayout s0.sp inputs phdrVaddr 56 ePhnum entry ∗
           StackBelow s0.sp (s0.sp.toNat - execveStackBaseNat inputs) ∗
           tpidrOwn .full 0#64 ∗
           brkOwn img.brkStart img.brkStart ∗
           physMem inputs.init.physMemAvail ∗
           fdCredit (FsState.maxOpenFds - 3) ∗
           vaSlotsAt g g.initSupply ∗
           sigActionsOwn (fun _ => {}) ∗
           sigAltStackOwn {} ∗
           sigMaskOwn 0#64 ∗
           sigPendingOwn 0#64 ∗
           stdinStream inputs.stdin ∗
           fdOwn 1#64 .full stdioOutFdEntry ∗
           fdOwn 2#64 .full stdioOutFdEntry ∗
           stdoutStream [] ∗
           stderrStream [] ∗
           fsEntries .full (initFsState inputs).entries))
    (by sep_perm) ?_
  refine Entails.trans (sepConj_mono (hcarve hparse hload) Entails.rfl) ?_
  refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
  sep_perm

/-- Construct the full signal-preserving initial world at `VaGranularity.gib2`
    (`130,800` `vaSlotsAt .gib2`) from `<stem>_carve_static`. -/
theorem world_init_with_sigs_of_carve_static_gib2 {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {s0 : State}
    {LoadedCtx WritableInit : SepProp}
    {entry phdrVaddr : BitVec 64} {ePhnum : Nat}
    (hcarve : ElfImage.parse elfBytes = .ok img → img.loadState inputs = .ok s0 →
      memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
        |==> (LoadedCtx ∗ WritableInit))
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hentry : img.entry = entry)
    (hphdr : img.phdrVaddr = phdrVaddr)
    (hphent : img.phent = 56)
    (hphnum : img.phnum = ePhnum)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : inputs.Valid)
    (hload : img.loadState inputs = .ok s0) :
    fullStateWorldAt .gib2 s0 ⊢
      |==> (LoadedCtx ∗
            regsOwn (initMachineRegs s0.sp) ∗
            ExecveStackLayout s0.sp inputs phdrVaddr 56 ePhnum entry ∗
            StackBelow s0.sp (s0.sp.toNat - execveStackBaseNat inputs) ∗
            WritableInit ∗
            tpidrOwn .full 0#64 ∗
            brkOwn img.brkStart img.brkStart ∗
            physMem inputs.init.physMemAvail ∗
            fdCredit (FsState.maxOpenFds - 3) ∗
            vaSlotsAt .gib2 130800 ∗
            sigActionsOwn (fun _ => {}) ∗
            sigAltStackOwn {} ∗
            sigMaskOwn 0#64 ∗
            sigPendingOwn 0#64 ∗
            stdinStream inputs.stdin ∗
            fdOwn 1#64 .full stdioOutFdEntry ∗
            fdOwn 2#64 .full stdioOutFdEntry ∗
            stdoutStream [] ∗
            stderrStream [] ∗
            fsEntries .full (initFsState inputs).entries) := by
  simpa [VaGranularity.initSupply] using
    world_init_with_sigs_of_carve_static_at .gib2 hcarve hparse hentry hphdr hphent hphnum hbrk
      hvalid hload

end

end VerifiedLibraries.Mallocng.Gib2Bridge
