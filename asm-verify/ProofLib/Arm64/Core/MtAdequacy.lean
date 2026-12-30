/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Core.MtWp
public import ProofLib.Arm64.Core.MtAdequacyUnified
public import ProofLib.Arm64.Process.MtCompat
import ProofLib.Arm64.Core.Model
import Iris.Algebra.OFE
import Iris.BI.DerivedLaws
import Iris.Instances.UPred.Instance

/-!
# Multi-Threaded & Unified Single-Threaded Adequacy (`ProofLib.Core.MtAdequacy`)

- **Layer / Role**: Internal unified Iris adequacy (`ProofLib:Core`, untrusted).
- **Purpose**: Bridges the unified higher-order Iris logic (`MtIProp`, `mtWp`, `UnifiedExecAt`,
  `SingleExecAt`, `MtExecAt`, `ownMode`) down to both trusted operational semantics:
  1. **Multi-threaded partial correctness** (`mt_adequacy`, `mt_adequacy_unified`,
     `mt_adequacy_stateBase`, `mt_adequacy_fullState`, `mt_elf_loadState_adequacy`,
     `mt_elf_adequacy`) targeting `Arm64.Process.ProcessPartialRunsTo` and
     `Arm64.Process.ElfPartialRunsTo`.
  2. **Single-threaded total correctness** (`mtIProp_to_world_of_authVacuous`,
     `mtIProp_to_world_execAtRaw`, `single_execAt_adequacy_safeRun`, `single_execAt_adequacy`,
     `single_execAt_adequacy_or_stop`, `single_elf_loadState_adequacy`, `single_elf_adequacy`)
     targeting `SafeRun`, `Arm64.Process.SingleProcessRunsTo`, and `Arm64.Process.SingleElfRunsTo`.
-/

set_option autoImplicit false

public section

local stepindex Nat

namespace AtomSep.MtIris

open AsmCore AsmCore.Process Arm64 Arm64.Process
open Iris Iris.OFE Iris.ORA Iris.BI

/-! ## 1. Multi-Threaded Partial-Correctness Adequacy (via `MtAdequacyUnified`) -/

private theorem ownMode_dup (m : ExecMode) {P : MtIProp} :
    iprop(ownMode m ∗ P) ⊢ iprop(ownMode m ∗ (ownMode m ∗ P)) := by
  have hdup : ownMode m ⊢ iprop(ownMode m ∗ ownMode m) :=
    (ownMode_pers m).trans
      ((Iris.BI.persistent_sep_dup (PROP := MtIProp)).mp.trans
        (Iris.BI.sep_mono Iris.BI.intuitionistically_elim Iris.BI.intuitionistically_elim))
  exact (Iris.BI.sep_mono hdup .rfl).trans Iris.BI.sep_assoc.mp

private theorem mtHwMonRel_conc_atTid_of_unknown (ms : GhostMtState) (tid : Tid) {f : MachineFrag}
    (hu : ExclMonAddrUnknownOnly f.hwMon.exclMonAddr)
    (hz : f.hwMon.zvaGranule = none) (hc : f.hwMon.cacheLine = none)
    (hcpu : f.hwMon.cpuBits = none := by rfl) :
    MtHwMonRel .conc ms (atTid tid f) := by
  refine ⟨⟨(mtExclMonAddrUnknownOnly_atTid_iff tid f).mpr hu,
    fun t _ _ => by dsimp only [atTid, toThreadCpu]; split <;> trivial,
    fun t => by dsimp only [atTid, toThreadCpu]; split <;> trivial,
    fun t ⟨_, h⟩ => by dsimp only [atTid, toThreadCpu] at h; split at h <;> cases h⟩, ?_, ?_, ?_⟩
  · intro ag hag; simp [atTid, hz] at hag
  · intro ag hag; simp [atTid, hc] at hag
  · intro ag hag; simp [atTid, hcpu] at hag

/-- **Multi-Threaded ARM64 Iris Adequacy (`mt_adequacy`)**:
    Thin specialization of `MtAdequacyUnified.mt_wp_adequacy_processPartialRunsTo_erased_excl_mode`
    for `mtWp` (`Extra := DefaultExtra`, erased trace, existential exclusive monitor). Supplies
    `ownMode .conc ∗ singleThread (.own 1) ∗ ownMtFrag (atTid mainTid f0)` to the caller. -/
theorem mt_adequacy {s : State} {f0 : MachineFrag} {onExit : ProcessOutcome → Prop}
    {oom : MtState → Prop}
    (hrun : s.status = .Running)
    (hva : UserVaMapped s.mem)
    (hsig : SigStateInvCore s.os)
    (hrel : MachineRelProp s f0)
    (hdisc : TpidrDiscardOnly f0.tpidr)
    (hwp : iprop(ownMode .conc ∗ singleThread (.own 1) ∗ ownMtFrag (atTid mainTid f0)) ⊢
      |={⊤,⊤}=> mtWp onExit mainTid ⊤ s.pc)
    (hmon : ExclMonUnknownOnly f0.exclMon := by first | assumption | trivial)
    (hfpcr : s.fpcr = 0#32 := by first | assumption | rfl)
    (hmov : s.sve.pendingMovprfx = none := by first | assumption | rfl)
    (hhw : MtHwMonRel .conc (GhostMtState.ofSingle s) (atTid mainTid f0) := by
      first
      | assumption
      | exact mtHwMonRel_conc_atTid_of_unknown (GhostMtState.ofSingle s) mainTid trivial rfl rfl) :
    Arm64.Process.ProcessPartialRunsTo Program.pureMem (MtState.ofSingle s) onExit oom := by
  have hhw_valid : ✓ f0.hwMon := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h1 := (mtExclMonAddrUnknownOnly_atTid_iff mainTid f0).mp hhw.1.1
      cases hx : f0.hwMon.exclMonAddr with
      | none => trivial
      | some e => cases e with
        | excl _ => trivial
        | invalid => rw [hx] at h1; exact False.elim h1
    · cases hz : f0.hwMon.zvaGranule with
      | none => trivial
      | some ag =>
        rw [hhw.2.1 ag (by simpa [atTid] using hz)]
        exact Iris.Agree.toAgree_valid
    · cases hc : f0.hwMon.cacheLine with
      | none => trivial
      | some ag =>
        rw [hhw.2.2.1 ag (by simpa [atTid] using hc)]
        exact Iris.Agree.toAgree_valid
    · cases hcb : f0.hwMon.cpuBits with
      | none => trivial
      | some ag =>
        rw [hhw.2.2.2 ag (by simpa [atTid] using hcb)]
        exact Iris.Agree.toAgree_valid
  have hrelU : MtMachineRelProp (GhostMtState.ofSingle s) (atTid mainTid f0) :=
    (mtMachineRelProp_ofSingle_iff s f0).mpr ⟨hrel, exclMonUnknownOnly_valid hmon, hhw_valid⟩
  have hdiscU : MtTpidrDiscardOnly (atTid mainTid f0) :=
    (mtTpidrDiscardOnly_atTid_iff mainTid f0).mpr hdisc
  have hditU : MtDitRel (GhostMtState.ofSingle s) (atTid mainTid f0) := fun t hne => by
    dsimp only [atTid] at hne; split at hne <;> exact False.elim (hne rfl)
  have hmonU : MtExclMonUnknownOnly (atTid mainTid f0) :=
    (mtExclMonUnknownOnly_atTid_iff mainTid f0).mpr hmon
  refine mt_wp_adequacy_processPartialRunsTo_erased_excl_mode (Extra := DefaultExtra)
    (prog := Program.pureMem) (post := onExit) (oom := oom) (tracePost := fun _ _ => True)
    hrun hva hsig hrelU hdiscU hditU ?_ hmonU hfpcr hmov hhw
  have hre : ∀ A B C D E : MtIProp,
      iprop(A ∗ B ∗ C ∗ D ∗ E) ⊢ iprop((A ∗ B ∗ C) ∗ (D ∗ E)) := fun A B C D E => by
    calc iprop(A ∗ B ∗ C ∗ D ∗ E)
        ⊢ iprop((A ∗ B) ∗ (C ∗ (D ∗ E))) := Iris.BI.sep_assoc.mpr
      _ ⊢ iprop(((A ∗ B) ∗ C) ∗ (D ∗ E)) := Iris.BI.sep_assoc.mpr
      _ ⊢ iprop((A ∗ B ∗ C) ∗ (D ∗ E)) := Iris.BI.sep_mono Iris.BI.sep_assoc.mp .rfl
  refine (hre _ _ _ _ _).trans ?_
  refine (Iris.BI.sep_mono hwp .rfl).trans (fupd_frame_r.trans (fupd_mono ?_))
  refine (mtWp_to_wpStop (r := none)).trans ?_
  rw [wpGen_eq]
  refine wpStop_mono (fun ms tr ⟨term, hterm, hex⟩ => ⟨term, hterm, ?_⟩) mainTid ⊤ s.pc
  cases term with
  | exited out => exact ⟨by simpa [exitedOnly] using hex, trivial⟩
  | oom _ => simp [exitedOnly] at hex

/-- Multi-threaded adequacy taking a fancy update to `UnifiedExecAt onExit s.pc mainTid`. -/
theorem mt_adequacy_unified_fupd {s : State} {f0 : MachineFrag} {onExit : ProcessOutcome → Prop}
    {oom : MtState → Prop}
    (hrun : s.status = .Running)
    (hva : UserVaMapped s.mem)
    (hsig : SigStateInvCore s.os)
    (hrel : MachineRelProp s f0)
    (hdisc : TpidrDiscardOnly f0.tpidr)
    (hwp : iprop(ownMode .conc ∗ ownMtFrag (atTid mainTid f0)) ⊢
      |={⊤,⊤}=> UnifiedExecAt onExit s.pc mainTid)
    (hmon : ExclMonUnknownOnly f0.exclMon := by first | assumption | trivial)
    (hfpcr : s.fpcr = 0#32 := by first | assumption | rfl)
    (hmov : s.sve.pendingMovprfx = none := by first | assumption | rfl)
    (hhw : MtHwMonRel .conc (GhostMtState.ofSingle s) (atTid mainTid f0) := by
      first
      | assumption
      | exact mtHwMonRel_conc_atTid_of_unknown (GhostMtState.ofSingle s) mainTid trivial rfl rfl) :
    Arm64.Process.ProcessPartialRunsTo Program.pureMem (MtState.ofSingle s) onExit oom := by
  apply mt_adequacy hrun hva hsig hrel hdisc _ hmon hfpcr hmov hhw
  refine (Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right).trans ?_
  refine (ownMode_dup .conc).trans ?_
  refine (Iris.BI.sep_mono .rfl hwp).trans ?_
  refine fupd_frame_l.trans (fupd_mono ?_)
  rw [← mtExecAt_eq onExit s.pc mainTid]
  exact unifiedExecAt_to_mtExecAt

/-- Multi-threaded adequacy taking `UnifiedExecAt onExit s.pc mainTid` directly. -/
theorem mt_adequacy_unified {s : State} {f0 : MachineFrag} {onExit : ProcessOutcome → Prop}
    {oom : MtState → Prop}
    (hrun : s.status = .Running)
    (hva : UserVaMapped s.mem)
    (hsig : SigStateInvCore s.os)
    (hrel : MachineRelProp s f0)
    (hdisc : TpidrDiscardOnly f0.tpidr)
    (hwp : iprop(ownMode .conc ∗ ownMtFrag (atTid mainTid f0)) ⊢
      UnifiedExecAt onExit s.pc mainTid)
    (hmon : ExclMonUnknownOnly f0.exclMon := by first | assumption | trivial)
    (hfpcr : s.fpcr = 0#32 := by first | assumption | rfl)
    (hmov : s.sve.pendingMovprfx = none := by first | assumption | rfl)
    (hhw : MtHwMonRel .conc (GhostMtState.ofSingle s) (atTid mainTid f0) := by
      first
      | assumption
      | exact mtHwMonRel_conc_atTid_of_unknown (GhostMtState.ofSingle s) mainTid trivial rfl rfl) :
    Arm64.Process.ProcessPartialRunsTo Program.pureMem (MtState.ofSingle s) onExit oom :=
  mt_adequacy_unified_fupd hrun hva hsig hrel hdisc (hwp.trans fupd_intro) hmon hfpcr hmov hhw

/-- Multi-threaded adequacy specialized to `stateBaseFragAtConc g s`. -/
theorem mt_adequacy_stateBaseAt (g : VaGranularity) {s : State} {onExit : ProcessOutcome → Prop}
    {oom : MtState → Prop}
    (hrun : s.status = .Running)
    (hva : UserVaMapped s.mem)
    (hsig : SigStateInvCore s.os)
    (hwp : iprop(ownMode .conc ∗ singleThread (.own 1) ∗ ownMtFrag (atTid mainTid (stateBaseFragAtConc g s))) ⊢
      |={⊤,⊤}=> mtWp onExit mainTid ⊤ s.pc)
    (hstd : s.fs.stdioClosed = 0#3 := by rfl)
    (hfd1 : ∃ d, s.fs.fds 1#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true := by
      exact ⟨stdioOutFd, rfl, rfl, rfl⟩)
    (hfd2 : ∃ d, s.fs.fds 2#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true := by
      exact ⟨stdioOutFd, rfl, rfl, rfl⟩)
    (hcwd : s.fs.cwd = rootInodeId := by rfl)
    (humask : s.fs.umask = 0o022#16 := by rfl)
    (hicache : ∀ a, s.mem.perm a = some Perm.rx → 5 ≤ (s.icache a).rank := by
      intro _ _; exact Nat.le_refl 5)
    (hfpcr : s.fpcr = 0#32 := by first | assumption | rfl)
    (hmov : s.sve.pendingMovprfx = none := by first | assumption | rfl)
    (hofd : FsOfdInv s.fs := by first | exact fsOfdInv_initFsState _ | exact fsOfdInv_empty) :
    Arm64.Process.ProcessPartialRunsTo Program.pureMem (MtState.ofSingle s) onExit oom :=
  mt_adequacy hrun hva hsig (machineRelProp_stateBaseFragAtConc g s hstd hfd1 hfd2 hcwd humask hicache hofd) rfl hwp
    (by unfold stateBaseFragAtConc; rw [stateBaseFragAtCore_eq_struct]; trivial) hfpcr hmov
    (mtHwMonRel_conc_atTid_of_unknown (GhostMtState.ofSingle s) mainTid
      (by unfold stateBaseFragAtConc; rw [stateBaseFragAtCore_eq_struct]; trivial)
      (by unfold stateBaseFragAtConc; rw [stateBaseFragAtCore_eq_struct]; rfl)
      (by unfold stateBaseFragAtConc; rw [stateBaseFragAtCore_eq_struct]; rfl))

/-- Multi-threaded adequacy specialized to `stateBaseFragConc s` (default `.gib64` granularity). -/
theorem mt_adequacy_stateBase {s : State} {onExit : ProcessOutcome → Prop}
    {oom : MtState → Prop}
    (hrun : s.status = .Running)
    (hva : UserVaMapped s.mem)
    (hsig : SigStateInvCore s.os)
    (hwp : iprop(ownMode .conc ∗ singleThread (.own 1) ∗ ownMtFrag (atTid mainTid (stateBaseFragConc s))) ⊢
      |={⊤,⊤}=> mtWp onExit mainTid ⊤ s.pc)
    (hstd : s.fs.stdioClosed = 0#3 := by rfl)
    (hfd1 : ∃ d, s.fs.fds 1#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true := by
      exact ⟨stdioOutFd, rfl, rfl, rfl⟩)
    (hfd2 : ∃ d, s.fs.fds 2#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true := by
      exact ⟨stdioOutFd, rfl, rfl, rfl⟩)
    (hcwd : s.fs.cwd = rootInodeId := by rfl)
    (humask : s.fs.umask = 0o022#16 := by rfl)
    (hicache : ∀ a, s.mem.perm a = some Perm.rx → 5 ≤ (s.icache a).rank := by
      intro _ _; exact Nat.le_refl 5)
    (hfpcr : s.fpcr = 0#32 := by first | assumption | rfl)
    (hmov : s.sve.pendingMovprfx = none := by first | assumption | rfl)
    (hofd : FsOfdInv s.fs := by first | exact fsOfdInv_initFsState _ | exact fsOfdInv_empty) :
    Arm64.Process.ProcessPartialRunsTo Program.pureMem (MtState.ofSingle s) onExit oom :=
  mt_adequacy_stateBaseAt .gib64 hrun hva hsig hwp hstd hfd1 hfd2 hcwd humask hicache hfpcr hmov hofd

/-- Multi-threaded adequacy specialized to `stateBaseFragConc s` with `UnifiedExecAt`. -/
theorem mt_adequacy_stateBase_unified {s : State} {onExit : ProcessOutcome → Prop}
    {oom : MtState → Prop}
    (hrun : s.status = .Running)
    (hva : UserVaMapped s.mem)
    (hsig : SigStateInvCore s.os)
    (hwp : iprop(ownMode .conc ∗ ownMtFrag (atTid mainTid (stateBaseFragConc s))) ⊢
      UnifiedExecAt onExit s.pc mainTid)
    (hstd : s.fs.stdioClosed = 0#3 := by rfl)
    (hfd1 : ∃ d, s.fs.fds 1#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true := by
      exact ⟨stdioOutFd, rfl, rfl, rfl⟩)
    (hfd2 : ∃ d, s.fs.fds 2#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true := by
      exact ⟨stdioOutFd, rfl, rfl, rfl⟩)
    (hcwd : s.fs.cwd = rootInodeId := by rfl)
    (humask : s.fs.umask = 0o022#16 := by rfl)
    (hicache : ∀ a, s.mem.perm a = some Perm.rx → 5 ≤ (s.icache a).rank := by
      intro _ _; exact Nat.le_refl 5)
    (hfpcr : s.fpcr = 0#32 := by first | assumption | rfl)
    (hmov : s.sve.pendingMovprfx = none := by first | assumption | rfl)
    (hofd : FsOfdInv s.fs := by first | exact fsOfdInv_initFsState _ | exact fsOfdInv_empty) :
    Arm64.Process.ProcessPartialRunsTo Program.pureMem (MtState.ofSingle s) onExit oom :=
  mt_adequacy_unified hrun hva hsig
    (machineRelProp_stateBaseFragAtConc .gib64 s hstd hfd1 hfd2 hcwd humask hicache hofd) rfl hwp
    (by unfold stateBaseFragAtConc; rw [stateBaseFragAtCore_eq_struct]; trivial) hfpcr hmov
    (mtHwMonRel_conc_atTid_of_unknown (GhostMtState.ofSingle s) mainTid
      (by unfold stateBaseFragAtConc; rw [stateBaseFragAtCore_eq_struct]; trivial)
      (by unfold stateBaseFragAtConc; rw [stateBaseFragAtCore_eq_struct]; rfl)
      (by unfold stateBaseFragAtConc; rw [stateBaseFragAtCore_eq_struct]; rfl))

/-- Multi-threaded adequacy specialized to `fullStateFragAtConc g s`. -/
theorem mt_adequacy_fullStateAt (g : VaGranularity) {s : State} {onExit : ProcessOutcome → Prop}
    {oom : MtState → Prop}
    (hrun : s.status = .Running)
    (hva : UserVaMapped s.mem)
    (hsig : SigStateInvCore s.os)
    (hfd0 : s.fs.fds 0#64 = some (stdioStdinFd 0))
    (hfd1 : s.fs.fds 1#64 = some stdioOutFd)
    (hfd2 : s.fs.fds 2#64 = some stdioOutFd)
    (hwp : iprop(ownMode .conc ∗ singleThread (.own 1) ∗ ownMtFrag (atTid mainTid (fullStateFragAtConc g s))) ⊢
      |={⊤,⊤}=> mtWp onExit mainTid ⊤ s.pc)
    (hstd : s.fs.stdioClosed = 0#3 := by rfl)
    (hpos : s.fs.stdinPos = 0 := by rfl)
    (hq : s.fs.stdinQueue = [] := by rfl)
    (hcwd : s.fs.cwd = rootInodeId := by rfl)
    (humask : s.fs.umask = 0o022#16 := by rfl)
    (hicache : ∀ a, s.mem.perm a = some Perm.rx → 5 ≤ (s.icache a).rank := by
      intro _ _; exact Nat.le_refl 5)
    (hfpcr : s.fpcr = 0#32 := by first | assumption | rfl)
    (hmov : s.sve.pendingMovprfx = none := by first | assumption | rfl)
    (hofd : FsOfdInv s.fs := by first | exact fsOfdInv_initFsState _ | exact fsOfdInv_empty) :
    Arm64.Process.ProcessPartialRunsTo Program.pureMem (MtState.ofSingle s) onExit oom :=
  mt_adequacy hrun hva hsig
    (machineRelProp_fullStateFragAtConc g hfd0 hfd1 hfd2 hstd hpos hq hcwd humask hicache hofd) rfl hwp
    (by unfold fullStateFragAtConc; rw [fullStateFragAtCore_eq_struct]; trivial) hfpcr hmov
    (mtHwMonRel_conc_atTid_of_unknown (GhostMtState.ofSingle s) mainTid
      (by unfold fullStateFragAtConc; rw [fullStateFragAtCore_eq_struct]; trivial)
      (by unfold fullStateFragAtConc; rw [fullStateFragAtCore_eq_struct]; rfl)
      (by unfold fullStateFragAtConc; rw [fullStateFragAtCore_eq_struct]; rfl))

/-- Multi-threaded adequacy specialized to `fullStateFragConc s` (default `.gib64` granularity). -/
theorem mt_adequacy_fullState {s : State} {onExit : ProcessOutcome → Prop}
    {oom : MtState → Prop}
    (hrun : s.status = .Running)
    (hva : UserVaMapped s.mem)
    (hsig : SigStateInvCore s.os)
    (hfd0 : s.fs.fds 0#64 = some (stdioStdinFd 0))
    (hfd1 : s.fs.fds 1#64 = some stdioOutFd)
    (hfd2 : s.fs.fds 2#64 = some stdioOutFd)
    (hwp : iprop(ownMode .conc ∗ singleThread (.own 1) ∗ ownMtFrag (atTid mainTid (fullStateFragConc s))) ⊢
      |={⊤,⊤}=> mtWp onExit mainTid ⊤ s.pc)
    (hstd : s.fs.stdioClosed = 0#3 := by rfl)
    (hpos : s.fs.stdinPos = 0 := by rfl)
    (hq : s.fs.stdinQueue = [] := by rfl)
    (hcwd : s.fs.cwd = rootInodeId := by rfl)
    (humask : s.fs.umask = 0o022#16 := by rfl)
    (hicache : ∀ a, s.mem.perm a = some Perm.rx → 5 ≤ (s.icache a).rank := by
      intro _ _; exact Nat.le_refl 5)
    (hfpcr : s.fpcr = 0#32 := by first | assumption | rfl)
    (hmov : s.sve.pendingMovprfx = none := by first | assumption | rfl)
    (hofd : FsOfdInv s.fs := by first | exact fsOfdInv_initFsState _ | exact fsOfdInv_empty) :
    Arm64.Process.ProcessPartialRunsTo Program.pureMem (MtState.ofSingle s) onExit oom :=
  mt_adequacy_fullStateAt .gib64 hrun hva hsig hfd0 hfd1 hfd2 hwp hstd hpos hq hcwd humask hicache hfpcr hmov hofd

/-- Multi-threaded adequacy specialized to `fullStateFragConc s` with `UnifiedExecAt`. -/
theorem mt_adequacy_fullState_unified {s : State} {onExit : ProcessOutcome → Prop}
    {oom : MtState → Prop}
    (hrun : s.status = .Running)
    (hva : UserVaMapped s.mem)
    (hsig : SigStateInvCore s.os)
    (hfd0 : s.fs.fds 0#64 = some (stdioStdinFd 0))
    (hfd1 : s.fs.fds 1#64 = some stdioOutFd)
    (hfd2 : s.fs.fds 2#64 = some stdioOutFd)
    (hwp : iprop(ownMode .conc ∗ ownMtFrag (atTid mainTid (fullStateFragConc s))) ⊢
      UnifiedExecAt onExit s.pc mainTid)
    (hstd : s.fs.stdioClosed = 0#3 := by rfl)
    (hpos : s.fs.stdinPos = 0 := by rfl)
    (hq : s.fs.stdinQueue = [] := by rfl)
    (hcwd : s.fs.cwd = rootInodeId := by rfl)
    (humask : s.fs.umask = 0o022#16 := by rfl)
    (hicache : ∀ a, s.mem.perm a = some Perm.rx → 5 ≤ (s.icache a).rank := by
      intro _ _; exact Nat.le_refl 5)
    (hfpcr : s.fpcr = 0#32 := by first | assumption | rfl)
    (hmov : s.sve.pendingMovprfx = none := by first | assumption | rfl)
    (hofd : FsOfdInv s.fs := by first | exact fsOfdInv_initFsState _ | exact fsOfdInv_empty) :
    Arm64.Process.ProcessPartialRunsTo Program.pureMem (MtState.ofSingle s) onExit oom :=
  mt_adequacy_unified hrun hva hsig
    (machineRelProp_fullStateFragAtConc .gib64 hfd0 hfd1 hfd2 hstd hpos hq hcwd humask hicache hofd) rfl hwp
    (by unfold fullStateFragAtConc; rw [fullStateFragAtCore_eq_struct]; trivial)
    hfpcr hmov
    (mtHwMonRel_conc_atTid_of_unknown (GhostMtState.ofSingle s) mainTid
      (by unfold fullStateFragAtConc; rw [fullStateFragAtCore_eq_struct]; trivial)
      (by unfold fullStateFragAtConc; rw [fullStateFragAtCore_eq_struct]; rfl)
      (by unfold fullStateFragAtConc; rw [fullStateFragAtCore_eq_struct]; rfl)
      (by unfold fullStateFragAtConc; rw [fullStateFragAtCore_eq_struct]; rfl))

/-- Multi-threaded adequacy for a loaded ELF image (`img.loadState inputs cpu = .ok s0`) at VA
    granularity `g`. -/
theorem mt_elf_loadState_adequacy_at (g : VaGranularity) {img : ElfImage}
    {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : State} {onExit : ProcessOutcome → Prop}
    {oom : MtState → Prop}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hrlim : inputs.init.rlimits = {})
    (hload : img.loadState inputs cpu = .ok s0)
    (hwp : iprop(ownMode .conc ∗ singleThread (.own 1) ∗ ownMtFrag (atTid mainTid (fullStateFragAtConc g s0))) ⊢
      |={⊤,⊤}=> mtWp onExit mainTid ⊤ img.entry) :
    Arm64.Process.ProcessPartialRunsTo Program.pureMem (MtState.ofSingle s0) onExit oom := by
  obtain ⟨hrun, hpc, hfs, _⟩ := loadState_status_and_fs hload
  rw [← hpc] at hwp
  refine mt_adequacy_fullStateAt g hrun (loadState_userVaMapped htop hload)
    (loadState_sigStateInv hrlim hload) ?_ ?_ ?_ hwp ?_ ?_ ?_
    (by rw [hfs]; exact initFsState_cwd inputs)
    (by rw [hfs]; exact initFsState_umask inputs)
    (by intro a _; rw [loadState_icache hload]; exact Nat.le_refl 5)
    (loadState_fpcr hload) (loadState_pendingMovprfx hload)
    (by rw [hfs]; exact fsOfdInv_initFsState inputs)
  · rw [hfs, initFsState_fds]; rfl
  · rw [hfs, initFsState_fds]; rfl
  · rw [hfs, initFsState_fds]; rfl
  · rw [hfs]; rfl
  · rw [hfs]; rfl
  · rw [hfs]; rfl

/-- Multi-threaded adequacy for a loaded ELF image (default `.gib64` granularity). -/
theorem mt_elf_loadState_adequacy {img : ElfImage} {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : State}
    {onExit : ProcessOutcome → Prop} {oom : MtState → Prop}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hrlim : inputs.init.rlimits = {})
    (hload : img.loadState inputs cpu = .ok s0)
    (hwp : iprop(ownMode .conc ∗ singleThread (.own 1) ∗ ownMtFrag (atTid mainTid (fullStateFragConc s0))) ⊢
      |={⊤,⊤}=> mtWp onExit mainTid ⊤ img.entry) :
    Arm64.Process.ProcessPartialRunsTo Program.pureMem (MtState.ofSingle s0) onExit oom :=
  mt_elf_loadState_adequacy_at .gib64 htop hrlim hload hwp

/-- Multi-threaded adequacy for a loaded ELF image taking `UnifiedExecAt`. -/
theorem mt_elf_loadState_adequacy_unified {img : ElfImage} {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : State}
    {onExit : ProcessOutcome → Prop} {oom : MtState → Prop}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hrlim : inputs.init.rlimits = {})
    (hload : img.loadState inputs cpu = .ok s0)
    (hwp : iprop(ownMode .conc ∗ ownMtFrag (atTid mainTid (fullStateFragConc s0))) ⊢
      UnifiedExecAt onExit img.entry mainTid) :
    Arm64.Process.ProcessPartialRunsTo Program.pureMem (MtState.ofSingle s0) onExit oom := by
  refine mt_elf_loadState_adequacy htop hrlim hload ?_
  refine (Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right).trans ?_
  refine (ownMode_dup .conc).trans ((Iris.BI.sep_mono .rfl hwp).trans ?_)
  rw [← mtExecAt_eq onExit img.entry mainTid]
  exact unifiedExecAt_to_mtExecAt.trans fupd_intro

/-- **Whole-Binary Multi-Threaded ELF Adequacy (`mt_elf_adequacy_at`)**:
    Lifts `mt_elf_loadState_adequacy_at` directly to `Arm64.Process.ElfPartialRunsTo`. -/
theorem mt_elf_adequacy_at (g : VaGranularity) {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → MtState → Prop}
    {cpuPre : CpuProfile → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hrun : ∀ cpu, cpuPre cpu → ∀ inputs, pre inputs → cpu.AuxvConsistent inputs.init.auxv →
      inputs.init.stackTop.toNat ≤ USER_VA_LIMIT ∧
      inputs.init.rlimits = {} ∧
      ∃ s0, img.loadState inputs cpu = .ok s0 ∧
        (iprop(ownMode .conc ∗ singleThread (.own 1) ∗ ownMtFrag (atTid mainTid (fullStateFragAtConc g s0))) ⊢
          |={⊤,⊤}=> mtWp (post inputs) mainTid ⊤ img.entry)) :
    Arm64.Process.ElfPartialRunsTo elfBytes pre post oom Program.pureMem (cpuPre := cpuPre) := by
  refine ⟨img, hparse, fun cpu hcpu inputs hpre hauxv => ?_⟩
  obtain ⟨htop, hrlim, s0, hload, hwp⟩ := hrun cpu hcpu inputs hpre hauxv
  exact ⟨s0, hload, mt_elf_loadState_adequacy_at g htop hrlim hload hwp⟩

/-- **Whole-Binary Multi-Threaded ELF Adequacy (`mt_elf_adequacy`)** at default `.gib64`
    granularity. -/
theorem mt_elf_adequacy {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → MtState → Prop}
    {cpuPre : CpuProfile → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hrun : ∀ cpu, cpuPre cpu → ∀ inputs, pre inputs → cpu.AuxvConsistent inputs.init.auxv →
      inputs.init.stackTop.toNat ≤ USER_VA_LIMIT ∧
      inputs.init.rlimits = {} ∧
      ∃ s0, img.loadState inputs cpu = .ok s0 ∧
        (iprop(ownMode .conc ∗ singleThread (.own 1) ∗ ownMtFrag (atTid mainTid (fullStateFragConc s0))) ⊢
          |={⊤,⊤}=> mtWp (post inputs) mainTid ⊤ img.entry)) :
    Arm64.Process.ElfPartialRunsTo elfBytes pre post oom Program.pureMem (cpuPre := cpuPre) :=
  mt_elf_adequacy_at .gib64 hparse hrun

/-- Whole-binary multi-threaded ELF adequacy taking `UnifiedExecAt`. -/
theorem mt_elf_adequacy_unified {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → MtState → Prop}
    {cpuPre : CpuProfile → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hrun : ∀ cpu, cpuPre cpu → ∀ inputs, pre inputs → cpu.AuxvConsistent inputs.init.auxv →
      inputs.init.stackTop.toNat ≤ USER_VA_LIMIT ∧
      inputs.init.rlimits = {} ∧
      ∃ s0, img.loadState inputs cpu = .ok s0 ∧
        (iprop(ownMode .conc ∗ ownMtFrag (atTid mainTid (fullStateFragConc s0))) ⊢
          UnifiedExecAt (post inputs) img.entry mainTid)) :
    Arm64.Process.ElfPartialRunsTo elfBytes pre post oom Program.pureMem (cpuPre := cpuPre) := by
  refine mt_elf_adequacy hparse fun cpu hcpu inputs hpre hauxv => ?_
  obtain ⟨htop, hrlim, s0, hload, hwp⟩ := hrun cpu hcpu inputs hpre hauxv
  refine ⟨htop, hrlim, s0, hload, ?_⟩
  refine (Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right).trans ?_
  refine (ownMode_dup .conc).trans ((Iris.BI.sep_mono .rfl hwp).trans ?_)
  rw [← mtExecAt_eq (post inputs) img.entry mainTid]
  exact unifiedExecAt_to_mtExecAt.trans fupd_intro

/-! ## 4. Single-Threaded Total-Correctness Adequacy (`single_execAt_adequacy`) -/

private def embedSingleWorld (w : WorldUR) : IResUR Arm64MtGF :=
  resAt 2 MachineGName (◯V (atTid mainTid w.1.frag) : MtMachineUR) •
  (resAt 3 StopTraceGName w.2.1 •
   resAt 4 GhostGName w.2.2)

private theorem embedSingleWorld_proj (w : WorldUR) (hno : w.1.auth = none) :
    projTidWorld mainTid (embedSingleWorld w) = w := by
  have h2 : getUCMRASlot 2 MachineGName (embedSingleWorld w) =
      (◯V (atTid mainTid w.1.frag) : MtMachineUR) := by
    have hlk : ((embedSingleWorld w) 2).car MachineGName =
        some (◯V (atTid mainTid w.1.frag) : MtMachineUR) := by
      have hne3 : (2 : GType) ≠ 3 := by decide
      have hne4 : (2 : GType) ≠ 4 := by decide
      change ((resAt 2 MachineGName (◯V (atTid mainTid w.1.frag) : MtMachineUR) 2).car MachineGName) •
        (((resAt 3 StopTraceGName w.2.1 2).car MachineGName) •
         ((resAt 4 GhostGName w.2.2 2).car MachineGName)) = _
      simp only [resAt, hne3, hne4, ↓reduceDIte, GenMap.singleton_map_in, GenMap.empty_map_lookup]
      rfl
    unfold getUCMRASlot
    rw [hlk]
  have h3 : getUCMRASlot 3 StopTraceGName (embedSingleWorld w) = w.2.1 := by
    have hlk : ((embedSingleWorld w) 3).car StopTraceGName = some w.2.1 := by
      have hne2 : (3 : GType) ≠ 2 := by decide
      have hne4 : (3 : GType) ≠ 4 := by decide
      change ((resAt 2 MachineGName (◯V (atTid mainTid w.1.frag) : MtMachineUR) 3).car StopTraceGName) •
        (((resAt 3 StopTraceGName w.2.1 3).car StopTraceGName) •
         ((resAt 4 GhostGName w.2.2 3).car StopTraceGName)) = _
      simp only [resAt, hne2, hne4, ↓reduceDIte, GenMap.singleton_map_in, GenMap.empty_map_lookup]
      rfl
    unfold getUCMRASlot
    rw [hlk]
  have h4 : getUCMRASlot 4 GhostGName (embedSingleWorld w) = w.2.2 := by
    have hlk : ((embedSingleWorld w) 4).car GhostGName = some w.2.2 := by
      have hne2 : (4 : GType) ≠ 2 := by decide
      have hne3 : (4 : GType) ≠ 3 := by decide
      change ((resAt 2 MachineGName (◯V (atTid mainTid w.1.frag) : MtMachineUR) 4).car GhostGName) •
        (((resAt 3 StopTraceGName w.2.1 4).car GhostGName) •
         ((resAt 4 GhostGName w.2.2 4).car GhostGName)) = _
      simp only [resAt, hne2, hne3, ↓reduceDIte, GenMap.singleton_map_in, GenMap.empty_map_lookup]
      rfl
    unfold getUCMRASlot
    rw [hlk]
  rw [projTidWorld_eq, h2, h3, h4, projTidMachine_frag, projectTid_atTid]
  apply Prod.ext
  · rcases w with ⟨⟨wa, wf⟩, st, g⟩
    simp only at hno ⊢
    subst hno
    rfl
  · rfl

private theorem embedSingleWorld_with_total_validN {n : Nat} {w : WorldUR}
    (hv : ✓{n} w) (hno : w.1.auth = none) :
    ✓{n} (resAt 5 ModeGName (some (Iris.toAgree (DiscreteVal.mk ExecMode.total))) •
          embedSingleWorld w) := by
  have hv_m : ✓{n} (◯V (atTid mainTid w.1.frag) : MtMachineUR) := by
    have hv1 : ✓{n} w.1 := hv.1
    cases hw1 : w.1 with
    | mk ma mf =>
      rw [hw1] at hv1 hno
      simp only at hno
      subst hno
      obtain ⟨⟨⟨st, allowOom, mon⟩⟩, hva, hsig, hinv, hrel, hmon, hhw⟩ := hv1
      let msMon : GhostMtState := GhostMtState.ofSingle st
      have hsig_mon : MtSigStateInv msMon :=
        (mtSigStateInv_ofSingle_iff st).mpr hsig
      have hrel_mon : MtMachineRelPropOom allowOom msMon (atTid mainTid mf) :=
        (mtMachineRelPropOom_ofSingle_iff allowOom st mf).mpr
          ⟨hrel, exclMonOptRel_valid hmon, hwMonRel_valid arm64LinuxCpuView hhw⟩
      have hexcl_mon : MtModeExclMonRel (.totalMon [(mainTid, mon)]) msMon (atTid mainTid mf) := by
        intro t
        by_cases ht : t = mainTid
        · subst ht
          simpa [atTid, toThreadCpu] using hmon
        · have hne : (mainTid == t) = false := by
            cases h : (mainTid == t) with
            | false => rfl
            | true => exact absurd (eq_of_beq h).symm ht
          simp only [List.find?, hne, atTid]
          intro ts _
          have hne2 : (t == mainTid) = false := by
            cases h : (t == mainTid) with
            | false => rfl
            | true => exact absurd (eq_of_beq h) ht
          simp [hne2, ExclMonOptRel]
      have hfpcr_mon : MtFpcrInv msMon :=
        (mtFpcrInv_ofSingle_iff st).mpr hinv.1
      have hmov_mon : MtMovprfxInv msMon :=
        (mtMovprfxInv_ofSingle_iff st).mpr hinv.2
      have hhw_mon : MtHwMonRel (.totalMon [(mainTid, mon)]) msMon (atTid mainTid mf) := by
        refine ⟨⟨fun t ts hts => ?_, fun t => by dsimp only [atTid, toThreadCpu]; split <;> trivial⟩,
          hhw.2.1, hhw.2.2⟩
        simp only [msMon, GhostMtState.threads_ofSingle] at hts
        split at hts
        · rename_i hbeq
          have ht : t = mainTid := eq_of_beq hbeq
          subst ht
          cases hts
          simpa [atTid, toThreadCpu, ThreadState.ofSingle, arm64LinuxCpuView] using hhw.1
        · cases hts
      refine ⟨DiscreteVal.mk (ExecMode.totalMon [(mainTid, mon)], allowOom, msMon),
        hva, hsig_mon, hrel_mon, (fun hc => nomatch hc), (fun _ => hexcl_mon),
        hfpcr_mon, hmov_mon, hhw_mon⟩
  intro j k
  change ✓{n}
    (((resAt (Extra := DefaultExtra) 5 ModeGName (some (Iris.toAgree (DiscreteVal.mk ExecMode.total))) j).car k) •
     (((resAt (Extra := DefaultExtra) 2 MachineGName (◯V (atTid mainTid w.1.frag) : MtMachineUR) j).car k) •
      (((resAt (Extra := DefaultExtra) 3 StopTraceGName w.2.1 j).car k) •
       ((resAt (Extra := DefaultExtra) 4 GhostGName w.2.2 j).car k))))
  by_cases hj5 : j = 5
  · subst hj5
    have hne2 : (5 : GType) ≠ 2 := by decide
    have hne3 : (5 : GType) ≠ 3 := by decide
    have hne4 : (5 : GType) ≠ 4 := by decide
    simp only [resAt, hne2, hne3, hne4, ↓reduceDIte, GenMap.empty_map_lookup]
    by_cases hk : k = ModeGName
    · subst hk
      simp only [GenMap.singleton_map_in]
      exact Iris.Agree.toAgree_validN (n := n) (a := DiscreteVal.mk ExecMode.total)
    · simp only [GenMap.singleton_map_none hk]; trivial
  · by_cases hj2 : j = 2
    · subst hj2
      have hne3 : (2 : GType) ≠ 3 := by decide
      have hne4 : (2 : GType) ≠ 4 := by decide
      have hne5 : (2 : GType) ≠ 5 := by decide
      simp only [resAt, hne3, hne4, hne5, ↓reduceDIte, GenMap.empty_map_lookup]
      by_cases hk : k = MachineGName
      · subst hk
        simp only [GenMap.singleton_map_in]
        exact hv_m
      · simp only [GenMap.singleton_map_none hk]; trivial
    · by_cases hj3 : j = 3
      · subst hj3
        have hne2 : (3 : GType) ≠ 2 := by decide
        have hne4 : (3 : GType) ≠ 4 := by decide
        have hne5 : (3 : GType) ≠ 5 := by decide
        simp only [resAt, hne2, hne4, hne5, ↓reduceDIte, GenMap.empty_map_lookup]
        by_cases hk : k = StopTraceGName
        · subst hk
          simp only [GenMap.singleton_map_in]
          exact hv.2.1
        · simp only [GenMap.singleton_map_none hk]; trivial
      · by_cases hj4 : j = 4
        · subst hj4
          have hne2 : (4 : GType) ≠ 2 := by decide
          have hne3 : (4 : GType) ≠ 3 := by decide
          have hne5 : (4 : GType) ≠ 5 := by decide
          simp only [resAt, hne2, hne3, hne5, ↓reduceDIte, GenMap.empty_map_lookup]
          by_cases hk : k = GhostGName
          · subst hk
            simp only [GenMap.singleton_map_in]
            exact hv.2.2
          · simp only [GenMap.singleton_map_none hk]; trivial
        · simp only [resAt, hj5, hj2, hj3, hj4, ↓reduceDIte, GenMap.empty_map_lookup]
          trivial

private theorem projTidWorld_mode_unit (tid : Tid) (m : ExecMode) :
    projTidWorld tid (resAt (Extra := DefaultExtra) 5 ModeGName (some (Iris.toAgree (DiscreteVal.mk m)))) = UORA.unit := by
  have h2 : getUCMRASlot (Extra := DefaultExtra) 2 MachineGName
      (resAt (Extra := DefaultExtra) 5 ModeGName (some (Iris.toAgree (DiscreteVal.mk m)))) = UORA.unit := by
    unfold getUCMRASlot
    have hne : (2 : GType) ≠ 5 := by decide
    simp [resAt, hne, GenMap.empty_map_lookup]
  have h3 : getUCMRASlot (Extra := DefaultExtra) 3 StopTraceGName
      (resAt (Extra := DefaultExtra) 5 ModeGName (some (Iris.toAgree (DiscreteVal.mk m)))) = UORA.unit := by
    unfold getUCMRASlot
    have hne : (3 : GType) ≠ 5 := by decide
    simp [resAt, hne, GenMap.empty_map_lookup]
  have h4 : getUCMRASlot (Extra := DefaultExtra) 4 GhostGName
      (resAt (Extra := DefaultExtra) 5 ModeGName (some (Iris.toAgree (DiscreteVal.mk m)))) = UORA.unit := by
    unfold getUCMRASlot
    have hne : (4 : GType) ≠ 5 := by decide
    simp [resAt, hne, GenMap.empty_map_lookup]
  rw [projTidWorld_eq, h2, h3, h4, projTidMachine_unit]
  rfl

/-- General single-threaded extraction bridge: for any `AuthVacuous` target `Q : Iris.UPred WorldUR`
    (such as `ExecAtRaw` or `ExecAtEffRaw`), an `MtIProp` entailment under `ownMode .total`
    descends directly to a `WorldUR` entailment `P ⊢ Q`. -/
theorem mtIProp_to_world_of_authVacuous {P Q : Iris.UPred WorldUR}
    (hvac : AuthVacuous Q)
    (h : (iprop(ownMode .total ∗ liftTidUPred mainTid P) : MtIProp) ⊢ liftTidUPred mainTid Q) :
    P ⊢ Q := by
  intro n w hP
  by_cases hauth : w.val.1.auth = none
  · let rMode : IResUR Arm64MtGF := resAt (Extra := DefaultExtra) 5 ModeGName (some (Iris.toAgree (DiscreteVal.mk ExecMode.total)))
    let rWorld := embedSingleWorld w.val
    let r := rMode • rWorld
    have hv_r : ✓{n} r := embedSingleWorld_with_total_validN w.property hauth
    have hproj_r : projTidWorld mainTid r = w.val := by
      rw [projTidWorld_op, projTidWorld_mode_unit, UORA.unit_left_id]
      exact embedSingleWorld_proj w.val hauth
    have hpre : iprop(ownMode .total ∗ liftTidUPred mainTid P) n ⟨r, hv_r⟩ := by
      refine ⟨rMode, rWorld, ORA.ordN_refl _, ?_, ?_⟩
      · exact ownM_resAt_to_ownUCMRA 5 ModeGName _ n ⟨rMode, ORA.validN_op_left hv_r⟩
          (ORA.ordN_refl _)
      · rw [liftTidUPred_holds_iff]
        have hpw : projTidWorld mainTid rWorld = w.val := embedSingleWorld_proj w.val hauth
        exact P.mono hP (ORA.ordN_of_dist (OFE.Dist.of_eq hpw.symm)) (Nat.le_refl n)
    have hQ := h n ⟨r, hv_r⟩ hpre
    rw [liftTidUPred_holds_iff] at hQ
    exact Q.mono hQ (ORA.ordN_of_dist (OFE.Dist.of_eq hproj_r)) (Nat.le_refl n)
  · exact (authVacuous_iff Q).mp hvac n w hauth

/-- Descend a `UnifiedExecAt` entailment under `ownMode .total` directly to single-threaded
    `P ⊢ ExecAtRawArm64 onExit pc`. -/
theorem mtIProp_to_world_execAtRaw {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : Iris.UPred WorldUR}
    (h : iprop(ownMode .total ∗ liftTidUPred mainTid P) ⊢ UnifiedExecAt onExit pc mainTid) :
    P ⊢ ExecAtRawArm64 onExit pc := by
  apply mtIProp_to_world_of_authVacuous (authVacuous_execAtRaw onExit pc)
  refine (ownMode_dup .total).trans ((Iris.BI.sep_mono .rfl h).trans (unifiedExecAt_to_singleExecAt.trans ?_))
  rw [singleExecAt_eq]
  exact (Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono .rfl (Iris.BI.pure_intro rfl))).trans
    (Iris.BI.wand_elim .rfl)

private theorem single_steps_to_stepsN {prog : Program} {s1 s2 : State} (h : Steps prog s1 s2) :
    ∃ k : Nat, StepsNCore singleArm64Machine prog k s1 s2 := by
  induction h with
  | refl s => exact ⟨0, StepsNCore.zero (M := singleArm64Machine) s⟩
  | step h1 _ ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, StepsNCore.succ (M := singleArm64Machine) h1 hk⟩

private abbrev singleArm64MachineOpLaws : MachineOpLaws singleArm64Machine where
  stepEffects := Arm64.stepEffects
  step_status_running := step_status_running
  steps_refl := fun s => .refl s
  steps_step := fun h1 h2 => .step h1 h2
  steps_to_stepsN := single_steps_to_stepsN
  stepsTrace_refl := fun s => .refl s
  stepsTrace_step := fun h1 h2 => .step h1 h2
  stepsTrace_ind := @fun _ P hrefl hstep _ _ _ h =>
    Arm64.StepsTrace.rec (motive := fun a b tr _ => P a b tr)
      hrefl (fun h1 h2 ih => hstep _ _ _ _ h1 h2 ih) h
  stepReachesTrace_here := fun h => .here h
  stepReachesTrace_step := fun hr hp hn => .step hr hp hn
  stepReachesTrace_ind := @fun _ _ P hhere hstep _ _ h =>
    Arm64.StepReachesTrace.rec (motive := fun s tr _ => P s tr)
      (fun hd => hhere _ _ hd) (fun hr hp hn ih => hstep _ _ hr hp hn ih) h

private abbrev singleArm64ModelArch : LinuxModelArch singleArm64Machine MachineRegs RegWidth where
  view := arm64LinuxCpuView
  statePc := fun s => s.pc
  stateDit := fun s => s.dit
  exclMonReady := arm64ExclMonReady Program.pureMem
  exclMonNext := arm64ExclMonNext Program.pureMem
  opLaws := singleArm64MachineOpLaws
  step_exists_of_running := step_pureMem_exists_of_running

/-- Single-threaded `SafeRun` adequacy from `UnifiedExecAt`. -/
theorem single_execAt_adequacy_safeRun {onExit : ProcessOutcome → Prop} {s0 : State}
    {entryPc : BitVec 64} {f0 : MachineFrag}
    (hrun : s0.status = .Running)
    (hpc : s0.pc = entryPc)
    (hva : UserVaMapped s0.mem)
    (hrel : MachineRelProp s0 f0)
    (hexec : iprop(ownMode .total ∗ ownMtFrag (atTid mainTid f0)) ⊢
      UnifiedExecAt onExit entryPc mainTid)
    (hsig : SigStateInv s0 := by decide)
    (hmon : ExclMonOptRel false f0.exclMon := by first | assumption | trivial)
    (hfpcr : s0.fpcr = 0#32 := by first | assumption | rfl)
    (hmov : s0.sve.pendingMovprfx = none := by first | assumption | rfl)
    (hhw : HwMonRel arm64LinuxCpuView s0 f0.hwMon := by
      first | assumption | exact ⟨trivial, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩) :
    SafeRunCore (fun s : State => s.status) (fun s : State => s.os)
      (Step Program.pureMem) onExit s0 := by
  refine adequacy_safeRun_raw_core singleArm64ModelArch hrun hpc hva hrel ?_ hsig ⟨hfpcr, hmov⟩ hmon hhw
  apply mtIProp_to_world_execAtRaw
  change iprop(ownMode .total ∗ liftTidUPred mainTid (ownFrag f0)) ⊢ _
  rwa [liftTidUPred_ownFrag]

/-- Single-threaded `SingleProcessRunsTo` adequacy from `UnifiedExecAt`. -/
theorem single_execAt_adequacy {onExit : ProcessOutcome → Prop} {oom : State → Prop}
    {s0 : State} {entryPc : BitVec 64} {f0 : MachineFrag}
    (hrun : s0.status = .Running)
    (hpc : s0.pc = entryPc)
    (hva : UserVaMapped s0.mem)
    (hrel : MachineRelProp s0 f0)
    (hexec : iprop(ownMode .total ∗ ownMtFrag (atTid mainTid f0)) ⊢
      UnifiedExecAt onExit entryPc mainTid)
    (hsig : SigStateInv s0 := by decide)
    (hmon : ExclMonOptRel false f0.exclMon := by first | assumption | trivial)
    (hfpcr : s0.fpcr = 0#32 := by first | assumption | rfl)
    (hmov : s0.sve.pendingMovprfx = none := by first | assumption | rfl)
    (hhw : HwMonRel arm64LinuxCpuView s0 f0.hwMon := by
      first | assumption | exact ⟨trivial, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩) :
    SingleProcessRunsTo Program.pureMem s0 onExit oom :=
  processRunsTo_mono_oom_core singleArm64MachineOpLaws
    (SafeRunCore.to_processRunsTo singleArm64MachineOpLaws
      (single_execAt_adequacy_safeRun hrun hpc hva hrel hexec hsig hmon hfpcr hmov hhw))

/-- Single-threaded OOM-tolerant `SingleProcessRunsTo` adequacy from `UnifiedExecAt`. -/
theorem single_execAt_adequacy_oom {onExit : ProcessOutcome → Prop}
    {s0 : State} {entryPc : BitVec 64} {f0 : MachineFrag}
    (hrun : s0.status = .Running)
    (hpc : s0.pc = entryPc)
    (hva : UserVaMapped s0.mem)
    (hrel : MachineRelPropOom true s0 f0)
    (hexec : iprop(ownMode .total ∗ ownMtFrag (atTid mainTid fragOomAllowed) ∗ ownMtFrag (atTid mainTid f0)) ⊢
      UnifiedExecAt onExit entryPc mainTid)
    (hsig : SigStateInv s0 := by decide)
    (hmon : ExclMonOptRel false f0.exclMon := by first | assumption | trivial)
    (hfpcr : s0.fpcr = 0#32 := by first | assumption | rfl)
    (hmov : s0.sve.pendingMovprfx = none := by first | assumption | rfl)
    (hhw : HwMonRel arm64LinuxCpuView s0 f0.hwMon := by
      first | assumption | exact ⟨trivial, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩) :
    SingleProcessRunsTo Program.pureMem s0 onExit (fun _ => True) := by
  refine adequacy_processRunsTo_oom_raw_core singleArm64ModelArch hrun hpc hva hrel ?_ hsig ⟨hfpcr, hmov⟩ hmon hhw
  apply mtIProp_to_world_execAtRaw
  change iprop(ownMode .total ∗ liftTidUPred mainTid iprop(ownFrag fragOomAllowed ∗ ownFrag f0)) ⊢ _
  refine (Iris.BI.sep_mono .rfl ?_).trans hexec
  rw [← ownFrag_op, liftTidUPred_ownFrag, atTid_op, ownMtFrag_op]

/-- Splitting a lifted `WorldUR` fragment `(◯V f, st, g)` into orthogonal `MtIProp` slots
    (`ownMtFrag (atTid tid f) ∗ ownStopTraceRaw st ∗ ownGhostRaw g`). -/
theorem liftTidUPred_ownWorld (tid : Tid) (f : MachineFrag) (st : StopTraceUR) (g : GhostUR) :
    liftTidUPred tid (UPred.ownM (M := WorldUR) (◯V f, st, g)) ⊣⊢
      iprop(ownMtFrag (atTid tid f) ∗ ownStopTraceRaw st ∗ ownGhostRaw g) := by
  constructor
  · intro n r h
    rw [liftTidUPred_holds_iff] at h
    have h1 : (liftTidUPred tid (ownFrag f)) n r := by
      rw [liftTidUPred_holds_iff]
      refine ORA.ordN_trans ?_ h
      exact Ordered.ordN_of_ord n (IncOrd.inc_ord ⟨(UORA.unit, st, g),
        Prod.ext (by change (◯V f : MachineUR) = ORA.op (◯V f) UORA.unit; rw [ORA.comm, UORA.unit_left_id])
          (Prod.ext UORA.unit_left_id.symm UORA.unit_left_id.symm)⟩)
    have h2 : (liftTidUPred tid (UPred.ownM (M := WorldUR) (UORA.unit, st, UORA.unit))) n r := by
      rw [liftTidUPred_holds_iff]
      refine ORA.ordN_trans ?_ h
      exact Ordered.ordN_of_ord n (IncOrd.inc_ord ⟨(◯V f, UORA.unit, g),
        Prod.ext UORA.unit_left_id.symm
          (Prod.ext (by change st = ORA.op st UORA.unit; rw [ORA.comm, UORA.unit_left_id])
            UORA.unit_left_id.symm)⟩)
    have h3 : (liftTidUPred tid (UPred.ownM (M := WorldUR) (UORA.unit, UORA.unit, g))) n r := by
      rw [liftTidUPred_holds_iff]
      refine ORA.ordN_trans ?_ h
      exact Ordered.ordN_of_ord n (IncOrd.inc_ord ⟨(◯V f, st, UORA.unit),
        Prod.ext UORA.unit_left_id.symm
          (Prod.ext UORA.unit_left_id.symm
            (by change g = ORA.op g UORA.unit; rw [ORA.comm, UORA.unit_left_id]))⟩)
    rw [liftTidUPred_ownFrag] at h1
    rw [liftTidUPred_ownStopTrace] at h2
    rw [liftTidUPred_ownGhost] at h3
    let r2 : IResUR Arm64MtGF := fun j => if j = 2 then r.val j else GenMap.empty
    let r34 : IResUR Arm64MtGF := fun j => if j = 3 ∨ j = 4 then r.val j else GenMap.empty
    let r3 : IResUR Arm64MtGF := fun j => if j = 3 then r.val j else GenMap.empty
    let r4 : IResUR Arm64MtGF := fun j => if j = 4 then r.val j else GenMap.empty
    have hord234 : r2 • r34 ≼ₒ{n} r.val := by
      intro j k
      by_cases hj2 : j = 2
      · subst hj2
        have hne : ¬ ((2 : GType) = 3 ∨ (2 : GType) = 4) := by decide
        change (r2 2).car k • (r34 2).car k ≼ₒ{n} (r.val 2).car k
        simp only [r2, r34, hne, ↓reduceIte, GenMap.empty_map_lookup]
        cases (r.val 2).car k <;> exact ORA.ordN_refl _
      · by_cases hj34 : j = 3 ∨ j = 4
        · change (r2 j).car k • (r34 j).car k ≼ₒ{n} (r.val j).car k
          simp only [r2, r34, hj2, hj34, ↓reduceIte, GenMap.empty_map_lookup]
          cases (r.val j).car k <;> exact ORA.ordN_refl _
        · change (r2 j).car k • (r34 j).car k ≼ₒ{n} (r.val j).car k
          simp only [r2, r34, hj2, hj34, ↓reduceIte, GenMap.empty_map_lookup]
          exact Ordered.ordN_of_ord n (IncOrd.inc_ord ⟨(r.val j).car k, rfl⟩)
    have hord34 : r3 • r4 ≼ₒ{n} r34 := by
      intro j k
      by_cases hj3 : j = 3
      · subst hj3
        have hne4 : (3 : GType) ≠ 4 := by decide
        change (r3 3).car k • (r4 3).car k ≼ₒ{n} (r34 3).car k
        simp only [r3, r4, r34, hne4, _root_.true_or, ↓reduceIte, GenMap.empty_map_lookup]
        cases (r.val 3).car k <;> exact ORA.ordN_refl _
      · by_cases hj4 : j = 4
        · subst hj4
          change (r3 4).car k • (r4 4).car k ≼ₒ{n} (r34 4).car k
          simp only [r3, r4, r34, hj3, _root_.or_true, ↓reduceIte, GenMap.empty_map_lookup]
          cases (r.val 4).car k <;> exact ORA.ordN_refl _
        · change (r3 j).car k • (r4 j).car k ≼ₒ{n} (r34 j).car k
          simp only [r3, r4, r34, hj3, hj4, ↓reduceIte, GenMap.empty_map_lookup]
          exact ORA.ordN_refl _
    refine ⟨r2, r34, hord234, ?_, ⟨r3, r4, hord34, ?_, ?_⟩⟩
    · simpa [ownMtFrag, ownMachineRaw, ownUCMRA, getUCMRASlot, r2] using h1
    · simpa [ownStopTraceRaw, ownUCMRA, getUCMRASlot, r3] using h2
    · simpa [ownGhostRaw, ownUCMRA, getUCMRASlot, r4] using h3
  · rw [← liftTidUPred_ownFrag, ← liftTidUPred_ownStopTrace, ← liftTidUPred_ownGhost]
    refine (Iris.BI.sep_mono .rfl (liftTidUPred_sep_of_sep tid _ _)).trans ?_
    refine (liftTidUPred_sep_of_sep tid _ _).trans (liftTidUPred_mono tid ?_)
    unfold ownFrag machineFragWorld
    refine (Iris.BI.sep_mono .rfl (UPred.ownM_op _ _).mpr).trans ((UPred.ownM_op _ _).mpr.trans ?_)
    have heq : ORA.op ((◯V f, UORA.unit) : WorldUR)
        (ORA.op (UORA.unit, st, UORA.unit) (UORA.unit, UORA.unit, g)) =
        ((◯V f, st, g) : WorldUR) :=
      Prod.ext (by change ORA.op (◯V f : MachineUR) (ORA.op UORA.unit UORA.unit) = ◯V f
                   rw [UORA.unit_left_id, ORA.comm, UORA.unit_left_id])
        (Prod.ext (by change ORA.op UORA.unit (ORA.op st UORA.unit) = st
                      rw [UORA.unit_left_id, ORA.comm, UORA.unit_left_id])
          (by change ORA.op UORA.unit (ORA.op UORA.unit g) = g
              rw [UORA.unit_left_id, UORA.unit_left_id]))
    rw [heq]

/-- Single-threaded `SafeRunOr` adequacy with excused stop `ownStopAllowed onStop` from
    `UnifiedExecAt`. -/
theorem single_execAt_adequacy_safeRunOr {onExit : ProcessOutcome → Prop}
    {onStop : State → Prop} {s0 : State} {entryPc : BitVec 64} {f0 : MachineFrag}
    (hrun : s0.status = .Running)
    (hpc : s0.pc = entryPc)
    (hva : UserVaMapped s0.mem)
    (hrel : MachineRelProp s0 f0)
    (hexec : iprop(ownMode .total ∗ ownMtFrag (atTid mainTid f0) ∗
        ownStopTraceRaw (fragStopTrace (fun _ s => onStop s))) ⊢
      UnifiedExecAt onExit entryPc mainTid)
    (hsig : SigStateInv s0 := by decide)
    (hmon : ExclMonOptRel false f0.exclMon := by first | assumption | trivial)
    (hfpcr : s0.fpcr = 0#32 := by first | assumption | rfl)
    (hmov : s0.sve.pendingMovprfx = none := by first | assumption | rfl)
    (hhw : HwMonRel arm64LinuxCpuView s0 f0.hwMon := by
      first | assumption | exact ⟨trivial, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩) :
    SafeRunOrCore (fun s : State => s.status) (fun s : State => s.os)
      (Step Program.pureMem) onExit onStop s0 := by
  refine adequacy_safeRunOr_raw_core singleArm64ModelArch hrun hpc hva hrel ?_ hsig ⟨hfpcr, hmov⟩ hmon hhw
  apply mtIProp_to_world_execAtRaw
  have hraw : iprop(ownFrag f0 ∗ ownStopAllowed onStop) =
      UPred.ownM (M := WorldUR) (◯V f0, fragStopTrace (fun _ s => onStop s), UORA.unit) := by
    unfold ownFrag ownStopAllowed ownStopTrace machineFragWorld stopTraceWorld
    rw [← (UPred.ownM_op _ _).to_eq]
    exact congrArg UPred.ownM (Prod.ext
      (by change ORA.op (◯V f0 : MachineUR) UORA.unit = ◯V f0; rw [ORA.comm, UORA.unit_left_id])
      (Prod.ext UORA.unit_left_id UORA.unit_left_id))
  change iprop(ownMode .total ∗ liftTidUPred mainTid iprop(ownFrag f0 ∗ ownStopAllowed onStop)) ⊢ _
  rw [hraw]
  refine (Iris.BI.sep_mono .rfl (liftTidUPred_ownWorld mainTid f0 _ UORA.unit).1).trans ?_
  rw [ownGhostRaw_unit]
  refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl Iris.BI.sep_emp.mp)).trans hexec

/-- Single-threaded `SingleProcessRunsTo` (or excused stop) adequacy from `UnifiedExecAt`. -/
theorem single_execAt_adequacy_or_stop {onExit : ProcessOutcome → Prop}
    {onStop : State → Prop} {oom : State → Prop}
    {s0 : State} {entryPc : BitVec 64} {f0 : MachineFrag}
    (hrun : s0.status = .Running)
    (hpc : s0.pc = entryPc)
    (hva : UserVaMapped s0.mem)
    (hrel : MachineRelProp s0 f0)
    (hexec : iprop(ownMode .total ∗ ownMtFrag (atTid mainTid f0) ∗
        ownStopTraceRaw (fragStopTrace (fun _ s => onStop s))) ⊢
      UnifiedExecAt onExit entryPc mainTid)
    (hsig : SigStateInv s0 := by decide)
    (hmon : ExclMonOptRel false f0.exclMon := by first | assumption | trivial)
    (hfpcr : s0.fpcr = 0#32 := by first | assumption | rfl)
    (hmov : s0.sve.pendingMovprfx = none := by first | assumption | rfl)
    (hhw : HwMonRel arm64LinuxCpuView s0 f0.hwMon := by
      first | assumption | exact ⟨trivial, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩) :
    SingleProcessRunsTo Program.pureMem s0 onExit oom ∨
      (∃ u, Steps Program.pureMem s0 u ∧ u.status = .Running ∧ onStop u) := by
  rcases SafeRunOrCore.to_processRunsTo_or_stop singleArm64MachineOpLaws
      (single_execAt_adequacy_safeRunOr hrun hpc hva hrel hexec hsig hmon hfpcr hmov hhw) with
    hruns | hstop
  · exact Or.inl (processRunsTo_mono_oom_core singleArm64MachineOpLaws hruns)
  · exact Or.inr hstop

/-- Single-threaded loaded-ELF total-correctness adequacy from `UnifiedExecAt` at VA
    granularity `g`. -/
theorem single_elf_loadState_adequacy_at (g : VaGranularity) {img : ElfImage}
    {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : State} {onExit : ProcessOutcome → Prop} {oom : State → Prop}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hrlim : inputs.init.rlimits = {})
    (hload : img.loadState inputs cpu = .ok s0)
    (hexec : iprop(ownMode .total ∗ ownMtFrag (atTid mainTid (fullStateFragAtCore arm64LinuxCpuView g s0))) ⊢
      UnifiedExecAt onExit img.entry mainTid) :
    SingleProcessRunsTo Program.pureMem s0 onExit oom := by
  obtain ⟨hrun, hpc, hfs, _⟩ := loadState_status_and_fs hload
  refine single_execAt_adequacy hrun hpc (loadState_userVaMapped htop hload) ?_ hexec
    (loadState_sigStateInv hrlim hload) (by rw [fullStateFragAtCore_eq_struct]; trivial)
    (loadState_fpcr hload) (loadState_pendingMovprfx hload)
    (by rw [fullStateFragAtCore_eq_struct]; exact ⟨trivial, (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩)
  refine machineRelProp_fullStateFragAt g ?_ ?_ ?_ ?_ ?_ ?_
    (by rw [hfs]; exact initFsState_cwd inputs)
    (by rw [hfs]; exact initFsState_umask inputs)
    (by intro a _; rw [loadState_icache hload]; exact Nat.le_refl 5)
    (by rw [hfs]; exact fsOfdInv_initFsState inputs)
  · rw [hfs, initFsState_fds]; rfl
  · rw [hfs, initFsState_fds]; rfl
  · rw [hfs, initFsState_fds]; rfl
  · rw [hfs]; rfl
  · rw [hfs]; rfl
  · rw [hfs]; rfl

/-- Single-threaded loaded-ELF total-correctness adequacy from `UnifiedExecAt` (default `.gib64`
    granularity). -/
theorem single_elf_loadState_adequacy {img : ElfImage} {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : State}
    {onExit : ProcessOutcome → Prop} {oom : State → Prop}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hrlim : inputs.init.rlimits = {})
    (hload : img.loadState inputs cpu = .ok s0)
    (hexec : iprop(ownMode .total ∗ ownMtFrag (atTid mainTid (fullStateFragAtCore arm64LinuxCpuView .gib64 s0))) ⊢
      UnifiedExecAt onExit img.entry mainTid) :
    SingleProcessRunsTo Program.pureMem s0 onExit oom :=
  single_elf_loadState_adequacy_at .gib64 htop hrlim hload hexec

/-- Whole-binary single-threaded ELF total-correctness adequacy (`Arm64.Process.SingleElfRunsTo`)
    from `UnifiedExecAt`. -/
theorem single_elf_adequacy {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → State → Prop}
    {cpuPre : CpuProfile → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hrun : ∀ cpu, cpuPre cpu → ∀ inputs, pre inputs → cpu.AuxvConsistent inputs.init.auxv →
      inputs.init.stackTop.toNat ≤ USER_VA_LIMIT ∧
      inputs.init.rlimits = {} ∧
      ∃ s0, img.loadState inputs cpu = .ok s0 ∧
        (iprop(ownMode .total ∗ ownMtFrag (atTid mainTid (fullStateFragAtCore arm64LinuxCpuView .gib64 s0))) ⊢
          UnifiedExecAt (post inputs) img.entry mainTid)) :
    Arm64.Process.SingleElfRunsTo elfBytes pre post oom Program.pureMem (cpuPre := cpuPre) := by
  refine ⟨img, hparse, fun cpu hcpu inputs hpre hauxv => ?_⟩
  obtain ⟨htop, hrlim, s0, hload, hexec⟩ := hrun cpu hcpu inputs hpre hauxv
  exact ⟨s0, hload, single_elf_loadState_adequacy htop hrlim hload hexec⟩

end AtomSep.MtIris
