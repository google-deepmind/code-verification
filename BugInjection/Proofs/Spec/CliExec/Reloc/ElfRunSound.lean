/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import LibsignalBinary.Specifications.SignalSession.CliProcess
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import BugInjection.Proofs.Spec.CliExec.FastState
public import BugInjection.Proofs.Spec.CliExec.PlacedExecCore
public import BugInjection.Proofs.Spec.CliExec.ElfFullSpecPlacedCore
public import BugInjection.Proofs.Spec.CliExec.ElfFullSpecDirect
public import BugInjection.Proofs.Spec.CliExec.Reloc.Types
public import BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallAux
public import BugInjection.Proofs.Spec.CliExec.Reloc.ExecCore
public import BugInjection.Proofs.Spec.CliExec.Reloc.ElfRunCore
import BugInjection.Proofs.Spec.CliExec.RadixMemAux
import BugInjection.Proofs.Spec.CliExec.PlacedExecSpec
import BugInjection.Proofs.Spec.CliExec.PlacedExecSound
import BugInjection.Proofs.Spec.CliExec.PrebuildPlaced
import BugInjection.Proofs.Spec.CliExec.ElfFullSpecPlaced
import BugInjection.Proofs.Spec.CliExec.InitPlacedSound
import BugInjection.Proofs.Spec.CliExec.Reloc.InvariantsBase

/-!
# Image-Free Relocatable ELF Checkpoint-to-`cliRunElf` Soundness Bridge (`Reloc.ElfRunSound`)

Transfers image-free relocatable checkpoint chains (`RelocElfReachable`) and branching demonic
termination trees (`RelocElfEndsWith`) onto `CryptoVerification.SignalSession.cliRunElf` via
`ElfFullValidElf addrs elf fs`, without importing concrete ELF bytes or layout addresses.
-/

namespace BugInjection.Proofs.Spec.CliExec.Reloc.ElfRunSound

public section

set_option autoImplicit false

open Arm64 (ExecStatus Mem Memory State)
open Arm64.Process (ElfImage ProcessInputs ProcessOutcome ProcessTerminatedOutcome buildInitialStack)
open CryptoVerification.SignalSession (
  CliElfAddrs Inputs Outcome OutcomeMatchesProcess cliAbortStderrBanners cliProcessInputs
  cliRun cliRunElf filesOf
)
open Symbolic.BugInjection.Proofs.CliExec.RadixMemAux (btGet_empty withForcedNat_eq)
open Symbolic.BugInjection.Proofs.CliExec.FastState (FastState)
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecCore (
  PrebuiltElfPlaced checkFastAborted checkFastExited checkFastExited0
  initFastStateFromBasePlacedProcess isExitedWith isSignaledWith sigAbrt
)
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecSpec (
  fastAbortStderrBanners_eq fastFsMatchesFilesOf_sound initFastStateFromBasePlaced
  initFastStateFromBasePlaced_congr
)
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecSound (
  FastProgSoundPlaced cliRun_eq_some keepsFrozen_refl
)
open Symbolic.BugInjection.Proofs.CliExec.ElfFullSpecPlacedCore (
  ElfFullSpecPlaced headerElfOfFullPlaced prebuiltOfFullPlaced
)
open Symbolic.BugInjection.Proofs.CliExec.PrebuildPlaced (prebuildElfPlaced_sound)
open Symbolic.BugInjection.Proofs.CliExec.ElfFullSpecPlaced (ElfFullValidPlaced)
open Symbolic.BugInjection.Proofs.CliExec.InitPlacedSound (initFastStateFromBasePlaced_sound_of_valid)
open Symbolic.BugInjection.Proofs.CliExec.ElfFullSpecDirect (ElfFullValidElf)
open BugInjection.Proofs.Spec.CliExec.Reloc.Types (
  BASE_VA_LIMIT RelocAgrees RelocState getGprTag getMemByteTag getVRegTag relocAgrees_of_init
)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallAux (
  CellsHavePerm TagsBounded regTagBounded_concrete
)
open BugInjection.Proofs.Spec.CliExec.Reloc.InvariantsBase (
  byteTagBounded_concrete vregTagBounded_concrete
)
open BugInjection.Proofs.Spec.CliExec.Reloc.ExecCore (
  RelocEndsWith relocEndsWith_sound relocForkStep relocRunChunkCached relocStateEq relocStateEq_eq
)
open BugInjection.Proofs.Spec.CliExec.Reloc.ElfRunCore (
  MkRelocCkpt checkElfFinalChunkRelocAborted checkElfFinalChunkRelocExited
  checkElfFinalChunkRelocExited0 checkElfForkReloc relocCkptInit runElfChunkRelocLHS
  runElfChunkRelocRHS runElfForkRelocLHS runElfForkRelocRHS
)

export BugInjection.Proofs.Spec.CliExec.Reloc.ElfRunCore (
  MkRelocCkpt checkElfFinalChunkRelocAborted checkElfFinalChunkRelocExited
  checkElfFinalChunkRelocExited0 checkElfForkReloc relocCkptInit runElfChunkRelocLHS
  runElfChunkRelocRHS runElfForkRelocLHS runElfForkRelocRHS
)

/-! ## Initialization & Outcome Checker Soundness -/

private theorem loadCellAt_perm_some {regions : List Arm64.Snapshot.Region} {a : BitVec 64}
    {c : Symbolic.BugInjection.Proofs.CliExec.RadixMemAux.Cell}
    (h : Arm64.Snapshot.loadCellAt regions a = some c) : ∃ p b, c = (some p, b) := by
  induction regions with
  | nil => nomatch h
  | cons r rs ih =>
    simp only [Arm64.Snapshot.loadCellAt, List.findSome?_cons] at h
    by_cases hlt : (a - r.start).toNat < r.bytes.length
    · rw [dite_eq_left_of_eq_true (eq_true hlt)] at h
      injection h with h; exact ⟨_, _, h.symm⟩
    · rw [dite_eq_right_of_eq_false (eq_false hlt)] at h
      exact ih h

private theorem loadCellAt_none_of_ge {regions : List Arm64.Snapshot.Region} {bound : Nat}
    (hbnd : ∀ r ∈ regions, r.start.toNat + r.bytes.length ≤ bound)
    {a : BitVec 64} (ha : bound ≤ a.toNat) : Arm64.Snapshot.loadCellAt regions a = none := by
  induction regions with
  | nil => rfl
  | cons r rs ih =>
    have hr := hbnd r (List.Mem.head rs)
    have hlt_false : ¬ ((a - r.start).toNat < r.bytes.length) := by
      have ha_lt := a.isLt; have hr_lt := r.start.isLt
      rw [BitVec.toNat_sub]; omega
    simp only [Arm64.Snapshot.loadCellAt, List.findSome?_cons]
    rw [dite_eq_right_of_eq_false (eq_false hlt_false)]
    exact ih (fun r' hr' => hbnd r' (List.Mem.tail r hr'))

/-- At initial ELF load, `RelocState.ofFast fs0` agrees with `s0` under the dummy environment
`fun _ => 0#64` and satisfies `CellsHavePerm`, `TagsBounded`, and `FastProgSoundPlaced`. -/
theorem init_relocAgrees_of_valid {elf : ElfImage} {fs : ElfFullSpecPlaced}
    {inp : Inputs} {fs0 : FastState}
    (hv : ElfFullValidPlaced elf fs)
    (hinit : initFastStateFromBasePlaced elf (prebuiltOfFullPlaced fs) inp = some fs0) :
    ∃ s0 : State,
      elf.loadState (cliProcessInputs inp) = .ok s0 ∧
      RelocAgrees (RelocState.ofFast fs0) (fun _ => 0#64) s0 ∧
      CellsHavePerm fs0.mem ∧
      TagsBounded (RelocState.ofFast fs0).rm ∧
      FastProgSoundPlaced (prebuiltOfFullPlaced fs).prog s0.mem := by
  obtain ⟨s0, hload, hag0, hfp⟩ := initFastStateFromBasePlaced_sound_of_valid hv hinit
  have hspec := prebuildElfPlaced_sound hv.prebuild_eq
  have hinit' := hinit
  unfold initFastStateFromBasePlaced initFastStateFromBasePlacedProcess at hinit'
  split at hinit'
  · nomatch hinit'
  · split at hinit'
    · nomatch hinit'
    · cases hstk : buildInitialStack elf (cliProcessInputs inp) with
      | error _ => rw [hstk] at hinit'; nomatch hinit'
      | ok pair =>
        rcases pair with ⟨sp, stackRegion⟩
        rw [hstk] at hinit'; dsimp only at hinit'
        rw [withForcedNat_eq] at hinit'
        split at hinit'
        · rename_i hsz_top
          split at hinit'
          · rename_i hbnds
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hbnds
            rcases hbnds with ⟨⟨⟨hbrk_sb, hsb_stk⟩, hstk_top⟩, htop_60⟩
            have hs0_mem : s0.mem =
                (⟨Arm64.Snapshot.loadCellAt (elf.segments ++ [stackRegion])⟩ : Memory).mapZero
                  (BitVec.ofNat 64 ((cliProcessInputs inp).init.stackTop.toNat - (cliProcessInputs inp).init.stackSize))
                  (cliProcessInputs inp).init.stackSize := by
              unfold ElfImage.loadState at hload
              simp only [hspec.wellFormed, hstk, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                Bind.bind, Except.bind, Pure.pure, Except.pure] at hload
              split at hload
              · nomatch hload
              · injection hload with hs0_eq; subst hs0_eq; rfl
            have htop_lt_base : (cliProcessInputs inp).init.stackTop.toNat < BASE_VA_LIMIT := by
              change (0x7fff_ffff_0000#64 : BitVec 64).toNat < 2 ^ 47
              decide
            have hupper : ∀ a : BitVec 64, BASE_VA_LIMIT ≤ a.toNat → s0.mem.cells a = none := by
              intro a ha
              rw [hs0_mem]; unfold Mem.mapZero; dsimp only
              have hregs_bnd : ∀ r ∈ elf.segments ++ [stackRegion],
                  r.start.toNat + r.bytes.length ≤ (cliProcessInputs inp).init.stackTop.toNat := by
                intro r hr
                rcases List.mem_append.mp hr with hseg | hsr
                · have := hspec.seg_le_brk r hseg; omega
                · rw [List.mem_singleton.mp hsr]; exact hstk_top
              have hload_none := loadCellAt_none_of_ge hregs_bnd (by omega : (cliProcessInputs inp).init.stackTop.toNat ≤ a.toNat)
              have hbase_lt : (cliProcessInputs inp).init.stackTop.toNat - (cliProcessInputs inp).init.stackSize < 2 ^ 64 := by
                have : BASE_VA_LIMIT = 2 ^ 47 := rfl; omega
              have hsub_ge : ¬ ((a - BitVec.ofNat 64 ((cliProcessInputs inp).init.stackTop.toNat -
                  (cliProcessInputs inp).init.stackSize)).toNat < (cliProcessInputs inp).init.stackSize) := by
                have ha_lt := a.isLt
                rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbase_lt]
                omega
              simp only [hsub_ge, hload_none, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            have hclean : CellsHavePerm fs0.mem := by
              intro a b hbad
              rw [hag0.mem a, hs0_mem] at hbad
              unfold Mem.mapZero at hbad; dsimp only at hbad
              split at hbad
              · cases hbad
              · obtain ⟨p, _, hp⟩ := loadCellAt_perm_some hbad; cases hp
            have htb : TagsBounded (RelocState.ofFast fs0).rm := {
              gpr := fun idx _ => by simp [RelocState.ofFast, getGprTag, btGet_empty, regTagBounded_concrete]
              vreg := fun idx => by simp [RelocState.ofFast, getVRegTag, btGet_empty, vregTagBounded_concrete]
              mem := fun a => by simp [RelocState.ofFast, getMemByteTag, btGet_empty, byteTagBounded_concrete]
            }
            exact ⟨s0, hload, relocAgrees_of_init hag0 hupper, hclean, htb, hfp⟩
          · nomatch hinit'
        · nomatch hinit'

theorem checkRelocExited_sound {st : RelocState} {env : Nat → BitVec 64} {sf : State}
    {code : BitVec 64} {expectedStdout : List (BitVec 8)}
    {expectedFiles : List (String × List (BitVec 8))}
    (hag : RelocAgrees st env sf)
    (hchk : checkFastExited st.fs code expectedStdout expectedFiles = true) :
    sf.status = .Exited code ∧
      OutcomeMatchesProcess
        (.exited (code.toNat % 256) expectedStdout (filesOf expectedFiles))
        (ProcessOutcome.ofState code sf) := by
  unfold checkFastExited at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨hexit, hstdout⟩, hstderr⟩, hfiles⟩
  have hst : sf.status = .Exited code := by
    rw [← hag.status]
    cases h : st.fs.status <;> simp [isExitedWith, h] at hexit
    exact congrArg ExecStatus.Exited hexit
  have hout_eq : ProcessOutcome.traceStreamBytes .stdout sf.trace = expectedStdout := by
    rw [← hag.trace]; exact eq_of_beq hstdout
  have herr_eq : ProcessOutcome.traceStreamBytes .stderr sf.trace = [] := by
    rw [← hag.trace]; exact eq_of_beq hstderr
  have hfs_eq : CryptoVerification.SignalSession.fsView sf.fs = filesOf expectedFiles :=
    fastFsMatchesFilesOf_sound hag.fs hfiles
  exact ⟨hst, rfl, rfl, hout_eq, herr_eq, hfs_eq⟩

theorem checkRelocExited0_sound {st : RelocState} {env : Nat → BitVec 64} {sf : State}
    {expectedStdout : List (BitVec 8)} {expectedFiles : List (String × List (BitVec 8))}
    (hag : RelocAgrees st env sf)
    (hchk : checkFastExited0 st.fs expectedStdout expectedFiles = true) :
    sf.status = .Exited 0#64 ∧
      OutcomeMatchesProcess
        (.exited 0 expectedStdout (filesOf expectedFiles))
        (ProcessOutcome.ofState 0#64 sf) :=
  checkRelocExited_sound hag hchk

theorem checkRelocAborted_sound {st : RelocState} {env : Nat → BitVec 64} {sf : State}
    (hag : RelocAgrees st env sf) (hchk : checkFastAborted st.fs = true) :
    sf.status = .Signaled sigAbrt ∧
      OutcomeMatchesProcess .aborted (ProcessOutcome.ofSignal sigAbrt sf) := by
  unfold checkFastAborted at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨hsig, hstdout⟩, hstderr⟩
  have hst : sf.status = .Signaled sigAbrt := by
    rw [← hag.status]
    cases h : st.fs.status <;> simp [isSignaledWith, h] at hsig
    exact congrArg ExecStatus.Signaled hsig
  have hout_eq : ProcessOutcome.traceStreamBytes .stdout sf.trace = [] := by
    rw [← hag.trace]; exact eq_of_beq hstdout
  have herr_mem : ProcessOutcome.traceStreamBytes .stderr sf.trace ∈ cliAbortStderrBanners := by
    rw [← hag.trace, ← fastAbortStderrBanners_eq]; exact List.contains_iff_mem.mp hstderr
  exact ⟨hst, rfl, rfl, hout_eq, herr_mem⟩

/-! ## Branching `RelocElfEndsWith` & Linear `RelocElfReachable` -/

/-- Image-free demonic termination tree rooted at checkpoint `src`, witnessing initial state load
and `RelocEndsWith` termination with postcondition `P`. -/
def RelocElfEndsWith (fs : ElfFullSpecPlaced) (inp : ProcessInputs)
    (P : RelocState → Prop) (src : MkRelocCkpt) : Prop :=
  ∃ fs0 : FastState,
    initFastStateFromBasePlacedProcess (headerElfOfFullPlaced fs) (prebuiltOfFullPlaced fs) inp =
      some fs0 ∧
    RelocEndsWith (prebuiltOfFullPlaced fs).prog P
      (src (prebuiltOfFullPlaced fs) (RelocState.ofFast fs0))

private theorem relocElfEndsWith_of_final {fs : ElfFullSpecPlaced} {inp : ProcessInputs} {k : Nat}
    {src : MkRelocCkpt} {checkF : RelocState → Bool}
    (hok : (let pb := prebuiltOfFullPlaced fs
            match initFastStateFromBasePlacedProcess (headerElfOfFullPlaced fs) pb inp with
            | none => false
            | some fs0 =>
              match relocRunChunkCached pb.prog k (src pb (RelocState.ofFast fs0)) with
              | none => false
              | some stf => checkF stf) = true) :
    RelocElfEndsWith fs inp (fun st => checkF st = true) src := by
  dsimp only at hok
  cases hinit : initFastStateFromBasePlacedProcess (headerElfOfFullPlaced fs) (prebuiltOfFullPlaced fs) inp with
  | none => rw [hinit] at hok; nomatch hok
  | some fs0 =>
    rw [hinit] at hok; dsimp only at hok
    cases hrun : relocRunChunkCached (prebuiltOfFullPlaced fs).prog k
        (src (prebuiltOfFullPlaced fs) (RelocState.ofFast fs0)) with
    | none => rw [hrun] at hok; nomatch hok
    | some stf =>
      rw [hrun] at hok
      exact ⟨fs0, hinit, .pow2 k hrun (.done hok)⟩

theorem RelocElfEndsWith.finalExited {fs : ElfFullSpecPlaced} {inp : ProcessInputs} {k : Nat}
    {src : MkRelocCkpt} {code : BitVec 64} {outStdout : List (BitVec 8)}
    {outFiles : List (String × List (BitVec 8))}
    (hok : checkElfFinalChunkRelocExited fs inp k src code outStdout outFiles = true) :
    RelocElfEndsWith fs inp (fun st => checkFastExited st.fs code outStdout outFiles = true) src :=
  relocElfEndsWith_of_final hok

theorem RelocElfEndsWith.finalExited0 {fs : ElfFullSpecPlaced} {inp : ProcessInputs} {k : Nat}
    {src : MkRelocCkpt} {outStdout : List (BitVec 8)}
    {outFiles : List (String × List (BitVec 8))}
    (hok : checkElfFinalChunkRelocExited0 fs inp k src outStdout outFiles = true) :
    RelocElfEndsWith fs inp (fun st => checkFastExited0 st.fs outStdout outFiles = true) src :=
  relocElfEndsWith_of_final hok

theorem RelocElfEndsWith.finalAborted {fs : ElfFullSpecPlaced} {inp : ProcessInputs} {k : Nat}
    {src : MkRelocCkpt}
    (hok : checkElfFinalChunkRelocAborted fs inp k src = true) :
    RelocElfEndsWith fs inp (fun st => checkFastAborted st.fs = true) src :=
  relocElfEndsWith_of_final hok

theorem RelocElfEndsWith.step {fs : ElfFullSpecPlaced} {inp : ProcessInputs}
    {P : RelocState → Prop} {k : Nat} {src dst : MkRelocCkpt}
    (hchunk : runElfChunkRelocLHS fs inp k src = runElfChunkRelocRHS fs inp dst)
    (hrest : RelocElfEndsWith fs inp P dst) :
    RelocElfEndsWith fs inp P src := by
  obtain ⟨fs0, hinit, hends⟩ := hrest
  unfold runElfChunkRelocLHS runElfChunkRelocRHS at hchunk
  dsimp only at hchunk; rw [hinit] at hchunk; dsimp only at hchunk
  exact ⟨fs0, hinit, .pow2 k hchunk hends⟩

theorem RelocElfEndsWith.fork {fs : ElfFullSpecPlaced} {inp : ProcessInputs}
    {P : RelocState → Prop} {src dst0 dst1 : MkRelocCkpt}
    (hfork : runElfForkRelocLHS fs inp src = runElfForkRelocRHS fs inp dst0 dst1)
    (h0 : RelocElfEndsWith fs inp P dst0)
    (h1 : RelocElfEndsWith fs inp P dst1) :
    RelocElfEndsWith fs inp P src := by
  obtain ⟨fs0, hinit0, hends0⟩ := h0
  obtain ⟨fs0', hinit1, hends1⟩ := h1
  rw [hinit0] at hinit1; injection hinit1 with hfs; subst hfs
  unfold runElfForkRelocLHS runElfForkRelocRHS at hfork
  dsimp only at hfork; rw [hinit0] at hfork; dsimp only at hfork
  exact ⟨fs0, hinit0, .fork hfork hends0 hends1⟩

theorem RelocElfEndsWith.forkCheck {fs : ElfFullSpecPlaced} {inp : ProcessInputs}
    {P : RelocState → Prop} {src dst0 dst1 : MkRelocCkpt}
    (hfork : checkElfForkReloc fs inp src dst0 dst1 = true)
    (h0 : RelocElfEndsWith fs inp P dst0)
    (h1 : RelocElfEndsWith fs inp P dst1) :
    RelocElfEndsWith fs inp P src := by
  obtain ⟨fs0, hinit0, hends0⟩ := h0
  obtain ⟨fs0', hinit1, hends1⟩ := h1
  rw [hinit0] at hinit1; injection hinit1 with hfs; subst hfs
  unfold checkElfForkReloc at hfork
  dsimp only at hfork; rw [hinit0] at hfork; dsimp only at hfork
  cases hf : relocForkStep (prebuiltOfFullPlaced fs).prog
      (src (prebuiltOfFullPlaced fs) (RelocState.ofFast fs0)) with
  | none => rw [hf] at hfork; nomatch hfork
  | some pair =>
    rcases pair with ⟨b0, b1⟩; rw [hf] at hfork
    simp only [Bool.and_eq_true] at hfork
    rw [relocStateEq_eq hfork.1, relocStateEq_eq hfork.2] at hf
    exact ⟨fs0, hinit0, .fork hf hends0 hends1⟩

/-- Linear-chain reachability from `relocCkptInit` to `dst`, represented in continuation form so
linear chunks compose cleanly with both final checks and downstream `RelocElfEndsWith.fork`. -/
def RelocElfReachable (fs : ElfFullSpecPlaced) (inp : ProcessInputs) (dst : MkRelocCkpt) : Prop :=
  ∀ P : RelocState → Prop, RelocElfEndsWith fs inp P dst → RelocElfEndsWith fs inp P relocCkptInit

theorem RelocElfReachable.init {fs : ElfFullSpecPlaced} {inp : ProcessInputs} :
    RelocElfReachable fs inp relocCkptInit :=
  fun _ h => h

theorem RelocElfReachable.step {fs : ElfFullSpecPlaced} {inp : ProcessInputs}
    {src dst : MkRelocCkpt} {k : Nat}
    (hprev : RelocElfReachable fs inp src)
    (hchunk : runElfChunkRelocLHS fs inp k src = runElfChunkRelocRHS fs inp dst) :
    RelocElfReachable fs inp dst :=
  fun _ hdst => hprev _ (.step hchunk hdst)

/-! ## Top-Level `cliRunElf` Soundness Bridges -/

private theorem cliRun_of_relocElfEndsWith_core
    {elf : ElfImage} {addrs : CliElfAddrs} {fs : ElfFullSpecPlaced} {inp : Inputs}
    {out : Outcome} {P : RelocState → Prop}
    (hv : ElfFullValidElf addrs elf fs)
    (hP : ∀ st env s, RelocAgrees st env s → P st →
      ∃ po, ProcessTerminatedOutcome s po ∧ OutcomeMatchesProcess out po)
    (hends : RelocElfEndsWith fs (cliProcessInputs inp) P relocCkptInit) :
    cliRun elf inp = some out := by
  obtain ⟨fs0, hinit_h, htree⟩ := hends
  have hinit_e : initFastStateFromBasePlaced elf (prebuiltOfFullPlaced fs) inp = some fs0 := by
    rw [initFastStateFromBasePlaced_congr (e1 := elf) (e2 := headerElfOfFullPlaced fs)
      (prebuiltOfFullPlaced fs) inp
      hv.entry_eq hv.phdrVaddr_eq hv.phent_eq hv.phnum_eq hv.brkStart_eq]
    exact hinit_h
  obtain ⟨s0, hload, hag0, hcl0, htb0, hfp⟩ := init_relocAgrees_of_valid hv hinit_e
  exact cliRun_eq_some ⟨s0, hload,
    relocEndsWith_sound hfp hP htree (fun _ => 0#64) s0 hag0 hcl0 htb0 (keepsFrozen_refl _)⟩

theorem cliRunElf_of_relocEndsWith_exited
    {elf : ElfImage} {addrs : CliElfAddrs} {fs : ElfFullSpecPlaced}
    {realInp : Inputs} {fastInp : ProcessInputs} {code : BitVec 64}
    {realStdout fastStdout : List (BitVec 8)} {outFiles : List (String × List (BitVec 8))}
    (hv : ElfFullValidElf addrs elf fs)
    (hinp : cliProcessInputs realInp = fastInp) (hstd : realStdout = fastStdout)
    (hends : RelocElfEndsWith fs fastInp
      (fun st => checkFastExited st.fs code fastStdout outFiles = true) relocCkptInit) :
    cliRunElf elf addrs realInp =
      some (.exited (code.toNat % 256) realStdout (filesOf outFiles)) := by
  subst hinp hstd
  refine cliRun_of_relocElfEndsWith_core hv (fun st env s hag hchk => ?_) hends
  obtain ⟨hst, hout⟩ := checkRelocExited_sound hag hchk
  exact ⟨ProcessOutcome.ofState code s, Or.inl ⟨code, hst, rfl⟩, hout⟩

theorem cliRunElf_of_relocEndsWith
    {elf : ElfImage} {addrs : CliElfAddrs} {fs : ElfFullSpecPlaced}
    {realInp : Inputs} {fastInp : ProcessInputs} {realStdout fastStdout : List (BitVec 8)}
    {outFiles : List (String × List (BitVec 8))}
    (hv : ElfFullValidElf addrs elf fs)
    (hinp : cliProcessInputs realInp = fastInp) (hstd : realStdout = fastStdout)
    (hends : RelocElfEndsWith fs fastInp
      (fun st => checkFastExited0 st.fs fastStdout outFiles = true) relocCkptInit) :
    cliRunElf elf addrs realInp =
      some (.exited 0 realStdout (filesOf outFiles)) := by
  subst hinp hstd
  refine cliRun_of_relocElfEndsWith_core hv (fun st env s hag hchk => ?_) hends
  obtain ⟨hst, hout⟩ := checkRelocExited0_sound hag hchk
  exact ⟨ProcessOutcome.ofState 0#64 s, Or.inl ⟨0#64, hst, rfl⟩, hout⟩

theorem cliRunElf_of_relocEndsWith_aborted
    {elf : ElfImage} {addrs : CliElfAddrs} {fs : ElfFullSpecPlaced}
    {realInp : Inputs} {fastInp : ProcessInputs}
    (hv : ElfFullValidElf addrs elf fs) (hinp : cliProcessInputs realInp = fastInp)
    (hends : RelocElfEndsWith fs fastInp
      (fun st => checkFastAborted st.fs = true) relocCkptInit) :
    cliRunElf elf addrs realInp = some .aborted := by
  subst hinp
  refine cliRun_of_relocElfEndsWith_core hv (fun st env s hag hchk => ?_) hends
  obtain ⟨hst, hout⟩ := checkRelocAborted_sound hag hchk
  exact ⟨ProcessOutcome.ofSignal sigAbrt s, Or.inr ⟨sigAbrt, hst, rfl⟩, hout⟩

theorem cliRunElf_of_relocFinalChunk_exited
    {elf : ElfImage} {addrs : CliElfAddrs} {fs : ElfFullSpecPlaced}
    {realInp : Inputs} {fastInp : ProcessInputs} {k : Nat} {src : MkRelocCkpt} {code : BitVec 64}
    {realStdout fastStdout : List (BitVec 8)} {outFiles : List (String × List (BitVec 8))}
    (hv : ElfFullValidElf addrs elf fs)
    (hinp : cliProcessInputs realInp = fastInp) (hstd : realStdout = fastStdout)
    (hreach : RelocElfReachable fs fastInp src)
    (hok : checkElfFinalChunkRelocExited fs fastInp k src code fastStdout outFiles = true) :
    cliRunElf elf addrs realInp =
      some (.exited (code.toNat % 256) realStdout (filesOf outFiles)) :=
  cliRunElf_of_relocEndsWith_exited hv hinp hstd (hreach _ (.finalExited hok))

theorem cliRunElf_of_relocFinalChunk
    {elf : ElfImage} {addrs : CliElfAddrs} {fs : ElfFullSpecPlaced}
    {realInp : Inputs} {fastInp : ProcessInputs} {k : Nat} {src : MkRelocCkpt}
    {realStdout fastStdout : List (BitVec 8)} {outFiles : List (String × List (BitVec 8))}
    (hv : ElfFullValidElf addrs elf fs)
    (hinp : cliProcessInputs realInp = fastInp) (hstd : realStdout = fastStdout)
    (hreach : RelocElfReachable fs fastInp src)
    (hok : checkElfFinalChunkRelocExited0 fs fastInp k src fastStdout outFiles = true) :
    cliRunElf elf addrs realInp =
      some (.exited 0 realStdout (filesOf outFiles)) :=
  cliRunElf_of_relocEndsWith hv hinp hstd (hreach _ (.finalExited0 hok))

theorem cliRunElf_of_relocFinalChunk_aborted
    {elf : ElfImage} {addrs : CliElfAddrs} {fs : ElfFullSpecPlaced}
    {realInp : Inputs} {fastInp : ProcessInputs} {k : Nat} {src : MkRelocCkpt}
    (hv : ElfFullValidElf addrs elf fs) (hinp : cliProcessInputs realInp = fastInp)
    (hreach : RelocElfReachable fs fastInp src)
    (hok : checkElfFinalChunkRelocAborted fs fastInp k src = true) :
    cliRunElf elf addrs realInp = some .aborted :=
  cliRunElf_of_relocEndsWith_aborted hv hinp (hreach _ (.finalAborted hok))

end

end BugInjection.Proofs.Spec.CliExec.Reloc.ElfRunSound
