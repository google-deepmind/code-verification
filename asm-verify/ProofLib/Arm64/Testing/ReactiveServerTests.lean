/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64

/-!
# Regression Tests for Server Bridges (`always`, `Responsive`)

Covers, over AArch64 `ProcessPartialRunsTo` / `ElfPartialRunsTo`:
1. The default `always` is `True` (existing statements are unchanged) and an explicit `always`
   holds at the initial state (`always_at_start`), so `always := fun _ _ => False` is refutable.
2. Positive uses of `Responsive` and of the whole-binary bridges
   `elfPartialRunsTo_always_of_inv` and `elfPartialRunsTo_responsive_of_reaches`.
3. Negative (`#guard_msgs`): a bare step-safety disjunction no longer typechecks as
   `ProcessPartialRunsTo` without the `always` conjunct.
-/

public section

set_option autoImplicit false

namespace AtomSep.Testing.ReactiveServer

open Arm64 Arm64.Process AtomSep

/-- The default `always` is `True`: omitting it gives the same statement. -/
example (prog : Program) (s0 : MtState) (post : ProcessOutcome → Prop) (oom : MtState → Prop) :
    ProcessPartialRunsTo prog s0 post oom =
      ProcessPartialRunsTo prog s0 post oom (fun _ _ => True) (fun _ _ => True) := rfl

/-- `always` is checked at the initial state with the empty trace. -/
theorem always_at_start {prog : Program} {s0 : MtState} {post : ProcessOutcome → Prop}
    {oom : MtState → Prop} {tracePost : ProcessOutcome → List Effect → Prop}
    {always : MtState → List Effect → Prop}
    (h : ProcessPartialRunsTo prog s0 post oom tracePost always) : always s0 [] :=
  (h s0 [] (MtStepsTrace.refl s0)).1

/-- Non-vacuity of `always`: `always := fun _ _ => False` is never satisfiable. -/
theorem not_processPartialRunsTo_always_false (prog : Program) (s0 : MtState)
    (post : ProcessOutcome → Prop) (oom : MtState → Prop)
    (tracePost : ProcessOutcome → List Effect → Prop) :
    ¬ ProcessPartialRunsTo prog s0 post oom tracePost (fun _ _ => False) :=
  fun h => always_at_start h

/-- Positive: requests already handled at the current state make it responsive (zero steps). -/
example {prog : Program} {s : MtState} {tr : List Effect}
    {requestReady : MtState → Nat → Prop} {requestHandled : MtState → Nat → MtState → Prop}
    (hdone : ∀ req, requestReady s req → requestHandled s req s) :
    Responsive prog (fun s _ req => requestReady s req)
      (fun s _ req s' _ => requestHandled s req s') s tr :=
  fun req hr => MtStepReachesTrace.here (hdone req hr)

/-- Positive: whole-binary bridges compose. -/
example {elfBytes : List (BitVec 8)} {pre : ProcessInputs → Prop}
    {post : ProcessInputs → ProcessOutcome → Prop} {Inv : ProcessInputs → MtState → Prop}
    {requestReady : MtState → Nat → Prop} {requestHandled : MtState → Nat → MtState → Prop}
    (h : ElfPartialRunsTo elfBytes pre post)
    (h0 : ∀ {cpu : CpuProfile} img inputs s0, ElfImage.parse elfBytes = .ok img → pre inputs →
      img.loadState inputs cpu = .ok s0 → Inv inputs (MtState.ofSingle s0))
    (hstep : ∀ inputs s s', Inv inputs s → MtStepU Program.pureMem s s' → Inv inputs s')
    (hresp : ∀ inputs s, Inv inputs s → ∀ req, requestReady s req →
      MtStepReachesTrace Program.pureMem (fun s' _ => requestHandled s req s') s []) :
    ElfPartialRunsTo elfBytes pre post
      (always := fun _ => Responsive Program.pureMem (fun s _ req => requestReady s req)
        (fun s _ req s' _ => requestHandled s req s')) ∧
    ElfPartialRunsTo elfBytes pre post (always := fun inputs s _ => Inv inputs s) :=
  ⟨Process.elfPartialRunsTo_responsive_of_reaches h h0 hstep hresp,
   Process.elfPartialRunsTo_always_of_inv h h0 hstep fun _ _ h => h⟩

-- Negative: the step-safety disjunction alone no longer proves `ProcessPartialRunsTo`; the
-- `always` conjunct must be supplied.
/-- error: Type mismatch -/
#guard_msgs (error, substring := true) in
example {prog : Program} {s0 : MtState} {post : ProcessOutcome → Prop}
    (h : ∀ s' tr, MtStepsTrace prog s0 s' tr →
      (∃ out, ProcessTerminatedOutcome s' out ∧ post out ∧ True) ∨
      (s'.procStatus = .OutOfMemory ∧ False) ∨
      (s'.procStatus = .Running ∧ ∃ s'', MtStepU prog s' s'')) :
    ProcessPartialRunsTo prog s0 post := h

/-! ## Interactive-Mode OOM Adequacy Regression Tests -/

/-- Positive: `oomStopAllowed` is persistent (`SepPersistent` instance synthesizes). -/
example (onStop : State → Prop) :
    (oomStopAllowed onStop ∗ oomStopAllowed onStop) = oomStopAllowed onStop :=
  (pers_dup (oomStopAllowed onStop)).symm

/-- Positive: `Reaches.oom_stop_interactive_exit` composes cleanly in interactive OOM mode. -/
example {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {onStop : State → Prop} {rb : MachineRegs} {word : BitVec 32}
    {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {closed : BitVec 3}
    {allBytes : Option (List (BitVec 8))}
    {evs : List StdioChannelEvent} {dq : Dfrac} {entries : FsPath → Option FsEntry}
    (post : BitVec 64 → SepProp)
    (hstop : ∀ u : State, u.status = .Running → u.pc = pc →
      MachineRegs.ofState u = rb →
      u.mem.canExec pc 4 = true →
      u.mem.read32 pc = word →
      u.allIcacheSynced pc 4 = true →
      u.fs.unreadStdin = avail ++ queue.flatten →
      stdioChannelTrace u.trace = evs →
      u.fs.entries = entries →
      onStop u) :
    Reaches onExit pc
      (oomStopAllowed onStop ∗ regsOwn rb ∗ codeAt pc (leBytes32 word) ∗
        stdinInteractive pos avail queue kIn kOut kErr closed allBytes ∗
        channelTrace evs ∗ fsEntries dq entries) post :=
  Reaches.oom_stop_interactive_exit post hstop

/-- Positive: `elf_loadState_setStdinQueue_adequacy_interactive_oom_stop_at` yields unconditional
    OOM-tolerant `ProcessPartialRunsTo` plus conditional total termination under no-OOM. -/
example (g : VaGranularity) {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    {queue : List (List (BitVec 8))}
    {onStop : State → Prop} {P : State → ProcessOutcome → Prop}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hrlim : inputs.init.rlimits = {})
    (hload : img.loadState inputs = .ok s0)
    (hexec :
      let s0' : State := { s0 with os := s0.os.setFs (s0.os.fs.setStdinQueue queue) }
      (oomAllowed ∗ fullStateWorldInteractiveAt g s0' ∗ oomStopAllowed onStop) ⊢
        ExecAt (fun _ => False) img.entry)
    (hstop_step : ∀ u, u.status = .Running → onStop u →
      (∃ s', Step Program.pureMem u s') ∧
      (∀ s', Step Program.pureMem u s' → ∃ out, SingleProcessTerminatedOutcome s' out ∧ P s' out)) :
    let s0' : State := { s0 with os := s0.os.setFs (s0.os.fs.setStdinQueue queue) }
    SingleProcessPartialRunsTo Program.pureMem s0' (fun _ => True) (fun _ => True) ∧
    ((∀ s, Steps Program.pureMem s0' s → s.status ≠ .OutOfMemory) →
      SingleProcessRunsTo Program.pureMem s0' (fun _ => True) (fun _ => False) ∧
      ∀ sf out, Steps Program.pureMem s0' sf → SingleProcessTerminatedOutcome sf out → P sf out) :=
  elf_loadState_setStdinQueue_adequacy_interactive_oom_stop_at g htop hrlim hload hexec hstop_step

/-- Positive: `elf_loadState_setStdinQueue_adequacy_interactive_oom_diverge_demonic_at` requires
    no `SepNoStop` hypotheses and yields both unconditional OOM-tolerant safety and conditional
    demonic channel-trace progress under no-OOM. -/
example (g : VaGranularity) {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    {queue : List (List (BitVec 8))}
    {pc_hdr : BitVec 64} {pc_mid : Nat → BitVec 64}
    {Inv Mid : Nat → SepProp}
    {evsAt : Nat → List StdioChannelEvent}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hrlim : inputs.init.rlimits = {})
    (hload : img.loadState inputs = .ok s0)
    (hne : ∀ r, pc_mid r ≠ pc_hdr)
    (hEntry :
      let s0' : State := { s0 with os := s0.os.setFs (s0.os.fs.setStdinQueue queue) }
      Reaches (fun _ => False) img.entry (oomAllowed ∗ fullStateWorldInteractiveAt g s0')
        (fun pc => ⌜pc = pc_hdr⌝ ∗ Inv 0))
    (hMid : ∀ r, Reaches (fun _ => False) pc_hdr (Inv r)
      (fun pc => ⌜pc = pc_mid r⌝ ∗ Mid r))
    (hBack : ∀ r, Reaches (fun _ => False) (pc_mid r) (Mid r)
      (fun pc => ⌜pc = pc_hdr⌝ ∗ Inv (r + 1)))
    (hInvTrace : ∀ r, Inv r ⊢ channelTrace (evsAt r))
    (hGrow : ∀ L, ∃ N, L < (evsAt N).length) :
    let s0' : State := { s0 with os := s0.os.setFs (s0.os.fs.setStdinQueue queue) }
    SingleProcessPartialRunsTo Program.pureMem s0' (fun _ => True) (fun _ => True) ∧
    ((∀ s, Steps Program.pureMem s0' s → s.status ≠ .OutOfMemory) →
      (∀ sf, Steps Program.pureMem s0' sf → sf.status = .Running) ∧
      (∀ sf, Steps Program.pureMem s0' sf →
        ∃ n u, Steps Program.pureMem sf u ∧ stdioChannelTrace u.trace = evsAt n) ∧
      (∀ n, StepReaches Program.pureMem (fun u => stdioChannelTrace u.trace = evsAt n) s0')) :=
  elf_loadState_setStdinQueue_adequacy_interactive_oom_diverge_demonic_at g
    htop hrlim hload hne hEntry hMid hBack hInvTrace hGrow

-- Negative: strict `stopAllowed` cannot be passed where OOM-mode `oomStopAllowed` is required.
/-- error: Application type mismatch -/
#guard_msgs (error, substring := true) in
example (g : VaGranularity) {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    {queue : List (List (BitVec 8))}
    {onStop : State → Prop} {P : State → ProcessOutcome → Prop}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hrlim : inputs.init.rlimits = {})
    (hload : img.loadState inputs = .ok s0)
    (hexec :
      let s0' : State := { s0 with os := s0.os.setFs (s0.os.fs.setStdinQueue queue) }
      (oomAllowed ∗ fullStateWorldInteractiveAt g s0' ∗ stopAllowed onStop) ⊢
        ExecAt (fun _ => False) img.entry)
    (hstop_step : ∀ u, u.status = .Running → onStop u →
      (∃ s', Step Program.pureMem u s') ∧
      (∀ s', Step Program.pureMem u s' → ∃ out, SingleProcessTerminatedOutcome s' out ∧ P s' out)) :
    let s0' : State := { s0 with os := s0.os.setFs (s0.os.fs.setStdinQueue queue) }
    SingleProcessPartialRunsTo Program.pureMem s0' (fun _ => True) (fun _ => True) ∧
    ((∀ s, Steps Program.pureMem s0' s → s.status ≠ .OutOfMemory) →
      SingleProcessRunsTo Program.pureMem s0' (fun _ => True) (fun _ => False) ∧
      ∀ sf out, Steps Program.pureMem s0' sf → SingleProcessTerminatedOutcome sf out → P sf out) :=
  elf_loadState_setStdinQueue_adequacy_interactive_oom_stop_at g htop hrlim hload hexec hstop_step

end AtomSep.Testing.ReactiveServer
