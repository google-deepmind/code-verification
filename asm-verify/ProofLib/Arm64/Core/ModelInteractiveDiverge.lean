/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Process.Semantics
public import ProofLib.Core.ModelCore
import ProofLib.Core.LinuxMemHelpers
import Iris.BI.DerivedLaws

/-!
# Interactive Diverging-Loop Adequacy (`ProofLib.Core.ModelInteractiveDiverge`)

- **Layer / Role**: Internal engine adequacy model (`ProofLib:Proof`, imported privately by
  `ProofLib.Logic.Core`).
- **Purpose**: Proves ISA-neutral `SafeRunTraceCore`-based adequacy for interactive diverging
  loops over `fullStateInteractiveFragAtCore`: given a loop invariant `Inv r` carrying
  `fragChannelTraceCore (evsAt r)` and strictly progressing iterations `pc_hdr → pc_mid r ≠ pc_hdr → pc_hdr`,
  extracts simultaneous step safety (`ProcessPartialRunsTo`), perpetual execution
  (`∀ sf, Steps s0 sf → statusOf sf = .Running`), finite-prefix channel-trace soundness
  (`∀ sf, Steps s0 sf → ∃ n u, Steps sf u ∧ stdioChannelTrace u.trace = evsAt n`), and
  channel-trace progress (`∀ n, ∃ u, Steps s0 u ∧ stdioChannelTrace u.trace = evsAt n`).
-/

set_option autoImplicit false

public section

local stepindex Nat

namespace AtomSep

open AsmCore AsmCore.Process Iris Iris.BI

/-! ## Private `UPred` & `SafeRunTraceCore` Helpers -/

private theorem upred_use_pure {U : Type} [Iris.UCMRA U] {P Q : Iris.UPred U} {φ : Prop}
    (hφ : P ⊢ ⌜φ⌝) (hQ : φ → P ⊢ Q) : P ⊢ Q :=
  fun n x hp => hQ (hφ n x hp) n x hp

private theorem upred_sep_elim_l {U : Type} [Iris.UCMRA U] {P Q : Iris.UPred U} :
    iprop(P ∗ Q) ⊢ P :=
  Entails.trans (sep_mono .rfl (Affine.affine)) sep_emp.1

private theorem upred_sep_elim_r {U : Type} [Iris.UCMRA U] {P Q : Iris.UPred U} :
    iprop(P ∗ Q) ⊢ Q :=
  Entails.trans (sep_mono (Affine.affine) .rfl) emp_sep.1

private theorem upred_sep_drop_left {U : Type} [Iris.UCMRA U] {P Q R : Iris.UPred U}
    (h : Q ⊢ R) : iprop(P ∗ Q) ⊢ R :=
  Entails.trans upred_sep_elim_r h

private theorem upred_sep_drop_right {U : Type} [Iris.UCMRA U] {P Q R : Iris.UPred U}
    (h : P ⊢ R) : iprop(P ∗ Q) ⊢ R :=
  Entails.trans upred_sep_elim_l h

private theorem upred_sep_pure_elim_r {U : Type} [Iris.UCMRA U] {P Q : Iris.UPred U} {φ : Prop}
    (h : φ → P ⊢ Q) : iprop(P ∗ ⌜φ⌝) ⊢ Q :=
  upred_use_pure upred_sep_elim_r fun hφ => upred_sep_drop_right (h hφ)

private theorem safeRunTraceCore_reaches_stop {M : Machine} (L : MachineOpLaws M)
    {onStop : StopPredCore M.State} {tr : List M.State} {s : M.State}
    (h : SafeRunTraceCore M.statusOf M.osOf (M.Step M.defaultProg) (fun _ => False) onStop tr s) :
    ∃ tr' u, M.Steps M.defaultProg s u ∧ M.statusOf u = .Running ∧ onStop tr' u := by
  induction h with
  | exited _ hf => exact False.elim hf
  | signaled _ hf => exact False.elim hf
  | stop hrun hstop => exact ⟨_, _, L.steps_refl _, hrun, hstop⟩
  | step _ hprog _ ih =>
    obtain ⟨s', hstep⟩ := hprog
    obtain ⟨tr', u, hrest, hrun, hstop⟩ := ih s' hstep
    exact ⟨tr', u, L.steps_step hstep hrest, hrun, hstop⟩

private theorem safeRunTraceCore_stepReachesTrace_stop {M : Machine} (L : MachineOpLaws M)
    {onStop : StopPredCore M.State} {tr : List M.State} {s : M.State}
    (h : SafeRunTraceCore M.statusOf M.osOf (M.Step M.defaultProg) (fun _ => False) onStop tr s) :
    ∀ etr : List M.Effect,
      M.StepReachesTrace M.defaultProg (fun u _ => ∃ tr' : List M.State, M.statusOf u = .Running ∧ onStop tr' u) s etr := by
  induction h with
  | exited _ hf => intro _; exact False.elim hf
  | signaled _ hf => intro _; exact False.elim hf
  | stop hrun hstop => intro _; exact L.stepReachesTrace_here ⟨_, hrun, hstop⟩
  | step hrun hprog _ ih =>
    intro etr
    exact L.stepReachesTrace_step hrun hprog fun s' hstep =>
      ih s' hstep (etr ++ L.stepEffects M.defaultProg _ s')

private theorem safeRunTraceCore_stepsN_advance {M : Machine}
    {H : Nat} {P : M.State → Prop} {tr : List M.State} {u sf : M.State} {k : Nat}
    (hsafe : SafeRunTraceCore M.statusOf M.osOf (M.Step M.defaultProg)
      (fun _ => False) (fun tr' s => H ≤ tr'.length ∧ P s) tr u)
    (hsteps : StepsNCore M M.defaultProg k u sf)
    (hlen : tr.length + k < H) :
    ∃ tr', SafeRunTraceCore M.statusOf M.osOf (M.Step M.defaultProg)
      (fun _ => False) (fun tr'' s => H ≤ tr''.length ∧ P s) tr' sf ∧
      M.statusOf sf = .Running ∧ ∃ sf', M.Step M.defaultProg sf sf' := by
  induction k generalizing tr u with
  | zero =>
    cases hsteps
    cases hsafe with
    | exited _ hf => exact False.elim hf
    | signaled _ hf => exact False.elim hf
    | stop _ hstop => exact False.elim (Nat.not_le.mpr (by omega) hstop.1)
    | step hrun hprog hnext =>
      exact ⟨tr, SafeRunTraceCore.step hrun hprog hnext, hrun, hprog⟩
  | succ k' ih =>
    cases hsteps with
    | succ h1 hrest =>
      rename_i s2
      cases hsafe with
      | exited _ hf => exact False.elim hf
      | signaled _ hf => exact False.elim hf
      | stop _ hstop => exact False.elim (Nat.not_le.mpr (by omega) hstop.1)
      | step _ _ hnext =>
        have hlen' : (tr ++ [s2]).length + k' < H := by simp; omega
        exact ih (hnext s2 h1) hrest hlen'

private theorem list_getLast?_eq_getElem? {α : Type} {l : List α} {x : α}
    (h : l.getLast? = some x) :
    0 < l.length ∧ l[l.length - 1]? = some x := by
  cases l with
  | nil => simp at h
  | cons a t =>
    constructor
    · simp
    · rw [List.getLast?_eq_getElem?] at h
      exact h

private theorem reachesRawCore_bind_eq {M : Machine} {Regs DivW : Type}
    (A : LinuxModelArch M Regs DivW) {onExit : ProcessOutcome → Prop}
    {pc pc_tgt : BitVec 64}
    {R P Q : Iris.UPred (WorldURCore A.view DivW)}
    (hreach : ReachesRawCore A onExit pc P (fun pc' => iprop(⌜pc' = pc_tgt⌝ ∗ Q)))
    (hcont : iprop(R ∗ Q) ⊢ ExecAtRawCore A onExit pc_tgt) :
    iprop(R ∗ P) ⊢ ExecAtRawCore A onExit pc := by
  have h1 : R ⊢ iprop(∀ pc' : BitVec 64, (⌜pc' = pc_tgt⌝ ∗ Q) -∗ ExecAtRawCore A onExit pc') :=
    Entails.trans (wand_intro hcont) (cont_eq_elim_core A)
  have h2 : iprop(R ∗ P) ⊢
      iprop(P ∗ (∀ pc' : BitVec 64, (⌜pc' = pc_tgt⌝ ∗ Q) -∗ ExecAtRawCore A onExit pc')) :=
    Entails.trans sep_comm.1 (sep_mono .rfl h1)
  exact Entails.trans h2 hreach

private theorem execAtRawCore_apply {M : Machine} {Regs DivW : Type}
    (A : LinuxModelArch M Regs DivW) {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {box : DiscreteVal (StopPredMonCore M.State)} {horizon : Option Nat}
    {tr : List M.State} {mon : Bool} {s : M.State}
    (hcond : M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s) :
    iprop(ExecAtRawCore A onExit pc ∗ StateInterpTraceHMonCore A.view DivW box.val horizon tr mon s) ⊢
      |==> ⌜SafeRunTraceMonCore M.statusOf M.osOf (M.Step M.defaultProg) A.exclMonReady A.exclMonNext onExit
        (addHorizonMonCore box.val horizon) mon tr s⌝ := by
  have h1 : ExecAtRawCore A onExit pc ⊢
      iprop(⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝ -∗
        StateInterpTraceHMonCore A.view DivW box.val horizon tr mon s -∗
        |==> ⌜SafeRunTraceMonCore M.statusOf M.osOf (M.Step M.defaultProg) A.exclMonReady A.exclMonNext onExit
          (addHorizonMonCore box.val horizon) mon tr s⌝) := by
    refine and_elim_l.trans ?_
    unfold ExecAtStrictRawCore
    exact Entails.trans (forall_elim box)
      (Entails.trans (forall_elim horizon)
        (Entails.trans (forall_elim tr) (Entails.trans (forall_elim mon) (forall_elim s))))
  have h2 : ExecAtRawCore A onExit pc ⊢
      iprop(StateInterpTraceHMonCore A.view DivW box.val horizon tr mon s -∗
        |==> ⌜SafeRunTraceMonCore M.statusOf M.osOf (M.Step M.defaultProg) A.exclMonReady A.exclMonNext onExit
          (addHorizonMonCore box.val horizon) mon tr s⌝) :=
    Entails.trans (Entails.trans sep_emp.2 (sep_mono h1 (pure_intro hcond))) wand_elim_left
  exact Entails.trans (sep_mono h2 .rfl) wand_elim_left

private theorem stateInterpMonCore_channelTrace_eq {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) (mon : Bool) (s : State) (evs : List StdioChannelEvent) :
    iprop(StateInterpMonCore V DivW mon s ∗ ownFragCore V DivW (fragChannelTraceCore evs)) ⊢
      ⌜stdioChannelTrace (V.stateOs s).trace = evs⌝ := by
  refine Entails.trans (stateInterpMonCore_ownFragCore_rel V DivW mon s (fragChannelTraceCore evs)) ?_
  refine pure_elim' fun hrel => pure_intro ?_
  exact linuxMemRel_channelTrace_eq ((machineRelPropCore_iff_linux V s _).mp hrel).2.2.2.2

private theorem execAtOomBoth_of_strictMode {M : Machine} {Regs DivW : Type}
    (A : LinuxModelArch M Regs DivW) {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : Iris.UPred (WorldURCore A.view DivW)}
    (hstrict : P ⊢ ownFragCore A.view DivW fragStrictModeCore) :
    P ⊢ iprop(ExecAtOomRawCore A onExit pc ∧ ExecAtOomPartialRawCore A onExit pc) := by
  refine and_intro ?_ ?_
  · unfold ExecAtOomRawCore
    refine forall_intro fun oomBox => forall_intro fun dmBox => forall_intro fun mon =>
      forall_intro fun s => wand_intro (wand_intro (wand_intro ?_))
    refine Entails.trans (sep_mono (sep_mono (upred_sep_drop_right hstrict) .rfl) .rfl) ?_
    refine Entails.trans (upred_sep_drop_right .rfl) ?_
    exact Entails.trans sep_comm.1
      (Entails.trans (stateInterpOomMonCore_true_strictMode_false A.view DivW mon s) false_elim)
  · unfold ExecAtOomPartialRawCore StateInterpTraceHOomMonCore
    refine forall_intro fun box => forall_intro fun horizon => forall_intro fun tr =>
      forall_intro fun mon => forall_intro fun s => wand_intro (wand_intro ?_)
    refine Entails.trans (sep_mono (upred_sep_drop_right hstrict) (upred_sep_drop_right .rfl)) ?_
    exact Entails.trans sep_comm.1
      (Entails.trans (stateInterpOomMonCore_true_strictMode_false A.view DivW mon s) false_elim)

private theorem diverge_loop_iter_execAtRawCore {M : Machine} {Regs DivW : Type}
    (A : LinuxModelArch M Regs DivW)
    {pc_hdr : BitVec 64} {pc_mid : Nat → BitVec 64}
    {Inv Mid : Nat → Iris.UPred (WorldURCore A.view DivW)}
    {evsAt : Nat → List StdioChannelEvent}
    (hMid : ∀ r, ReachesRawCore A (fun _ => False) pc_hdr (Inv r)
      (fun pc => iprop(⌜pc = pc_mid r⌝ ∗ Mid r)))
    (hBack : ∀ r, ReachesRawCore A (fun _ => False) (pc_mid r) (Mid r)
      (fun pc => iprop(⌜pc = pc_hdr⌝ ∗ Inv (r + 1))))
    (hne : ∀ r, pc_mid r ≠ pc_hdr)
    (hInvTrace : ∀ r, Inv r ⊢ ownFragCore A.view DivW (fragChannelTraceCore (evsAt r)))
    (H : Nat) :
    let onStopH : StopPredCore M.State :=
      fun tr s => H ≤ tr.length ∧ stdioChannelTrace (A.view.stateOs s).trace = evsAt H
    let tok : Iris.UPred (WorldURCore A.view DivW) :=
      iprop(ownFragCore A.view DivW fragStrictModeCore ∗ ownStopTraceCore A.view DivW onStopH)
    ∀ k : Nat, ∀ r : Nat, r + k = H →
      ∀ idx : Nat, ∀ st : M.State, r ≤ idx + 1 →
        iprop((tok ∗ ownTraceAtCore A.view DivW idx st) ∗ Inv r) ⊢
          ExecAtRawCore A (fun _ => False) pc_hdr := by
  intro onStopH tok k
  induction k with
  | zero =>
    intro r hr idx st hidx
    have hrH : r = H := by omega
    subst hrH
    refine and_intro ?_ (execAtOomBoth_of_strictMode A
      (upred_sep_drop_right (upred_sep_drop_right (upred_sep_drop_right .rfl))))
    unfold ExecAtStrictRawCore
    refine forall_intro fun box => forall_intro fun horizon =>
      forall_intro fun tr => forall_intro fun mon => forall_intro fun s => ?_
    refine wand_intro (upred_sep_pure_elim_r fun ⟨hrun, _hpc, _hlast⟩ => ?_)
    refine wand_intro ?_
    unfold StateInterpTraceHMonCore
    have hagree :
        iprop(((tok ∗ ownTraceAtCore A.view DivW idx st) ∗ Inv r) ∗
          (StateInterpMonCore A.view DivW mon s ∗ StopTraceInterpHMonCore A.view DivW box.val horizon tr)) ⊢
          ⌜box.val = fun _ => onStopH⌝ := by
      refine Entails.trans (sep_mono (upred_sep_drop_right (upred_sep_drop_right (upred_sep_drop_left .rfl)))
        (upred_sep_drop_left .rfl)) ?_
      exact Entails.trans sep_comm.1
        (stopTraceInterpHMonCore_ownStopTraceMon_agree A.view DivW box.val (fun _ => onStopH) horizon tr)
    have hlook :
        iprop(((tok ∗ ownTraceAtCore A.view DivW idx st) ∗ Inv r) ∗
          (StateInterpMonCore A.view DivW mon s ∗ StopTraceInterpHMonCore A.view DivW box.val horizon tr)) ⊢
          ⌜tr[idx]? = some st⌝ := by
      refine Entails.trans (sep_mono (upred_sep_drop_right (upred_sep_drop_left .rfl))
        (upred_sep_drop_left .rfl)) ?_
      exact Entails.trans sep_comm.1
        (stopTraceInterpHMonCore_ownTraceAt_lookup A.view DivW box.val horizon tr idx st)
    have hch :
        iprop(((tok ∗ ownTraceAtCore A.view DivW idx st) ∗ Inv r) ∗
          (StateInterpMonCore A.view DivW mon s ∗ StopTraceInterpHMonCore A.view DivW box.val horizon tr)) ⊢
          ⌜stdioChannelTrace (A.view.stateOs s).trace = evsAt r⌝ := by
      refine Entails.trans (sep_mono (upred_sep_drop_left (hInvTrace r))
        (upred_sep_drop_right .rfl)) ?_
      exact Entails.trans sep_comm.1 (stateInterpMonCore_channelTrace_eq A.view DivW mon s (evsAt r))
    refine upred_use_pure hagree fun hbox => ?_
    refine upred_use_pure hlook fun htrIdx => ?_
    refine upred_use_pure hch fun hchEq => ?_
    refine Entails.trans (pure_intro ?_) bupd_intro
    refine SafeRunTraceMonCore.stop hrun ?_
    left
    rw [hbox]
    have hlt : idx < tr.length := (List.getElem?_eq_some_iff.mp htrIdx).1
    exact ⟨by omega, hchEq⟩
  | succ k ih =>
    intro r hr idx st hidx
    refine and_intro ?_ (execAtOomBoth_of_strictMode A
      (upred_sep_drop_right (upred_sep_drop_right (upred_sep_drop_right .rfl))))
    unfold ExecAtStrictRawCore
    refine forall_intro fun box => forall_intro fun horizon =>
      forall_intro fun tr => forall_intro fun mon => forall_intro fun s => ?_
    refine wand_intro (upred_sep_pure_elim_r fun ⟨hrun, hpc, hlast⟩ => ?_)
    refine wand_intro ?_
    unfold StateInterpTraceHMonCore
    have hlook0 :
        iprop(((tok ∗ ownTraceAtCore A.view DivW idx st) ∗ Inv r) ∗
          (StateInterpMonCore A.view DivW mon s ∗ StopTraceInterpHMonCore A.view DivW box.val horizon tr)) ⊢
          ⌜tr[idx]? = some st⌝ := by
      refine Entails.trans (sep_mono (upred_sep_drop_right (upred_sep_drop_left .rfl))
        (upred_sep_drop_left .rfl)) ?_
      exact Entails.trans sep_comm.1
        (stopTraceInterpHMonCore_ownTraceAt_lookup A.view DivW box.val horizon tr idx st)
    refine upred_use_pure hlook0 fun htrIdx => ?_
    have ⟨hpos, hgetLast⟩ := list_getLast?_eq_getElem? hlast
    have hidx0 : idx < tr.length := (List.getElem?_eq_some_iff.mp htrIdx).1
    have hMidCont :
        iprop((tok ∗ ownTraceAtCore A.view DivW (tr.length - 1) s) ∗
          Mid r) ⊢ ExecAtRawCore A (fun _ => False) (pc_mid r) := by
      refine and_intro ?_ (execAtOomBoth_of_strictMode A
        (upred_sep_drop_right (upred_sep_drop_right (upred_sep_drop_right .rfl))))
      unfold ExecAtStrictRawCore
      refine forall_intro fun box1 => forall_intro fun horizon1 =>
        forall_intro fun tr1 => forall_intro fun mon1 => forall_intro fun s1 => ?_
      refine wand_intro (upred_sep_pure_elim_r fun ⟨hrun1, hpc1, hlast1⟩ => ?_)
      refine wand_intro ?_
      unfold StateInterpTraceHMonCore
      have hlook1 :
          iprop(((tok ∗
              ownTraceAtCore A.view DivW (tr.length - 1) s) ∗ Mid r) ∗
            (StateInterpMonCore A.view DivW mon1 s1 ∗
              StopTraceInterpHMonCore A.view DivW box1.val horizon1 tr1)) ⊢
            ⌜tr1[tr.length - 1]? = some s⌝ := by
        refine Entails.trans (sep_mono (upred_sep_drop_right (upred_sep_drop_left .rfl))
          (upred_sep_drop_left .rfl)) ?_
        exact Entails.trans sep_comm.1
          (stopTraceInterpHMonCore_ownTraceAt_lookup A.view DivW box1.val horizon1 tr1
            (tr.length - 1) s)
      refine upred_use_pure hlook1 fun htr1 => ?_
      have ⟨hpos1, hgetLast1⟩ := list_getLast?_eq_getElem? hlast1
      have hlt1 : tr.length - 1 < tr1.length := (List.getElem?_eq_some_iff.mp htr1).1
      have hstrict : tr.length - 1 < tr1.length - 1 := by
        cases Nat.lt_or_ge (tr.length - 1) (tr1.length - 1) with
        | inl h => exact h
        | inr hge =>
          exfalso
          have heqIdx : tr1.length - 1 = tr.length - 1 := by omega
          rw [heqIdx] at hgetLast1
          rw [htr1] at hgetLast1
          cases hgetLast1
          exact hne r (hpc1.symm.trans hpc)
      have hnextIdx : r + 1 ≤ (tr1.length - 1) + 1 := by omega
      have hBackExec :
          iprop((tok ∗
              ownTraceAtCore A.view DivW (tr1.length - 1) s1) ∗ Mid r) ⊢
            ExecAtRawCore A (fun _ => False) (pc_mid r) :=
        reachesRawCore_bind_eq A (hBack r) (ih (r + 1) (by omega) (tr1.length - 1) s1 hnextIdx)
      have hStep1 :
          iprop(((tok ∗
              ownTraceAtCore A.view DivW (tr.length - 1) s) ∗ Mid r) ∗
            (StateInterpMonCore A.view DivW mon1 s1 ∗
              StopTraceInterpHMonCore A.view DivW box1.val horizon1 tr1)) ⊢
          |==> iprop(((tok ∗
              ownTraceAtCore A.view DivW (tr1.length - 1) s1) ∗ Mid r) ∗
            StateInterpTraceHMonCore A.view DivW box1.val horizon1 tr1 mon1 s1) := by
        have hdrop :
            iprop(((tok ∗
                ownTraceAtCore A.view DivW (tr.length - 1) s) ∗ Mid r) ∗
              (StateInterpMonCore A.view DivW mon1 s1 ∗
                StopTraceInterpHMonCore A.view DivW box1.val horizon1 tr1)) ⊢
            iprop((tok ∗ Mid r) ∗
              (StateInterpMonCore A.view DivW mon1 s1 ∗
                StopTraceInterpHMonCore A.view DivW box1.val horizon1 tr1)) :=
          sep_mono (sep_mono upred_sep_elim_l .rfl) .rfl
        have halloc :
            iprop((tok ∗ Mid r) ∗
              (StateInterpMonCore A.view DivW mon1 s1 ∗
                StopTraceInterpHMonCore A.view DivW box1.val horizon1 tr1)) ⊢
            |==> iprop((tok ∗ Mid r) ∗
              (StateInterpMonCore A.view DivW mon1 s1 ∗
                (StopTraceInterpHMonCore A.view DivW box1.val horizon1 tr1 ∗
                  ownTraceAtCore A.view DivW (tr1.length - 1) s1))) :=
          Entails.trans
            (sep_mono .rfl (Entails.trans (sep_mono .rfl (stopTraceInterpHMonCore_alloc_traceAt A.view DivW hgetLast1)) bupd_frame_left))
            bupd_frame_left
        have hrearr :
            iprop((tok ∗ Mid r) ∗
              (StateInterpMonCore A.view DivW mon1 s1 ∗
                (StopTraceInterpHMonCore A.view DivW box1.val horizon1 tr1 ∗
                  ownTraceAtCore A.view DivW (tr1.length - 1) s1))) ⊢
            iprop(((tok ∗
                ownTraceAtCore A.view DivW (tr1.length - 1) s1) ∗ Mid r) ∗
              StateInterpTraceHMonCore A.view DivW box1.val horizon1 tr1 mon1 s1) := by
          unfold StateInterpTraceHMonCore
          refine Entails.trans (sep_mono .rfl sep_assoc.2) ?_
          refine Entails.trans (sep_mono .rfl sep_comm.1) ?_
          refine Entails.trans sep_assoc.2 ?_
          refine sep_mono ?_ .rfl
          refine Entails.trans sep_assoc.1 ?_
          refine Entails.trans (sep_mono .rfl sep_comm.1) ?_
          exact sep_assoc.2
        exact Entails.trans hdrop (Entails.trans halloc (bupd_mono hrearr))
      have hStep2 :
          iprop(((tok ∗
              ownTraceAtCore A.view DivW (tr1.length - 1) s1) ∗ Mid r) ∗
            StateInterpTraceHMonCore A.view DivW box1.val horizon1 tr1 mon1 s1) ⊢
          |==> ⌜SafeRunTraceMonCore M.statusOf M.osOf (M.Step M.defaultProg) A.exclMonReady A.exclMonNext (fun _ => False)
            (addHorizonMonCore box1.val horizon1) mon1 tr1 s1⌝ :=
        Entails.trans (sep_mono hBackExec .rfl) (execAtRawCore_apply A ⟨hrun1, hpc1, hlast1⟩)
      exact Entails.trans (Entails.trans hStep1 (bupd_mono hStep2)) bupd_trans
    have hHdrExec :
        iprop((tok ∗ ownTraceAtCore A.view DivW (tr.length - 1) s) ∗
          Inv r) ⊢ ExecAtRawCore A (fun _ => False) pc_hdr :=
      reachesRawCore_bind_eq A (hMid r) hMidCont
    have hStep1 :
        iprop(((tok ∗ ownTraceAtCore A.view DivW idx st) ∗ Inv r) ∗
          (StateInterpMonCore A.view DivW mon s ∗ StopTraceInterpHMonCore A.view DivW box.val horizon tr)) ⊢
        |==> iprop(((tok ∗
            ownTraceAtCore A.view DivW (tr.length - 1) s) ∗ Inv r) ∗
          StateInterpTraceHMonCore A.view DivW box.val horizon tr mon s) := by
      have hdrop :
          iprop(((tok ∗ ownTraceAtCore A.view DivW idx st) ∗ Inv r) ∗
            (StateInterpMonCore A.view DivW mon s ∗ StopTraceInterpHMonCore A.view DivW box.val horizon tr)) ⊢
          iprop((tok ∗ Inv r) ∗
            (StateInterpMonCore A.view DivW mon s ∗ StopTraceInterpHMonCore A.view DivW box.val horizon tr)) :=
        sep_mono (sep_mono upred_sep_elim_l .rfl) .rfl
      have halloc :
          iprop((tok ∗ Inv r) ∗
            (StateInterpMonCore A.view DivW mon s ∗ StopTraceInterpHMonCore A.view DivW box.val horizon tr)) ⊢
          |==> iprop((tok ∗ Inv r) ∗
            (StateInterpMonCore A.view DivW mon s ∗
              (StopTraceInterpHMonCore A.view DivW box.val horizon tr ∗
                ownTraceAtCore A.view DivW (tr.length - 1) s))) :=
        Entails.trans
          (sep_mono .rfl (Entails.trans (sep_mono .rfl (stopTraceInterpHMonCore_alloc_traceAt A.view DivW hgetLast)) bupd_frame_left))
          bupd_frame_left
      have hrearr :
          iprop((tok ∗ Inv r) ∗
            (StateInterpMonCore A.view DivW mon s ∗
              (StopTraceInterpHMonCore A.view DivW box.val horizon tr ∗
                ownTraceAtCore A.view DivW (tr.length - 1) s))) ⊢
          iprop(((tok ∗
              ownTraceAtCore A.view DivW (tr.length - 1) s) ∗ Inv r) ∗
            StateInterpTraceHMonCore A.view DivW box.val horizon tr mon s) := by
        unfold StateInterpTraceHMonCore
        refine Entails.trans (sep_mono .rfl sep_assoc.2) ?_
        refine Entails.trans (sep_mono .rfl sep_comm.1) ?_
        refine Entails.trans sep_assoc.2 ?_
        refine sep_mono ?_ .rfl
        refine Entails.trans sep_assoc.1 ?_
        refine Entails.trans (sep_mono .rfl sep_comm.1) ?_
        exact sep_assoc.2
      exact Entails.trans hdrop (Entails.trans halloc (bupd_mono hrearr))
    have hStep2 :
        iprop(((tok ∗
            ownTraceAtCore A.view DivW (tr.length - 1) s) ∗ Inv r) ∗
          StateInterpTraceHMonCore A.view DivW box.val horizon tr mon s) ⊢
        |==> ⌜SafeRunTraceMonCore M.statusOf M.osOf (M.Step M.defaultProg) A.exclMonReady A.exclMonNext (fun _ => False)
          (addHorizonMonCore box.val horizon) mon tr s⌝ :=
      Entails.trans (sep_mono hHdrExec .rfl) (execAtRawCore_apply A ⟨hrun, hpc, hlast⟩)
    exact Entails.trans (Entails.trans hStep1 (bupd_mono hStep2)) bupd_trans

private theorem adequacy_safeRunTrace_raw_core {M : Machine} {Regs DivW : Type}
    (A : LinuxModelArch M Regs DivW)
    {onExit : ProcessOutcome → Prop} {onStop : StopPredCore M.State}
    {s0 : M.State} {entryPc : BitVec 64} {f0 : MachineFragCore Regs LinuxUR}
    (hrun : M.statusOf s0 = .Running)
    (hpc : A.statePc s0 = entryPc)
    (hva : UserVaMappedCore A.view.vaCfg.vaLimit (A.view.stateMem s0))
    (hsig : SigStateInvCore (A.view.stateOs s0))
    (hrel : MachineRelPropCore A.view s0 f0)
    (hexec : iprop(ownFragCore A.view DivW f0 ∗ ownStopTraceCore A.view DivW onStop) ⊢
      ExecAtStrictRawCore A onExit entryPc)
    (hinv : A.view.stateInv s0 := by trivial)
    (hmon : ExclMonOptRel false f0.exclMon := by first | assumption | trivial)
    (hhw : HwMonRel A.view s0 f0.hwMon := by
      first | assumption | exact ⟨trivial, (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩) :
    SafeRunTraceCore M.statusOf M.osOf (M.Step M.defaultProg) onExit onStop [s0] s0 := by
  have hstep :
      iprop((ownFragCore A.view DivW f0 ∗ ownStopTraceCore A.view DivW onStop) ∗
        StateInterpTraceHMonCore A.view DivW (fun _ => onStop) none [s0] false s0) ⊢
      |==> ⌜SafeRunTraceMonCore M.statusOf M.osOf (M.Step M.defaultProg) A.exclMonReady A.exclMonNext onExit
        (addHorizonMonCore (fun _ => onStop) none) false [s0] s0⌝ := by
    have h1 : ExecAtStrictRawCore A onExit entryPc ⊢
        iprop(⌜M.statusOf s0 = .Running ∧ A.statePc s0 = entryPc ∧ ([s0] : List M.State).getLast? = some s0⌝ -∗
          StateInterpTraceHMonCore A.view DivW (fun _ => onStop) none [s0] false s0 -∗
          |==> ⌜SafeRunTraceMonCore M.statusOf M.osOf (M.Step M.defaultProg) A.exclMonReady A.exclMonNext onExit
            (addHorizonMonCore (fun _ => onStop) none) false [s0] s0⌝) := by
      unfold ExecAtStrictRawCore
      exact Entails.trans (forall_elim ⟨fun _ => onStop⟩)
        (Entails.trans (forall_elim none)
          (Entails.trans (forall_elim [s0]) (Entails.trans (forall_elim false) (forall_elim s0))))
    have h2 : ExecAtStrictRawCore A onExit entryPc ⊢
        iprop(StateInterpTraceHMonCore A.view DivW (fun _ => onStop) none [s0] false s0 -∗
          |==> ⌜SafeRunTraceMonCore M.statusOf M.osOf (M.Step M.defaultProg) A.exclMonReady A.exclMonNext onExit
            (addHorizonMonCore (fun _ => onStop) none) false [s0] s0⌝) :=
      Entails.trans (Entails.trans sep_emp.2 (sep_mono h1 (pure_intro ⟨hrun, hpc, rfl⟩))) wand_elim_left
    exact Entails.trans (sep_mono (hexec.trans h2) .rfl) wand_elim_left
  have hpure :
      iprop((ownFragCore A.view DivW f0 ∗ ownStopTraceCore A.view DivW onStop) ∗
        StateInterpTraceHMonCore A.view DivW (fun _ => onStop) none [s0] false s0) ⊢
      ⌜SafeRunTraceMonCore M.statusOf M.osOf (M.Step M.defaultProg) A.exclMonReady A.exclMonNext onExit
        (addHorizonMonCore (fun _ => onStop) none) false [s0] s0⌝ :=
    Entails.trans hstep bupd_pure_elim_core
  let wMach : MachineURCore A.view := authStateCore A.view s0 • ◯V f0
  let wStop : StopTraceURCore M.State DivW :=
    authStopTraceHCore onStop none [s0] • fragStopTraceCore onStop
  let w0 : WorldURCore A.view DivW := (wMach, (wStop, UORA.unit))
  have hwMach : ✓{0} wMach := by
    refine ⟨?_, ?_⟩
    · exact rfl
    · refine ⟨DiscreteVal.mk (s0, false, false), OFE.Dist.rfl, hva, hsig, hinv, ?_, ?_⟩
      · change MachineRelPropCore A.view s0 (UORA.unit • f0)
        rw [UORA.unit_left_id]
        exact hrel
      · exact ⟨by change ExclMonOptRel false (none • f0.exclMon); exact hmon,
               by change HwMonRel A.view s0 (UORA.unit • f0.hwMon)
                  rw [UORA.unit_left_id]
                  exact hhw⟩
  have hwStop : ✓{0} wStop := by
    refine ⟨?_, ?_⟩
    · exact rfl
    · refine ⟨DiscreteVal.mk (((Sum.inl (fun _ => onStop), none), [s0]), (false, ⟨[], false, none, false⟩)), OFE.Dist.rfl,
        ?_, ?_, ?_, ?_⟩
      · intro ag hag
        cases hag
        exact OFE.Dist.rfl
      · intro ag hag
        cases hag
      · intro idx ag hag
        cases hag
      · exact ⟨Or.inl rfl, Or.inl rfl, Or.inl rfl, rfl, rfl, rfl⟩
  have hw0 : ✓{0} w0 := ⟨hwMach, hwStop, UORA.unit_valid.validN⟩
  have hholds :
      (iprop((ownFragCore A.view DivW f0 ∗ ownStopTraceCore A.view DivW onStop) ∗
        StateInterpTraceHMonCore A.view DivW (fun _ => onStop) none [s0] false s0) :
        Iris.UPred (WorldURCore A.view DivW)).holds 0 ⟨w0, hw0⟩ := by
    unfold StateInterpTraceHMonCore
    have hrid : ∀ {T : Type _} [Iris.UORA T] (x : T), x • (UORA.unit : T) = x :=
      fun x => ORA.comm.trans UORA.unit_left_id
    refine ⟨(◯V f0, (fragStopTraceCore onStop, UORA.unit)),
      (authStateCore A.view s0, (authStopTraceHCore onStop none [s0], UORA.unit)), ?_, ?_, ?_⟩
    · have heq : ((◯V f0, (fragStopTraceCore onStop, UORA.unit)) : WorldURCore A.view DivW) •
          ((authStateCore A.view s0, (authStopTraceHCore onStop none [s0], UORA.unit)) : WorldURCore A.view DivW) = w0 :=
        Prod.ext ORA.comm (Prod.ext ORA.comm UORA.unit_left_id)
      show _ ≼ₒ{0} w0; rw [heq]
    · refine ⟨(◯V f0, (UORA.unit, UORA.unit)),
        (UORA.unit, (fragStopTraceCore onStop, UORA.unit)), ?_, ?_, ?_⟩
      · have heq : ((◯V f0, (UORA.unit, UORA.unit)) : WorldURCore A.view DivW) •
            ((UORA.unit, (fragStopTraceCore onStop, UORA.unit)) : WorldURCore A.view DivW) =
            (◯V f0, (fragStopTraceCore onStop, UORA.unit)) :=
          Prod.ext (hrid _) (Prod.ext UORA.unit_left_id UORA.unit_left_id)
        show _ ≼ₒ{0} _; rw [heq]
      · exact ORA.ordN_refl _
      · exact ORA.ordN_refl _
    · refine ⟨(authStateCore A.view s0, (UORA.unit, UORA.unit)),
        (UORA.unit, (authStopTraceHCore onStop none [s0], UORA.unit)), ?_, ?_, ?_⟩
      · have heq : ((authStateCore A.view s0, (UORA.unit, UORA.unit)) : WorldURCore A.view DivW) •
            ((UORA.unit, (authStopTraceHCore onStop none [s0], UORA.unit)) : WorldURCore A.view DivW) =
            (authStateCore A.view s0, (authStopTraceHCore onStop none [s0], UORA.unit)) :=
          Prod.ext (hrid _) (Prod.ext UORA.unit_left_id UORA.unit_left_id)
        show _ ≼ₒ{0} _; rw [heq]
      · exact ORA.ordN_refl _
      · exact ORA.ordN_refl _
  exact (SafeRunTraceMonCore.mono_stop
    (onStop2 := fun _ => onStop)
    (fun _ _ _ h => h.elim id fun ⟨_, hnone, _⟩ => by cases hnone)
    (hpure 0 ⟨w0, hw0⟩ hholds)).to_safeRunTrace

/-! ## Public Interactive Diverging-Loop Adequacy -/

/-- General fragment-parameterized ISA-neutral **demonic** diverging-loop adequacy for interactive
    executions (`f0` may include persistent hardware-monitor resources such as `fragCpuProfile`). -/
public theorem fragInteractive_diverge_loop_adequacy_demonic_core
    {M : Machine} {Regs DivW : Type}
    (A : LinuxModelArch M Regs DivW)
    {s0 : M.State} {entryPc pc_hdr : BitVec 64} {pc_mid : Nat → BitVec 64}
    {f0 : MachineFragCore Regs LinuxUR}
    {Inv Mid : Nat → Iris.UPred (WorldURCore A.view DivW)}
    {evsAt : Nat → List StdioChannelEvent}
    (hrun : M.statusOf s0 = .Running)
    (hpc : A.statePc s0 = entryPc)
    (hva : UserVaMappedCore A.view.vaCfg.vaLimit (A.view.stateMem s0))
    (hsig : SigStateInvCore (A.view.stateOs s0))
    (hrel : MachineRelPropCore A.view s0 f0)
    (hne : ∀ r, pc_mid r ≠ pc_hdr)
    (hEntry : ReachesRawCore A (fun _ => False) entryPc
      (ownFragCore A.view DivW f0)
      (fun pc => iprop(⌜pc = pc_hdr⌝ ∗ Inv 0)))
    (hMid : ∀ r, ReachesRawCore A (fun _ => False) pc_hdr (Inv r)
      (fun pc => iprop(⌜pc = pc_mid r⌝ ∗ Mid r)))
    (hBack : ∀ r, ReachesRawCore A (fun _ => False) (pc_mid r) (Mid r)
      (fun pc => iprop(⌜pc = pc_hdr⌝ ∗ Inv (r + 1))))
    (hInvTrace : ∀ r, Inv r ⊢ ownFragCore A.view DivW (fragChannelTraceCore (evsAt r)))
    (hinv : A.view.stateInv s0 := by trivial)
    (hmon : ExclMonOptRel false f0.exclMon := by first | assumption | trivial)
    (hhw : HwMonRel A.view s0 f0.hwMon := by
      first | assumption | exact ⟨trivial, (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩) :
    ProcessPartialRunsTo M M.defaultProg s0 (fun _ => True) (fun _ => False) ∧
    (∀ sf, M.Steps M.defaultProg s0 sf → M.statusOf sf = .Running) ∧
    (∀ sf, M.Steps M.defaultProg s0 sf →
      ∃ n u, M.Steps M.defaultProg sf u ∧ stdioChannelTrace (A.view.stateOs u).trace = evsAt n) ∧
    (∀ n, M.StepReachesTrace M.defaultProg
      (fun u _ => stdioChannelTrace (A.view.stateOs u).trace = evsAt n) s0 []) := by
  have hSR : ∀ H : Nat,
      SafeRunTraceCore M.statusOf M.osOf (M.Step M.defaultProg) (fun _ => False)
        (fun tr s => H ≤ tr.length ∧ stdioChannelTrace (A.view.stateOs s).trace = evsAt H)
        [s0] s0 := by
    intro H
    let onStopH : StopPredCore M.State :=
      fun tr s => H ≤ tr.length ∧ stdioChannelTrace (A.view.stateOs s).trace = evsAt H
    let tok : Iris.UPred (WorldURCore A.view DivW) :=
      iprop(ownFragCore A.view DivW fragStrictModeCore ∗ ownStopTraceCore A.view DivW onStopH)
    refine adequacy_safeRunTrace_raw_core A hrun hpc hva hsig hrel ?_ hinv hmon hhw
    have hIter := diverge_loop_iter_execAtRawCore A hMid hBack hne hInvTrace H H 0 (Nat.zero_add H)
    unfold ExecAtStrictRawCore
    refine forall_intro fun box => forall_intro fun horizon =>
      forall_intro fun tr => forall_intro fun mon => forall_intro fun s => ?_
    refine wand_intro (upred_sep_pure_elim_r fun ⟨hrunS, hpcS, hlastS⟩ => ?_)
    refine wand_intro ?_
    have ⟨_, hgetLastS⟩ := list_getLast?_eq_getElem? hlastS
    have hEntryExec :
        iprop((tok ∗ ownTraceAtCore A.view DivW (tr.length - 1) s) ∗
          ownFragCore A.view DivW f0) ⊢
          ExecAtRawCore A (fun _ => False) entryPc :=
      reachesRawCore_bind_eq A hEntry (hIter (tr.length - 1) s (Nat.zero_le _))
    have hStep1 :
        iprop((ownFragCore A.view DivW f0 ∗
            ownStopTraceCore A.view DivW onStopH) ∗
          StateInterpTraceHMonCore A.view DivW box.val horizon tr mon s) ⊢
        |==> iprop(((tok ∗
              ownTraceAtCore A.view DivW (tr.length - 1) s) ∗
            ownFragCore A.view DivW f0) ∗
          StateInterpTraceHMonCore A.view DivW box.val horizon tr mon s) := by
      unfold StateInterpTraceHMonCore
      have halloc :
          iprop((ownFragCore A.view DivW f0 ∗
              ownStopTraceCore A.view DivW onStopH) ∗
            (StateInterpMonCore A.view DivW mon s ∗
              StopTraceInterpHMonCore A.view DivW box.val horizon tr)) ⊢
          |==> iprop((ownFragCore A.view DivW f0 ∗
              ownStopTraceCore A.view DivW onStopH) ∗
            ((StateInterpMonCore A.view DivW mon s ∗ ownFragCore A.view DivW fragStrictModeCore) ∗
              (StopTraceInterpHMonCore A.view DivW box.val horizon tr ∗
                ownTraceAtCore A.view DivW (tr.length - 1) s))) := by
        have hsi' :
            iprop(StateInterpMonCore A.view DivW mon s ∗
              StopTraceInterpHMonCore A.view DivW box.val horizon tr) ⊢
            |==> iprop((StateInterpMonCore A.view DivW mon s ∗ ownFragCore A.view DivW fragStrictModeCore) ∗
              (StopTraceInterpHMonCore A.view DivW box.val horizon tr ∗
                ownTraceAtCore A.view DivW (tr.length - 1) s)) := by
          refine Entails.trans (sep_mono (stateInterpOomMonCore_mint_strictMode A.view DivW mon s)
            (stopTraceInterpHMonCore_alloc_traceAt A.view DivW (onStop := box.val) (horizon := horizon) hgetLastS)) ?_
          exact Entails.trans bupd_frame_right (Entails.trans (bupd_mono bupd_frame_left) bupd_trans)
        exact Entails.trans (sep_mono .rfl hsi') bupd_frame_left
      have hrearr :
          iprop((ownFragCore A.view DivW f0 ∗
              ownStopTraceCore A.view DivW onStopH) ∗
            ((StateInterpMonCore A.view DivW mon s ∗ ownFragCore A.view DivW fragStrictModeCore) ∗
              (StopTraceInterpHMonCore A.view DivW box.val horizon tr ∗
                ownTraceAtCore A.view DivW (tr.length - 1) s))) ⊢
          iprop(((tok ∗
                ownTraceAtCore A.view DivW (tr.length - 1) s) ∗
              ownFragCore A.view DivW f0) ∗
            (StateInterpMonCore A.view DivW mon s ∗
              StopTraceInterpHMonCore A.view DivW box.val horizon tr)) := by
        dsimp only [tok]
        have h1 :
            iprop((StateInterpMonCore A.view DivW mon s ∗ ownFragCore A.view DivW fragStrictModeCore) ∗
              (StopTraceInterpHMonCore A.view DivW box.val horizon tr ∗
                ownTraceAtCore A.view DivW (tr.length - 1) s)) ⊢
            iprop((ownFragCore A.view DivW fragStrictModeCore ∗ ownTraceAtCore A.view DivW (tr.length - 1) s) ∗
              (StateInterpMonCore A.view DivW mon s ∗ StopTraceInterpHMonCore A.view DivW box.val horizon tr)) := by
          refine Entails.trans (sep_mono sep_comm.1 sep_comm.1) ?_
          refine Entails.trans sep_assoc.1 ?_
          refine Entails.trans (sep_mono .rfl (Entails.trans sep_assoc.2 (Entails.trans (sep_mono sep_comm.1 .rfl) sep_assoc.1))) ?_
          exact sep_assoc.2
        refine Entails.trans (sep_mono .rfl h1) ?_
        refine Entails.trans sep_assoc.2 ?_
        refine sep_mono ?_ .rfl
        refine Entails.trans sep_comm.1 ?_
        refine Entails.trans (sep_mono .rfl sep_comm.1) ?_
        refine Entails.trans sep_assoc.2 ?_
        refine sep_mono ?_ .rfl
        exact Entails.trans sep_assoc.1 (Entails.trans (sep_mono .rfl sep_comm.1) sep_assoc.2)
      exact Entails.trans halloc (bupd_mono hrearr)
    have hStep2 :
        iprop(((tok ∗
              ownTraceAtCore A.view DivW (tr.length - 1) s) ∗
            ownFragCore A.view DivW f0) ∗
          StateInterpTraceHMonCore A.view DivW box.val horizon tr mon s) ⊢
        |==> ⌜SafeRunTraceMonCore M.statusOf M.osOf (M.Step M.defaultProg) A.exclMonReady A.exclMonNext (fun _ => False)
          (addHorizonMonCore box.val horizon) mon tr s⌝ :=
      Entails.trans (sep_mono hEntryExec .rfl) (execAtRawCore_apply A ⟨hrunS, hpcS, hlastS⟩)
    exact Entails.trans (Entails.trans hStep1 (bupd_mono hStep2)) bupd_trans
  have hStepFrom : ∀ sf, M.Steps M.defaultProg s0 sf →
      M.statusOf sf = .Running ∧ (∃ sf', M.Step M.defaultProg sf sf') ∧
      ∃ n u, M.Steps M.defaultProg sf u ∧ stdioChannelTrace (A.view.stateOs u).trace = evsAt n := by
    intro sf hsteps
    obtain ⟨k, hk⟩ := A.opLaws.steps_to_stepsN hsteps
    have hlen : ([s0] : List M.State).length + k < k + 2 := by simp; omega
    obtain ⟨tr', hsafe', hrunSf, hprogSf⟩ := safeRunTraceCore_stepsN_advance (hSR (k + 2)) hk hlen
    obtain ⟨_, u, hrest, _, _, hchU⟩ := safeRunTraceCore_reaches_stop A.opLaws hsafe'
    exact ⟨hrunSf, hprogSf, k + 2, u, hrest, hchU⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s' tr hst
    have hsteps : M.Steps M.defaultProg s0 s' := stepsTrace_to_steps_core A.opLaws hst
    obtain ⟨hrunSf, hprogSf, _⟩ := hStepFrom s' hsteps
    exact ⟨trivial, Or.inr (Or.inr ⟨hrunSf, hprogSf⟩)⟩
  · intro sf hsteps
    exact (hStepFrom sf hsteps).1
  · intro sf hsteps
    exact (hStepFrom sf hsteps).2.2
  · intro n
    have hsr : M.StepReachesTrace M.defaultProg
        (fun u _ => ∃ tr' : List M.State, M.statusOf u = .Running ∧ n ≤ tr'.length ∧
          stdioChannelTrace (A.view.stateOs u).trace = evsAt n) s0 [] :=
      safeRunTraceCore_stepReachesTrace_stop A.opLaws (hSR n) []
    refine A.opLaws.stepReachesTrace_ind
      (P := fun s tr => M.StepReachesTrace M.defaultProg
        (fun u _ => stdioChannelTrace (A.view.stateOs u).trace = evsAt n) s tr)
      (fun u _ h => by rcases h with ⟨_, _, _, hch⟩; exact A.opLaws.stepReachesTrace_here hch)
      (fun _ _ hrun hprog _ ih => A.opLaws.stepReachesTrace_step hrun hprog ih) hsr

/-- ISA-neutral demonic diverging-loop adequacy for interactive full-state executions. -/
public theorem fullStateInteractive_diverge_loop_adequacy_demonic_core
    {M : Machine} {Regs DivW : Type}
    (A : LinuxModelArch M Regs DivW)
    (g : VaGranularity)
    {s0 : M.State} {entryPc pc_hdr : BitVec 64} {pc_mid : Nat → BitVec 64}
    {Inv Mid : Nat → Iris.UPred (WorldURCore A.view DivW)}
    {evsAt : Nat → List StdioChannelEvent}
    (hrun : M.statusOf s0 = .Running)
    (hpc : A.statePc s0 = entryPc)
    (hva : UserVaMappedCore A.view.vaCfg.vaLimit (A.view.stateMem s0))
    (hsig : SigStateInvCore (A.view.stateOs s0))
    (hfd0 : (A.view.stateOs s0).fs.fds 0#64 = some (stdioStdinFd 0))
    (hfd1 : (A.view.stateOs s0).fs.fds 1#64 = some stdioOutFd)
    (hfd2 : (A.view.stateOs s0).fs.fds 2#64 = some stdioOutFd)
    (hpos0 : (A.view.stateOs s0).fs.stdinPos = 0)
    (hclosed0 : (A.view.stateOs s0).fs.stdioClosed = 0#3)
    (hne : ∀ r, pc_mid r ≠ pc_hdr)
    (hEntry : ReachesRawCore A (fun _ => False) entryPc
      (ownFragCore A.view DivW (fullStateInteractiveFragAtCore A.view g s0))
      (fun pc => iprop(⌜pc = pc_hdr⌝ ∗ Inv 0)))
    (hMid : ∀ r, ReachesRawCore A (fun _ => False) pc_hdr (Inv r)
      (fun pc => iprop(⌜pc = pc_mid r⌝ ∗ Mid r)))
    (hBack : ∀ r, ReachesRawCore A (fun _ => False) (pc_mid r) (Mid r)
      (fun pc => iprop(⌜pc = pc_hdr⌝ ∗ Inv (r + 1))))
    (hInvTrace : ∀ r, Inv r ⊢ ownFragCore A.view DivW (fragChannelTraceCore (evsAt r)))
    (hcwd : (A.view.stateOs s0).fs.cwd = rootInodeId := by rfl)
    (humask : (A.view.stateOs s0).fs.umask = 0o022#16 := by rfl)
    (hicache : ∀ a, (A.view.stateMem s0).perm a = some .rx → 5 ≤ A.view.stateIcacheRank s0 a := by
      intro _ _; exact Nat.le_refl 5)
    (hinv : A.view.stateInv s0 := by trivial)
    (hofd : FsOfdInv (A.view.stateOs s0).fs := by
      first | exact fsOfdInv_initFsState _ | exact fsOfdInv_empty) :
    ProcessPartialRunsTo M M.defaultProg s0 (fun _ => True) (fun _ => False) ∧
    (∀ sf, M.Steps M.defaultProg s0 sf → M.statusOf sf = .Running) ∧
    (∀ sf, M.Steps M.defaultProg s0 sf →
      ∃ n u, M.Steps M.defaultProg sf u ∧ stdioChannelTrace (A.view.stateOs u).trace = evsAt n) ∧
    (∀ n, M.StepReachesTrace M.defaultProg
      (fun u _ => stdioChannelTrace (A.view.stateOs u).trace = evsAt n) s0 []) :=
  fragInteractive_diverge_loop_adequacy_demonic_core A hrun hpc hva hsig
    (machineRelPropCore_fullStateInteractiveFragAt A.view g hfd0 hfd1 hfd2 hpos0 hclosed0 hcwd humask hicache hofd)
    hne hEntry hMid hBack hInvTrace hinv
    (by rw [fullStateInteractiveFragAtCore_eq_struct]; trivial)
    (by rw [fullStateInteractiveFragAtCore_eq_struct]; exact ⟨trivial, (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩)

/-- ISA-neutral diverging-loop adequacy for interactive full-state executions:
    forgets the demonic `StepReachesTrace` progress of
    `fullStateInteractive_diverge_loop_adequacy_demonic_core` to existential reachability. -/
public theorem fullStateInteractive_diverge_loop_adequacy_core
    {M : Machine} {Regs DivW : Type}
    (A : LinuxModelArch M Regs DivW)
    (g : VaGranularity)
    {s0 : M.State} {entryPc pc_hdr : BitVec 64} {pc_mid : Nat → BitVec 64}
    {Inv Mid : Nat → Iris.UPred (WorldURCore A.view DivW)}
    {evsAt : Nat → List StdioChannelEvent}
    (hrun : M.statusOf s0 = .Running)
    (hpc : A.statePc s0 = entryPc)
    (hva : UserVaMappedCore A.view.vaCfg.vaLimit (A.view.stateMem s0))
    (hsig : SigStateInvCore (A.view.stateOs s0))
    (hfd0 : (A.view.stateOs s0).fs.fds 0#64 = some (stdioStdinFd 0))
    (hfd1 : (A.view.stateOs s0).fs.fds 1#64 = some stdioOutFd)
    (hfd2 : (A.view.stateOs s0).fs.fds 2#64 = some stdioOutFd)
    (hpos0 : (A.view.stateOs s0).fs.stdinPos = 0)
    (hclosed0 : (A.view.stateOs s0).fs.stdioClosed = 0#3)
    (hne : ∀ r, pc_mid r ≠ pc_hdr)
    (hEntry : ReachesRawCore A (fun _ => False) entryPc
      (ownFragCore A.view DivW (fullStateInteractiveFragAtCore A.view g s0))
      (fun pc => iprop(⌜pc = pc_hdr⌝ ∗ Inv 0)))
    (hMid : ∀ r, ReachesRawCore A (fun _ => False) pc_hdr (Inv r)
      (fun pc => iprop(⌜pc = pc_mid r⌝ ∗ Mid r)))
    (hBack : ∀ r, ReachesRawCore A (fun _ => False) (pc_mid r) (Mid r)
      (fun pc => iprop(⌜pc = pc_hdr⌝ ∗ Inv (r + 1))))
    (hInvTrace : ∀ r, Inv r ⊢ ownFragCore A.view DivW (fragChannelTraceCore (evsAt r)))
    (hcwd : (A.view.stateOs s0).fs.cwd = rootInodeId := by rfl)
    (humask : (A.view.stateOs s0).fs.umask = 0o022#16 := by rfl)
    (hicache : ∀ a, (A.view.stateMem s0).perm a = some .rx → 5 ≤ A.view.stateIcacheRank s0 a := by
      intro _ _; exact Nat.le_refl 5)
    (hinv : A.view.stateInv s0 := by trivial)
    (hofd : FsOfdInv (A.view.stateOs s0).fs := by
      first | exact fsOfdInv_initFsState _ | exact fsOfdInv_empty) :
    ProcessPartialRunsTo M M.defaultProg s0 (fun _ => True) (fun _ => False) ∧
    (∀ sf, M.Steps M.defaultProg s0 sf → M.statusOf sf = .Running) ∧
    (∀ sf, M.Steps M.defaultProg s0 sf →
      ∃ n u, M.Steps M.defaultProg sf u ∧ stdioChannelTrace (A.view.stateOs u).trace = evsAt n) ∧
    (∀ n, ∃ u, M.Steps M.defaultProg s0 u ∧ stdioChannelTrace (A.view.stateOs u).trace = evsAt n) := by
  obtain ⟨hpart, hdiv, hsound, hdem⟩ :=
    fullStateInteractive_diverge_loop_adequacy_demonic_core A g
      hrun hpc hva hsig hfd0 hfd1 hfd2 hpos0 hclosed0 hne hEntry hMid hBack hInvTrace hcwd humask hicache hinv hofd
  refine ⟨hpart, hdiv, hsound, fun n => ?_⟩
  refine A.opLaws.stepReachesTrace_ind
    (P := fun s _ => ∃ u, M.Steps M.defaultProg s u ∧ stdioChannelTrace (A.view.stateOs u).trace = evsAt n)
    (fun u _ h => ⟨u, A.opLaws.steps_refl _, h⟩)
    (fun _ _ _ hprog _ ih => by
      obtain ⟨s', hstep⟩ := hprog
      obtain ⟨u, hrest, hu⟩ := ih s' hstep
      exact ⟨u, A.opLaws.steps_step hstep hrest, hu⟩) (hdem n)

/-! ## Public OOM-Tolerant Interactive Diverging-Loop Adequacy -/

private theorem steps_trans_core {M : Machine} (L : MachineOpLaws M)
    {s1 s2 s3 : M.State}
    (h12 : M.Steps M.defaultProg s1 s2) (h23 : M.Steps M.defaultProg s2 s3) :
    M.Steps M.defaultProg s1 s3 := by
  obtain ⟨k, hk⟩ := L.steps_to_stepsN h12
  clear h12
  induction hk with
  | zero => exact h23
  | succ hstep _ ih => exact L.steps_step hstep (ih h23)

private theorem stateInterpOomMonCore_channelTrace_eq {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) (allowOom mon : Bool) (s : State)
    (evs : List StdioChannelEvent) :
    iprop(StateInterpOomMonCore V DivW allowOom mon s ∗ ownFragCore V DivW (fragChannelTraceCore evs)) ⊢
      ⌜stdioChannelTrace (V.stateOs s).trace = evs⌝ := by
  refine Entails.trans
    (stateInterpOomMonCore_ownFragCore_rel V DivW allowOom mon s (fragChannelTraceCore evs)) ?_
  refine pure_elim' fun hrel => pure_intro ?_
  have hstrip := machineRelPropOomCore_stripOom V hrel
  have heq : (fragChannelTraceCore (Regs := Regs) evs).stripOom = fragChannelTraceCore evs := rfl
  rw [heq] at hstrip
  exact linuxMemRel_channelTrace_eq ((machineRelPropCore_iff_linux V s _).mp hstrip).2.2.2.2

private theorem diverge_loop_iter_oom_execAtRawCore {M : Machine} {Regs DivW : Type}
    (A : LinuxModelArch M Regs DivW)
    {pc_hdr : BitVec 64} {pc_mid : Nat → BitVec 64}
    {Inv Mid : Nat → Iris.UPred (WorldURCore A.view DivW)}
    {evsAt : Nat → List StdioChannelEvent}
    (hMid : ∀ r, ReachesRawCore A (fun _ => False) pc_hdr (Inv r)
      (fun pc => iprop(⌜pc = pc_mid r⌝ ∗ Mid r)))
    (hBack : ∀ r, ReachesRawCore A (fun _ => False) (pc_mid r) (Mid r)
      (fun pc => iprop(⌜pc = pc_hdr⌝ ∗ Inv (r + 1))))
    (hInvTrace : ∀ r, Inv r ⊢ ownFragCore A.view DivW (fragChannelTraceCore (evsAt r)))
    (H : Nat) :
    let onStopH : M.State → Prop :=
      fun s => stdioChannelTrace (A.view.stateOs s).trace = evsAt H
    ∀ k : Nat, ∀ r : Nat, r + k = H →
      iprop(ownOomStopCore A.view DivW onStopH ∗ Inv r) ⊢
        ExecAtRawCore A (fun _ => False) pc_hdr := by
  intro onStopH k
  induction k with
  | zero =>
    intro r hr
    have hrH : r = H := by omega
    subst hrH
    refine execAtRawCore_oom_stop_of_obs A fun s mon _ _ => ?_
    exact Entails.trans (sep_mono .rfl (hInvTrace r))
      (stateInterpOomMonCore_channelTrace_eq A.view DivW true mon s (evsAt r))
  | succ k ih =>
    intro r hr
    exact reachesRawCore_bind_eq A (hMid r)
      (reachesRawCore_bind_eq A (hBack r) (ih (r + 1) (by omega)))

private theorem stepsN_oom_advance {M : Machine} {Regs DivW : Type}
    (A : LinuxModelArch M Regs DivW) {evsAt : Nat → List StdioChannelEvent}
    {k : Nat} {u sf : M.State}
    (hsteps : StepsNCore M M.defaultProg k u sf) :
    ∃ L : Nat, ∀ N : Nat, L < (evsAt N).length →
      SafeRunOomOrCore M.statusOf M.osOf (M.Step M.defaultProg) (fun _ => False)
        (fun s => stdioChannelTrace (A.view.stateOs s).trace = evsAt N) u →
      SafeRunOomOrCore M.statusOf M.osOf (M.Step M.defaultProg) (fun _ => False)
        (fun s => stdioChannelTrace (A.view.stateOs s).trace = evsAt N) sf ∧
      (stdioChannelTrace (A.view.stateOs sf).trace).length ≤ L := by
  induction hsteps with
  | zero =>
    refine ⟨(stdioChannelTrace (A.view.stateOs _).trace).length, fun _ _ hsafe =>
      ⟨hsafe, Nat.le_refl _⟩⟩
  | succ h1 _ ih =>
    rename_i s1 s2 _ _
    obtain ⟨L', hL'⟩ := ih
    refine ⟨max (stdioChannelTrace (A.view.stateOs s1).trace).length L', fun N hN hsafe => ?_⟩
    cases hsafe with
    | exited _ hf => exact False.elim hf
    | signaled _ hf => exact False.elim hf
    | oom hst =>
      have hr := A.opLaws.step_status_running h1
      rw [hst] at hr; cases hr
    | stop _ hstop =>
      have hlen : (stdioChannelTrace (A.view.stateOs s1).trace).length = (evsAt N).length :=
        congrArg List.length hstop
      omega
    | step _ _ hnext =>
      obtain ⟨hsafe_sf, hle_sf⟩ := hL' N (by omega) (hnext s2 h1)
      exact ⟨hsafe_sf, Nat.le_trans hle_sf (Nat.le_max_right _ _)⟩

private theorem safeRunOomOrCore_reaches_stop_of_noOom {M : Machine} (L : MachineOpLaws M)
    {onOomStop : M.State → Prop} {s : M.State}
    (h : SafeRunOomOrCore M.statusOf M.osOf (M.Step M.defaultProg) (fun _ => False) onOomStop s)
    (hnoOom : ∀ u, M.Steps M.defaultProg s u → M.statusOf u ≠ .OutOfMemory) :
    ∃ u, M.Steps M.defaultProg s u ∧ M.statusOf u = .Running ∧ onOomStop u := by
  induction h with
  | exited _ hf => exact False.elim hf
  | signaled _ hf => exact False.elim hf
  | oom hst => exact False.elim (hnoOom _ (L.steps_refl _) hst)
  | stop hrun hstop => exact ⟨_, L.steps_refl _, hrun, hstop⟩
  | step _ hprog _ ih =>
    obtain ⟨s', hstep⟩ := hprog
    obtain ⟨u, hrest, hrun, hstop⟩ := ih s' hstep (fun u hu => hnoOom u (L.steps_step hstep hu))
    exact ⟨u, L.steps_step hstep hrest, hrun, hstop⟩

private theorem safeRunOomOrCore_stepReachesTrace_stop_of_noOom {M : Machine} (L : MachineOpLaws M)
    {onOomStop : M.State → Prop} {s : M.State}
    (h : SafeRunOomOrCore M.statusOf M.osOf (M.Step M.defaultProg) (fun _ => False) onOomStop s)
    (hnoOom : ∀ u, M.Steps M.defaultProg s u → M.statusOf u ≠ .OutOfMemory) :
    ∀ etr : List M.Effect,
      M.StepReachesTrace M.defaultProg (fun u _ => M.statusOf u = .Running ∧ onOomStop u) s etr := by
  induction h with
  | exited _ hf => intro _; exact False.elim hf
  | signaled _ hf => intro _; exact False.elim hf
  | oom hst => intro _; exact False.elim (hnoOom _ (L.steps_refl _) hst)
  | stop hrun hstop => intro _; exact L.stepReachesTrace_here ⟨hrun, hstop⟩
  | step hrun hprog _ ih =>
    intro etr
    exact L.stepReachesTrace_step hrun hprog fun s' hstep =>
      ih s' hstep (fun u hu => hnoOom u (L.steps_step hstep hu))
        (etr ++ L.stepEffects M.defaultProg _ s')

/-- ISA-neutral OOM-tolerant demonic diverging-loop adequacy for interactive full-state
    executions: given an entry transition from `fragOomAllowedCore ∗ fullStateInteractiveFragAtCore`
    to loop header `pc_hdr` with `Inv 0`, loop iterations `pc_hdr → pc_mid r → pc_hdr` preserving
    `fragChannelTraceCore (evsAt r)`, and unbounded channel-trace lengths `∀ L, ∃ N, L < (evsAt N).length`,
    concludes:
    1. unconditional OOM-tolerant step safety (`ProcessPartialRunsTo ... (fun _ => True) (fun _ => True)`),
    2. assuming no reachable state hits `.OutOfMemory`, perpetual execution, finite-prefix
       channel-trace soundness, and demonic channel-trace progress (`StepReachesTrace`). -/
public theorem fullStateInteractive_diverge_loop_adequacy_oom_demonic_core
    {M : Machine} {Regs DivW : Type}
    (A : LinuxModelArch M Regs DivW)
    (g : VaGranularity)
    {s0 : M.State} {entryPc pc_hdr : BitVec 64} {pc_mid : Nat → BitVec 64}
    {Inv Mid : Nat → Iris.UPred (WorldURCore A.view DivW)}
    {evsAt : Nat → List StdioChannelEvent}
    (hrun : M.statusOf s0 = .Running)
    (hpc : A.statePc s0 = entryPc)
    (hva : UserVaMappedCore A.view.vaCfg.vaLimit (A.view.stateMem s0))
    (hsig : SigStateInvCore (A.view.stateOs s0))
    (hfd0 : (A.view.stateOs s0).fs.fds 0#64 = some (stdioStdinFd 0))
    (hfd1 : (A.view.stateOs s0).fs.fds 1#64 = some stdioOutFd)
    (hfd2 : (A.view.stateOs s0).fs.fds 2#64 = some stdioOutFd)
    (hpos0 : (A.view.stateOs s0).fs.stdinPos = 0)
    (hclosed0 : (A.view.stateOs s0).fs.stdioClosed = 0#3)
    (hcwd : (A.view.stateOs s0).fs.cwd = rootInodeId)
    (humask : (A.view.stateOs s0).fs.umask = 0o022#16)
    (hne : ∀ r, pc_mid r ≠ pc_hdr)
    (hEntry : ReachesRawCore A (fun _ => False) entryPc
      (iprop(ownFragCore A.view DivW fragOomAllowedCore ∗
        ownFragCore A.view DivW (fullStateInteractiveFragAtCore A.view g s0)))
      (fun pc => iprop(⌜pc = pc_hdr⌝ ∗ Inv 0)))
    (hMid : ∀ r, ReachesRawCore A (fun _ => False) pc_hdr (Inv r)
      (fun pc => iprop(⌜pc = pc_mid r⌝ ∗ Mid r)))
    (hBack : ∀ r, ReachesRawCore A (fun _ => False) (pc_mid r) (Mid r)
      (fun pc => iprop(⌜pc = pc_hdr⌝ ∗ Inv (r + 1))))
    (hInvTrace : ∀ r, Inv r ⊢ ownFragCore A.view DivW (fragChannelTraceCore (evsAt r)))
    (hGrow : ∀ L : Nat, ∃ N : Nat, L < (evsAt N).length)
    (hicache : ∀ a, (A.view.stateMem s0).perm a = some .rx → 5 ≤ A.view.stateIcacheRank s0 a := by
      intro _ _; exact Nat.le_refl 5)
    (hinv : A.view.stateInv s0 := by trivial)
    (hofd : FsOfdInv (A.view.stateOs s0).fs := by
      first | exact fsOfdInv_initFsState _ | exact fsOfdInv_empty) :
    ProcessPartialRunsTo M M.defaultProg s0 (fun _ => True) (fun _ => True) ∧
    ((∀ s, M.Steps M.defaultProg s0 s → M.statusOf s ≠ .OutOfMemory) →
      (∀ sf, M.Steps M.defaultProg s0 sf → M.statusOf sf = .Running) ∧
      (∀ sf, M.Steps M.defaultProg s0 sf →
        ∃ n u, M.Steps M.defaultProg sf u ∧ stdioChannelTrace (A.view.stateOs u).trace = evsAt n) ∧
      (∀ n, M.StepReachesTrace M.defaultProg
        (fun u _ => stdioChannelTrace (A.view.stateOs u).trace = evsAt n) s0 [])) := by
  have _ := hne
  have hrel : MachineRelPropOomCore A.view true s0 (fullStateInteractiveFragAtCore A.view g s0) :=
    machineRelPropCore_to_oom_true A.view
      (machineRelPropCore_fullStateInteractiveFragAt A.view g hfd0 hfd1 hfd2 hpos0 hclosed0 hcwd humask hicache hofd)
      (by rw [fullStateInteractiveFragAtCore_eq_struct]; rfl)
  have hSR : ∀ H : Nat,
      SafeRunOomOrCore M.statusOf M.osOf (M.Step M.defaultProg) (fun _ => False)
        (fun s => stdioChannelTrace (A.view.stateOs s).trace = evsAt H) s0 := by
    intro H
    let onStopH : M.State → Prop :=
      fun s => stdioChannelTrace (A.view.stateOs s).trace = evsAt H
    have hexec :
        iprop(ownOomStopCore A.view DivW onStopH ∗
          (ownFragCore A.view DivW fragOomAllowedCore ∗
            ownFragCore A.view DivW (fullStateInteractiveFragAtCore A.view g s0))) ⊢
          ExecAtRawCore A (fun _ => False) entryPc :=
      reachesRawCore_bind_eq A hEntry
        (diverge_loop_iter_oom_execAtRawCore A hMid hBack hInvTrace H H 0 (Nat.zero_add H))
    exact adequacy_safeRunOomOr_raw_core A hrun hpc hva hrel
      (Entails.trans sep_comm.1 hexec) hsig hinv
  refine ⟨?_, fun hnoOom => ⟨?_, ?_, ?_⟩⟩
  · intro sf tr hst
    have hsteps : M.Steps M.defaultProg s0 sf := stepsTrace_to_steps_core A.opLaws hst
    obtain ⟨k, hk⟩ := A.opLaws.steps_to_stepsN hsteps
    obtain ⟨L, hL⟩ := stepsN_oom_advance A (evsAt := evsAt) hk
    obtain ⟨N, hN⟩ := hGrow L
    obtain ⟨hsafe_sf, hle_sf⟩ := hL N hN (hSR N)
    cases hsafe_sf with
    | exited _ hf => exact False.elim hf
    | signaled _ hf => exact False.elim hf
    | oom hoom => exact ⟨trivial, Or.inr (Or.inl ⟨hoom, trivial⟩)⟩
    | stop _ hstop =>
      have hlen : (stdioChannelTrace (A.view.stateOs sf).trace).length = (evsAt N).length :=
        congrArg List.length hstop
      omega
    | step hrun_sf hprog_sf _ => exact ⟨trivial, Or.inr (Or.inr ⟨hrun_sf, hprog_sf⟩)⟩
  · intro sf hsteps
    obtain ⟨k, hk⟩ := A.opLaws.steps_to_stepsN hsteps
    obtain ⟨L, hL⟩ := stepsN_oom_advance A (evsAt := evsAt) hk
    obtain ⟨N, hN⟩ := hGrow L
    obtain ⟨hsafe_sf, hle_sf⟩ := hL N hN (hSR N)
    cases hsafe_sf with
    | exited _ hf => exact False.elim hf
    | signaled _ hf => exact False.elim hf
    | oom hoom => exact False.elim (hnoOom sf hsteps hoom)
    | stop _ hstop =>
      have hlen : (stdioChannelTrace (A.view.stateOs sf).trace).length = (evsAt N).length :=
        congrArg List.length hstop
      omega
    | step hrun_sf _ _ => exact hrun_sf
  · intro sf hsteps
    obtain ⟨k, hk⟩ := A.opLaws.steps_to_stepsN hsteps
    obtain ⟨L, hL⟩ := stepsN_oom_advance A (evsAt := evsAt) hk
    obtain ⟨N, hN⟩ := hGrow L
    obtain ⟨hsafe_sf, _⟩ := hL N hN (hSR N)
    obtain ⟨u, hrest, _, hchU⟩ :=
      safeRunOomOrCore_reaches_stop_of_noOom A.opLaws hsafe_sf
        (fun u hu => hnoOom u (steps_trans_core A.opLaws hsteps hu))
    exact ⟨N, u, hrest, hchU⟩
  · intro n
    have hsr : M.StepReachesTrace M.defaultProg
        (fun u _ => M.statusOf u = .Running ∧
          stdioChannelTrace (A.view.stateOs u).trace = evsAt n) s0 [] :=
      safeRunOomOrCore_stepReachesTrace_stop_of_noOom A.opLaws (hSR n) hnoOom []
    refine A.opLaws.stepReachesTrace_ind
      (P := fun s tr => M.StepReachesTrace M.defaultProg
        (fun u _ => stdioChannelTrace (A.view.stateOs u).trace = evsAt n) s tr)
      (fun _ _ h => A.opLaws.stepReachesTrace_here h.2)
      (fun _ _ hrun hprog _ ih => A.opLaws.stepReachesTrace_step hrun hprog ih) hsr

end AtomSep
