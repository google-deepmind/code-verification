/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.Core.Model
import ProofLib.Core.LinuxMemHelpers

/-!
# Thin x86-64 Effect-Traced Operational Model & Adequacy (`ProofLib.X86.Core.ModelEffects`)

- **Layer / Role**: Internal engine model (`ProofLib.X86:Proof`, imported privately by
  `ProofLib.X86.Logic.Core`, zero `Arm64` imports, zero TCB edits).
- **Purpose**: Instantiates the camera-agnostic `AtomSep.SafeRunEffCore`,
  `AtomSep.SafeRunTraceEffCore`, `AtomSep.EffFragStepCore`, `AtomSep.CtSlotSpecCore`,
  `AtomSep.MemSlotSpecCore`, `AtomSep.SyscSlotSpecCore`, and `AtomSep.EffExitObsRawCore` from
  `ProofLib.Core.ModelEffectsCore` directly over `X86WorldUR` and `X86.stepEffects` (which IS
  `.classicCt` directly with zero hardware DIT flag):
  1. `ExecAtEffRaw` and continuation-passing `ReachesEffRaw` over `UPred X86WorldUR`, plus
     structural rules and unconditional embedding `execAtRaw_to_execAtEffRaw` from untracked
     `ExecAtRaw`.
  2. Traced master single-step rule `step_exec_eff` and primitive CPU/memory traced step rules
     (`step_pure_eff_raw`, `step_pure_det_eff_raw`, `step_mem_read_eff_raw`,
     `step_mem_write_ptsTo_eff_raw`, `step_mem_write_uninit_eff_raw`).
  3. Traced adequacy theorems (`adequacy_safeRunEff`, `adequacy_processRunsTo_eff`,
     `adequacy_safeRunTraceEff_stop`, `safeRunTraceEff_stop_to_stepReachesTrace`).
-/

public section

local stepindex Nat

set_option autoImplicit false

namespace X86.Model

open Iris
open X86 X86.Process X86.World
open AtomSep (DiscreteVal EffFragCore EffFragRelCore EffFragStepCore RawSlotSpecCore CtSlotSpecCore
  SyscSlotSpecCore MemSlotSpecCore DitSlotSpecCore EffExitObsRawCore SafeRunEffCore
  SafeRunTraceEffCore SafeRunEffHistCore SafeRunTraceEffHistCore StopPredCore addHorizonCore
  traceEffectsCore)

/-! ## 1. `X86.stepEffects` Helpers & Traced `ExecAtEffRaw` / `ReachesEffRaw` -/

theorem stepEffects_of_fetch {prog : X86.Program} {s s' : X86.State} {inst : Instr} {len : Nat}
    (hfetch : prog.fetchMem s.mem s.rip = some (inst, len)) :
    X86.stepEffects prog s s' = .pc s.rip :: X86.instEffects s s' inst len := by
  unfold X86.stepEffects
  rw [hfetch]

/-- Traced continuation-passing execution anchor at `pc` over `UPred X86WorldUR` directly tracking
    `X86.stepEffects prog` (`.classicCt`, zero `dit` state). -/
@[expose] def ExecAtEffRaw (prog : X86.Program)
    (onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop)
    (pc : BitVec 64) : UPred X86WorldUR :=
  iprop(∀ (box : DiscreteVal (StopPredCore X86.State)) (horizon : Option Nat)
      (tr : List X86.State) (eff : List X86.Effect) (memCap : Option Nat) (synced : Bool)
      (s : X86.State),
    ⌜s.status = .Running ∧ s.rip = pc ∧ tr.getLast? = some s ∧
      (synced = true → eff = traceEffectsCore (X86.stepEffects prog) tr)⌝ -∗
    (StateInterp s ∗ StopTraceEffInterp box.val tr true eff memCap horizon synced) -∗
    |==> ⌜SafeRunTraceEffCore (fun st => st.status) (fun st => st.os)
      (X86.Step prog) (X86.stepEffects prog) onExit (addHorizonCore box.val horizon)
      tr eff s⌝)

theorem bupd_execAtEffRaw {prog : X86.Program}
    {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop} {pc : BitVec 64} :
    (|==> ExecAtEffRaw prog onExit pc) ⊢ ExecAtEffRaw prog onExit pc := by
  unfold ExecAtEffRaw
  refine BI.forall_intro fun box => BI.forall_intro fun horizon => BI.forall_intro fun tr =>
    BI.forall_intro fun eff => BI.forall_intro fun memCap => BI.forall_intro fun synced =>
    BI.forall_intro fun s => BI.wand_intro (BI.wand_intro ?_)
  refine BI.sep_assoc.mp.trans ?_
  refine BIUpdate.frame_right.trans ?_
  refine (BIUpdate.mono ?_).trans BIUpdate.trans
  refine (BI.sep_mono (((((((BI.forall_elim box).trans (BI.forall_elim horizon)).trans
    (BI.forall_elim tr)).trans (BI.forall_elim eff)).trans (BI.forall_elim memCap)).trans
    (BI.forall_elim synced)).trans (BI.forall_elim s)) .rfl).trans ?_
  refine BI.sep_assoc.mpr.trans ?_
  exact (BI.sep_mono (BI.wand_elim .rfl) .rfl).trans (BI.wand_elim .rfl)

theorem execAtEffRaw_mono {prog : X86.Program}
    {onExit1 onExit2 : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop} {pc : BitVec 64}
    (hmono : ∀ out tr, onExit1 out tr → onExit2 out tr) :
    ExecAtEffRaw prog onExit1 pc ⊢ ExecAtEffRaw prog onExit2 pc := by
  unfold ExecAtEffRaw
  refine BI.forall_intro fun box => BI.forall_intro fun horizon => BI.forall_intro fun tr =>
    BI.forall_intro fun eff => BI.forall_intro fun memCap => BI.forall_intro fun synced =>
    BI.forall_intro fun s => BI.wand_intro (BI.wand_intro ?_)
  refine (BI.sep_mono_left (BI.sep_mono_left
    (((((((BI.forall_elim box).trans (BI.forall_elim horizon)).trans
      (BI.forall_elim tr)).trans (BI.forall_elim eff)).trans (BI.forall_elim memCap)).trans
      (BI.forall_elim synced)).trans (BI.forall_elim s)))).trans ?_
  refine (BI.sep_mono_left (BI.wand_elim .rfl)).trans ?_
  refine (BI.wand_elim .rfl).trans ?_
  exact BIUpdate.mono (BI.pure_elim' fun hs => BI.pure_intro (hs.mono hmono))

private theorem safeRun_to_safeRunTraceEff {prog : X86.Program}
    {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {onStop : StopPredCore X86.State} {horizon : Option Nat}
    {tr : List X86.State} {eff : List X86.Effect} {s : X86.State}
    (h : SafeRun prog (fun o => ∀ trEff, onExit o trEff) (fun _ => False) (fun _ => False)
      (fun st => ∀ tr', onStop tr' st) s) :
    SafeRunTraceEffCore (fun st => st.status) (fun st => st.os)
      (X86.Step prog) (X86.stepEffects prog) onExit (addHorizonCore onStop horizon) tr eff s := by
  induction h generalizing tr eff with
  | exited hterm hok =>
    rcases hterm with ⟨code, hex, rfl⟩ | ⟨sig, hsig, rfl⟩
    · exact .exited hex (hok eff)
    · exact .signaled hsig (hok eff)
  | oom_stop _ hoom => exact False.elim hoom
  | faulted _ hflt => exact False.elim hflt
  | stopped hrun hstop => exact .stop hrun (Or.inl (hstop tr))
  | step hrun hprog _ ih =>
    exact .step hrun hprog fun s' hs' => ih s' hs'

/-- Unconditional lift from untracked `ExecAtRaw` (with `oom = False`, `onFault = False`) into
    traced `ExecAtEffRaw` whenever the exit predicate is trace-independent. -/
theorem execAtRaw_to_execAtEffRaw {prog : X86.Program}
    {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop} {pc : BitVec 64} :
    ExecAtRaw prog (fun o => ∀ trEff, onExit o trEff) (fun _ => False) (fun _ => False) pc ⊢
      ExecAtEffRaw prog onExit pc := by
  unfold ExecAtRaw ExecAtEffRaw
  refine BI.forall_intro fun box => BI.forall_intro fun horizon => BI.forall_intro fun tr =>
    BI.forall_intro fun eff => BI.forall_intro fun memCap => BI.forall_intro fun synced =>
    BI.forall_intro fun s => BI.wand_intro (BI.wand_intro ?_)
  refine (BI.sep_mono
    (BI.sep_mono
      ((((((((BI.forall_elim box).trans (BI.forall_elim tr)).trans
        (BI.forall_elim true)).trans (BI.forall_elim eff)).trans (BI.forall_elim memCap)).trans
        (BI.forall_elim horizon)).trans (BI.forall_elim synced)).trans (BI.forall_elim s))
      (BI.pure_mono (φ1 := s.status = .Running ∧ s.rip = pc ∧
          tr.getLast? = some s ∧ (synced = true → eff = traceEffectsCore (X86.stepEffects prog) tr))
        (φ2 := s.status = .Running ∧ s.rip = pc)
        fun h => ⟨h.1, h.2.1⟩))
    .rfl).trans ?_
  refine (BI.sep_mono (BI.wand_elim .rfl) .rfl).trans ?_
  refine (BI.wand_elim .rfl).trans ?_
  exact BIUpdate.mono (BI.pure_elim' fun hs => BI.pure_intro (safeRun_to_safeRunTraceEff hs))

/-- Traced continuation-passing reachability judgment over `UPred X86WorldUR`. -/
@[expose] def ReachesEffRaw (prog : X86.Program)
    (onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop)
    (pc : BitVec 64) (P : UPred X86WorldUR) (post : BitVec 64 → UPred X86WorldUR) : Prop :=
  P ⊢ iprop((∀ pc', post pc' -∗ ExecAtEffRaw prog onExit pc') -∗ ExecAtEffRaw prog onExit pc)

namespace ReachesEffRaw

theorem refl (prog : X86.Program)
    (onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop)
    (pc : BitVec 64) (P : UPred X86WorldUR) :
    ReachesEffRaw prog onExit pc P (fun pc' => iprop(⌜pc' = pc⌝ ∗ P)) := by
  refine BI.wand_intro ?_
  refine (BI.sep_mono .rfl (BI.forall_elim pc)).trans ?_
  refine (BI.sep_mono (pure_sep_intro_l (rfl : pc = pc) .rfl) .rfl).trans ?_
  exact BI.sep_symm.trans (BI.wand_elim .rfl)

theorem conseq {prog : X86.Program}
    {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {pc : BitVec 64} {P P' : UPred X86WorldUR} {post post' : BitVec 64 → UPred X86WorldUR}
    (hpre : P ⊢ P') (hpost : ∀ pc', post' pc' ⊢ post pc')
    (h : ReachesEffRaw prog onExit pc P' post') :
    ReachesEffRaw prog onExit pc P post := by
  refine hpre.trans (h.trans ?_)
  refine BI.wand_intro ?_
  refine (BI.sep_mono .rfl (BI.forall_intro fun pc' => BI.wand_intro ?_)).trans (BI.wand_elim .rfl)
  exact (BI.sep_mono (BI.forall_elim pc') (hpost pc')).trans (BI.wand_elim .rfl)

theorem mono_pre {prog : X86.Program}
    {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {pc : BitVec 64} {P P' : UPred X86WorldUR} {post : BitVec 64 → UPred X86WorldUR}
    (hpre : P ⊢ P') (h : ReachesEffRaw prog onExit pc P' post) :
    ReachesEffRaw prog onExit pc P post :=
  conseq hpre (fun _ => .rfl) h

theorem mono_post {prog : X86.Program}
    {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {pc : BitVec 64} {P : UPred X86WorldUR} {post post' : BitVec 64 → UPred X86WorldUR}
    (hpost : ∀ pc', post' pc' ⊢ post pc') (h : ReachesEffRaw prog onExit pc P post') :
    ReachesEffRaw prog onExit pc P post :=
  conseq .rfl hpost h

theorem trans {prog : X86.Program}
    {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {pc : BitVec 64} {P : UPred X86WorldUR} {mid post : BitVec 64 → UPred X86WorldUR}
    (h1 : ReachesEffRaw prog onExit pc P mid)
    (h2 : ∀ pc1, ReachesEffRaw prog onExit pc1 (mid pc1) post) :
    ReachesEffRaw prog onExit pc P post := by
  refine BI.wand_intro ?_
  refine (BI.sep_mono h1 (BI.forall_intro fun pc1 => BI.wand_intro ?_)).trans (BI.wand_elim .rfl)
  exact (BI.sep_mono .rfl (h2 pc1)).trans (BI.sep_symm.trans (BI.wand_elim .rfl))

theorem frame {prog : X86.Program}
    {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {pc : BitVec 64} {P : UPred X86WorldUR} {post : BitVec 64 → UPred X86WorldUR}
    (R : UPred X86WorldUR) (h : ReachesEffRaw prog onExit pc P post) :
    ReachesEffRaw prog onExit pc iprop(P ∗ R) (fun pc' => iprop(post pc' ∗ R)) := by
  refine BI.wand_intro ?_
  refine BI.sep_assoc.mp.trans ?_
  refine (BI.sep_mono h (BI.forall_intro fun pc' => BI.wand_intro ?_)).trans (BI.wand_elim .rfl)
  refine (BI.sep_mono (BI.sep_mono .rfl (BI.forall_elim pc')) .rfl).trans ?_
  refine (BI.sep_mono BI.sep_symm .rfl).trans ?_
  refine BI.sep_assoc.mp.trans ?_
  exact (BI.sep_mono .rfl BI.sep_symm).trans (BI.wand_elim .rfl)

theorem bupd_left {prog : X86.Program}
    {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {pc : BitVec 64} {P Q : UPred X86WorldUR} {post : BitVec 64 → UPred X86WorldUR}
    (hupd : P ⊢ |==> Q) (h : ReachesEffRaw prog onExit pc Q post) :
    ReachesEffRaw prog onExit pc P post := by
  refine BI.wand_intro ?_
  refine (BI.sep_mono (hupd.trans (BIUpdate.mono h)) .rfl).trans ?_
  refine BIUpdate.frame_right.trans ?_
  exact (BIUpdate.mono (BI.wand_elim .rfl)).trans bupd_execAtEffRaw

theorem bupd_post {prog : X86.Program}
    {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {pc : BitVec 64} {P : UPred X86WorldUR} {post : BitVec 64 → UPred X86WorldUR}
    (h : ReachesEffRaw prog onExit pc P (fun pc' => iprop(|==> post pc'))) :
    ReachesEffRaw prog onExit pc P post := by
  refine BI.BIBase.Entails.trans h (BI.wand_intro ?_)
  refine (BI.sep_mono .rfl (BI.forall_intro fun pc' => BI.wand_intro ?_)).trans (BI.wand_elim .rfl)
  refine (BI.sep_mono (BI.forall_elim pc') .rfl).trans ?_
  refine BI.sep_symm.trans ?_
  refine BIUpdate.frame_right.trans ?_
  exact (BIUpdate.mono (BI.sep_symm.trans (BI.wand_elim .rfl))).trans bupd_execAtEffRaw

theorem pure_left {prog : X86.Program}
    {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {pc : BitVec 64} {φ : Prop} {P : UPred X86WorldUR} {post : BitVec 64 → UPred X86WorldUR}
    (h : φ → ReachesEffRaw prog onExit pc P post) :
    ReachesEffRaw prog onExit pc iprop(⌜φ⌝ ∗ P) post :=
  pure_sep_elim_l h

theorem exists_left {α : Sort _} {prog : X86.Program}
    {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {pc : BitVec 64} {Φ : α → UPred X86WorldUR} {post : BitVec 64 → UPred X86WorldUR}
    (h : ∀ x, ReachesEffRaw prog onExit pc (Φ x) post) :
    ReachesEffRaw prog onExit pc iprop(∃ x, Φ x) post :=
  BI.exists_elim h

theorem false_left {prog : X86.Program}
    {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {pc : BitVec 64} {post : BitVec 64 → UPred X86WorldUR} :
    ReachesEffRaw prog onExit pc iprop(⌜False⌝) post :=
  BI.pure_elim' False.elim

end ReachesEffRaw

/-! ## 2. Traced Single-Step Master Rule (`step_exec_eff`) & Primitive Rules -/

private theorem safeRunTraceEff_of_fetch {prog : X86.Program}
    {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {onStop : StopPredCore X86.State} {tr : List X86.State} {eff : List X86.Effect}
    {s : X86.State} {inst : Instr} {len : Nat}
    (hrun : s.status = .Running)
    (hext : prog.externAt? s.rip = none)
    (hfetch : prog.fetchMem s.mem s.rip = some (inst, len))
    (h_not_svc : inst ≠ .syscall)
    (h_det : inst.isNondetHw = false ∨ (execInstPure inst len s).state.status ≠ .Running)
    (hnext : ∀ s', (execInstPure inst len s).Agrees s' →
      SafeRunTraceEffCore (fun st => st.status) (fun st => st.os)
        (X86.Step prog) (X86.stepEffects prog) onExit onStop
        (tr ++ [s']) (eff ++ X86.stepEffects prog s s') s') :
    SafeRunTraceEffCore (fun st => st.status) (fun st => st.os)
      (X86.Step prog) (X86.stepEffects prog) onExit onStop tr eff s := by
  refine .step hrun ⟨(execInstPure inst len s).state,
      Step.exec hrun hfetch h_not_svc h_det (evalResult_agrees_refl _)⟩ fun s' hstep => ?_
  cases hstep with
  | exec _ hfetch' _ _ hagree =>
    rw [hfetch] at hfetch'
    injection hfetch' with hp; injection hp with hi hl; subst hi; subst hl
    exact hnext s' hagree
  | exec_nondet _ hfetch' hnondet hhw =>
    rw [hfetch] at hfetch'
    injection hfetch' with hp; injection hp with hi hl; subst hi; subst hl
    rcases h_det with hfalse | hnotRun
    · rw [hfalse] at hnondet; cases hnondet
    · exact absurd (nondetHwStep_execInstPure_running hrun hhw) hnotRun
  | exec_svc _ hfetch' _ =>
    rw [hfetch] at hfetch'
    injection hfetch' with hp; injection hp with hi _
    exact absurd hi h_not_svc
  | halt_unmapped _ hnone _ => rw [hfetch] at hnone; cases hnone
  | extern _ hsome _ => rw [hext] at hsome; cases hsome
  | extern_fault _ hsome _ => rw [hext] at hsome; cases hsome

/-- Master traced single-step rule over `X86.Step prog` and `X86.stepEffects prog`, advancing the
    orthogonal effect-channel fragment `fEffPre ↦ fEffPost` via any `EffFragStepCore`. -/
theorem step_exec_eff {prog : X86.Program}
    {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {pc : BitVec 64} {bs : List (BitVec 8)} {inst : Instr}
    {fPre : X86MachineFrag} {Pdelta : List X86.Effect → Prop}
    {fEffPre fEffPost : EffFragCore X86.X86DivW}
    {post : BitVec 64 → UPred X86WorldUR}
    (hext : prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (h_not_svc : inst ≠ .syscall)
    (h_det : ∀ (s : X86.State),
      s.status = .Running → s.rip = pc → X86WorldRel s (fragCodeAt pc bs • fPre) →
      inst.isNondetHw = false ∨ (execInstPure inst bs.length s).state.status ≠ .Running)
    (hEffStep : EffFragStepCore Pdelta (fun _ => True) id fEffPre fEffPost)
    (hstep : ∀ (s : X86.State),
      s.status = .Running → s.rip = pc → X86WorldRel s (fragCodeAt pc bs • fPre) →
      ∀ s', (execInstPure inst bs.length s).Agrees s' →
        Pdelta (.pc pc :: X86.instEffects s s' inst bs.length) ∧
        ((∃ (out : AsmCore.Process.ProcessOutcome) (Pobs : List X86.Effect → Prop),
            SingleTerminatedOutcome s' out ∧
            EffExitObsRawCore fEffPost Pobs ∧
            (∀ effFinal, Pobs effFinal → onExit out effFinal)) ∨
         (s'.status = .Running ∧
            ∃ fPost : X86MachineFrag,
              (∀ frame, X86WorldRel s ((fragCodeAt pc bs • fPre) • frame) →
                X86WorldRel s' (fPost • frame)) ∧
              (iprop(ownFrag fPost ∗ ownEffFrag fEffPost) ⊢ post s'.rip)))) :
    ReachesEffRaw prog onExit pc
      iprop((ownFrag (fragCodeAt pc bs) ∗ ownFrag fPre) ∗ ownEffFrag fEffPre) post := by
  rw [← ownFrag_op]
  refine BI.wand_intro (BI.forall_intro fun box => BI.forall_intro fun horizon =>
    BI.forall_intro fun tr => BI.forall_intro fun eff => BI.forall_intro fun memCap =>
    BI.forall_intro fun synced => BI.forall_intro fun s => BI.wand_intro (BI.wand_intro ?_))
  -- Rearrange context to `⌜s.status = .Running ∧ ...⌝ ∗ ((StateInterp s ∗ ownFrag ...) ∗ (StopTraceEffInterp ... ∗ ownEffFrag fEffPre) ∗ K)`
  have hrearr :
      iprop((((ownFrag (fragCodeAt pc bs • fPre) ∗ ownEffFrag fEffPre) ∗
          (∀ pc', post pc' -∗ ExecAtEffRaw prog onExit pc')) ∗
          ⌜s.status = .Running ∧ s.rip = pc ∧ tr.getLast? = some s ∧
            (synced = true → eff = traceEffectsCore (X86.stepEffects prog) tr)⌝) ∗
        (StateInterp s ∗ StopTraceEffInterp box.val tr true eff memCap horizon synced)) ⊢
      iprop(⌜s.status = .Running ∧ s.rip = pc ∧ tr.getLast? = some s ∧
          (synced = true → eff = traceEffectsCore (X86.stepEffects prog) tr)⌝ ∗
        (((StateInterp s ∗ ownFrag (fragCodeAt pc bs • fPre)) ∗
          (StopTraceEffInterp box.val tr true eff memCap horizon synced ∗ ownEffFrag fEffPre)) ∗
          (∀ pc', post pc' -∗ ExecAtEffRaw prog onExit pc'))) := by
    let A := ownFrag (fragCodeAt pc bs • fPre)
    let E := ownEffFrag fEffPre
    let K := iprop(∀ pc', post pc' -∗ ExecAtEffRaw prog onExit pc')
    let Φ := iprop(⌜s.status = .Running ∧ s.rip = pc ∧ tr.getLast? = some s ∧
      (synced = true → eff = traceEffectsCore (X86.stepEffects prog) tr)⌝ : UPred X86WorldUR)
    let SI := StateInterp s
    let TI := StopTraceEffInterp box.val tr true eff memCap horizon synced
    change iprop((((A ∗ E) ∗ K) ∗ Φ) ∗ (SI ∗ TI)) ⊢ iprop(Φ ∗ (((SI ∗ A) ∗ (TI ∗ E)) ∗ K))
    have h1 : iprop((((A ∗ E) ∗ K) ∗ Φ) ∗ (SI ∗ TI)) ⊢ iprop(Φ ∗ (((A ∗ E) ∗ K) ∗ (SI ∗ TI))) :=
      (BI.sep_mono BI.sep_symm .rfl).trans BI.sep_assoc.mp
    have h2 : iprop(((A ∗ E) ∗ K) ∗ (SI ∗ TI)) ⊢ iprop(((A ∗ E) ∗ (SI ∗ TI)) ∗ K) :=
      BI.sep_assoc.mp.trans ((BI.sep_mono .rfl BI.sep_symm).trans BI.sep_assoc.mpr)
    have h3 : iprop((A ∗ E) ∗ (SI ∗ TI)) ⊢ iprop((SI ∗ A) ∗ (TI ∗ E)) := by
      refine BI.sep_assoc.mp.trans ?_
      refine (BI.sep_mono .rfl (BI.sep_assoc.mpr.trans (BI.sep_mono BI.sep_symm .rfl))).trans ?_
      refine (BI.sep_mono .rfl BI.sep_assoc.mp).trans ?_
      refine BI.sep_assoc.mpr.trans ?_
      exact BI.sep_mono BI.sep_symm BI.sep_symm
    exact h1.trans (BI.sep_mono .rfl (h2.trans (BI.sep_mono h3 .rfl)))
  refine hrearr.trans (pure_sep_elim_l fun ⟨hrun, hrip, hlast, hsync⟩ => ?_)
  refine (BI.sep_mono (BI.sep_mono (assert_pure_l (own_state_frag_agree s (fragCodeAt pc bs • fPre))) .rfl) .rfl).trans ?_
  refine (BI.sep_mono BI.sep_assoc.mp .rfl).trans (BI.sep_assoc.mp.trans (pure_sep_elim_l fun hrel => ?_))
  have hcodeRel : X86MachineRel s (fragCodeAt pc bs) := x86MachineRel_mono_left hrel.2.2
  have hfetch : prog.fetchMem s.mem s.rip = some (inst, bs.length) := by
    rw [hrip]; unfold CpuProgram.fetchMem; rw [hext]
    exact codeAt_fetch_of_rel hpos hle15 hdec hcodeRel
  intro n x hx
  refine fun k xf hkn hvalid => ⟨x.val, hvalid, ?_⟩
  refine safeRunTraceEff_of_fetch hrun (hrip ▸ hext) hfetch h_not_svc (h_det s hrun hrip hrel) fun s' hagree => ?_
  have hdeltaEq : X86.stepEffects prog s s' = .pc pc :: X86.instEffects s s' inst bs.length := by
    rw [stepEffects_of_fetch hfetch, hrip]
  obtain ⟨hpd, hbranch⟩ := hstep s hrun hrip hrel s' hagree
  rw [← hdeltaEq] at hpd
  have hEffUpd := own_eff_interp_step_update hEffStep box.val tr s' eff (X86.stepEffects prog s s')
    memCap horizon synced hpd
  rcases hbranch with ⟨out, Pobs, hterm, hobs, houtOk⟩ | ⟨hrun', fPost, hupdM, hpost⟩
  · have hexit_u :
        iprop(((StateInterp s ∗ ownFrag (fragCodeAt pc bs • fPre)) ∗
            (StopTraceEffInterp box.val tr true eff memCap horizon synced ∗ ownEffFrag fEffPre)) ∗
          (∀ pc', post pc' -∗ ExecAtEffRaw prog onExit pc')) ⊢
        |==> ⌜onExit out (eff ++ X86.stepEffects prog s s')⌝ := by
      refine BI.sep_elim_left.trans (BI.sep_elim_right.trans (hEffUpd.trans (BIUpdate.mono ?_)))
      exact (own_eff_interp_frag_agree box.val (tr ++ [s']) (eff ++ X86.stepEffects prog s s')
        memCap horizon synced fEffPost).trans
        (BI.pure_mono fun hrelE => houtOk _ (hobs.extract _ false memCap synced hrelE))
    have hok : onExit out (eff ++ X86.stepEffects prog s s') :=
      (hexit_u.trans bupd_pure_elim) n x hx
    rcases hterm with ⟨code, hex, rfl⟩ | ⟨sig, hsig, rfl⟩
    · exact .exited hex hok
    · exact .signaled hsig hok
  · have hlast' : (tr ++ [s']).getLast? = some s' := by simp
    have hsync' : synced = true →
        eff ++ X86.stepEffects prog s s' = traceEffectsCore (X86.stepEffects prog) (tr ++ [s']) := by
      intro hs
      rw [AtomSep.traceEffectsCore_append_singleton (X86.stepEffects prog) tr s s' hlast, hsync hs]
    have hstep_u :
        iprop(((StateInterp s ∗ ownFrag (fragCodeAt pc bs • fPre)) ∗
            (StopTraceEffInterp box.val tr true eff memCap horizon synced ∗ ownEffFrag fEffPre)) ∗
          (∀ pc', post pc' -∗ ExecAtEffRaw prog onExit pc')) ⊢
        |==> ⌜SafeRunTraceEffCore (fun st => st.status) (fun st => st.os)
          (X86.Step prog) (X86.stepEffects prog) onExit (addHorizonCore box.val horizon)
          (tr ++ [s']) (eff ++ X86.stepEffects prog s s') s'⌝ := by
      refine (BI.sep_mono (BI.sep_mono (own_state_frag_update hupdM) hEffUpd) .rfl).trans ?_
      refine (BI.sep_mono
        (BIUpdate.frame_right.trans
          ((BIUpdate.mono (BI.sep_symm.trans (BIUpdate.frame_right.trans (BIUpdate.mono BI.sep_symm)))).trans
            BIUpdate.trans))
        .rfl).trans ?_
      refine BIUpdate.frame_right.trans ?_
      refine (BIUpdate.mono ?_).trans BIUpdate.trans
      -- Reassociate `(StateInterp s' ∗ ownFrag fPost) ∗ (StopTraceEffInterp ... ∗ ownEffFrag fEffPost)`
      have hre :
          iprop(((StateInterp s' ∗ ownFrag fPost) ∗
              (StopTraceEffInterp box.val (tr ++ [s']) true (eff ++ X86.stepEffects prog s s')
                memCap horizon synced ∗ ownEffFrag fEffPost)) ∗
            (∀ pc', post pc' -∗ ExecAtEffRaw prog onExit pc')) ⊢
          iprop((StateInterp s' ∗
              StopTraceEffInterp box.val (tr ++ [s']) true (eff ++ X86.stepEffects prog s s')
                memCap horizon synced) ∗
            ((ownFrag fPost ∗ ownEffFrag fEffPost) ∗
              (∀ pc', post pc' -∗ ExecAtEffRaw prog onExit pc'))) := by
        let SI' := StateInterp s'
        let FP := ownFrag fPost
        let TI' := StopTraceEffInterp box.val (tr ++ [s']) true (eff ++ X86.stepEffects prog s s')
          memCap horizon synced
        let FE := ownEffFrag fEffPost
        let K := iprop(∀ pc', post pc' -∗ ExecAtEffRaw prog onExit pc')
        change iprop(((SI' ∗ FP) ∗ (TI' ∗ FE)) ∗ K) ⊢ iprop((SI' ∗ TI') ∗ ((FP ∗ FE) ∗ K))
        have hswap : iprop((SI' ∗ FP) ∗ (TI' ∗ FE)) ⊢ iprop((SI' ∗ TI') ∗ (FP ∗ FE)) := by
          refine BI.sep_assoc.mp.trans ?_
          refine (BI.sep_mono .rfl (BI.sep_assoc.mpr.trans (BI.sep_mono BI.sep_symm .rfl))).trans ?_
          refine (BI.sep_mono .rfl BI.sep_assoc.mp).trans ?_
          exact BI.sep_assoc.mpr
        exact (BI.sep_mono hswap .rfl).trans BI.sep_assoc.mp
      refine hre.trans ?_
      refine (BI.sep_mono .rfl ((BI.sep_mono hpost (BI.forall_elim s'.rip)).trans
        (BI.sep_symm.trans (BI.wand_elim .rfl)))).trans ?_
      refine BI.sep_symm.trans ?_
      unfold ExecAtEffRaw
      refine (BI.sep_mono (((((((BI.forall_elim box).trans (BI.forall_elim horizon)).trans
        (BI.forall_elim (tr ++ [s']))).trans
        (BI.forall_elim (eff ++ X86.stepEffects prog s s'))).trans
        (BI.forall_elim memCap)).trans (BI.forall_elim synced)).trans (BI.forall_elim s')) .rfl).trans ?_
      refine (BI.sep_mono ((BI.sep_emp.mpr.trans (BI.sep_mono .rfl
        (BI.pure_intro ⟨hrun', rfl, hlast', hsync'⟩))).trans (BI.wand_elim .rfl)) .rfl).trans ?_
      exact BI.wand_elim .rfl
    exact (hstep_u.trans bupd_pure_elim) n x hx

/-- Traced single-step rule for register-only / branching instructions (`mem`, `fsBase`, `gsBase`,
    `os` unchanged) with explicit undefined-GPR (`ug`), undefined-flag (`uf`), and effect-channel
    transition `hEffStep`. -/
theorem step_pure_eff_raw {prog : X86.Program}
    {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {pc nextPc : BitVec 64} {bs : List (BitVec 8)} {inst : Instr}
    {rb rb' : X86Regs} {ug : BitVec 16} {uf : RFlagsMask}
    {Pdelta : List X86.Effect → Prop} {fEffPre fEffPost : EffFragCore X86.X86DivW}
    (hext : prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (hEffStep : EffFragStepCore Pdelta (fun _ => True) id fEffPre fEffPost)
    (heval : ∀ s : X86.State,
      s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
      let res := execInstPure inst bs.length s
      res.state.status = .Running ∧
      res.state.rip = nextPc ∧
      X86Regs.ofState res.state = rb' ∧
      res.state.mem = s.mem ∧
      res.state.fsBase = s.fsBase ∧
      res.state.gsBase = s.gsBase ∧
      res.state.os = s.os ∧
      res.undefGpr = ug ∧
      res.undefFlags = uf ∧
      ∀ s', res.Agrees s' → Pdelta (.pc pc :: X86.instEffects s s' inst bs.length))
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl) :
    ReachesEffRaw prog onExit pc
      iprop((ownFrag (fragCodeAt pc bs) ∗ ownFrag (fragRegs rb)) ∗ ownEffFrag fEffPre)
      (fun pc' => iprop(⌜pc' = nextPc⌝ ∗
        (∃ rbFinal : X86Regs, ⌜X86Regs.agreeExcept ug uf rb' rbFinal⌝ ∗ ownFrag (fragRegs rbFinal)) ∗
        ownEffFrag fEffPost)) := by
  have hnsvc : inst ≠ .syscall :=
    not_syscall_of_running_pure
      (heval { regs := rb.regs, xmms := rb.xmms, vecHi := rb.vecHi, rip := pc, rflags := rb.rflags,
               mxcsr := rb.mxcsr, status := .Running, os := default } rfl rfl rfl).1
  have hnoLdmxcsr : isLdmxcsr inst = false :=
    not_ldmxcsr_of_running_empty rfl
      (heval { regs := rb.regs, xmms := rb.xmms, vecHi := rb.vecHi, rip := pc, rflags := rb.rflags,
               mxcsr := rb.mxcsr, status := .Running, os := default } rfl rfl rfl).1
  refine step_exec_eff hext hpos hle15 hdec hnsvc (fun _ _ _ _ => Or.inl hdet) hEffStep fun s hrun hrip hrel s' hagree => ?_
  have hregsRel : X86Regs.ofState s = rb :=
    regs_eq_of_rel ⟨hrel.1, hrel.2.1, by rw [ORA.comm] at hrel; exact hrel.2.2⟩
  obtain ⟨hst', hrip', hrb', hmem', hfs', hgs', hos', hug', huf', hpd⟩ := heval s hrun hrip hregsRel
  have hhi32 : (execInstPure inst bs.length s).undefGprHi32 = 0#16 :=
    execInstPure_undefGprHi32_zero hnoHi32
  rcases hagree with ⟨hagGpr, hagXmm, hagVecHi, hagKmasks, hagRip, hagFlg, hagMx, hagFs, hagGs, hagMem, hagSt, hagCpu, hagOs⟩
  have hAgreeRb : X86Regs.agreeExcept ug uf rb' (X86Regs.ofState s') :=
    ⟨RegFile.agreeExcept_of_agreeExceptMask_zero (by rw [← hhi32, ← hug', ← hrb']; exact hagGpr),
     by rw [← hrb']; exact hagXmm,
     by rw [← huf', ← hrb']; exact hagFlg,
     by rw [← hrb']; exact hagMx,
     by rw [← hrb']; exact hagVecHi⟩
  refine ⟨hpd s' ⟨hagGpr, hagXmm, hagVecHi, hagKmasks, hagRip, hagFlg, hagMx, hagFs, hagGs, hagMem, hagSt, hagCpu, hagOs⟩,
    Or.inr ⟨hagSt.trans hst', fragRegs (X86Regs.ofState s'), ?_, ?_⟩⟩
  · intro frame hfr
    exact x86WorldRel_update_regs_only (hagMem.trans hmem') (hagFs.trans hfs')
      (hagGs.trans hgs') (hagOs.trans hos') rfl hfr (hagCpu.trans (execInstPure_cpu_eq inst bs.length s))
      (by rw [hagMx]; exact execInstPure_mxcsrCtrl_preserved inst bs.length s hnoLdmxcsr)
  · rw [hagRip.trans hrip']
    exact pure_sep_intro_l rfl
      (BI.sep_mono
        ((pure_sep_intro_l hAgreeRb .rfl).trans
          (BI.exists_intro (Ψ := fun rbF => iprop(⌜X86Regs.agreeExcept ug uf rb' rbF⌝ ∗ ownFrag (fragRegs rbF)))
            (X86Regs.ofState s'))) .rfl)

/-- Deterministic traced specialization of `step_pure_eff_raw` (`ug = 0#16`, `uf = .none`). -/
theorem step_pure_det_eff_raw {prog : X86.Program}
    {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {pc nextPc : BitVec 64} {bs : List (BitVec 8)} {inst : Instr}
    {rb rb' : X86Regs} {Pdelta : List X86.Effect → Prop}
    {fEffPre fEffPost : EffFragCore X86.X86DivW}
    (hext : prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (hEffStep : EffFragStepCore Pdelta (fun _ => True) id fEffPre fEffPost)
    (heval : ∀ s : X86.State,
      s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
      let res := execInstPure inst bs.length s
      res.state.status = .Running ∧
      res.state.rip = nextPc ∧
      X86Regs.ofState res.state = rb' ∧
      res.state.mem = s.mem ∧
      res.state.fsBase = s.fsBase ∧
      res.state.gsBase = s.gsBase ∧
      res.state.os = s.os ∧
      res.undefGpr = 0#16 ∧
      res.undefFlags = RFlagsMask.none ∧
      ∀ s', res.Agrees s' → Pdelta (.pc pc :: X86.instEffects s s' inst bs.length))
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl) :
    ReachesEffRaw prog onExit pc
      iprop((ownFrag (fragCodeAt pc bs) ∗ ownFrag (fragRegs rb)) ∗ ownEffFrag fEffPre)
      (fun pc' => iprop(⌜pc' = nextPc⌝ ∗ ownFrag (fragRegs rb') ∗ ownEffFrag fEffPost)) := by
  refine ReachesEffRaw.mono_post ?_ (step_pure_eff_raw hext hpos hle15 hdec hEffStep heval hdet hnoHi32)
  intro pc'
  refine BI.sep_mono .rfl (BI.sep_mono (BI.exists_elim fun rbFinal => pure_sep_elim_l fun hag => ?_) .rfl)
  have heq : rbFinal = rb' := X86Regs.agreeExcept_zero_iff.mp hag
  subst heq; exact .rfl

/-- Traced single-step rule for memory-reading instructions (`mem` unchanged, reads from
    `fragPtsTo addr dq memBs`). -/
theorem step_mem_read_eff_raw {prog : X86.Program}
    {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {pc nextPc addr : BitVec 64} {bs : List (BitVec 8)} {inst : Instr}
    {rb rb' : X86Regs} {dq : DFrac} {memBs : List (BitVec 8)}
    {ug : BitVec 16} {uf : RFlagsMask}
    {Pdelta : List X86.Effect → Prop} {fEffPre fEffPost : EffFragCore X86.X86DivW}
    (hext : prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (hEffStep : EffFragStepCore Pdelta (fun _ => True) id fEffPre fEffPost)
    (heval : ∀ s : X86.State,
      s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
      s.mem.canRead addr memBs.length = true →
      (∀ (i : Nat) (hi : i < memBs.length), s.mem.read8 (addr + BitVec.ofNat 64 i) = memBs[i]'hi) →
      let res := execInstPure inst bs.length s
      res.state.status = .Running ∧ res.state.rip = nextPc ∧ X86Regs.ofState res.state = rb' ∧
      res.state.mem = s.mem ∧ res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧
      res.state.os = s.os ∧ res.undefGpr = ug ∧ res.undefFlags = uf ∧
      ∀ s', res.Agrees s' → Pdelta (.pc pc :: X86.instEffects s s' inst bs.length))
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl)
    (hnoLdmxcsr : isLdmxcsr inst = false := by rfl) :
    ReachesEffRaw prog onExit pc
      iprop(((ownFrag (fragCodeAt pc bs) ∗ ownFrag (fragRegs rb)) ∗ ownFrag (fragPtsTo addr dq memBs)) ∗
        ownEffFrag fEffPre)
      (fun pc' => iprop(⌜pc' = nextPc⌝ ∗
        ((∃ rbFinal : X86Regs, ⌜X86Regs.agreeExcept ug uf rb' rbFinal⌝ ∗ ownFrag (fragRegs rbFinal)) ∗
          ownFrag (fragPtsTo addr dq memBs)) ∗
        ownEffFrag fEffPost)) := by
  have hpreEq :
      iprop(((ownFrag (fragCodeAt pc bs) ∗ ownFrag (fragRegs rb)) ∗ ownFrag (fragPtsTo addr dq memBs)) ∗
          ownEffFrag fEffPre) =
        iprop((ownFrag (fragCodeAt pc bs) ∗ ownFrag (fragRegs rb • fragPtsTo addr dq memBs)) ∗
          ownEffFrag fEffPre) := by
    congr 1; rw [ownFrag_op, BI.sep_assoc.to_eq]
  rw [hpreEq]
  refine ReachesEffRaw.mono_pre
    (assert_pure_l (BI.sep_elim_left.trans (BI.sep_elim_right.trans (own_frag_valid _)))) ?_
  refine ReachesEffRaw.pure_left fun ⟨s0, _, _, hrel0⟩ => ?_
  have hnsvc : inst ≠ .syscall := by
    intro his; subst his
    have hmem0 : X86MachineRel s0 (fragPtsTo addr dq memBs) :=
      x86MachineRel_mono_left (by rw [ORA.comm] at hrel0; exact hrel0)
    obtain ⟨_, hcr0, hpt0⟩ := ptsTo_bytes_of_rel hmem0
    have hst := (heval { s0 with rip := pc, status := .Running } rfl rfl
      (x86MachineRel_mono_left hrel0).1 hcr0 (fun i hi => (hpt0 i hi).2.1)).1
    cases hst
  refine step_exec_eff hext hpos hle15 hdec hnsvc (fun _ _ _ _ => Or.inl hdet) hEffStep fun s hrun hrip hrel s' hagree => ?_
  have hrf : X86MachineRel s (fragRegs rb • fragPtsTo addr dq memBs) :=
    x86MachineRel_mono_left (by rw [ORA.comm] at hrel; exact hrel.2.2)
  have hmemRel : X86MachineRel s (fragPtsTo addr dq memBs) :=
    x86MachineRel_mono_left (by rw [ORA.comm] at hrf; exact hrf)
  obtain ⟨_, hcr, hpt⟩ := ptsTo_bytes_of_rel hmemRel
  obtain ⟨hst', hrip', hrb', hmem', hfs', hgs', hos', hug', huf', hpd⟩ :=
    heval s hrun hrip (x86MachineRel_mono_left hrf).1 hcr (fun i hi => (hpt i hi).2.1)
  have hhi32 : (execInstPure inst bs.length s).undefGprHi32 = 0#16 :=
    execInstPure_undefGprHi32_zero hnoHi32
  rcases hagree with ⟨hagGpr, hagXmm, hagVecHi, hagKmasks, hagRip, hagFlg, hagMx, hagFs, hagGs, hagMem, hagSt, hagCpu, hagOs⟩
  have hAgreeRb : X86Regs.agreeExcept ug uf rb' (X86Regs.ofState s') :=
    ⟨RegFile.agreeExcept_of_agreeExceptMask_zero (by rw [← hhi32, ← hug', ← hrb']; exact hagGpr),
     by rw [← hrb']; exact hagXmm,
     by rw [← huf', ← hrb']; exact hagFlg, by rw [← hrb']; exact hagMx,
     by rw [← hrb']; exact hagVecHi⟩
  refine ⟨hpd s' ⟨hagGpr, hagXmm, hagVecHi, hagKmasks, hagRip, hagFlg, hagMx, hagFs, hagGs, hagMem, hagSt, hagCpu, hagOs⟩,
    Or.inr ⟨hagSt.trans hst', fragRegs (X86Regs.ofState s') • fragPtsTo addr dq memBs, ?_, ?_⟩⟩
  · intro frame hfr
    have hfr' : X86WorldRel s ((fragCodeAt pc bs • fragRegs rb) • (fragPtsTo addr dq memBs • frame)) :=
      ⟨hfr.1, hfr.2.1, (by simp only [ORA.assoc] :
        (fragCodeAt pc bs • (fragRegs rb • fragPtsTo addr dq memBs)) • frame =
        (fragCodeAt pc bs • fragRegs rb) • (fragPtsTo addr dq memBs • frame)) ▸ hfr.2.2⟩
    have hupd := x86WorldRel_update_regs_only (hagMem.trans hmem') (hagFs.trans hfs')
      (hagGs.trans hgs') (hagOs.trans hos') rfl hfr' (hagCpu.trans (execInstPure_cpu_eq inst bs.length s))
      (by rw [hagMx]; exact execInstPure_mxcsrCtrl_preserved inst bs.length s hnoLdmxcsr)
    exact ⟨hupd.1, hupd.2.1, (by simp only [ORA.assoc] :
      fragRegs (X86Regs.ofState s') • (fragPtsTo addr dq memBs • frame) =
      (fragRegs (X86Regs.ofState s') • fragPtsTo addr dq memBs) • frame) ▸ hupd.2.2⟩
  · rw [hagRip.trans hrip', ownFrag_op]
    exact pure_sep_intro_l rfl
      (BI.sep_mono
        (BI.sep_mono
          ((pure_sep_intro_l hAgreeRb .rfl).trans
            (BI.exists_intro (Ψ := fun rbF => iprop(⌜X86Regs.agreeExcept ug uf rb' rbF⌝ ∗ ownFrag (fragRegs rbF)))
              (X86Regs.ofState s'))) .rfl) .rfl)

/-- Traced single-step rule for memory-writing instructions overwriting `fragPtsTo addr (.own 1) bsOld`
    with `bsNew` (`bsNew.length = bsOld.length`). -/
theorem step_mem_write_ptsTo_eff_raw {prog : X86.Program}
    {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {pc nextPc addr : BitVec 64} {bs : List (BitVec 8)} {inst : Instr}
    {rb rb' : X86Regs} {bsOld bsNew : List (BitVec 8)}
    {ug : BitVec 16} {uf : RFlagsMask}
    {Pdelta : List X86.Effect → Prop} {fEffPre fEffPost : EffFragCore X86.X86DivW}
    (hext : prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (hlenEq : bsNew.length = bsOld.length)
    (hEffStep : EffFragStepCore Pdelta (fun _ => True) id fEffPre fEffPost)
    (heval : ∀ s : X86.State,
      s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
      s.mem.canWrite addr bsNew.length = true →
      s.mem.canRead addr bsOld.length = true →
      (∀ (i : Nat) (hi : i < bsOld.length), s.mem.read8 (addr + BitVec.ofNat 64 i) = bsOld[i]'hi) →
      let res := execInstPure inst bs.length s
      res.state.status = .Running ∧ res.state.rip = nextPc ∧ X86Regs.ofState res.state = rb' ∧
      (∀ a, res.state.mem.perm a = s.mem.perm a) ∧ (∀ a, res.state.mem.isAnon a = s.mem.isAnon a) ∧
      (∀ (i : Nat) (hi : i < bsNew.length),
        res.state.mem.isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
        res.state.mem.read8 (addr + BitVec.ofNat 64 i) = bsNew[i]'hi) ∧
      (∀ a, ¬ (a - addr).toNat < bsNew.length → res.state.mem.cells a = s.mem.cells a) ∧
      res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧
      res.state.os = s.os ∧ res.undefGpr = ug ∧ res.undefFlags = uf ∧
      ∀ s', res.Agrees s' → Pdelta (.pc pc :: X86.instEffects s s' inst bs.length))
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl)
    (hnoLdmxcsr : isLdmxcsr inst = false := by rfl) :
    ReachesEffRaw prog onExit pc
      iprop(((ownFrag (fragCodeAt pc bs) ∗ ownFrag (fragRegs rb)) ∗
          ownFrag (fragPtsTo addr (.own 1) bsOld)) ∗ ownEffFrag fEffPre)
      (fun pc' => iprop(⌜pc' = nextPc⌝ ∗
        ((∃ rbFinal : X86Regs, ⌜X86Regs.agreeExcept ug uf rb' rbFinal⌝ ∗ ownFrag (fragRegs rbFinal)) ∗
          ownFrag (fragPtsTo addr (.own 1) bsNew)) ∗
        ownEffFrag fEffPost)) := by
  have hpreEq :
      iprop(((ownFrag (fragCodeAt pc bs) ∗ ownFrag (fragRegs rb)) ∗
            ownFrag (fragPtsTo addr (.own 1) bsOld)) ∗ ownEffFrag fEffPre) =
        iprop((ownFrag (fragCodeAt pc bs) ∗ ownFrag (fragRegs rb • fragPtsTo addr (.own 1) bsOld)) ∗
          ownEffFrag fEffPre) := by
    congr 1; rw [ownFrag_op, BI.sep_assoc.to_eq]
  rw [hpreEq]
  refine ReachesEffRaw.mono_pre
    (assert_pure_l (BI.sep_elim_left.trans (BI.sep_elim_right.trans (own_frag_valid _)))) ?_
  refine ReachesEffRaw.pure_left fun ⟨s0, _, _, hrel0⟩ => ?_
  have hnsvc : inst ≠ .syscall := by
    intro his; subst his
    have hmem0 : X86MachineRel s0 (fragPtsTo addr (.own 1) bsOld) :=
      x86MachineRel_mono_left (by rw [ORA.comm] at hrel0; exact hrel0)
    obtain ⟨_, hcr0, hpt0⟩ := ptsTo_bytes_of_rel hmem0
    obtain ⟨_, hcw0⟩ := AtomSep.linuxMemRel_ptsTo_canWrite_full hmem0.2.2.2.2.2
    have hst := (heval { s0 with rip := pc, status := .Running } rfl rfl
      (x86MachineRel_mono_left hrel0).1 (hlenEq.symm ▸ hcw0) hcr0 (fun i hi => (hpt0 i hi).2.1)).1
    cases hst
  refine step_exec_eff hext hpos hle15 hdec hnsvc (fun _ _ _ _ => Or.inl hdet) hEffStep fun s hrun hrip hrel s' hagree => ?_
  have hrf : X86MachineRel s (fragRegs rb • fragPtsTo addr (.own 1) bsOld) :=
    x86MachineRel_mono_left (by rw [ORA.comm] at hrel; exact hrel.2.2)
  have hmemRel : X86MachineRel s (fragPtsTo addr (.own 1) bsOld) :=
    x86MachineRel_mono_left (by rw [ORA.comm] at hrf; exact hrf)
  obtain ⟨hlenNew, hpermRw, hexcl⟩ := memOld_ptsTo_ok hlenEq hmemRel
  obtain ⟨_, hcr, hpt⟩ := ptsTo_bytes_of_rel hmemRel
  obtain ⟨_, hcwOld⟩ := AtomSep.linuxMemRel_ptsTo_canWrite_full hmemRel.2.2.2.2.2
  obtain ⟨hst', hrip', hrb', hperm', hanon', hwin, hwout, hfs', hgs', hos', hug', huf', hpd⟩ :=
    heval s hrun hrip (x86MachineRel_mono_left hrf).1 (hlenEq.symm ▸ hcwOld) hcr
      (fun i hi => (hpt i hi).2.1)
  have hhi32 : (execInstPure inst bs.length s).undefGprHi32 = 0#16 :=
    execInstPure_undefGprHi32_zero hnoHi32
  rcases hagree with ⟨hagGpr, hagXmm, hagVecHi, hagKmasks, hagRip, hagFlg, hagMx, hagFs, hagGs, hagMem, hagSt, hagCpu, hagOs⟩
  have hAgreeRb : X86Regs.agreeExcept ug uf rb' (X86Regs.ofState s') :=
    ⟨RegFile.agreeExcept_of_agreeExceptMask_zero (by rw [← hhi32, ← hug', ← hrb']; exact hagGpr),
     by rw [← hrb']; exact hagXmm,
     by rw [← huf', ← hrb']; exact hagFlg, by rw [← hrb']; exact hagMx,
     by rw [← hrb']; exact hagVecHi⟩
  refine ⟨hpd s' ⟨hagGpr, hagXmm, hagVecHi, hagKmasks, hagRip, hagFlg, hagMx, hagFs, hagGs, hagMem, hagSt, hagCpu, hagOs⟩,
    Or.inr ⟨hagSt.trans hst', fragRegs (X86Regs.ofState s') • fragPtsTo addr (.own 1) bsNew, ?_, ?_⟩⟩
  · intro frame hfr
    have hfr' : X86WorldRel s (((fragCodeAt pc bs • fragRegs rb) • fragPtsTo addr (.own 1) bsOld) • frame) :=
      ⟨hfr.1, hfr.2.1, (by simp only [ORA.assoc] :
        (fragCodeAt pc bs • (fragRegs rb • fragPtsTo addr (.own 1) bsOld)) • frame =
        ((fragCodeAt pc bs • fragRegs rb) • fragPtsTo addr (.own 1) bsOld) • frame) ▸ hfr.2.2⟩
    exact x86WorldRel_update_regs_and_mem rfl (fun _ => rfl) rfl hlenNew hexcl hpermRw
      (fun a => by rw [hagMem]; exact hperm' a) (fun a => by rw [hagMem]; exact hanon' a)
      (fun i hi => by rw [hagMem]; exact hwin i hi) (fun a hout => by rw [hagMem]; exact hwout a hout)
      (hagFs.trans hfs') (hagGs.trans hgs') (hagOs.trans hos') hfr'
      (hagCpu.trans (execInstPure_cpu_eq inst bs.length s))
      (by rw [hagMx]; exact execInstPure_mxcsrCtrl_preserved inst bs.length s hnoLdmxcsr)
  · rw [hagRip.trans hrip', ownFrag_op]
    exact pure_sep_intro_l rfl
      (BI.sep_mono
        (BI.sep_mono
          ((pure_sep_intro_l hAgreeRb .rfl).trans
            (BI.exists_intro (Ψ := fun rbF => iprop(⌜X86Regs.agreeExcept ug uf rb' rbF⌝ ∗ ownFrag (fragRegs rbF)))
              (X86Regs.ofState s'))) .rfl) .rfl)

/-- Traced single-step rule for memory-writing instructions initializing `fragPtsToUninit addr bsNew.length`
    with `bsNew`. -/
theorem step_mem_write_uninit_eff_raw {prog : X86.Program}
    {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {pc nextPc addr : BitVec 64} {bs : List (BitVec 8)} {inst : Instr}
    {rb rb' : X86Regs} {bsNew : List (BitVec 8)}
    {ug : BitVec 16} {uf : RFlagsMask}
    {Pdelta : List X86.Effect → Prop} {fEffPre fEffPost : EffFragCore X86.X86DivW}
    (hext : prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (hEffStep : EffFragStepCore Pdelta (fun _ => True) id fEffPre fEffPost)
    (heval : ∀ s : X86.State,
      s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
      s.mem.canWrite addr bsNew.length = true →
      let res := execInstPure inst bs.length s
      res.state.status = .Running ∧ res.state.rip = nextPc ∧ X86Regs.ofState res.state = rb' ∧
      (∀ a, res.state.mem.perm a = s.mem.perm a) ∧ (∀ a, res.state.mem.isAnon a = s.mem.isAnon a) ∧
      (∀ (i : Nat) (hi : i < bsNew.length),
        res.state.mem.isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
        res.state.mem.read8 (addr + BitVec.ofNat 64 i) = bsNew[i]'hi) ∧
      (∀ a, ¬ (a - addr).toNat < bsNew.length → res.state.mem.cells a = s.mem.cells a) ∧
      res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧
      res.state.os = s.os ∧ res.undefGpr = ug ∧ res.undefFlags = uf ∧
      ∀ s', res.Agrees s' → Pdelta (.pc pc :: X86.instEffects s s' inst bs.length))
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl)
    (hnoLdmxcsr : isLdmxcsr inst = false := by rfl) :
    ReachesEffRaw prog onExit pc
      iprop(((ownFrag (fragCodeAt pc bs) ∗ ownFrag (fragRegs rb)) ∗
          ownFrag (fragPtsToUninit addr bsNew.length)) ∗ ownEffFrag fEffPre)
      (fun pc' => iprop(⌜pc' = nextPc⌝ ∗
        ((∃ rbFinal : X86Regs, ⌜X86Regs.agreeExcept ug uf rb' rbFinal⌝ ∗ ownFrag (fragRegs rbFinal)) ∗
          ownFrag (fragPtsTo addr (.own 1) bsNew)) ∗
        ownEffFrag fEffPost)) := by
  have hpreEq :
      iprop(((ownFrag (fragCodeAt pc bs) ∗ ownFrag (fragRegs rb)) ∗
            ownFrag (fragPtsToUninit addr bsNew.length)) ∗ ownEffFrag fEffPre) =
        iprop((ownFrag (fragCodeAt pc bs) ∗ ownFrag (fragRegs rb • fragPtsToUninit addr bsNew.length)) ∗
          ownEffFrag fEffPre) := by
    congr 1; rw [ownFrag_op, BI.sep_assoc.to_eq]
  rw [hpreEq]
  refine ReachesEffRaw.mono_pre
    (assert_pure_l (BI.sep_elim_left.trans (BI.sep_elim_right.trans (own_frag_valid _)))) ?_
  refine ReachesEffRaw.pure_left fun ⟨s0, _, _, hrel0⟩ => ?_
  have hnsvc : inst ≠ .syscall := by
    intro his; subst his
    have hmem0 : X86MachineRel s0 (fragPtsToUninit addr bsNew.length) :=
      x86MachineRel_mono_left (by rw [ORA.comm] at hrel0; exact hrel0)
    have hst := (heval { s0 with rip := pc, status := .Running } rfl rfl
      (x86MachineRel_mono_left hrel0).1 (AtomSep.linuxMemRel_ptsToUninit_canWrite hmem0.2.2.2.2.2).2).1
    cases hst
  refine step_exec_eff hext hpos hle15 hdec hnsvc (fun _ _ _ _ => Or.inl hdet) hEffStep fun s hrun hrip hrel s' hagree => ?_
  have hrf : X86MachineRel s (fragRegs rb • fragPtsToUninit addr bsNew.length) :=
    x86MachineRel_mono_left (by rw [ORA.comm] at hrel; exact hrel.2.2)
  have hmemRel : X86MachineRel s (fragPtsToUninit addr bsNew.length) :=
    x86MachineRel_mono_left (by rw [ORA.comm] at hrf; exact hrf)
  obtain ⟨hlenNew, hpermRw, hexcl⟩ := memOld_uninit_ok hmemRel
  obtain ⟨hst', hrip', hrb', hperm', hanon', hwin, hwout, hfs', hgs', hos', hug', huf', hpd⟩ :=
    heval s hrun hrip (x86MachineRel_mono_left hrf).1
      (AtomSep.linuxMemRel_ptsToUninit_canWrite hmemRel.2.2.2.2.2).2
  have hhi32 : (execInstPure inst bs.length s).undefGprHi32 = 0#16 :=
    execInstPure_undefGprHi32_zero hnoHi32
  rcases hagree with ⟨hagGpr, hagXmm, hagVecHi, hagKmasks, hagRip, hagFlg, hagMx, hagFs, hagGs, hagMem, hagSt, hagCpu, hagOs⟩
  have hAgreeRb : X86Regs.agreeExcept ug uf rb' (X86Regs.ofState s') :=
    ⟨RegFile.agreeExcept_of_agreeExceptMask_zero (by rw [← hhi32, ← hug', ← hrb']; exact hagGpr),
     by rw [← hrb']; exact hagXmm,
     by rw [← huf', ← hrb']; exact hagFlg, by rw [← hrb']; exact hagMx,
     by rw [← hrb']; exact hagVecHi⟩
  refine ⟨hpd s' ⟨hagGpr, hagXmm, hagVecHi, hagKmasks, hagRip, hagFlg, hagMx, hagFs, hagGs, hagMem, hagSt, hagCpu, hagOs⟩,
    Or.inr ⟨hagSt.trans hst', fragRegs (X86Regs.ofState s') • fragPtsTo addr (.own 1) bsNew, ?_, ?_⟩⟩
  · intro frame hfr
    have hfr' : X86WorldRel s (((fragCodeAt pc bs • fragRegs rb) • fragPtsToUninit addr bsNew.length) • frame) :=
      ⟨hfr.1, hfr.2.1, (by simp only [ORA.assoc] :
        (fragCodeAt pc bs • (fragRegs rb • fragPtsToUninit addr bsNew.length)) • frame =
        ((fragCodeAt pc bs • fragRegs rb) • fragPtsToUninit addr bsNew.length) • frame) ▸ hfr.2.2⟩
    exact x86WorldRel_update_regs_and_mem rfl (fun _ => rfl) rfl hlenNew hexcl hpermRw
      (fun a => by rw [hagMem]; exact hperm' a) (fun a => by rw [hagMem]; exact hanon' a)
      (fun i hi => by rw [hagMem]; exact hwin i hi) (fun a hout => by rw [hagMem]; exact hwout a hout)
      (hagFs.trans hfs') (hagGs.trans hgs') (hagOs.trans hos') hfr'
      (hagCpu.trans (execInstPure_cpu_eq inst bs.length s))
      (by rw [hagMx]; exact execInstPure_mxcsrCtrl_preserved inst bs.length s hnoLdmxcsr)
  · rw [hagRip.trans hrip', ownFrag_op]
    exact pure_sep_intro_l rfl
      (BI.sep_mono
        (BI.sep_mono
          ((pure_sep_intro_l hAgreeRb .rfl).trans
            (BI.exists_intro (Ψ := fun rbF => iprop(⌜X86Regs.agreeExcept ug uf rb' rbF⌝ ∗ ownFrag (fragRegs rbF)))
              (X86Regs.ofState s'))) .rfl) .rfl)

/-! ## 3. Traced Adequacy (`adequacy_safeRunEff`, `adequacy_safeRunTraceEff_stop`) -/

/-- Traced whole-process adequacy into `AtomSep.SafeRunEffCore` directly over `X86.stepEffects`. -/
theorem adequacy_safeRunEff {prog : X86.Program}
    {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {s0 : X86.State} {entryPc : BitVec 64} {f0 : X86MachineFrag} (memCap : Option Nat)
    (hrun : s0.status = .Running)
    (hpc : s0.rip = entryPc)
    (hrel : X86WorldRel s0 f0)
    (hexec : iprop(ownFrag f0 ∗ ownEffFrag (initEffFrag memCap)) ⊢ ExecAtEffRaw prog onExit entryPc) :
    SafeRunEffCore (fun st => st.status) (fun st => st.os)
      (X86.Step prog) (X86.stepEffects prog) onExit [] s0 := by
  let onStopFalse : StopPredCore X86.State := fun _ _ => False
  have h1 :
      iprop(ownFrag f0 ∗ ownEffFrag (initEffFrag memCap)) ⊢
        iprop((StateInterp s0 ∗ StopTraceEffInterp onStopFalse [s0] true [] memCap none false) -∗
          |==> ⌜SafeRunTraceEffCore (fun st => st.status) (fun st => st.os)
            (X86.Step prog) (X86.stepEffects prog) onExit (addHorizonCore onStopFalse none)
            [s0] [] s0⌝) := by
    have he := (((((((hexec.trans (BI.forall_elim (DiscreteVal.mk onStopFalse))).trans
      (BI.forall_elim (none : Option Nat))).trans (BI.forall_elim [s0])).trans
      (BI.forall_elim [])).trans (BI.forall_elim memCap)).trans
      (BI.forall_elim false)).trans (BI.forall_elim s0))
    exact (pure_sep_intro_l ⟨hrun, hpc, rfl, fun h => nomatch h⟩ he).trans
      (BI.sep_symm.trans (BI.wand_elim .rfl))
  have h3 :
      iprop((StateInterp s0 ∗ StopTraceEffInterp onStopFalse [s0] true [] memCap none false) ∗
        (ownFrag f0 ∗ ownEffFrag (initEffFrag memCap))) ⊢
        ⌜SafeRunTraceEffCore (fun st => st.status) (fun st => st.os)
          (X86.Step prog) (X86.stepEffects prog) onExit (addHorizonCore onStopFalse none)
          [s0] [] s0⌝ :=
    (BI.sep_symm.trans ((BI.sep_mono h1 .rfl).trans (BI.wand_elim .rfl))).trans bupd_pure_elim
  let x0 : X86WorldUR :=
    (ORA.op (authState s0) (◯V f0),
      (ORA.op (AtomSep.authStopTraceEffCore onStopFalse [s0] true [] false memCap none false)
        (AtomSep.fragEffCore (initEffFrag memCap)),
       (UORA.unit : AtomSep.GhostUR)))
  have hv0 : ✓{0} x0 := by
    refine ⟨(View.auth_one_op_frag_validN_iff (R := X86WorldViewRel) (n := 0)).mpr hrel, ?_, UORA.unit_valid.validN⟩
    refine (View.auth_one_op_frag_validN_iff (R := AtomSep.StopTraceViewRelCore X86.State X86.X86DivW) (n := 0)).mpr
      ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ _ h => nomatch h), ?_⟩
    refine ⟨rfl, rfl, rfl, ⟨DFrac.valid_own_one, rfl⟩, ?_, ?_, Nat.le_refl 0, (fun h => nomatch h), fun _ h => nomatch h⟩
    · intro ag hag; injection hag with heq; subst heq; exact .rfl
    · cases memCap with
      | none => trivial
      | some B =>
        change AsmCore.memAccessBytes ([] : List X86.Effect) + B ≤ B
        simp [AsmCore.memAccessBytes]
  have hop_eq :
      iprop((StateInterp s0 ∗ StopTraceEffInterp onStopFalse [s0] true [] memCap none false) ∗
        (ownFrag f0 ∗ ownEffFrag (initEffFrag memCap))) = UPred.ownM x0 := by
    have hsi :
        iprop(StateInterp s0 ∗ StopTraceEffInterp onStopFalse [s0] true [] memCap none false) =
          UPred.ownM (authState s0,
            (AtomSep.authStopTraceEffCore onStopFalse [s0] true [] false memCap none false,
             (UORA.unit : AtomSep.GhostUR))) := by
      unfold StateInterp StopTraceEffInterp stopTraceWorld
      rw [← (UPred.ownM_op _ _).to_eq]
      exact congrArg UPred.ownM
        (Prod.ext
          (by change ORA.op (authState s0) UORA.unit = authState s0; rw [ORA.comm, UORA.unit_left_id])
          (Prod.ext UORA.unit_left_id UORA.unit_left_id))
    have hfr :
        iprop(ownFrag f0 ∗ ownEffFrag (initEffFrag memCap)) =
          UPred.ownM (◯V f0,
            (AtomSep.fragEffCore (initEffFrag memCap), (UORA.unit : AtomSep.GhostUR))) := by
      unfold ownFrag ownEffFrag fragWorld stopTraceWorld
      rw [← (UPred.ownM_op _ _).to_eq]
      exact congrArg UPred.ownM
        (Prod.ext
          (by change ORA.op (◯V f0) UORA.unit = ◯V f0; rw [ORA.comm, UORA.unit_left_id])
          (Prod.ext UORA.unit_left_id UORA.unit_left_id))
    rw [hsi, hfr, ← (UPred.ownM_op _ _).to_eq]
    exact congrArg UPred.ownM (Prod.ext rfl (Prod.ext rfl UORA.unit_left_id))
  rw [hop_eq] at h3
  exact SafeRunTraceEffCore.to_safeRunEff
    (fun _ _ h => by rcases h with h | ⟨_, h, _⟩ <;> exact nomatch h)
    (h3 0 ⟨x0, hv0⟩ (ORA.ordN_refl _))

private theorem safeRunEffCore_to_stepReachesTrace {prog : X86.Program}
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {tracePost : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {eff : List X86.Effect} {s0 : X86.State}
    (h : SafeRunEffCore (fun st => st.status) (fun st => st.os)
      (X86.Step prog) (X86.stepEffects prog) (fun out tr => onExit out ∧ tracePost out tr) eff s0) :
    X86.StepReachesTrace prog
      (fun sf tr =>
        (∃ out, SingleTerminatedOutcome sf out ∧ onExit out ∧ tracePost out tr) ∨
        sf.status = .OutOfMemory ∧ False) s0 eff := by
  induction h with
  | exited hst hout =>
    exact X86.StepReachesTrace.here (Or.inl ⟨_, Or.inl ⟨_, hst, rfl⟩, hout.1, hout.2⟩)
  | signaled hst hout =>
    exact X86.StepReachesTrace.here (Or.inl ⟨_, Or.inr ⟨_, hst, rfl⟩, hout.1, hout.2⟩)
  | step hrun hprog _ ih =>
    exact X86.StepReachesTrace.step hrun hprog ih

/-- Lift `SafeRunEffCore` directly into `X86.Process.SingleProcessRunsTo` with a trace postcondition. -/
theorem safeRunEffCore_to_processRunsTo {prog : X86.Program}
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {tracePost : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop} {s0 : X86.State}
    (h : SafeRunEffCore (fun st => st.status) (fun st => st.os)
      (X86.Step prog) (X86.stepEffects prog) (fun out tr => onExit out ∧ tracePost out tr) [] s0) :
    SingleProcessRunsTo prog s0 onExit (fun _ => False) tracePost :=
  safeRunEffCore_to_stepReachesTrace h

/-- Traced stop-predicate adequacy with `synced = true`, supplying `ownStopTrace onStop` and
    `ownEffFrag (fragEffSynced true)` alongside `initEffFrag memCap` and an initial ghost camera
    element `g0`. -/
theorem adequacy_safeRunTraceEff_stop {prog : X86.Program}
    {onStop : StopPredCore X86.State}
    {s0 : X86.State} {entryPc : BitVec 64} {f0 : X86MachineFrag} {g0 : AtomSep.GhostUR}
    (memCap : Option Nat)
    (hrun : s0.status = .Running)
    (hpc : s0.rip = entryPc)
    (hrel : X86WorldRel s0 f0)
    (hg0 : ✓{0} g0)
    (hexec :
      iprop(ownFrag f0 ∗ UPred.ownM (ghostWorld g0) ∗
          ownEffFrag (initEffFrag memCap) ∗ ownStopTrace onStop ∗ ownEffFrag (fragEffSynced true)) ⊢
        ExecAtEffRaw prog (fun _ _ => False) entryPc) :
    SafeRunTraceEffCore (fun st => st.status) (fun st => st.os)
      (X86.Step prog) (X86.stepEffects prog) (fun _ _ => False) (addHorizonCore onStop none)
      [s0] [] s0 := by
  have h1 :
      iprop(ownFrag f0 ∗ UPred.ownM (ghostWorld g0) ∗
          ownEffFrag (initEffFrag memCap) ∗ ownStopTrace onStop ∗ ownEffFrag (fragEffSynced true)) ⊢
        iprop((StateInterp s0 ∗ StopTraceEffInterp onStop [s0] true [] memCap none true) -∗
          |==> ⌜SafeRunTraceEffCore (fun st => st.status) (fun st => st.os)
            (X86.Step prog) (X86.stepEffects prog) (fun _ _ => False) (addHorizonCore onStop none)
            [s0] [] s0⌝) := by
    have he := (((((((hexec.trans (BI.forall_elim (DiscreteVal.mk onStop))).trans
      (BI.forall_elim (none : Option Nat))).trans (BI.forall_elim [s0])).trans
      (BI.forall_elim [])).trans (BI.forall_elim memCap)).trans
      (BI.forall_elim true)).trans (BI.forall_elim s0))
    exact (pure_sep_intro_l ⟨hrun, hpc, rfl, fun _ => rfl⟩ he).trans
      (BI.sep_symm.trans (BI.wand_elim .rfl))
  have h3 :
      iprop((StateInterp s0 ∗ StopTraceEffInterp onStop [s0] true [] memCap none true) ∗
        (ownFrag f0 ∗ UPred.ownM (ghostWorld g0) ∗
          ownEffFrag (initEffFrag memCap) ∗ ownStopTrace onStop ∗ ownEffFrag (fragEffSynced true))) ⊢
        ⌜SafeRunTraceEffCore (fun st => st.status) (fun st => st.os)
          (X86.Step prog) (X86.stepEffects prog) (fun _ _ => False) (addHorizonCore onStop none)
          [s0] [] s0⌝ :=
    (BI.sep_symm.trans ((BI.sep_mono h1 .rfl).trans (BI.wand_elim .rfl))).trans bupd_pure_elim
  let stFrag : AtomSep.StopTraceFragURCore X86.State X86.X86DivW :=
    (((some (toAgree ⟨Sum.inl (fun _ => onStop)⟩), none), fun _ => none),
      initEffFrag memCap • fragEffSynced true)
  let x0 : X86WorldUR :=
    (ORA.op (authState s0) (◯V f0),
      (ORA.op (AtomSep.authStopTraceEffCore onStop [s0] true [] false memCap none true)
        (◯V stFrag),
       g0))
  have hv0 : ✓{0} x0 := by
    refine ⟨(View.auth_one_op_frag_validN_iff (R := X86WorldViewRel) (n := 0)).mpr hrel, ?_, hg0⟩
    refine (View.auth_one_op_frag_validN_iff
      (R := AtomSep.StopTraceViewRelCore X86.State X86.X86DivW) (n := 0)).mpr ?_
    refine ⟨?_, (fun _ h => nomatch h), (fun _ _ h => nomatch h), ?_⟩
    · intro ag hag; injection hag with heq; subst heq; exact .rfl
    · refine ⟨rfl, rfl, rfl, ⟨DFrac.valid_own_one, rfl⟩, ?_, ?_, Nat.le_refl 0, (fun h => nomatch h), ?_⟩
      · intro ag hag; injection hag with heq; subst heq; exact .rfl
      · cases memCap with
        | none => trivial
        | some B =>
          change AsmCore.memAccessBytes ([] : List X86.Effect) + (B + 0) ≤ B
          simp [AsmCore.memAccessBytes]
      · intro ag hag; injection hag with heq; subst heq; exact .rfl
  have hstFragOp :
      ORA.op (AtomSep.fragEffCore (State := X86.State) (initEffFrag memCap))
        (ORA.op (AtomSep.fragStopTraceCore onStop)
          (AtomSep.fragEffCore (fragEffSynced true))) =
      (◯V stFrag : X86StopTraceUR) := by
    apply congrArg View.Frag
    refine Prod.ext (Prod.ext (Prod.ext rfl rfl) rfl) ?_
    change initEffFrag memCap • (UORA.unit • fragEffSynced true) = initEffFrag memCap • fragEffSynced true
    rw [UORA.unit_left_id]
  have hop_eq :
      iprop((StateInterp s0 ∗ StopTraceEffInterp onStop [s0] true [] memCap none true) ∗
        (ownFrag f0 ∗ UPred.ownM (ghostWorld g0) ∗
          ownEffFrag (initEffFrag memCap) ∗ ownStopTrace onStop ∗ ownEffFrag (fragEffSynced true))) =
        UPred.ownM x0 := by
    have hsi :
        iprop(StateInterp s0 ∗ StopTraceEffInterp onStop [s0] true [] memCap none true) =
          UPred.ownM (authState s0,
            (AtomSep.authStopTraceEffCore onStop [s0] true [] false memCap none true,
             (UORA.unit : AtomSep.GhostUR))) := by
      unfold StateInterp StopTraceEffInterp stopTraceWorld
      rw [← (UPred.ownM_op _ _).to_eq]
      exact congrArg UPred.ownM
        (Prod.ext
          (by change ORA.op (authState s0) UORA.unit = authState s0; rw [ORA.comm, UORA.unit_left_id])
          (Prod.ext UORA.unit_left_id UORA.unit_left_id))
    have hst :
        iprop(ownEffFrag (initEffFrag memCap) ∗ ownStopTrace onStop ∗ ownEffFrag (fragEffSynced true)) =
          UPred.ownM (stopTraceWorld (◯V stFrag)) := by
      unfold ownEffFrag ownStopTrace
      rw [← (UPred.ownM_op _ _).to_eq, ← (UPred.ownM_op _ _).to_eq,
        ← stopTraceWorld_op, ← stopTraceWorld_op, hstFragOp]
    have hfr :
        iprop(ownFrag f0 ∗ UPred.ownM (ghostWorld g0) ∗
            ownEffFrag (initEffFrag memCap) ∗ ownStopTrace onStop ∗ ownEffFrag (fragEffSynced true)) =
          UPred.ownM (◯V f0, ((◯V stFrag : X86StopTraceUR), g0)) := by
      rw [hst]
      unfold ownFrag fragWorld ghostWorld stopTraceWorld
      rw [← (UPred.ownM_op _ _).to_eq, ← (UPred.ownM_op _ _).to_eq]
      refine congrArg UPred.ownM (Prod.ext ?_ (Prod.ext ?_ ?_))
      · change ORA.op (◯V f0) (ORA.op UORA.unit UORA.unit) = ◯V f0
        rw [UORA.unit_left_id, ORA.comm, UORA.unit_left_id]
      · change ORA.op UORA.unit (ORA.op UORA.unit (◯V stFrag)) = ◯V stFrag
        rw [UORA.unit_left_id, UORA.unit_left_id]
      · change ORA.op UORA.unit (ORA.op g0 UORA.unit) = g0
        rw [UORA.unit_left_id, ORA.comm, UORA.unit_left_id]
    rw [hsi, hfr, ← (UPred.ownM_op _ _).to_eq]
    exact congrArg UPred.ownM (Prod.ext rfl (Prod.ext rfl UORA.unit_left_id))
  rw [hop_eq] at h3
  exact h3 0 ⟨x0, hv0⟩ (ORA.ordN_refl _)

/-- Convert a stop-predicate `SafeRunTraceEffCore` derivation (`onExit = False`, `horizon = none`)
    into concrete `X86.StepReachesTrace prog Q s0 []` directly over `X86.stepEffects prog`. -/
theorem safeRunTraceEff_stop_to_stepReachesTrace {prog : X86.Program}
    {onStop : StopPredCore X86.State} {Q : X86.State → List X86.Effect → Prop}
    {stTr : List X86.State} {eff : List X86.Effect} {s0 : X86.State}
    (hsync : eff = traceEffectsCore (X86.stepEffects prog) stTr)
    (hlast : stTr.getLast? = some s0)
    (hQ : ∀ tr sf, sf.status = .Running → onStop tr sf →
      Q sf (traceEffectsCore (X86.stepEffects prog) tr))
    (h : SafeRunTraceEffCore (fun st => st.status) (fun st => st.os)
      (X86.Step prog) (X86.stepEffects prog) (fun _ _ => False) (addHorizonCore onStop none)
      stTr eff s0) :
    X86.StepReachesTrace prog Q s0 eff := by
  induction h with
  | exited _ hF => exact False.elim hF
  | signaled _ hF => exact False.elim hF
  | stop hrun hstop =>
    rcases hstop with hst | ⟨_, hnone, _⟩
    · rw [hsync]
      exact X86.StepReachesTrace.here (hQ _ _ hrun hst)
    · cases hnone
  | step hrun hprog _ ih =>
    refine X86.StepReachesTrace.step hrun hprog fun s' hstep => ?_
    refine ih s' hstep ?_ (by simp)
    rw [AtomSep.traceEffectsCore_append_singleton (X86.stepEffects prog) _ _ s' hlast, hsync]

/-! ## 4. History-Indexed State-Invariant Traced Execution (`ExecAtEffHistInvRaw`, `ReachesEffHistInvRaw`) -/

/-- History-indexed, state-invariant-coupled traced continuation-passing execution anchor at `pc`
    over `UPred X86WorldUR`. Unlike `ExecAtEffRaw`, `stepRel` observes the accumulated effect
    history `eff` and couples a user-chosen state invariant `Pstate s` (such as public VM-metadata
    equality under `EnvModel.linuxAlloc`). -/
@[expose] def ExecAtEffHistInvRaw
    (stepRel : List X86.Effect → X86.State → X86.State → Prop)
    (stepEffects : X86.State → X86.State → List X86.Effect)
    (onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop)
    (Pstate : X86.State → Prop)
    (pc : BitVec 64) : UPred X86WorldUR :=
  iprop(∀ (box : DiscreteVal (StopPredCore X86.State)) (horizon : Option Nat)
      (tr : List X86.State) (eff : List X86.Effect) (memCap : Option Nat) (synced : Bool)
      (s : X86.State),
    ⌜s.status = .Running ∧ s.rip = pc ∧ Pstate s ∧ tr.getLast? = some s ∧
      (synced = true → eff = traceEffectsCore stepEffects tr)⌝ -∗
    (StateInterp s ∗ StopTraceEffInterp box.val tr true eff memCap horizon synced) -∗
    |==> ⌜SafeRunTraceEffHistCore (fun st => st.status) (fun st => st.os)
      stepRel stepEffects onExit (addHorizonCore box.val horizon) tr eff s⌝)

theorem bupd_execAtEffHistInvRaw
    {stepRel : List X86.Effect → X86.State → X86.State → Prop}
    {stepEffects : X86.State → X86.State → List X86.Effect}
    {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {Pstate : X86.State → Prop} {pc : BitVec 64} :
    (|==> ExecAtEffHistInvRaw stepRel stepEffects onExit Pstate pc) ⊢
      ExecAtEffHistInvRaw stepRel stepEffects onExit Pstate pc := by
  unfold ExecAtEffHistInvRaw
  refine BI.forall_intro fun box => BI.forall_intro fun horizon => BI.forall_intro fun tr =>
    BI.forall_intro fun eff => BI.forall_intro fun memCap => BI.forall_intro fun synced =>
    BI.forall_intro fun s => BI.wand_intro (BI.wand_intro ?_)
  refine BI.sep_assoc.mp.trans ?_
  refine BIUpdate.frame_right.trans ?_
  refine (BIUpdate.mono ?_).trans BIUpdate.trans
  refine (BI.sep_mono (((((((BI.forall_elim box).trans (BI.forall_elim horizon)).trans
    (BI.forall_elim tr)).trans (BI.forall_elim eff)).trans (BI.forall_elim memCap)).trans
    (BI.forall_elim synced)).trans (BI.forall_elim s)) .rfl).trans ?_
  refine BI.sep_assoc.mpr.trans ?_
  exact (BI.sep_mono (BI.wand_elim .rfl) .rfl).trans (BI.wand_elim .rfl)

theorem execAtEffHistInvRaw_mono
    {stepRel : List X86.Effect → X86.State → X86.State → Prop}
    {stepEffects : X86.State → X86.State → List X86.Effect}
    {onExit1 onExit2 : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {Pstate : X86.State → Prop} {pc : BitVec 64}
    (hmono : ∀ out tr, onExit1 out tr → onExit2 out tr) :
    ExecAtEffHistInvRaw stepRel stepEffects onExit1 Pstate pc ⊢
      ExecAtEffHistInvRaw stepRel stepEffects onExit2 Pstate pc := by
  unfold ExecAtEffHistInvRaw
  refine BI.forall_intro fun box => BI.forall_intro fun horizon => BI.forall_intro fun tr =>
    BI.forall_intro fun eff => BI.forall_intro fun memCap => BI.forall_intro fun synced =>
    BI.forall_intro fun s => BI.wand_intro (BI.wand_intro ?_)
  refine (BI.sep_mono_left (BI.sep_mono_left
    (((((((BI.forall_elim box).trans (BI.forall_elim horizon)).trans
      (BI.forall_elim tr)).trans (BI.forall_elim eff)).trans (BI.forall_elim memCap)).trans
      (BI.forall_elim synced)).trans (BI.forall_elim s)))).trans ?_
  refine (BI.sep_mono_left (BI.wand_elim .rfl)).trans ?_
  refine (BI.wand_elim .rfl).trans ?_
  exact BIUpdate.mono (BI.pure_elim' fun hs => BI.pure_intro (hs.mono hmono))

theorem execAtEffHistInvRaw_mono_state
    {stepRel : List X86.Effect → X86.State → X86.State → Prop}
    {stepEffects : X86.State → X86.State → List X86.Effect}
    {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {Pstate1 Pstate2 : X86.State → Prop} {pc : BitVec 64}
    (himp : ∀ s, Pstate2 s → Pstate1 s) :
    ExecAtEffHistInvRaw stepRel stepEffects onExit Pstate1 pc ⊢
      ExecAtEffHistInvRaw stepRel stepEffects onExit Pstate2 pc := by
  unfold ExecAtEffHistInvRaw
  refine BI.forall_intro fun box => BI.forall_intro fun horizon => BI.forall_intro fun tr =>
    BI.forall_intro fun eff => BI.forall_intro fun memCap => BI.forall_intro fun synced =>
    BI.forall_intro fun s => BI.wand_intro (BI.wand_intro ?_)
  refine (BI.sep_mono
    (BI.sep_mono
      (((((((BI.forall_elim box).trans (BI.forall_elim horizon)).trans
        (BI.forall_elim tr)).trans (BI.forall_elim eff)).trans (BI.forall_elim memCap)).trans
        (BI.forall_elim synced)).trans (BI.forall_elim s))
      (BI.pure_mono
        (φ1 := s.status = .Running ∧ s.rip = pc ∧ Pstate2 s ∧ tr.getLast? = some s ∧
          (synced = true → eff = traceEffectsCore stepEffects tr))
        (φ2 := s.status = .Running ∧ s.rip = pc ∧ Pstate1 s ∧ tr.getLast? = some s ∧
          (synced = true → eff = traceEffectsCore stepEffects tr))
        fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, himp s h3, h4, h5⟩)) .rfl).trans ?_
  exact (BI.sep_mono_left (BI.wand_elim .rfl)).trans (BI.wand_elim .rfl)

theorem execAtEffRaw_to_execAtEffHistInvRaw {prog : X86.Program}
    {stepRel : List X86.Effect → X86.State → X86.State → Prop}
    {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {Pstate : X86.State → Prop} {pc : BitVec 64}
    (href : ∀ eff s s', stepRel eff s s' → X86.Step prog s s')
    (hprog : ∀ eff s, s.status = .Running → (∃ s', X86.Step prog s s') → ∃ s', stepRel eff s s') :
    ExecAtEffRaw prog onExit pc ⊢
      ExecAtEffHistInvRaw stepRel (X86.stepEffects prog) onExit Pstate pc := by
  unfold ExecAtEffRaw ExecAtEffHistInvRaw
  refine BI.forall_intro fun box => BI.forall_intro fun horizon => BI.forall_intro fun tr =>
    BI.forall_intro fun eff => BI.forall_intro fun memCap => BI.forall_intro fun synced =>
    BI.forall_intro fun s => BI.wand_intro (BI.wand_intro ?_)
  refine (BI.sep_mono
    (BI.sep_mono
      (((((((BI.forall_elim box).trans (BI.forall_elim horizon)).trans
        (BI.forall_elim tr)).trans (BI.forall_elim eff)).trans (BI.forall_elim memCap)).trans
        (BI.forall_elim synced)).trans (BI.forall_elim s))
      (BI.pure_mono
        (φ1 := s.status = .Running ∧ s.rip = pc ∧ Pstate s ∧ tr.getLast? = some s ∧
          (synced = true → eff = traceEffectsCore (X86.stepEffects prog) tr))
        (φ2 := s.status = .Running ∧ s.rip = pc ∧ tr.getLast? = some s ∧
          (synced = true → eff = traceEffectsCore (X86.stepEffects prog) tr))
        fun ⟨h1, h2, _, h4, h5⟩ => ⟨h1, h2, h4, h5⟩)) .rfl).trans ?_
  refine (BI.sep_mono_left (BI.wand_elim .rfl)).trans ((BI.wand_elim .rfl).trans ?_)
  exact BIUpdate.mono (BI.pure_elim' fun hs =>
    BI.pure_intro (SafeRunTraceEffHistCore.of_safeRunTraceEff href hprog hs))

/-- History-indexed, state-invariant-coupled CPS reachability judgment over `UPred X86WorldUR`. -/
@[expose] def ReachesEffHistInvRaw
    (stepRel : List X86.Effect → X86.State → X86.State → Prop)
    (stepEffects : X86.State → X86.State → List X86.Effect)
    (onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop)
    (Pstate : X86.State → Prop) (Pstate' : BitVec 64 → X86.State → Prop)
    (pc : BitVec 64) (P : UPred X86WorldUR) (post : BitVec 64 → UPred X86WorldUR) : Prop :=
  P ⊢ iprop((∀ pc', post pc' -∗ ExecAtEffHistInvRaw stepRel stepEffects onExit (Pstate' pc') pc') -∗
    ExecAtEffHistInvRaw stepRel stepEffects onExit Pstate pc)

namespace ReachesEffHistInvRaw

theorem refl (stepRel : List X86.Effect → X86.State → X86.State → Prop)
    (stepEffects : X86.State → X86.State → List X86.Effect)
    (onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop)
    (Pstate : X86.State → Prop) (pc : BitVec 64) (P : UPred X86WorldUR) :
    ReachesEffHistInvRaw stepRel stepEffects onExit Pstate (fun _ => Pstate) pc P
      (fun pc' => iprop(⌜pc' = pc⌝ ∗ P)) := by
  refine BI.wand_intro ?_
  refine (BI.sep_mono .rfl (BI.forall_elim pc)).trans ?_
  refine (BI.sep_mono (pure_sep_intro_l (rfl : pc = pc) .rfl) .rfl).trans ?_
  exact BI.sep_symm.trans (BI.wand_elim .rfl)

theorem conseq
    {stepRel : List X86.Effect → X86.State → X86.State → Prop}
    {stepEffects : X86.State → X86.State → List X86.Effect}
    {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {Pstate1 Pstate2 : X86.State → Prop} {Pstate1' Pstate2' : BitVec 64 → X86.State → Prop}
    {pc : BitVec 64} {P P' : UPred X86WorldUR} {post post' : BitVec 64 → UPred X86WorldUR}
    (hpre : P ⊢ P') (hstate : ∀ s, Pstate2 s → Pstate1 s)
    (hpost : ∀ pc', post' pc' ⊢ post pc') (hstate' : ∀ pc' s, Pstate1' pc' s → Pstate2' pc' s)
    (h : ReachesEffHistInvRaw stepRel stepEffects onExit Pstate1 Pstate1' pc P' post') :
    ReachesEffHistInvRaw stepRel stepEffects onExit Pstate2 Pstate2' pc P post := by
  refine hpre.trans (h.trans ?_)
  refine BI.wand_intro ?_
  refine ((BI.sep_mono .rfl (BI.forall_intro fun pc' => BI.wand_intro ?_)).trans
    (BI.wand_elim .rfl)).trans (execAtEffHistInvRaw_mono_state hstate)
  exact ((BI.sep_mono (BI.forall_elim pc') (hpost pc')).trans (BI.wand_elim .rfl)).trans
    (execAtEffHistInvRaw_mono_state (hstate' pc'))

theorem mono_pre
    {stepRel : List X86.Effect → X86.State → X86.State → Prop}
    {stepEffects : X86.State → X86.State → List X86.Effect}
    {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {Pstate : X86.State → Prop} {Pstate' : BitVec 64 → X86.State → Prop}
    {pc : BitVec 64} {P P' : UPred X86WorldUR} {post : BitVec 64 → UPred X86WorldUR}
    (hpre : P ⊢ P') (h : ReachesEffHistInvRaw stepRel stepEffects onExit Pstate Pstate' pc P' post) :
    ReachesEffHistInvRaw stepRel stepEffects onExit Pstate Pstate' pc P post :=
  conseq hpre (fun _ h => h) (fun _ => .rfl) (fun _ _ h => h) h

theorem mono_post
    {stepRel : List X86.Effect → X86.State → X86.State → Prop}
    {stepEffects : X86.State → X86.State → List X86.Effect}
    {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {Pstate : X86.State → Prop} {Pstate' : BitVec 64 → X86.State → Prop}
    {pc : BitVec 64} {P : UPred X86WorldUR} {post post' : BitVec 64 → UPred X86WorldUR}
    (hpost : ∀ pc', post' pc' ⊢ post pc')
    (h : ReachesEffHistInvRaw stepRel stepEffects onExit Pstate Pstate' pc P post') :
    ReachesEffHistInvRaw stepRel stepEffects onExit Pstate Pstate' pc P post :=
  conseq .rfl (fun _ h => h) hpost (fun _ _ h => h) h

theorem trans
    {stepRel : List X86.Effect → X86.State → X86.State → Prop}
    {stepEffects : X86.State → X86.State → List X86.Effect}
    {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {Pstate : X86.State → Prop} {Pmid Pstate' : BitVec 64 → X86.State → Prop}
    {pc : BitVec 64} {P : UPred X86WorldUR} {mid post : BitVec 64 → UPred X86WorldUR}
    (h1 : ReachesEffHistInvRaw stepRel stepEffects onExit Pstate Pmid pc P mid)
    (h2 : ∀ pc1, ReachesEffHistInvRaw stepRel stepEffects onExit (Pmid pc1) Pstate' pc1 (mid pc1) post) :
    ReachesEffHistInvRaw stepRel stepEffects onExit Pstate Pstate' pc P post := by
  refine BI.wand_intro ?_
  refine (BI.sep_mono h1 (BI.forall_intro fun pc1 => BI.wand_intro ?_)).trans (BI.wand_elim .rfl)
  exact (BI.sep_mono .rfl (h2 pc1)).trans (BI.sep_symm.trans (BI.wand_elim .rfl))

theorem frame
    {stepRel : List X86.Effect → X86.State → X86.State → Prop}
    {stepEffects : X86.State → X86.State → List X86.Effect}
    {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {Pstate : X86.State → Prop} {Pstate' : BitVec 64 → X86.State → Prop}
    {pc : BitVec 64} {P : UPred X86WorldUR} {post : BitVec 64 → UPred X86WorldUR}
    (R : UPred X86WorldUR)
    (h : ReachesEffHistInvRaw stepRel stepEffects onExit Pstate Pstate' pc P post) :
    ReachesEffHistInvRaw stepRel stepEffects onExit Pstate Pstate' pc
      iprop(P ∗ R) (fun pc' => iprop(post pc' ∗ R)) := by
  refine BI.wand_intro ?_
  refine BI.sep_assoc.mp.trans ?_
  refine (BI.sep_mono h (BI.forall_intro fun pc' => BI.wand_intro ?_)).trans (BI.wand_elim .rfl)
  refine (BI.sep_mono (BI.sep_mono .rfl (BI.forall_elim pc')) .rfl).trans ?_
  refine (BI.sep_mono BI.sep_symm .rfl).trans ?_
  refine BI.sep_assoc.mp.trans ?_
  exact (BI.sep_mono .rfl BI.sep_symm).trans (BI.wand_elim .rfl)

theorem bupd_left
    {stepRel : List X86.Effect → X86.State → X86.State → Prop}
    {stepEffects : X86.State → X86.State → List X86.Effect}
    {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {Pstate : X86.State → Prop} {Pstate' : BitVec 64 → X86.State → Prop}
    {pc : BitVec 64} {P Q : UPred X86WorldUR} {post : BitVec 64 → UPred X86WorldUR}
    (hupd : P ⊢ |==> Q)
    (h : ReachesEffHistInvRaw stepRel stepEffects onExit Pstate Pstate' pc Q post) :
    ReachesEffHistInvRaw stepRel stepEffects onExit Pstate Pstate' pc P post := by
  refine BI.wand_intro ?_
  refine (BI.sep_mono (hupd.trans (BIUpdate.mono h)) .rfl).trans ?_
  refine BIUpdate.frame_right.trans ?_
  exact (BIUpdate.mono (BI.wand_elim .rfl)).trans bupd_execAtEffHistInvRaw

theorem bupd_post
    {stepRel : List X86.Effect → X86.State → X86.State → Prop}
    {stepEffects : X86.State → X86.State → List X86.Effect}
    {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {Pstate : X86.State → Prop} {Pstate' : BitVec 64 → X86.State → Prop}
    {pc : BitVec 64} {P : UPred X86WorldUR} {post : BitVec 64 → UPred X86WorldUR}
    (h : ReachesEffHistInvRaw stepRel stepEffects onExit Pstate Pstate' pc P
      (fun pc' => iprop(|==> post pc'))) :
    ReachesEffHistInvRaw stepRel stepEffects onExit Pstate Pstate' pc P post := by
  refine BI.BIBase.Entails.trans h (BI.wand_intro ?_)
  refine (BI.sep_mono .rfl (BI.forall_intro fun pc' => BI.wand_intro ?_)).trans (BI.wand_elim .rfl)
  refine (BI.sep_mono (BI.forall_elim pc') .rfl).trans ?_
  refine BI.sep_symm.trans ?_
  refine BIUpdate.frame_right.trans ?_
  exact (BIUpdate.mono (BI.sep_symm.trans (BI.wand_elim .rfl))).trans bupd_execAtEffHistInvRaw

theorem pure_left
    {stepRel : List X86.Effect → X86.State → X86.State → Prop}
    {stepEffects : X86.State → X86.State → List X86.Effect}
    {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {Pstate : X86.State → Prop} {Pstate' : BitVec 64 → X86.State → Prop}
    {pc : BitVec 64} {φ : Prop} {P : UPred X86WorldUR} {post : BitVec 64 → UPred X86WorldUR}
    (h : φ → ReachesEffHistInvRaw stepRel stepEffects onExit Pstate Pstate' pc P post) :
    ReachesEffHistInvRaw stepRel stepEffects onExit Pstate Pstate' pc iprop(⌜φ⌝ ∗ P) post :=
  pure_sep_elim_l h

theorem exists_left {α : Sort _}
    {stepRel : List X86.Effect → X86.State → X86.State → Prop}
    {stepEffects : X86.State → X86.State → List X86.Effect}
    {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {Pstate : X86.State → Prop} {Pstate' : BitVec 64 → X86.State → Prop}
    {pc : BitVec 64} {Φ : α → UPred X86WorldUR} {post : BitVec 64 → UPred X86WorldUR}
    (h : ∀ x, ReachesEffHistInvRaw stepRel stepEffects onExit Pstate Pstate' pc (Φ x) post) :
    ReachesEffHistInvRaw stepRel stepEffects onExit Pstate Pstate' pc iprop(∃ x, Φ x) post :=
  BI.exists_elim h

theorem false_left
    {stepRel : List X86.Effect → X86.State → X86.State → Prop}
    {stepEffects : X86.State → X86.State → List X86.Effect}
    {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {Pstate : X86.State → Prop} {Pstate' : BitVec 64 → X86.State → Prop}
    {pc : BitVec 64} {post : BitVec 64 → UPred X86WorldUR} :
    ReachesEffHistInvRaw stepRel stepEffects onExit Pstate Pstate' pc iprop(⌜False⌝) post :=
  BI.pure_elim' False.elim

end ReachesEffHistInvRaw

/-- Master history-indexed, state-invariant-coupled single-step rule over any history-dependent
    transition relation `stepRel` and effect projector `stepEffects`. Passes both the machine
    relation `X86WorldRel s fPre` and the orthogonal effect-channel relation `EffFragRelCore`
    (carrying the accumulated `eff0`) to `hstep`, handling both non-`SYSCALL` instructions and
    `SYSCALL` (`0F 05`) uniformly. -/
theorem step_exec_eff_hist_inv_raw
    {stepRel : List X86.Effect → X86.State → X86.State → Prop}
    {stepEffects : X86.State → X86.State → List X86.Effect}
    {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {Pstate : X86.State → Prop} {Pstate' : BitVec 64 → X86.State → Prop}
    {pc : BitVec 64} {fPre : X86MachineFrag}
    {Pdelta : List X86.Effect → Prop}
    {fEffPre fEffPost : EffFragCore X86.X86DivW}
    {post : BitVec 64 → UPred X86WorldUR}
    (hprog : ∀ (eff : List X86.Effect) (s : X86.State),
      s.status = .Running → Pstate s → ∃ s', stepRel eff s s')
    (hEffStep : EffFragStepCore Pdelta (fun _ => True) id fEffPre fEffPost)
    (hstep : ∀ (eff0 : List X86.Effect) (memCap : Option Nat) (synced : Bool) (s : X86.State),
      s.status = .Running → s.rip = pc → Pstate s →
      X86WorldRel s fPre →
      EffFragRelCore ⟨eff0, false, memCap, synced⟩ fEffPre →
      ∀ s', stepRel eff0 s s' →
        Pdelta (stepEffects s s') ∧
        ((∃ (out : AsmCore.Process.ProcessOutcome) (Pobs : List X86.Effect → Prop),
            SingleTerminatedOutcome s' out ∧
            EffExitObsRawCore fEffPost Pobs ∧
            (∀ effFinal, Pobs effFinal → onExit out effFinal)) ∨
         (s'.status = .Running ∧
            Pstate' s'.rip s' ∧
            ∃ fPost : X86MachineFrag,
              (∀ frame, X86WorldRel s (fPre • frame) → X86WorldRel s' (fPost • frame)) ∧
              (iprop(ownFrag fPost ∗ ownEffFrag fEffPost) ⊢ post s'.rip)))) :
    ReachesEffHistInvRaw stepRel stepEffects onExit Pstate Pstate' pc
      iprop(ownFrag fPre ∗ ownEffFrag fEffPre) post := by
  refine BI.wand_intro (BI.forall_intro fun box => BI.forall_intro fun horizon =>
    BI.forall_intro fun tr => BI.forall_intro fun eff => BI.forall_intro fun memCap =>
    BI.forall_intro fun synced => BI.forall_intro fun s => BI.wand_intro (BI.wand_intro ?_))
  have hrearr :
      iprop((((ownFrag fPre ∗ ownEffFrag fEffPre) ∗
          (∀ pc', post pc' -∗ ExecAtEffHistInvRaw stepRel stepEffects onExit (Pstate' pc') pc')) ∗
          ⌜s.status = .Running ∧ s.rip = pc ∧ Pstate s ∧ tr.getLast? = some s ∧
            (synced = true → eff = traceEffectsCore stepEffects tr)⌝) ∗
        (StateInterp s ∗ StopTraceEffInterp box.val tr true eff memCap horizon synced)) ⊢
      iprop(⌜s.status = .Running ∧ s.rip = pc ∧ Pstate s ∧ tr.getLast? = some s ∧
          (synced = true → eff = traceEffectsCore stepEffects tr)⌝ ∗
        (((StateInterp s ∗ ownFrag fPre) ∗
          (StopTraceEffInterp box.val tr true eff memCap horizon synced ∗ ownEffFrag fEffPre)) ∗
          (∀ pc', post pc' -∗ ExecAtEffHistInvRaw stepRel stepEffects onExit (Pstate' pc') pc'))) := by
    let A := ownFrag fPre
    let E := ownEffFrag fEffPre
    let K := iprop(∀ pc', post pc' -∗ ExecAtEffHistInvRaw stepRel stepEffects onExit (Pstate' pc') pc')
    let Φ := iprop(⌜s.status = .Running ∧ s.rip = pc ∧ Pstate s ∧ tr.getLast? = some s ∧
      (synced = true → eff = traceEffectsCore stepEffects tr)⌝ : UPred X86WorldUR)
    let SI := StateInterp s
    let TI := StopTraceEffInterp box.val tr true eff memCap horizon synced
    change iprop((((A ∗ E) ∗ K) ∗ Φ) ∗ (SI ∗ TI)) ⊢ iprop(Φ ∗ (((SI ∗ A) ∗ (TI ∗ E)) ∗ K))
    have h1 : iprop((((A ∗ E) ∗ K) ∗ Φ) ∗ (SI ∗ TI)) ⊢ iprop(Φ ∗ (((A ∗ E) ∗ K) ∗ (SI ∗ TI))) :=
      (BI.sep_mono BI.sep_symm .rfl).trans BI.sep_assoc.mp
    have h2 : iprop(((A ∗ E) ∗ K) ∗ (SI ∗ TI)) ⊢ iprop(((A ∗ E) ∗ (SI ∗ TI)) ∗ K) :=
      BI.sep_assoc.mp.trans ((BI.sep_mono .rfl BI.sep_symm).trans BI.sep_assoc.mpr)
    have h3 : iprop((A ∗ E) ∗ (SI ∗ TI)) ⊢ iprop((SI ∗ A) ∗ (TI ∗ E)) := by
      refine BI.sep_assoc.mp.trans ?_
      refine (BI.sep_mono .rfl (BI.sep_assoc.mpr.trans (BI.sep_mono BI.sep_symm .rfl))).trans ?_
      refine (BI.sep_mono .rfl BI.sep_assoc.mp).trans ?_
      refine BI.sep_assoc.mpr.trans ?_
      exact BI.sep_mono BI.sep_symm BI.sep_symm
    exact h1.trans (BI.sep_mono .rfl (h2.trans (BI.sep_mono h3 .rfl)))
  refine hrearr.trans (pure_sep_elim_l fun ⟨hrun, hrip, hpst, hlast, hsync⟩ => ?_)
  refine (BI.sep_mono (BI.sep_mono (assert_pure_l (own_state_frag_agree s fPre)) .rfl) .rfl).trans ?_
  refine (BI.sep_mono BI.sep_assoc.mp .rfl).trans (BI.sep_assoc.mp.trans (pure_sep_elim_l fun hrel => ?_))
  refine (BI.sep_mono (BI.sep_mono .rfl (assert_pure_l
    (own_eff_interp_frag_agree box.val tr eff memCap horizon synced fEffPre))) .rfl).trans ?_
  refine (BI.sep_mono (BI.sep_symm.trans BI.sep_assoc.mp) .rfl).trans
    (BI.sep_assoc.mp.trans (pure_sep_elim_l fun heffRel => ?_))
  refine (BI.sep_mono BI.sep_symm .rfl).trans ?_
  intro n x hx
  refine fun k xf hkn hvalid => ⟨x.val, hvalid, ?_⟩
  refine SafeRunTraceEffHistCore.step hrun (hprog eff s hrun hpst) fun s' hs' => ?_
  obtain ⟨hpd, hbranch⟩ := hstep eff memCap synced s hrun hrip hpst hrel heffRel s' hs'
  have hEffUpd := own_eff_interp_step_update hEffStep box.val tr s' eff (stepEffects s s')
    memCap horizon synced hpd
  rcases hbranch with ⟨out, Pobs, hterm, hobs, houtOk⟩ | ⟨hrun', hpst', fPost, hupdM, hpost⟩
  · have hexit_u :
        iprop(((StateInterp s ∗ ownFrag fPre) ∗
            (StopTraceEffInterp box.val tr true eff memCap horizon synced ∗ ownEffFrag fEffPre)) ∗
          (∀ pc', post pc' -∗ ExecAtEffHistInvRaw stepRel stepEffects onExit (Pstate' pc') pc')) ⊢
        |==> ⌜onExit out (eff ++ stepEffects s s')⌝ := by
      refine BI.sep_elim_left.trans (BI.sep_elim_right.trans (hEffUpd.trans (BIUpdate.mono ?_)))
      exact (own_eff_interp_frag_agree box.val (tr ++ [s']) (eff ++ stepEffects s s')
        memCap horizon synced fEffPost).trans
        (BI.pure_mono fun hrelE => houtOk _ (hobs.extract _ false memCap synced hrelE))
    have hok : onExit out (eff ++ stepEffects s s') :=
      (hexit_u.trans bupd_pure_elim) n x hx
    rcases hterm with ⟨code, hex, rfl⟩ | ⟨sig, hsig, rfl⟩
    · exact .exited hex hok
    · exact .signaled hsig hok
  · have hlast' : (tr ++ [s']).getLast? = some s' := by simp
    have hsync' : synced = true →
        eff ++ stepEffects s s' = traceEffectsCore stepEffects (tr ++ [s']) := by
      intro hs
      rw [AtomSep.traceEffectsCore_append_singleton stepEffects tr s s' hlast, hsync hs]
    have hstep_u :
        iprop(((StateInterp s ∗ ownFrag fPre) ∗
            (StopTraceEffInterp box.val tr true eff memCap horizon synced ∗ ownEffFrag fEffPre)) ∗
          (∀ pc', post pc' -∗ ExecAtEffHistInvRaw stepRel stepEffects onExit (Pstate' pc') pc')) ⊢
        |==> ⌜SafeRunTraceEffHistCore (fun st => st.status) (fun st => st.os)
          stepRel stepEffects onExit (addHorizonCore box.val horizon)
          (tr ++ [s']) (eff ++ stepEffects s s') s'⌝ := by
      refine (BI.sep_mono (BI.sep_mono (own_state_frag_update hupdM) hEffUpd) .rfl).trans ?_
      refine (BI.sep_mono
        (BIUpdate.frame_right.trans
          ((BIUpdate.mono (BI.sep_symm.trans (BIUpdate.frame_right.trans (BIUpdate.mono BI.sep_symm)))).trans
            BIUpdate.trans))
        .rfl).trans ?_
      refine BIUpdate.frame_right.trans ?_
      refine (BIUpdate.mono ?_).trans BIUpdate.trans
      have hre :
          iprop(((StateInterp s' ∗ ownFrag fPost) ∗
              (StopTraceEffInterp box.val (tr ++ [s']) true (eff ++ stepEffects s s')
                memCap horizon synced ∗ ownEffFrag fEffPost)) ∗
            (∀ pc', post pc' -∗ ExecAtEffHistInvRaw stepRel stepEffects onExit (Pstate' pc') pc')) ⊢
          iprop((StateInterp s' ∗
              StopTraceEffInterp box.val (tr ++ [s']) true (eff ++ stepEffects s s')
                memCap horizon synced) ∗
            ((ownFrag fPost ∗ ownEffFrag fEffPost) ∗
              (∀ pc', post pc' -∗ ExecAtEffHistInvRaw stepRel stepEffects onExit (Pstate' pc') pc'))) := by
        let SI' := StateInterp s'
        let FP := ownFrag fPost
        let TI' := StopTraceEffInterp box.val (tr ++ [s']) true (eff ++ stepEffects s s')
          memCap horizon synced
        let FE := ownEffFrag fEffPost
        let K := iprop(∀ pc', post pc' -∗ ExecAtEffHistInvRaw stepRel stepEffects onExit (Pstate' pc') pc')
        change iprop(((SI' ∗ FP) ∗ (TI' ∗ FE)) ∗ K) ⊢ iprop((SI' ∗ TI') ∗ ((FP ∗ FE) ∗ K))
        have hswap : iprop((SI' ∗ FP) ∗ (TI' ∗ FE)) ⊢ iprop((SI' ∗ TI') ∗ (FP ∗ FE)) := by
          refine BI.sep_assoc.mp.trans ?_
          refine (BI.sep_mono .rfl (BI.sep_assoc.mpr.trans (BI.sep_mono BI.sep_symm .rfl))).trans ?_
          refine (BI.sep_mono .rfl BI.sep_assoc.mp).trans ?_
          exact BI.sep_assoc.mpr
        exact (BI.sep_mono hswap .rfl).trans BI.sep_assoc.mp
      refine hre.trans ?_
      refine (BI.sep_mono .rfl ((BI.sep_mono hpost (BI.forall_elim s'.rip)).trans
        (BI.sep_symm.trans (BI.wand_elim .rfl)))).trans ?_
      refine BI.sep_symm.trans ?_
      unfold ExecAtEffHistInvRaw
      refine (BI.sep_mono (((((((BI.forall_elim box).trans (BI.forall_elim horizon)).trans
        (BI.forall_elim (tr ++ [s']))).trans
        (BI.forall_elim (eff ++ stepEffects s s'))).trans
        (BI.forall_elim memCap)).trans (BI.forall_elim synced)).trans (BI.forall_elim s')) .rfl).trans ?_
      refine (BI.sep_mono ((BI.sep_emp.mpr.trans (BI.sep_mono .rfl
        (BI.pure_intro ⟨hrun', rfl, hpst', hlast', hsync'⟩))).trans (BI.wand_elim .rfl)) .rfl).trans ?_
      exact BI.wand_elim .rfl
    exact (hstep_u.trans bupd_pure_elim) n x hx

private theorem pureMem_step_exec_of_fetch {s s' : X86.State} {pc : BitVec 64} {bs : List (BitVec 8)}
    {inst : Instr} (hrip : s.rip = pc) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length)) (hnsvc : inst ≠ .syscall)
    (hdet : inst.isNondetHw = false)
    (hcode : X86MachineRel s (fragCodeAt pc bs)) (hmstep : X86.Step X86.Program.pureMem s s') :
    (execInstPure inst bs.length s).Agrees s' := by
  have hfetch : X86.Program.pureMem.fetchMem s.mem s.rip = some (inst, bs.length) := by
    rw [hrip]; unfold CpuProgram.fetchMem; exact codeAt_fetch_of_rel hpos hle15 hdec hcode
  cases hmstep with
  | exec _ hfetch' _ _ hagree =>
    rw [hfetch] at hfetch'
    injection hfetch' with hp; injection hp with hi hl; subst hi; subst hl
    exact hagree
  | exec_nondet _ hfetch' hnondet _ =>
    rw [hfetch] at hfetch'
    injection hfetch' with hp; injection hp with hi _; subst hi
    rw [hdet] at hnondet; cases hnondet
  | exec_svc _ hfetch' _ =>
    rw [hfetch] at hfetch'
    injection hfetch' with hp; injection hp with hi _
    exact absurd hi hnsvc
  | halt_unmapped _ hnone _ => rw [hfetch] at hnone; cases hnone
  | extern _ hsome _ => cases hsome
  | extern_fault _ hsome _ => cases hsome

/-- History-indexed traced single-step rule for pure (non-memory, non-`SYSCALL`) instructions. -/
theorem step_pure_eff_hist_inv_raw
    {stepRel : List X86.Effect → X86.State → X86.State → Prop}
    {stepEffects : X86.State → X86.State → List X86.Effect}
    {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {Pstate : X86.State → Prop} {Pstate' : BitVec 64 → X86.State → Prop}
    {pc nextPc : BitVec 64} {bs : List (BitVec 8)} {inst : Instr}
    {rb rb' : X86Regs} {ug : BitVec 16} {uf : RFlagsMask}
    {Pdelta : List X86.Effect → Prop} {fEffPre fEffPost : EffFragCore X86.X86DivW}
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (hprog : ∀ (eff : List X86.Effect) (s : X86.State),
      s.status = .Running → Pstate s → ∃ s', stepRel eff s s')
    (hEffStep : EffFragStepCore Pdelta (fun _ => True) id fEffPre fEffPost)
    (href : ∀ (eff0 : List X86.Effect) (memCap : Option Nat) (synced : Bool) (s s' : X86.State),
      s.status = .Running → s.rip = pc → Pstate s →
      EffFragRelCore ⟨eff0, false, memCap, synced⟩ fEffPre →
      stepRel eff0 s s' →
      X86.Step X86.Program.pureMem s s' ∧
      (s'.status = .Running → s'.rip = nextPc →
        Pstate' nextPc s' ∧ Pdelta (stepEffects s s')))
    (heval : ∀ s : X86.State,
      s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
      let res := execInstPure inst bs.length s
      res.state.status = .Running ∧ res.state.rip = nextPc ∧ X86Regs.ofState res.state = rb' ∧
      res.state.mem = s.mem ∧ res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧
      res.state.os = s.os ∧ res.undefGpr = ug ∧ res.undefFlags = uf)
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl) :
    ReachesEffHistInvRaw stepRel stepEffects onExit Pstate Pstate' pc
      iprop((ownFrag (fragCodeAt pc bs) ∗ ownFrag (fragRegs rb)) ∗ ownEffFrag fEffPre)
      (fun pc' => iprop(⌜pc' = nextPc⌝ ∗
        (∃ rbFinal : X86Regs, ⌜X86Regs.agreeExcept ug uf rb' rbFinal⌝ ∗ ownFrag (fragRegs rbFinal)) ∗
        ownEffFrag fEffPost)) := by
  have hnsvc : inst ≠ .syscall :=
    not_syscall_of_running_pure
      (heval { regs := rb.regs, xmms := rb.xmms, vecHi := rb.vecHi, rip := pc, rflags := rb.rflags,
               mxcsr := rb.mxcsr, status := .Running, os := default } rfl rfl rfl).1
  have hnoLdmxcsr : isLdmxcsr inst = false :=
    not_ldmxcsr_of_running_empty rfl
      (heval { regs := rb.regs, xmms := rb.xmms, vecHi := rb.vecHi, rip := pc, rflags := rb.rflags,
               mxcsr := rb.mxcsr, status := .Running, os := default } rfl rfl rfl).1
  rw [← ownFrag_op]
  refine step_exec_eff_hist_inv_raw hprog hEffStep
    fun eff0 memCap synced s hrun hrip hpst hrel heffRel s' hs' => ?_
  have hcodeRel : X86MachineRel s (fragCodeAt pc bs) := x86MachineRel_mono_left hrel.2.2
  have hregsRel : X86Regs.ofState s = rb :=
    regs_eq_of_rel ⟨hrel.1, hrel.2.1, by rw [ORA.comm] at hrel; exact hrel.2.2⟩
  obtain ⟨hmstep, hmeta⟩ := href eff0 memCap synced s s' hrun hrip hpst heffRel hs'
  have hagree := pureMem_step_exec_of_fetch hrip hpos hle15 hdec hnsvc hdet hcodeRel hmstep
  obtain ⟨hst', hrip', hrb', hmem', hfs', hgs', hos', hug', huf'⟩ := heval s hrun hrip hregsRel
  have hhi32 : (execInstPure inst bs.length s).undefGprHi32 = 0#16 :=
    execInstPure_undefGprHi32_zero hnoHi32
  rcases hagree with ⟨hagGpr, hagXmm, hagVecHi, _hagKmasks, hagRip, hagFlg, hagMx, hagFs, hagGs, hagMem, hagSt, hagCpu, hagOs⟩
  have hrun' : s'.status = .Running := hagSt.trans hst'
  have hrip_s' : s'.rip = nextPc := hagRip.trans hrip'
  obtain ⟨hpst', hpd⟩ := hmeta hrun' hrip_s'
  have hAgreeRb : X86Regs.agreeExcept ug uf rb' (X86Regs.ofState s') :=
    ⟨RegFile.agreeExcept_of_agreeExceptMask_zero (by rw [← hhi32, ← hug', ← hrb']; exact hagGpr),
     by rw [← hrb']; exact hagXmm,
     by rw [← huf', ← hrb']; exact hagFlg, by rw [← hrb']; exact hagMx,
     by rw [← hrb']; exact hagVecHi⟩
  refine ⟨hpd, Or.inr ⟨hrun', hrip_s' ▸ hpst', fragRegs (X86Regs.ofState s'), ?_, ?_⟩⟩
  · intro frame hfr
    exact x86WorldRel_update_regs_only (hagMem.trans hmem') (hagFs.trans hfs')
      (hagGs.trans hgs') (hagOs.trans hos') rfl hfr (hagCpu.trans (execInstPure_cpu_eq inst bs.length s))
      (by rw [hagMx]; exact execInstPure_mxcsrCtrl_preserved inst bs.length s hnoLdmxcsr)
  · rw [hrip_s']
    exact pure_sep_intro_l rfl
      (BI.sep_mono
        ((pure_sep_intro_l hAgreeRb .rfl).trans
          (BI.exists_intro (Ψ := fun rbF => iprop(⌜X86Regs.agreeExcept ug uf rb' rbF⌝ ∗ ownFrag (fragRegs rbF)))
            (X86Regs.ofState s'))) .rfl)

/-- Deterministic history-indexed traced specialization (`ug = 0#16`, `uf = .none`). -/
theorem step_pure_det_eff_hist_inv_raw
    {stepRel : List X86.Effect → X86.State → X86.State → Prop}
    {stepEffects : X86.State → X86.State → List X86.Effect}
    {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {Pstate : X86.State → Prop} {Pstate' : BitVec 64 → X86.State → Prop}
    {pc nextPc : BitVec 64} {bs : List (BitVec 8)} {inst : Instr}
    {rb rb' : X86Regs} {Pdelta : List X86.Effect → Prop}
    {fEffPre fEffPost : EffFragCore X86.X86DivW}
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (hprog : ∀ (eff : List X86.Effect) (s : X86.State),
      s.status = .Running → Pstate s → ∃ s', stepRel eff s s')
    (hEffStep : EffFragStepCore Pdelta (fun _ => True) id fEffPre fEffPost)
    (href : ∀ (eff0 : List X86.Effect) (memCap : Option Nat) (synced : Bool) (s s' : X86.State),
      s.status = .Running → s.rip = pc → Pstate s →
      EffFragRelCore ⟨eff0, false, memCap, synced⟩ fEffPre →
      stepRel eff0 s s' →
      X86.Step X86.Program.pureMem s s' ∧
      (s'.status = .Running → s'.rip = nextPc →
        Pstate' nextPc s' ∧ Pdelta (stepEffects s s')))
    (heval : ∀ s : X86.State,
      s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
      let res := execInstPure inst bs.length s
      res.state.status = .Running ∧ res.state.rip = nextPc ∧ X86Regs.ofState res.state = rb' ∧
      res.state.mem = s.mem ∧ res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧
      res.state.os = s.os ∧ res.undefGpr = 0#16 ∧ res.undefFlags = RFlagsMask.none)
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl) :
    ReachesEffHistInvRaw stepRel stepEffects onExit Pstate Pstate' pc
      iprop((ownFrag (fragCodeAt pc bs) ∗ ownFrag (fragRegs rb)) ∗ ownEffFrag fEffPre)
      (fun pc' => iprop(⌜pc' = nextPc⌝ ∗ ownFrag (fragRegs rb') ∗ ownEffFrag fEffPost)) := by
  refine ReachesEffHistInvRaw.mono_post ?_
    (step_pure_eff_hist_inv_raw hpos hle15 hdec hprog hEffStep href heval hdet hnoHi32)
  intro pc'
  refine BI.sep_mono .rfl (BI.sep_mono (BI.exists_elim fun rbFinal => pure_sep_elim_l fun hag => ?_) .rfl)
  have heq : rbFinal = rb' := X86Regs.agreeExcept_zero_iff.mp hag
  subst heq; exact .rfl

/-- History-indexed traced single-step rule for memory-reading instructions (`mem` unchanged,
    reading from `fragPtsTo addr dq memBs`). -/
theorem step_mem_read_eff_hist_inv_raw
    {stepRel : List X86.Effect → X86.State → X86.State → Prop}
    {stepEffects : X86.State → X86.State → List X86.Effect}
    {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {Pstate : X86.State → Prop} {Pstate' : BitVec 64 → X86.State → Prop}
    {pc nextPc addr : BitVec 64} {bs : List (BitVec 8)} {inst : Instr}
    {rb rb' : X86Regs} {dq : DFrac} {memBs : List (BitVec 8)}
    {ug : BitVec 16} {uf : RFlagsMask}
    {Pdelta : List X86.Effect → Prop} {fEffPre fEffPost : EffFragCore X86.X86DivW}
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (hprog : ∀ (eff : List X86.Effect) (s : X86.State),
      s.status = .Running → Pstate s → ∃ s', stepRel eff s s')
    (hEffStep : EffFragStepCore Pdelta (fun _ => True) id fEffPre fEffPost)
    (href : ∀ (eff0 : List X86.Effect) (memCap : Option Nat) (synced : Bool) (s s' : X86.State),
      s.status = .Running → s.rip = pc → Pstate s →
      EffFragRelCore ⟨eff0, false, memCap, synced⟩ fEffPre →
      stepRel eff0 s s' →
      X86.Step X86.Program.pureMem s s' ∧
      (s'.status = .Running → s'.rip = nextPc →
        Pstate' nextPc s' ∧ Pdelta (stepEffects s s')))
    (heval : ∀ s : X86.State,
      s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
      s.mem.canRead addr memBs.length = true →
      (∀ (i : Nat) (hi : i < memBs.length), s.mem.read8 (addr + BitVec.ofNat 64 i) = memBs[i]'hi) →
      let res := execInstPure inst bs.length s
      res.state.status = .Running ∧ res.state.rip = nextPc ∧ X86Regs.ofState res.state = rb' ∧
      res.state.mem = s.mem ∧ res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧
      res.state.os = s.os ∧ res.undefGpr = ug ∧ res.undefFlags = uf)
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl)
    (hnoLdmxcsr : isLdmxcsr inst = false := by rfl) :
    ReachesEffHistInvRaw stepRel stepEffects onExit Pstate Pstate' pc
      iprop(((ownFrag (fragCodeAt pc bs) ∗ ownFrag (fragRegs rb)) ∗ ownFrag (fragPtsTo addr dq memBs)) ∗
        ownEffFrag fEffPre)
      (fun pc' => iprop(⌜pc' = nextPc⌝ ∗
        ((∃ rbFinal : X86Regs, ⌜X86Regs.agreeExcept ug uf rb' rbFinal⌝ ∗ ownFrag (fragRegs rbFinal)) ∗
          ownFrag (fragPtsTo addr dq memBs)) ∗
        ownEffFrag fEffPost)) := by
  have hpreEq :
      iprop(((ownFrag (fragCodeAt pc bs) ∗ ownFrag (fragRegs rb)) ∗ ownFrag (fragPtsTo addr dq memBs)) ∗
          ownEffFrag fEffPre) =
        iprop(ownFrag (fragCodeAt pc bs • (fragRegs rb • fragPtsTo addr dq memBs)) ∗
          ownEffFrag fEffPre) := by
    congr 1; rw [ownFrag_op, ownFrag_op, BI.sep_assoc.to_eq]
  rw [hpreEq]
  refine ReachesEffHistInvRaw.mono_pre
    (assert_pure_l (BI.sep_elim_left.trans (own_frag_valid _))) ?_
  refine ReachesEffHistInvRaw.pure_left fun ⟨s0, _, _, hrel0⟩ => ?_
  have hnsvc : inst ≠ .syscall := by
    intro his; subst his
    have hrf0 : X86MachineRel s0 (fragRegs rb • fragPtsTo addr dq memBs) :=
      x86MachineRel_mono_left (by rw [ORA.comm] at hrel0; exact hrel0)
    have hmem0 : X86MachineRel s0 (fragPtsTo addr dq memBs) :=
      x86MachineRel_mono_left (by rw [ORA.comm] at hrf0; exact hrf0)
    obtain ⟨_, hcr0, hpt0⟩ := ptsTo_bytes_of_rel hmem0
    have hst := (heval { s0 with rip := pc, status := .Running } rfl rfl
      (x86MachineRel_mono_left hrf0).1 hcr0 (fun i hi => (hpt0 i hi).2.1)).1
    cases hst
  refine step_exec_eff_hist_inv_raw hprog hEffStep
    fun eff0 memCap synced s hrun hrip hpst hrel heffRel s' hs' => ?_
  have hcodeRel : X86MachineRel s (fragCodeAt pc bs) := x86MachineRel_mono_left hrel.2.2
  have hrf : X86MachineRel s (fragRegs rb • fragPtsTo addr dq memBs) :=
    x86MachineRel_mono_left (by rw [ORA.comm] at hrel; exact hrel.2.2)
  have hmemRel : X86MachineRel s (fragPtsTo addr dq memBs) :=
    x86MachineRel_mono_left (by rw [ORA.comm] at hrf; exact hrf)
  obtain ⟨_, hcr, hpt⟩ := ptsTo_bytes_of_rel hmemRel
  obtain ⟨hmstep, hmeta⟩ := href eff0 memCap synced s s' hrun hrip hpst heffRel hs'
  have hagree := pureMem_step_exec_of_fetch hrip hpos hle15 hdec hnsvc hdet hcodeRel hmstep
  obtain ⟨hst', hrip', hrb', hmem', hfs', hgs', hos', hug', huf'⟩ :=
    heval s hrun hrip (x86MachineRel_mono_left hrf).1 hcr (fun i hi => (hpt i hi).2.1)
  have hhi32 : (execInstPure inst bs.length s).undefGprHi32 = 0#16 :=
    execInstPure_undefGprHi32_zero hnoHi32
  rcases hagree with ⟨hagGpr, hagXmm, hagVecHi, _hagKmasks, hagRip, hagFlg, hagMx, hagFs, hagGs, hagMem, hagSt, hagCpu, hagOs⟩
  have hrun' : s'.status = .Running := hagSt.trans hst'
  have hrip_s' : s'.rip = nextPc := hagRip.trans hrip'
  obtain ⟨hpst', hpd⟩ := hmeta hrun' hrip_s'
  have hAgreeRb : X86Regs.agreeExcept ug uf rb' (X86Regs.ofState s') :=
    ⟨RegFile.agreeExcept_of_agreeExceptMask_zero (by rw [← hhi32, ← hug', ← hrb']; exact hagGpr),
     by rw [← hrb']; exact hagXmm,
     by rw [← huf', ← hrb']; exact hagFlg, by rw [← hrb']; exact hagMx,
     by rw [← hrb']; exact hagVecHi⟩
  refine ⟨hpd, Or.inr ⟨hrun', hrip_s' ▸ hpst',
    fragRegs (X86Regs.ofState s') • fragPtsTo addr dq memBs, ?_, ?_⟩⟩
  · intro frame hfr
    have hfr' : X86WorldRel s ((fragCodeAt pc bs • fragRegs rb) • (fragPtsTo addr dq memBs • frame)) :=
      ⟨hfr.1, hfr.2.1, (by simp only [ORA.assoc] :
        (fragCodeAt pc bs • (fragRegs rb • fragPtsTo addr dq memBs)) • frame =
        (fragCodeAt pc bs • fragRegs rb) • (fragPtsTo addr dq memBs • frame)) ▸ hfr.2.2⟩
    have hupd := x86WorldRel_update_regs_only (hagMem.trans hmem') (hagFs.trans hfs')
      (hagGs.trans hgs') (hagOs.trans hos') rfl hfr' (hagCpu.trans (execInstPure_cpu_eq inst bs.length s))
      (by rw [hagMx]; exact execInstPure_mxcsrCtrl_preserved inst bs.length s hnoLdmxcsr)
    exact ⟨hupd.1, hupd.2.1, (by simp only [ORA.assoc] :
      fragRegs (X86Regs.ofState s') • (fragPtsTo addr dq memBs • frame) =
      (fragRegs (X86Regs.ofState s') • fragPtsTo addr dq memBs) • frame) ▸ hupd.2.2⟩
  · rw [hrip_s', ownFrag_op]
    exact pure_sep_intro_l rfl
      (BI.sep_mono
        (BI.sep_mono
          ((pure_sep_intro_l hAgreeRb .rfl).trans
            (BI.exists_intro (Ψ := fun rbF => iprop(⌜X86Regs.agreeExcept ug uf rb' rbF⌝ ∗ ownFrag (fragRegs rbF)))
              (X86Regs.ofState s'))) .rfl) .rfl)

/-- History-indexed traced single-step rule for memory-writing instructions overwriting
    `fragPtsTo addr (.own 1) bsOld` with `bsNew` (`bsNew.length = bsOld.length`). -/
theorem step_mem_write_ptsTo_eff_hist_inv_raw
    {stepRel : List X86.Effect → X86.State → X86.State → Prop}
    {stepEffects : X86.State → X86.State → List X86.Effect}
    {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {Pstate : X86.State → Prop} {Pstate' : BitVec 64 → X86.State → Prop}
    {pc nextPc addr : BitVec 64} {bs : List (BitVec 8)} {inst : Instr}
    {rb rb' : X86Regs} {bsOld bsNew : List (BitVec 8)}
    {ug : BitVec 16} {uf : RFlagsMask}
    {Pdelta : List X86.Effect → Prop} {fEffPre fEffPost : EffFragCore X86.X86DivW}
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (hlenEq : bsNew.length = bsOld.length)
    (hprog : ∀ (eff : List X86.Effect) (s : X86.State),
      s.status = .Running → Pstate s → ∃ s', stepRel eff s s')
    (hEffStep : EffFragStepCore Pdelta (fun _ => True) id fEffPre fEffPost)
    (href : ∀ (eff0 : List X86.Effect) (memCap : Option Nat) (synced : Bool) (s s' : X86.State),
      s.status = .Running → s.rip = pc → Pstate s →
      EffFragRelCore ⟨eff0, false, memCap, synced⟩ fEffPre →
      stepRel eff0 s s' →
      X86.Step X86.Program.pureMem s s' ∧
      (s'.status = .Running → s'.rip = nextPc →
        Pstate' nextPc s' ∧ Pdelta (stepEffects s s')))
    (heval : ∀ s : X86.State,
      s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
      s.mem.canWrite addr bsNew.length = true →
      s.mem.canRead addr bsOld.length = true →
      (∀ (i : Nat) (hi : i < bsOld.length), s.mem.read8 (addr + BitVec.ofNat 64 i) = bsOld[i]'hi) →
      let res := execInstPure inst bs.length s
      res.state.status = .Running ∧ res.state.rip = nextPc ∧ X86Regs.ofState res.state = rb' ∧
      (∀ a, res.state.mem.perm a = s.mem.perm a) ∧ (∀ a, res.state.mem.isAnon a = s.mem.isAnon a) ∧
      (∀ (i : Nat) (hi : i < bsNew.length),
        res.state.mem.isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
        res.state.mem.read8 (addr + BitVec.ofNat 64 i) = bsNew[i]'hi) ∧
      (∀ a, ¬ (a - addr).toNat < bsNew.length → res.state.mem.cells a = s.mem.cells a) ∧
      res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧
      res.state.os = s.os ∧ res.undefGpr = ug ∧ res.undefFlags = uf)
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl)
    (hnoLdmxcsr : isLdmxcsr inst = false := by rfl) :
    ReachesEffHistInvRaw stepRel stepEffects onExit Pstate Pstate' pc
      iprop(((ownFrag (fragCodeAt pc bs) ∗ ownFrag (fragRegs rb)) ∗
          ownFrag (fragPtsTo addr (.own 1) bsOld)) ∗ ownEffFrag fEffPre)
      (fun pc' => iprop(⌜pc' = nextPc⌝ ∗
        ((∃ rbFinal : X86Regs, ⌜X86Regs.agreeExcept ug uf rb' rbFinal⌝ ∗ ownFrag (fragRegs rbFinal)) ∗
          ownFrag (fragPtsTo addr (.own 1) bsNew)) ∗
        ownEffFrag fEffPost)) := by
  have hpreEq :
      iprop(((ownFrag (fragCodeAt pc bs) ∗ ownFrag (fragRegs rb)) ∗
            ownFrag (fragPtsTo addr (.own 1) bsOld)) ∗ ownEffFrag fEffPre) =
        iprop(ownFrag (fragCodeAt pc bs • (fragRegs rb • fragPtsTo addr (.own 1) bsOld)) ∗
          ownEffFrag fEffPre) := by
    congr 1; rw [ownFrag_op, ownFrag_op, BI.sep_assoc.to_eq]
  rw [hpreEq]
  refine ReachesEffHistInvRaw.mono_pre
    (assert_pure_l (BI.sep_elim_left.trans (own_frag_valid _))) ?_
  refine ReachesEffHistInvRaw.pure_left fun ⟨s0, _, _, hrel0⟩ => ?_
  have hnsvc : inst ≠ .syscall := by
    intro his; subst his
    have hrf0 : X86MachineRel s0 (fragRegs rb • fragPtsTo addr (.own 1) bsOld) :=
      x86MachineRel_mono_left (by rw [ORA.comm] at hrel0; exact hrel0)
    have hmem0 : X86MachineRel s0 (fragPtsTo addr (.own 1) bsOld) :=
      x86MachineRel_mono_left (by rw [ORA.comm] at hrf0; exact hrf0)
    obtain ⟨_, hcr0, hpt0⟩ := ptsTo_bytes_of_rel hmem0
    obtain ⟨_, hcw0⟩ := AtomSep.linuxMemRel_ptsTo_canWrite_full hmem0.2.2.2.2.2
    have hst := (heval { s0 with rip := pc, status := .Running } rfl rfl
      (x86MachineRel_mono_left hrf0).1 (hlenEq.symm ▸ hcw0) hcr0 (fun i hi => (hpt0 i hi).2.1)).1
    cases hst
  refine step_exec_eff_hist_inv_raw hprog hEffStep
    fun eff0 memCap synced s hrun hrip hpst hrel heffRel s' hs' => ?_
  have hcodeRel : X86MachineRel s (fragCodeAt pc bs) := x86MachineRel_mono_left hrel.2.2
  have hrf : X86MachineRel s (fragRegs rb • fragPtsTo addr (.own 1) bsOld) :=
    x86MachineRel_mono_left (by rw [ORA.comm] at hrel; exact hrel.2.2)
  have hmemRel : X86MachineRel s (fragPtsTo addr (.own 1) bsOld) :=
    x86MachineRel_mono_left (by rw [ORA.comm] at hrf; exact hrf)
  obtain ⟨hlenNew, hpermRw, hexcl⟩ := memOld_ptsTo_ok hlenEq hmemRel
  obtain ⟨_, hcr, hpt⟩ := ptsTo_bytes_of_rel hmemRel
  obtain ⟨_, hcwOld⟩ := AtomSep.linuxMemRel_ptsTo_canWrite_full hmemRel.2.2.2.2.2
  obtain ⟨hmstep, hmeta⟩ := href eff0 memCap synced s s' hrun hrip hpst heffRel hs'
  have hagree := pureMem_step_exec_of_fetch hrip hpos hle15 hdec hnsvc hdet hcodeRel hmstep
  obtain ⟨hst', hrip', hrb', hperm', hanon', hwin, hwout, hfs', hgs', hos', hug', huf'⟩ :=
    heval s hrun hrip (x86MachineRel_mono_left hrf).1 (hlenEq.symm ▸ hcwOld) hcr
      (fun i hi => (hpt i hi).2.1)
  have hhi32 : (execInstPure inst bs.length s).undefGprHi32 = 0#16 :=
    execInstPure_undefGprHi32_zero hnoHi32
  rcases hagree with ⟨hagGpr, hagXmm, hagVecHi, _hagKmasks, hagRip, hagFlg, hagMx, hagFs, hagGs, hagMem, hagSt, hagCpu, hagOs⟩
  have hrun' : s'.status = .Running := hagSt.trans hst'
  have hrip_s' : s'.rip = nextPc := hagRip.trans hrip'
  obtain ⟨hpst', hpd⟩ := hmeta hrun' hrip_s'
  have hAgreeRb : X86Regs.agreeExcept ug uf rb' (X86Regs.ofState s') :=
    ⟨RegFile.agreeExcept_of_agreeExceptMask_zero (by rw [← hhi32, ← hug', ← hrb']; exact hagGpr),
     by rw [← hrb']; exact hagXmm,
     by rw [← huf', ← hrb']; exact hagFlg, by rw [← hrb']; exact hagMx,
     by rw [← hrb']; exact hagVecHi⟩
  refine ⟨hpd, Or.inr ⟨hrun', hrip_s' ▸ hpst',
    fragRegs (X86Regs.ofState s') • fragPtsTo addr (.own 1) bsNew, ?_, ?_⟩⟩
  · intro frame hfr
    have hfr' : X86WorldRel s (((fragCodeAt pc bs • fragRegs rb) • fragPtsTo addr (.own 1) bsOld) • frame) :=
      ⟨hfr.1, hfr.2.1, (by simp only [ORA.assoc] :
        (fragCodeAt pc bs • (fragRegs rb • fragPtsTo addr (.own 1) bsOld)) • frame =
        ((fragCodeAt pc bs • fragRegs rb) • fragPtsTo addr (.own 1) bsOld) • frame) ▸ hfr.2.2⟩
    exact x86WorldRel_update_regs_and_mem rfl (fun _ => rfl) rfl hlenNew hexcl hpermRw
      (fun a => by rw [hagMem]; exact hperm' a) (fun a => by rw [hagMem]; exact hanon' a)
      (fun i hi => by rw [hagMem]; exact hwin i hi) (fun a hout => by rw [hagMem]; exact hwout a hout)
      (hagFs.trans hfs') (hagGs.trans hgs') (hagOs.trans hos') hfr'
      (hagCpu.trans (execInstPure_cpu_eq inst bs.length s))
      (by rw [hagMx]; exact execInstPure_mxcsrCtrl_preserved inst bs.length s hnoLdmxcsr)
  · rw [hrip_s', ownFrag_op]
    exact pure_sep_intro_l rfl
      (BI.sep_mono
        (BI.sep_mono
          ((pure_sep_intro_l hAgreeRb .rfl).trans
            (BI.exists_intro (Ψ := fun rbF => iprop(⌜X86Regs.agreeExcept ug uf rb' rbF⌝ ∗ ownFrag (fragRegs rbF)))
              (X86Regs.ofState s'))) .rfl) .rfl)

/-- History-indexed traced single-step rule for memory-writing instructions initializing
    `fragPtsToUninit addr bsNew.length` with `bsNew`. -/
theorem step_mem_write_uninit_eff_hist_inv_raw
    {stepRel : List X86.Effect → X86.State → X86.State → Prop}
    {stepEffects : X86.State → X86.State → List X86.Effect}
    {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {Pstate : X86.State → Prop} {Pstate' : BitVec 64 → X86.State → Prop}
    {pc nextPc addr : BitVec 64} {bs : List (BitVec 8)} {inst : Instr}
    {rb rb' : X86Regs} {bsNew : List (BitVec 8)}
    {ug : BitVec 16} {uf : RFlagsMask}
    {Pdelta : List X86.Effect → Prop} {fEffPre fEffPost : EffFragCore X86.X86DivW}
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (hprog : ∀ (eff : List X86.Effect) (s : X86.State),
      s.status = .Running → Pstate s → ∃ s', stepRel eff s s')
    (hEffStep : EffFragStepCore Pdelta (fun _ => True) id fEffPre fEffPost)
    (href : ∀ (eff0 : List X86.Effect) (memCap : Option Nat) (synced : Bool) (s s' : X86.State),
      s.status = .Running → s.rip = pc → Pstate s →
      EffFragRelCore ⟨eff0, false, memCap, synced⟩ fEffPre →
      stepRel eff0 s s' →
      X86.Step X86.Program.pureMem s s' ∧
      (s'.status = .Running → s'.rip = nextPc →
        Pstate' nextPc s' ∧ Pdelta (stepEffects s s')))
    (heval : ∀ s : X86.State,
      s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
      s.mem.canWrite addr bsNew.length = true →
      let res := execInstPure inst bs.length s
      res.state.status = .Running ∧ res.state.rip = nextPc ∧ X86Regs.ofState res.state = rb' ∧
      (∀ a, res.state.mem.perm a = s.mem.perm a) ∧ (∀ a, res.state.mem.isAnon a = s.mem.isAnon a) ∧
      (∀ (i : Nat) (hi : i < bsNew.length),
        res.state.mem.isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
        res.state.mem.read8 (addr + BitVec.ofNat 64 i) = bsNew[i]'hi) ∧
      (∀ a, ¬ (a - addr).toNat < bsNew.length → res.state.mem.cells a = s.mem.cells a) ∧
      res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧
      res.state.os = s.os ∧ res.undefGpr = ug ∧ res.undefFlags = uf)
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl)
    (hnoLdmxcsr : isLdmxcsr inst = false := by rfl) :
    ReachesEffHistInvRaw stepRel stepEffects onExit Pstate Pstate' pc
      iprop(((ownFrag (fragCodeAt pc bs) ∗ ownFrag (fragRegs rb)) ∗
          ownFrag (fragPtsToUninit addr bsNew.length)) ∗ ownEffFrag fEffPre)
      (fun pc' => iprop(⌜pc' = nextPc⌝ ∗
        ((∃ rbFinal : X86Regs, ⌜X86Regs.agreeExcept ug uf rb' rbFinal⌝ ∗ ownFrag (fragRegs rbFinal)) ∗
          ownFrag (fragPtsTo addr (.own 1) bsNew)) ∗
        ownEffFrag fEffPost)) := by
  have hpreEq :
      iprop(((ownFrag (fragCodeAt pc bs) ∗ ownFrag (fragRegs rb)) ∗
            ownFrag (fragPtsToUninit addr bsNew.length)) ∗ ownEffFrag fEffPre) =
        iprop(ownFrag (fragCodeAt pc bs • (fragRegs rb • fragPtsToUninit addr bsNew.length)) ∗
          ownEffFrag fEffPre) := by
    congr 1; rw [ownFrag_op, ownFrag_op, BI.sep_assoc.to_eq]
  rw [hpreEq]
  refine ReachesEffHistInvRaw.mono_pre
    (assert_pure_l (BI.sep_elim_left.trans (own_frag_valid _))) ?_
  refine ReachesEffHistInvRaw.pure_left fun ⟨s0, _, _, hrel0⟩ => ?_
  have hnsvc : inst ≠ .syscall := by
    intro his; subst his
    have hrf0 : X86MachineRel s0 (fragRegs rb • fragPtsToUninit addr bsNew.length) :=
      x86MachineRel_mono_left (by rw [ORA.comm] at hrel0; exact hrel0)
    have hmem0 : X86MachineRel s0 (fragPtsToUninit addr bsNew.length) :=
      x86MachineRel_mono_left (by rw [ORA.comm] at hrf0; exact hrf0)
    have hst := (heval { s0 with rip := pc, status := .Running } rfl rfl
      (x86MachineRel_mono_left hrf0).1 (AtomSep.linuxMemRel_ptsToUninit_canWrite hmem0.2.2.2.2.2).2).1
    cases hst
  refine step_exec_eff_hist_inv_raw hprog hEffStep
    fun eff0 memCap synced s hrun hrip hpst hrel heffRel s' hs' => ?_
  have hcodeRel : X86MachineRel s (fragCodeAt pc bs) := x86MachineRel_mono_left hrel.2.2
  have hrf : X86MachineRel s (fragRegs rb • fragPtsToUninit addr bsNew.length) :=
    x86MachineRel_mono_left (by rw [ORA.comm] at hrel; exact hrel.2.2)
  have hmemRel : X86MachineRel s (fragPtsToUninit addr bsNew.length) :=
    x86MachineRel_mono_left (by rw [ORA.comm] at hrf; exact hrf)
  obtain ⟨hlenNew, hpermRw, hexcl⟩ := memOld_uninit_ok hmemRel
  obtain ⟨hmstep, hmeta⟩ := href eff0 memCap synced s s' hrun hrip hpst heffRel hs'
  have hagree := pureMem_step_exec_of_fetch hrip hpos hle15 hdec hnsvc hdet hcodeRel hmstep
  obtain ⟨hst', hrip', hrb', hperm', hanon', hwin, hwout, hfs', hgs', hos', hug', huf'⟩ :=
    heval s hrun hrip (x86MachineRel_mono_left hrf).1
      (AtomSep.linuxMemRel_ptsToUninit_canWrite hmemRel.2.2.2.2.2).2
  have hhi32 : (execInstPure inst bs.length s).undefGprHi32 = 0#16 :=
    execInstPure_undefGprHi32_zero hnoHi32
  rcases hagree with ⟨hagGpr, hagXmm, hagVecHi, _hagKmasks, hagRip, hagFlg, hagMx, hagFs, hagGs, hagMem, hagSt, hagCpu, hagOs⟩
  have hrun' : s'.status = .Running := hagSt.trans hst'
  have hrip_s' : s'.rip = nextPc := hagRip.trans hrip'
  obtain ⟨hpst', hpd⟩ := hmeta hrun' hrip_s'
  have hAgreeRb : X86Regs.agreeExcept ug uf rb' (X86Regs.ofState s') :=
    ⟨RegFile.agreeExcept_of_agreeExceptMask_zero (by rw [← hhi32, ← hug', ← hrb']; exact hagGpr),
     by rw [← hrb']; exact hagXmm,
     by rw [← huf', ← hrb']; exact hagFlg, by rw [← hrb']; exact hagMx,
     by rw [← hrb']; exact hagVecHi⟩
  refine ⟨hpd, Or.inr ⟨hrun', hrip_s' ▸ hpst',
    fragRegs (X86Regs.ofState s') • fragPtsTo addr (.own 1) bsNew, ?_, ?_⟩⟩
  · intro frame hfr
    have hfr' : X86WorldRel s (((fragCodeAt pc bs • fragRegs rb) • fragPtsToUninit addr bsNew.length) • frame) :=
      ⟨hfr.1, hfr.2.1, (by simp only [ORA.assoc] :
        (fragCodeAt pc bs • (fragRegs rb • fragPtsToUninit addr bsNew.length)) • frame =
        ((fragCodeAt pc bs • fragRegs rb) • fragPtsToUninit addr bsNew.length) • frame) ▸ hfr.2.2⟩
    exact x86WorldRel_update_regs_and_mem rfl (fun _ => rfl) rfl hlenNew hexcl hpermRw
      (fun a => by rw [hagMem]; exact hperm' a) (fun a => by rw [hagMem]; exact hanon' a)
      (fun i hi => by rw [hagMem]; exact hwin i hi) (fun a hout => by rw [hagMem]; exact hwout a hout)
      (hagFs.trans hfs') (hagGs.trans hgs') (hagOs.trans hos') hfr'
      (hagCpu.trans (execInstPure_cpu_eq inst bs.length s))
      (by rw [hagMx]; exact execInstPure_mxcsrCtrl_preserved inst bs.length s hnoLdmxcsr)
  · rw [hrip_s', ownFrag_op]
    exact pure_sep_intro_l rfl
      (BI.sep_mono
        (BI.sep_mono
          ((pure_sep_intro_l hAgreeRb .rfl).trans
            (BI.exists_intro (Ψ := fun rbF => iprop(⌜X86Regs.agreeExcept ug uf rb' rbF⌝ ∗ ownFrag (fragRegs rbF)))
              (X86Regs.ofState s'))) .rfl) .rfl)

/-- Convert a history-indexed stop-predicate `SafeRunTraceEffHistCore` derivation (`onExit = False`,
    `horizon = none`) into any history-indexed reachability predicate `SRT` (such as
    `SpecsX86.ModelStepReaches`). -/
theorem safeRunTraceEffHist_stop_to_reaches
    {stepRel : List X86.Effect → X86.State → X86.State → Prop}
    {stepEffects : X86.State → X86.State → List X86.Effect}
    {onStop : StopPredCore X86.State}
    {SRT : (X86.State → List X86.Effect → Prop) → X86.State → List X86.Effect → Prop}
    {Q : X86.State → List X86.Effect → Prop}
    {s0 : X86.State}
    (hHere : ∀ {done sf eff}, done sf eff → SRT done sf eff)
    (hStep : ∀ {done s eff}, s.status = .Running →
      (∃ s', stepRel eff s s') →
      (∀ s', stepRel eff s s' → SRT done s' (eff ++ stepEffects s s')) →
      SRT done s eff)
    (hQ : ∀ tr sf, sf.status = .Running → onStop tr sf →
      Q sf (traceEffectsCore stepEffects tr))
    (h : SafeRunTraceEffHistCore (fun st => st.status) (fun st => st.os)
      stepRel stepEffects (fun _ _ => False) (addHorizonCore onStop none)
      [s0] [] s0) :
    SRT Q s0 [] :=
  SafeRunTraceEffHistCore.to_reaches (SRT := SRT Q)
    (fun hrun _ _ hsync hstop => by
      rcases hstop with hst | ⟨_, hnone, _⟩
      · rw [hsync]; exact hHere (hQ _ _ hrun hst)
      · cases hnone)
    (fun hrun hprog hnext => hStep hrun hprog hnext)
    h rfl rfl

end X86.Model
