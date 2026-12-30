/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic.Core
public import ProofLib.Arm64.IPM.Arm64
public import ProofLib.Arm64.Effects.Theory
public import ProofLib.Core.Effects.HoareCore
public import ProofLib.Arm64.BV.EvalPure
public import ProofLib.Arm64.BV.MemEval

/-!
# Traced Weakest Preconditions, Mode Bundles, ISA Steppers, & Loop Combinators (`ProofLib.Effects.Hoare`)

- **Layer / Role**: Untrusted verification infrastructure (`ProofLib:Effects`, `Role::Proof`).
- **Purpose**: Ergonomic separation-logic layer over `ExecAtEff` / `ReachesEff` and orthogonal
  effect channels:
  1. First-class weakest precondition `WpAtEff` (`reachesEff_iff_wpAtEff`, `ElimBupd` integration
     with `ProofLib.IPM`), plus single-destination `ReachesEffAt`.
  2. Persistent mode bundles (`ctModeCtx`, `ctUnboundedCtx`, `memOnlyCtx`, `syscOnlyCtx`) so proofs
     pay zero framing churn for unused channels.
  3. Full-ISA pure, `UDIV`/`SDIV`, `MSR DIT`, `MRS TPIDR_EL0`, scalar/pair/literal/SIMD load &
     store (`evalMemReadEff?`/`evalMemWriteEff?`), and Linux syscall steppers across CT,
     memory-bound, and syscall-equivalence modes.
  4. Compositional existential CT and additive memory-credit loop combinators (`ct_nat_loop`,
     `mem_nat_loop`, `ct_mem_nat_loop`).
-/

set_option autoImplicit false

public section

namespace AtomSep.Effects

open Arm64 Arm64.Process AtomSep AtomSep.IPM

/-! ## 1. Weakest Precondition `WpAtEff`, IPM Integration, & `ReachesEffAt` -/

/-- Canonical AArch64 `EffHoareArch` instance over `AtomSep.SepProp` and `Arm64.Effect`. -/
@[expose, reducible] def arm64EffHoareArch : EffHoareArch SepProp Effect where
  logic := instIpmLogicAtomSep
  ExecAtEff := ExecAtEff
  ReachesEff := ReachesEff
  execAtEff_bupd := ExecAtEff.bupd
  reachesEff_iff_execAtEff := ReachesEff.iff_execAtEff
  effectsOwn := effectsOwn
  effectsIgnored := effectsIgnored
  ctTraceOwn := ctTraceOwn
  ctTraceIgnored := ctTraceIgnored
  syscallTraceOwn := syscallTraceOwn
  syscallTraceIgnored := syscallTraceIgnored
  ditOwn := ditOwn
  memBoundCap := memBoundCap
  memCredits := memCredits
  memCreditsUnbounded := memCreditsUnbounded
  memSpent := memSpent
  effectsIgnored_pers := by infer_instance
  ctTraceIgnored_pers := by infer_instance
  syscallTraceIgnored_pers := by infer_instance
  memCreditsUnbounded_pers := by infer_instance
  effectsOwn_discard := effectsOwn_discard
  ctTraceOwn_discard := ctTraceOwn_discard
  syscallTraceOwn_discard := syscallTraceOwn_discard
  memCredits_zero := memCredits_zero
  memCredits_add := memCredits_add
  memSpent_zero := memSpent_zero
  memSpent_add := memSpent_add

/-- First-class weakest precondition for traced execution (`ExecAtEff`):
    `WpAtEff onExit pc Q := (∀ₛ pc', Q pc' -∗ ExecAtEff onExit pc') -∗ ExecAtEff onExit pc`. -/
@[expose] def WpAtEff (onExit : ProcessOutcome → List Effect → Prop) (pc : BitVec 64)
    (Q : BitVec 64 → SepProp) : SepProp :=
  (∀ₛ pc', Q pc' -∗ ExecAtEff onExit pc') -∗ ExecAtEff onExit pc

theorem reachesEff_iff_wpAtEff {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64}
    {P : SepProp} {Q : BitVec 64 → SepProp} :
    ReachesEff onExit pc P Q ↔ (P ⊢ WpAtEff onExit pc Q) :=
  reachesEffG_iff_wpAtEffG (A := arm64EffHoareArch)

theorem wpAtEff_of_reachesEff {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64}
    {P : SepProp} {Q : BitVec 64 → SepProp} (h : ReachesEff onExit pc P Q) :
    P ⊢ WpAtEff onExit pc Q :=
  wpAtEffG_of_reachesEffG (A := arm64EffHoareArch) h

theorem reachesEff_of_wpAtEff {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64}
    {P : SepProp} {Q : BitVec 64 → SepProp} (h : P ⊢ WpAtEff onExit pc Q) :
    ReachesEff onExit pc P Q :=
  reachesEffG_of_wpAtEffG (A := arm64EffHoareArch) h

instance instElimBupdExecAtEff (onExit : ProcessOutcome → List Effect → Prop) (pc : BitVec 64) :
    ElimBupd (ExecAtEff onExit pc) :=
  instElimBupdExecAtEffG arm64EffHoareArch onExit pc

instance instElimBupdWpAtEff (onExit : ProcessOutcome → List Effect → Prop) (pc : BitVec 64)
    (Q : BitVec 64 → SepProp) : ElimBupd (WpAtEff onExit pc Q) :=
  instElimBupdWpAtEffG arm64EffHoareArch onExit pc Q

theorem wpAtEff_mono {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64}
    {Q1 Q2 : BitVec 64 → SepProp} (h : ∀ pc', Q1 pc' ⊢ Q2 pc') :
    WpAtEff onExit pc Q1 ⊢ WpAtEff onExit pc Q2 :=
  wpAtEffG_mono (A := arm64EffHoareArch) h

theorem wpAtEff_frame {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64}
    {Q : BitVec 64 → SepProp} (R : SepProp) :
    (WpAtEff onExit pc Q ∗ R) ⊢ WpAtEff onExit pc (fun pc' => Q pc' ∗ R) :=
  wpAtEffG_frame (A := arm64EffHoareArch) R

theorem wpAtEff_bind {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64}
    {mid Q : BitVec 64 → SepProp} :
    (WpAtEff onExit pc mid ∗ (∀ₛ pc', mid pc' -∗ WpAtEff onExit pc' Q)) ⊢
      WpAtEff onExit pc Q :=
  wpAtEffG_bind (A := arm64EffHoareArch)

/-- Materialize `ptsToUninit addr len` into `ptsTo addr .full bs` (for some `bs` of length `len`)
    on demand under `WpAtEff`. -/
theorem WpAtEff.materialize_uninit {onExit : ProcessOutcome → List Effect → Prop}
    {pc : BitVec 64} {P : SepProp} {Q : BitVec 64 → SepProp}
    (addr : BitVec 64) (len : Nat)
    (h : ∀ bs : List (BitVec 8), bs.length = len → (ptsTo addr .full bs ∗ P) ⊢ WpAtEff onExit pc Q) :
    (ptsToUninit addr len ∗ P) ⊢ WpAtEff onExit pc Q := by
  unfold WpAtEff
  refine sepImp_intro ?_
  rw [sepConj_assoc]
  refine ExecAtEff.materialize_uninit addr len fun bs hbs => ?_
  rw [← sepConj_assoc]
  exact sepImp_elim (h bs hbs)

/-- Pure-memory-observed weakest precondition at `pc` (generalizes `WpAtEff` with a pure
    precondition `Pmem : Memory → Prop` on `s.mem`). -/
@[expose] def WpAtEffMem (onExit : ProcessOutcome → List Effect → Prop) (pc : BitVec 64)
    (Pmem : Memory → Prop) (Q : BitVec 64 → SepProp) : SepProp :=
  (∀ₛ pc', Q pc' -∗ ExecAtEff onExit pc') -∗ ExecAtEffMem onExit pc Pmem

namespace WpAtEffMem

theorem to_wpAtEff {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64}
    {Q : BitVec 64 → SepProp} :
    WpAtEffMem onExit pc (fun _ => True) Q ⊢ WpAtEff onExit pc Q :=
  sepImp_mono Entails.rfl ExecAtEffMem.to_execAtEff

theorem bupd {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64}
    {Pmem : Memory → Prop} {Q : BitVec 64 → SepProp} :
    (|==> WpAtEffMem onExit pc Pmem Q) ⊢ WpAtEffMem onExit pc Pmem Q := by
  unfold WpAtEffMem
  refine sepImp_intro ?_
  exact Entails.trans (bupd_frame_r _ _) (Entails.trans (bupd_mono (sepImp_mp _ _)) ExecAtEffMem.bupd)

theorem materialize_uninit {onExit : ProcessOutcome → List Effect → Prop}
    {pc : BitVec 64} {Pmem : Memory → Prop} {P : SepProp} {Q : BitVec 64 → SepProp}
    (addr : BitVec 64) (len : Nat)
    (h : ∀ bs : List (BitVec 8), bs.length = len →
      (ptsTo addr .full bs ∗ P) ⊢ WpAtEffMem onExit pc Pmem Q) :
    (ptsToUninit addr len ∗ P) ⊢ WpAtEffMem onExit pc Pmem Q := by
  unfold WpAtEffMem
  refine sepImp_intro ?_
  rw [sepConj_assoc]
  refine ExecAtEffMem.materialize_uninit addr len fun bs hbs => ?_
  rw [← sepConj_assoc]
  exact sepImp_elim (h bs hbs)

theorem observe_ptsTo {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64}
    {Pmem : Memory → Prop} {ea : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {Q : BitVec 64 → SepProp} :
    (ptsTo ea dq bs ∗
      (ptsTo ea dq bs -∗ WpAtEffMem onExit pc (fun m => Pmem m ∧ ExecAtEffMem.MemReadOk m ea bs) Q)) ⊢
      WpAtEffMem onExit pc Pmem Q := by
  unfold WpAtEffMem
  refine sepImp_intro ?_
  refine Entails.trans (by sep_perm :
    ((ptsTo ea dq bs ∗
      (ptsTo ea dq bs -∗
        ((∀ₛ pc', Q pc' -∗ ExecAtEff onExit pc') -∗
          ExecAtEffMem onExit pc (fun m => Pmem m ∧ ExecAtEffMem.MemReadOk m ea bs)))) ∗
      (∀ₛ pc', Q pc' -∗ ExecAtEff onExit pc')) ⊢
    (ptsTo ea dq bs ∗
      ((ptsTo ea dq bs -∗
        ((∀ₛ pc', Q pc' -∗ ExecAtEff onExit pc') -∗
          ExecAtEffMem onExit pc (fun m => Pmem m ∧ ExecAtEffMem.MemReadOk m ea bs))) ∗
      (∀ₛ pc', Q pc' -∗ ExecAtEff onExit pc')))) ?_
  refine Entails.trans (sepConj_mono_right _ ?_) ExecAtEffMem.observe_ptsTo
  refine sepImp_intro ?_
  refine Entails.trans (by sep_perm :
    (((ptsTo ea dq bs -∗
        ((∀ₛ pc', Q pc' -∗ ExecAtEff onExit pc') -∗
          ExecAtEffMem onExit pc (fun m => Pmem m ∧ ExecAtEffMem.MemReadOk m ea bs))) ∗
      (∀ₛ pc', Q pc' -∗ ExecAtEff onExit pc')) ∗ ptsTo ea dq bs) ⊢
    (((ptsTo ea dq bs -∗
        ((∀ₛ pc', Q pc' -∗ ExecAtEff onExit pc') -∗
          ExecAtEffMem onExit pc (fun m => Pmem m ∧ ExecAtEffMem.MemReadOk m ea bs))) ∗ ptsTo ea dq bs) ∗
      (∀ₛ pc', Q pc' -∗ ExecAtEff onExit pc'))) ?_
  exact Entails.trans (sepConj_mono_left _ (sepImp_mp _ _)) (sepImp_mp _ _)

theorem step_read_only_va {onExit : ProcessOutcome → List Effect → Prop}
    {pc nextPc : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {Pdelta : List Effect → Prop} {Pdit : Bool → Prop} {Pmem : Memory → Prop}
    {Rpre Rpost : SepProp}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heff : EffStep Pdelta Pdit id Rpre Rpost)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      Pdit s.dit → Pmem s.mem → UserVaMappedMem s.mem → s.fpcr = 0#32 →
      let s' := execInstPure inst s
      s'.status = .Running ∧ s'.pc = nextPc ∧ MachineRegs.ofState s' = rb' ∧
      Pdelta (.pc pc :: instEffects s s' inst) ∧
      s'.mem = s.mem ∧ s'.tpidrEl0 = s.tpidrEl0 ∧ s'.brkStart = s.brkStart ∧
      s'.brk = s.brk ∧ s'.physMemAvail = s.physMemAvail ∧ s'.fs = s.fs ∧
      s'.trace = s.trace ∧ s'.sigActions = s.sigActions ∧ s'.sigAltStack = s.sigAltStack ∧
      s'.sigMask = s.sigMask ∧ s'.sigPending = s.sigPending ∧ s'.exclFails = s.exclFails ∧
      s'.dit = s.dit)
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h)
    (h_not_msr_fpcr : ∀ rt, inst ≠ .sysReg false 0x5a20#15 rt := by intro rt h; cases h)
    (hdet : isDetPureInst inst = true := by rfl)
    (hnm : isMovprfxInst inst = false := by rfl)
    (hnot_ldxr : isExclLoadInst inst = false := by rfl) :
    (codeAt pc (leBytes32 word) ∗ Rpre ∗ regsOwn rb) ⊢
      WpAtEffMem onExit pc Pmem (fun pc' => ⌜pc' = nextPc⌝ ∗ (Rpost ∗ regsOwn rb')) := by
  unfold WpAtEffMem
  refine sepImp_intro ?_
  refine Entails.trans (by sep_perm :
    ((codeAt pc (leBytes32 word) ∗ Rpre ∗ regsOwn rb) ∗
      (∀ₛ pc', (⌜pc' = nextPc⌝ ∗ (Rpost ∗ regsOwn rb')) -∗ ExecAtEff onExit pc')) ⊢
    (codeAt pc (leBytes32 word) ∗ Rpre ∗ regsOwn rb ∗
      (∀ₛ pc', (⌜pc' = nextPc⌝ ∗ (Rpost ∗ regsOwn rb')) -∗ ExecAtEff onExit pc'))) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    (ExecAtEffMem.step_read_only_va halign hdec heff heval h_not_svc h_not_msr_fpcr hdet hnm hnot_ldxr)
  refine sepImp_intro ?_
  refine Entails.trans (sepConj_mono_left _ (sepForall_elim _ nextPc)) ?_
  refine Entails.trans (sepConj_mono_right _ (pure_sepConj_intro_left (rfl : nextPc = nextPc) Entails.rfl)) ?_
  exact sepImp_mp _ _

theorem step_read_only {onExit : ProcessOutcome → List Effect → Prop}
    {pc nextPc : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {Pdelta : List Effect → Prop} {Pdit : Bool → Prop} {Pmem : Memory → Prop}
    {Rpre Rpost : SepProp}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heff : EffStep Pdelta Pdit id Rpre Rpost)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      Pdit s.dit → Pmem s.mem →
      let s' := execInstPure inst s
      s'.status = .Running ∧ s'.pc = nextPc ∧ MachineRegs.ofState s' = rb' ∧
      Pdelta (.pc pc :: instEffects s s' inst) ∧
      s'.mem = s.mem ∧ s'.tpidrEl0 = s.tpidrEl0 ∧ s'.brkStart = s.brkStart ∧
      s'.brk = s.brk ∧ s'.physMemAvail = s.physMemAvail ∧ s'.fs = s.fs ∧
      s'.trace = s.trace ∧ s'.sigActions = s.sigActions ∧ s'.sigAltStack = s.sigAltStack ∧
      s'.sigMask = s.sigMask ∧ s'.sigPending = s.sigPending ∧ s'.exclFails = s.exclFails ∧
      s'.dit = s.dit)
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h)
    (h_not_msr_fpcr : ∀ rt, inst ≠ .sysReg false 0x5a20#15 rt := by intro rt h; cases h)
    (hdet : isDetPureInst inst = true := by rfl)
    (hnm : isMovprfxInst inst = false := by rfl)
    (hnot_ldxr : isExclLoadInst inst = false := by rfl) :
    (codeAt pc (leBytes32 word) ∗ Rpre ∗ regsOwn rb) ⊢
      WpAtEffMem onExit pc Pmem (fun pc' => ⌜pc' = nextPc⌝ ∗ (Rpost ∗ regsOwn rb')) :=
  step_read_only_va halign hdec heff
    (fun s hr hp hrb hd hpm _ _ => heval s hr hp hrb hd hpm) h_not_svc h_not_msr_fpcr hdet hnm hnot_ldxr

theorem frame_l {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64}
    {Pmem : Memory → Prop} {R : SepProp} {Q : BitVec 64 → SepProp} :
    (R ∗ WpAtEffMem onExit pc Pmem Q) ⊢ WpAtEffMem onExit pc Pmem (fun pc' => R ∗ Q pc') := by
  unfold WpAtEffMem
  refine sepImp_intro ?_
  refine Entails.trans (by sep_perm :
    ((R ∗ ((∀ₛ pc', Q pc' -∗ ExecAtEff onExit pc') -∗ ExecAtEffMem onExit pc Pmem)) ∗
      (∀ₛ pc', (R ∗ Q pc') -∗ ExecAtEff onExit pc')) ⊢
    (((∀ₛ pc', Q pc' -∗ ExecAtEff onExit pc') -∗ ExecAtEffMem onExit pc Pmem) ∗
      (R ∗ ∀ₛ pc', (R ∗ Q pc') -∗ ExecAtEff onExit pc'))) ?_
  refine Entails.trans (sepConj_mono_right _ ?_) (sepImp_mp _ _)
  refine sepForall_intro fun pc' => sepImp_intro ?_
  refine Entails.trans (by sep_perm :
    ((R ∗ ∀ₛ pc'', (R ∗ Q pc'') -∗ ExecAtEff onExit pc'') ∗ Q pc') ⊢
    ((∀ₛ pc'', (R ∗ Q pc'') -∗ ExecAtEff onExit pc'') ∗ (R ∗ Q pc'))) ?_
  exact Entails.trans (sepConj_mono_left _ (sepForall_elim _ pc')) (sepImp_mp _ _)

theorem mono {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64}
    {Pmem : Memory → Prop} {Q₁ Q₂ : BitVec 64 → SepProp}
    (hQ : ∀ pc', Q₁ pc' ⊢ Q₂ pc') :
    WpAtEffMem onExit pc Pmem Q₁ ⊢ WpAtEffMem onExit pc Pmem Q₂ := by
  unfold WpAtEffMem
  refine sepImp_mono ?_ Entails.rfl
  exact sepForall_intro fun pc' => Entails.trans (sepForall_elim _ pc') (sepImp_mono (hQ pc') Entails.rfl)

end WpAtEffMem

theorem wpAtEff_to_exec {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64}
    {P : SepProp} {Q : BitVec 64 → SepProp}
    (hwp : P ⊢ WpAtEff onExit pc Q) (hcont : ∀ pc', Q pc' ⊢ ExecAtEff onExit pc') :
    P ⊢ ExecAtEff onExit pc :=
  wpAtEffG_to_exec (A := arm64EffHoareArch) hwp hcont

/-- Single-destination shorthand for `ReachesEff`. -/
@[expose] def ReachesEffAt (onExit : ProcessOutcome → List Effect → Prop)
    (pc : BitVec 64) (P : SepProp) (nextPc : BitVec 64) (Q : SepProp) : Prop :=
  ReachesEff onExit pc P (fun pc' => ⌜pc' = nextPc⌝ ∗ Q)

namespace ReachesEffAt

theorem refl {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64} {P : SepProp} :
    ReachesEffAt onExit pc P pc P :=
  ReachesEffAtG.refl (A := arm64EffHoareArch)

theorem conseq {onExit : ProcessOutcome → List Effect → Prop} {pc nextPc : BitVec 64}
    {P P' Q Q' : SepProp} (hpre : P' ⊢ P) (h : ReachesEffAt onExit pc P nextPc Q)
    (hpost : Q ⊢ Q') : ReachesEffAt onExit pc P' nextPc Q' :=
  ReachesEffAtG.conseq (A := arm64EffHoareArch) hpre h hpost

theorem frame {onExit : ProcessOutcome → List Effect → Prop} {pc nextPc : BitVec 64}
    {P Q : SepProp} (R : SepProp) (h : ReachesEffAt onExit pc P nextPc Q) :
    ReachesEffAt onExit pc (P ∗ R) nextPc (Q ∗ R) :=
  ReachesEffAtG.frame (A := arm64EffHoareArch) R h

theorem bind {onExit : ProcessOutcome → List Effect → Prop} {pc pc1 pc2 : BitVec 64}
    {P Q R : SepProp}
    (h1 : ReachesEffAt onExit pc P pc1 Q) (h2 : ReachesEffAt onExit pc1 Q pc2 R) :
    ReachesEffAt onExit pc P pc2 R :=
  ReachesEffAtG.bind (A := arm64EffHoareArch) h1 h2

theorem to_exec {onExit : ProcessOutcome → List Effect → Prop} {pc nextPc : BitVec 64}
    {P Q : SepProp} (h : ReachesEffAt onExit pc P nextPc Q)
    (hcont : Q ⊢ ExecAtEff onExit nextPc) : P ⊢ ExecAtEff onExit pc :=
  ReachesEffAtG.to_exec (A := arm64EffHoareArch) h hcont

theorem bupd_left {onExit : ProcessOutcome → List Effect → Prop} {pc nextPc : BitVec 64}
    {P P' Q : SepProp} (hupd : P ⊢ |==> P') (h : ReachesEffAt onExit pc P' nextPc Q) :
    ReachesEffAt onExit pc P nextPc Q :=
  ReachesEffAtG.bupd_left (A := arm64EffHoareArch) hupd h

theorem pure_left {onExit : ProcessOutcome → List Effect → Prop} {pc nextPc : BitVec 64}
    {φ : Prop} {P Q : SepProp} (h : φ → ReachesEffAt onExit pc P nextPc Q) :
    ReachesEffAt onExit pc (⌜φ⌝ ∗ P) nextPc Q :=
  ReachesEffAtG.pure_left (A := arm64EffHoareArch) h

theorem exists_left {α : Sort _} {onExit : ProcessOutcome → List Effect → Prop}
    {pc nextPc : BitVec 64} {Φ : α → SepProp} {Q : SepProp}
    (h : ∀ x, ReachesEffAt onExit pc (Φ x) nextPc Q) :
    ReachesEffAt onExit pc (∃ₛ x, Φ x) nextPc Q :=
  ReachesEffAtG.exists_left_poly (A := arm64EffHoareArch) sepExists
    sepExists_sepConj_left (fun h => sepExists_elim h) h

end ReachesEffAt

/-! ## 2. Persistent Mode Context Bundles -/

/-- Persistent context for constant-time + memory-access-bounded proofs
    (raw trace and syscall trace discarded; `ctTraceOwn` and `memCredits`/`memSpent` active). -/
@[expose] def ctModeCtx : SepProp :=
  effectsIgnored ∗ syscallTraceIgnored

instance sepPersistent_ctModeCtx : SepPersistent ctModeCtx :=
  ctModeCtxG_pers arm64EffHoareArch

/-- Persistent context for constant-time-only proofs (unbounded memory access). -/
@[expose] def ctUnboundedCtx : SepProp :=
  effectsIgnored ∗ syscallTraceIgnored ∗ memCreditsUnbounded

instance sepPersistent_ctUnboundedCtx : SepPersistent ctUnboundedCtx :=
  ctUnboundedCtxG_pers arm64EffHoareArch

/-- Persistent context for memory-access-bound-only proofs (raw, CT, and syscall channels discarded;
    no `ditOwn` needed). -/
@[expose] def memOnlyCtx : SepProp :=
  effectsIgnored ∗ ctTraceIgnored ∗ syscallTraceIgnored

instance sepPersistent_memOnlyCtx : SepPersistent memOnlyCtx :=
  memOnlyCtxG_pers arm64EffHoareArch

/-- Persistent context for syscall-equivalence proofs (raw and CT channels discarded, memory
    credits unbounded; `syscallTraceOwn` frames automatically across non-syscall instructions). -/
@[expose] def syscOnlyCtx : SepProp :=
  effectsIgnored ∗ ctTraceIgnored ∗ memCreditsUnbounded

instance sepPersistent_syscOnlyCtx : SepPersistent syscOnlyCtx :=
  syscOnlyCtxG_pers arm64EffHoareArch

/-- Enter `ctModeCtx` from the initial adequacy bundle (discarding `effectsOwn []` and
    `syscallTraceOwn []`). -/
theorem enter_ctModeCtx {B : Nat} :
    (effectsOwn [] ∗ ctTraceOwn [] ∗ syscallTraceOwn [] ∗
      ditOwn .full false ∗ memBoundCap B ∗ memCredits B) ⊢
    |==> (ctModeCtx ∗ ctTraceOwn [] ∗ ditOwn .full false ∗ memBoundCap B ∗ memCredits B) :=
  enter_ctModeCtxG arm64EffHoareArch

/-- Enter `ctUnboundedCtx` from the initial unbounded adequacy bundle. -/
theorem enter_ctUnboundedCtx :
    (effectsOwn [] ∗ ctTraceOwn [] ∗ syscallTraceOwn [] ∗
      ditOwn .full false ∗ memCreditsUnbounded) ⊢
    |==> (ctUnboundedCtx ∗ ctTraceOwn [] ∗ ditOwn .full false) :=
  enter_ctUnboundedCtxG arm64EffHoareArch

/-- Enter `memOnlyCtx` from the initial budgeted adequacy bundle (discarding `effectsOwn []`,
    `ctTraceOwn []`, `syscallTraceOwn []`, and dropping `ditOwn`). -/
theorem enter_memOnlyCtx {B : Nat} :
    (effectsOwn [] ∗ ctTraceOwn [] ∗ syscallTraceOwn [] ∗
      ditOwn .full false ∗ memBoundCap B ∗ memCredits B) ⊢
    |==> (memOnlyCtx ∗ memBoundCap B ∗ memCredits B) :=
  enter_memOnlyCtxG arm64EffHoareArch

/-- Enter `syscOnlyCtx` from the initial unbounded adequacy bundle (discarding `effectsOwn []`
    and `ctTraceOwn []`, dropping `ditOwn`, and keeping `syscallTraceOwn []`). -/
theorem enter_syscOnlyCtx :
    (effectsOwn [] ∗ ctTraceOwn [] ∗ syscallTraceOwn [] ∗
      ditOwn .full false ∗ memCreditsUnbounded) ⊢
    |==> (syscOnlyCtx ∗ syscallTraceOwn []) :=
  enter_syscOnlyCtxG arm64EffHoareArch

/-! ## 3. Pure, `UDIV`/`SDIV`, `MSR DIT`, & `MRS TPIDR_EL0` Steppers -/

private theorem writeReg_dit (s : State) (w : RegWidth) (r : Reg) (v : BitVec 64) :
    (s.writeReg w r v).dit = s.dit := by
  cases w <;> simp [CpuState.writeReg, CpuState.writeReg64]

/-- Fast decidable predicate for core integer ALU, branch, call, return, and division instructions
    whose `execInstPure` preserves `PSTATE.DIT`. -/
@[expose] def isPureAluBranch (inst : Instr) : Bool :=
  match inst with
  | .adr .. | .addSubImm .. | .logicalImm .. | .moveWide .. | .bitfield .. | .extr ..
  | .b .. | .bl .. | .bCond .. | .cbz .. | .tbz .. | .br .. | .blr .. | .ret ..
  | .nop | .hint .. | .barrier ..
  | .logicalShift .. | .addSubShift .. | .addSubExt .. | .addSubCarry ..
  | .condCompareReg .. | .condCompareImm .. | .condSelect .. | .dataProc1 ..
  | .dataProc2 .. | .dataProc3 .. | .crc32 .. => true
  | _ => false

theorem execInstPure_dit_of_isPureAluBranch {inst : Instr} (h : isPureAluBranch inst = true)
    (s : State) : (execInstPure inst s).dit = s.dit := by
  cases inst with
  | adr _ _ _ => rfl
  | addSubImm w op rd rn imm12 shift12 =>
    change (execAddSubImm w op rd rn imm12 shift12 s).dit = s.dit
    dsimp only [execAddSubImm]; split <;> simp [CpuState.advancePC, CpuState.setPState, writeReg_dit]
  | logicalImm w op rd rn mask =>
    change (execLogicalImm w op rd rn mask s).dit = s.dit
    dsimp only [execLogicalImm]; split <;> simp [CpuState.advancePC, CpuState.setPState, writeReg_dit]
  | moveWide w op rd imm16 hw =>
    change (execMoveWide w op rd imm16 hw s).dit = s.dit
    dsimp only [execMoveWide]; simp [CpuState.advancePC, writeReg_dit]
  | bitfield w op rd rn immr imms =>
    change (execBitfield w op rd rn immr imms s).dit = s.dit
    dsimp only [execBitfield]; simp [CpuState.advancePC, writeReg_dit]
  | extr w rd rn rm lsb =>
    cases w <;> rfl
  | b _ => rfl
  | bl _ => rfl
  | br _ => rfl
  | blr _ => rfl
  | ret _ => rfl
  | nop => rfl
  | hint imm =>
    change (if isPureNopHint imm then s.advancePC else s.setStatus (.Exception "unsupported HINT")).dit = s.dit
    split <;> rfl
  | barrier crm op2 =>
    change (if op2 == 2#3 then s.clearExclMon.advancePC
      else if op2 == 4#3 && (crm == 0xb#4 || crm == 0x3#4 || crm == 0xf#4) then s.dsbIcache.advancePC
      else if op2 == 6#3 then s.isbIcache.advancePC else s.advancePC).dit = s.dit
    split <;> first | rfl | (split <;> first | rfl | (split <;> rfl))
  | bCond cond off =>
    change (if ConditionHolds cond s.pstate then s.setPC (s.pc + off) else s.advancePC).dit = s.dit
    split <;> rfl
  | cbz w isNonZero rt off =>
    change (if (if isNonZero then (s.readReg w rt == 0#64) != true else s.readReg w rt == 0#64) then
      s.setPC (s.pc + off) else s.advancePC).dit = s.dit
    split <;> split <;> rfl
  | tbz _ isNonZero rt bitPos off =>
    change (if ((s.readReg64 rt).getLsbD bitPos == isNonZero) then
      s.setPC (s.pc + off) else s.advancePC).dit = s.dit
    split <;> rfl
  | logicalShift w op rd rn rm sh amt =>
    change (execLogicalShift w op rd rn rm sh amt s).dit = s.dit
    dsimp only [execLogicalShift]; split <;> simp [CpuState.advancePC, CpuState.setPState, writeReg_dit]
  | addSubShift w op rd rn rm sh amt =>
    change (execAddSubShift w op rd rn rm sh amt s).dit = s.dit
    dsimp only [execAddSubShift]; split <;> simp [CpuState.advancePC, CpuState.setPState, writeReg_dit]
  | addSubExt w op rd rn rm ext amt =>
    change (execAddSubExt w op rd rn rm ext amt s).dit = s.dit
    dsimp only [execAddSubExt]; split <;> simp [CpuState.advancePC, CpuState.setPState, writeReg_dit]
  | addSubCarry w op rd rn rm =>
    change (execAddSubCarry w op rd rn rm s).dit = s.dit
    dsimp only [execAddSubCarry]; split <;> simp [CpuState.advancePC, CpuState.setPState, writeReg_dit]
  | condCompareReg w isSub rn rm nzcv cond =>
    change (execCondCompare w isSub false rn 0#64 rm nzcv cond s).dit = s.dit
    dsimp only [execCondCompare]; split <;> first | (split <;> rfl) | rfl
  | condCompareImm w isSub rn imm5 nzcv cond =>
    change (execCondCompare w isSub true rn (imm5.zeroExtend 64) .xzr nzcv cond s).dit = s.dit
    dsimp only [execCondCompare]; split <;> first | (split <;> rfl) | rfl
  | condSelect w op rd rn rm cond =>
    change (execCondSelect w op rd rn rm cond s).dit = s.dit
    dsimp only [execCondSelect]; simp [CpuState.advancePC, writeReg_dit]
  | dataProc1 w op rd rn =>
    change (execDataProc1 w op rd rn s).dit = s.dit
    dsimp only [execDataProc1]; simp [CpuState.advancePC, writeReg_dit]
  | dataProc2 w op rd rn rm =>
    change (execDataProc2 w op rd rn rm s).dit = s.dit
    dsimp only [execDataProc2]; simp [CpuState.advancePC, writeReg_dit]
  | dataProc3 w op rd rn rm ra =>
    change (execDataProc3 w op rd rn rm ra s).dit = s.dit
    dsimp only [execDataProc3]; simp [CpuState.advancePC, writeReg_dit]
  | crc32 _ _ _ _ _ =>
    dsimp only [execInstPure]; split <;> rfl
  | _ => cases h

private theorem evalPure_to_state_eq {pc nextPc : BitVec 64} {inst : Instr} {rb rb' : MachineRegs}
    {s : State} (hrun : s.status = .Running) (hpc : s.pc = pc) (hfpcr : s.fpcr = 0#32)
    (hrb : MachineRegs.ofState s = rb)
    (heval : evalPureInstr? pc inst rb = some (nextPc, rb'))
    (hdit_eq : (execInstPure inst s).dit = s.dit)
    (hcpu : instrSupportedBy .baseline inst = true := by rfl) :
    let s' := execInstPure inst s
    s'.status = .Running ∧ s'.pc = nextPc ∧ MachineRegs.ofState s' = rb' ∧
    s'.mem = s.mem ∧ s'.tpidrEl0 = s.tpidrEl0 ∧ s'.brkStart = s.brkStart ∧ s'.brk = s.brk ∧
    s'.physMemAvail = s.physMemAvail ∧ s'.fs = s.fs ∧ s'.trace = s.trace ∧
    s'.sigActions = s.sigActions ∧ s'.sigAltStack = s.sigAltStack ∧ s'.sigMask = s.sigMask ∧
    s'.sigPending = s.sigPending ∧ s'.exclFails = s.exclFails ∧ s'.dit = s.dit ∧
    s'.fpcr = s.fpcr := by
  have hs := evalPureInstr?_sound (s := s) hpc hfpcr (hrb ▸ heval)
    (instrSupportedBy_of_baseline hcpu s.cpu)
  rw [hdit_eq] at hs
  dsimp only
  rw [hs]
  exact ⟨hrun, rfl, MachineRegs.ofState_applyToState _ _,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem evalPure_to_state_eq_cpu {pc nextPc : BitVec 64} {inst : Instr} {rb rb' : MachineRegs}
    {s : State} (hrun : s.status = .Running) (hpc : s.pc = pc) (hfpcr : s.fpcr = 0#32)
    (hrb : MachineRegs.ofState s = rb)
    (heval : evalPureInstr? pc inst rb = some (nextPc, rb'))
    (hdit_eq : (execInstPure inst s).dit = s.dit)
    (hcpu : instrSupportedBy s.cpu inst = true) :
    let s' := execInstPure inst s
    s'.status = .Running ∧ s'.pc = nextPc ∧ MachineRegs.ofState s' = rb' ∧
    s'.mem = s.mem ∧ s'.tpidrEl0 = s.tpidrEl0 ∧ s'.brkStart = s.brkStart ∧ s'.brk = s.brk ∧
    s'.physMemAvail = s.physMemAvail ∧ s'.fs = s.fs ∧ s'.trace = s.trace ∧
    s'.sigActions = s.sigActions ∧ s'.sigAltStack = s.sigAltStack ∧ s'.sigMask = s.sigMask ∧
    s'.sigPending = s.sigPending ∧ s'.exclFails = s.exclFails ∧ s'.dit = s.dit ∧
    s'.fpcr = s.fpcr := by
  have hs := evalPureInstr?_sound (s := s) hpc hfpcr (hrb ▸ heval) hcpu
  rw [hdit_eq] at hs
  dsimp only
  rw [hs]
  exact ⟨hrun, rfl, MachineRegs.ofState_applyToState _ _,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- When `isCtPureNoEffCpu inst = true` and `instrSupportedBy s.cpu inst = true`,
    `instEffectsBase s s' inst = []`. -/
theorem instEffectsBase_eq_nil_of_isCtPureNoEffCpu {s s' : State} {inst : Instr}
    (h : isCtPureNoEffCpu inst = true) (hcpu : instrSupportedBy s.cpu inst = true) :
    instEffectsBase s s' inst = [] := by
  have hdit := isDitCovered_of_isCtPureNoEffCpu h
  unfold isCtPureNoEffCpu at h
  have h2 := (Bool.and_eq_true _ _ ▸ h).2
  cases inst with
  | dataProc2 w op rd rn rm =>
    cases op <;> first | rfl | cases h2
  | crc32 _ _ _ _ _ =>
    change (if s.cpu.crc32 then ([] : List Effect) else [.varTime]) = []
    change s.cpu.crc32 = true at hcpu; rw [hcpu]; rfl
  | simdPmull _ is64 _ _ _ =>
    change (if !is64 || s.cpu.pmullEnabled then ([] : List Effect) else [.varTime]) = []
    change (!is64 || s.cpu.pmullEnabled) = true at hcpu; rw [hcpu]; rfl
  | aes _ _ _ =>
    change (if s.cpu.aes then ([] : List Effect) else [.varTime]) = []
    change s.cpu.aes = true at hcpu; rw [hcpu]; rfl
  | cryptoSha2Reg opcode _ _ =>
    change (if (opcode == 0#5 || opcode == 1#5) && !s.cpu.sha1 then ([.varTime] : List Effect)
      else if opcode == 2#5 && !s.cpu.sha256 then [.varTime] else []) = []
    dsimp only [instrSupportedBy] at hcpu
    by_cases h1 : (opcode == 0#5 || opcode == 1#5) = true
    · simp only [h1, ↓reduceIte] at hcpu
      simp only [Bool.or_eq_true, beq_iff_eq] at h1
      rcases h1 with rfl | rfl <;> simp [hcpu]
    · by_cases h2' : (opcode == 2#5) = true
      · simp only [h1, h2', Bool.false_eq_true, ↓reduceIte] at hcpu; simp [h1, h2', hcpu]
      · simp [h1, h2']
  | cryptoSha3Reg opcode _ _ _ =>
    change (if (opcode == 0#3 || opcode == 1#3 || opcode == 2#3 || opcode == 3#3) && !s.cpu.sha1
        then ([.varTime] : List Effect)
      else if (opcode == 4#3 || opcode == 5#3 || opcode == 6#3) && !s.cpu.sha256
        then [.varTime] else []) = []
    dsimp only [instrSupportedBy] at hcpu
    by_cases h1 : (opcode == 0#3 || opcode == 1#3 || opcode == 2#3 || opcode == 3#3) = true
    · simp only [h1, ↓reduceIte] at hcpu
      simp only [Bool.or_eq_true, beq_iff_eq] at h1
      rcases h1 with ((rfl | rfl) | rfl) | rfl <;> simp [hcpu]
    · by_cases h2' : (opcode == 4#3 || opcode == 5#3 || opcode == 6#3) = true
      · simp only [h1, h2', Bool.false_eq_true, ↓reduceIte] at hcpu; simp [h1, h2', hcpu]
      · simp [h1, h2']
  | cryptoSha512Reg2 _ _ =>
    change (if s.cpu.sha512Enabled then ([] : List Effect) else [.varTime]) = []
    change s.cpu.sha512Enabled = true at hcpu; rw [hcpu]; rfl
  | cryptoSha512Reg3 opcode _ _ _ =>
    change (if opcode == 3#2 then (if s.cpu.sha3 then ([] : List Effect) else [.varTime])
      else (if s.cpu.sha512Enabled then [] else [.varTime])) = []
    dsimp only [instrSupportedBy] at hcpu
    by_cases h3 : (opcode == 3#2) = true
    · simp only [h3, ↓reduceIte] at hcpu ⊢; rw [hcpu]; rfl
    · simp only [h3, Bool.false_eq_true, ↓reduceIte] at hcpu ⊢; rw [hcpu]; rfl
  | cryptoSha3FourReg _ _ _ _ _ | cryptoXar _ _ _ _ =>
    change (if s.cpu.sha3 then ([] : List Effect) else [.varTime]) = []
    change s.cpu.sha3 = true at hcpu; rw [hcpu]; rfl
  | simdInsDup q op imm5 imm4 rn rd =>
    change simdInsDupIsValid q op imm5 imm4 = true at hdit
    change (if simdInsDupIsValid q op imm5 imm4 then ([] : List Effect) else [.varTime]) = []
    rw [hdit]; rfl
  | simdPermute q size rm opcode rn rd =>
    change simdPermuteIsValid q size opcode = true at hdit
    change (if simdPermuteIsValid q size opcode then ([] : List Effect) else [.varTime]) = []
    rw [hdit]; rfl
  | simdExt q rm imm4 rn rd =>
    change simdExtIsValid q imm4 = true at hdit
    change (if simdExtIsValid q imm4 then ([] : List Effect) else [.varTime]) = []
    rw [hdit]; rfl
  | simdImmShift q op immh immb opc rn rd =>
    change (simdImmShiftOpTiming q op immh opc == .ditSafe) = true at hdit
    change (if simdImmShiftOpTiming q op immh opc == .varTime then ([.varTime] : List Effect) else []) = []
    cases ht : simdImmShiftOpTiming q op immh opc <;> rw [ht] at hdit <;> first | rfl | cases hdit
  | simdThreeSame q u size rm opc rn rd =>
    change (simdThreeSameOpTiming q u size opc == .ditSafe) = true at hdit
    change (if simdThreeSameOpTiming q u size opc == .varTime then ([.varTime] : List Effect) else []) = []
    cases ht : simdThreeSameOpTiming q u size opc <;> rw [ht] at hdit <;> first | rfl | cases hdit
  | simdTwoRegMisc q u size opc rn rd =>
    change (simdTwoRegMiscOpTiming q u size opc == .ditSafe) = true at hdit
    change (if simdTwoRegMiscOpTiming q u size opc == .varTime then ([.varTime] : List Effect) else []) = []
    cases ht : simdTwoRegMiscOpTiming q u size opc <;> rw [ht] at hdit <;> first | rfl | cases hdit
  | simdAcrossLanes q u size opc rn rd =>
    change (simdAcrossLanesOpTiming q u size opc == .ditSafe) = true at hdit
    change (if simdAcrossLanesOpTiming q u size opc == .varTime then ([.varTime] : List Effect) else []) = []
    cases ht : simdAcrossLanesOpTiming q u size opc <;> rw [ht] at hdit <;> first | rfl | cases hdit
  | simdThreeDiff q u size rm opc rn rd =>
    change (simdThreeDiffOpTiming size opc == .ditSafe) = true at hdit
    change (if simdThreeDiffOpTiming size opc == .varTime then ([.varTime] : List Effect) else []) = []
    cases ht : simdThreeDiffOpTiming size opc <;> rw [ht] at hdit <;> first | rfl | cases hdit
  | simdElem op =>
    change (simdElemOpTiming op == .ditSafe) = true at hdit
    cases op with
    | int scalar q op' is32 idx rm rn rd =>
      cases op' <;>
        (dsimp only [instEffectsBase, instrSupportedBy, simdElemOpTiming, simdElemIntOpTiming] at hcpu hdit ⊢;
         simp_all; first | rfl | cases hdit)
    | dot q unsigned idx rm rn rd =>
      dsimp only [instEffectsBase, instrSupportedBy, simdElemOpTiming] at hcpu hdit ⊢
      simp_all; rfl
    | fp scalar q op' prec idx rm rn rd =>
      cases prec <;> cases hdit
  | simdScalar op =>
    change (simdScalarOpTiming op == .ditSafe) = true at hdit
    change (if simdScalarOpTiming op == .varTime then ([.varTime] : List Effect) else []) = []
    cases ht : simdScalarOpTiming op <;> rw [ht] at hdit <;> first | rfl | cases hdit
  | hint imm =>
    change isPureNopHint imm = true at hdit
    change (if isPureNopHint imm then ([] : List Effect) else [.varTime]) = []
    rw [hdit]; rfl
  | _ =>
    first | rfl | cases h2

/-- Under `PSTATE.DIT = 1`, any `isCtPureNoEffCpu` instruction supported by `s.cpu` emits `[]`. -/
theorem instEffects_dit_eq_nil_of_isCtPureNoEffCpu {s s' : State} {inst : Instr}
    (hdit : s.dit = true) (h : isCtPureNoEffCpu inst = true)
    (hcpu : instrSupportedBy s.cpu inst = true) :
    instEffects s s' inst = [] := by
  unfold instEffects
  rw [instEffectsBase_eq_nil_of_isCtPureNoEffCpu h hcpu, hdit, isDitCovered_of_isCtPureNoEffCpu h]
  rfl

private theorem evalPure_not_svc {pc nextPc : BitVec 64} {inst : Instr} {rb rb' : MachineRegs}
    (heval : evalPureInstr? pc inst rb = some (nextPc, rb')) :
    inst ≠ .system false 0#16 := by
  intro h; subst h; cases heval

private theorem evalPure_isDetPure {pc nextPc : BitVec 64} {inst : Instr} {rb rb' : MachineRegs}
    (heval : evalPureInstr? pc inst rb = some (nextPc, rb')) :
    isDetPureInst inst = true := by
  unfold isDetPureInst; split <;> first | rfl | cases heval

private theorem evalPure_not_movprfx {pc nextPc : BitVec 64} {inst : Instr} {rb rb' : MachineRegs}
    (heval : evalPureInstr? pc inst rb = some (nextPc, rb')) :
    isMovprfxInst inst = false := by
  unfold isMovprfxInst; split <;> first | rfl | cases heval

/-- CT-mode pure/branch instruction step under `PSTATE.DIT = 1` (zero memory credits spent,
    zero syscall trace mutation; appends `[.pc pc]` to `ctTraceOwn ct0`). -/
theorem step_pure_ct {onExit : ProcessOutcome → List Effect → Prop}
    {pc nextPc : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {dq : Dfrac} {ct0 : List Effect}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heval : evalPureInstr? pc inst rb = some (nextPc, rb'))
    (hpure : isCtPureNoEff inst = true := by decide)
    (hdit_pres : ∀ s : State, (execInstPure inst s).dit = s.dit := by
      exact execInstPure_dit_of_isPureAluBranch (by decide))
    (hcpu : instrSupportedBy .baseline inst = true := by rfl) :
    ReachesEffAt onExit pc
      (codeAt pc (leBytes32 word) ∗ (effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn dq true) ∗ regsOwn rb)
      nextPc
      ((effectsIgnored ∗ ctTraceOwn (ct0 ++ [.pc pc]) ∗ ditOwn dq true) ∗ regsOwn rb') := by
  refine ReachesEff.step_pure_instr_eff_inv halign hdec
    (EffStep.ct_zero (Pdelta := fun d => d = [.pc pc])
      (fun _ h => by subst h; rfl) (fun _ h => by subst h; rfl) (fun _ h => by subst h; rfl))
    ?_ (evalPure_not_svc heval) (evalPure_isDetPure heval) (evalPure_not_movprfx heval)
  intro s hrun hpc hrb hdit _hva hfpcr
  have hst := evalPure_to_state_eq hrun hpc hfpcr hrb heval (hdit_pres s) hcpu
  have hie : instEffects s (execInstPure inst s) inst = [] :=
    instEffects_dit_eq_nil_of_isCtPureNoEff hdit hpure
  exact ⟨hst.1, hst.2.1, hst.2.2.1, by rw [hie], hst.2.2.2⟩

/-- CT-mode `CpuProfile`-gated pure/branch instruction step under `PSTATE.DIT = 1` (covers
    HW `FEAT_AES`, 64-bit `FEAT_PMULL`, `FEAT_SHA1`/`FEAT_SHA256`/`FEAT_SHA512`/`FEAT_SHA3`,
    `FEAT_CRC32`, `FEAT_RDM`, `FEAT_DotProd`, etc.), requiring persistent `cpuProp Pcpu` with
    `∀ c, Pcpu c → instrSupportedBy c inst = true`. -/
theorem step_pure_ct_cpu {onExit : ProcessOutcome → List Effect → Prop}
    {pc nextPc : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {dq : Dfrac} {ct0 : List Effect} {Pcpu : CpuProfile → Prop}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heval : evalPureInstr? pc inst rb = some (nextPc, rb'))
    (hcpu : ∀ c, Pcpu c → instrSupportedBy c inst = true := by intro c h; exact h)
    (hpure : isCtPureNoEffCpu inst = true := by decide)
    (hdit_pres : ∀ s : State, (execInstPure inst s).dit = s.dit := evalPureInstr?_dit_eq heval) :
    ReachesEffAt onExit pc
      (codeAt pc (leBytes32 word) ∗ (effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn dq true) ∗
        cpuProp Pcpu ∗ regsOwn rb)
      nextPc
      ((effectsIgnored ∗ ctTraceOwn (ct0 ++ [.pc pc]) ∗ ditOwn dq true) ∗ regsOwn rb') := by
  refine ReachesEff.step_pure_instr_eff_inv_cpu (Pcpu := Pcpu) halign hdec
    (EffStep.ct_zero (Pdelta := fun d => d = [.pc pc])
      (fun _ h => by subst h; rfl) (fun _ h => by subst h; rfl) (fun _ h => by subst h; rfl))
    ?_ (evalPure_not_svc heval)
    (by split <;> first | cases heval | rfl)
    (evalPure_isDetPure heval) (evalPure_not_movprfx heval)
    (by unfold isExclLoadInst; split <;> first | rfl | cases heval)
  intro s hrun hpc hrb hdit _hva hfpcr hPcpu
  have hcpu_s := hcpu s.cpu hPcpu
  have hst := evalPure_to_state_eq_cpu hrun hpc hfpcr hrb heval (hdit_pres s) hcpu_s
  have hie : instEffects s (execInstPure inst s) inst = [] :=
    instEffects_dit_eq_nil_of_isCtPureNoEffCpu hdit hpure hcpu_s
  exact ⟨hst.1, hst.2.1, hst.2.2.1, by rw [hie], hst.2.2.2⟩

/-- Taken/not-taken outcome of a conditional branch (`B.<cond>`, `CBZ`/`CBNZ`, `TBZ`/`TBNZ`)
    evaluated on `MachineRegs`, or `none` for all other instructions. -/
@[expose] def condBrTaken? (inst : Instr) (rb : MachineRegs) : Option Bool :=
  match inst with
  | .bCond cond _ => some (ConditionHolds cond rb.pstate)
  | .cbz w isNonZero rt _ =>
    let val := rb.readReg w rt
    some (if isNonZero then (val == 0#64) != true else val == 0#64)
  | .tbz _ isNonZero rt bitPos _ =>
    some ((rb.readReg64 rt).getLsbD bitPos == isNonZero)
  | _ => none

theorem isZeroMemNoSvc_of_condBrTaken? {inst : Instr} {rb : MachineRegs} {taken : Bool}
    (h : condBrTaken? inst rb = some taken) : isZeroMemNoSvc inst = true := by
  cases inst <;> first | rfl | cases h

theorem execInstPure_dit_of_condBrTaken? {inst : Instr} {rb : MachineRegs} {taken : Bool}
    (h : condBrTaken? inst rb = some taken) (s : State) :
    (execInstPure inst s).dit = s.dit := by
  cases inst with
  | bCond _ _ | cbz _ _ _ _ | tbz _ _ _ _ _ =>
    exact execInstPure_dit_of_isPureAluBranch rfl s
  | _ => cases h

theorem instEffects_dit_of_condBrTaken? {s s' : State} {inst : Instr} {rb : MachineRegs}
    {taken : Bool} (hrb : MachineRegs.ofState s = rb) (hdit : s.dit = true)
    (htaken : condBrTaken? inst rb = some taken) :
    instEffects s s' inst = [.branch taken] := by
  subst hrb
  cases inst with
  | bCond cond off =>
    simp only [condBrTaken?, Option.some.injEq] at htaken
    subst htaken
    have hbase : instEffectsBase s s' (.bCond cond off) = [.branch (ConditionHolds cond s.pstate)] := rfl
    have hcov : isDitCovered (.bCond cond off) = true := rfl
    unfold instEffects; dsimp only; rw [hbase, hcov, hdit]; rfl
  | cbz w isNonZero rt off =>
    simp only [condBrTaken?, Option.some.injEq] at htaken
    subst htaken
    have hr : (MachineRegs.ofState s).readReg w rt = s.readReg w rt := by
      cases w <;> simp [MachineRegs.readReg, CpuState.readReg, MachineRegs.readReg64_ofState]
    have hbase : instEffectsBase s s' (.cbz w isNonZero rt off) =
        [.branch (if isNonZero then (s.readReg w rt == 0#64) != true else s.readReg w rt == 0#64)] := rfl
    have hcov : isDitCovered (.cbz w isNonZero rt off) = true := rfl
    unfold instEffects; dsimp only; rw [hbase, hcov, hdit, hr]; rfl
  | tbz w isNonZero rt bitPos off =>
    simp only [condBrTaken?, Option.some.injEq] at htaken
    subst htaken
    have hbase : instEffectsBase s s' (.tbz w isNonZero rt bitPos off) =
        [.branch ((s.readReg64 rt).getLsbD bitPos == isNonZero)] := rfl
    have hcov : isDitCovered (.tbz w isNonZero rt bitPos off) = true := rfl
    unfold instEffects; dsimp only; rw [hbase, hcov, hdit, MachineRegs.readReg64_ofState]; rfl
  | _ => cases htaken

/-- CT-mode conditional branch step (`B.<cond>`, `CBZ`/`CBNZ`, `TBZ`/`TBNZ`) under `PSTATE.DIT = 1`
    (appends `[.pc pc, .branch taken]` to `ctTraceOwn ct0`). -/
theorem step_condBr_ct {onExit : ProcessOutcome → List Effect → Prop}
    {pc nextPc : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {taken : Bool} {dq : Dfrac} {ct0 : List Effect}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heval : evalPureInstr? pc inst rb = some (nextPc, rb'))
    (htaken : condBrTaken? inst rb = some taken) :
    ReachesEffAt onExit pc
      (codeAt pc (leBytes32 word) ∗ (effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn dq true) ∗ regsOwn rb)
      nextPc
      ((effectsIgnored ∗ ctTraceOwn (ct0 ++ [.pc pc, .branch taken]) ∗ ditOwn dq true) ∗ regsOwn rb') := by
  refine ReachesEff.step_pure_instr_eff_inv halign hdec
    (EffStep.ct_zero (Pdelta := fun d => d = [.pc pc, .branch taken])
      (fun _ h => by subst h; rfl) (fun _ h => by subst h; rfl) (fun _ h => by subst h; rfl))
    ?_ (evalPure_not_svc heval) (evalPure_isDetPure heval) (evalPure_not_movprfx heval)
  intro s hrun hpc hrb hdit _hva hfpcr
  have hst := evalPure_to_state_eq hrun hpc hfpcr hrb heval
    (execInstPure_dit_of_condBrTaken? htaken s)
    (by cases inst <;> first | rfl | cases htaken)
  have hie : instEffects s (execInstPure inst s) inst = [.branch taken] :=
    instEffects_dit_of_condBrTaken? hrb hdit htaken
  exact ⟨hst.1, hst.2.1, hst.2.2.1, by rw [hie], hst.2.2.2⟩

/-- Memory-bound-only pure/branch instruction step (works for ANY `PSTATE.DIT` without needing
    `ditOwn` or `memCredits`!). -/
theorem step_pure_mem {onExit : ProcessOutcome → List Effect → Prop}
    {pc nextPc : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heval : evalPureInstr? pc inst rb = some (nextPc, rb'))
    (hzero : isZeroMemNoSvc inst = true := by decide)
    (hdit_pres : ∀ s : State, (execInstPure inst s).dit = s.dit := by
      exact execInstPure_dit_of_isPureAluBranch (by decide))
    (hcpu : instrSupportedBy .baseline inst = true := by rfl) :
    ReachesEffAt onExit pc
      (codeAt pc (leBytes32 word) ∗ (effectsIgnored ∗ ctTraceIgnored) ∗ regsOwn rb)
      nextPc
      ((effectsIgnored ∗ ctTraceIgnored) ∗ regsOwn rb') := by
  refine ReachesEff.step_pure_instr_eff_inv halign hdec
    (EffStep.mem_zero (Pdelta := fun d => syscallTrace d = [] ∧ memAccessBytes d = 0)
      (fun _ h => h.1) (fun _ h => h.2))
    ?_ (evalPure_not_svc heval) (evalPure_isDetPure heval) (evalPure_not_movprfx heval)
  intro s hrun hpc hrb _ _hva hfpcr
  have hst := evalPure_to_state_eq hrun hpc hfpcr hrb heval (hdit_pres s) hcpu
  have hsy0 := syscallTrace_instEffects_nil_of_isZeroMemNoSvc (s := s) (s' := execInstPure inst s) hzero
  refine ⟨hst.1, hst.2.1, hst.2.2.1, ?_, hst.2.2.2⟩
  exact ⟨hsy0,
    by rw [memAccessBytes_cons, memAccessBytes_pc, Nat.zero_add,
      memAccessBytes_instEffects_zero_of_isZeroMemNoSvc hzero]⟩

/-- Memory-bound-only `CpuProfile`-gated pure/branch instruction step (works for ANY `PSTATE.DIT`
    without needing `ditOwn` or `memCredits`), requiring persistent `cpuProp Pcpu`. -/
theorem step_pure_mem_cpu {onExit : ProcessOutcome → List Effect → Prop}
    {pc nextPc : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {Pcpu : CpuProfile → Prop}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heval : evalPureInstr? pc inst rb = some (nextPc, rb'))
    (hcpu : ∀ c, Pcpu c → instrSupportedBy c inst = true := by intro c h; exact h)
    (hzero : isZeroMemNoSvc inst = true := by decide)
    (hdit_pres : ∀ s : State, (execInstPure inst s).dit = s.dit := evalPureInstr?_dit_eq heval) :
    ReachesEffAt onExit pc
      (codeAt pc (leBytes32 word) ∗ (effectsIgnored ∗ ctTraceIgnored) ∗ cpuProp Pcpu ∗ regsOwn rb)
      nextPc
      ((effectsIgnored ∗ ctTraceIgnored) ∗ regsOwn rb') := by
  refine ReachesEff.step_pure_instr_eff_inv_cpu (Pcpu := Pcpu) halign hdec
    (EffStep.mem_zero (Pdelta := fun d => syscallTrace d = [] ∧ memAccessBytes d = 0)
      (fun _ h => h.1) (fun _ h => h.2))
    ?_ (evalPure_not_svc heval)
    (by split <;> first | cases heval | rfl)
    (evalPure_isDetPure heval) (evalPure_not_movprfx heval)
    (by unfold isExclLoadInst; split <;> first | rfl | cases heval)
  intro s hrun hpc hrb _ _hva hfpcr hPcpu
  have hst := evalPure_to_state_eq_cpu hrun hpc hfpcr hrb heval (hdit_pres s) (hcpu s.cpu hPcpu)
  have hsy0 := syscallTrace_instEffects_nil_of_isZeroMemNoSvc (s := s) (s' := execInstPure inst s) hzero
  refine ⟨hst.1, hst.2.1, hst.2.2.1, ?_, hst.2.2.2⟩
  exact ⟨hsy0,
    by rw [memAccessBytes_cons, memAccessBytes_pc, Nat.zero_add,
      memAccessBytes_instEffects_zero_of_isZeroMemNoSvc hzero]⟩

/-- Syscall-equivalence pure/branch instruction step (`syscallTraceOwn` frames automatically,
    zero `ditOwn` needed). -/
theorem step_pure_sysc {onExit : ProcessOutcome → List Effect → Prop}
    {pc nextPc : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heval : evalPureInstr? pc inst rb = some (nextPc, rb'))
    (hzero : isZeroMemNoSvc inst = true := by decide)
    (hdit_pres : ∀ s : State, (execInstPure inst s).dit = s.dit := by
      exact execInstPure_dit_of_isPureAluBranch (by decide))
    (hcpu : instrSupportedBy .baseline inst = true := by rfl) :
    ReachesEffAt onExit pc
      (codeAt pc (leBytes32 word) ∗ syscOnlyCtx ∗ regsOwn rb)
      nextPc
      (syscOnlyCtx ∗ regsOwn rb') := by
  unfold syscOnlyCtx
  refine ReachesEff.step_pure_instr_eff_inv halign hdec
    (EffStep.sysc_unchanged (Pdelta := fun d => syscallTrace d = []) (fun _ h => h))
    ?_ (evalPure_not_svc heval) (evalPure_isDetPure heval) (evalPure_not_movprfx heval)
  intro s hrun hpc hrb _ _hva hfpcr
  have hst := evalPure_to_state_eq hrun hpc hfpcr hrb heval (hdit_pres s) hcpu
  have hsy0 := syscallTrace_instEffects_nil_of_isZeroMemNoSvc (s := s) (s' := execInstPure inst s) hzero
  exact ⟨hst.1, hst.2.1, hst.2.2.1, hsy0, hst.2.2.2⟩

/-- Syscall-equivalence `CpuProfile`-gated pure/branch instruction step (`syscallTraceOwn` frames
    automatically, zero `ditOwn` needed), requiring persistent `cpuProp Pcpu`. -/
theorem step_pure_sysc_cpu {onExit : ProcessOutcome → List Effect → Prop}
    {pc nextPc : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {Pcpu : CpuProfile → Prop}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heval : evalPureInstr? pc inst rb = some (nextPc, rb'))
    (hcpu : ∀ c, Pcpu c → instrSupportedBy c inst = true := by intro c h; exact h)
    (hzero : isZeroMemNoSvc inst = true := by decide)
    (hdit_pres : ∀ s : State, (execInstPure inst s).dit = s.dit := evalPureInstr?_dit_eq heval) :
    ReachesEffAt onExit pc
      (codeAt pc (leBytes32 word) ∗ syscOnlyCtx ∗ cpuProp Pcpu ∗ regsOwn rb)
      nextPc
      (syscOnlyCtx ∗ regsOwn rb') := by
  unfold syscOnlyCtx
  refine ReachesEff.step_pure_instr_eff_inv_cpu (Pcpu := Pcpu) halign hdec
    (EffStep.sysc_unchanged (Pdelta := fun d => syscallTrace d = []) (fun _ h => h))
    ?_ (evalPure_not_svc heval)
    (by split <;> first | cases heval | rfl)
    (evalPure_isDetPure heval) (evalPure_not_movprfx heval)
    (by unfold isExclLoadInst; split <;> first | rfl | cases heval)
  intro s hrun hpc hrb _ _hva hfpcr hPcpu
  have hst := evalPure_to_state_eq_cpu hrun hpc hfpcr hrb heval (hdit_pres s) (hcpu s.cpu hPcpu)
  have hsy0 := syscallTrace_instEffects_nil_of_isZeroMemNoSvc (s := s) (s' := execInstPure inst s) hzero
  exact ⟨hst.1, hst.2.1, hst.2.2.1, hsy0, hst.2.2.2⟩

/-- CT-mode integer division (`UDIV`/`SDIV`) step under `PSTATE.DIT = 1`: emits
    `[.pc pc, .divOp w (op == .SDIV) (rb.readReg w rn) (rb.readReg w rm)]` (public operands
    succeed in CT proofs while secret operands fail equality). Zero memory credits spent. -/
theorem step_div_ct {onExit : ProcessOutcome → List Effect → Prop}
    {pc nextPc : BitVec 64} {word : BitVec 32} {w : RegWidth} {op : DataProc2Op}
    {rd rn rm : Reg} {rb rb' : MachineRegs} {dq : Dfrac} {ct0 : List Effect}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.dataProc2 w op rd rn rm))
    (hdiv : op = .UDIV ∨ op = .SDIV)
    (heval : evalPureInstr? pc (.dataProc2 w op rd rn rm) rb = some (nextPc, rb')) :
    let ev := Effect.divOp w (op == .SDIV) (rb.readReg w rn) (rb.readReg w rm)
    ReachesEffAt onExit pc
      (codeAt pc (leBytes32 word) ∗ (effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn dq true) ∗ regsOwn rb)
      nextPc
      ((effectsIgnored ∗ ctTraceOwn (ct0 ++ [.pc pc, ev]) ∗ ditOwn dq true) ∗ regsOwn rb') := by
  intro ev
  refine ReachesEff.step_pure_instr_eff_inv halign hdec
    (EffStep.ct_zero (Pdelta := fun d => d = [.pc pc, ev])
      (fun _ h => by subst h; rfl) (fun _ h => by subst h; rfl) (fun _ h => by subst h; rfl))
    ?_ (evalPure_not_svc heval)
  intro s hrun hpc hrb hdit _hva hfpcr
  have hst := evalPure_to_state_eq hrun hpc hfpcr hrb heval
    (execInstPure_dit_of_isPureAluBranch (inst := .dataProc2 w op rd rn rm) rfl s)
  have hread : ∀ r, s.readReg w r = rb.readReg w r := by
    intro r; subst hrb; exact (MachineRegs.readReg_ofState s w r).symm
  have hie : instEffects s (execInstPure (.dataProc2 w op rd rn rm) s) (.dataProc2 w op rd rn rm) = [ev] := by
    rw [instEffects_dit_divOp hdit hdiv, hread rn, hread rm]
  exact ⟨hst.1, hst.2.1, hst.2.2.1, by rw [hie], hst.2.2.2⟩

/-- CT-mode `MSR DIT, #<imm4>` step updating `ditOwn .full oldDit` to `ditOwn .full (imm4.getLsbD 0)`,
    requiring persistent `cpuDit`. -/
theorem step_msr_dit_ct {onExit : ProcessOutcome → List Effect → Prop}
    {pc : BitVec 64} {word : BitVec 32} {imm4 : BitVec 4} {oldDit : Bool} {ct0 : List Effect}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.msrDitImm imm4)) :
    ReachesEffAt onExit pc
      (codeAt pc (leBytes32 word) ∗ (effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn .full oldDit) ∗ cpuDit)
      (pc + 4#64)
      (effectsIgnored ∗ ctTraceOwn (ct0 ++ [.pc pc]) ∗ ditOwn .full (imm4.getLsbD 0)) :=
  ReachesEff.step_msr_dit_imm_eff halign hdec
    (EffStep.dit_write_ct (Pdelta := fun d => d = [.pc pc])
      (fun _ h => by subst h; rfl) (fun _ h => by subst h; rfl) (fun _ h => by subst h; rfl))
    rfl

/-- Memory-bound-only `MSR DIT, #<imm4>` step (raw/CT channels ignored), requiring `cpuDit`. -/
theorem step_msr_dit_mem {onExit : ProcessOutcome → List Effect → Prop}
    {pc : BitVec 64} {word : BitVec 32} {imm4 : BitVec 4} {oldDit : Bool}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.msrDitImm imm4)) :
    ReachesEffAt onExit pc
      (codeAt pc (leBytes32 word) ∗ (effectsIgnored ∗ ctTraceIgnored ∗ ditOwn .full oldDit) ∗ cpuDit)
      (pc + 4#64)
      (effectsIgnored ∗ ctTraceIgnored ∗ ditOwn .full (imm4.getLsbD 0)) :=
  ReachesEff.step_msr_dit_imm_eff halign hdec
    (EffStep.dit_write_ignored (Pdelta := fun d => d = [.pc pc])
      (fun _ h => by subst h; rfl) (fun _ h => by subst h; rfl))
    rfl

/-- CT-mode `MRS Xt, TPIDR_EL0` step under `PSTATE.DIT = 1` (`mrs.xml` is outside Arm's
    `FEAT_DIT` list, so the read thread-pointer value is recorded in `.nonDit`). -/
theorem step_mrs_tpidr_ct {onExit : ProcessOutcome → List Effect → Prop}
    {pc : BitVec 64} {word : BitVec 32} {rt : Reg} {rb : MachineRegs}
    {dqTp dqDit : Dfrac} {tp : BitVec 64} {ct0 : List Effect}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.sysReg true 0x5e82#15 rt)) :
    ReachesEffAt onExit pc
      (codeAt pc (leBytes32 word) ∗ (effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn dqDit true) ∗
        (regsOwn rb ∗ tpidrOwn dqTp tp))
      (pc + 4#64)
      ((effectsIgnored ∗ ctTraceOwn (ct0 ++ [.pc pc, .nonDit [tp]]) ∗ ditOwn dqDit true) ∗
        (regsOwn (rb.writeReg64 rt tp) ∗ tpidrOwn dqTp tp)) :=
  ReachesEff.step_mrs_tpidr_eff halign hdec
    (EffStep.ct_zero (Pdelta := fun d => d = [.pc pc, .nonDit [tp]])
      (fun _ h => by subst h; rfl) (fun _ h => by subst h; rfl) (fun _ h => by subst h; rfl))
    (fun _ _ => rfl)

/-! ## 4. Full-ISA Scalar, Pair, Literal, & SIMD Memory Load/Store Steppers -/

private theorem bv_add_ofNat_succ (addr : BitVec 64) (n : Nat) :
    addr + 1#64 + BitVec.ofNat 64 n = addr + BitVec.ofNat 64 (n + 1) := by
  rw [BitVec.add_assoc, show (1#64 : BitVec 64) + BitVec.ofNat 64 n = BitVec.ofNat 64 (n + 1) by
    rw [BitVec.add_comm]; exact (BitVec.ofNat_add n 1).symm]

private theorem allPerm_add (m : Memory) (p : Option Perm → Bool) (addr : BitVec 64) :
    ∀ n1 n2 : Nat,
      m.allPerm p addr (n1 + n2) =
        (m.allPerm p addr n1 && m.allPerm p (addr + BitVec.ofNat 64 n1) n2)
  | 0, n2 => by simp [Mem.allPerm]
  | n1 + 1, n2 => by
    rw [Nat.succ_add]
    simp only [Mem.allPerm]
    rw [allPerm_add m p (addr + 1#64) n1 n2, bv_add_ofNat_succ, Bool.and_assoc]

private theorem allMetaReadable_add (m : Memory) (addr : BitVec 64) :
    ∀ n1 n2 : Nat,
      m.allMetaReadable addr (n1 + n2) =
        (m.allMetaReadable addr n1 && m.allMetaReadable (addr + BitVec.ofNat 64 n1) n2)
  | 0, n2 => by simp [Mem.allMetaReadable]
  | n1 + 1, n2 => by
    rw [Nat.succ_add]
    simp only [Mem.allMetaReadable]
    rw [allMetaReadable_add m (addr + 1#64) n1 n2, bv_add_ofNat_succ, Bool.and_assoc]

private theorem canRead_split {m : Memory} {ea : BitVec 64} {n : Nat}
    (h : m.canRead ea (n + n) = true) :
    m.canRead ea n = true ∧ m.canRead (ea + BitVec.ofNat 64 n) n = true := by
  simp only [Mem.canRead, allPerm_add, allMetaReadable_add, Bool.and_eq_true] at h ⊢
  exact ⟨⟨h.1.1, h.2.1⟩, ⟨h.1.2, h.2.2⟩⟩

private theorem canWrite_split {m : Memory} {ea : BitVec 64} {n : Nat}
    (h : m.canWrite ea (n + n) = true) :
    m.canWrite ea n = true ∧ m.canWrite (ea + BitVec.ofNat 64 n) n = true := by
  simp only [Mem.canWrite, allPerm_add, Bool.and_eq_true] at h ⊢
  exact h

/-- Pure effect list emitted by a scalar, literal, pair, or SIMD load instruction (`LDR*`,
    `LDR` literal, `LDP`, `LDNP`, `LDR` SIMD, `LDR` SIMD literal, `LDP`/`LDNP` SIMD). -/
@[expose] def evalMemReadEff? (pc : BitVec 64) (inst : Instr) (rb : MachineRegs) :
    Option (List Effect) :=
  match inst with
  | .ldr _w sz _signed _rt addr =>
    let (ea, _) := evalAddrModePure rb addr
    some [.memRead ea sz.bytes]
  | .ldrLit w signed _rt offset =>
    let sz : MemWidth := if signed then .W32 else (w : MemWidth)
    some [.memRead (pc + offset) sz.bytes]
  | .ldp w signed _rt1 _rt2 addr =>
    let (ea, _) := evalAddrModePure rb addr
    let sz : MemWidth := pairMemWidth w signed
    some [.memRead ea sz.bytes, .memRead (ea + BitVec.ofNat 64 sz.bytes) sz.bytes]
  | .ldnp sz rn _rt _rt2 offset =>
    let ea := rb.readReg64 rn + offset
    let msz : MemWidth := match sz with | .X64 => .X64 | _ => .W32
    some [.memRead ea msz.bytes, .memRead (ea + BitVec.ofNat 64 msz.bytes) msz.bytes]
  | .ldrSimd sz _vt addr =>
    let (ea, _) := evalAddrModePure rb addr
    some [.memRead ea sz.bytes]
  | .ldrSimdLit sz _vt offset =>
    some [.memRead (pc + offset) sz.bytes]
  | .ldpSimd sz _vt1 _vt2 addr =>
    let (ea, _) := evalAddrModePure rb addr
    some [.memRead ea sz.bytes, .memRead (ea + BitVec.ofNat 64 sz.bytes) sz.bytes]
  | .ldnpSimd sz _vt1 _vt2 rn offset =>
    let ea := rb.readReg64 rn + offset
    some [.memRead ea sz.bytes, .memRead (ea + BitVec.ofNat 64 sz.bytes) sz.bytes]
  | _ => none

/-- Pure effect list emitted by a scalar, pair, or SIMD store instruction (`STR*`, `STP`, `STNP`,
    `STR` SIMD, `STP`/`STNP` SIMD). -/
@[expose] def evalMemWriteEff? (inst : Instr) (rb : MachineRegs) : Option (List Effect) :=
  match inst with
  | .str sz _rt addr =>
    let (ea, _) := evalAddrModePure rb addr
    some [.memWrite ea sz.bytes]
  | .stp w _rt1 _rt2 addr =>
    let (ea, _) := evalAddrModePure rb addr
    let sz : MemWidth := pairMemWidth w false
    some [.memWrite ea sz.bytes, .memWrite (ea + BitVec.ofNat 64 sz.bytes) sz.bytes]
  | .stnp sz rn _rt _rt2 offset =>
    let ea := rb.readReg64 rn + offset
    let msz : MemWidth := match sz with | .X64 => .X64 | _ => .W32
    some [.memWrite ea msz.bytes, .memWrite (ea + BitVec.ofNat 64 msz.bytes) msz.bytes]
  | .strSimd sz _vt addr =>
    let (ea, _) := evalAddrModePure rb addr
    some [.memWrite ea sz.bytes]
  | .stpSimd sz _vt1 _vt2 addr =>
    let (ea, _) := evalAddrModePure rb addr
    some [.memWrite ea sz.bytes, .memWrite (ea + BitVec.ofNat 64 sz.bytes) sz.bytes]
  | .stnpSimd sz _vt1 _vt2 rn offset =>
    let ea := rb.readReg64 rn + offset
    some [.memWrite ea sz.bytes, .memWrite (ea + BitVec.ofNat 64 sz.bytes) sz.bytes]
  | _ => none

private theorem instrSupportedBy_of_evalMemReadEff? {pc : BitVec 64} {inst : Instr}
    {rb : MachineRegs} {effs : List Effect}
    (heff : evalMemReadEff? pc inst rb = some effs) (cpu : CpuProfile) :
    instrSupportedBy cpu inst = true := by
  cases inst <;> first | rfl | cases heff

private theorem instrSupportedBy_of_evalMemWriteEff? {inst : Instr}
    {rb : MachineRegs} {effs : List Effect}
    (heff : evalMemWriteEff? inst rb = some effs) (cpu : CpuProfile) :
    instrSupportedBy cpu inst = true := by
  cases inst <;> first | rfl | cases heff

private theorem memWidth_bytes_pos (sz : MemWidth) : 0 < sz.bytes := by
  cases sz <;> decide

private theorem simdMemSize_bytes_pos (sz : SimdMemSize) : 0 < sz.bytes := by
  cases sz <;> decide

private theorem evalMemReadEff?_sound {pc ea : BitVec 64} {inst : Instr} {rb : MachineRegs}
    {width : Nat} {effs : List Effect} {s s' : State}
    (hpc : s.pc = pc) (hrb : MachineRegs.ofState s = rb)
    (hva : UserVaMappedMem s.mem)
    (hsp : checkMemSPAligned inst rb = true)
    (had : evalMemReadAddr? pc inst rb = some (ea, width))
    (heff : evalMemReadEff? pc inst rb = some effs)
    (hcan : s.mem.canRead ea width = true) :
    instEffectsBase s s' inst = effs ∧
    memAccessBytes effs = width ∧
    syscallTrace effs = [] ∧
    ctTrace? effs = some effs ∧
    inst ≠ .system false 0#16 := by
  subst hrb
  cases inst with
  | ldr w sz signed rt addr =>
    dsimp only [evalMemReadAddr?] at had; injection had with hp; rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
    dsimp only [evalMemReadEff?] at heff; injection heff with he; subst he
    have hsp' : checkAddrSPAligned s addr = true := by rwa [← checkAddrSPAlignedPure_ofState]
    have hea : (evalAddrMode s addr).1 = (evalAddrModePure (MachineRegs.ofState s) addr).1 :=
      congrArg Prod.fst (evalAddrModePure_ofState s addr).symm
    have hu := untagDataAddr_eq_of_canReadMem s hva (memWidth_bytes_pos sz) hcan
    refine ⟨?_, by simp [memAccessBytes], rfl, rfl, by intro h; cases h⟩
    change (if !checkAddrSPAligned s addr then ([] : List Effect)
      else let ea' := s.untagDataAddr (evalAddrMode s addr).1;
        if s.mem.canRead ea' sz.bytes then [.memRead ea' sz.bytes] else []) = _
    rw [hsp']; dsimp only; rw [hea, hu, hcan]; rfl
  | ldrLit w signed rt offset =>
    dsimp only [evalMemReadAddr?] at had; injection had with hp; rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
    dsimp only [evalMemReadEff?] at heff; injection heff with he; subst he
    have hu := untagDataAddr_eq_of_canReadMem s hva (memWidth_bytes_pos _) hcan
    refine ⟨?_, by simp [memAccessBytes], rfl, rfl, by intro h; cases h⟩
    change (let sz : MemWidth := if signed then .W32 else (w : MemWidth)
      let ea' := s.untagDataAddr (s.pc + offset);
      if s.mem.canRead ea' sz.bytes then ([.memRead ea' sz.bytes] : List Effect) else []) = _
    dsimp only; rw [hpc, hu, hcan]; rfl
  | ldp w signed rt1 rt2 addr =>
    dsimp only [evalMemReadAddr?] at had; injection had with hp; rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
    dsimp only [evalMemReadEff?] at heff; injection heff with he; subst he
    have hsp' : checkAddrSPAligned s addr = true := by rwa [← checkAddrSPAlignedPure_ofState]
    have hea : (evalAddrMode s addr).1 = (evalAddrModePure (MachineRegs.ofState s) addr).1 :=
      congrArg Prod.fst (evalAddrModePure_ofState s addr).symm
    have hbase : instEffectsBase s s' (.ldp w signed rt1 rt2 addr) =
        if !checkAddrSPAligned s addr then ([] : List Effect)
        else
          let rawEa := (evalAddrMode s addr).1; let sz := pairMemWidth w signed
          let step := BitVec.ofNat 64 sz.bytes
          let ea1 := s.untagDataAddr rawEa; let ea2 := s.untagDataAddr (rawEa + step)
          if s.mem.canRead ea1 sz.bytes && s.mem.canRead ea2 sz.bytes then
            [.memRead ea1 sz.bytes, .memRead ea2 sz.bytes]
          else [] := rfl
    cases signed <;> cases w <;>
    · obtain ⟨hc1, hc2⟩ := canRead_split hcan
      simp only [Bool.false_eq_true, ↓reduceIte, MemWidth.bytes] at hc1 hc2
      have hu1 := untagDataAddr_eq_of_canReadMem s hva (by decide) hc1
      have hu2 := untagDataAddr_eq_of_canReadMem s hva (by decide) hc2
      refine ⟨?_, by simp [memAccessBytes, pairMemWidth, MemWidth.bytes], rfl, rfl, by intro h; cases h⟩
      rw [hbase, hsp']
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, pairMemWidth, MemWidth.bytes]
      rw [hea, hu1, hu2, hc1, hc2]; rfl
  | ldnp sz rn rt rt2 offset =>
    dsimp only [evalMemReadAddr?] at had; injection had with hp; rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
    dsimp only [evalMemReadEff?] at heff; injection heff with he; subst he
    have hsp' : checkAddrSPAligned s (.Offset rn offset) = true := by
      have h1 : checkRegSPAligned s rn = true := by rwa [← checkRegSPAlignedPure_ofState]
      exact h1
    cases sz with
    | X64 =>
      obtain ⟨hc1, hc2⟩ := canRead_split hcan
      simp only [MemWidth.bytes, MachineRegs.readReg64_ofState] at hc1 hc2
      have hu1 := untagDataAddr_eq_of_canReadMem s hva (by decide) hc1
      have hu2 := untagDataAddr_eq_of_canReadMem s hva (by decide) hc2
      refine ⟨?_, by simp [memAccessBytes, MemWidth.bytes], rfl, rfl, by intro h; cases h⟩
      change (if !checkAddrSPAligned s (.Offset rn offset) then ([] : List Effect)
        else
          let rawEa := (evalAddrMode s (.Offset rn offset)).1
          let ea1 := s.untagDataAddr rawEa; let ea2 := s.untagDataAddr (rawEa + 8#64)
          if s.mem.canRead ea1 8 && s.mem.canRead ea2 8 then
            [.memRead ea1 8, .memRead ea2 8] else []) = _
      rw [hsp']; dsimp only [evalAddrMode]; rw [hu1, hu2, hc1, hc2, MachineRegs.readReg64_ofState]; rfl
    | B8 | H16 | W32 =>
      obtain ⟨hc1, hc2⟩ := canRead_split hcan
      simp only [MemWidth.bytes, MachineRegs.readReg64_ofState] at hc1 hc2
      have hu1 := untagDataAddr_eq_of_canReadMem s hva (by decide) hc1
      have hu2 := untagDataAddr_eq_of_canReadMem s hva (by decide) hc2
      refine ⟨?_, by simp [memAccessBytes, MemWidth.bytes], rfl, rfl, by intro h; cases h⟩
      change (if !checkAddrSPAligned s (.Offset rn offset) then ([] : List Effect)
        else
          let rawEa := (evalAddrMode s (.Offset rn offset)).1
          let ea1 := s.untagDataAddr rawEa; let ea2 := s.untagDataAddr (rawEa + 4#64)
          if s.mem.canRead ea1 4 && s.mem.canRead ea2 4 then
            [.memRead ea1 4, .memRead ea2 4] else []) = _
      rw [hsp']; dsimp only [evalAddrMode]; rw [hu1, hu2, hc1, hc2, MachineRegs.readReg64_ofState]; rfl
  | ldrSimd sz vt addr =>
    dsimp only [evalMemReadAddr?] at had; injection had with hp; rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
    dsimp only [evalMemReadEff?] at heff; injection heff with he; subst he
    have hsp' : checkAddrSPAligned s addr = true := by rwa [← checkAddrSPAlignedPure_ofState]
    have hea : (evalAddrMode s addr).1 = (evalAddrModePure (MachineRegs.ofState s) addr).1 :=
      congrArg Prod.fst (evalAddrModePure_ofState s addr).symm
    have hu := untagDataAddr_eq_of_canReadMem s hva (simdMemSize_bytes_pos sz) hcan
    refine ⟨?_, by simp [memAccessBytes], rfl, rfl, by intro h; cases h⟩
    change (if !checkAddrSPAligned s addr then ([] : List Effect)
      else let ea' := s.untagDataAddr (evalAddrMode s addr).1;
        if s.mem.canRead ea' sz.bytes then [.memRead ea' sz.bytes] else []) = _
    rw [hsp']; dsimp only; rw [hea, hu, hcan]; rfl
  | ldrSimdLit sz vt offset =>
    dsimp only [evalMemReadAddr?] at had; injection had with hp; rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
    dsimp only [evalMemReadEff?] at heff; injection heff with he; subst he
    have hu := untagDataAddr_eq_of_canReadMem s hva (simdMemSize_bytes_pos sz) hcan
    refine ⟨?_, by simp [memAccessBytes], rfl, rfl, by intro h; cases h⟩
    change (let ea' := s.untagDataAddr (s.pc + offset);
      if s.mem.canRead ea' sz.bytes then ([.memRead ea' sz.bytes] : List Effect) else []) = _
    dsimp only; rw [hpc, hu, hcan]; rfl
  | ldpSimd sz vt1 vt2 addr =>
    dsimp only [evalMemReadAddr?] at had; injection had with hp; rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
    dsimp only [evalMemReadEff?] at heff; injection heff with he; subst he
    have hsp' : checkAddrSPAligned s addr = true := by rwa [← checkAddrSPAlignedPure_ofState]
    have hea : (evalAddrMode s addr).1 = (evalAddrModePure (MachineRegs.ofState s) addr).1 :=
      congrArg Prod.fst (evalAddrModePure_ofState s addr).symm
    obtain ⟨hc1, hc2⟩ := canRead_split hcan
    have hu1 := untagDataAddr_eq_of_canReadMem s hva (simdMemSize_bytes_pos sz) hc1
    have hu2 := untagDataAddr_eq_of_canReadMem s hva (simdMemSize_bytes_pos sz) hc2
    refine ⟨?_, by simp [memAccessBytes], rfl, rfl, by intro h; cases h⟩
    change (if !checkAddrSPAligned s addr then ([] : List Effect)
      else
        let rawEa := (evalAddrMode s addr).1; let step := BitVec.ofNat 64 sz.bytes
        let ea1 := s.untagDataAddr rawEa; let ea2 := s.untagDataAddr (rawEa + step)
        if s.mem.canRead ea1 sz.bytes && s.mem.canRead ea2 sz.bytes then
          [.memRead ea1 sz.bytes, .memRead ea2 sz.bytes]
        else []) = _
    rw [hsp']; dsimp only; rw [hea, hu1, hu2, hc1, hc2]; rfl
  | ldnpSimd sz vt1 vt2 rn offset =>
    dsimp only [evalMemReadAddr?] at had; injection had with hp; rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
    dsimp only [evalMemReadEff?] at heff; injection heff with he; subst he
    have hsp' : checkRegSPAligned s rn = true := by rwa [← checkRegSPAlignedPure_ofState]
    obtain ⟨hc1, hc2⟩ := canRead_split hcan
    simp only [MachineRegs.readReg64_ofState] at hc1 hc2
    have hu1 := untagDataAddr_eq_of_canReadMem s hva (simdMemSize_bytes_pos sz) hc1
    have hu2 := untagDataAddr_eq_of_canReadMem s hva (simdMemSize_bytes_pos sz) hc2
    refine ⟨?_, by simp [memAccessBytes], rfl, rfl, by intro h; cases h⟩
    change (if !checkRegSPAligned s rn then ([] : List Effect)
      else
        let rawEa := s.readReg64 rn + offset; let step := BitVec.ofNat 64 sz.bytes
        let ea1 := s.untagDataAddr rawEa; let ea2 := s.untagDataAddr (rawEa + step)
        if s.mem.canRead ea1 sz.bytes && s.mem.canRead ea2 sz.bytes then
          [.memRead ea1 sz.bytes, .memRead ea2 sz.bytes]
        else []) = _
    rw [hsp']; dsimp only; rw [hu1, hu2, hc1, hc2, MachineRegs.readReg64_ofState]; rfl
  | _ => cases heff

private theorem evalMemWriteEff?_sound {pc ea nextPc : BitVec 64} {inst : Instr}
    {rb rb' : MachineRegs} {newBs : List (BitVec 8)} {effs : List Effect} {s s' : State}
    (hrb : MachineRegs.ofState s = rb)
    (hva : UserVaMappedMem s.mem)
    (hsp : checkMemSPAligned inst rb = true)
    (heval : evalMemWrite? pc inst rb = some (ea, newBs, nextPc, rb'))
    (heff : evalMemWriteEff? inst rb = some effs)
    (hcan : s.mem.canWrite ea newBs.length = true) :
    instEffectsBase s s' inst = effs ∧
    memAccessBytes effs = newBs.length ∧
    syscallTrace effs = [] ∧
    ctTrace? effs = some effs ∧
    isDitCovered inst = true ∧
    inst ≠ .system false 0#16 := by
  subst hrb
  cases inst with
  | str sz rt addr =>
    dsimp only [evalMemWrite?] at heval; injection heval with hp; rcases hp with ⟨⟩
    dsimp only [evalMemWriteEff?] at heff; injection heff with he; subst he
    have hsp' : checkAddrSPAligned s addr = true := by rwa [← checkAddrSPAlignedPure_ofState]
    have hea : (evalAddrMode s addr).1 = (evalAddrModePure (MachineRegs.ofState s) addr).1 :=
      congrArg Prod.fst (evalAddrModePure_ofState s addr).symm
    have hlen : (encodeMemSizedPure sz ((MachineRegs.ofState s).readReg64 rt)).length = sz.bytes :=
      length_encodeMemSizedPure _ _
    rw [hlen] at hcan
    have hu := untagDataAddr_eq_of_canWriteMem s hva (memWidth_bytes_pos sz) hcan
    refine ⟨?_, by rw [hlen]; simp [memAccessBytes], rfl, rfl, rfl, by intro h; cases h⟩
    change (if !checkAddrSPAligned s addr then ([] : List Effect)
      else let ea' := s.untagDataAddr (evalAddrMode s addr).1;
        if s.mem.canWrite ea' sz.bytes then [.memWrite ea' sz.bytes] else []) = _
    rw [hsp']; dsimp only; rw [hea, hu, hcan]; rfl
  | stp w rt1 rt2 addr =>
    dsimp only [evalMemWrite?] at heval; injection heval with hp; rcases hp with ⟨⟩
    dsimp only [evalMemWriteEff?] at heff; injection heff with he; subst he
    have hsp' : checkAddrSPAligned s addr = true := by rwa [← checkAddrSPAlignedPure_ofState]
    have hea : (evalAddrMode s addr).1 = (evalAddrModePure (MachineRegs.ofState s) addr).1 :=
      congrArg Prod.fst (evalAddrModePure_ofState s addr).symm
    have hbase : instEffectsBase s s' (.stp w rt1 rt2 addr) =
        if !checkAddrSPAligned s addr then ([] : List Effect)
        else
          let rawEa := (evalAddrMode s addr).1; let sz := pairMemWidth w false
          let step := BitVec.ofNat 64 sz.bytes
          let ea1 := s.untagDataAddr rawEa; let ea2 := s.untagDataAddr (rawEa + step)
          if s.mem.canWrite ea1 sz.bytes && s.mem.canWrite ea2 sz.bytes then
            [.memWrite ea1 sz.bytes, .memWrite ea2 sz.bytes]
          else [] := rfl
    cases w <;>
    · rw [List.length_append, length_encodeMemSizedPure, length_encodeMemSizedPure] at hcan
      obtain ⟨hc1, hc2⟩ := canWrite_split hcan
      simp only [MemWidth.bytes] at hc1 hc2
      have hu1 := untagDataAddr_eq_of_canWriteMem s hva (by decide) hc1
      have hu2 := untagDataAddr_eq_of_canWriteMem s hva (by decide) hc2
      refine ⟨?_, by simp [memAccessBytes, length_encodeMemSizedPure, pairMemWidth, MemWidth.bytes],
        rfl, rfl, rfl, by intro h; cases h⟩
      rw [hbase, hsp']
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, pairMemWidth, MemWidth.bytes]
      rw [hea, hu1, hu2, hc1, hc2]; rfl
  | stnp sz rn rt rt2 offset =>
    dsimp only [evalMemWrite?] at heval; injection heval with hp; rcases hp with ⟨⟩
    dsimp only [evalMemWriteEff?] at heff; injection heff with he; subst he
    have hsp' : checkAddrSPAligned s (.Offset rn offset) = true := by
      have h1 : checkRegSPAligned s rn = true := by rwa [← checkRegSPAlignedPure_ofState]
      exact h1
    cases sz with
    | X64 =>
      rw [List.length_append, length_encodeMemSizedPure, length_encodeMemSizedPure] at hcan
      obtain ⟨hc1, hc2⟩ := canWrite_split hcan
      simp only [MemWidth.bytes, MachineRegs.readReg64_ofState] at hc1 hc2
      have hu1 := untagDataAddr_eq_of_canWriteMem s hva (by decide) hc1
      have hu2 := untagDataAddr_eq_of_canWriteMem s hva (by decide) hc2
      refine ⟨?_, by simp [memAccessBytes, length_encodeMemSizedPure, MemWidth.bytes],
        rfl, rfl, rfl, by intro h; cases h⟩
      change (if !checkAddrSPAligned s (.Offset rn offset) then ([] : List Effect)
        else
          let rawEa := (evalAddrMode s (.Offset rn offset)).1
          let ea1 := s.untagDataAddr rawEa; let ea2 := s.untagDataAddr (rawEa + 8#64)
          if s.mem.canWrite ea1 8 && s.mem.canWrite ea2 8 then
            [.memWrite ea1 8, .memWrite ea2 8] else []) = _
      rw [hsp']; dsimp only [evalAddrMode]; rw [hu1, hu2, hc1, hc2, MachineRegs.readReg64_ofState]; rfl
    | B8 | H16 | W32 =>
      rw [List.length_append, length_encodeMemSizedPure, length_encodeMemSizedPure] at hcan
      obtain ⟨hc1, hc2⟩ := canWrite_split hcan
      simp only [MemWidth.bytes, MachineRegs.readReg64_ofState] at hc1 hc2
      have hu1 := untagDataAddr_eq_of_canWriteMem s hva (by decide) hc1
      have hu2 := untagDataAddr_eq_of_canWriteMem s hva (by decide) hc2
      refine ⟨?_, by simp [memAccessBytes, length_encodeMemSizedPure, MemWidth.bytes],
        rfl, rfl, rfl, by intro h; cases h⟩
      change (if !checkAddrSPAligned s (.Offset rn offset) then ([] : List Effect)
        else
          let rawEa := (evalAddrMode s (.Offset rn offset)).1
          let ea1 := s.untagDataAddr rawEa; let ea2 := s.untagDataAddr (rawEa + 4#64)
          if s.mem.canWrite ea1 4 && s.mem.canWrite ea2 4 then
            [.memWrite ea1 4, .memWrite ea2 4] else []) = _
      rw [hsp']; dsimp only [evalAddrMode]; rw [hu1, hu2, hc1, hc2, MachineRegs.readReg64_ofState]; rfl
  | strSimd sz vt addr =>
    dsimp only [evalMemWrite?] at heval; injection heval with hp; rcases hp with ⟨⟩
    dsimp only [evalMemWriteEff?] at heff; injection heff with he; subst he
    have hsp' : checkAddrSPAligned s addr = true := by rwa [← checkAddrSPAlignedPure_ofState]
    have hea : (evalAddrMode s addr).1 = (evalAddrModePure (MachineRegs.ofState s) addr).1 :=
      congrArg Prod.fst (evalAddrModePure_ofState s addr).symm
    have hlen : (encodeSimdSizedPure sz ((MachineRegs.ofState s).readVReg128 vt)).length = sz.bytes :=
      length_encodeSimdSizedPure _ _
    rw [hlen] at hcan
    have hu := untagDataAddr_eq_of_canWriteMem s hva (simdMemSize_bytes_pos sz) hcan
    refine ⟨?_, by rw [hlen]; simp [memAccessBytes], rfl, rfl, rfl, by intro h; cases h⟩
    change (if !checkAddrSPAligned s addr then ([] : List Effect)
      else let ea' := s.untagDataAddr (evalAddrMode s addr).1;
        if s.mem.canWrite ea' sz.bytes then [.memWrite ea' sz.bytes] else []) = _
    rw [hsp']; dsimp only; rw [hea, hu, hcan]; rfl
  | stpSimd sz vt1 vt2 addr =>
    dsimp only [evalMemWrite?] at heval; injection heval with hp; rcases hp with ⟨⟩
    dsimp only [evalMemWriteEff?] at heff; injection heff with he; subst he
    have hsp' : checkAddrSPAligned s addr = true := by rwa [← checkAddrSPAlignedPure_ofState]
    have hea : (evalAddrMode s addr).1 = (evalAddrModePure (MachineRegs.ofState s) addr).1 :=
      congrArg Prod.fst (evalAddrModePure_ofState s addr).symm
    have hlen :
        (encodeSimdSizedPure sz ((MachineRegs.ofState s).readVReg128 vt1) ++
         encodeSimdSizedPure sz ((MachineRegs.ofState s).readVReg128 vt2)).length =
        sz.bytes + sz.bytes := by
      simp [length_encodeSimdSizedPure]
    rw [hlen] at hcan
    obtain ⟨hc1, hc2⟩ := canWrite_split hcan
    have hu1 := untagDataAddr_eq_of_canWriteMem s hva (simdMemSize_bytes_pos sz) hc1
    have hu2 := untagDataAddr_eq_of_canWriteMem s hva (simdMemSize_bytes_pos sz) hc2
    refine ⟨?_, by rw [hlen]; simp [memAccessBytes], rfl, rfl, rfl, by intro h; cases h⟩
    change (if !checkAddrSPAligned s addr then ([] : List Effect)
      else
        let rawEa := (evalAddrMode s addr).1; let step := BitVec.ofNat 64 sz.bytes
        let ea1 := s.untagDataAddr rawEa; let ea2 := s.untagDataAddr (rawEa + step)
        if s.mem.canWrite ea1 sz.bytes && s.mem.canWrite ea2 sz.bytes then
          [.memWrite ea1 sz.bytes, .memWrite ea2 sz.bytes]
        else []) = _
    rw [hsp']; dsimp only; rw [hea, hu1, hu2, hc1, hc2]; rfl
  | stnpSimd sz vt1 vt2 rn offset =>
    dsimp only [evalMemWrite?] at heval; injection heval with hp; rcases hp with ⟨⟩
    dsimp only [evalMemWriteEff?] at heff; injection heff with he; subst he
    have hsp' : checkRegSPAligned s rn = true := by rwa [← checkRegSPAlignedPure_ofState]
    have hlen :
        (encodeSimdSizedPure sz ((MachineRegs.ofState s).readVReg128 vt1) ++
         encodeSimdSizedPure sz ((MachineRegs.ofState s).readVReg128 vt2)).length =
        sz.bytes + sz.bytes := by
      simp [length_encodeSimdSizedPure]
    rw [hlen] at hcan
    obtain ⟨hc1, hc2⟩ := canWrite_split hcan
    simp only [MachineRegs.readReg64_ofState] at hc1 hc2
    have hu1 := untagDataAddr_eq_of_canWriteMem s hva (simdMemSize_bytes_pos sz) hc1
    have hu2 := untagDataAddr_eq_of_canWriteMem s hva (simdMemSize_bytes_pos sz) hc2
    refine ⟨?_, by rw [hlen]; simp [memAccessBytes], rfl, rfl, rfl, by intro h; cases h⟩
    change (if !checkRegSPAligned s rn then ([] : List Effect)
      else
        let rawEa := s.readReg64 rn + offset; let step := BitVec.ofNat 64 sz.bytes
        let ea1 := s.untagDataAddr rawEa; let ea2 := s.untagDataAddr (rawEa + step)
        if s.mem.canWrite ea1 sz.bytes && s.mem.canWrite ea2 sz.bytes then
          [.memWrite ea1 sz.bytes, .memWrite ea2 sz.bytes]
        else []) = _
    rw [hsp']; dsimp only; rw [hu1, hu2, hc1, hc2, MachineRegs.readReg64_ofState]; rfl
  | _ => cases heff

/-- CT + exact memory-credit step for ANY `FEAT_DIT`-covered scalar, pair, or SIMD load under
    `PSTATE.DIT = 1` (excludes non-DIT literal loads `LDR`/`LDRSW` literal). -/
theorem step_mem_read_ct_spend {onExit : ProcessOutcome → List Effect → Prop}
    {pc nextPc ea : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {dq dqDit : Dfrac} {width : Nat} {bs : List (BitVec 8)} {ct0 effs : List Effect}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hsp : checkMemSPAligned inst rb = true)
    (had : evalMemReadAddr? pc inst rb = some (ea, width))
    (hlen : bs.length = width)
    (hfin : evalMemReadFinish? pc inst rb bs = some (nextPc, rb'))
    (heff : evalMemReadEff? pc inst rb = some effs)
    (hditCov : isDitCovered inst = true := by decide) :
    ReachesEffAt onExit pc
      (codeAt pc (leBytes32 word) ∗
        (effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn dqDit true ∗ memCredits width) ∗
        (regsOwn rb ∗ ptsTo ea dq bs))
      nextPc
      ((effectsIgnored ∗ ctTraceOwn (ct0 ++ (.pc pc :: effs)) ∗ ditOwn dqDit true ∗ memSpent width) ∗
        (regsOwn rb' ∗ ptsTo ea dq bs)) := by
  have hnotSvc : inst ≠ .system false 0#16 := by intro h; subst h; cases heff
  have hdet : isDetPureInst inst = true := by unfold isDetPureInst; split <;> first | rfl | cases heff
  have hnm : isMovprfxInst inst = false := by unfold isMovprfxInst; split <;> first | rfl | cases heff
  have hnotLdxr : isExclLoadInst inst = false := by unfold isExclLoadInst; split <;> first | rfl | cases heff
  refine ReachesEff.step_mem_read_eff_va halign hdec
    (EffStep.ct_spend (Pdelta := fun d =>
        d = .pc pc :: effs ∧ ctTrace? effs = some effs ∧ syscallTrace effs = [] ∧ memAccessBytes effs = width)
      (fun _ ⟨hd, hct, _, _⟩ => by rw [hd, ctTrace?_cons, hct]; rfl)
      (fun _ ⟨hd, _, hsy, _⟩ => by rw [hd]; exact hsy)
      (fun _ ⟨hd, _, _, hm⟩ => by rw [hd, memAccessBytes_cons, memAccessBytes_pc, Nat.zero_add, hm]))
    ?_ hnotSvc hdet hnm hnotLdxr
  intro s hrun hpc hrb hdit hva _hfpcr hcan _hbytes hread8
  have hst := evalMemRead_evalInst_eq hpc hrb hva hsp had hlen hfin hcan hread8
    (instrSupportedBy_of_evalMemReadEff? heff s.cpu)
  have hcan' : s.mem.canRead ea width = true := hlen ▸ hcan
  obtain ⟨hbase, hm, hsy, hct, _⟩ := evalMemReadEff?_sound hpc hrb hva hsp had heff hcan'
  have hie : instEffects s (execInstPure inst s) inst = effs := by
    unfold instEffects; rw [hbase, hdit, hditCov]; rfl
  dsimp only
  refine ⟨by rw [hst]; exact hrun, by rw [hst]; rfl,
    by rw [hst]; exact MachineRegs.ofState_applyToState _ _,
    ⟨by rw [hie], hct, hsy, hm⟩,
    by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl,
    by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl,
    by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl,
    by rw [hst]; rfl, by rw [hst]; rfl⟩

/-- Memory-bound-only step for ANY scalar, literal, pair, or SIMD load (zero `ditOwn` needed!). -/
theorem step_mem_read_mem_spend {onExit : ProcessOutcome → List Effect → Prop}
    {pc nextPc ea : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {dq : Dfrac} {width : Nat} {bs : List (BitVec 8)} {effs : List Effect}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hsp : checkMemSPAligned inst rb = true)
    (had : evalMemReadAddr? pc inst rb = some (ea, width))
    (hlen : bs.length = width)
    (hfin : evalMemReadFinish? pc inst rb bs = some (nextPc, rb'))
    (heff : evalMemReadEff? pc inst rb = some effs) :
    ReachesEffAt onExit pc
      (codeAt pc (leBytes32 word) ∗
        (effectsIgnored ∗ ctTraceIgnored ∗ memCredits width) ∗
        (regsOwn rb ∗ ptsTo ea dq bs))
      nextPc
      ((effectsIgnored ∗ ctTraceIgnored ∗ memSpent width) ∗
        (regsOwn rb' ∗ ptsTo ea dq bs)) := by
  have hnotSvc : inst ≠ .system false 0#16 := by intro h; subst h; cases heff
  have hdet : isDetPureInst inst = true := by unfold isDetPureInst; split <;> first | rfl | cases heff
  have hnm : isMovprfxInst inst = false := by unfold isMovprfxInst; split <;> first | rfl | cases heff
  have hnotLdxr : isExclLoadInst inst = false := by unfold isExclLoadInst; split <;> first | rfl | cases heff
  refine ReachesEff.step_mem_read_eff_va halign hdec
    (EffStep.mem_spend (Pdelta := fun d => syscallTrace d = [] ∧ memAccessBytes d = width)
      (fun _ h => h.1) (fun _ h => h.2))
    ?_ hnotSvc hdet hnm hnotLdxr
  intro s hrun hpc hrb _ hva _hfpcr hcan _hbytes hread8
  have hst := evalMemRead_evalInst_eq hpc hrb hva hsp had hlen hfin hcan hread8
    (instrSupportedBy_of_evalMemReadEff? heff s.cpu)
  have hcan' : s.mem.canRead ea width = true := hlen ▸ hcan
  obtain ⟨hbase, hm, hsy, _, _⟩ := evalMemReadEff?_sound hpc hrb hva hsp had heff hcan'
  have hm_ie : memAccessBytes (instEffects s (execInstPure inst s) inst) = width := by
    unfold instEffects
    cases (s.dit && isDitCovered inst)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases nonDitDataVals s (execInstPure inst s) inst (instEffectsBase s (execInstPure inst s) inst) with
      | nil => rw [hbase, hm]
      | cons v vs => rw [memAccessBytes_append, hbase, hm]; simp [memAccessBytes]
    · simp only [↓reduceIte, hbase, hm]
  have hsy_ie : syscallTrace (instEffects s (execInstPure inst s) inst) = [] := by
    unfold instEffects
    cases (s.dit && isDitCovered inst)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases nonDitDataVals s (execInstPure inst s) inst (instEffectsBase s (execInstPure inst s) inst) with
      | nil => rw [hbase, hsy]
      | cons v vs => rw [syscallTrace_append, hbase, hsy]; rfl
    · simp only [↓reduceIte, hbase, hsy]
  dsimp only
  refine ⟨by rw [hst]; exact hrun, by rw [hst]; rfl,
    by rw [hst]; exact MachineRegs.ofState_applyToState _ _,
    ⟨hsy_ie, by rw [memAccessBytes_cons, memAccessBytes_pc, Nat.zero_add, hm_ie]⟩,
    by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl,
    by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl,
    by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl,
    by rw [hst]; rfl, by rw [hst]; rfl⟩

/-- CT + exact memory-credit step for ANY `FEAT_DIT`-covered pair load (`LDP`) over two adjacent
    byte ranges with independent fractional permissions `dq1` and `dq2`. -/
theorem step_mem_read_pair_ct_spend {onExit : ProcessOutcome → List Effect → Prop}
    {pc nextPc ea : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {dq1 dq2 dqDit : Dfrac} {width : Nat} {bs1 bs2 : List (BitVec 8)} {ct0 effs : List Effect}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hsp : checkMemSPAligned inst rb = true)
    (had : evalMemReadAddr? pc inst rb = some (ea, width))
    (hlen : (bs1 ++ bs2).length = width)
    (hfin : evalMemReadFinish? pc inst rb (bs1 ++ bs2) = some (nextPc, rb'))
    (heff : evalMemReadEff? pc inst rb = some effs)
    (hditCov : isDitCovered inst = true := by decide) :
    ReachesEffAt onExit pc
      (codeAt pc (leBytes32 word) ∗
        (effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn dqDit true ∗ memCredits width) ∗
        (regsOwn rb ∗ ptsTo ea dq1 bs1 ∗ ptsTo (ea + BitVec.ofNat 64 bs1.length) dq2 bs2))
      nextPc
      ((effectsIgnored ∗ ctTraceOwn (ct0 ++ (.pc pc :: effs)) ∗ ditOwn dqDit true ∗ memSpent width) ∗
        (regsOwn rb' ∗ ptsTo ea dq1 bs1 ∗ ptsTo (ea + BitVec.ofNat 64 bs1.length) dq2 bs2)) := by
  have hnotSvc : inst ≠ .system false 0#16 := by intro h; subst h; cases heff
  have hdet : isDetPureInst inst = true := by unfold isDetPureInst; split <;> first | rfl | cases heff
  have hnm : isMovprfxInst inst = false := by unfold isMovprfxInst; split <;> first | rfl | cases heff
  have hnotLdxr : isExclLoadInst inst = false := by unfold isExclLoadInst; split <;> first | rfl | cases heff
  refine ReachesEff.step_mem_read_pair_eff_va halign hdec
    (EffStep.ct_spend (Pdelta := fun d =>
        d = .pc pc :: effs ∧ ctTrace? effs = some effs ∧ syscallTrace effs = [] ∧ memAccessBytes effs = width)
      (fun _ ⟨hd, hct, _, _⟩ => by rw [hd, ctTrace?_cons, hct]; rfl)
      (fun _ ⟨hd, _, hsy, _⟩ => by rw [hd]; exact hsy)
      (fun _ ⟨hd, _, _, hm⟩ => by rw [hd, memAccessBytes_cons, memAccessBytes_pc, Nat.zero_add, hm]))
    ?_ hnotSvc hdet hnm hnotLdxr
  intro s hrun hpc hrb hdit hva _hfpcr hcan _hbytes hread8
  have hst := evalMemRead_evalInst_eq hpc hrb hva hsp had hlen hfin hcan hread8
    (instrSupportedBy_of_evalMemReadEff? heff s.cpu)
  have hcan' : s.mem.canRead ea width = true := hlen ▸ hcan
  obtain ⟨hbase, hm, hsy, hct, _⟩ := evalMemReadEff?_sound hpc hrb hva hsp had heff hcan'
  have hie : instEffects s (execInstPure inst s) inst = effs := by
    unfold instEffects; rw [hbase, hdit, hditCov]; rfl
  dsimp only
  refine ⟨by rw [hst]; exact hrun, by rw [hst]; rfl,
    by rw [hst]; exact MachineRegs.ofState_applyToState _ _,
    ⟨by rw [hie], hct, hsy, hm⟩,
    by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl,
    by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl,
    by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl,
    by rw [hst]; rfl, by rw [hst]; rfl⟩

/-- Memory-bound-only step for ANY pair load (`LDP`) over two adjacent byte ranges with independent
    fractional permissions `dq1` and `dq2` (zero `ditOwn` needed). -/
theorem step_mem_read_pair_mem_spend {onExit : ProcessOutcome → List Effect → Prop}
    {pc nextPc ea : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {dq1 dq2 : Dfrac} {width : Nat} {bs1 bs2 : List (BitVec 8)} {effs : List Effect}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hsp : checkMemSPAligned inst rb = true)
    (had : evalMemReadAddr? pc inst rb = some (ea, width))
    (hlen : (bs1 ++ bs2).length = width)
    (hfin : evalMemReadFinish? pc inst rb (bs1 ++ bs2) = some (nextPc, rb'))
    (heff : evalMemReadEff? pc inst rb = some effs) :
    ReachesEffAt onExit pc
      (codeAt pc (leBytes32 word) ∗
        (effectsIgnored ∗ ctTraceIgnored ∗ memCredits width) ∗
        (regsOwn rb ∗ ptsTo ea dq1 bs1 ∗ ptsTo (ea + BitVec.ofNat 64 bs1.length) dq2 bs2))
      nextPc
      ((effectsIgnored ∗ ctTraceIgnored ∗ memSpent width) ∗
        (regsOwn rb' ∗ ptsTo ea dq1 bs1 ∗ ptsTo (ea + BitVec.ofNat 64 bs1.length) dq2 bs2)) := by
  have hnotSvc : inst ≠ .system false 0#16 := by intro h; subst h; cases heff
  have hdet : isDetPureInst inst = true := by unfold isDetPureInst; split <;> first | rfl | cases heff
  have hnm : isMovprfxInst inst = false := by unfold isMovprfxInst; split <;> first | rfl | cases heff
  have hnotLdxr : isExclLoadInst inst = false := by unfold isExclLoadInst; split <;> first | rfl | cases heff
  refine ReachesEff.step_mem_read_pair_eff_va halign hdec
    (EffStep.mem_spend (Pdelta := fun d => syscallTrace d = [] ∧ memAccessBytes d = width)
      (fun _ h => h.1) (fun _ h => h.2))
    ?_ hnotSvc hdet hnm hnotLdxr
  intro s hrun hpc hrb _ hva _hfpcr hcan _hbytes hread8
  have hst := evalMemRead_evalInst_eq hpc hrb hva hsp had hlen hfin hcan hread8
    (instrSupportedBy_of_evalMemReadEff? heff s.cpu)
  have hcan' : s.mem.canRead ea width = true := hlen ▸ hcan
  obtain ⟨hbase, hm, hsy, _, _⟩ := evalMemReadEff?_sound hpc hrb hva hsp had heff hcan'
  have hm_ie : memAccessBytes (instEffects s (execInstPure inst s) inst) = width := by
    unfold instEffects
    cases (s.dit && isDitCovered inst)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases nonDitDataVals s (execInstPure inst s) inst (instEffectsBase s (execInstPure inst s) inst) with
      | nil => rw [hbase, hm]
      | cons v vs => rw [memAccessBytes_append, hbase, hm]; simp [memAccessBytes]
    · simp only [↓reduceIte, hbase, hm]
  have hsy_ie : syscallTrace (instEffects s (execInstPure inst s) inst) = [] := by
    unfold instEffects
    cases (s.dit && isDitCovered inst)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases nonDitDataVals s (execInstPure inst s) inst (instEffectsBase s (execInstPure inst s) inst) with
      | nil => rw [hbase, hsy]
      | cons v vs => rw [syscallTrace_append, hbase, hsy]; rfl
    · simp only [↓reduceIte, hbase, hsy]
  dsimp only
  refine ⟨by rw [hst]; exact hrun, by rw [hst]; rfl,
    by rw [hst]; exact MachineRegs.ofState_applyToState _ _,
    ⟨hsy_ie, by rw [memAccessBytes_cons, memAccessBytes_pc, Nat.zero_add, hm_ie]⟩,
    by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl,
    by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl,
    by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl,
    by rw [hst]; rfl, by rw [hst]; rfl⟩

/-- `WpAtEff` wrapper around `execAtEff_ptsToWritable_disjoint_wand_extract` for lifting a
    disjoint second store's writable region out of the first store's continuation wand. -/
theorem wpAtEff_ptsToWritable_disjoint_wand_extract
    {onExit : ProcessOutcome → List Effect → Prop}
    {pc ea1 ea2 : BitVec 64} {len1 len2 : Nat} {newBs1 : List (BitVec 8)}
    {R2 Q : SepProp} [SepEffFrag R2] {post : BitVec 64 → SepProp}
    (hlen1 : newBs1.length = len1) (hlen1_le : len1 ≤ 2 ^ 64) (hlen2_le : len2 ≤ 2 ^ 64)
    (hdisj : ∀ a : BitVec 64, (a - ea1).toNat < len1 → ¬ (a - ea2).toNat < len2) :
    (ptsToWritable ea1 len1 ∗
      (ptsTo ea1 .full newBs1 -∗ (R2 ∗ ptsToWritable ea2 len2 ∗ Q)) ∗
      ((ptsToWritable ea1 len1 ∗ R2 ∗ ptsToWritable ea2 len2 ∗ (ptsTo ea1 .full newBs1 -∗ Q)) -∗
        WpAtEff onExit pc post)) ⊢
      WpAtEff onExit pc post := by
  unfold WpAtEff
  refine sepImp_intro ?_
  have h1 :
      ((ptsToWritable ea1 len1 ∗
        (ptsTo ea1 .full newBs1 -∗ (R2 ∗ ptsToWritable ea2 len2 ∗ Q)) ∗
        ((ptsToWritable ea1 len1 ∗ R2 ∗ ptsToWritable ea2 len2 ∗ (ptsTo ea1 .full newBs1 -∗ Q)) -∗
          ((∀ₛ pc', post pc' -∗ ExecAtEff onExit pc') -∗ ExecAtEff onExit pc))) ∗
        (∀ₛ pc', post pc' -∗ ExecAtEff onExit pc')) ⊢
      (ptsToWritable ea1 len1 ∗
        (ptsTo ea1 .full newBs1 -∗ (R2 ∗ ptsToWritable ea2 len2 ∗ Q)) ∗
        ((ptsToWritable ea1 len1 ∗ R2 ∗ ptsToWritable ea2 len2 ∗ (ptsTo ea1 .full newBs1 -∗ Q)) -∗
          ExecAtEff onExit pc)) := by
    refine Entails.trans (by sep_perm) ?_
    refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
    refine sepImp_intro ?_
    have hAssoc :
        (((((ptsToWritable ea1 len1 ∗ R2 ∗ ptsToWritable ea2 len2 ∗ (ptsTo ea1 .full newBs1 -∗ Q)) -∗
            ((∀ₛ pc', post pc' -∗ ExecAtEff onExit pc') -∗ ExecAtEff onExit pc)) ∗
          (∀ₛ pc', post pc' -∗ ExecAtEff onExit pc')) ∗
          (ptsToWritable ea1 len1 ∗ R2 ∗ ptsToWritable ea2 len2 ∗ (ptsTo ea1 .full newBs1 -∗ Q)))) ⊢
        ((((ptsToWritable ea1 len1 ∗ R2 ∗ ptsToWritable ea2 len2 ∗ (ptsTo ea1 .full newBs1 -∗ Q)) -∗
            ((∀ₛ pc', post pc' -∗ ExecAtEff onExit pc') -∗ ExecAtEff onExit pc)) ∗
          (ptsToWritable ea1 len1 ∗ R2 ∗ ptsToWritable ea2 len2 ∗ (ptsTo ea1 .full newBs1 -∗ Q))) ∗
          (∀ₛ pc', post pc' -∗ ExecAtEff onExit pc')) := by sep_perm
    exact Entails.trans hAssoc (Entails.trans (sepConj_mono_left _ (sepImp_elim Entails.rfl)) (sepImp_elim Entails.rfl))
  exact Entails.trans h1 (execAtEff_ptsToWritable_disjoint_wand_extract hlen1 hlen1_le hlen2_le hdisj)

/-- `WpAtEff` wrapper around `execAtEff_ptsToWritable_disjoint_wand_extract_bupd_outer` for lifting
    a disjoint second store's writable region (plus effect bundle `R2`) across an outer `|==>`
    update inside the first store's continuation wand. -/
theorem wpAtEff_ptsToWritable_disjoint_wand_extract_bupd_outer
    {onExit : ProcessOutcome → List Effect → Prop}
    {pc ea1 ea2 : BitVec 64} {len1 len2 : Nat} {newBs1 : List (BitVec 8)}
    {R2 Q : SepProp} [SepEffFrag R2] {post : BitVec 64 → SepProp}
    (hlen1 : newBs1.length = len1) (hlen1_le : len1 ≤ 2 ^ 64) (hlen2_le : len2 ≤ 2 ^ 64)
    (hdisj : ∀ a : BitVec 64, (a - ea1).toNat < len1 → ¬ (a - ea2).toNat < len2) :
    (ptsToWritable ea1 len1 ∗
      (ptsTo ea1 .full newBs1 -∗ |==> (R2 ∗ ptsToWritable ea2 len2 ∗ Q)) ∗
      ((ptsToWritable ea1 len1 ∗ R2 ∗ ptsToWritable ea2 len2 ∗ (ptsTo ea1 .full newBs1 -∗ |==> Q)) -∗
        WpAtEff onExit pc post)) ⊢
      WpAtEff onExit pc post := by
  unfold WpAtEff
  refine sepImp_intro ?_
  have h1 :
      ((ptsToWritable ea1 len1 ∗
        (ptsTo ea1 .full newBs1 -∗ |==> (R2 ∗ ptsToWritable ea2 len2 ∗ Q)) ∗
        ((ptsToWritable ea1 len1 ∗ R2 ∗ ptsToWritable ea2 len2 ∗ (ptsTo ea1 .full newBs1 -∗ |==> Q)) -∗
          ((∀ₛ pc', post pc' -∗ ExecAtEff onExit pc') -∗ ExecAtEff onExit pc))) ∗
        (∀ₛ pc', post pc' -∗ ExecAtEff onExit pc')) ⊢
      (ptsToWritable ea1 len1 ∗
        (ptsTo ea1 .full newBs1 -∗ |==> (R2 ∗ ptsToWritable ea2 len2 ∗ Q)) ∗
        ((ptsToWritable ea1 len1 ∗ R2 ∗ ptsToWritable ea2 len2 ∗ (ptsTo ea1 .full newBs1 -∗ |==> Q)) -∗
          ExecAtEff onExit pc)) := by
    refine Entails.trans (by sep_perm) ?_
    refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
    refine sepImp_intro ?_
    have hAssoc :
        (((((ptsToWritable ea1 len1 ∗ R2 ∗ ptsToWritable ea2 len2 ∗ (ptsTo ea1 .full newBs1 -∗ |==> Q)) -∗
            ((∀ₛ pc', post pc' -∗ ExecAtEff onExit pc') -∗ ExecAtEff onExit pc)) ∗
          (∀ₛ pc', post pc' -∗ ExecAtEff onExit pc')) ∗
          (ptsToWritable ea1 len1 ∗ R2 ∗ ptsToWritable ea2 len2 ∗ (ptsTo ea1 .full newBs1 -∗ |==> Q)))) ⊢
        ((((ptsToWritable ea1 len1 ∗ R2 ∗ ptsToWritable ea2 len2 ∗ (ptsTo ea1 .full newBs1 -∗ |==> Q)) -∗
            ((∀ₛ pc', post pc' -∗ ExecAtEff onExit pc') -∗ ExecAtEff onExit pc)) ∗
          (ptsToWritable ea1 len1 ∗ R2 ∗ ptsToWritable ea2 len2 ∗ (ptsTo ea1 .full newBs1 -∗ |==> Q))) ∗
          (∀ₛ pc', post pc' -∗ ExecAtEff onExit pc')) := by sep_perm
    exact Entails.trans hAssoc (Entails.trans (sepConj_mono_left _ (sepImp_elim Entails.rfl)) (sepImp_elim Entails.rfl))
  exact Entails.trans h1 (execAtEff_ptsToWritable_disjoint_wand_extract_bupd_outer hlen1 hlen1_le hlen2_le hdisj)

/-- `WpAtEff` wrapper around `execAtEff_ptsToWritable_disjoint_wand_extract_bupd` for lifting a
    disjoint second store's writable region across a `|==>` update inside the first store's
    continuation wand. -/
theorem wpAtEff_ptsToWritable_disjoint_wand_extract_bupd
    {onExit : ProcessOutcome → List Effect → Prop}
    {pc ea1 ea2 : BitVec 64} {len1 len2 : Nat} {newBs1 : List (BitVec 8)}
    {R2 Q : SepProp} [SepEffFrag R2] {post : BitVec 64 → SepProp}
    (hlen1 : newBs1.length = len1) (hlen1_le : len1 ≤ 2 ^ 64) (hlen2_le : len2 ≤ 2 ^ 64)
    (hdisj : ∀ a : BitVec 64, (a - ea1).toNat < len1 → ¬ (a - ea2).toNat < len2) :
    (ptsToWritable ea1 len1 ∗
      (ptsTo ea1 .full newBs1 -∗ (R2 ∗ |==> (ptsToWritable ea2 len2 ∗ Q))) ∗
      ((ptsToWritable ea1 len1 ∗ R2 ∗ ptsToWritable ea2 len2 ∗ (ptsTo ea1 .full newBs1 -∗ |==> Q)) -∗
        WpAtEff onExit pc post)) ⊢
      WpAtEff onExit pc post := by
  refine Entails.trans ?_
    (wpAtEff_ptsToWritable_disjoint_wand_extract_bupd_outer (R2 := R2) (Q := Q)
      hlen1 hlen1_le hlen2_le hdisj)
  refine sepConj_mono_right _ (sepConj_mono_left _ (sepImp_mono (Entails.refl _) ?_))
  exact bupd_frame_l R2 (ptsToWritable ea2 len2 ∗ Q)

/-- CT + exact memory-credit step for ANY scalar, pair, or SIMD store onto `ptsTo ea .full oldBs`
    under `PSTATE.DIT = 1`. -/
theorem step_mem_write_ct_spend {onExit : ProcessOutcome → List Effect → Prop}
    {pc nextPc ea : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {dqDit : Dfrac} {oldBs newBs : List (BitVec 8)} {ct0 effs : List Effect}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hsp : checkMemSPAligned inst rb = true)
    (heval : evalMemWrite? pc inst rb = some (ea, newBs, nextPc, rb'))
    (hlen : oldBs.length = newBs.length)
    (heff : evalMemWriteEff? inst rb = some effs) :
    ReachesEffAt onExit pc
      (codeAt pc (leBytes32 word) ∗
        (effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn dqDit true ∗ memCredits newBs.length) ∗
        (regsOwn rb ∗ ptsTo ea .full oldBs))
      nextPc
      ((effectsIgnored ∗ ctTraceOwn (ct0 ++ (.pc pc :: effs)) ∗ ditOwn dqDit true ∗ memSpent newBs.length) ∗
        (regsOwn rb' ∗ ptsTo ea .full newBs)) := by
  have hnotSvc : inst ≠ .system false 0#16 := by intro h; subst h; cases heff
  have hdet : isDetPureInst inst = true := by unfold isDetPureInst; split <;> first | rfl | cases heff
  have hnm : isMovprfxInst inst = false := by unfold isMovprfxInst; split <;> first | rfl | cases heff
  refine ReachesEff.step_mem_write_eff_va halign hdec hlen
    (EffStep.ct_spend (Pdelta := fun d =>
        d = .pc pc :: effs ∧ ctTrace? effs = some effs ∧ syscallTrace effs = [] ∧ memAccessBytes effs = newBs.length)
      (fun _ ⟨hd, hct, _, _⟩ => by rw [hd, ctTrace?_cons, hct]; rfl)
      (fun _ ⟨hd, _, hsy, _⟩ => by rw [hd]; exact hsy)
      (fun _ ⟨hd, _, _, hm⟩ => by rw [hd, memAccessBytes_cons, memAccessBytes_pc, Nat.zero_add, hm]))
    ?_ hnotSvc hdet hnm
  intro s hrun hpc hrb hdit hva _hfpcr hcan
  have hst := evalMemWrite_evalInst_eq hpc hrb hva hsp heval hcan
    (instrSupportedBy_of_evalMemWriteEff? heff s.cpu)
  obtain ⟨hbase, hm, hsy, hct, hditCov, _⟩ := evalMemWriteEff?_sound hrb hva hsp heval heff hcan
  have hie : instEffects s (execInstPure inst s) inst = effs := by
    unfold instEffects; rw [hbase, hdit, hditCov]; rfl
  dsimp only
  refine ⟨by rw [hst]; exact hrun, by rw [hst]; rfl,
    by rw [hst]; exact MachineRegs.ofState_applyToState _ _,
    ⟨by rw [hie], hct, hsy, hm⟩,
    by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl,
    by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl,
    by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl,
    by rw [hst]; rfl, by rw [hst]; rfl⟩

/-- CT + exact memory-credit step for ANY scalar, pair, or SIMD store initializing
    `ptsToUninit ea newBs.length` under `PSTATE.DIT = 1`. -/
theorem step_mem_write_uninit_ct_spend {onExit : ProcessOutcome → List Effect → Prop}
    {pc nextPc ea : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {dqDit : Dfrac} {newBs : List (BitVec 8)} {ct0 effs : List Effect}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hsp : checkMemSPAligned inst rb = true)
    (heval : evalMemWrite? pc inst rb = some (ea, newBs, nextPc, rb'))
    (heff : evalMemWriteEff? inst rb = some effs) :
    ReachesEffAt onExit pc
      (codeAt pc (leBytes32 word) ∗
        (effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn dqDit true ∗ memCredits newBs.length) ∗
        (regsOwn rb ∗ ptsToUninit ea newBs.length))
      nextPc
      ((effectsIgnored ∗ ctTraceOwn (ct0 ++ (.pc pc :: effs)) ∗ ditOwn dqDit true ∗ memSpent newBs.length) ∗
        (regsOwn rb' ∗ ptsTo ea .full newBs)) := by
  have hnotSvc : inst ≠ .system false 0#16 := by intro h; subst h; cases heff
  have hdet : isDetPureInst inst = true := by unfold isDetPureInst; split <;> first | rfl | cases heff
  have hnm : isMovprfxInst inst = false := by unfold isMovprfxInst; split <;> first | rfl | cases heff
  refine ReachesEff.step_mem_write_uninit_eff_va halign hdec
    (EffStep.ct_spend (Pdelta := fun d =>
        d = .pc pc :: effs ∧ ctTrace? effs = some effs ∧ syscallTrace effs = [] ∧ memAccessBytes effs = newBs.length)
      (fun _ ⟨hd, hct, _, _⟩ => by rw [hd, ctTrace?_cons, hct]; rfl)
      (fun _ ⟨hd, _, hsy, _⟩ => by rw [hd]; exact hsy)
      (fun _ ⟨hd, _, _, hm⟩ => by rw [hd, memAccessBytes_cons, memAccessBytes_pc, Nat.zero_add, hm]))
    ?_ hnotSvc hdet hnm
  intro s hrun hpc hrb hdit hva _hfpcr hcan
  have hst := evalMemWrite_evalInst_eq hpc hrb hva hsp heval hcan
    (instrSupportedBy_of_evalMemWriteEff? heff s.cpu)
  obtain ⟨hbase, hm, hsy, hct, hditCov, _⟩ := evalMemWriteEff?_sound hrb hva hsp heval heff hcan
  have hie : instEffects s (execInstPure inst s) inst = effs := by
    unfold instEffects; rw [hbase, hdit, hditCov]; rfl
  dsimp only
  refine ⟨by rw [hst]; exact hrun, by rw [hst]; rfl,
    by rw [hst]; exact MachineRegs.ofState_applyToState _ _,
    ⟨by rw [hie], hct, hsy, hm⟩,
    by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl,
    by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl,
    by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl,
    by rw [hst]; rfl, by rw [hst]; rfl⟩

/-- Memory-bound-only step for ANY scalar, pair, or SIMD store onto `ptsTo ea .full oldBs`
    (zero `ditOwn` needed!). -/
theorem step_mem_write_mem_spend {onExit : ProcessOutcome → List Effect → Prop}
    {pc nextPc ea : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {oldBs newBs : List (BitVec 8)} {effs : List Effect}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hsp : checkMemSPAligned inst rb = true)
    (heval : evalMemWrite? pc inst rb = some (ea, newBs, nextPc, rb'))
    (hlen : oldBs.length = newBs.length)
    (heff : evalMemWriteEff? inst rb = some effs) :
    ReachesEffAt onExit pc
      (codeAt pc (leBytes32 word) ∗
        (effectsIgnored ∗ ctTraceIgnored ∗ memCredits newBs.length) ∗
        (regsOwn rb ∗ ptsTo ea .full oldBs))
      nextPc
      ((effectsIgnored ∗ ctTraceIgnored ∗ memSpent newBs.length) ∗
        (regsOwn rb' ∗ ptsTo ea .full newBs)) := by
  have hnotSvc : inst ≠ .system false 0#16 := by intro h; subst h; cases heff
  have hdet : isDetPureInst inst = true := by unfold isDetPureInst; split <;> first | rfl | cases heff
  have hnm : isMovprfxInst inst = false := by unfold isMovprfxInst; split <;> first | rfl | cases heff
  refine ReachesEff.step_mem_write_eff_va halign hdec hlen
    (EffStep.mem_spend (Pdelta := fun d => syscallTrace d = [] ∧ memAccessBytes d = newBs.length)
      (fun _ h => h.1) (fun _ h => h.2))
    ?_ hnotSvc hdet hnm
  intro s hrun hpc hrb _ hva _hfpcr hcan
  have hst := evalMemWrite_evalInst_eq hpc hrb hva hsp heval hcan
    (instrSupportedBy_of_evalMemWriteEff? heff s.cpu)
  obtain ⟨hbase, hm, hsy, _, _, _⟩ := evalMemWriteEff?_sound hrb hva hsp heval heff hcan
  have hm_ie : memAccessBytes (instEffects s (execInstPure inst s) inst) = newBs.length := by
    unfold instEffects
    cases (s.dit && isDitCovered inst)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases nonDitDataVals s (execInstPure inst s) inst (instEffectsBase s (execInstPure inst s) inst) with
      | nil => rw [hbase, hm]
      | cons v vs => rw [memAccessBytes_append, hbase, hm]; simp [memAccessBytes]
    · simp only [↓reduceIte, hbase, hm]
  have hsy_ie : syscallTrace (instEffects s (execInstPure inst s) inst) = [] := by
    unfold instEffects
    cases (s.dit && isDitCovered inst)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases nonDitDataVals s (execInstPure inst s) inst (instEffectsBase s (execInstPure inst s) inst) with
      | nil => rw [hbase, hsy]
      | cons v vs => rw [syscallTrace_append, hbase, hsy]; rfl
    · simp only [↓reduceIte, hbase, hsy]
  dsimp only
  refine ⟨by rw [hst]; exact hrun, by rw [hst]; rfl,
    by rw [hst]; exact MachineRegs.ofState_applyToState _ _,
    ⟨hsy_ie, by rw [memAccessBytes_cons, memAccessBytes_pc, Nat.zero_add, hm_ie]⟩,
    by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl,
    by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl,
    by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl,
    by rw [hst]; rfl, by rw [hst]; rfl⟩

/-- Memory-bound-only step for ANY scalar, pair, or SIMD store onto `ptsToUninit ea newBs.length`
    (zero `ditOwn` needed!). -/
theorem step_mem_write_uninit_mem_spend {onExit : ProcessOutcome → List Effect → Prop}
    {pc nextPc ea : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {newBs : List (BitVec 8)} {effs : List Effect}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hsp : checkMemSPAligned inst rb = true)
    (heval : evalMemWrite? pc inst rb = some (ea, newBs, nextPc, rb'))
    (heff : evalMemWriteEff? inst rb = some effs) :
    ReachesEffAt onExit pc
      (codeAt pc (leBytes32 word) ∗
        (effectsIgnored ∗ ctTraceIgnored ∗ memCredits newBs.length) ∗
        (regsOwn rb ∗ ptsToUninit ea newBs.length))
      nextPc
      ((effectsIgnored ∗ ctTraceIgnored ∗ memSpent newBs.length) ∗
        (regsOwn rb' ∗ ptsTo ea .full newBs)) := by
  have hnotSvc : inst ≠ .system false 0#16 := by intro h; subst h; cases heff
  have hdet : isDetPureInst inst = true := by unfold isDetPureInst; split <;> first | rfl | cases heff
  have hnm : isMovprfxInst inst = false := by unfold isMovprfxInst; split <;> first | rfl | cases heff
  refine ReachesEff.step_mem_write_uninit_eff_va halign hdec
    (EffStep.mem_spend (Pdelta := fun d => syscallTrace d = [] ∧ memAccessBytes d = newBs.length)
      (fun _ h => h.1) (fun _ h => h.2))
    ?_ hnotSvc hdet hnm
  intro s hrun hpc hrb _ hva _hfpcr hcan
  have hst := evalMemWrite_evalInst_eq hpc hrb hva hsp heval hcan
    (instrSupportedBy_of_evalMemWriteEff? heff s.cpu)
  obtain ⟨hbase, hm, hsy, _, _, _⟩ := evalMemWriteEff?_sound hrb hva hsp heval heff hcan
  have hm_ie : memAccessBytes (instEffects s (execInstPure inst s) inst) = newBs.length := by
    unfold instEffects
    cases (s.dit && isDitCovered inst)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases nonDitDataVals s (execInstPure inst s) inst (instEffectsBase s (execInstPure inst s) inst) with
      | nil => rw [hbase, hm]
      | cons v vs => rw [memAccessBytes_append, hbase, hm]; simp [memAccessBytes]
    · simp only [↓reduceIte, hbase, hm]
  have hsy_ie : syscallTrace (instEffects s (execInstPure inst s) inst) = [] := by
    unfold instEffects
    cases (s.dit && isDitCovered inst)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases nonDitDataVals s (execInstPure inst s) inst (instEffectsBase s (execInstPure inst s) inst) with
      | nil => rw [hbase, hsy]
      | cons v vs => rw [syscallTrace_append, hbase, hsy]; rfl
    · simp only [↓reduceIte, hbase, hsy]
  dsimp only
  refine ⟨by rw [hst]; exact hrun, by rw [hst]; rfl,
    by rw [hst]; exact MachineRegs.ofState_applyToState _ _,
    ⟨hsy_ie, by rw [memAccessBytes_cons, memAccessBytes_pc, Nat.zero_add, hm_ie]⟩,
    by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl,
    by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl,
    by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl,
    by rw [hst]; rfl, by rw [hst]; rfl⟩

/-! ## 5. Linux Syscall Steppers (`read`, `write`, `exit_group`) -/

/-- Public CT projection of one `SYS_read` (`63`) on `stdin` (`fd = 0`, requested `rb.x2`, returned
    chunk length `k`, buffer address `rb.x1`) — note: completely independent of the read bytes! -/
@[expose] def ctReadStdinDelta (pc : BitVec 64) (rb : MachineRegs) (k : Nat) : List Effect :=
  .pc pc :: .svcObs rb.x8 [rb.x0, rb.x1, rb.x2] ::
    ((if k > 0 then [.memWrite rb.x1 k] else []) ++
     [.syscall (.read 0#32 rb.x2.toNat (BitVec.ofNat 64 k))])

/-- Public CT projection of one `SYS_write` (`64`) on `stdout` (`fd = 1`, length `k`, buffer
    address `rb.x1`) — note: `ctEffect?` zeroes the written bytes to `List.replicate k 0#8`! -/
@[expose] def ctWriteStdoutDelta (pc : BitVec 64) (rb : MachineRegs) (k : Nat) : List Effect :=
  .pc pc :: .svcObs rb.x8 [rb.x0, rb.x1, rb.x2] ::
    ((if k > 0 then [.memRead rb.x1 k] else []) ++
     [.syscall (.write 1#32 (some (List.replicate k 0#8)) (BitVec.ofNat 64 k))])

private theorem ctTrace?_write_stdout_delta (pc : BitVec 64) (rb : MachineRegs)
    (bs : List (BitVec 8)) :
    ctTrace? (.pc pc :: .svcObs rb.x8 [rb.x0, rb.x1, rb.x2] ::
      ((if bs.length > 0 then [.memRead rb.x1 bs.length] else []) ++
       [.syscall (.write 1#32 (some bs) (BitVec.ofNat 64 bs.length))])) =
    some (ctWriteStdoutDelta pc rb bs.length) := by
  unfold ctWriteStdoutDelta
  by_cases h : bs.length > 0 <;>
    simp only [h, ↓reduceIte, List.cons_append, List.nil_append] <;>
    rfl

private theorem ctTrace?_read_stdin_delta (pc : BitVec 64) (rb : MachineRegs) (k : Nat) :
    ctTrace? (ctReadStdinDelta pc rb k) = some (ctReadStdinDelta pc rb k) := by
  unfold ctReadStdinDelta
  by_cases h : k > 0 <;>
    simp only [h, ↓reduceIte, List.cons_append, List.nil_append] <;>
    rfl

private theorem memAccessBytes_read_stdin_delta (pc : BitVec 64) (rb : MachineRegs) (k : Nat) :
    memAccessBytes (ctReadStdinDelta pc rb k) = k := by
  unfold ctReadStdinDelta
  by_cases h : k > 0
  · simp [h, memAccessBytes]
  · have hk : k = 0 := by omega
    subst hk; simp [memAccessBytes]

private theorem memAccessBytes_write_stdout_delta (pc : BitVec 64) (rb : MachineRegs)
    (bs : List (BitVec 8)) :
    memAccessBytes ((.pc pc :: .svcObs rb.x8 [rb.x0, rb.x1, rb.x2] ::
      ((if bs.length > 0 then [.memRead rb.x1 bs.length] else []) ++
       [.syscall (.write 1#32 (some bs) (BitVec.ofNat 64 bs.length))])) : List Effect) = bs.length := by
  by_cases h : bs.length > 0
  · simp [h, memAccessBytes]
  · have hk : bs.length = 0 := by omega
    simp [hk, memAccessBytes]

/-- CT + exact memory-credit `SYS_read` (`63`) on `stdin` over `ptsToUninit`. -/
theorem step_sys_read_stdin_ct_spend {onExit : ProcessOutcome → List Effect → Prop}
    {pc : BitVec 64} {rb : MachineRegs} {rem : List (BitVec 8)} {ct0 : List Effect}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_READ)
    (hfd : rb.x0.truncate 32 = 0#32)
    (hmax : rb.x2.toNat ≤ MAX_RW_COUNT := by omega)
    (hzero : rb.x2 = 0#64 → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    let chunk := rem.take rb.x2.toNat
    ReachesEffAt onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (effectsIgnored ∗ ctTraceOwn ct0 ∗ syscallTraceIgnored ∗ memCredits chunk.length) ∗
        (regsOwn rb ∗ ptsToUninit rb.x1 rb.x2.toNat ∗ stdinStream rem))
      (pc + 4#64)
      ((effectsIgnored ∗ ctTraceOwn (ct0 ++ ctReadStdinDelta pc rb chunk.length) ∗
          syscallTraceIgnored ∗ memSpent chunk.length) ∗
        (regsOwn { rb with x0 := BitVec.ofNat 64 chunk.length } ∗
         ptsTo rb.x1 .full chunk ∗
         ptsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length) ∗
         stdinStream (rem.drop rb.x2.toNat))) := by
  intro chunk
  exact ReachesEff.step_sys_read_stdin_eff halign hnr hfd
    (EffStep.ct_svc_spend (Pdelta := fun d => d = ctReadStdinDelta pc rb chunk.length)
      (fun _ h => by subst h; exact ctTrace?_read_stdin_delta pc rb chunk.length)
      (fun _ h => by subst h; exact memAccessBytes_read_stdin_delta pc rb chunk.length))
    rfl hmax hzero

/-- CT + exact memory-credit `SYS_read` (`63`) on `stdin` over initialized `ptsTo`. -/
theorem step_sys_read_stdin_ptsTo_ct_spend {onExit : ProcessOutcome → List Effect → Prop}
    {pc : BitVec 64} {rb : MachineRegs} {oldBs rem : List (BitVec 8)} {ct0 : List Effect}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_READ)
    (hfd : rb.x0.truncate 32 = 0#32)
    (hlen : oldBs.length = rb.x2.toNat)
    (hmax : rb.x2.toNat ≤ MAX_RW_COUNT := by omega)
    (hzero : rb.x2 = 0#64 → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    let chunk := rem.take rb.x2.toNat
    ReachesEffAt onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (effectsIgnored ∗ ctTraceOwn ct0 ∗ syscallTraceIgnored ∗ memCredits chunk.length) ∗
        (regsOwn rb ∗ ptsTo rb.x1 .full oldBs ∗ stdinStream rem))
      (pc + 4#64)
      ((effectsIgnored ∗ ctTraceOwn (ct0 ++ ctReadStdinDelta pc rb chunk.length) ∗
          syscallTraceIgnored ∗ memSpent chunk.length) ∗
        (regsOwn { rb with x0 := BitVec.ofNat 64 chunk.length } ∗
         ptsTo rb.x1 .full chunk ∗
         ptsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length) ∗
         stdinStream (rem.drop rb.x2.toNat))) := by
  intro chunk
  exact ReachesEff.step_sys_read_stdin_ptsTo_eff halign hnr hfd hlen
    (EffStep.ct_svc_spend (Pdelta := fun d => d = ctReadStdinDelta pc rb chunk.length)
      (fun _ h => by subst h; exact ctTrace?_read_stdin_delta pc rb chunk.length)
      (fun _ h => by subst h; exact memAccessBytes_read_stdin_delta pc rb chunk.length))
    rfl hmax hzero

/-- CT + exact memory-credit `SYS_write` (`64`) on `stdout`. Note that `ctWriteStdoutDelta` strips
    the written bytes `bs` automatically so secret outputs never enter the CT trace. -/
theorem step_sys_write_stdout_ct_spend {onExit : ProcessOutcome → List Effect → Prop}
    {pc : BitVec 64} {rb : MachineRegs} {dq : Dfrac} {bs outBytes : List (BitVec 8)}
    {ct0 : List Effect}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_WRITE)
    (hfd : rb.x0.truncate 32 = 1#32)
    (hlen : rb.x2.toNat = bs.length)
    (hmax : bs.length ≤ MAX_RW_COUNT := by omega)
    (hzero : bs = [] → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    ReachesEffAt onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (effectsIgnored ∗ ctTraceOwn ct0 ∗ syscallTraceIgnored ∗ memCredits bs.length) ∗
        (regsOwn rb ∗ ptsTo rb.x1 dq bs ∗ stdoutStream outBytes))
      (pc + 4#64)
      ((effectsIgnored ∗ ctTraceOwn (ct0 ++ ctWriteStdoutDelta pc rb bs.length) ∗
          syscallTraceIgnored ∗ memSpent bs.length) ∗
        (regsOwn { rb with x0 := BitVec.ofNat 64 bs.length } ∗
         ptsTo rb.x1 dq bs ∗
         stdoutStream (outBytes ++ bs))) :=
  ReachesEff.step_sys_write_stdout_eff halign hnr hfd hlen
    (EffStep.ct_svc_spend
      (Pdelta := fun d => d =
        .pc pc :: .svcObs rb.x8 [rb.x0, rb.x1, rb.x2] ::
          ((if bs.length > 0 then [.memRead rb.x1 bs.length] else []) ++
           [.syscall (.write 1#32 (some bs) (BitVec.ofNat 64 bs.length))]))
      (fun _ h => by subst h; exact ctTrace?_write_stdout_delta pc rb bs)
      (fun _ h => by subst h; exact memAccessBytes_write_stdout_delta pc rb bs))
    rfl hmax hzero

/-- Syscall-equivalence `SYS_read` (`63`) on `stdin` over `ptsToUninit`. -/
theorem step_sys_read_stdin_sysc {onExit : ProcessOutcome → List Effect → Prop}
    {pc : BitVec 64} {rb : MachineRegs} {rem : List (BitVec 8)} {st0 : List SyscallEvent}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_READ)
    (hfd : rb.x0.truncate 32 = 0#32)
    (hmax : rb.x2.toNat ≤ MAX_RW_COUNT := by omega)
    (hzero : rb.x2 = 0#64 → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    let chunk := rem.take rb.x2.toNat
    ReachesEffAt onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (effectsIgnored ∗ ctTraceIgnored ∗ syscallTraceOwn st0 ∗ memCreditsUnbounded) ∗
        (regsOwn rb ∗ ptsToUninit rb.x1 rb.x2.toNat ∗ stdinStream rem))
      (pc + 4#64)
      ((effectsIgnored ∗ ctTraceIgnored ∗
          syscallTraceOwn (st0 ++ [.read 0#32 rb.x2.toNat (BitVec.ofNat 64 chunk.length)]) ∗
          memCreditsUnbounded) ∗
        (regsOwn { rb with x0 := BitVec.ofNat 64 chunk.length } ∗
         ptsTo rb.x1 .full chunk ∗
         ptsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length) ∗
         stdinStream (rem.drop rb.x2.toNat))) := by
  intro chunk
  exact ReachesEff.step_sys_read_stdin_eff halign hnr hfd
    (EffStep.sysc_svc (Pdelta := fun d => d = ctReadStdinDelta pc rb chunk.length)
      (fun _ h => by
        subst h; unfold ctReadStdinDelta
        by_cases hgt : chunk.length > 0 <;> simp [hgt, syscallTrace]))
    rfl hmax hzero

/-- Syscall-equivalence `SYS_read` (`63`) on `stdin` over initialized `ptsTo`. -/
theorem step_sys_read_stdin_ptsTo_sysc {onExit : ProcessOutcome → List Effect → Prop}
    {pc : BitVec 64} {rb : MachineRegs} {oldBs rem : List (BitVec 8)} {st0 : List SyscallEvent}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_READ)
    (hfd : rb.x0.truncate 32 = 0#32)
    (hlen : oldBs.length = rb.x2.toNat)
    (hmax : rb.x2.toNat ≤ MAX_RW_COUNT := by omega)
    (hzero : rb.x2 = 0#64 → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    let chunk := rem.take rb.x2.toNat
    ReachesEffAt onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (effectsIgnored ∗ ctTraceIgnored ∗ syscallTraceOwn st0 ∗ memCreditsUnbounded) ∗
        (regsOwn rb ∗ ptsTo rb.x1 .full oldBs ∗ stdinStream rem))
      (pc + 4#64)
      ((effectsIgnored ∗ ctTraceIgnored ∗
          syscallTraceOwn (st0 ++ [.read 0#32 rb.x2.toNat (BitVec.ofNat 64 chunk.length)]) ∗
          memCreditsUnbounded) ∗
        (regsOwn { rb with x0 := BitVec.ofNat 64 chunk.length } ∗
         ptsTo rb.x1 .full chunk ∗
         ptsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length) ∗
         stdinStream (rem.drop rb.x2.toNat))) := by
  intro chunk
  exact ReachesEff.step_sys_read_stdin_ptsTo_eff halign hnr hfd hlen
    (EffStep.sysc_svc (Pdelta := fun d => d = ctReadStdinDelta pc rb chunk.length)
      (fun _ h => by
        subst h; unfold ctReadStdinDelta
        by_cases hgt : chunk.length > 0 <;> simp [hgt, syscallTrace]))
    rfl hmax hzero

/-- Syscall-equivalence `SYS_write` (`64`) on `stdout`. -/
theorem step_sys_write_stdout_sysc {onExit : ProcessOutcome → List Effect → Prop}
    {pc : BitVec 64} {rb : MachineRegs} {dq : Dfrac} {bs outBytes : List (BitVec 8)}
    {st0 : List SyscallEvent}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_WRITE)
    (hfd : rb.x0.truncate 32 = 1#32)
    (hlen : rb.x2.toNat = bs.length)
    (hmax : bs.length ≤ MAX_RW_COUNT := by omega)
    (hzero : bs = [] → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    ReachesEffAt onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (effectsIgnored ∗ ctTraceIgnored ∗ syscallTraceOwn st0 ∗ memCreditsUnbounded) ∗
        (regsOwn rb ∗ ptsTo rb.x1 dq bs ∗ stdoutStream outBytes))
      (pc + 4#64)
      ((effectsIgnored ∗ ctTraceIgnored ∗
          syscallTraceOwn (st0 ++ [.write 1#32 (some bs) (BitVec.ofNat 64 bs.length)]) ∗
          memCreditsUnbounded) ∗
        (regsOwn { rb with x0 := BitVec.ofNat 64 bs.length } ∗
         ptsTo rb.x1 dq bs ∗
         stdoutStream (outBytes ++ bs))) :=
  ReachesEff.step_sys_write_stdout_eff halign hnr hfd hlen
    (EffStep.sysc_svc
      (Pdelta := fun d => d =
        .pc pc :: .svcObs rb.x8 [rb.x0, rb.x1, rb.x2] ::
          ((if bs.length > 0 then [.memRead rb.x1 bs.length] else []) ++
           [.syscall (.write 1#32 (some bs) (BitVec.ofNat 64 bs.length))]))
      (fun _ h => by
        subst h
        by_cases hgt : bs.length > 0 <;> simp [hgt, syscallTrace]))
    rfl hmax hzero

/-- Erased-effect `SYS_brk` (`214`) query (`rb.x0 = 0` or `rb.x0 < brkStart`) returning `curBrk`,
    polymorphic in `onExit : ProcessOutcome → List Effect → Prop`. -/
theorem step_sys_brk_query_eff {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {brkStart curBrk : BitVec 64}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_BRK)
    (hq : rb.x0 = 0#64 ∨ rb.x0.ult brkStart = true) :
    ReachesEffAt onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (effectsIgnored ∗ ctTraceIgnored ∗ syscallTraceIgnored ∗ memCreditsUnbounded) ∗
        (regsOwn rb ∗ brkOwn brkStart curBrk))
      (pc + 4#64)
      ((effectsIgnored ∗ ctTraceIgnored ∗ syscallTraceIgnored ∗ memCreditsUnbounded) ∗
        (regsOwn { rb with x0 := curBrk } ∗ brkOwn brkStart curBrk)) :=
  ReachesEff.step_sys_brk_query_eff halign hnr hq

/-- Erased-effect `SYS_brk` (`214`) same-page or grow at VA granularity `g`, polymorphic in
    `onExit : ProcessOutcome → List Effect → Prop`. -/
theorem step_sys_brk_at_eff (g : VaGranularity) {onExit : ProcessOutcome → List Effect → Prop}
    {pc : BitVec 64} {rb : MachineRegs} {brkStart curBrk : BitVec 64}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_BRK)
    (hne0 : rb.x0 ≠ 0#64)
    (hge_start : rb.x0.ult brkStart = false)
    (hnosh : Arm64.pageAlignUp curBrk.toNat ≤ Arm64.pageAlignUp rb.x0.toNat)
    (hgrow_slot : Arm64.pageAlignUp rb.x0.toNat - Arm64.pageAlignUp curBrk.toNat ≤ g.slotBytes) :
    let oldPage := Arm64.pageAlignUp curBrk.toNat
    let newPage := Arm64.pageAlignUp rb.x0.toNat
    let growBytes := newPage - oldPage
    ReachesEffAt onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (effectsIgnored ∗ ctTraceIgnored ∗ syscallTraceIgnored ∗ memCreditsUnbounded) ∗
        (regsOwn rb ∗ brkOwn brkStart curBrk ∗ physMem growBytes ∗ vaSlotsAt g 2))
      (pc + 4#64)
      ((effectsIgnored ∗ ctTraceIgnored ∗ syscallTraceIgnored ∗ memCreditsUnbounded) ∗
        ((regsOwn { rb with x0 := rb.x0 } ∗ brkOwn brkStart rb.x0 ∗
          ptsToUninit (BitVec.ofNat 64 oldPage) growBytes ∗
          anonRange (BitVec.ofNat 64 oldPage) growBytes) ∨ₛ
         (regsOwn { rb with x0 := curBrk } ∗ brkOwn brkStart curBrk ∗
          physMem growBytes ∗ vaSlotsAt g 2))) :=
  ReachesEff.step_sys_brk_at_eff g halign hnr hne0 hge_start hnosh hgrow_slot

/-- Erased-effect deterministic same-page `SYS_brk` (`214`) adjustment, polymorphic in
    `onExit : ProcessOutcome → List Effect → Prop`. -/
theorem step_sys_brk_same_det_eff {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {brkStart curBrk : BitVec 64}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_BRK)
    (hne0 : rb.x0 ≠ 0#64)
    (hge_start : rb.x0.ult brkStart = false)
    (hsame_pg : Arm64.pageAlignUp rb.x0.toNat = Arm64.pageAlignUp curBrk.toNat) :
    ReachesEffAt onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (effectsIgnored ∗ ctTraceIgnored ∗ syscallTraceIgnored ∗ memCreditsUnbounded) ∗
        (regsOwn rb ∗ brkOwn brkStart curBrk))
      (pc + 4#64)
      ((effectsIgnored ∗ ctTraceIgnored ∗ syscallTraceIgnored ∗ memCreditsUnbounded) ∗
        (regsOwn { rb with x0 := rb.x0 } ∗ brkOwn brkStart rb.x0)) :=
  ReachesEff.step_sys_brk_same_det_eff halign hnr hne0 hge_start hsame_pg

/-- Erased-effect exclusive deterministic zero-filled `SYS_brk` (`214`) growth, polymorphic in
    `onExit : ProcessOutcome → List Effect → Prop`. -/
theorem step_sys_brk_grow_zero_det_eff {onExit : ProcessOutcome → List Effect → Prop}
    {pc : BitVec 64} {rb : MachineRegs} {brkStart curBrk : BitVec 64} {lo hi : Nat}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_BRK)
    (hne0 : rb.x0 ≠ 0#64)
    (hge_start : rb.x0.ult brkStart = false)
    (hlo : lo ≤ Arm64.pageAlignUp curBrk.toNat)
    (hgrow : Arm64.pageAlignUp curBrk.toNat < Arm64.pageAlignUp rb.x0.toNat)
    (hhi : Arm64.pageAlignUp rb.x0.toNat + BRK_GUARD_GAP ≤ hi) :
    let oldPage := Arm64.pageAlignUp curBrk.toNat
    let newPage := Arm64.pageAlignUp rb.x0.toNat
    let growBytes := newPage - oldPage
    ReachesEffAt onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (effectsIgnored ∗ ctTraceIgnored ∗ syscallTraceIgnored ∗ memCreditsUnbounded) ∗
        (regsOwn rb ∗ brkOwn brkStart curBrk ∗ brkUnmapped lo hi ∗ physMem growBytes))
      (pc + 4#64)
      ((effectsIgnored ∗ ctTraceIgnored ∗ syscallTraceIgnored ∗ memCreditsUnbounded) ∗
        (regsOwn { rb with x0 := rb.x0 } ∗
         brkOwn brkStart rb.x0 ∗
         brkUnmapped newPage hi ∗
         ptsTo (BitVec.ofNat 64 oldPage) .full (List.replicate growBytes 0#8) ∗
         anonRange (BitVec.ofNat 64 oldPage) growBytes)) :=
  ReachesEff.step_sys_brk_grow_zero_det_eff halign hnr hne0 hge_start hlo hgrow hhi

/-! ## 6. Compositional Loop Combinators (`ct_nat_loop`, `mem_nat_loop`, `ct_mem_nat_loop`) -/

/-- Existential constant-time `Nat` loop combinator: if each iteration `i < n` executes from `pc`
    back to `pc` while advancing `ctTraceOwn ct0` by a secret-independent `ctStep i` (independent
    of the secret loop state `sec`), then `n` iterations advance `ctTraceOwn ct0` by a single
    existential public trace `ctDelta` without manually constructing a shadow trace list! -/
theorem ct_nat_loop {Sec : Type} {onExit : ProcessOutcome → List Effect → Prop}
    {pc : BitVec 64} (n : Nat)
    (inv : Nat → Sec → SepProp)
    (stepSec : Nat → Sec → Sec)
    (hstep : ∀ i : Nat, i < n →
      ∃ ctStep : List Effect, ∀ (sec : Sec) (ct0 : List Effect),
        ReachesEffAt onExit pc
          (inv i sec ∗ ctTraceOwn ct0)
          pc
          (inv (i + 1) (stepSec i sec) ∗ ctTraceOwn (ct0 ++ ctStep))) :
    ∃ ctDelta : List Effect, ∀ (sec0 : Sec) (ct0 : List Effect),
      ReachesEffAt onExit pc
        (inv 0 sec0 ∗ ctTraceOwn ct0)
        pc
        (inv n ((List.range n).foldl (fun s i => stepSec i s) sec0) ∗ ctTraceOwn (ct0 ++ ctDelta)) :=
  ct_nat_loopG (A := arm64EffHoareArch) n inv stepSec hstep

/-- Additive memory-credit `Nat` loop combinator: if each iteration `i < n` spends `cost` memory
    credits and produces `memSpent cost`, then `n` iterations spend `memCredits (n * cost)` and
    produce `memSpent (n * cost)`. -/
theorem mem_nat_loop {onExit : ProcessOutcome → List Effect → Prop}
    {pc : BitVec 64} (n cost : Nat)
    (inv : Nat → SepProp)
    (hstep : ∀ i : Nat, i < n →
      ReachesEffAt onExit pc
        (inv i ∗ memCredits cost)
        pc
        (inv (i + 1) ∗ memSpent cost)) :
    ReachesEffAt onExit pc
      (inv 0 ∗ memCredits (n * cost))
      pc
      (inv n ∗ memSpent (n * cost)) :=
  mem_nat_loopG (A := arm64EffHoareArch) n cost inv hstep

/-- Joint existential constant-time + additive memory-credit `Nat` loop combinator. -/
theorem ct_mem_nat_loop {Sec : Type} {onExit : ProcessOutcome → List Effect → Prop}
    {pc : BitVec 64} (n cost : Nat)
    (inv : Nat → Sec → SepProp)
    (stepSec : Nat → Sec → Sec)
    (hstep : ∀ i : Nat, i < n →
      ∃ ctStep : List Effect, ∀ (sec : Sec) (ct0 : List Effect),
        ReachesEffAt onExit pc
          (inv i sec ∗ ctTraceOwn ct0 ∗ memCredits cost)
          pc
          (inv (i + 1) (stepSec i sec) ∗ ctTraceOwn (ct0 ++ ctStep) ∗ memSpent cost)) :
    ∃ ctDelta : List Effect, ∀ (sec0 : Sec) (ct0 : List Effect),
      ReachesEffAt onExit pc
        (inv 0 sec0 ∗ ctTraceOwn ct0 ∗ memCredits (n * cost))
        pc
        (inv n ((List.range n).foldl (fun s i => stepSec i s) sec0) ∗
          ctTraceOwn (ct0 ++ ctDelta) ∗ memSpent (n * cost)) :=
  ct_mem_nat_loopG (A := arm64EffHoareArch) n cost inv stepSec hstep

end AtomSep.Effects

end
