/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Process
public import ProofLib.Arm64.Logic.Core

/-!
# Hardware Granule Token Ground-Satisfaction & Adequacy Regression Tests

- **Layer / Role**: Regression test suite (`ProofLib:Testing`).
- **Purpose**: Exercises `GroundHoldsAt.with_zvaGranuleOwn`, `GroundHoldsAt.with_cacheLineOwn`,
  `GroundHoldsAtOom.with_zvaGranuleOwn`, `GroundHoldsAtOom.with_cacheLineOwn`, OOM transport
  instances (`SepNoOom` / `SepNoStrictOomMode`), direct composition with
  `ReachesEff.ground_adequacy_stepReachesTrace`, and the `_with_hw` adequacy wrappers, checking
  clean standard axioms via `#guard_msgs in #print axioms`.
-/

set_option autoImplicit false

namespace AtomSep.Testing.GroundHwGranule

open Arm64 Arm64.Process AtomSep

public theorem test_groundHoldsAt_with_zvaGranuleOwn
    {s : State} {h : GroundHeap} {P : SepProp}
    (hp : GroundHoldsAt s h P) :
    GroundHoldsAt s h (zvaGranuleOwn s.zvaGranule ∗ P) :=
  hp.with_zvaGranuleOwn

public theorem test_groundHoldsAt_with_cacheLineOwn
    {s : State} {h : GroundHeap} {P : SepProp}
    (hp : GroundHoldsAt s h P) :
    GroundHoldsAt s h (cacheLineOwn s.cacheLine ∗ P) :=
  hp.with_cacheLineOwn

public theorem test_groundHoldsAtOom_with_zvaGranuleOwn
    {s : State} {h : GroundHeap} {P : SepProp}
    (hp : GroundHoldsAtOom s h P) :
    GroundHoldsAtOom s h (zvaGranuleOwn s.zvaGranule ∗ P) :=
  hp.with_zvaGranuleOwn

public theorem test_groundHoldsAtOom_with_cacheLineOwn
    {s : State} {h : GroundHeap} {P : SepProp}
    (hp : GroundHoldsAtOom s h P) :
    GroundHoldsAtOom s h (cacheLineOwn s.cacheLine ∗ P) :=
  hp.with_cacheLineOwn

public theorem test_groundHoldsAt_hw_to_oom
    {s : State} {h : GroundHeap} {P : SepProp} [SepNoOom P]
    (hp : GroundHoldsAt s h P) :
    GroundHoldsAtOom s h (zvaGranuleOwn s.zvaGranule ∗ cacheLineOwn s.cacheLine ∗ P) :=
  hp.with_cacheLineOwn.with_zvaGranuleOwn.to_oom

public theorem test_groundHoldsAt_hw_to_oom_with_oomAllowed
    {s : State} {h : GroundHeap} {P : SepProp} [SepNoStrictOomMode P]
    (hp : GroundHoldsAt s h P) :
    GroundHoldsAtOom s h (oomAllowed ∗ zvaGranuleOwn s.zvaGranule ∗ cacheLineOwn s.cacheLine ∗ P) :=
  hp.with_cacheLineOwn.with_zvaGranuleOwn.to_oom_with_oomAllowed

/-- Direct composition of `GroundHoldsAt.with_zvaGranuleOwn` with
    `ReachesEff.ground_adequacy_stepReachesTrace`, passing `zvaGranuleOwn s0.zvaGranule` into
    the `ReachesEff` precondition and returning it in `R_post`. -/
public theorem test_reachesEff_ground_adequacy_with_zvaGranuleOwn
    {s0 : State} {entryPc : BitVec 64}
    {h_pre h_frame : GroundHeap} {frozenDom : BitVec 64 → Bool}
    {ctx P_pre : SepProp} [SepNoStop P_pre]
    (hrun : s0.status = .Running) (hpc : s0.pc = entryPc)
    (hva : UserVaMappedMem s0.mem) (hsig : SigStateInvState s0)
    (hd : h_pre.Disjoint h_frame) (hm : (h_pre.union h_frame).Matches s0.mem)
    (hfrozen : ∀ a, frozenDom a = true →
      (s0.mem.perm a = some Perm.rx ∨ s0.mem.perm a = some Perm.ro) ∧ s0.mem.isLazyFree a = false)
    (hctx : memPool s0.mem frozenDom ⊢ |==> ctx)
    (hpre : GroundHoldsAt s0 h_pre P_pre)
    (hicache : ∀ a, frozenDom a = true → s0.mem.perm a = some Perm.rx → s0.icache a = .synced) :
    StepReachesTrace Program.pureMem (fun sf eff_raw =>
      ∃ h_post : GroundHeap,
        sf.status = .Running ∧
        (sf.pc = entryPc ∧ MachineRegs.ofState sf = MachineRegs.ofState s0) ∧
        h_post.Disjoint h_frame ∧
        (h_post.union h_frame).Matches sf.mem ∧
        GroundHoldsAt sf h_post (zvaGranuleOwn s0.zvaGranule ∗ P_pre) ∧
        ctTrace? eff_raw = some [] ∧
        sf.dit = s0.dit) s0 [] := by
  have hreach :
      ReachesEff (fun _ _ => False) entryPc
        (ctx ∗ regsOwn (MachineRegs.ofState s0) ∗ (zvaGranuleOwn s0.zvaGranule ∗ P_pre) ∗
          (effectsOwn [] ∗ ctTraceOwn [] ∗ syscallTraceOwn [] ∗
            ditOwn .full s0.dit ∗ memCreditsUnbounded))
        (fun pc' => ∃ₛ rb',
          ⌜pc' = entryPc ∧ rb' = MachineRegs.ofState s0⌝ ∗
          regsOwn rb' ∗ (zvaGranuleOwn s0.zvaGranule ∗ P_pre) ∗
          (ctTraceOwn [] ∗ ditOwn .full s0.dit)) := by
    refine ReachesEff.conseq (Entails.refl _) ReachesEff.refl (fun pc' => ?_)
    refine pure_sepConj_elim_left fun hpc' => ?_
    refine Entails.trans ?_ (sepExists_intro _ (MachineRegs.ofState s0))
    refine pure_sepConj_intro_left ⟨hpc', rfl⟩ ?_
    refine Entails.trans (sepConj_elim_right ctx _) ?_
    refine sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) ?_)
    refine Entails.trans (sepConj_elim_right (effectsOwn []) _) ?_
    refine sepConj_mono (Entails.refl _) ?_
    refine Entails.trans (sepConj_elim_right (syscallTraceOwn []) _) ?_
    exact sepConj_elim_left (ditOwn .full s0.dit) memCreditsUnbounded
  exact ReachesEff.ground_adequacy_stepReachesTrace
    (R_post := fun _ _ => zvaGranuleOwn s0.zvaGranule ∗ P_pre)
    (ctPost := fun _ _ => []) (dqDit := .full) (ditPost := fun _ _ => s0.dit)
    hrun hpc hva hsig hd hm hfrozen hctx hpre.with_zvaGranuleOwn hreach hicache

/-- Direct exercise of `ReachesEff.ground_adequacy_stepReachesTrace_with_hw`, injecting both
    `zvaGranuleOwn s0.zvaGranule` and `cacheLineOwn s0.cacheLine` without mutating `hpre`. -/
public theorem test_reachesEff_ground_adequacy_with_hw
    {s0 : State} {entryPc : BitVec 64}
    {h_pre h_frame : GroundHeap} {frozenDom : BitVec 64 → Bool}
    {ctx P_pre : SepProp} [SepNoStop P_pre]
    (hrun : s0.status = .Running) (hpc : s0.pc = entryPc)
    (hva : UserVaMappedMem s0.mem) (hsig : SigStateInvState s0)
    (hd : h_pre.Disjoint h_frame) (hm : (h_pre.union h_frame).Matches s0.mem)
    (hfrozen : ∀ a, frozenDom a = true →
      (s0.mem.perm a = some Perm.rx ∨ s0.mem.perm a = some Perm.ro) ∧ s0.mem.isLazyFree a = false)
    (hctx : memPool s0.mem frozenDom ⊢ |==> ctx)
    (hpre : GroundHoldsAt s0 h_pre P_pre)
    (hicache : ∀ a, frozenDom a = true → s0.mem.perm a = some Perm.rx → s0.icache a = .synced) :
    StepReachesTrace Program.pureMem (fun sf eff_raw =>
      ∃ h_post : GroundHeap,
        sf.status = .Running ∧
        (sf.pc = entryPc ∧ MachineRegs.ofState sf = MachineRegs.ofState s0) ∧
        h_post.Disjoint h_frame ∧
        (h_post.union h_frame).Matches sf.mem ∧
        GroundHoldsAt sf h_post
          (zvaGranuleOwn s0.zvaGranule ∗ cacheLineOwn s0.cacheLine ∗ P_pre) ∧
        ctTrace? eff_raw = some [] ∧
        sf.dit = s0.dit) s0 [] := by
  have hreach :
      ReachesEff (fun _ _ => False) entryPc
        (ctx ∗ regsOwn (MachineRegs.ofState s0) ∗
          (zvaGranuleOwn s0.zvaGranule ∗ cacheLineOwn s0.cacheLine ∗ P_pre) ∗
          (effectsOwn [] ∗ ctTraceOwn [] ∗ syscallTraceOwn [] ∗
            ditOwn .full s0.dit ∗ memCreditsUnbounded))
        (fun pc' => ∃ₛ rb',
          ⌜pc' = entryPc ∧ rb' = MachineRegs.ofState s0⌝ ∗
          regsOwn rb' ∗ (zvaGranuleOwn s0.zvaGranule ∗ cacheLineOwn s0.cacheLine ∗ P_pre) ∗
          (ctTraceOwn [] ∗ ditOwn .full s0.dit)) := by
    refine ReachesEff.conseq (Entails.refl _) ReachesEff.refl (fun pc' => ?_)
    refine pure_sepConj_elim_left fun hpc' => ?_
    refine Entails.trans ?_ (sepExists_intro _ (MachineRegs.ofState s0))
    refine pure_sepConj_intro_left ⟨hpc', rfl⟩ ?_
    refine Entails.trans (sepConj_elim_right ctx _) ?_
    refine sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) ?_)
    refine Entails.trans (sepConj_elim_right (effectsOwn []) _) ?_
    refine sepConj_mono (Entails.refl _) ?_
    refine Entails.trans (sepConj_elim_right (syscallTraceOwn []) _) ?_
    exact sepConj_elim_left (ditOwn .full s0.dit) memCreditsUnbounded
  exact ReachesEff.ground_adequacy_stepReachesTrace_with_hw
    (R_post := fun _ _ => zvaGranuleOwn s0.zvaGranule ∗ cacheLineOwn s0.cacheLine ∗ P_pre)
    (ctPost := fun _ _ => []) (dqDit := .full) (ditPost := fun _ _ => s0.dit)
    hrun hpc hva hsig hd hm hfrozen hctx hpre hreach hicache

/-- Direct exercise of `ReachesEffHistInv.ground_adequacy_reaches_with_hw`. -/
public theorem test_reachesEffHistInv_ground_adequacy_with_hw
    {stepRel : List Effect → State → State → Prop}
    {stepEffects : State → State → List Effect}
    {SRT : (State → List Effect → Prop) → State → List Effect → Prop}
    (hHere : ∀ {done s tr}, done s tr → SRT done s tr)
    (hStep : ∀ {done s tr}, s.status = .Running →
      (∃ s', stepRel tr s s') →
      (∀ s', stepRel tr s s' → SRT done s' (tr ++ stepEffects s s')) →
      SRT done s tr)
    (hMono : ∀ {done1 done2 : State → List Effect → Prop} {s tr},
      (∀ sf eff, done1 sf eff → done2 sf eff) → SRT done1 s tr → SRT done2 s tr)
    {Pstate : State → Prop} {s0 : State} {entryPc : BitVec 64}
    {h_pre h_frame : GroundHeap} {frozenDom : BitVec 64 → Bool}
    {ctx P_pre : SepProp} [SepNoStop P_pre]
    (hrun : s0.status = .Running) (hpc : s0.pc = entryPc) (hpst0 : Pstate s0)
    (hva : UserVaMappedMem s0.mem) (hsig : SigStateInvState s0)
    (hd : h_pre.Disjoint h_frame) (hm : (h_pre.union h_frame).Matches s0.mem)
    (hfrozen : ∀ a, frozenDom a = true →
      (s0.mem.perm a = some Perm.rx ∨ s0.mem.perm a = some Perm.ro) ∧ s0.mem.isLazyFree a = false)
    (hctx : memPool s0.mem frozenDom ⊢ |==> ctx)
    (hpre : GroundHoldsAt s0 h_pre P_pre)
    (hicache : ∀ a, frozenDom a = true → s0.mem.perm a = some Perm.rx → s0.icache a = .synced) :
    SRT (fun sf eff_raw =>
      ∃ h_post : GroundHeap,
        sf.status = .Running ∧
        Pstate sf ∧
        (sf.pc = entryPc ∧ MachineRegs.ofState sf = MachineRegs.ofState s0) ∧
        h_post.Disjoint h_frame ∧
        (h_post.union h_frame).Matches sf.mem ∧
        GroundHoldsAt sf h_post
          (zvaGranuleOwn s0.zvaGranule ∗ cacheLineOwn s0.cacheLine ∗ P_pre) ∧
        ctTrace? eff_raw = some [] ∧
        sf.dit = s0.dit) s0 [] := by
  have hreach :
      ReachesEffHistInv stepRel stepEffects (fun _ _ => False) Pstate (fun _ => Pstate) entryPc
        (ctx ∗ regsOwn (MachineRegs.ofState s0) ∗
          (zvaGranuleOwn s0.zvaGranule ∗ cacheLineOwn s0.cacheLine ∗ P_pre) ∗
          (effectsOwn [] ∗ ctTraceOwn [] ∗ syscallTraceOwn [] ∗
            ditOwn .full s0.dit ∗ memCreditsUnbounded))
        (fun pc' => ∃ₛ rb',
          ⌜pc' = entryPc ∧ rb' = MachineRegs.ofState s0⌝ ∗
          regsOwn rb' ∗ (zvaGranuleOwn s0.zvaGranule ∗ cacheLineOwn s0.cacheLine ∗ P_pre) ∗
          (ctTraceOwn [] ∗ ditOwn .full s0.dit)) := by
    refine ReachesEffHistInv.conseq (Entails.refl _) (fun _ h => h) ReachesEffHistInv.refl
      (fun pc' => ?_) (fun _ _ h => h)
    refine pure_sepConj_elim_left fun hpc' => ?_
    refine Entails.trans ?_ (sepExists_intro _ (MachineRegs.ofState s0))
    refine pure_sepConj_intro_left ⟨hpc', rfl⟩ ?_
    refine Entails.trans (sepConj_elim_right ctx _) ?_
    refine sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) ?_)
    refine Entails.trans (sepConj_elim_right (effectsOwn []) _) ?_
    refine sepConj_mono (Entails.refl _) ?_
    refine Entails.trans (sepConj_elim_right (syscallTraceOwn []) _) ?_
    exact sepConj_elim_left (ditOwn .full s0.dit) memCreditsUnbounded
  exact ReachesEffHistInv.ground_adequacy_reaches_with_hw
    hHere hStep hMono
    (R_post := fun _ _ => zvaGranuleOwn s0.zvaGranule ∗ cacheLineOwn s0.cacheLine ∗ P_pre)
    (ctPost := fun _ _ => []) (dqDit := .full) (ditPost := fun _ _ => s0.dit)
    hrun hpc hpst0 hva hsig hd hm hfrozen hctx hpre hreach hicache

/-- info: 'AtomSep.Testing.GroundHwGranule.test_groundHoldsAt_with_zvaGranuleOwn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms test_groundHoldsAt_with_zvaGranuleOwn

/-- info: 'AtomSep.Testing.GroundHwGranule.test_groundHoldsAt_with_cacheLineOwn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms test_groundHoldsAt_with_cacheLineOwn

/-- info: 'AtomSep.Testing.GroundHwGranule.test_groundHoldsAtOom_with_zvaGranuleOwn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms test_groundHoldsAtOom_with_zvaGranuleOwn

/-- info: 'AtomSep.Testing.GroundHwGranule.test_groundHoldsAtOom_with_cacheLineOwn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms test_groundHoldsAtOom_with_cacheLineOwn

/-- info: 'AtomSep.Testing.GroundHwGranule.test_groundHoldsAt_hw_to_oom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms test_groundHoldsAt_hw_to_oom

/-- info: 'AtomSep.Testing.GroundHwGranule.test_groundHoldsAt_hw_to_oom_with_oomAllowed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms test_groundHoldsAt_hw_to_oom_with_oomAllowed

/-- info: 'AtomSep.Testing.GroundHwGranule.test_reachesEff_ground_adequacy_with_zvaGranuleOwn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms test_reachesEff_ground_adequacy_with_zvaGranuleOwn

/-- info: 'AtomSep.Testing.GroundHwGranule.test_reachesEff_ground_adequacy_with_hw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms test_reachesEff_ground_adequacy_with_hw

/-- info: 'AtomSep.Testing.GroundHwGranule.test_reachesEffHistInv_ground_adequacy_with_hw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms test_reachesEffHistInv_ground_adequacy_with_hw

end AtomSep.Testing.GroundHwGranule
