/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Process
public import ProofLib.Arm64.Logic.Core
public import VerifiedLibraries.Musl.Proofs.Ct.Memset
import ProofLib.Arm64

/-!
# End-to-End Hardware-Granule CT Adequacy Canary (`VerifiedLibraries.Musl.Ct.memset_ct_ok_at`)

Verifies that `ReachesEff.ground_adequacy_stepReachesTrace` and `GroundHoldsAt.with_zvaGranuleOwn`
compose directly with `VerifiedLibraries.Musl.Ct.memset_ct_ok_at` for arbitrary `s0.zvaGranule`
(`AsmCore.CacheLineSize`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Ct

open Arm64 Arm64.Process AtomSep

/-- End-to-end ground adequacy canary composing `ReachesEff.ground_adequacy_stepReachesTrace`,
    `GroundHoldsAt.with_zvaGranuleOwn`, and `VerifiedLibraries.Musl.Ct.memset_ct_ok_at`. -/
public theorem memset_ct_ok_at_ground_adequacy_canary
    {s0 : State} {base dstPtr : BitVec 64} {n : Nat}
    {h_pre h_frame : GroundHeap} {frozenDom : BitVec 64 → Bool}
    (hrun : s0.status = .Running) (hpc : s0.pc = base)
    (hbase : base.toNat % 4 = 0) (hn : n ≤ 2 ^ 24)
    (hx0 : (MachineRegs.ofState s0).x0 = dstPtr)
    (hx2 : (MachineRegs.ofState s0).x2 = BitVec.ofNat 64 n)
    (hva : UserVaMappedMem s0.mem) (hsig : SigStateInvState s0)
    (hd : h_pre.Disjoint h_frame) (hm : (h_pre.union h_frame).Matches s0.mem)
    (hfrozen : ∀ a, frozenDom a = true →
      (s0.mem.perm a = some Perm.rx ∨ s0.mem.perm a = some Perm.ro) ∧ s0.mem.isLazyFree a = false)
    (hctx : memPool s0.mem frozenDom ⊢ |==> ctCodeCtx base memsetWords)
    (hpre : GroundHoldsAt s0 h_pre (ptsToAny dstPtr n))
    (hicache : ∀ a, frozenDom a = true → s0.mem.perm a = some Perm.rx → s0.icache a = .synced) :
    StepReachesTrace Program.pureMem (fun sf eff_raw =>
      ∃ h_post : GroundHeap,
        sf.status = .Running ∧
        (sf.pc = (MachineRegs.ofState s0).x30 ∧
          CalleeSavedPreservedFor .sysv (MachineRegs.ofState s0) (MachineRegs.ofState sf) ∧
          (MachineRegs.ofState sf).x0 = dstPtr) ∧
        h_post.Disjoint h_frame ∧
        (h_post.union h_frame).Matches sf.mem ∧
        GroundHoldsAt sf h_post (zvaGranuleOwn s0.zvaGranule ∗ ptsToAny dstPtr n) ∧
        ctTrace? eff_raw =
          some (memsetCtDeltaAt s0.zvaGranule base dstPtr
            (decide (((MachineRegs.ofState s0).x1.truncate 32 &&& 0xff#32) = 0#32)) n) ∧
        sf.dit = s0.dit) s0 [] := by
  let rb0 := MachineRegs.ofState s0
  let delta := memsetCtDeltaAt s0.zvaGranule base dstPtr
    (decide ((rb0.x1.truncate 32 &&& 0xff#32) = 0#32)) n
  have hSub := memset_ct_ok_at (onExit := fun _ _ => False)
    (base := base) (dstPtr := dstPtr) (n := n) (rb := rb0) (g := s0.zvaGranule) (ct0 := [])
    hbase hn hx0 hx2
  simp only [List.nil_append] at hSub
  have hFramed := ReachesEff.frame
    (effectsOwn [] ∗ syscallTraceOwn [] ∗ ditOwn .full s0.dit ∗ memCreditsUnbounded) hSub
  have hReach :
      ReachesEff (fun _ _ => False) base
        (ctCodeCtx base memsetWords ∗ regsOwn rb0 ∗
          (zvaGranuleOwn s0.zvaGranule ∗ ptsToAny dstPtr n) ∗
          (effectsOwn [] ∗ ctTraceOwn [] ∗ syscallTraceOwn [] ∗
            ditOwn .full s0.dit ∗ memCreditsUnbounded))
        (fun pc' => ∃ₛ rb',
          ⌜pc' = rb0.x30 ∧ CalleeSavedPreservedFor .sysv rb0 rb' ∧ rb'.x0 = dstPtr⌝ ∗
          regsOwn rb' ∗ (zvaGranuleOwn s0.zvaGranule ∗ ptsToAny dstPtr n) ∗
          (ctTraceOwn delta ∗ ditOwn .full s0.dit)) := by
    refine ReachesEff.conseq (by sep_perm) hFramed (fun pc' => ?_)
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜pc' = rb0.x30⌝ ∗
        ((∃ₛ rb', ⌜CalleeSavedPreservedFor .sysv rb0 rb' ∧ rb'.x0 = dstPtr⌝ ∗ regsOwn rb') ∗
         (zvaGranuleOwn s0.zvaGranule ∗ ptsToAny dstPtr n ∗
          ctTraceOwn delta ∗ ditOwn .full s0.dit))) ?_
    refine pure_sepConj_elim_left fun hpc' => ?_
    rw [sepExists_sepConj_left]
    refine sepExists_elim fun rb' => ?_
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨hcs, hx0'⟩ => ?_
    refine Entails.trans ?_ (sepExists_intro _ rb')
    refine pure_sepConj_intro_left ⟨hpc', hcs, hx0'⟩ ?_
    sep_perm
  haveI : SepNoStop (ptsToAny dstPtr n) := by unfold ptsToAny; infer_instance
  exact ReachesEff.ground_adequacy_stepReachesTrace
    (R_post := fun _ _ => zvaGranuleOwn s0.zvaGranule ∗ ptsToAny dstPtr n)
    (ctPost := fun _ _ => delta)
    (dqDit := .full) (ditPost := fun _ _ => s0.dit)
    hrun hpc hva hsig hd hm hfrozen hctx hpre.with_zvaGranuleOwn hReach hicache

/-- info: 'VerifiedLibraries.Musl.Ct.memset_ct_ok_at_ground_adequacy_canary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms memset_ct_ok_at_ground_adequacy_canary

end VerifiedLibraries.Musl.Ct
