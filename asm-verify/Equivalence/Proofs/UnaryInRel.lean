/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Equivalence.Proofs.HybridSim
public import ProofLib.Arm64.Logic

/-!
# `Equivalence.Proofs.UnaryInRel`: Semantic Sandwich (Modes 1 & 2 + Ghost `peakA` Memory Sync)

- **Layer / Role**: `Equivalence` untrusted proof theory (`Role::Proof`, `0` TCB).
- **Purpose & Key Exports**:
  - `SandwichInv`: couples two completely independent unary `AtomSep.GroundHoldsAt` worlds
    (`sA`, `sB`) at the `Prop` level via a pure relation `R`, `ObsLag`, and `MemCoupling`.
  - `stepReaches_to_angelic` / `stepReaches_to_angelic_plus`: 5-line bridge turning demonic
    unary `StepReaches` on reference `A` directly into existential `Steps` / `StepsPlus` (zero
    angelic rewrite of ProofLib V4 or `VerifiedLibraries`).
  - Mode 1 (`bigStep_stepB_reaches`, `bigStep_stepB_reaches_plus`): advances candidate `B` across
    any unary `AtomSep.Reaches` theorem while `A` stays parked (zero frame tax on `A`).
  - Mode 2a (`bigStep_stepA_reaches`, `bigStep_stepA_reaches_plus`): advances reference `A` across
    any unary `AtomSep.Reaches` theorem, automatically updating `MemCoupling`.
  - Mode 2b (`bigStep_stepA_angelicSvc`, `angelic_getrandom_step`, `angelic_clockGettime_step`):
    supplies an explicit angelic witness at a single non-deterministic `SVC #0` choice point on `A`.
  - Ghost `peakA` credit sync (`physMem_unlock_entails`, `bigStep_memSync`): unlocks
    `ms.mult * (peakA' - peakA)` `AtomSep.physMem` credits in `B`'s unary heap whenever `A`'s
    running memory peak rises.
  - `traceMonotone_pureMem` / `traceMonotone_stdioCli` / `traceMonotone_noSyscalls`: proves
    `TraceMonotone` for the standard Linux AArch64 `Program` bundles.
-/

set_option autoImplicit false

namespace Equivalence.Proofs

open Arm64 Arm64.Process AtomSep Equivalence

/-! ## 1. Five-Line Angelic Soundness Bridge (`StepReaches → ∃ Steps`) -/

/-- Demonic reachability (`StepReaches`) immediately implies existential reachability (`Steps`).
    Lifts 100% of unary ProofLib V4 and `VerifiedLibraries` theorems into Mode 2 for free. -/
public theorem stepReaches_to_angelic {prog : Program} {done : State → Prop} {s : State}
    (h : StepReaches prog done s) : ∃ s', Steps prog s s' ∧ done s' := by
  induction h with
  | @here s hdone => exact ⟨s, .refl s, hdone⟩
  | @step s _ hprog _ ih =>
      rcases hprog with ⟨s1, hs1⟩
      rcases ih s1 hs1 with ⟨sf, hrest, hdone⟩
      exact ⟨sf, .step hs1 hrest, hdone⟩

/-- Non-empty variant: if `StepReaches prog done s` holds and `¬ done s`, then `s` takes at least
    one step (`StepsPlus`) to a state satisfying `done`. -/
public theorem stepReaches_to_angelic_plus {prog : Program} {done : State → Prop} {s : State}
    (h : StepReaches prog done s) (hNot : ¬ done s) :
    ∃ s', StepsPlus prog s s' ∧ done s' := by
  cases h with
  | here hdone => exact absurd hdone hNot
  | step _ hprog hnext =>
      rcases hprog with ⟨s1, hs1⟩
      rcases stepReaches_to_angelic (hnext s1 hs1) with ⟨sf, hrest, hdone⟩
      exact ⟨sf, StepsPlus.of_step_steps hs1 hrest, hdone⟩

/-- Extract `BigStepHybridSim`'s `≥ 1`-step `StepReaches` premise from `StepReaches prog done s`
    whenever `¬ done s`. -/
public theorem stepReaches_split_first {prog : Program} {done : State → Prop} {s : State}
    (h : StepReaches prog done s) (hNot : ¬ done s) :
    (∃ s', Step prog s s') ∧ ∀ s', Step prog s s' → StepReaches prog done s' := by
  cases h with
  | here hdone => exact absurd hdone hNot
  | step _ hprog hnext => exact ⟨hprog, hnext⟩

/-! ## 2. The Semantic Sandwich Invariant (`SandwichInv`) -/

/-- The Semantic Sandwich invariant: two completely independent unary `AtomSep` / ProofLib V4
    worlds (`GroundHoldsAt sA hA (PA xA)` and `GroundHoldsAt sB hB (PB xB)`) coupled at the `Prop`
    level by a pure relation `R`, buffered observation lag `ObsLag`, and ghost peak-memory witness
    `MemCoupling`. -/
@[expose] public def SandwichInv {Ev Out αA αB : Type}
    (obs : Observer Ev Out) (ms : MemScale) (mA0 : Nat)
    (PA : αA → SepProp) (PB : αB → SepProp)
    (R : αA → αB → ObsLag Ev → State → State → Prop)
    (sA sB : State) : Prop :=
  ∃ (xA : αA) (xB : αB) (hA hB : GroundHeap) (lag : ObsLag Ev)
    (_mc : MemCoupling ms mA0 sA sB),
    LagHolds obs lag sA sB ∧
    GroundHoldsAt sA hA (PA xA) ∧
    GroundHoldsAt sB hB (PB xB) ∧
    R xA xB lag sA sB

/-! ## 3. Mode 1: Unary `B` Stutter via `AtomSep.Reaches` -/

/-- **Mode 1 (`bigStep_stepB_reaches`)**: lift any unary `AtomSep.Reaches` theorem on candidate
    binary `B` into a demonic `StepReaches Program.pureMem` block while reference `A` stays
    completely untouched (`0` frame tax on `A`). -/
public theorem bigStep_stepB_reaches {s0B : State} {entryPc : BitVec 64}
    {h_pre h_frame : GroundHeap} {frozenDom : BitVec 64 → Bool}
    {ctx P_pre : SepProp} {P_reg : BitVec 64 → MachineRegs → Prop}
    {R_post : BitVec 64 → MachineRegs → SepProp}
    [hns : ∀ pc' rb', SepNoStop (R_post pc' rb')]
    (hrun : s0B.status = .Running) (hpc : s0B.pc = entryPc)
    (hva : UserVaMappedMem s0B.mem) (hsig : SigStateInvState s0B)
    (hd : h_pre.Disjoint h_frame) (hm : (h_pre.union h_frame).Matches s0B.mem)
    (hfrozen : ∀ a, frozenDom a = true →
      (s0B.mem.perm a = some Perm.rx ∨ s0B.mem.perm a = some Perm.ro) ∧
      s0B.mem.isLazyFree a = false)
    (hctx : memPool s0B.mem frozenDom ⊢ |==> ctx)
    (hpre : GroundHoldsAt s0B h_pre P_pre)
    (hreaches :
      Reaches (fun _ => False) entryPc
        (ctx ∗ regsOwn (MachineRegs.ofState s0B) ∗ P_pre)
        (fun pc' => ∃ₛ rb', ⌜P_reg pc' rb'⌝ ∗ regsOwn rb' ∗ R_post pc' rb'))
    (hicache : ∀ a, frozenDom a = true → s0B.mem.perm a = some Perm.rx → s0B.icache a = .synced := by
      first
      | (intro _ _ _; rfl)
      | (with_reducible assumption)
      | (intro a _ _; apply _root_.AtomSep.loadState_icache_of_eq; (with_reducible assumption); rfl)
      | (intro a _ _; exact congrFun (by with_reducible assumption) a)) :
    StepReaches Program.pureMem (fun sf =>
      ∃ h_post : GroundHeap,
        sf.status = .Running ∧
        P_reg sf.pc (MachineRegs.ofState sf) ∧
        h_post.Disjoint h_frame ∧
        (h_post.union h_frame).Matches sf.mem ∧
        GroundHoldsAt sf h_post (R_post sf.pc (MachineRegs.ofState sf))) s0B :=
  Reaches.ground_adequacy_stepReaches hrun hpc hva hsig hd hm hfrozen hctx hpre hreaches hicache

/-- Non-empty Mode 1 variant when `P_reg` does not hold at the entry registers (e.g. `pc' ≠ entryPc`),
    discharging `BigStepHybridSim`'s `≥ 1`-step block obligation directly. -/
public theorem bigStep_stepB_reaches_plus {s0B : State} {entryPc : BitVec 64}
    {h_pre h_frame : GroundHeap} {frozenDom : BitVec 64 → Bool}
    {ctx P_pre : SepProp} {P_reg : BitVec 64 → MachineRegs → Prop}
    {R_post : BitVec 64 → MachineRegs → SepProp}
    [hns : ∀ pc' rb', SepNoStop (R_post pc' rb')]
    (hNotEntry : ¬ P_reg s0B.pc (MachineRegs.ofState s0B))
    (hrun : s0B.status = .Running) (hpc : s0B.pc = entryPc)
    (hva : UserVaMappedMem s0B.mem) (hsig : SigStateInvState s0B)
    (hd : h_pre.Disjoint h_frame) (hm : (h_pre.union h_frame).Matches s0B.mem)
    (hfrozen : ∀ a, frozenDom a = true →
      (s0B.mem.perm a = some Perm.rx ∨ s0B.mem.perm a = some Perm.ro) ∧
      s0B.mem.isLazyFree a = false)
    (hctx : memPool s0B.mem frozenDom ⊢ |==> ctx)
    (hpre : GroundHoldsAt s0B h_pre P_pre)
    (hreaches :
      Reaches (fun _ => False) entryPc
        (ctx ∗ regsOwn (MachineRegs.ofState s0B) ∗ P_pre)
        (fun pc' => ∃ₛ rb', ⌜P_reg pc' rb'⌝ ∗ regsOwn rb' ∗ R_post pc' rb'))
    (hicache : ∀ a, frozenDom a = true → s0B.mem.perm a = some Perm.rx → s0B.icache a = .synced := by
      first
      | (intro _ _ _; rfl)
      | (with_reducible assumption)
      | (intro a _ _; apply _root_.AtomSep.loadState_icache_of_eq; (with_reducible assumption); rfl)
      | (intro a _ _; exact congrFun (by with_reducible assumption) a)) :
    (∃ sB', Step Program.pureMem s0B sB') ∧
    ∀ sB', Step Program.pureMem s0B sB' →
      StepReaches Program.pureMem (fun sf =>
        ∃ h_post : GroundHeap,
          sf.status = .Running ∧
          P_reg sf.pc (MachineRegs.ofState sf) ∧
          h_post.Disjoint h_frame ∧
          (h_post.union h_frame).Matches sf.mem ∧
          GroundHoldsAt sf h_post (R_post sf.pc (MachineRegs.ofState sf))) sB' := by
  have hSR := bigStep_stepB_reaches hrun hpc hva hsig hd hm hfrozen hctx hpre hreaches hicache
  exact stepReaches_split_first hSR (fun ⟨_, _, hP, _, _, _⟩ => hNotEntry hP)

/-! ## 4. Mode 2a & 2b: Unary `A` + Targeted Angelic `SVC #0` Witnesses -/

/-- **Mode 2a (`bigStep_stepA_reaches`)**: lift any unary `AtomSep.Reaches` theorem on reference
    binary `A` directly into existential `Steps` (with updated `MemCoupling`), requiring zero
    angelic rewrite of ProofLib V4 or `VerifiedLibraries`. -/
public theorem bigStep_stepA_reaches {ms : MemScale} {mA0 : Nat} {s0A sB : State}
    {entryPc : BitVec 64} {h_pre h_frame : GroundHeap} {frozenDom : BitVec 64 → Bool}
    {ctx P_pre : SepProp} {P_reg : BitVec 64 → MachineRegs → Prop}
    {R_post : BitVec 64 → MachineRegs → SepProp}
    [hns : ∀ pc' rb', SepNoStop (R_post pc' rb')]
    (mc : MemCoupling ms mA0 s0A sB)
    (hrun : s0A.status = .Running) (hpc : s0A.pc = entryPc)
    (hva : UserVaMappedMem s0A.mem) (hsig : SigStateInvState s0A)
    (hd : h_pre.Disjoint h_frame) (hm : (h_pre.union h_frame).Matches s0A.mem)
    (hfrozen : ∀ a, frozenDom a = true →
      (s0A.mem.perm a = some Perm.rx ∨ s0A.mem.perm a = some Perm.ro) ∧
      s0A.mem.isLazyFree a = false)
    (hctx : memPool s0A.mem frozenDom ⊢ |==> ctx)
    (hpre : GroundHoldsAt s0A h_pre P_pre)
    (hreaches :
      Reaches (fun _ => False) entryPc
        (ctx ∗ regsOwn (MachineRegs.ofState s0A) ∗ P_pre)
        (fun pc' => ∃ₛ rb', ⌜P_reg pc' rb'⌝ ∗ regsOwn rb' ∗ R_post pc' rb'))
    (hicache : ∀ a, frozenDom a = true → s0A.mem.perm a = some Perm.rx → s0A.icache a = .synced := by
      first
      | (intro _ _ _; rfl)
      | (with_reducible assumption)
      | (intro a _ _; apply _root_.AtomSep.loadState_icache_of_eq; (with_reducible assumption); rfl)
      | (intro a _ _; exact congrFun (by with_reducible assumption) a)) :
    ∃ (sfA : State) (h_post : GroundHeap) (_mc' : MemCoupling ms mA0 sfA sB),
      Steps Program.pureMem s0A sfA ∧
      sfA.status = .Running ∧
      P_reg sfA.pc (MachineRegs.ofState sfA) ∧
      h_post.Disjoint h_frame ∧
      (h_post.union h_frame).Matches sfA.mem ∧
      GroundHoldsAt sfA h_post (R_post sfA.pc (MachineRegs.ofState sfA)) := by
  have hSR := Reaches.ground_adequacy_stepReaches hrun hpc hva hsig hd hm hfrozen hctx hpre hreaches hicache
  rcases stepReaches_to_angelic hSR with ⟨sfA, hSteps, h_post, hRun', hPreg, hd', hm', hPost⟩
  exact ⟨sfA, h_post, mc.stepA, hSteps, hRun', hPreg, hd', hm', hPost⟩

/-- Non-empty Mode 2a variant producing `StepsPlus` on `A` whenever `¬ P_reg s0A.pc (ofState s0A)`. -/
public theorem bigStep_stepA_reaches_plus {ms : MemScale} {mA0 : Nat} {s0A sB : State}
    {entryPc : BitVec 64} {h_pre h_frame : GroundHeap} {frozenDom : BitVec 64 → Bool}
    {ctx P_pre : SepProp} {P_reg : BitVec 64 → MachineRegs → Prop}
    {R_post : BitVec 64 → MachineRegs → SepProp}
    [hns : ∀ pc' rb', SepNoStop (R_post pc' rb')]
    (mc : MemCoupling ms mA0 s0A sB)
    (hNotEntry : ¬ P_reg s0A.pc (MachineRegs.ofState s0A))
    (hrun : s0A.status = .Running) (hpc : s0A.pc = entryPc)
    (hva : UserVaMappedMem s0A.mem) (hsig : SigStateInvState s0A)
    (hd : h_pre.Disjoint h_frame) (hm : (h_pre.union h_frame).Matches s0A.mem)
    (hfrozen : ∀ a, frozenDom a = true →
      (s0A.mem.perm a = some Perm.rx ∨ s0A.mem.perm a = some Perm.ro) ∧
      s0A.mem.isLazyFree a = false)
    (hctx : memPool s0A.mem frozenDom ⊢ |==> ctx)
    (hpre : GroundHoldsAt s0A h_pre P_pre)
    (hreaches :
      Reaches (fun _ => False) entryPc
        (ctx ∗ regsOwn (MachineRegs.ofState s0A) ∗ P_pre)
        (fun pc' => ∃ₛ rb', ⌜P_reg pc' rb'⌝ ∗ regsOwn rb' ∗ R_post pc' rb'))
    (hicache : ∀ a, frozenDom a = true → s0A.mem.perm a = some Perm.rx → s0A.icache a = .synced := by
      first
      | (intro _ _ _; rfl)
      | (with_reducible assumption)
      | (intro a _ _; apply _root_.AtomSep.loadState_icache_of_eq; (with_reducible assumption); rfl)
      | (intro a _ _; exact congrFun (by with_reducible assumption) a)) :
    ∃ (sfA : State) (h_post : GroundHeap) (_mc' : MemCoupling ms mA0 sfA sB),
      StepsPlus Program.pureMem s0A sfA ∧
      sfA.status = .Running ∧
      P_reg sfA.pc (MachineRegs.ofState sfA) ∧
      h_post.Disjoint h_frame ∧
      (h_post.union h_frame).Matches sfA.mem ∧
      GroundHoldsAt sfA h_post (R_post sfA.pc (MachineRegs.ofState sfA)) := by
  have hSR := Reaches.ground_adequacy_stepReaches hrun hpc hva hsig hd hm hfrozen hctx hpre hreaches hicache
  rcases stepReaches_to_angelic_plus hSR (fun ⟨_, _, hP, _, _, _⟩ => hNotEntry hP) with
    ⟨sfA, hPlus, h_post, hRun', hPreg, hd', hm', hPost⟩
  exact ⟨sfA, h_post, mc.stepA, hPlus, hRun', hPreg, hd', hm', hPost⟩

/-- **Mode 2b (`bigStep_stepA_angelicSvc`)**: advance reference `A` across a single non-deterministic
    `SVC #0` instruction by supplying an explicit witness `sRaw` satisfying `prog.svc sA sRaw`. -/
public theorem bigStep_stepA_angelicSvc {prog : Program} {sA sRaw : State}
    (hrun : sA.status = .Running)
    (hfetch : prog.fetchState sA = some (.system false 0#16))
    (hsvc : prog.svc sA sRaw)
    (hvl : sRaw.sve.vlLen = sA.sve.vlLen := by rfl)
    (hmov : sA.sve.pendingMovprfx = none := by first | assumption | rfl)
    (hmovRaw : sRaw.sve.pendingMovprfx = none := by first | exact hmov | assumption | rfl) :
    StepsPlus prog sA (wrapSvcState sA sRaw) :=
  StepsPlus.single (Step.exec_svc hrun hfetch hmov ⟨sRaw, sRaw.sve, hsvc, hvl, hmovRaw, rfl⟩)

/-- Targeted angelic witness for Linux `getrandom(buf, count, flags)` (`SYS_GETRANDOM = 278`):
    chooses an arbitrary `chosenBytes` of length `count.toNat` on reference `A` so `A`'s branch
    matches `B`'s canonical choice. -/
public theorem angelic_getrandom_step {sA : State} (chosenBytes : List (BitVec 8))
    (hrun : sA.status = .Running)
    (hfetch : Program.pureMem.fetchState sA = some (.system false 0#16))
    (hnr : sA.readReg64 Reg.x8 = SYS_GETRANDOM)
    (hflagsOk :
      let flags := (sA.readReg64 Reg.x2).truncate 32
      (flags &&& ~~~GRND_KNOWN_MASK) = 0#32 ∧
      (flags &&& (GRND_RANDOM ||| GRND_INSECURE)) ≠ (GRND_RANDOM ||| GRND_INSECURE))
    (hcountPos : sA.readReg64 Reg.x1 ≠ 0#64)
    (hcountLe : (sA.readReg64 Reg.x1).toNat ≤ MAX_RW_COUNT)
    (hcanW : sA.mem.canWrite (sA.readReg64 Reg.x0) (sA.readReg64 Reg.x1).toNat = true)
    (hlen : chosenBytes.length = (sA.readReg64 Reg.x1).toNat)
    (hmov : sA.sve.pendingMovprfx = none := by first | assumption | rfl) :
    let sRaw := applySyscallResult sA
      (AsmCore.SyscallResult.retVal (sA.mem.writeBytes (sA.readReg64 Reg.x0) chosenBytes) sA.os
        (sA.readReg64 Reg.x1))
    StepsPlus Program.pureMem sA (wrapSvcState sA sRaw) := by
  intro sRaw
  apply bigStep_stepA_angelicSvc (sRaw := sRaw) hrun hfetch (hmov := hmov) (hmovRaw := hmov)
  have hFind : Syscall.standardTable.find? (·.1 == SYS_GETRANDOM) =
      some (SYS_GETRANDOM, execGetrandomRel) := rfl
  change Syscall.dispatch Syscall.standardTable sA sRaw
  unfold Syscall.dispatch
  rw [hnr, hFind]
  dsimp only [execGetrandomRel, AsmCore.execGetrandomRel, arm64Args]
  have hF1 : (((sA.readReg64 Reg.x2).truncate 32 &&& ~~~GRND_KNOWN_MASK) != 0#32) = false := by
    simp [hflagsOk.1]
  have hF2 : (((sA.readReg64 Reg.x2).truncate 32 &&& (GRND_RANDOM ||| GRND_INSECURE)) ==
      (GRND_RANDOM ||| GRND_INSECURE)) = false := by
    simp [hflagsOk.2]
  have hGt : ¬ (sA.readReg64 Reg.x1).toNat > MAX_RW_COUNT := Nat.not_lt.mpr hcountLe
  have hNe0 : (sA.readReg64 Reg.x1 == 0#64) = false := by simp [hcountPos]
  simp only [hF1, hF2, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hGt, hNe0, hcanW, Bool.not_true]
  exact ⟨chosenBytes, hlen, rfl⟩

/-- Targeted angelic witness for Linux `clock_gettime(clk_id, tp)` (`SYS_CLOCK_GETTIME = 113`):
    chooses an arbitrary normalized `ts : Timespec` on reference `A`. -/
public theorem angelic_clockGettime_step {sA : State} (ts : Timespec)
    (hrun : sA.status = .Running)
    (hfetch : Program.pureMem.fetchState sA = some (.system false 0#16))
    (hnr : sA.readReg64 Reg.x8 = SYS_CLOCK_GETTIME)
    (hclk : ((sA.readReg64 Reg.x0).truncate 32).toNat ≤ 7)
    (hcanW : sA.mem.canWrite (sA.readReg64 Reg.x1) 16 = true)
    (hmov : sA.sve.pendingMovprfx = none := by first | assumption | rfl)
    (htpVa : (sA.readReg64 Reg.x1).toNat + 16 ≤ USER_VA_LIMIT := by first | assumption | omega) :
    let sRaw := applySyscallResult sA
      (AsmCore.SyscallResult.retVal (sA.mem.writeBytes (sA.readReg64 Reg.x1) (AsmCore.encodeTimespec ts))
        sA.os 0#64)
    StepsPlus Program.pureMem sA (wrapSvcState sA sRaw) := by
  intro sRaw
  apply bigStep_stepA_angelicSvc (sRaw := sRaw) hrun hfetch (hmov := hmov) (hmovRaw := hmov)
  have hFind : Syscall.standardTable.find? (·.1 == SYS_CLOCK_GETTIME) =
      some (SYS_CLOCK_GETTIME, execClockGettimeRel) := rfl
  change Syscall.dispatch Syscall.standardTable sA sRaw
  unfold Syscall.dispatch
  rw [hnr, hFind]
  dsimp only [execClockGettimeRel, AsmCore.execClockGettimeRel, arm64Args, arm64Abi]
  have hNotGt : ¬ ((sA.readReg64 Reg.x0).truncate 32).toNat > 7 := Nat.not_lt.mpr hclk
  have hVa : (sA.readReg64 Reg.x1).toNat + AsmCore.TIMESPEC_SIZE ≤ (BitVec.ofNat 64 USER_VA_LIMIT).toNat := by
    simpa [AsmCore.TIMESPEC_SIZE, USER_VA_LIMIT] using htpVa
  simp only [hNotGt, hVa, decide_true, ↓reduceIte, hcanW, Bool.not_true, Bool.false_eq_true]
  exact ⟨ts, rfl⟩

/-! ## 5. Ghost `peakA` Credit Sync (`AtomSep.physMem` Unlock) -/

/-- Pure separation-logic credit transfer: whenever `A`'s running dynamic peak rises from `p` to
    `p' ≤ mA0`, `B` unlocks `ms.mult * (p' - p)` `AtomSep.physMem` credits out of its untouched
    `physMem (ms.mult * (mA0 - p))` reserve without needing any analytic lower bound on `A`. -/
public theorem physMem_unlock_entails (ms : MemScale) (mA0 p p' creditB : Nat)
    (hge : p ≤ p') (hle : p' ≤ mA0) :
    (physMem creditB ∗ physMem (ms.mult * (mA0 - p))) ⊢
      (physMem (creditB + ms.mult * (p' - p)) ∗ physMem (ms.mult * (mA0 - p'))) := by
  have hSplit : ms.mult * (mA0 - p) = ms.mult * (p' - p) + ms.mult * (mA0 - p') := by
    rw [← Nat.mul_add]
    congr 1
    omega
  rw [hSplit, physMem_add (ms.mult * (p' - p)) (ms.mult * (mA0 - p')),
      physMem_add creditB (ms.mult * (p' - p))]
  rw [← sepConj_assoc]
  exact Entails.refl _

/-- **Ghost `peakA` Memory Sync (`bigStep_memSync`)**: lifts `physMem_unlock_entails` directly
    onto `GroundHoldsAt` for candidate `B`'s unary heap whenever `A` advances to `sA'`. -/
public theorem bigStep_memSync {ms : MemScale} {mA0 : Nat} {sA sA' sB : State}
    {hB : GroundHeap} {creditB : Nat} {R : SepProp}
    (mc : MemCoupling ms mA0 sA sB)
    (hHold : GroundHoldsAt sB hB
      (physMem creditB ∗ physMem (ms.mult * (mA0 - mc.peakA)) ∗ R)) :
    let mc' := mc.stepA (sA' := sA')
    GroundHoldsAt sB hB
      (physMem (creditB + ms.mult * (mc'.peakA - mc.peakA)) ∗
       physMem (ms.mult * (mA0 - mc'.peakA)) ∗ R) := by
  intro mc'
  have hge : mc.peakA ≤ mc'.peakA := Nat.le_max_left _ _
  have hle : mc'.peakA ≤ mA0 := mc'.peakA_le
  have hent :
      (physMem creditB ∗ physMem (ms.mult * (mA0 - mc.peakA)) ∗ R) ⊢
      (physMem (creditB + ms.mult * (mc'.peakA - mc.peakA)) ∗
       physMem (ms.mult * (mA0 - mc'.peakA)) ∗ R) := by
    rw [← sepConj_assoc, ← sepConj_assoc]
    exact sepConj_mono_left R (physMem_unlock_entails ms mA0 mc.peakA mc'.peakA creditB hge hle)
  exact GroundHoldsAt.entails hent hHold

/-! ## 6. Trace Monotonicity of `Program.pureMem` & Standard Syscall Bundles -/

private theorem os_advancePC {OsExt VmExt : Type} (s : CpuState OsExt VmExt) :
    s.advancePC.os = s.os := rfl
private theorem os_setPC {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (p : BitVec 64) :
    (s.setPC p).os = s.os := rfl
private theorem os_setStatus {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (st : ExecStatus) :
    (s.setStatus st).os = s.os := rfl
private theorem os_setDit {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (d : Bool) :
    (s.setDit d).os = s.os := rfl
private theorem os_setFpsr {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (f : BitVec 32) :
    (s.setFpsr f).os = s.os := rfl
private theorem os_orFpsr {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (f : BitVec 32) :
    (s.orFpsr f).os = s.os := rfl
private theorem os_setMem {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (m : Mem VmExt) :
    (s.setMem m).os = s.os := rfl
private theorem os_setPState {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (p : PState) :
    (s.setPState p).os = s.os := rfl
private theorem os_stepExclOracle {OsExt VmExt : Type} (s : CpuState OsExt VmExt) :
    s.stepExclOracle.os = s.os := rfl
private theorem os_writeReg64 {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (r : Reg) (v : BitVec 64) :
    (s.writeReg64 r v).os = s.os := by
  unfold CpuState.writeReg64; cases r <;> rfl
private theorem os_writeReg32 {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (r : Reg) (v : BitVec 32) :
    (s.writeReg32 r v).os = s.os := by
  unfold CpuState.writeReg32; exact os_writeReg64 _ _ _
private theorem os_writeReg {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (w : Width) (r : Reg) (v : BitVec 64) :
    (s.writeReg w r v).os = s.os := by
  unfold CpuState.writeReg
  cases w
  · exact os_writeReg32 _ _ _
  · exact os_writeReg64 _ _ _
private theorem os_writeVReg128 {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (r : BitVec 5) (v : BitVec 128) :
    (s.writeVReg128 r v).os = s.os := rfl
private theorem os_writeVReg64 {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (r : BitVec 5) (v : BitVec 64) :
    (s.writeVReg64 r v).os = s.os := rfl
private theorem os_writeVReg32 {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (r : BitVec 5) (v : BitVec 32) :
    (s.writeVReg32 r v).os = s.os := rfl
private theorem os_setFpcr {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (v : BitVec 32) :
    (s.setFpcr v).os = s.os := rfl
private theorem os_simdLoadRegsUntag {OsExt VmExt : Type} [VmMeta VmExt]
    (untag : BitVec 64 → BitVec 64)
    (sz : SimdMemSize) (m : Mem VmExt) (k : Nat) (vt : BitVec 5) (ea : BitVec 64)
    (s : CpuState OsExt VmExt) :
    (simdLoadRegsUntag untag sz m k vt ea s).os = s.os := by
  induction k generalizing vt ea s with
  | zero => rfl
  | succ n ih => exact ih _ _ _
private theorem os_applySimdResult {OsExt VmExt : Type} (s : CpuState OsExt VmExt)
    (rd : BitVec 5) (r : Except String (BitVec 128)) :
    (applySimdResult s rd r).os = s.os := by
  cases r <;> rfl
private theorem os_applySimdSatResult {OsExt VmExt : Type} (s : CpuState OsExt VmExt)
    (rd : BitVec 5) (r : Except String (BitVec 128)) (sat : Option (BitVec 32)) :
    (applySimdSatResult s rd r sat).os = s.os := by
  cases r <;> cases sat <;> rfl

private theorem os_ite {OsExt VmExt : Type} (c : Prop) [Decidable c]
    (a b : CpuState OsExt VmExt) :
    (if c then a else b).os = if c then a.os else b.os := by
  split <;> rfl

private theorem os_writeVReg16 {OsExt VmExt : Type} (s : CpuState OsExt VmExt)
    (r : BitVec 5) (v : BitVec 16) : (s.writeVReg16 r v).os = s.os := rfl
private theorem os_writeZReg {OsExt VmExt : Type} (s : CpuState OsExt VmExt)
    (r : BitVec 5) (v : BitVec 2048) : (s.writeZReg r v).os = s.os := rfl
private theorem os_writePReg {OsExt VmExt : Type} (s : CpuState OsExt VmExt)
    (r : BitVec 4) (v : BitVec 256) : (s.writePReg r v).os = s.os := rfl
private theorem os_writeFfr {OsExt VmExt : Type} (s : CpuState OsExt VmExt)
    (v : BitVec 256) : (s.writeFfr v).os = s.os := rfl

private theorem os_execLdN_goRegs {OsExt VmExt : Type} [VmMeta VmExt]
    (zt : BitVec 5) (loadReg : Nat → Option (BitVec 2048)) :
    ∀ (rem r : Nat) (st st' : CpuState OsExt VmExt),
      Sve.execLdN.goRegs zt loadReg rem r st = some st' →
      st'.os = st.os
  | 0, _, _, _, h => by cases h; rfl
  | rem + 1, r, st, st', h => by
    unfold Sve.execLdN.goRegs at h
    split at h
    · cases h
    · exact (os_execLdN_goRegs zt loadReg rem (r + 1) _ st' h).trans rfl

private theorem os_execLd1 {OsExt VmExt : Type} [VmMeta VmExt]
    (kind : SveLoadKind) (es msz : SveElemSize) (signed : Bool)
    (pg : BitVec 3) (zt : BitVec 5) (addr : BitVec 64) (s : CpuState OsExt VmExt) :
    (Sve.execLd1 kind es msz signed pg zt addr s).os = s.os := by
  cases kind with
  | normal | nonTemporal =>
    unfold Sve.execLd1 Sve.execLd1Normal; dsimp only; repeat (first | rfl | split)
  | firstFault | nonFault => rfl

private theorem os_execSt1 {OsExt VmExt : Type} [VmMeta VmExt]
    (es msz : SveElemSize) (pg : BitVec 3) (zt : BitVec 5)
    (addr : BitVec 64) (s : CpuState OsExt VmExt) :
    (Sve.execSt1 es msz pg zt addr s).os = s.os := by
  unfold Sve.execSt1; dsimp only; split <;> rfl

private theorem os_execLd1rq {OsExt VmExt : Type} [VmMeta VmExt]
    (es : SveElemSize) (pg : BitVec 3) (zt : BitVec 5)
    (addr : BitVec 64) (s : CpuState OsExt VmExt) :
    (Sve.execLd1rq es pg zt addr s).os = s.os := by
  unfold Sve.execLd1rq; dsimp only; split <;> rfl

private theorem os_execLdN {OsExt VmExt : Type} [VmMeta VmExt]
    (nreg : Nat) (es : SveElemSize) (pg : BitVec 3) (zt : BitVec 5)
    (addr : BitVec 64) (s : CpuState OsExt VmExt) :
    (Sve.execLdN nreg es pg zt addr s).os = s.os := by
  unfold Sve.execLdN; dsimp only
  cases hg : Sve.execLdN.goRegs zt _ nreg 0 s with
  | none => rfl
  | some st => exact os_execLdN_goRegs zt _ nreg 0 s st hg

private theorem os_execStN {OsExt VmExt : Type} [VmMeta VmExt]
    (nreg : Nat) (es : SveElemSize) (pg : BitVec 3) (zt : BitVec 5)
    (addr : BitVec 64) (s : CpuState OsExt VmExt) :
    (Sve.execStN nreg es pg zt addr s).os = s.os := by
  unfold Sve.execStN; dsimp only; split <;> rfl

private theorem os_execSveMemOrCtrl? {OsExt VmExt : Type} [VmMeta VmExt]
    (op : SveInstr) (s s' : CpuState OsExt VmExt)
    (h : Sve.execMemOrCtrl? op s = some s') : s'.os = s.os := by
  cases op <;> (
    dsimp only [Sve.execMemOrCtrl?] at h
    repeat (first
      | (cases h <;> first
          | rfl
          | exact os_execLd1 _ _ _ _ _ _ _ _
          | exact os_execSt1 _ _ _ _ _ _
          | exact os_execLd1rq _ _ _ _ _
          | exact os_execLdN _ _ _ _ _ _
          | exact os_execStN _ _ _ _ _ _
          | (rw [os_advancePC, os_writeZReg])
          | (rw [os_advancePC, os_writeFfr])
          | (simp only [os_advancePC, os_setPState, os_writePReg, os_ite, ite_self]))
      | split at h))

private theorem os_execSveArith? {OsExt VmExt : Type} [VmMeta VmExt]
    (op : SveInstr) (s s' : CpuState OsExt VmExt)
    (h : Sve.execArith? op s = some s') : s'.os = s.os := by
  cases op <;> (
    dsimp only [Sve.execArith?] at h
    repeat (first
      | (cases h <;> first | rfl | (simp only [os_advancePC, os_writeReg64, os_writeVReg128,
          os_writeZReg, os_writePReg, os_setPState, os_ite, ite_self]))
      | split at h))

private theorem os_execSveFp? {OsExt VmExt : Type} [VmMeta VmExt]
    (op : SveInstr) (s s' : CpuState OsExt VmExt)
    (h : Sve.execFp? op s = some s') : s'.os = s.os := by
  cases op <;> (
    dsimp only [Sve.execFp?] at h
    repeat (first
      | (cases h <;> first | rfl | (simp only [os_advancePC, os_orFpsr, os_writeVReg16,
          os_writeVReg32, os_writeVReg64, os_writeZReg, os_writePReg]))
      | split at h))

private theorem os_execSveInst {OsExt VmExt : Type} [VmMeta VmExt]
    (op : SveInstr) (s : CpuState OsExt VmExt) :
    (execSveInst op s).os = s.os := by
  unfold execSveInst
  split
  · rfl
  · split
    · rfl
    · cases h1 : Sve.execMemOrCtrl? op s with
      | some s' => exact os_execSveMemOrCtrl? op s s' h1
      | none =>
        cases h2 : Sve.execArith? op s with
        | some s' => exact os_execSveArith? op s s' h2
        | none =>
          cases h3 : Sve.execFp? op s with
          | some s' => exact os_execSveFp? op s s' h3
          | none => rfl

private theorem ite_os_eq {OsExt VmExt : Type} {c : Prop} [inst : Decidable c]
    {a b : CpuState OsExt VmExt} {o : OsExt}
    (ha : a.os = o) (hb : b.os = o) : (if c then a else b).os = o := by
  cases inst <;> assumption

private theorem ite_bool_os_eq {OsExt VmExt : Type} {b : Bool}
    {t e : CpuState OsExt VmExt} {o : OsExt}
    (ht : t.os = o) (he : e.os = o) : (if b = true then t else e).os = o := by
  cases b <;> assumption

/-- Every non-`SVC #0` AArch64 instruction leaves `s.os` (and thus `s.trace`) completely unchanged. -/
public theorem execInstPure_os {OsExt VmExt : Type} [VmMeta VmExt]
    (inst : Instr) (s : CpuState OsExt VmExt) :
    (execInstPure inst s).os = s.os := by
  cases inst with
  | sve op => exact os_execSveInst op s
  | simdElem op =>
    dsimp only [execInstPure]
    split
    · rfl
    · with_reducible apply ite_bool_os_eq
      · rfl
      · exact os_applySimdSatResult ..
  | simdScalar op =>
    dsimp only [execInstPure]
    with_reducible apply ite_bool_os_eq
    · rfl
    · exact os_applySimdSatResult ..
  | simdThreeSame q u size rm opcode rn rd =>
    dsimp only [execInstPure]
    with_reducible apply ite_bool_os_eq
    · cases u
      · rcases size with ⟨⟨_ | _ | _ | _ | _, hlt⟩⟩
        · rfl
        · rfl
        · rfl
        · rfl
        · omega
      · rcases size with ⟨⟨_ | _ | _ | _ | _, hlt⟩⟩
        · rfl
        · rfl
        · exact os_applySimdSatResult ..
        · exact os_applySimdSatResult ..
        · omega
    · repeat (first
        | rfl
        | exact os_applySimdResult ..
        | exact os_applySimdSatResult ..
        | with_reducible apply ite_bool_os_eq
        | with_reducible apply ite_os_eq)
  | simdLdSt1Multi isLoad q _ nregs rn postIdx rm vt =>
    dsimp only [execInstPure]
    with_reducible apply ite_bool_os_eq
    · rfl
    · with_reducible apply ite_bool_os_eq
      · rfl
      · cases isLoad
        · simp only [Bool.false_eq_true, ↓reduceIte]
          with_reducible apply ite_bool_os_eq
          · rfl
          · cases postIdx <;> rfl
        · simp only [↓reduceIte]
          with_reducible apply ite_bool_os_eq
          · rfl
          · cases postIdx
            · exact os_simdLoadRegsUntag ..
            · exact os_simdLoadRegsUntag ..
  | _ =>
    dsimp only [execInstPure, execLdr, execLdrLit, execStr, execLdp, execStp,
      execAddSubImm, execAddSubExt, execAddSubShift, execAddSubCarry,
      execLogicalImm, execLogicalShift, execMoveWide, execBitfield,
      execCondCompare, execCondSelect, execDataProc1, execDataProc2, execDataProc3]
    repeat (first
      | rfl
      | exact os_applySimdResult ..
      | exact os_applySimdSatResult ..
      | with_reducible apply ite_bool_os_eq
      | with_reducible apply ite_os_eq
      | (simp only [CpuState.advancePC, CpuState.setPState,
          CpuState.writeVReg128, os_writeReg64, os_writeReg]; rfl)
      | split)

private theorem execInstCore_os {OsExt VmExt : Type} [VmMeta VmExt]
    (inst : Instr) (s s' : CpuState OsExt VmExt)
    (hRel : (execInstCore inst s).Rel s') : s'.os = s.os := by
  unfold execInstCore at hRel
  split at hRel
  · dsimp only at hRel
    split at hRel
    · dsimp only [ExecResult.Rel] at hRel; rw [hRel]; rfl
    · split at hRel
      · dsimp only [ExecResult.Rel] at hRel; rw [hRel]; rfl
      · dsimp only [ExecResult.Rel] at hRel; rcases hRel with ⟨_, rfl⟩; rfl
  · dsimp only [ExecResult.Rel] at hRel; rw [hRel]; exact execInstPure_os inst s

private theorem execInst_os {OsExt VmExt : Type} [VmMeta VmExt]
    (inst : Instr) (s s' : CpuState OsExt VmExt)
    (hRel : (execInst inst s).Rel s') : s'.os = s.os := by
  unfold execInst at hRel
  split at hRel
  · split at hRel
    · dsimp only at hRel
      exact execInstCore_os inst { s with sve := { s.sve with pendingMovprfx := none } } s' hRel
    · dsimp only [ExecResult.Rel] at hRel; rw [hRel]; rfl
  · exact execInstCore_os inst s s' hRel

/-- Trace monotonicity for any `Program.pureWithSvc svc` whose `svc` relation extends `s.trace`. -/
public theorem traceMonotone_pureWithSvc {svc : Syscall.SyscallRel} {threading : ThreadingMode}
    (hSvc : ∀ s s', svc s s' → s.trace <+: s'.trace) :
    TraceMonotone (Program.pureWithSvc svc threading) := by
  intro s s' hStep
  cases hStep with
  | exec _ _ _ hRel =>
      have hos : s'.os = s.os := execInst_os _ s s' hRel
      show s.os.trace <+: s'.os.trace
      rw [hos]
      exact List.prefix_refl _
  | exec_svc _ _ _ hRel =>
      rcases hRel with ⟨sRaw, _, hS, _, _, rfl⟩
      exact hSvc s sRaw hS
  | exec_svc_movprfx _ _ _ =>
      exact List.prefix_refl _
  | halt_unmapped _ _ =>
      exact List.prefix_refl _

/-- `Program.noSyscalls` is trace-monotone. -/
public theorem traceMonotone_noSyscalls : TraceMonotone Program.noSyscalls := by
  apply traceMonotone_pureWithSvc
  intro s s' h
  dsimp only [Syscall.none, Syscall.dispatch, List.find?] at h
  rw [h]
  exact List.prefix_refl _

private theorem traceMonotone_dispatch {table : List (BitVec 64 × Syscall.SyscallRel)}
    (hAll : ∀ p ∈ table, ∀ s s', p.2 s s' → s.trace <+: s'.trace) :
    ∀ s s', Syscall.dispatch table s s' → s.trace <+: s'.trace := by
  intro s s' h
  unfold Syscall.dispatch at h
  cases hFind : table.find? (·.1 == s.readReg64 Reg.x8) with
  | none =>
      rw [hFind] at h; rw [h]; exact List.prefix_refl _
  | some p =>
      rw [hFind] at h; exact hAll p (List.mem_of_find?_eq_some hFind) s s' h

private theorem tracePrefix_ite {os : LinuxOsState} {c : Prop} [Decidable c]
    {a b : AsmCore.SyscallResult}
    (ha : os.trace <+: a.os.trace) (hb : os.trace <+: b.os.trace) :
    os.trace <+: (if c then a else b).os.trace := by
  split <;> assumption

private theorem fsizeExceededResult_trace_eq (mem : Memory) (os : LinuxOsState) :
    (AsmCore.fsizeExceededResult mem os).os.trace = os.trace := by
  unfold AsmCore.fsizeExceededResult; dsimp only
  split
  · rfl
  · split <;> rfl

private theorem tracePrefix_ite_err {α : Type} {os : LinuxOsState} {c : Prop} [Decidable c]
    {r : AsmCore.SyscallResult} {a : α} {res : AsmCore.SyscallResult}
    (h : (if c then Except.error r else Except.ok a) = .error res)
    (hr : os.trace <+: r.os.trace) :
    os.trace <+: res.os.trace := by
  split at h
  · cases h; exact hr
  · cases h

private theorem tracePrefix_option_res {os : LinuxOsState}
    {e : Option AsmCore.SyscallResult} {f : AsmCore.SyscallResult}
    (hsome : ∀ r, e = some r → os.trace <+: r.os.trace)
    (hnone : os.trace <+: f.os.trace) :
    os.trace <+: (match e with | some r => r | none => f).os.trace := by
  cases e with
  | some r => exact hsome r rfl
  | none => exact hnone

private theorem tracePrefix_fsizeErr {os : LinuxOsState} {c1 : Prop} [Decidable c1]
    {rlim : Option Nat} {c2 : Nat → Prop} [∀ n, Decidable (c2 n)]
    {r res : AsmCore.SyscallResult}
    (h : (if c1 then match rlim with | some lim => if c2 lim then some r else none | none => none else none) = some res)
    (hr : os.trace <+: r.os.trace) :
    os.trace <+: res.os.trace := by
  split at h
  · cases rlim with
    | none => cases h
    | some lim =>
      dsimp only at h
      split at h
      · cases h; exact hr
      · cases h
  · cases h

private theorem execEventfdRead_trace_eq (abi : AsmCore.SyscallAbi) (buf count fd : BitVec 64)
    (desc : AsmCore.FdEntry) (efd : AsmCore.EventfdDesc) (mem : Memory) (os : LinuxOsState) :
    (AsmCore.execEventfdRead abi buf count fd desc efd mem os).os.trace = os.trace := by
  unfold AsmCore.execEventfdRead; dsimp only
  repeat (first | rfl | split)

private theorem execEventfdWrite_trace_eq (abi : AsmCore.SyscallAbi) (buf count fd : BitVec 64)
    (desc : AsmCore.FdEntry) (efd : AsmCore.EventfdDesc) (mem : Memory) (os : LinuxOsState) :
    (AsmCore.execEventfdWrite abi buf count fd desc efd mem os).os.trace = os.trace := by
  unfold AsmCore.execEventfdWrite; dsimp only
  repeat (first | rfl | split)

private theorem execRead_trace_prefix_raw (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs)
    (mem : Memory) (os : LinuxOsState) :
    os.trace <+: (AsmCore.execRead abi args mem os).os.trace := by
  unfold AsmCore.execRead
  dsimp only
  cases os.fs.lookupFd (args.a0.truncate 32) with
  | errno _ | trap _ => exact List.prefix_refl _
  | ok p =>
    rcases p with ⟨fd, desc⟩
    dsimp only
    repeat (first
      | exact List.prefix_refl _
      | exact ⟨_, rfl⟩
      | (rw [execEventfdRead_trace_eq]; exact List.prefix_refl _)
      | apply tracePrefix_ite
      | (cases os.fs.stdinQueue; dsimp only)
      | (cases desc.kind; dsimp only))

private theorem execWriteCommon_trace_prefix (useOffset : Bool)
    (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs)
    (mem : Memory) (os : LinuxOsState) :
    os.trace <+: (AsmCore.execWriteCommon abi args mem os useOffset).os.trace := by
  unfold AsmCore.execWriteCommon
  dsimp only
  apply tracePrefix_ite; · exact List.prefix_refl _
  cases os.fs.lookupFdSlot (args.a0.truncate 32) with
  | errno _ | trap _ => exact List.prefix_refl _
  | ok p =>
    rcases p with ⟨fd32, slot, ofd⟩
    dsimp only [AsmCore.FdEntry.ofSlotOfd]
    repeat (first
      | exact List.prefix_refl _
      | exact ⟨_, rfl⟩
      | (rw [execEventfdWrite_trace_eq]; exact List.prefix_refl _)
      | apply tracePrefix_ite
      | (cases os.fs.stdioKindOfSlot _ _ _; dsimp only)
      | (cases os.fs.stdioOutputStream? _ _; dsimp only)
      | (cases ofd.kind; dsimp only))
    all_goals
      cases os.rlimits.rlimFsize with
      | none =>
          dsimp only
          repeat (first | exact List.prefix_refl _ | exact ⟨_, rfl⟩ | apply tracePrefix_ite)
      | some lim =>
          dsimp only
          split
          · rename_i res hres
            exact tracePrefix_ite_err hres (by rw [fsizeExceededResult_trace_eq]; exact List.prefix_refl _)
          · repeat (first | exact List.prefix_refl _ | exact ⟨_, rfl⟩ | apply tracePrefix_ite)

private theorem execWrite_trace_prefix_raw (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs)
    (mem : Memory) (os : LinuxOsState) :
    os.trace <+: (AsmCore.execWrite abi args mem os).os.trace :=
  execWriteCommon_trace_prefix false abi args mem os

private theorem execPwrite64_trace_prefix_raw (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs)
    (mem : Memory) (os : LinuxOsState) :
    os.trace <+: (AsmCore.execPwrite64 abi args mem os).os.trace :=
  execWriteCommon_trace_prefix true abi args mem os

private theorem execIovLoop_trace_prefix
    (step : AsmCore.SyscallHandler)
    (hStep : ∀ abi args mem os, os.trace <+: (step abi args mem os).os.trace)
    (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs)
    (mem : Memory) (os : LinuxOsState) (acc : Nat) (segs : List (BitVec 64 × BitVec 64)) :
    os.trace <+: (AsmCore.execIovLoop step abi args mem os acc segs).os.trace := by
  induction segs generalizing mem os acc with
  | nil =>
      simp only [AsmCore.execIovLoop, AsmCore.SyscallResult.retVal]
      exact List.prefix_refl _
  | cons seg rest ih =>
      unfold AsmCore.execIovLoop
      have h1 := hStep abi { args with a1 := seg.1, a2 := seg.2 } mem os
      cases hst : (step abi { args with a1 := seg.1, a2 := seg.2 } mem os).status <;>
        simp only [hst]
      · repeat (first | split |
          (simp only [AsmCore.SyscallResult.retVal, AsmCore.SyscallResult.trap]; exact h1) |
          exact h1.trans (ih _ _ _))
      all_goals exact h1

private theorem readIovecs_error_trace_eq (mem : Memory) (os : LinuxOsState)
    (vec : BitVec 64) (n : Nat) {r : AsmCore.SyscallResult}
    (h : AsmCore.readIovecs mem os vec n = .error r) :
    r.os.trace = os.trace := by
  induction n generalizing vec with
  | zero => simp [AsmCore.readIovecs] at h
  | succ k ih =>
      unfold AsmCore.readIovecs at h
      split at h
      · cases h; rfl
      · split at h
        · cases h; rfl
        · dsimp only at h
          split at h
          · cases h; rfl
          · cases hRec : AsmCore.readIovecs mem os (vec + 16#64) k with
            | error r' => rw [hRec] at h; cases h; exact ih _ hRec
            | ok _ => rw [hRec] at h; cases h

private theorem execRwvCommon_trace_prefix
    (step : AsmCore.SyscallHandler)
    (hStep : ∀ abi args mem os, os.trace <+: (step abi args mem os).os.trace)
    (isRead : Bool) (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs)
    (mem : Memory) (os : LinuxOsState) :
    os.trace <+: (AsmCore.execRwvCommon step isRead abi args mem os).os.trace := by
  unfold AsmCore.execRwvCommon
  dsimp only
  apply tracePrefix_ite
  · repeat (apply tracePrefix_ite; · exact List.prefix_refl _)
    cases hR : AsmCore.readIovecs mem os args.a1 (BitVec.truncate 32 args.a2).toNat with
    | error r =>
      dsimp only
      rw [readIovecs_error_trace_eq mem os _ _ hR]
      exact List.prefix_refl _
    | ok segs =>
      dsimp only
      repeat (first | exact List.prefix_refl _ | apply tracePrefix_ite)
  · cases hst : (step abi { args with a1 := 0#64, a2 := 0#64 } mem os).status <;>
      dsimp only
    · repeat (apply tracePrefix_ite; · exact List.prefix_refl _)
      cases hR : AsmCore.readIovecs mem os args.a1 (BitVec.truncate 32 args.a2).toNat with
      | error r =>
          dsimp only
          rw [readIovecs_error_trace_eq mem os _ _ hR]
          exact List.prefix_refl _
      | ok segs =>
          dsimp only
          repeat (apply tracePrefix_ite; · exact List.prefix_refl _)
          cases os.fs.lookupFd (args.a0.truncate 32) with
          | errno _ | trap _ => exact List.prefix_refl _
          | ok p =>
            rcases p with ⟨_, desc⟩
            dsimp only
            apply tracePrefix_ite; · exact List.prefix_refl _
            apply tracePrefix_ite
            · cases os.rlimits.rlimFsize with
              | none => exact execIovLoop_trace_prefix step hStep abi args mem os 0 _
              | some lim =>
                dsimp only
                apply tracePrefix_ite
                · rw [fsizeExceededResult_trace_eq]; exact List.prefix_refl _
                · exact execIovLoop_trace_prefix step hStep abi args mem os 0 _
            · exact execIovLoop_trace_prefix step hStep abi args mem os 0 _
    all_goals (simp only [AsmCore.SyscallResult.halt]; exact List.prefix_refl _)

private theorem execReadRel_trace_prefix {s s' : State} (h : execReadRel s s') :
    s.trace <+: s'.trace := by
  dsimp only [execReadRel, AsmCore.execReadRel, AsmCore.execDevUrandomReadRel] at h
  cases hlu : s.os.fs.lookupFd ((s.readReg64 Reg.x0).truncate 32) with
  | errno _ | trap _ =>
    rw [hlu] at h; rw [h]; exact execRead_trace_prefix_raw arm64Abi (arm64Args s) s.mem s.os
  | ok p =>
    rcases p with ⟨_, desc⟩
    rw [hlu] at h; dsimp only at h
    by_cases hk : (desc.kind == .devUrandom) = true
    · simp only [hk, ↓reduceIte] at h
      repeat (first
        | split at h
        | (rcases h with ⟨_, _, h⟩; rw [h]; exact List.prefix_refl _)
        | (rw [h]; exact List.prefix_refl _))
    · simp only [hk] at h; rw [h]
      exact execRead_trace_prefix_raw arm64Abi (arm64Args s) s.mem s.os

/-- `Program.stdioCli` is trace-monotone (`read`, `write`, `readv`, `writev`, `exit`, `exit_group`). -/
public theorem traceMonotone_stdioCli : TraceMonotone Program.stdioCli := by
  apply traceMonotone_pureWithSvc
  apply traceMonotone_dispatch
  intro p hp s s' h
  simp only [Syscall.stdioTable, Arm64.liftTable, AsmCore.Syscall.stdioTable,
    List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact execReadRel_trace_prefix h
  · rw [h]; exact execWrite_trace_prefix_raw arm64Abi (arm64Args s) s.mem s.os
  · rw [h]; exact execRwvCommon_trace_prefix AsmCore.execRead execRead_trace_prefix_raw true _ _ _ _
  · rw [h]; exact execRwvCommon_trace_prefix AsmCore.execWrite execWrite_trace_prefix_raw false _ _ _ _
  · rw [h]; exact List.prefix_refl _
  · rw [h]; exact List.prefix_refl _

private theorem traceEq_ite {os : LinuxOsState} {c : Prop} [Decidable c]
    {a b : AsmCore.SyscallResult}
    (ha : a.os.trace = os.trace) (hb : b.os.trace = os.trace) :
    (if c then a else b).os.trace = os.trace := by
  split <;> assumption

private theorem osTrace_ite {c : Prop} [Decidable c] (a b : LinuxOsState) :
    (if c then a else b).trace = if c then a.trace else b.trace := by
  split <;> rfl

private theorem applyOpenVerdict_trace_prefix (mem : Memory) (os : LinuxOsState)
    (v : AsmCore.OpenVerdict) :
    os.trace <+: (AsmCore.applyOpenVerdict mem os v).os.trace := by
  cases v with
  | opened _ _ opt =>
      cases opt with
      | none => exact List.prefix_refl _
      | some _ => exact ⟨_, rfl⟩
  | errno _ => exact List.prefix_refl _
  | trap _ => exact List.prefix_refl _

private theorem execOpenat_trace_prefix_raw (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs)
    (mem : Memory) (os : LinuxOsState) :
    os.trace <+: (AsmCore.execOpenat abi args mem os).os.trace := by
  unfold AsmCore.execOpenat
  dsimp only
  cases AsmCore.checkOpenFlags abi (args.a2.truncate 32) with
  | some v => exact applyOpenVerdict_trace_prefix mem os v
  | none =>
      cases AsmCore.readCString mem args.a1 with
      | trap _ => exact List.prefix_refl _
      | errno _ => cases os.fs.allocFdFrom 0 <;> exact List.prefix_refl _
      | ok _ => exact applyOpenVerdict_trace_prefix mem os _

private theorem execUnlinkat_trace_prefix_raw (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs)
    (mem : Memory) (os : LinuxOsState) :
    os.trace <+: (AsmCore.execUnlinkat abi args mem os).os.trace := by
  unfold AsmCore.execUnlinkat; dsimp only
  apply tracePrefix_ite; · exact List.prefix_refl _
  cases AsmCore.readCString mem args.a1 with
  | trap _ | errno _ => exact List.prefix_refl _
  | ok rawPath =>
    dsimp only
    apply tracePrefix_ite; · exact List.prefix_refl _
    cases ((AsmCore.splitSlash rawPath).filter (!·.isEmpty)).getLast? with
    | none => exact List.prefix_refl _
    | some _ =>
      dsimp only
      cases AsmCore.resolveAtPath os.fs (args.a0.truncate 32) _ (followLast := false) with
      | trap _ | errno _ => exact List.prefix_refl _
      | ok res =>
        rcases res with ⟨parentPath?, targetPath?, targetIno?⟩
        dsimp only
        apply tracePrefix_ite; · exact List.prefix_refl _
        apply tracePrefix_ite; · exact List.prefix_refl _
        cases parentPath? with
        | none => exact List.prefix_refl _
        | some parentPath =>
          cases targetPath? with
          | none => exact List.prefix_refl _
          | some targetPath =>
            cases targetIno? with
            | none => exact List.prefix_refl _
            | some targetIno =>
              dsimp only
              cases os.fs.tree.lookupName parentPath with
              | none => exact List.prefix_refl _
              | some parentIno =>
                cases os.fs.tree.inodes targetIno with
                | none => exact List.prefix_refl _
                | some inode =>
                  dsimp only
                  cases os.fs.tree.inodes parentIno with
                  | none => exact List.prefix_refl _
                  | some parentInode =>
                    dsimp only
                    apply tracePrefix_ite
                    · cases AsmCore.checkOwnerPerm parentInode AsmCore.S_IWUSR with
                      | errno _ | trap _ => exact List.prefix_refl _
                      | ok _ => repeat (first | apply tracePrefix_ite | exact List.prefix_refl _)
                    · apply tracePrefix_ite; · exact List.prefix_refl _
                      cases AsmCore.checkOwnerPerm parentInode AsmCore.S_IWUSR with
                      | errno _ | trap _ => exact List.prefix_refl _
                      | ok _ =>
                        repeat (apply tracePrefix_ite; · exact List.prefix_refl _)
                        cases inode.content <;> first | exact List.prefix_refl _ | exact ⟨_, rfl⟩

private theorem execRenameatCommon_trace_prefix (flags : BitVec 32)
    (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs)
    (mem : Memory) (os : LinuxOsState) :
    os.trace <+: (AsmCore.execRenameatCommon flags abi args mem os).os.trace := by
  unfold AsmCore.execRenameatCommon; dsimp only
  apply tracePrefix_ite; · exact List.prefix_refl _
  apply tracePrefix_ite; · exact List.prefix_refl _
  cases AsmCore.readCString mem args.a1 with
  | trap _ | errno _ => exact List.prefix_refl _
  | ok _ =>
    dsimp only
    cases AsmCore.readCString mem args.a3 with
    | trap _ | errno _ => exact List.prefix_refl _
    | ok _ =>
      dsimp only
      apply tracePrefix_ite; · exact List.prefix_refl _
      cases AsmCore.resolveAtPath os.fs (args.a0.truncate 32) _ (followLast := false) with
      | trap _ | errno _ => exact List.prefix_refl _
      | ok res1 =>
        rcases res1 with ⟨oldParentPath?, oldPath?, oldTargetIno?⟩
        dsimp only
        apply tracePrefix_ite; · exact List.prefix_refl _
        cases AsmCore.resolveAtPath os.fs (args.a2.truncate 32) _ (followLast := false) with
        | trap _ | errno _ => exact List.prefix_refl _
        | ok res2 =>
          rcases res2 with ⟨newParentPath?, newPath?, newTargetIno?⟩
          dsimp only
          apply tracePrefix_ite; · exact List.prefix_refl _
          apply tracePrefix_ite; · exact List.prefix_refl _
          cases oldParentPath? with
          | none => exact List.prefix_refl _
          | some oldParentPath =>
            cases oldPath? with
            | none => exact List.prefix_refl _
            | some oldPath =>
              cases oldTargetIno? with
              | none => exact List.prefix_refl _
              | some oldIno =>
                cases newParentPath? with
                | none => exact List.prefix_refl _
                | some newParentPath =>
                  cases newPath? with
                  | none => exact List.prefix_refl _
                  | some newPath =>
                    dsimp only
                    cases os.fs.tree.inodes oldIno with
                    | none => exact List.prefix_refl _
                    | some oldInode =>
                      cases os.fs.tree.lookupName oldParentPath with
                      | none => exact List.prefix_refl _
                      | some oldParentIno =>
                        cases os.fs.tree.lookupName newParentPath with
                        | none => exact List.prefix_refl _
                        | some newParentIno =>
                          dsimp only
                          cases os.fs.tree.inodes oldParentIno with
                          | none => exact List.prefix_refl _
                          | some oldParentInode =>
                            cases os.fs.tree.inodes newParentIno with
                            | none => exact List.prefix_refl _
                            | some newParentInode =>
                              dsimp only
                              repeat (apply tracePrefix_ite; · exact List.prefix_refl _)
                              cases AsmCore.checkOwnerPerm oldParentInode AsmCore.S_IWUSR with
                              | errno _ | trap _ => exact List.prefix_refl _
                              | ok _ =>
                                cases AsmCore.checkOwnerPerm newParentInode AsmCore.S_IWUSR with
                                | errno _ | trap _ => exact List.prefix_refl _
                                | ok _ =>
                                  dsimp only
                                  split
                                  · exact List.prefix_refl _
                                  · split
                                    · exact List.prefix_refl _
                                    · exact List.prefix_refl _
                                    · cases oldInode.content <;> first | exact List.prefix_refl _ | exact ⟨_, rfl⟩

private theorem execFtruncate_trace_prefix_raw (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs)
    (mem : Memory) (os : LinuxOsState) :
    os.trace <+: (AsmCore.execFtruncate abi args mem os).os.trace := by
  unfold AsmCore.execFtruncate; dsimp only
  apply tracePrefix_ite; · exact List.prefix_refl _
  cases os.fs.lookupFd (args.a0.truncate 32) with
  | errno _ | trap _ => exact List.prefix_refl _
  | ok p =>
    rcases p with ⟨fd, desc⟩
    dsimp only
    repeat (first
      | exact List.prefix_refl _
      | apply tracePrefix_ite
      | (cases os.fs.stdioKindOf _ _; dsimp only))
    refine tracePrefix_option_res (fun r hr => ?_) ?_
    · exact tracePrefix_fsizeErr hr (by rw [fsizeExceededResult_trace_eq]; exact List.prefix_refl _)
    · apply tracePrefix_ite; · exact List.prefix_refl _
      cases os.fs.tree.inodes desc.ino with
      | none =>
        dsimp only
        cases (if desc.kind == AsmCore.FdKind.localFile then os.fs.tree.pathOf desc.ino else none) with
        | none => exact List.prefix_refl _
        | some _ => exact ⟨_, rfl⟩
      | some inode =>
        dsimp only
        cases inode.content with
        | opaqueFile _ | file _ =>
          cases (if desc.kind == AsmCore.FdKind.localFile then os.fs.tree.pathOf desc.ino else none) with
          | none => exact List.prefix_refl _
          | some _ => exact ⟨_, rfl⟩
        | _ => exact List.prefix_refl _

private theorem execFsync_trace_eq (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs)
    (mem : Memory) (os : LinuxOsState) :
    (AsmCore.execFsync abi args mem os).os.trace = os.trace := by
  unfold AsmCore.execFsync
  repeat (first | rfl | apply traceEq_ite | (split; try dsimp only))

private theorem execFcntl_trace_eq (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs)
    (mem : Memory) (os : LinuxOsState) :
    (AsmCore.execFcntl abi args mem os).os.trace = os.trace := by
  unfold AsmCore.execFcntl; dsimp only
  repeat (first | rfl | apply traceEq_ite | split)

private theorem execIoctl_trace_eq (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs)
    (mem : Memory) (os : LinuxOsState) :
    (AsmCore.execIoctl abi args mem os).os.trace = os.trace := by
  unfold AsmCore.execIoctl; dsimp only
  repeat (first | rfl | apply traceEq_ite | split)

private theorem execClose_trace_eq (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs)
    (mem : Memory) (os : LinuxOsState) :
    (AsmCore.execClose abi args mem os).os.trace = os.trace := by
  unfold AsmCore.execClose; dsimp only
  repeat (first | rfl | apply traceEq_ite | split)

private theorem execLseek_trace_eq (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs)
    (mem : Memory) (os : LinuxOsState) :
    (AsmCore.execLseek abi args mem os).os.trace = os.trace := by
  unfold AsmCore.execLseek; dsimp only
  repeat (first | rfl | apply traceEq_ite | split)

private theorem execMkdirat_trace_eq (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs)
    (mem : Memory) (os : LinuxOsState) :
    (AsmCore.execMkdirat abi args mem os).os.trace = os.trace := by
  unfold AsmCore.execMkdirat; dsimp only
  cases AsmCore.readCString mem args.a1 with
  | trap _ | errno _ => rfl
  | ok _ =>
    dsimp only
    apply traceEq_ite; · rfl
    apply traceEq_ite; · rfl
    cases AsmCore.resolveAtPath os.fs (args.a0.truncate 32) _ (followLast := false) with
    | trap _ | errno _ => rfl
    | ok res =>
      rcases res with ⟨parentPath?, newPath?, target?⟩
      cases target? with
      | some _ => rfl
      | none =>
        cases parentPath? with
        | none => cases newPath? <;> rfl
        | some parentPath =>
          cases newPath? with
          | none => rfl
          | some _ =>
            dsimp only
            cases os.fs.tree.lookupName parentPath with
            | none => rfl
            | some parentIno =>
              dsimp only
              cases os.fs.tree.inodes parentIno with
              | none => rfl
              | some parentInode =>
                dsimp only
                cases AsmCore.checkOwnerPerm parentInode AsmCore.S_IWUSR <;> rfl

private theorem execSymlinkat_trace_eq (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs)
    (mem : Memory) (os : LinuxOsState) :
    (AsmCore.execSymlinkat abi args mem os).os.trace = os.trace := by
  unfold AsmCore.execSymlinkat; dsimp only
  cases AsmCore.readCBytes mem args.a0 with
  | trap _ => rfl
  | errno _ => dsimp only; cases AsmCore.readCString mem args.a2 <;> rfl
  | ok _ =>
    dsimp only
    cases AsmCore.readCString mem args.a2 with
    | trap _ => rfl
    | errno _ => exact traceEq_ite rfl rfl
    | ok _ =>
      dsimp only
      apply traceEq_ite; · rfl
      apply traceEq_ite; · rfl
      apply traceEq_ite; · rfl
      cases AsmCore.resolveAtPath os.fs (args.a1.truncate 32) _ (followLast := false) with
      | trap _ | errno _ => rfl
      | ok res =>
        rcases res with ⟨parentPath?, newPath?, target?⟩
        cases target? with
        | some _ => rfl
        | none =>
          cases parentPath? with
          | none => cases newPath? <;> rfl
          | some parentPath =>
            cases newPath? with
            | none => rfl
            | some _ =>
              dsimp only
              apply traceEq_ite; · rfl
              cases os.fs.tree.lookupName parentPath with
              | none => rfl
              | some parentIno =>
                dsimp only
                cases os.fs.tree.inodes parentIno with
                | none => rfl
                | some parentInode =>
                  dsimp only
                  cases AsmCore.checkOwnerPerm parentInode AsmCore.S_IWUSR <;> rfl

private theorem execFallocate_trace_prefix (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs)
    (mem : Memory) (os : LinuxOsState) :
    os.trace <+: (AsmCore.execFallocate abi args mem os).os.trace := by
  unfold AsmCore.execFallocate; dsimp only
  cases os.fs.lookupFd (args.a0.truncate 32) with
  | errno _ | trap _ => exact List.prefix_refl _
  | ok p =>
    rcases p with ⟨fd, desc⟩
    dsimp only
    repeat (first
      | exact List.prefix_refl _
      | apply tracePrefix_ite
      | (cases os.fs.stdioKindOf _ _; dsimp only))
    cases os.fs.tree.inodes desc.ino with
    | none =>
      dsimp only
      apply tracePrefix_ite; · exact List.prefix_refl _
      cases os.rlimits.rlimFsize with
      | none =>
        dsimp only
        cases (if desc.kind == AsmCore.FdKind.localFile then os.fs.tree.pathOf desc.ino else none) with
        | none => exact List.prefix_refl _
        | some _ => exact ⟨_, rfl⟩
      | some lim =>
        dsimp only
        by_cases hgt : decide (args.a2.toNat + args.a3.toNat > lim) = true
        · simp only [hgt, ↓reduceIte]; rw [fsizeExceededResult_trace_eq]; exact List.prefix_refl _
        · simp only [hgt, Bool.false_eq_true, ↓reduceIte]
          cases (if desc.kind == AsmCore.FdKind.localFile then os.fs.tree.pathOf desc.ino else none) with
          | none => exact List.prefix_refl _
          | some _ => exact ⟨_, rfl⟩
    | some inode =>
      rcases inode with ⟨mode, content⟩
      cases content with
      | dir | symlink _ | opaqueSymlink _ => exact List.prefix_refl _
      | _ =>
        dsimp only
        apply tracePrefix_ite; · exact List.prefix_refl _
        cases os.rlimits.rlimFsize with
        | none =>
          dsimp only
          cases (if desc.kind == AsmCore.FdKind.localFile then os.fs.tree.pathOf desc.ino else none) with
          | none => exact List.prefix_refl _
          | some _ => exact ⟨_, rfl⟩
        | some lim =>
          dsimp only
          by_cases hgt : decide (args.a2.toNat + args.a3.toNat > lim) = true
          · simp only [hgt, ↓reduceIte]; rw [fsizeExceededResult_trace_eq]; exact List.prefix_refl _
          · simp only [hgt, Bool.false_eq_true, ↓reduceIte]
            cases (if desc.kind == AsmCore.FdKind.localFile then os.fs.tree.pathOf desc.ino else none) with
            | none => exact List.prefix_refl _
            | some _ => exact ⟨_, rfl⟩

private theorem execFchmod_trace_eq (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs)
    (mem : Memory) (os : LinuxOsState) :
    (AsmCore.execFchmod abi args mem os).os.trace = os.trace := by
  unfold AsmCore.execFchmod; dsimp only
  repeat (first | rfl | apply traceEq_ite | split)

private theorem execFchmodat_trace_eq (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs)
    (mem : Memory) (os : LinuxOsState) :
    (AsmCore.execFchmodat abi args mem os).os.trace = os.trace := by
  unfold AsmCore.execFchmodat; dsimp only
  repeat (first | rfl | apply traceEq_ite | split)

private theorem execGetdents64Rel_trace_eq {s s' : State} (h : execGetdents64Rel s s') :
    s'.trace = s.trace := by
  dsimp only [execGetdents64Rel, AsmCore.execGetdents64Rel] at h
  revert h
  repeat (first
    | (intro h; rw [h]; rfl)
    | (refine rel_ite ?_ ?_)
    | (refine fun ⟨_, _, h⟩ => (?_ : _ → _) h)
    | (split; try dsimp only))

private theorem execUtimensat_trace_eq (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs)
    (mem : Memory) (os : LinuxOsState) :
    (AsmCore.execUtimensat abi args mem os).os.trace = os.trace := by
  unfold AsmCore.execUtimensat; dsimp only
  repeat (first | rfl | apply traceEq_ite | split)

private theorem execStatx_trace_eq (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs)
    (mem : Memory) (os : LinuxOsState) :
    (AsmCore.execStatx abi args mem os).os.trace = os.trace := by
  unfold AsmCore.execStatx; dsimp only
  apply traceEq_ite; · rfl
  generalize (if (args.a1 == 0#64 && (args.a2.truncate 32 &&& AsmCore.AT_EMPTY_PATH_W32) != 0#32) = true
      then AsmCore.FsResolve.ok "" else AsmCore.readCString mem args.a1) = pathRes
  cases pathRes with
  | errno _ | trap _ => rfl
  | ok rawPath =>
    dsimp only
    cases AsmCore.resolveAtPath os.fs (args.a0.truncate 32) rawPath
        (followLast := ((args.a2.truncate 32 &&& AsmCore.AT_SYMLINK_NOFOLLOW_W32) == 0#32))
        (allowEmpty := ((args.a2.truncate 32 &&& AsmCore.AT_EMPTY_PATH_W32) != 0#32)) with
    | errno _ | trap _ => rfl
    | ok res =>
      rcases res with ⟨_, _, target?⟩
      cases target? with
      | none => rfl
      | some targetIno =>
        dsimp only
        cases os.fs.tree.inodes targetIno with
        | none => rfl
        | some _ => exact traceEq_ite (traceEq_ite rfl rfl) rfl

private theorem execOpenat2_trace_prefix (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs)
    (mem : Memory) (os : LinuxOsState) :
    os.trace <+: (AsmCore.execOpenat2 abi args mem os).os.trace := by
  unfold AsmCore.execOpenat2; dsimp only
  repeat (apply tracePrefix_ite; · exact List.prefix_refl _)
  cases AsmCore.readCString mem args.a1 with
  | trap _ => exact List.prefix_refl _
  | errno _ => cases os.fs.allocFdFrom 0 <;> exact List.prefix_refl _
  | ok _ => exact applyOpenVerdict_trace_prefix mem os _

private theorem execSocket_trace_eq (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs)
    (mem : Memory) (os : LinuxOsState) :
    (AsmCore.execSocket abi args mem os).os.trace = os.trace := by
  unfold AsmCore.execSocket; dsimp only
  cases os.fs.allocFdFrom 0 <;> repeat (first | rfl | apply traceEq_ite)

private theorem execFchdir_trace_eq (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs)
    (mem : Memory) (os : LinuxOsState) :
    (AsmCore.execFchdir abi args mem os).os.trace = os.trace := by
  unfold AsmCore.execFchdir
  repeat (first | rfl | apply traceEq_ite | split)

private theorem execFstat_trace_eq (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs)
    (mem : Memory) (os : LinuxOsState) :
    (AsmCore.execFstat abi args mem os).os.trace = os.trace := by
  unfold AsmCore.execFstat; dsimp only
  repeat (first | rfl | apply traceEq_ite | split)

private theorem execBrk_trace_eq (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs)
    (mem : Memory) (os : LinuxOsState) :
    (AsmCore.execBrk abi args mem os).os.trace = os.trace := by
  unfold AsmCore.execBrk; dsimp only
  repeat (first | rfl | apply traceEq_ite | split)

private theorem execMunmap_trace_eq (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs)
    (mem : Memory) (os : LinuxOsState) :
    (AsmCore.execMunmap abi args mem os).os.trace = os.trace := by
  unfold AsmCore.execMunmap; dsimp only
  repeat (first | rfl | apply traceEq_ite | split)

private theorem execMprotect_trace_eq (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs)
    (mem : Memory) (os : LinuxOsState) :
    (AsmCore.execMprotect abi args mem os).os.trace = os.trace := by
  unfold AsmCore.execMprotect AsmCore.execMprotectMapped; dsimp only
  repeat (first | rfl | apply traceEq_ite | (split; try dsimp only))

private theorem execMadvise_trace_eq (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs)
    (mem : Memory) (os : LinuxOsState) :
    (AsmCore.execMadvise abi args mem os).os.trace = os.trace := by
  unfold AsmCore.execMadvise; dsimp only
  repeat (first | rfl | apply traceEq_ite | (split; try dsimp only))

private theorem execNewfstatat_trace_eq (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs)
    (mem : Memory) (os : LinuxOsState) :
    (AsmCore.execNewfstatat abi args mem os).os.trace = os.trace := by
  unfold AsmCore.execNewfstatat; dsimp only
  repeat (first | rfl | apply traceEq_ite | (split; try dsimp only) | exact execFstat_trace_eq _ _ _ _)

private theorem execMmapAt_trace_eq (mem : Memory) (os : LinuxOsState)
    (base : BitVec 64) (size : Nat) (prot : BitVec 64) (baseMem : Memory)
    (reclaimed oldMapped oldData : Nat) :
    (AsmCore.execMmapAt mem os base size prot baseMem reclaimed oldMapped oldData).os.trace = os.trace := by
  unfold AsmCore.execMmapAt; dsimp only
  repeat (first
    | rfl
    | apply traceEq_ite
    | (simp only [AsmCore.SyscallResult.retVal, AsmCore.LinuxOsState.setPhysMemAvail,
        AsmCore.LinuxOsState.setVmAccounting, AsmCore.LinuxOsState.clearStackRange,
        osTrace_ite, ite_self]))

private theorem rel_ite {c : Prop} [Decidable c] {P Q R : Prop}
    (hp : P → R) (hq : Q → R) : (if c then P else Q) → R := by
  intro h; split at h <;> first | exact hp h | exact hq h

private theorem execMadviseRel_trace_eq {s s' : State}
    (h : Arm64.liftRel AsmCore.execMadviseRel s s') : s'.trace = s.trace := by
  dsimp only [Arm64.liftRel, AsmCore.execMadviseRel] at h
  revert h
  repeat (first
    | (intro h; rw [h]; exact execMadvise_trace_eq _ _ _ _)
    | (intro h; rw [h]; rfl)
    | (refine rel_ite ?_ ?_)
    | (refine fun h => Or.elim h ?_ ?_))

private theorem execPrctlRel_trace_eq {s s' : State}
    (h : Arm64.liftRel AsmCore.execPrctlRel s s') : s'.trace = s.trace := by
  dsimp only [Arm64.liftRel, AsmCore.execPrctlRel] at h
  revert h
  repeat (first
    | (intro h; rw [h]; rfl)
    | (refine rel_ite ?_ ?_)
    | (refine fun h => Or.elim h ?_ ?_)
    | (intro h; split at h <;> revert h))

private theorem execMmapRel_trace_eq {s s' : State} (h : execMmapRel s s') :
    s'.trace = s.trace := by
  dsimp only [execMmapRel, AsmCore.execMmapRel] at h
  revert h
  repeat (first
    | (intro h; rw [h]; exact execMmapAt_trace_eq _ _ _ _ _ _ _ _ _)
    | (intro h; rw [h]; rfl)
    | (refine rel_ite ?_ ?_)
    | (refine fun h => Or.elim h ?_ ?_)
    | (refine fun ⟨_, h⟩ => (?_ : _ → _) h))

private theorem applySyscallResult_trace_of_eq {s : State} {r : AsmCore.SyscallResult}
    (h : r.os.trace = s.os.trace) :
    (applySyscallResult s r).os.trace = s.os.trace := by
  cases r <;> exact h

private theorem applySyscallResult_ite_trace {s : State} {c : Bool} {a b : AsmCore.SyscallResult}
    (ha : a.os.trace = s.os.trace) (hb : b.os.trace = s.os.trace) :
    (applySyscallResult s (if c then a else b)).os.trace = s.os.trace := by
  cases c
  · exact applySyscallResult_trace_of_eq hb
  · exact applySyscallResult_trace_of_eq ha

private theorem execMremapRel_trace_eq {s s' : State} (h : execMremapRel s s') :
    s'.trace = s.trace := by
  dsimp only [execMremapRel, AsmCore.execMremapRel] at h
  revert h
  refine rel_ite (fun h => by rw [h]; rfl) ?_
  refine rel_ite (fun h => by rw [h]; rfl) ?_
  refine rel_ite (fun h => by rw [h]; rfl) ?_
  refine fun h => Or.elim h (fun h => by rw [h]; rfl) ?_
  refine rel_ite
    (rel_ite (fun h => by rw [h]; rfl)
      (rel_ite (fun h => by rw [h]; rfl)
        (rel_ite (fun h => by rw [h]; rfl) (fun h => by rw [h]; rfl)))) ?_
  refine rel_ite (fun h => by rw [h]; rfl) ?_
  refine rel_ite (fun h => by rw [h]; rfl) ?_
  refine rel_ite (fun h => by rw [h]; rfl) ?_
  refine rel_ite (fun h => by rw [h]; rfl) ?_
  refine fun h => Or.elim h (fun h => by rw [h]; rfl) ?_
  refine rel_ite
    (rel_ite (fun h => by rw [h]; rfl)
      (rel_ite (fun h => by rw [h]; rfl)
        (rel_ite (fun h => by rw [h]; rfl)
          (rel_ite (fun h => by rw [h]; rfl) (fun h => by rw [h]; rfl))))) ?_
  refine rel_ite (fun h => by rw [h]; rfl) ?_
  intro h
  rcases h with ⟨_, _, h⟩ | ⟨_, h⟩
  · rw [h]
    exact applySyscallResult_ite_trace rfl rfl
  · rw [h]; rfl

private theorem execClockGettimeRel_trace_eq {s s' : State} (h : execClockGettimeRel s s') :
    s'.trace = s.trace := by
  dsimp only [execClockGettimeRel, AsmCore.execClockGettimeRel] at h
  revert h
  repeat (first
    | (intro h; rw [h]; rfl)
    | (refine rel_ite ?_ ?_)
    | (refine fun ⟨_, h⟩ => (?_ : _ → _) h))

private theorem execGetrandomRel_trace_eq {s s' : State} (h : execGetrandomRel s s') :
    s'.trace = s.trace := by
  dsimp only [execGetrandomRel, AsmCore.execGetrandomRel] at h
  revert h
  repeat (first
    | (intro h; rw [h]; rfl)
    | (refine rel_ite ?_ ?_)
    | (refine fun ⟨_, h⟩ => (?_ : _ → _) h))

private theorem execSchedGetaffinityRel_trace_eq {s s' : State} (h : execSchedGetaffinityRel s s') :
    s'.trace = s.trace := by
  dsimp only [execSchedGetaffinityRel, Arm64.liftRel, AsmCore.execSchedGetaffinityRel] at h
  revert h
  repeat (first
    | (intro h; rw [h]; rfl)
    | (refine rel_ite ?_ ?_)
    | (refine fun h => Or.elim h ?_ ?_)
    | (refine fun ⟨_, h⟩ => (?_ : _ → _) h))

private theorem execPread64Rel_trace_eq {s s' : State} (h : execPread64Rel s s') :
    s'.trace = s.trace := by
  dsimp only [execPread64Rel, AsmCore.execPread64Rel, AsmCore.execDevUrandomReadRel] at h
  revert h
  repeat (first
    | (intro h; rw [h]; rfl)
    | (refine rel_ite ?_ ?_)
    | (refine fun ⟨_, _, h⟩ => by rw [h]; rfl)
    | (split; try dsimp only))

private theorem execReadlinkatRel_trace_eq {s s' : State} (h : execReadlinkatRel s s') :
    s'.trace = s.trace := by
  dsimp only [execReadlinkatRel, AsmCore.execReadlinkatRel] at h
  revert h
  repeat (first
    | (intro h; rw [h]; rfl)
    | (refine rel_ite ?_ ?_)
    | (refine fun ⟨_, _, _, h⟩ => by rw [h]; rfl)
    | (split; try dsimp only))

private theorem execPpollRel_trace_eq {s s' : State} (h : execPpollRel s s') :
    s'.trace = s.trace := by
  dsimp only [execPpollRel, AsmCore.execPpollRel] at h
  revert h
  repeat (first
    | (intro h; rw [h]; rfl)
    | (refine rel_ite ?_ ?_)
    | (refine fun h => Or.elim h ?_ ?_)
    | (refine fun ⟨_, h⟩ => (?_ : _ → _) h)
    | (split; try dsimp only))

private theorem execConnectRel_trace_eq {s s' : State} (h : execConnectRel s s') :
    s'.trace = s.trace := by
  dsimp only [execConnectRel, AsmCore.execConnectRel] at h
  revert h
  repeat (first
    | (intro h; rw [h]; rfl)
    | (refine rel_ite ?_ ?_)
    | (refine fun h => Or.elim h ?_ ?_)
    | (refine fun ⟨_, _, h⟩ => by rw [h]; rfl)
    | (split; try dsimp only))

private theorem execSendtoRel_trace_eq {s s' : State} (h : execSendtoRel s s') :
    s'.trace = s.trace := by
  dsimp only [execSendtoRel, AsmCore.execSendtoRel] at h
  have hepipe :
      (let flags := ((arm64Args s).a3).truncate 32
       if (flags &&& AsmCore.MSG_NOSIGNAL) != 0#32 then
         AsmCore.SyscallResult.retVal s.mem s.os (-AsmCore.EPIPE)
       else
         let blocked := (s.os.sigMask &&& (1#64 <<< 12)) != 0#64
         let act := s.os.getSigAction 13#32
         if !blocked && act.handler == 1#64 then
           AsmCore.SyscallResult.retVal s.mem s.os (-AsmCore.EPIPE)
         else if !blocked && act.handler == 0#64 then
           AsmCore.SyscallResult.halt s.mem s.os (.Signaled 13#7)
         else
           AsmCore.SyscallResult.trap s.mem s.os "unmodeled blocked or caught SIGPIPE").os.trace = s.os.trace := by
    dsimp only
    repeat (first | rfl | apply traceEq_ite)
  revert h
  repeat (first
    | (intro h; rw [h]; rfl)
    | (intro h; rw [h]; exact applySyscallResult_trace_of_eq hepipe)
    | (refine rel_ite ?_ ?_)
    | (refine fun h => Or.elim h ?_ ?_)
    | (refine fun ⟨_, _, h⟩ => by
        rw [h]
        first
        | rfl
        | exact applySyscallResult_ite_trace hepipe rfl)
    | (split; try dsimp only))

private theorem execRecvfromRel_trace_eq {s s' : State} (h : execRecvfromRel s s') :
    s'.trace = s.trace := by
  dsimp only [execRecvfromRel, AsmCore.execRecvfromRel] at h
  revert h
  repeat (first
    | (intro h; rw [h]; rfl)
    | (refine rel_ite ?_ ?_)
    | (refine fun h => Or.elim h ?_ ?_)
    | (refine fun ⟨_, h⟩ => (?_ : _ → _) h)
    | (split; try dsimp only))

private theorem execSetsockopt_trace_eq (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs)
    (mem : Memory) (os : LinuxOsState) :
    (AsmCore.execSetsockopt abi args mem os).os.trace = os.trace := by
  unfold AsmCore.execSetsockopt; dsimp only
  repeat (first | rfl | apply traceEq_ite | split)

private theorem execGetsockoptRel_trace_eq {s s' : State} (h : execGetsockoptRel s s') :
    s'.trace = s.trace := by
  dsimp only [execGetsockoptRel, AsmCore.execGetsockoptRel] at h
  revert h
  repeat (first
    | (intro h; rw [h]; rfl)
    | (refine rel_ite ?_ ?_)
    | (refine fun ⟨_, _, h⟩ => by rw [h]; rfl)
    | (split; try dsimp only))

private theorem execShutdownRel_trace_eq {s s' : State} (h : execShutdownRel s s') :
    s'.trace = s.trace := by
  dsimp only [execShutdownRel, AsmCore.execShutdownRel] at h
  revert h
  repeat (first
    | (intro h; rw [h]; rfl)
    | (refine rel_ite ?_ ?_)
    | (refine fun h => Or.elim h ?_ ?_)
    | (split; try dsimp only))

private theorem execEventfd2_trace_eq (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs)
    (mem : Memory) (os : LinuxOsState) :
    (AsmCore.execEventfd2 abi args mem os).os.trace = os.trace := by
  unfold AsmCore.execEventfd2; dsimp only
  split
  · rfl
  · cases os.fs.allocFdFrom 0 <;> rfl

private theorem execEpollCreate1_trace_eq (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs)
    (mem : Memory) (os : LinuxOsState) :
    (AsmCore.execEpollCreate1 abi args mem os).os.trace = os.trace := by
  unfold AsmCore.execEpollCreate1; dsimp only
  split
  · rfl
  · cases os.fs.allocFdFrom 0 <;> rfl

private theorem execEpollCtl_trace_eq (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs)
    (mem : Memory) (os : LinuxOsState) :
    (AsmCore.execEpollCtl abi args mem os).os.trace = os.trace := by
  unfold AsmCore.execEpollCtl; dsimp only
  repeat (first | rfl | split)

private theorem execEpollPwaitRel_trace_eq {s s' : State} (h : execEpollPwaitRel s s') :
    s'.trace = s.trace := by
  have hdel : ∀ {abi mem os ptr evs},
      AsmCore.ValidEpollDelivery abi mem os ptr evs (fun r => s' = applySyscallResult s r) →
      os = s.os → s'.trace = s.trace := by
    intro abi mem os ptr evs hd hos
    subst hos
    unfold AsmCore.ValidEpollDelivery at hd
    split at hd
    · rw [hd]; rfl
    · split at hd
      · rw [hd]; rfl
      · split at hd
        · rw [hd]; rfl
        · rw [hd]; rfl
  dsimp only [execEpollPwaitRel, AsmCore.execEpollPwaitRel] at h
  revert h
  repeat (first
    | (intro h; rw [h]; rfl)
    | (intro h; rcases h with ⟨_, _, hd⟩; exact hdel hd rfl)
    | (intro h; rcases h with ⟨_, _, _, hd⟩; exact hdel hd rfl)
    | (intro h; rcases h with ⟨_, _, _, _, hd⟩; exact hdel hd rfl)
    | (refine rel_ite ?_ ?_)
    | (refine fun h => Or.elim h ?_ ?_)
    | (split; try dsimp only))

/-- `Program.pureMem` (the full 64-syscall Linux AArch64 `Syscall.standard` table) is
    trace-monotone. -/
public theorem traceMonotone_pureMem : TraceMonotone Program.pureMem := by
  apply traceMonotone_pureWithSvc
  apply traceMonotone_dispatch
  intro p hp s s' h
  simp only [Syscall.standardTable, Syscall.stdioTable, Syscall.fileIoOnlyTable,
    Syscall.pollTable, Syscall.allocTable, Syscall.signalsTable, Syscall.timeTable,
    Syscall.randomTable, Syscall.miscTable, Syscall.netTable, Syscall.eventpollTable,
    Arm64.liftTable, AsmCore.Syscall.stdioTable, AsmCore.Syscall.fileIoOnlyTable,
    AsmCore.Syscall.pollTable, AsmCore.Syscall.eventpollTable, AsmCore.Syscall.allocTable,
    AsmCore.Syscall.signalsTable, AsmCore.Syscall.timeTable, AsmCore.Syscall.randomTable,
    AsmCore.Syscall.miscTable, AsmCore.Syscall.netTable, AsmCore.Syscall.overrideEntry,
    Arm64.arm64StdioNrs, Arm64.arm64FileIoNrs, Arm64.arm64PollNrs, Arm64.arm64EventpollNrs,
    Arm64.arm64AllocNrs, Arm64.arm64SignalsNrs, Arm64.arm64TimeNrs, Arm64.arm64RandomNrs,
    Arm64.arm64MiscNrs, Arm64.arm64NetNrs,
    SYS_BRK, SYS_MUNMAP, SYS_MREMAP, SYS_MMAP, SYS_MPROTECT, SYS_MADVISE,
    List.map_cons, List.map_nil, beq_self_eq_true, ↓reduceIte,
    List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with
    rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl |
    rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl |
    rfl |
    rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  -- stdioTable (6)
  · exact execReadRel_trace_prefix h
  · rw [h]; exact execWrite_trace_prefix_raw arm64Abi (arm64Args s) s.mem s.os
  · rw [h]; exact execRwvCommon_trace_prefix AsmCore.execRead execRead_trace_prefix_raw true _ _ _ _
  · rw [h]; exact execRwvCommon_trace_prefix AsmCore.execWrite execWrite_trace_prefix_raw false _ _ _ _
  · rw [h]; exact List.prefix_refl _
  · rw [h]; exact List.prefix_refl _
  -- fileIoOnlyTable (26)
  · rw [h]; change s.os.trace <+: (AsmCore.execFcntl _ _ _ _).os.trace
    rw [execFcntl_trace_eq]; exact List.prefix_refl _
  · rw [h]; change s.os.trace <+: (AsmCore.execIoctl _ _ _ _).os.trace
    rw [execIoctl_trace_eq]; exact List.prefix_refl _
  · rw [h]; exact execUnlinkat_trace_prefix_raw arm64Abi (arm64Args s) s.mem s.os
  · rw [h]; exact execRenameatCommon_trace_prefix 0#32 arm64Abi (arm64Args s) s.mem s.os
  · rw [h]; exact execFtruncate_trace_prefix_raw arm64Abi (arm64Args s) s.mem s.os
  · rw [h]; change s.os.trace <+: (AsmCore.execFchdir _ _ _ _).os.trace
    rw [execFchdir_trace_eq]; exact List.prefix_refl _
  · rw [h]; exact execOpenat_trace_prefix_raw arm64Abi (arm64Args s) s.mem s.os
  · rw [h]; change s.os.trace <+: (AsmCore.execClose _ _ _ _).os.trace
    rw [execClose_trace_eq]; exact List.prefix_refl _
  · rw [h]; change s.os.trace <+: (AsmCore.execLseek _ _ _ _).os.trace
    rw [execLseek_trace_eq]; exact List.prefix_refl _
  · rw [execPread64Rel_trace_eq h]; exact List.prefix_refl _
  · rw [h]; exact execPwrite64_trace_prefix_raw arm64Abi (arm64Args s) s.mem s.os
  · rw [h]; change s.os.trace <+: (AsmCore.execNewfstatat _ _ _ _).os.trace
    rw [execNewfstatat_trace_eq]; exact List.prefix_refl _
  · rw [h]; change s.os.trace <+: (AsmCore.execFstat _ _ _ _).os.trace
    rw [execFstat_trace_eq]; exact List.prefix_refl _
  · rw [h]; change s.os.trace <+: (AsmCore.execFsync _ _ _ _).os.trace
    rw [execFsync_trace_eq]; exact List.prefix_refl _
  · rw [h]; exact execRenameatCommon_trace_prefix ((arm64Args s).a4.truncate 32) arm64Abi (arm64Args s) s.mem s.os
  · rw [h]; change s.os.trace <+: (AsmCore.execMkdirat _ _ _ _).os.trace
    rw [execMkdirat_trace_eq]; exact List.prefix_refl _
  · rw [h]; change s.os.trace <+: (AsmCore.execSymlinkat _ _ _ _).os.trace
    rw [execSymlinkat_trace_eq]; exact List.prefix_refl _
  · rw [h]; exact execFallocate_trace_prefix arm64Abi (arm64Args s) s.mem s.os
  · rw [h]; change s.os.trace <+: (AsmCore.execFchmod _ _ _ _).os.trace
    rw [execFchmod_trace_eq]; exact List.prefix_refl _
  · rw [h]; change s.os.trace <+: (AsmCore.execFchmodat _ _ _ _).os.trace
    rw [execFchmodat_trace_eq]; exact List.prefix_refl _
  · rw [execGetdents64Rel_trace_eq h]; exact List.prefix_refl _
  · rw [execReadlinkatRel_trace_eq h]; exact List.prefix_refl _
  · rw [h]; change s.os.trace <+: (AsmCore.execUtimensat _ _ _ _).os.trace
    rw [execUtimensat_trace_eq]; exact List.prefix_refl _
  · rw [h]; exact List.prefix_refl _
  · rw [h]; change s.os.trace <+: (AsmCore.execStatx _ _ _ _).os.trace
    rw [execStatx_trace_eq]; exact List.prefix_refl _
  · rw [h]; exact execOpenat2_trace_prefix arm64Abi (arm64Args s) s.mem s.os
  -- pollTable (1)
  · rw [execPpollRel_trace_eq h]; exact List.prefix_refl _
  -- eventpollTable (4)
  · rw [h]; change s.os.trace <+: (AsmCore.execEventfd2 _ _ _ _).os.trace
    rw [execEventfd2_trace_eq]; exact List.prefix_refl _
  · rw [h]; change s.os.trace <+: (AsmCore.execEpollCreate1 _ _ _ _).os.trace
    rw [execEpollCreate1_trace_eq]; exact List.prefix_refl _
  · rw [h]; change s.os.trace <+: (AsmCore.execEpollCtl _ _ _ _).os.trace
    rw [execEpollCtl_trace_eq]; exact List.prefix_refl _
  · rw [execEpollPwaitRel_trace_eq h]; exact List.prefix_refl _
  -- allocTable (6)
  · rw [h]; change s.os.trace <+: (AsmCore.execBrk _ _ _ _).os.trace
    rw [execBrk_trace_eq]; exact List.prefix_refl _
  · rw [h]; change s.os.trace <+: (AsmCore.execMunmap _ _ _ _).os.trace
    rw [execMunmap_trace_eq]; exact List.prefix_refl _
  · rw [execMremapRel_trace_eq h]; exact List.prefix_refl _
  · rw [execMmapRel_trace_eq h]; exact List.prefix_refl _
  · rw [h]; unfold Arm64.execMprotect; dsimp only
    split
    · change s.os.trace <+: (AsmCore.execMprotect _ _ _ _).os.trace
      rw [execMprotect_trace_eq]; exact List.prefix_refl _
    · change s.os.trace <+: (AsmCore.execMprotect _ _ _ _).os.trace
      rw [execMprotect_trace_eq]; exact List.prefix_refl _
  · rw [execMadviseRel_trace_eq h]; exact List.prefix_refl _
  -- signalsTable (5)
  · rw [h]; unfold AsmCore.execTkill; dsimp only
    repeat (first | exact List.prefix_refl _ | apply tracePrefix_ite)
  · rw [h]; unfold AsmCore.execTgkill; dsimp only
    repeat (first | exact List.prefix_refl _ | apply tracePrefix_ite)
  · rw [h]; unfold AsmCore.execSigaltstack; dsimp only
    repeat (first | exact List.prefix_refl _ | apply tracePrefix_ite |
      (simp only [AsmCore.SyscallResult.retVal, AsmCore.SyscallResult.trap,
        AsmCore.LinuxOsState.setSigAltStack, osTrace_ite, ite_self];
       exact List.prefix_refl _))
  · rw [h]; unfold AsmCore.execRtSigaction; dsimp only
    repeat (first | exact List.prefix_refl _ | apply tracePrefix_ite |
      (simp only [AsmCore.SyscallResult.retVal, AsmCore.SyscallResult.trap,
        AsmCore.LinuxOsState.setSigAction, AsmCore.LinuxOsState.setSigPending, osTrace_ite, ite_self];
       exact List.prefix_refl _))
  · rw [h]; unfold AsmCore.execRtSigprocmask; dsimp only
    repeat (first | exact List.prefix_refl _ | apply tracePrefix_ite |
      (simp only [AsmCore.SyscallResult.retVal,
        AsmCore.LinuxOsState.setSigMask, AsmCore.LinuxOsState.setSigPending, osTrace_ite, ite_self];
       exact List.prefix_refl _))
  -- timeTable (1)
  · rw [execClockGettimeRel_trace_eq h]; exact List.prefix_refl _
  -- randomTable (1)
  · rw [execGetrandomRel_trace_eq h]; exact List.prefix_refl _
  -- miscTable (7)
  · rw [h]; exact List.prefix_refl _
  · rw [h]; unfold AsmCore.execFutex; dsimp only
    repeat (first | exact List.prefix_refl _ | apply tracePrefix_ite)
  · rw [execSchedGetaffinityRel_trace_eq h]; exact List.prefix_refl _
  · rw [h]; exact List.prefix_refl _
  · rw [execPrctlRel_trace_eq h]; exact List.prefix_refl _
  · rw [h]; exact List.prefix_refl _
  · rw [h]; exact List.prefix_refl _
  -- netTable (7)
  · rw [h]; change s.os.trace <+: (AsmCore.execSocket _ _ _ _).os.trace
    rw [execSocket_trace_eq]; exact List.prefix_refl _
  · rw [execConnectRel_trace_eq h]; exact List.prefix_refl _
  · rw [execSendtoRel_trace_eq h]; exact List.prefix_refl _
  · rw [execRecvfromRel_trace_eq h]; exact List.prefix_refl _
  · rw [h]; change s.os.trace <+: (AsmCore.execSetsockopt _ _ _ _).os.trace
    rw [execSetsockopt_trace_eq]; exact List.prefix_refl _
  · rw [execGetsockoptRel_trace_eq h]; exact List.prefix_refl _
  · rw [execShutdownRel_trace_eq h]; exact List.prefix_refl _

end Equivalence.Proofs
