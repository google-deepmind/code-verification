/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Effects.Hoare
public import ProofLib.Arm64.Effects.ABI
public import ProofLib.Core.Effects.TacticsCore
public import ProofLib.Arm64.Sep.Tactics

/-!
# Persistent-Code Context Steppers & Evaluation Tactics (`ProofLib.Effects.Tactics`)

- **Layer / Role**: Untrusted verification infrastructure (`ProofLib:Effects`, `Role::Proof`).
- **Purpose**: AArch64 persistent-`codeAt` region steppers (`*_ctx`, backed by
  `ProofLib.Effects.TacticsCore`) and pure-evaluator normalization tactics (`eff_eval`) so
  instruction-by-instruction CT, memory-bound, and syscall-equivalence proofs avoid manual
  `codeAt` slicing, `sep_perm` plumbing, and ad-hoc evaluator macros.
-/

set_option autoImplicit false

public section

namespace AtomSep.Effects

open Arm64 Arm64.Process AtomSep AtomSep.IPM

/-- Canonical AArch64 `CodeSliceArch` instance backed by `AtomSep.codeAt`. -/
@[expose, reducible] def arm64CodeSliceArch : CodeSliceArch SepProp instIpmLogicAtomSep where
  codeAt := codeAt
  codeAt_pers := fun _ _ => by infer_instance
  codeAt_append := codeAt_append

/-! ## 1. Persistent `codeAt` Region Steppers -/

private theorem lift_codeWord_ctx {onExit : ProcessOutcome → List Effect → Prop}
    {base pc nextPc : BitVec 64} {codeBs : List (BitVec 8)} {off : Nat} {w : BitVec 32}
    {P0 P Q0 Q : SepProp}
    (hclen : codeBs.length ≤ 2 ^ 64) (hoff : off + 4 ≤ codeBs.length)
    (hpc : pc = base + BitVec.ofNat 64 off)
    (hslice : (codeBs.drop off).take 4 = leBytes32 w)
    (hpre : P ⊢ P0) (hpost : Q0 ⊢ Q)
    (hstep : ReachesEffAt onExit pc (codeAt pc (leBytes32 w) ∗ P0) nextPc Q0) :
    ReachesEffAt onExit pc (codeAt base codeBs ∗ P) nextPc (codeAt base codeBs ∗ Q) :=
  reachesEffAtG_with_codeWord (A := arm64EffHoareArch) arm64CodeSliceArch
    hclen hoff hpc hslice
    (ReachesEffAt.conseq (sepConj_mono_right _ hpre) hstep hpost)

/-- Pure/branch step in CT mode (`PSTATE.DIT = 1`) directly inside persistent `codeAt base bs`. -/
theorem step_pure_ct_ctx {onExit : ProcessOutcome → List Effect → Prop}
    {base pc nextPc : BitVec 64} {bs : List (BitVec 8)} {off : Nat}
    {w : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {dq : Dfrac} {ct0 : List Effect}
    (hlen : bs.length ≤ 2 ^ 64) (hoff : off + 4 ≤ bs.length)
    (hpc : pc = base + BitVec.ofNat 64 off) (halign : pc.toNat % 4 = 0)
    (hslice : (bs.drop off).take 4 = leBytes32 w)
    (hdec : Arm64.decode w = some inst)
    (heval : evalPureInstr? pc inst rb = some (nextPc, rb'))
    (hpure : isCtPureNoEff inst = true := by decide)
    (hdit_pres : ∀ s : State, (execInstPure inst s).dit = s.dit := by
      exact execInstPure_dit_of_isPureAluBranch (by decide))
    (hcpu : instrSupportedBy .baseline inst = true := by rfl) :
    ReachesEffAt onExit pc
      (codeAt base bs ∗ effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn dq true ∗ regsOwn rb)
      nextPc
      (codeAt base bs ∗ effectsIgnored ∗ ctTraceOwn (ct0 ++ [.pc pc]) ∗ ditOwn dq true ∗ regsOwn rb') :=
  lift_codeWord_ctx hlen hoff hpc hslice (by sep_perm) (by sep_perm)
    (step_pure_ct (onExit := onExit) (dq := dq) (ct0 := ct0) halign hdec heval hpure hdit_pres hcpu)

/-- `CpuProfile`-gated pure/branch step in CT mode (`PSTATE.DIT = 1`) directly inside persistent
    `codeAt base bs ∗ cpuProp Pcpu`, preserving persistent `cpuProp Pcpu` in the postcondition. -/
theorem step_pure_ct_cpu_ctx {onExit : ProcessOutcome → List Effect → Prop}
    {base pc nextPc : BitVec 64} {bs : List (BitVec 8)} {off : Nat}
    {w : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {dq : Dfrac} {ct0 : List Effect} {Pcpu : CpuProfile → Prop}
    (hlen : bs.length ≤ 2 ^ 64) (hoff : off + 4 ≤ bs.length)
    (hpc : pc = base + BitVec.ofNat 64 off) (halign : pc.toNat % 4 = 0)
    (hslice : (bs.drop off).take 4 = leBytes32 w)
    (hdec : Arm64.decode w = some inst)
    (heval : evalPureInstr? pc inst rb = some (nextPc, rb'))
    (hcpu : ∀ c, Pcpu c → instrSupportedBy c inst = true := by intro c h; exact h)
    (hpure : isCtPureNoEffCpu inst = true := by decide)
    (hdit_pres : ∀ s : State, (execInstPure inst s).dit = s.dit := evalPureInstr?_dit_eq heval) :
    ReachesEffAt onExit pc
      (codeAt base bs ∗ cpuProp Pcpu ∗ effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn dq true ∗ regsOwn rb)
      nextPc
      (codeAt base bs ∗ cpuProp Pcpu ∗ effectsIgnored ∗ ctTraceOwn (ct0 ++ [.pc pc]) ∗
        ditOwn dq true ∗ regsOwn rb') := by
  have hstep := ReachesEffAt.conseq (Entails.of_eq (sepConj_assoc _ _ _).symm)
    (ReachesEffAt.frame (cpuProp Pcpu)
      (step_pure_ct_cpu (onExit := onExit) (dq := dq) (ct0 := ct0) (Pcpu := Pcpu)
        halign hdec heval hcpu hpure hdit_pres))
    Entails.rfl
  refine lift_codeWord_ctx hlen hoff hpc hslice ?_ (by sep_perm) hstep
  refine Entails.trans (sepConj_mono_left _ (Entails.of_eq (pers_dup (cpuProp Pcpu)))) ?_
  sep_perm

/-- Conditional branch step (`B.<cond>`, `CBZ`/`CBNZ`, `TBZ`/`TBNZ`) in CT mode
    (`PSTATE.DIT = 1`) directly inside persistent `codeAt base bs`. -/
theorem step_condBr_ct_ctx {onExit : ProcessOutcome → List Effect → Prop}
    {base pc nextPc : BitVec 64} {bs : List (BitVec 8)} {off : Nat}
    {w : BitVec 32} {inst : Instr} {rb rb' : MachineRegs} {taken : Bool}
    {dq : Dfrac} {ct0 : List Effect}
    (hlen : bs.length ≤ 2 ^ 64) (hoff : off + 4 ≤ bs.length)
    (hpc : pc = base + BitVec.ofNat 64 off) (halign : pc.toNat % 4 = 0)
    (hslice : (bs.drop off).take 4 = leBytes32 w)
    (hdec : Arm64.decode w = some inst)
    (heval : evalPureInstr? pc inst rb = some (nextPc, rb'))
    (htaken : condBrTaken? inst rb = some taken) :
    ReachesEffAt onExit pc
      (codeAt base bs ∗ effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn dq true ∗ regsOwn rb)
      nextPc
      (codeAt base bs ∗ effectsIgnored ∗ ctTraceOwn (ct0 ++ [.pc pc, .branch taken]) ∗ ditOwn dq true ∗ regsOwn rb') :=
  lift_codeWord_ctx hlen hoff hpc hslice (by sep_perm) (by sep_perm)
    (step_condBr_ct (onExit := onExit) (dq := dq) (ct0 := ct0) halign hdec heval htaken)

/-- Pure/branch step in memory-bound-only mode directly inside persistent `codeAt base bs`. -/
theorem step_pure_mem_ctx {onExit : ProcessOutcome → List Effect → Prop}
    {base pc nextPc : BitVec 64} {bs : List (BitVec 8)} {off : Nat}
    {w : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    (hlen : bs.length ≤ 2 ^ 64) (hoff : off + 4 ≤ bs.length)
    (hpc : pc = base + BitVec.ofNat 64 off) (halign : pc.toNat % 4 = 0)
    (hslice : (bs.drop off).take 4 = leBytes32 w)
    (hdec : Arm64.decode w = some inst)
    (heval : evalPureInstr? pc inst rb = some (nextPc, rb'))
    (hzero : isZeroMemNoSvc inst = true := by decide)
    (hdit_pres : ∀ s : State, (execInstPure inst s).dit = s.dit := by
      exact execInstPure_dit_of_isPureAluBranch (by decide))
    (hcpu : instrSupportedBy .baseline inst = true := by rfl) :
    ReachesEffAt onExit pc
      (codeAt base bs ∗ effectsIgnored ∗ ctTraceIgnored ∗ regsOwn rb)
      nextPc
      (codeAt base bs ∗ effectsIgnored ∗ ctTraceIgnored ∗ regsOwn rb') :=
  lift_codeWord_ctx hlen hoff hpc hslice (by sep_perm) (by sep_perm)
    (step_pure_mem (onExit := onExit) halign hdec heval hzero hdit_pres hcpu)

/-- `CpuProfile`-gated pure/branch step in memory-bound-only mode directly inside persistent
    `codeAt base bs ∗ cpuProp Pcpu`, preserving persistent `cpuProp Pcpu` in the postcondition. -/
theorem step_pure_mem_cpu_ctx {onExit : ProcessOutcome → List Effect → Prop}
    {base pc nextPc : BitVec 64} {bs : List (BitVec 8)} {off : Nat}
    {w : BitVec 32} {inst : Instr} {rb rb' : MachineRegs} {Pcpu : CpuProfile → Prop}
    (hlen : bs.length ≤ 2 ^ 64) (hoff : off + 4 ≤ bs.length)
    (hpc : pc = base + BitVec.ofNat 64 off) (halign : pc.toNat % 4 = 0)
    (hslice : (bs.drop off).take 4 = leBytes32 w)
    (hdec : Arm64.decode w = some inst)
    (heval : evalPureInstr? pc inst rb = some (nextPc, rb'))
    (hcpu : ∀ c, Pcpu c → instrSupportedBy c inst = true := by intro c h; exact h)
    (hzero : isZeroMemNoSvc inst = true := by decide)
    (hdit_pres : ∀ s : State, (execInstPure inst s).dit = s.dit := evalPureInstr?_dit_eq heval) :
    ReachesEffAt onExit pc
      (codeAt base bs ∗ cpuProp Pcpu ∗ effectsIgnored ∗ ctTraceIgnored ∗ regsOwn rb)
      nextPc
      (codeAt base bs ∗ cpuProp Pcpu ∗ effectsIgnored ∗ ctTraceIgnored ∗ regsOwn rb') := by
  have hstep := ReachesEffAt.conseq (Entails.of_eq (sepConj_assoc _ _ _).symm)
    (ReachesEffAt.frame (cpuProp Pcpu)
      (step_pure_mem_cpu (onExit := onExit) (Pcpu := Pcpu) halign hdec heval hcpu hzero hdit_pres))
    Entails.rfl
  refine lift_codeWord_ctx hlen hoff hpc hslice ?_ (by sep_perm) hstep
  refine Entails.trans (sepConj_mono_left _ (Entails.of_eq (pers_dup (cpuProp Pcpu)))) ?_
  sep_perm

/-- Pure/branch step in syscall-equivalence mode directly inside persistent `codeAt base bs`. -/
theorem step_pure_sysc_ctx {onExit : ProcessOutcome → List Effect → Prop}
    {base pc nextPc : BitVec 64} {bs : List (BitVec 8)} {off : Nat}
    {w : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    (hlen : bs.length ≤ 2 ^ 64) (hoff : off + 4 ≤ bs.length)
    (hpc : pc = base + BitVec.ofNat 64 off) (halign : pc.toNat % 4 = 0)
    (hslice : (bs.drop off).take 4 = leBytes32 w)
    (hdec : Arm64.decode w = some inst)
    (heval : evalPureInstr? pc inst rb = some (nextPc, rb'))
    (hzero : isZeroMemNoSvc inst = true := by decide)
    (hdit_pres : ∀ s : State, (execInstPure inst s).dit = s.dit := by
      exact execInstPure_dit_of_isPureAluBranch (by decide))
    (hcpu : instrSupportedBy .baseline inst = true := by rfl) :
    ReachesEffAt onExit pc
      (codeAt base bs ∗ syscOnlyCtx ∗ regsOwn rb)
      nextPc
      (codeAt base bs ∗ syscOnlyCtx ∗ regsOwn rb') :=
  lift_codeWord_ctx hlen hoff hpc hslice Entails.rfl Entails.rfl
    (step_pure_sysc (onExit := onExit) halign hdec heval hzero hdit_pres hcpu)

/-- `CpuProfile`-gated pure/branch step in syscall-equivalence mode directly inside persistent
    `codeAt base bs ∗ cpuProp Pcpu`, preserving persistent `cpuProp Pcpu` in the postcondition. -/
theorem step_pure_sysc_cpu_ctx {onExit : ProcessOutcome → List Effect → Prop}
    {base pc nextPc : BitVec 64} {bs : List (BitVec 8)} {off : Nat}
    {w : BitVec 32} {inst : Instr} {rb rb' : MachineRegs} {Pcpu : CpuProfile → Prop}
    (hlen : bs.length ≤ 2 ^ 64) (hoff : off + 4 ≤ bs.length)
    (hpc : pc = base + BitVec.ofNat 64 off) (halign : pc.toNat % 4 = 0)
    (hslice : (bs.drop off).take 4 = leBytes32 w)
    (hdec : Arm64.decode w = some inst)
    (heval : evalPureInstr? pc inst rb = some (nextPc, rb'))
    (hcpu : ∀ c, Pcpu c → instrSupportedBy c inst = true := by intro c h; exact h)
    (hzero : isZeroMemNoSvc inst = true := by decide)
    (hdit_pres : ∀ s : State, (execInstPure inst s).dit = s.dit := evalPureInstr?_dit_eq heval) :
    ReachesEffAt onExit pc
      (codeAt base bs ∗ cpuProp Pcpu ∗ syscOnlyCtx ∗ regsOwn rb)
      nextPc
      (codeAt base bs ∗ cpuProp Pcpu ∗ syscOnlyCtx ∗ regsOwn rb') := by
  have hstep := ReachesEffAt.conseq (Entails.of_eq (sepConj_assoc _ _ _).symm)
    (ReachesEffAt.frame (cpuProp Pcpu)
      (step_pure_sysc_cpu (onExit := onExit) (Pcpu := Pcpu) halign hdec heval hcpu hzero hdit_pres))
    Entails.rfl
  refine lift_codeWord_ctx hlen hoff hpc hslice ?_ (by sep_perm) hstep
  refine Entails.trans (sepConj_mono_left _ (Entails.of_eq (pers_dup (cpuProp Pcpu)))) ?_
  sep_perm

/-- `MSR DIT, #<imm4>` step in CT mode inside persistent `codeAt base bs`,
    requiring persistent `cpuDit`. -/
theorem step_msr_dit_ct_ctx {onExit : ProcessOutcome → List Effect → Prop}
    {base pc : BitVec 64} {bs : List (BitVec 8)} {off : Nat}
    {w : BitVec 32} {imm4 : BitVec 4} {oldDit : Bool} {ct0 : List Effect}
    (hlen : bs.length ≤ 2 ^ 64) (hoff : off + 4 ≤ bs.length)
    (hpc : pc = base + BitVec.ofNat 64 off) (halign : pc.toNat % 4 = 0)
    (hslice : (bs.drop off).take 4 = leBytes32 w)
    (hdec : Arm64.decode w = some (.msrDitImm imm4)) :
    ReachesEffAt onExit pc
      (codeAt base bs ∗ effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn .full oldDit ∗ cpuDit)
      (pc + 4#64)
      (codeAt base bs ∗ effectsIgnored ∗ ctTraceOwn (ct0 ++ [.pc pc]) ∗
        ditOwn .full (imm4.getLsbD 0)) :=
  lift_codeWord_ctx hlen hoff hpc hslice (by sep_perm) Entails.rfl
    (step_msr_dit_ct (onExit := onExit) (oldDit := oldDit) (ct0 := ct0) halign hdec)

/-- General load step in CT + exact memory-credit mode inside persistent `codeAt base bs`. -/
theorem step_mem_read_ct_spend_ctx {onExit : ProcessOutcome → List Effect → Prop}
    {base pc nextPc ea : BitVec 64} {codeBs : List (BitVec 8)} {off : Nat}
    {w : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {dq dqDit : Dfrac} {width : Nat} {bs : List (BitVec 8)} {ct0 effs : List Effect}
    (hclen : codeBs.length ≤ 2 ^ 64) (hoff : off + 4 ≤ codeBs.length)
    (hpc : pc = base + BitVec.ofNat 64 off) (halign : pc.toNat % 4 = 0)
    (hslice : (codeBs.drop off).take 4 = leBytes32 w)
    (hdec : Arm64.decode w = some inst)
    (hsp : checkMemSPAligned inst rb = true)
    (had : evalMemReadAddr? pc inst rb = some (ea, width))
    (hlen : bs.length = width)
    (hfin : evalMemReadFinish? pc inst rb bs = some (nextPc, rb'))
    (heff : evalMemReadEff? pc inst rb = some effs)
    (hditCov : isDitCovered inst = true := by decide) :
    ReachesEffAt onExit pc
      (codeAt base codeBs ∗ effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn dqDit true ∗
        memCredits width ∗ regsOwn rb ∗ ptsTo ea dq bs)
      nextPc
      (codeAt base codeBs ∗ effectsIgnored ∗ ctTraceOwn (ct0 ++ (.pc pc :: effs)) ∗
        ditOwn dqDit true ∗ memSpent width ∗ regsOwn rb' ∗ ptsTo ea dq bs) :=
  lift_codeWord_ctx hclen hoff hpc hslice (by sep_perm) (by sep_perm)
    (step_mem_read_ct_spend (onExit := onExit) (dq := dq) (dqDit := dqDit)
      (ct0 := ct0) halign hdec hsp had hlen hfin heff hditCov)

/-- General store step (overwriting `ptsTo`) in CT + exact memory-credit mode inside persistent
    `codeAt base bs`. -/
theorem step_mem_write_ct_spend_ctx {onExit : ProcessOutcome → List Effect → Prop}
    {base pc nextPc ea : BitVec 64} {codeBs : List (BitVec 8)} {off : Nat}
    {w : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {dqDit : Dfrac} {oldBs newBs : List (BitVec 8)} {ct0 effs : List Effect}
    (hclen : codeBs.length ≤ 2 ^ 64) (hoff : off + 4 ≤ codeBs.length)
    (hpc : pc = base + BitVec.ofNat 64 off) (halign : pc.toNat % 4 = 0)
    (hslice : (codeBs.drop off).take 4 = leBytes32 w)
    (hdec : Arm64.decode w = some inst)
    (hsp : checkMemSPAligned inst rb = true)
    (heval : evalMemWrite? pc inst rb = some (ea, newBs, nextPc, rb'))
    (hlen : oldBs.length = newBs.length)
    (heff : evalMemWriteEff? inst rb = some effs) :
    ReachesEffAt onExit pc
      (codeAt base codeBs ∗ effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn dqDit true ∗
        memCredits newBs.length ∗ regsOwn rb ∗ ptsTo ea .full oldBs)
      nextPc
      (codeAt base codeBs ∗ effectsIgnored ∗ ctTraceOwn (ct0 ++ (.pc pc :: effs)) ∗
        ditOwn dqDit true ∗ memSpent newBs.length ∗ regsOwn rb' ∗ ptsTo ea .full newBs) :=
  lift_codeWord_ctx hclen hoff hpc hslice (by sep_perm) (by sep_perm)
    (step_mem_write_ct_spend (onExit := onExit) (dqDit := dqDit) (ct0 := ct0)
      halign hdec hsp heval hlen heff)

/-- Pure/branch step in unbounded CT mode (`ctUnboundedCtx`, `PSTATE.DIT = 1`) directly inside
    persistent `codeAt base bs`. -/
theorem step_pure_ct_unbounded_ctx {onExit : ProcessOutcome → List Effect → Prop}
    {base pc nextPc : BitVec 64} {bs : List (BitVec 8)} {off : Nat}
    {w : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {dq : Dfrac} {ct0 : List Effect}
    (hlen : bs.length ≤ 2 ^ 64) (hoff : off + 4 ≤ bs.length)
    (hpc : pc = base + BitVec.ofNat 64 off) (halign : pc.toNat % 4 = 0)
    (hslice : (bs.drop off).take 4 = leBytes32 w)
    (hdec : Arm64.decode w = some inst)
    (heval : evalPureInstr? pc inst rb = some (nextPc, rb'))
    (hpure : isCtPureNoEff inst = true := by decide)
    (hdit_pres : ∀ s : State, (execInstPure inst s).dit = s.dit := by
      exact execInstPure_dit_of_isPureAluBranch (by decide))
    (hcpu : instrSupportedBy .baseline inst = true := by rfl) :
    ReachesEffAt onExit pc
      (codeAt base bs ∗ ctUnboundedCtx ∗ ctTraceOwn ct0 ∗ ditOwn dq true ∗ regsOwn rb)
      nextPc
      (codeAt base bs ∗ ctUnboundedCtx ∗ ctTraceOwn (ct0 ++ [.pc pc]) ∗ ditOwn dq true ∗ regsOwn rb') := by
  unfold ctUnboundedCtx
  have hstep := step_pure_ct_ctx (onExit := onExit) (dq := dq) (ct0 := ct0)
    hlen hoff hpc halign hslice hdec heval hpure hdit_pres hcpu
  have hfr := ReachesEffAt.frame (syscallTraceIgnored ∗ memCreditsUnbounded) hstep
  exact ReachesEffAt.conseq (by sep_perm) hfr (by sep_perm)

/-- `CpuProfile`-gated pure/branch step in unbounded CT mode (`ctUnboundedCtx`, `PSTATE.DIT = 1`)
    directly inside persistent `codeAt base bs ∗ cpuProp Pcpu`, preserving `cpuProp Pcpu`. -/
theorem step_pure_ct_unbounded_cpu_ctx {onExit : ProcessOutcome → List Effect → Prop}
    {base pc nextPc : BitVec 64} {bs : List (BitVec 8)} {off : Nat}
    {w : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {dq : Dfrac} {ct0 : List Effect} {Pcpu : CpuProfile → Prop}
    (hlen : bs.length ≤ 2 ^ 64) (hoff : off + 4 ≤ bs.length)
    (hpc : pc = base + BitVec.ofNat 64 off) (halign : pc.toNat % 4 = 0)
    (hslice : (bs.drop off).take 4 = leBytes32 w)
    (hdec : Arm64.decode w = some inst)
    (heval : evalPureInstr? pc inst rb = some (nextPc, rb'))
    (hcpu : ∀ c, Pcpu c → instrSupportedBy c inst = true := by intro c h; exact h)
    (hpure : isCtPureNoEffCpu inst = true := by decide)
    (hdit_pres : ∀ s : State, (execInstPure inst s).dit = s.dit := evalPureInstr?_dit_eq heval) :
    ReachesEffAt onExit pc
      (codeAt base bs ∗ cpuProp Pcpu ∗ ctUnboundedCtx ∗ ctTraceOwn ct0 ∗ ditOwn dq true ∗ regsOwn rb)
      nextPc
      (codeAt base bs ∗ cpuProp Pcpu ∗ ctUnboundedCtx ∗ ctTraceOwn (ct0 ++ [.pc pc]) ∗
        ditOwn dq true ∗ regsOwn rb') := by
  unfold ctUnboundedCtx
  have hstep := step_pure_ct_cpu_ctx (onExit := onExit) (dq := dq) (ct0 := ct0) (Pcpu := Pcpu)
    hlen hoff hpc halign hslice hdec heval hcpu hpure hdit_pres
  have hfr := ReachesEffAt.frame (syscallTraceIgnored ∗ memCreditsUnbounded) hstep
  exact ReachesEffAt.conseq (by sep_perm) hfr (by sep_perm)

/-- Conditional branch step (`B.<cond>`, `CBZ`/`CBNZ`, `TBZ`/`TBNZ`) in unbounded CT mode
    (`ctUnboundedCtx`, `PSTATE.DIT = 1`) directly inside persistent `codeAt base bs`. -/
theorem step_condBr_ct_unbounded_ctx {onExit : ProcessOutcome → List Effect → Prop}
    {base pc nextPc : BitVec 64} {bs : List (BitVec 8)} {off : Nat}
    {w : BitVec 32} {inst : Instr} {rb rb' : MachineRegs} {taken : Bool}
    {dq : Dfrac} {ct0 : List Effect}
    (hlen : bs.length ≤ 2 ^ 64) (hoff : off + 4 ≤ bs.length)
    (hpc : pc = base + BitVec.ofNat 64 off) (halign : pc.toNat % 4 = 0)
    (hslice : (bs.drop off).take 4 = leBytes32 w)
    (hdec : Arm64.decode w = some inst)
    (heval : evalPureInstr? pc inst rb = some (nextPc, rb'))
    (htaken : condBrTaken? inst rb = some taken) :
    ReachesEffAt onExit pc
      (codeAt base bs ∗ ctUnboundedCtx ∗ ctTraceOwn ct0 ∗ ditOwn dq true ∗ regsOwn rb)
      nextPc
      (codeAt base bs ∗ ctUnboundedCtx ∗ ctTraceOwn (ct0 ++ [.pc pc, .branch taken]) ∗
        ditOwn dq true ∗ regsOwn rb') := by
  unfold ctUnboundedCtx
  have hstep := step_condBr_ct_ctx (onExit := onExit) (dq := dq) (ct0 := ct0)
    hlen hoff hpc halign hslice hdec heval htaken
  have hfr := ReachesEffAt.frame (syscallTraceIgnored ∗ memCreditsUnbounded) hstep
  exact ReachesEffAt.conseq (by sep_perm) hfr (by sep_perm)

/-- `MSR DIT, #<imm4>` step in unbounded CT mode (`ctUnboundedCtx`) inside persistent
    `codeAt base bs`, requiring persistent `cpuDit`. -/
theorem step_msr_dit_ct_unbounded_ctx {onExit : ProcessOutcome → List Effect → Prop}
    {base pc : BitVec 64} {bs : List (BitVec 8)} {off : Nat}
    {w : BitVec 32} {imm4 : BitVec 4} {oldDit : Bool} {ct0 : List Effect}
    (hlen : bs.length ≤ 2 ^ 64) (hoff : off + 4 ≤ bs.length)
    (hpc : pc = base + BitVec.ofNat 64 off) (halign : pc.toNat % 4 = 0)
    (hslice : (bs.drop off).take 4 = leBytes32 w)
    (hdec : Arm64.decode w = some (.msrDitImm imm4)) :
    ReachesEffAt onExit pc
      (codeAt base bs ∗ ctUnboundedCtx ∗ ctTraceOwn ct0 ∗ ditOwn .full oldDit ∗ cpuDit)
      (pc + 4#64)
      (codeAt base bs ∗ ctUnboundedCtx ∗ ctTraceOwn (ct0 ++ [.pc pc]) ∗
        ditOwn .full (imm4.getLsbD 0)) := by
  unfold ctUnboundedCtx
  have hstep := step_msr_dit_ct_ctx (onExit := onExit) (oldDit := oldDit) (ct0 := ct0)
    hlen hoff hpc halign hslice hdec
  have hfr := ReachesEffAt.frame (syscallTraceIgnored ∗ memCreditsUnbounded) hstep
  exact ReachesEffAt.conseq (by sep_perm) hfr (by sep_perm)

/-- General load step in unbounded CT mode (`ctUnboundedCtx`, `PSTATE.DIT = 1`) directly inside
    persistent `codeAt base codeBs`, automatically minting and discharging `memCredits width`. -/
theorem step_mem_read_ct_unbounded_ctx {onExit : ProcessOutcome → List Effect → Prop}
    {base pc nextPc ea : BitVec 64} {codeBs : List (BitVec 8)} {off : Nat}
    {w : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {dq dqDit : Dfrac} {width : Nat} {bs : List (BitVec 8)} {ct0 effs : List Effect}
    (hclen : codeBs.length ≤ 2 ^ 64) (hoff : off + 4 ≤ codeBs.length)
    (hpc : pc = base + BitVec.ofNat 64 off) (halign : pc.toNat % 4 = 0)
    (hslice : (codeBs.drop off).take 4 = leBytes32 w)
    (hdec : Arm64.decode w = some inst)
    (hsp : checkMemSPAligned inst rb = true)
    (had : evalMemReadAddr? pc inst rb = some (ea, width))
    (hlen : bs.length = width)
    (hfin : evalMemReadFinish? pc inst rb bs = some (nextPc, rb'))
    (heff : evalMemReadEff? pc inst rb = some effs)
    (hditCov : isDitCovered inst = true := by decide) :
    ReachesEffAt onExit pc
      (codeAt base codeBs ∗ ctUnboundedCtx ∗ ctTraceOwn ct0 ∗ ditOwn dqDit true ∗
        regsOwn rb ∗ ptsTo ea dq bs)
      nextPc
      (codeAt base codeBs ∗ ctUnboundedCtx ∗ ctTraceOwn (ct0 ++ (.pc pc :: effs)) ∗
        ditOwn dqDit true ∗ regsOwn rb' ∗ ptsTo ea dq bs) := by
  unfold ctUnboundedCtx
  have hstep := step_mem_read_ct_spend_ctx (onExit := onExit) (dq := dq) (dqDit := dqDit)
    (ct0 := ct0) hclen hoff hpc halign hslice hdec hsp had hlen hfin heff hditCov
  have hfr := ReachesEffAt.frame (syscallTraceIgnored ∗ memCreditsUnbounded) hstep
  refine ReachesEffAt.conseq ?_ hfr ?_
  · refine Entails.trans
      (by sep_perm :
        (codeAt base codeBs ∗ (effectsIgnored ∗ syscallTraceIgnored ∗ memCreditsUnbounded) ∗
          ctTraceOwn ct0 ∗ ditOwn dqDit true ∗ regsOwn rb ∗ ptsTo ea dq bs) ⊢
        (memCreditsUnbounded ∗
          (codeAt base codeBs ∗ effectsIgnored ∗ syscallTraceIgnored ∗
            ctTraceOwn ct0 ∗ ditOwn dqDit true ∗ regsOwn rb ∗ ptsTo ea dq bs))) ?_
    refine Entails.trans (sepConj_mono (Entails.of_eq (memCreditsUnbounded_split width)) (Entails.refl _)) ?_
    sep_perm
  · exact Entails.trans (by sep_perm :
      ((codeAt base codeBs ∗ effectsIgnored ∗ ctTraceOwn (ct0 ++ (.pc pc :: effs)) ∗
          ditOwn dqDit true ∗ memSpent width ∗ regsOwn rb' ∗ ptsTo ea dq bs) ∗
        (syscallTraceIgnored ∗ memCreditsUnbounded)) ⊢
      (memSpent width ∗
        (codeAt base codeBs ∗ (effectsIgnored ∗ syscallTraceIgnored ∗ memCreditsUnbounded) ∗
          ctTraceOwn (ct0 ++ (.pc pc :: effs)) ∗ ditOwn dqDit true ∗ regsOwn rb' ∗ ptsTo ea dq bs)))
      (sepConj_elim_right _ _)

/-- General store step (overwriting `ptsTo`) in unbounded CT mode (`ctUnboundedCtx`,
    `PSTATE.DIT = 1`) directly inside persistent `codeAt base codeBs`, automatically minting and
    discharging `memCredits newBs.length`. -/
theorem step_mem_write_ct_unbounded_ctx {onExit : ProcessOutcome → List Effect → Prop}
    {base pc nextPc ea : BitVec 64} {codeBs : List (BitVec 8)} {off : Nat}
    {w : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {dqDit : Dfrac} {oldBs newBs : List (BitVec 8)} {ct0 effs : List Effect}
    (hclen : codeBs.length ≤ 2 ^ 64) (hoff : off + 4 ≤ codeBs.length)
    (hpc : pc = base + BitVec.ofNat 64 off) (halign : pc.toNat % 4 = 0)
    (hslice : (codeBs.drop off).take 4 = leBytes32 w)
    (hdec : Arm64.decode w = some inst)
    (hsp : checkMemSPAligned inst rb = true)
    (heval : evalMemWrite? pc inst rb = some (ea, newBs, nextPc, rb'))
    (hlen : oldBs.length = newBs.length)
    (heff : evalMemWriteEff? inst rb = some effs) :
    ReachesEffAt onExit pc
      (codeAt base codeBs ∗ ctUnboundedCtx ∗ ctTraceOwn ct0 ∗ ditOwn dqDit true ∗
        regsOwn rb ∗ ptsTo ea .full oldBs)
      nextPc
      (codeAt base codeBs ∗ ctUnboundedCtx ∗ ctTraceOwn (ct0 ++ (.pc pc :: effs)) ∗
        ditOwn dqDit true ∗ regsOwn rb' ∗ ptsTo ea .full newBs) := by
  unfold ctUnboundedCtx
  have hstep := step_mem_write_ct_spend_ctx (onExit := onExit) (dqDit := dqDit) (ct0 := ct0)
    hclen hoff hpc halign hslice hdec hsp heval hlen heff
  have hfr := ReachesEffAt.frame (syscallTraceIgnored ∗ memCreditsUnbounded) hstep
  refine ReachesEffAt.conseq ?_ hfr ?_
  · refine Entails.trans
      (by sep_perm :
        (codeAt base codeBs ∗ (effectsIgnored ∗ syscallTraceIgnored ∗ memCreditsUnbounded) ∗
          ctTraceOwn ct0 ∗ ditOwn dqDit true ∗ regsOwn rb ∗ ptsTo ea .full oldBs) ⊢
        (memCreditsUnbounded ∗
          (codeAt base codeBs ∗ effectsIgnored ∗ syscallTraceIgnored ∗
            ctTraceOwn ct0 ∗ ditOwn dqDit true ∗ regsOwn rb ∗ ptsTo ea .full oldBs))) ?_
    refine Entails.trans (sepConj_mono (Entails.of_eq (memCreditsUnbounded_split newBs.length)) (Entails.refl _)) ?_
    sep_perm
  · exact Entails.trans (by sep_perm :
      ((codeAt base codeBs ∗ effectsIgnored ∗ ctTraceOwn (ct0 ++ (.pc pc :: effs)) ∗
          ditOwn dqDit true ∗ memSpent newBs.length ∗ regsOwn rb' ∗ ptsTo ea .full newBs) ∗
        (syscallTraceIgnored ∗ memCreditsUnbounded)) ⊢
      (memSpent newBs.length ∗
        (codeAt base codeBs ∗ (effectsIgnored ∗ syscallTraceIgnored ∗ memCreditsUnbounded) ∗
          ctTraceOwn (ct0 ++ (.pc pc :: effs)) ∗ ditOwn dqDit true ∗ regsOwn rb' ∗ ptsTo ea .full newBs)))
      (sepConj_elim_right _ _)

/-- `SYS_read` (`63`) on `stdin` over `ptsToUninit` in CT + exact memory-credit mode inside
    persistent `codeAt base codeBs`. -/
theorem step_sys_read_stdin_ct_spend_ctx {onExit : ProcessOutcome → List Effect → Prop}
    {base pc : BitVec 64} {codeBs : List (BitVec 8)} {off : Nat}
    {rb : MachineRegs} {rem : List (BitVec 8)} {ct0 : List Effect}
    (hclen : codeBs.length ≤ 2 ^ 64) (hoff : off + 4 ≤ codeBs.length)
    (hpc : pc = base + BitVec.ofNat 64 off) (halign : pc.toNat % 4 = 0)
    (hslice : (codeBs.drop off).take 4 = leBytes32 svc0InstrWord)
    (hnr : rb.x8 = SYS_READ) (hfd : rb.x0.truncate 32 = 0#32)
    (hmax : rb.x2.toNat ≤ MAX_RW_COUNT := by omega)
    (hzero : rb.x2 = 0#64 → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    let chunk := rem.take rb.x2.toNat
    ReachesEffAt onExit pc
      (codeAt base codeBs ∗ effectsIgnored ∗ ctTraceOwn ct0 ∗ syscallTraceIgnored ∗
        memCredits chunk.length ∗ regsOwn rb ∗ ptsToUninit rb.x1 rb.x2.toNat ∗ stdinStream rem)
      (pc + 4#64)
      (codeAt base codeBs ∗ effectsIgnored ∗ ctTraceOwn (ct0 ++ ctReadStdinDelta pc rb chunk.length) ∗
        syscallTraceIgnored ∗ memSpent chunk.length ∗
        regsOwn { rb with x0 := BitVec.ofNat 64 chunk.length } ∗
        ptsTo rb.x1 .full chunk ∗
        ptsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length) ∗
        stdinStream (rem.drop rb.x2.toNat)) := by
  intro chunk
  exact lift_codeWord_ctx hclen hoff hpc hslice (by sep_perm) (by sep_perm)
    (step_sys_read_stdin_ct_spend (onExit := onExit) (rem := rem) (ct0 := ct0)
      halign hnr hfd hmax hzero)

/-- `SYS_read` (`63`) on `stdin` over initialized `ptsTo` in CT + exact memory-credit mode inside
    persistent `codeAt base codeBs`. -/
theorem step_sys_read_stdin_ptsTo_ct_spend_ctx {onExit : ProcessOutcome → List Effect → Prop}
    {base pc : BitVec 64} {codeBs : List (BitVec 8)} {off : Nat}
    {rb : MachineRegs} {oldBs rem : List (BitVec 8)} {ct0 : List Effect}
    (hclen : codeBs.length ≤ 2 ^ 64) (hoff : off + 4 ≤ codeBs.length)
    (hpc : pc = base + BitVec.ofNat 64 off) (halign : pc.toNat % 4 = 0)
    (hslice : (codeBs.drop off).take 4 = leBytes32 svc0InstrWord)
    (hnr : rb.x8 = SYS_READ) (hfd : rb.x0.truncate 32 = 0#32)
    (hlen : oldBs.length = rb.x2.toNat)
    (hmax : rb.x2.toNat ≤ MAX_RW_COUNT := by omega)
    (hzero : rb.x2 = 0#64 → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    let chunk := rem.take rb.x2.toNat
    ReachesEffAt onExit pc
      (codeAt base codeBs ∗ effectsIgnored ∗ ctTraceOwn ct0 ∗ syscallTraceIgnored ∗
        memCredits chunk.length ∗ regsOwn rb ∗ ptsTo rb.x1 .full oldBs ∗ stdinStream rem)
      (pc + 4#64)
      (codeAt base codeBs ∗ effectsIgnored ∗ ctTraceOwn (ct0 ++ ctReadStdinDelta pc rb chunk.length) ∗
        syscallTraceIgnored ∗ memSpent chunk.length ∗
        regsOwn { rb with x0 := BitVec.ofNat 64 chunk.length } ∗
        ptsTo rb.x1 .full chunk ∗
        ptsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length) ∗
        stdinStream (rem.drop rb.x2.toNat)) := by
  intro chunk
  exact lift_codeWord_ctx hclen hoff hpc hslice (by sep_perm) (by sep_perm)
    (step_sys_read_stdin_ptsTo_ct_spend (onExit := onExit) (oldBs := oldBs) (rem := rem)
      (ct0 := ct0) halign hnr hfd hlen hmax hzero)

/-- `SYS_write` (`64`) on `stdout` in CT + exact memory-credit mode inside persistent
    `codeAt base codeBs`. -/
theorem step_sys_write_stdout_ct_spend_ctx {onExit : ProcessOutcome → List Effect → Prop}
    {base pc : BitVec 64} {codeBs : List (BitVec 8)} {off : Nat}
    {rb : MachineRegs} {dq : Dfrac} {bs outBytes : List (BitVec 8)} {ct0 : List Effect}
    (hclen : codeBs.length ≤ 2 ^ 64) (hoff : off + 4 ≤ codeBs.length)
    (hpc : pc = base + BitVec.ofNat 64 off) (halign : pc.toNat % 4 = 0)
    (hslice : (codeBs.drop off).take 4 = leBytes32 svc0InstrWord)
    (hnr : rb.x8 = SYS_WRITE) (hfd : rb.x0.truncate 32 = 1#32) (hlen : rb.x2.toNat = bs.length)
    (hmax : bs.length ≤ MAX_RW_COUNT := by omega)
    (hzero : bs = [] → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    ReachesEffAt onExit pc
      (codeAt base codeBs ∗ effectsIgnored ∗ ctTraceOwn ct0 ∗ syscallTraceIgnored ∗
        memCredits bs.length ∗ regsOwn rb ∗ ptsTo rb.x1 dq bs ∗ stdoutStream outBytes)
      (pc + 4#64)
      (codeAt base codeBs ∗ effectsIgnored ∗ ctTraceOwn (ct0 ++ ctWriteStdoutDelta pc rb bs.length) ∗
        syscallTraceIgnored ∗ memSpent bs.length ∗
        regsOwn { rb with x0 := BitVec.ofNat 64 bs.length } ∗
        ptsTo rb.x1 dq bs ∗ stdoutStream (outBytes ++ bs)) :=
  lift_codeWord_ctx hclen hoff hpc hslice (by sep_perm) (by sep_perm)
    (step_sys_write_stdout_ct_spend (onExit := onExit) (dq := dq) (outBytes := outBytes)
      (ct0 := ct0) halign hnr hfd hlen hmax hzero)

/-- `SYS_read` (`63`) on `stdin` over `ptsToUninit` in syscall-equivalence mode inside persistent
    `codeAt base codeBs`. -/
theorem step_sys_read_stdin_sysc_ctx {onExit : ProcessOutcome → List Effect → Prop}
    {base pc : BitVec 64} {codeBs : List (BitVec 8)} {off : Nat}
    {rb : MachineRegs} {rem : List (BitVec 8)} {st0 : List SyscallEvent}
    (hclen : codeBs.length ≤ 2 ^ 64) (hoff : off + 4 ≤ codeBs.length)
    (hpc : pc = base + BitVec.ofNat 64 off) (halign : pc.toNat % 4 = 0)
    (hslice : (codeBs.drop off).take 4 = leBytes32 svc0InstrWord)
    (hnr : rb.x8 = SYS_READ) (hfd : rb.x0.truncate 32 = 0#32)
    (hmax : rb.x2.toNat ≤ MAX_RW_COUNT := by omega)
    (hzero : rb.x2 = 0#64 → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    let chunk := rem.take rb.x2.toNat
    ReachesEffAt onExit pc
      (codeAt base codeBs ∗ syscOnlyCtx ∗ syscallTraceOwn st0 ∗
        regsOwn rb ∗ ptsToUninit rb.x1 rb.x2.toNat ∗ stdinStream rem)
      (pc + 4#64)
      (codeAt base codeBs ∗ syscOnlyCtx ∗
        syscallTraceOwn (st0 ++ [.read 0#32 rb.x2.toNat (BitVec.ofNat 64 chunk.length)]) ∗
        regsOwn { rb with x0 := BitVec.ofNat 64 chunk.length } ∗
        ptsTo rb.x1 .full chunk ∗
        ptsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length) ∗
        stdinStream (rem.drop rb.x2.toNat)) := by
  intro chunk
  unfold syscOnlyCtx
  exact lift_codeWord_ctx hclen hoff hpc hslice (by sep_perm) (by sep_perm)
    (step_sys_read_stdin_sysc (onExit := onExit) (rem := rem) (st0 := st0)
      halign hnr hfd hmax hzero)

/-- `SYS_read` (`63`) on `stdin` over initialized `ptsTo` in syscall-equivalence mode inside
    persistent `codeAt base codeBs`. -/
theorem step_sys_read_stdin_ptsTo_sysc_ctx {onExit : ProcessOutcome → List Effect → Prop}
    {base pc : BitVec 64} {codeBs : List (BitVec 8)} {off : Nat}
    {rb : MachineRegs} {oldBs rem : List (BitVec 8)} {st0 : List SyscallEvent}
    (hclen : codeBs.length ≤ 2 ^ 64) (hoff : off + 4 ≤ codeBs.length)
    (hpc : pc = base + BitVec.ofNat 64 off) (halign : pc.toNat % 4 = 0)
    (hslice : (codeBs.drop off).take 4 = leBytes32 svc0InstrWord)
    (hnr : rb.x8 = SYS_READ) (hfd : rb.x0.truncate 32 = 0#32)
    (hlen : oldBs.length = rb.x2.toNat)
    (hmax : rb.x2.toNat ≤ MAX_RW_COUNT := by omega)
    (hzero : rb.x2 = 0#64 → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    let chunk := rem.take rb.x2.toNat
    ReachesEffAt onExit pc
      (codeAt base codeBs ∗ syscOnlyCtx ∗ syscallTraceOwn st0 ∗
        regsOwn rb ∗ ptsTo rb.x1 .full oldBs ∗ stdinStream rem)
      (pc + 4#64)
      (codeAt base codeBs ∗ syscOnlyCtx ∗
        syscallTraceOwn (st0 ++ [.read 0#32 rb.x2.toNat (BitVec.ofNat 64 chunk.length)]) ∗
        regsOwn { rb with x0 := BitVec.ofNat 64 chunk.length } ∗
        ptsTo rb.x1 .full chunk ∗
        ptsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length) ∗
        stdinStream (rem.drop rb.x2.toNat)) := by
  intro chunk
  unfold syscOnlyCtx
  exact lift_codeWord_ctx hclen hoff hpc hslice (by sep_perm) (by sep_perm)
    (step_sys_read_stdin_ptsTo_sysc (onExit := onExit) (oldBs := oldBs) (rem := rem)
      (st0 := st0) halign hnr hfd hlen hmax hzero)

/-- `SYS_write` (`64`) on `stdout` in syscall-equivalence mode inside persistent
    `codeAt base codeBs`. -/
theorem step_sys_write_stdout_sysc_ctx {onExit : ProcessOutcome → List Effect → Prop}
    {base pc : BitVec 64} {codeBs : List (BitVec 8)} {off : Nat}
    {rb : MachineRegs} {dq : Dfrac} {bs outBytes : List (BitVec 8)} {st0 : List SyscallEvent}
    (hclen : codeBs.length ≤ 2 ^ 64) (hoff : off + 4 ≤ codeBs.length)
    (hpc : pc = base + BitVec.ofNat 64 off) (halign : pc.toNat % 4 = 0)
    (hslice : (codeBs.drop off).take 4 = leBytes32 svc0InstrWord)
    (hnr : rb.x8 = SYS_WRITE) (hfd : rb.x0.truncate 32 = 1#32) (hlen : rb.x2.toNat = bs.length)
    (hmax : bs.length ≤ MAX_RW_COUNT := by omega)
    (hzero : bs = [] → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    ReachesEffAt onExit pc
      (codeAt base codeBs ∗ syscOnlyCtx ∗ syscallTraceOwn st0 ∗
        regsOwn rb ∗ ptsTo rb.x1 dq bs ∗ stdoutStream outBytes)
      (pc + 4#64)
      (codeAt base codeBs ∗ syscOnlyCtx ∗
        syscallTraceOwn (st0 ++ [.write 1#32 (some bs) (BitVec.ofNat 64 bs.length)]) ∗
        regsOwn { rb with x0 := BitVec.ofNat 64 bs.length } ∗
        ptsTo rb.x1 dq bs ∗ stdoutStream (outBytes ++ bs)) := by
  unfold syscOnlyCtx
  exact lift_codeWord_ctx hclen hoff hpc hslice (by sep_perm) (by sep_perm)
    (step_sys_write_stdout_sysc (onExit := onExit) (dq := dq) (outBytes := outBytes)
      (st0 := st0) halign hnr hfd hlen hmax hzero)

/-- `SYS_exit`/`SYS_exit_group` directly inside persistent `codeAt base bs` using any `EffExitObs`. -/
theorem step_sys_exit_obs_ctx {onExit : ProcessOutcome → List Effect → Prop}
    {base pc : BitVec 64} {codeBs : List (BitVec 8)} {off : Nat}
    {rb : MachineRegs} {Robs : SepProp} {Pobs : List Effect → Prop}
    {outBytes errBytes : List (BitVec 8)} {dq : Dfrac} {entries : FsPath → Option FsEntry}
    (hclen : codeBs.length ≤ 2 ^ 64) (hoff : off + 4 ≤ codeBs.length)
    (hpc : pc = base + BitVec.ofNat 64 off) (halign : pc.toNat % 4 = 0)
    (hslice : (codeBs.drop off).take 4 = leBytes32 svc0InstrWord)
    (hnr : rb.x8 = SYS_EXIT ∨ rb.x8 = SYS_EXIT_GROUP)
    (hobs : EffExitObs Robs Pobs)
    (hexit : ∀ eff (fs : FsState), Pobs eff → fs.entries = entries →
      onExit { exitCode := rb.x0 &&& 0xff#64, signal := none, stdout := outBytes, stderr := errBytes, fs := fs }
        (eff ++ [.pc pc, .svcObs rb.x8 [rb.x0], .syscall (.exit (rb.x0 &&& 0xff#64))])) :
    (singleThreadMode ∗ codeAt base codeBs ∗ Robs ∗ regsOwn rb ∗ stdoutStream outBytes ∗
      stderrStream errBytes ∗ fsEntries dq entries) ⊢ ExecAtEff onExit pc :=
  Entails.trans (Q := codeAt base codeBs ∗
      (singleThreadMode ∗ Robs ∗ regsOwn rb ∗ stdoutStream outBytes ∗ stderrStream errBytes ∗ fsEntries dq entries))
    (by sep_perm)
    (execAtEffG_with_codeWord (A := arm64EffHoareArch) arm64CodeSliceArch
      hclen hoff hpc hslice
      (Entails.trans (by
        change (codeAt pc (leBytes32 svc0InstrWord) ∗
            (singleThreadMode ∗ Robs ∗ regsOwn rb ∗ stdoutStream outBytes ∗
              stderrStream errBytes ∗ fsEntries dq entries)) ⊢ _
        sep_perm)
        (ExecAtEff.step_sys_exit_obs (dq := dq) halign hnr hobs hexit)))

/-! ## 2. Pure Evaluator Normalization Tactic (`eff_eval`) -/

theorem eff_shift64_lsl_zero (x : BitVec 64) : shift64 x .LSL 0 = x :=
  BitVec.shiftLeft_zero x

theorem eff_shift32_lsl_zero (x : BitVec 32) : shift32 x .LSL 0 = x :=
  BitVec.shiftLeft_zero x

theorem eff_readGpr_0 (rb : MachineRegs) : rb.readGpr 0#5 = rb.x0 := rfl
theorem eff_readGpr_1 (rb : MachineRegs) : rb.readGpr 1#5 = rb.x1 := rfl
theorem eff_readGpr_2 (rb : MachineRegs) : rb.readGpr 2#5 = rb.x2 := rfl
theorem eff_readGpr_3 (rb : MachineRegs) : rb.readGpr 3#5 = rb.x3 := rfl
theorem eff_readGpr_4 (rb : MachineRegs) : rb.readGpr 4#5 = rb.x4 := rfl
theorem eff_readGpr_5 (rb : MachineRegs) : rb.readGpr 5#5 = rb.x5 := rfl
theorem eff_readGpr_6 (rb : MachineRegs) : rb.readGpr 6#5 = rb.x6 := rfl
theorem eff_readGpr_7 (rb : MachineRegs) : rb.readGpr 7#5 = rb.x7 := rfl
theorem eff_readGpr_8 (rb : MachineRegs) : rb.readGpr 8#5 = rb.x8 := rfl
theorem eff_readGpr_9 (rb : MachineRegs) : rb.readGpr 9#5 = rb.x9 := rfl
theorem eff_readGpr_10 (rb : MachineRegs) : rb.readGpr 10#5 = rb.x10 := rfl
theorem eff_readGpr_11 (rb : MachineRegs) : rb.readGpr 11#5 = rb.x11 := rfl
theorem eff_readGpr_12 (rb : MachineRegs) : rb.readGpr 12#5 = rb.x12 := rfl
theorem eff_readGpr_13 (rb : MachineRegs) : rb.readGpr 13#5 = rb.x13 := rfl
theorem eff_readGpr_14 (rb : MachineRegs) : rb.readGpr 14#5 = rb.x14 := rfl
theorem eff_readGpr_15 (rb : MachineRegs) : rb.readGpr 15#5 = rb.x15 := rfl
theorem eff_readGpr_16 (rb : MachineRegs) : rb.readGpr 16#5 = rb.x16 := rfl
theorem eff_readGpr_17 (rb : MachineRegs) : rb.readGpr 17#5 = rb.x17 := rfl
theorem eff_readGpr_18 (rb : MachineRegs) : rb.readGpr 18#5 = rb.x18 := rfl
theorem eff_readGpr_19 (rb : MachineRegs) : rb.readGpr 19#5 = rb.x19 := rfl
theorem eff_readGpr_20 (rb : MachineRegs) : rb.readGpr 20#5 = rb.x20 := rfl
theorem eff_readGpr_21 (rb : MachineRegs) : rb.readGpr 21#5 = rb.x21 := rfl
theorem eff_readGpr_22 (rb : MachineRegs) : rb.readGpr 22#5 = rb.x22 := rfl
theorem eff_readGpr_23 (rb : MachineRegs) : rb.readGpr 23#5 = rb.x23 := rfl
theorem eff_readGpr_24 (rb : MachineRegs) : rb.readGpr 24#5 = rb.x24 := rfl
theorem eff_readGpr_25 (rb : MachineRegs) : rb.readGpr 25#5 = rb.x25 := rfl
theorem eff_readGpr_26 (rb : MachineRegs) : rb.readGpr 26#5 = rb.x26 := rfl
theorem eff_readGpr_27 (rb : MachineRegs) : rb.readGpr 27#5 = rb.x27 := rfl
theorem eff_readGpr_28 (rb : MachineRegs) : rb.readGpr 28#5 = rb.x28 := rfl
theorem eff_readGpr_29 (rb : MachineRegs) : rb.readGpr 29#5 = rb.x29 := rfl
theorem eff_readGpr_30 (rb : MachineRegs) : rb.readGpr 30#5 = rb.x30 := rfl
theorem eff_readGpr_31 (rb : MachineRegs) : rb.readGpr 31#5 = 0#64 := rfl

theorem eff_writeGpr_0 (rb : MachineRegs) (v : BitVec 64) : rb.writeGpr 0#5 v = { rb with x0 := v } := rfl
theorem eff_writeGpr_1 (rb : MachineRegs) (v : BitVec 64) : rb.writeGpr 1#5 v = { rb with x1 := v } := rfl
theorem eff_writeGpr_2 (rb : MachineRegs) (v : BitVec 64) : rb.writeGpr 2#5 v = { rb with x2 := v } := rfl
theorem eff_writeGpr_3 (rb : MachineRegs) (v : BitVec 64) : rb.writeGpr 3#5 v = { rb with x3 := v } := rfl
theorem eff_writeGpr_4 (rb : MachineRegs) (v : BitVec 64) : rb.writeGpr 4#5 v = { rb with x4 := v } := rfl
theorem eff_writeGpr_5 (rb : MachineRegs) (v : BitVec 64) : rb.writeGpr 5#5 v = { rb with x5 := v } := rfl
theorem eff_writeGpr_6 (rb : MachineRegs) (v : BitVec 64) : rb.writeGpr 6#5 v = { rb with x6 := v } := rfl
theorem eff_writeGpr_7 (rb : MachineRegs) (v : BitVec 64) : rb.writeGpr 7#5 v = { rb with x7 := v } := rfl
theorem eff_writeGpr_8 (rb : MachineRegs) (v : BitVec 64) : rb.writeGpr 8#5 v = { rb with x8 := v } := rfl
theorem eff_writeGpr_9 (rb : MachineRegs) (v : BitVec 64) : rb.writeGpr 9#5 v = { rb with x9 := v } := rfl
theorem eff_writeGpr_10 (rb : MachineRegs) (v : BitVec 64) : rb.writeGpr 10#5 v = { rb with x10 := v } := rfl
theorem eff_writeGpr_11 (rb : MachineRegs) (v : BitVec 64) : rb.writeGpr 11#5 v = { rb with x11 := v } := rfl
theorem eff_writeGpr_12 (rb : MachineRegs) (v : BitVec 64) : rb.writeGpr 12#5 v = { rb with x12 := v } := rfl
theorem eff_writeGpr_13 (rb : MachineRegs) (v : BitVec 64) : rb.writeGpr 13#5 v = { rb with x13 := v } := rfl
theorem eff_writeGpr_14 (rb : MachineRegs) (v : BitVec 64) : rb.writeGpr 14#5 v = { rb with x14 := v } := rfl
theorem eff_writeGpr_15 (rb : MachineRegs) (v : BitVec 64) : rb.writeGpr 15#5 v = { rb with x15 := v } := rfl
theorem eff_writeGpr_16 (rb : MachineRegs) (v : BitVec 64) : rb.writeGpr 16#5 v = { rb with x16 := v } := rfl
theorem eff_writeGpr_17 (rb : MachineRegs) (v : BitVec 64) : rb.writeGpr 17#5 v = { rb with x17 := v } := rfl
theorem eff_writeGpr_18 (rb : MachineRegs) (v : BitVec 64) : rb.writeGpr 18#5 v = { rb with x18 := v } := rfl
theorem eff_writeGpr_19 (rb : MachineRegs) (v : BitVec 64) : rb.writeGpr 19#5 v = { rb with x19 := v } := rfl
theorem eff_writeGpr_20 (rb : MachineRegs) (v : BitVec 64) : rb.writeGpr 20#5 v = { rb with x20 := v } := rfl
theorem eff_writeGpr_21 (rb : MachineRegs) (v : BitVec 64) : rb.writeGpr 21#5 v = { rb with x21 := v } := rfl
theorem eff_writeGpr_22 (rb : MachineRegs) (v : BitVec 64) : rb.writeGpr 22#5 v = { rb with x22 := v } := rfl
theorem eff_writeGpr_23 (rb : MachineRegs) (v : BitVec 64) : rb.writeGpr 23#5 v = { rb with x23 := v } := rfl
theorem eff_writeGpr_24 (rb : MachineRegs) (v : BitVec 64) : rb.writeGpr 24#5 v = { rb with x24 := v } := rfl
theorem eff_writeGpr_25 (rb : MachineRegs) (v : BitVec 64) : rb.writeGpr 25#5 v = { rb with x25 := v } := rfl
theorem eff_writeGpr_26 (rb : MachineRegs) (v : BitVec 64) : rb.writeGpr 26#5 v = { rb with x26 := v } := rfl
theorem eff_writeGpr_27 (rb : MachineRegs) (v : BitVec 64) : rb.writeGpr 27#5 v = { rb with x27 := v } := rfl
theorem eff_writeGpr_28 (rb : MachineRegs) (v : BitVec 64) : rb.writeGpr 28#5 v = { rb with x28 := v } := rfl
theorem eff_writeGpr_29 (rb : MachineRegs) (v : BitVec 64) : rb.writeGpr 29#5 v = { rb with x29 := v } := rfl
theorem eff_writeGpr_30 (rb : MachineRegs) (v : BitVec 64) : rb.writeGpr 30#5 v = { rb with x30 := v } := rfl
theorem eff_writeGpr_31 (rb : MachineRegs) (v : BitVec 64) : rb.writeGpr 31#5 v = rb := rfl

/-- Normalize `evalPureInstr?`, `evalMemReadAddr?`, `evalMemReadFinish?`, `evalMemReadEff?`,
    `evalMemWrite?`, and `evalMemWriteEff?` goals cleanly without unfolding `SepProp`. -/
macro "eff_eval" : tactic =>
  `(tactic| (
    dsimp only [evalPureInstr?, evalAdrPure, evalAddSubImmPure, evalLogicalImmPure,
      evalMoveWidePure, evalLogicalShiftPure, evalAddSubShiftPure, evalAddSubExtPure,
      evalCondSelectPure, evalDataProc1Pure, evalDataProc2Pure, evalDataProc3Pure,
      evalCrc32Pure, evalSimdPmullPure?, evalAesPure?, evalCryptoSha2RegPure?,
      evalCryptoSha3RegPure?, evalCryptoSha512Reg2Pure?, evalCryptoSha512Reg3Pure?,
      evalCryptoSha3FourRegPure?, evalCryptoXarPure?,
      evalAddSubNoCarry, evalLogicalPure, applyOptPState,
      evalMemReadAddr?, evalMemReadFinish?, evalMemReadEff?,
      evalMemWrite?, evalMemWriteEff?, evalAddrModePure, applyAddrWritebackPure,
      checkMemSPAligned, checkAddrSPAlignedPure, checkRegSPAlignedPure,
      encodeMemSizedPure, encodeSimdSizedPure, pairMemWidth,
      MachineRegs.readReg, MachineRegs.readReg32, MachineRegs.readReg64,
      MachineRegs.writeReg, MachineRegs.writeReg32, MachineRegs.writeReg64,
      MachineRegs.setPState, shiftVal]
    repeat rw [ite_eq_right (fun h => absurd h Bool.false_ne_true)]
    repeat rw [eff_shift64_lsl_zero]))

/-- Extended `eff_eval` that additionally unfolds `evalBitfieldPure`, `evalExtrPure`,
    `decodeMemSizedPure`, and `MemWidth.bytes`, and normalizes concrete `MachineRegs.readGpr` /
    `writeGpr` register indices and 32-bit zero shifts (`eff_shift32_lsl_zero`). -/
macro "eff_eval_gpr" : tactic =>
  `(tactic| (
    dsimp only [evalPureInstr?, evalAdrPure, evalAddSubImmPure, evalLogicalImmPure,
      evalMoveWidePure, evalBitfieldPure, evalExtrPure,
      evalLogicalShiftPure, evalAddSubShiftPure, evalAddSubExtPure,
      evalCondSelectPure, evalDataProc1Pure, evalDataProc2Pure, evalDataProc3Pure,
      evalCrc32Pure, evalSimdPmullPure?, evalAesPure?, evalCryptoSha2RegPure?,
      evalCryptoSha3RegPure?, evalCryptoSha512Reg2Pure?, evalCryptoSha512Reg3Pure?,
      evalCryptoSha3FourRegPure?, evalCryptoXarPure?,
      evalAddSubNoCarry, evalLogicalPure, applyOptPState,
      evalMemReadAddr?, evalMemReadFinish?, evalMemReadEff?,
      evalMemWrite?, evalMemWriteEff?, evalAddrModePure, applyAddrWritebackPure,
      checkMemSPAligned, checkAddrSPAlignedPure, checkRegSPAlignedPure,
      decodeMemSizedPure, encodeMemSizedPure, encodeSimdSizedPure, pairMemWidth,
      MemWidth.bytes, MachineRegs.readReg, MachineRegs.readReg32, MachineRegs.readReg64,
      MachineRegs.writeReg, MachineRegs.writeReg32, MachineRegs.writeReg64,
      MachineRegs.setPState, shiftVal]
    repeat rw [ite_eq_right (fun h => absurd h Bool.false_ne_true)]
    try simp only [eff_readGpr_0, eff_readGpr_1, eff_readGpr_2, eff_readGpr_3, eff_readGpr_4,
      eff_readGpr_5, eff_readGpr_6, eff_readGpr_7, eff_readGpr_8, eff_readGpr_9, eff_readGpr_10,
      eff_readGpr_11, eff_readGpr_12, eff_readGpr_13, eff_readGpr_14, eff_readGpr_15,
      eff_readGpr_16, eff_readGpr_17, eff_readGpr_18, eff_readGpr_19, eff_readGpr_20,
      eff_readGpr_21, eff_readGpr_22, eff_readGpr_23, eff_readGpr_24, eff_readGpr_25,
      eff_readGpr_26, eff_readGpr_27, eff_readGpr_28, eff_readGpr_29, eff_readGpr_30,
      eff_readGpr_31,
      eff_writeGpr_0, eff_writeGpr_1, eff_writeGpr_2, eff_writeGpr_3, eff_writeGpr_4,
      eff_writeGpr_5, eff_writeGpr_6, eff_writeGpr_7, eff_writeGpr_8, eff_writeGpr_9,
      eff_writeGpr_10, eff_writeGpr_11, eff_writeGpr_12, eff_writeGpr_13, eff_writeGpr_14,
      eff_writeGpr_15, eff_writeGpr_16, eff_writeGpr_17, eff_writeGpr_18, eff_writeGpr_19,
      eff_writeGpr_20, eff_writeGpr_21, eff_writeGpr_22, eff_writeGpr_23, eff_writeGpr_24,
      eff_writeGpr_25, eff_writeGpr_26, eff_writeGpr_27, eff_writeGpr_28, eff_writeGpr_29,
      eff_writeGpr_30, eff_writeGpr_31,
      eff_shift64_lsl_zero, eff_shift32_lsl_zero]))

end AtomSep.Effects

end
