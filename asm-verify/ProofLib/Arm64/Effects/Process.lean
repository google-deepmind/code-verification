/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Effects.Hoare
public import ProofLib.Core.Effects.ProcessCore

/-!
# Whole-Binary Adequacy Bridges (`ProofLib.Effects.Process`)

- **Layer / Role**: Untrusted verification infrastructure (`ProofLib:Effects`, `Role::Proof`).
- **Purpose**: AArch64 specializations of `ProofLib.Effects.ProcessCore` bridging `ExecAtEff`
  proofs in each orthogonal channel mode directly to trusted whole-binary statements in
  `Arm64.Trusted.Process`:
  - `elf_adequacy_ct_unbounded`: single-run CT-trace `ProcessRunsTo` adequacy
  - `elf_adequacy_ct_memBound`: joint single-run CT-trace + `memAccessBytes` `ProcessRunsTo` adequacy
  - `elf_adequacy_memBound` / `elfRunsTo_memBound_of_exec{,_cpu}` /
    `elfRunsTo_memExact_of_exec{,_cpu}`: `ElfRunsTo` with `memAccessBytes tr ≤ B` or
    `memAccessBytes tr = B`
  - `elf_adequacy_sysc` / `elfSyscallEquiv_of_exec{,_cpu}`: `ElfSyscallEquiv`
-/

set_option autoImplicit false

public section

namespace AtomSep.Effects

open Arm64 Arm64.Process AtomSep

/-- Lift `fullStateWorldAt` from single-threaded `State` to unified `MtState` via `mainTid`. -/
noncomputable def fullStateWorldAtMt (g : VaGranularity) (ms0 : MtState) : SepProp :=
  match ms0.threads mainTid with
  | some ts => fullStateWorldAt g (ms0.toThreadSingle ts)
  | none => ⌜False⌝

@[simp] theorem fullStateWorldAtMt_ofSingle (g : VaGranularity) (s0 : State) :
    fullStateWorldAtMt g (MtState.ofSingle s0) = fullStateWorldAt g s0 := by
  cases s0 with | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ os => cases os; rfl

private theorem except_ite_err_ok {α : Type} {c : Bool} {msg : String} {k : Except String α} {x : α}
    (h : (if c = true then Except.error msg else k) = Except.ok x) :
    c = false ∧ k = Except.ok x := by
  cases c with
  | true => simp at h
  | false => exact ⟨rfl, h⟩

private theorem except_bind_ok {α β : Type} {m : Except String α} {f : α → Except String β} {y : β}
    (h : (m >>= f) = Except.ok y) :
    ∃ x, m = Except.ok x ∧ f x = Except.ok y := by
  cases m with
  | error e => simp [Bind.bind, Except.bind] at h
  | ok x => exact ⟨x, rfl, h⟩

private theorem loadState_with_cpu {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    (hload : img.loadState inputs = .ok s0) (cpu : CpuProfile) :
    let s0' : State := { s0 with cpu := cpu, sve := SveState.ofVlLen cpu.sveVl.toVlLen }
    img.loadState inputs cpu = .ok s0' ∧
    fullStateWorld s0' = fullStateWorld s0 := by
  unfold ElfImage.loadState at hload ⊢
  dsimp only at hload ⊢
  obtain ⟨hnwf, hload⟩ := except_ite_err_ok hload
  obtain ⟨hndir, hload⟩ := except_ite_err_ok hload
  obtain ⟨hnfil, hload⟩ := except_ite_err_ok hload
  obtain ⟨⟨sp, stackRegion⟩, hbld, hok⟩ := except_bind_ok hload
  obtain ⟨hras, hok⟩ := except_ite_err_ok hok
  obtain ⟨hrdata, hok⟩ := except_ite_err_ok hok
  injection hok with hs0
  subst hs0
  simp only [hnwf, hndir, hnfil, Bool.false_eq_true, ↓reduceIte, hbld, Bind.bind, Except.bind,
    hras, hrdata]
  refine ⟨rfl, ?_⟩
  rw [fullStateWorld_eq, fullStateWorld_eq, stateBaseWorld_eq, stateBaseWorld_eq]; rfl

private theorem loadStateFor_map_ofSingle {img : ElfImage} {inputs : ProcessInputs}
    {cpu : CpuProfile} {s0 : State}
    (hload : img.loadState inputs cpu = .ok s0) :
    (arm64MachineFor cpu).loadState img inputs = .ok (MtState.ofSingle s0) := by
  show (img.loadState inputs cpu).map MtState.ofSingle = .ok (MtState.ofSingle s0)
  rw [hload]; rfl

private theorem loadStateFor_of_map_ofSingle {img : ElfImage} {inputs : ProcessInputs}
    {cpu : CpuProfile} {ms0 : MtState}
    (hload : (arm64MachineFor cpu).loadState img inputs = .ok ms0) :
    ∃ s0, img.loadState inputs cpu = .ok s0 ∧ ms0 = MtState.ofSingle s0 := by
  change (img.loadState inputs cpu).map MtState.ofSingle = .ok ms0 at hload
  cases hls : img.loadState inputs cpu with
  | error e => rw [hls] at hload; cases hload
  | ok s0 => rw [hls] at hload; injection hload with hms0; exact ⟨s0, rfl, hms0.symm⟩

/-- AArch64 `EffProcessArch` instance parameterized by fixed CPU hardware profile `cpu`. -/
@[expose, reducible] noncomputable def arm64EffProcessArchFor (cpu : CpuProfile) :
    EffProcessArch (arm64MachineFor cpu) SepProp where
  toEffHoareArch := arm64EffHoareArch
  VaGranularity := VaGranularity
  defaultGranularity := .gib64
  vaLimit := USER_VA_LIMIT
  fullStateWorldAt := fullStateWorldAtMt
  fullStateWorld := fullStateWorldAtMt .gib64
  fullStateWorldAt_default := fun _ => rfl
  loadState_adequacy_eff_budget_at := fun g B {_ _ _ _ _ _} htop hrlim hload hexec => by
    obtain ⟨s0, hls, rfl⟩ := loadStateFor_of_map_ofSingle hload
    rw [fullStateWorldAtMt_ofSingle] at hexec
    exact elf_loadState_adequacy_eff_budget_at g B htop hrlim hls hexec
  loadState_adequacy_eff_unbounded_at := fun g {_ _ _ _ _ _} htop hrlim hload hexec => by
    obtain ⟨s0, hls, rfl⟩ := loadStateFor_of_map_ofSingle hload
    rw [fullStateWorldAtMt_ofSingle] at hexec
    exact elf_loadState_adequacy_eff_unbounded_at g htop hrlim hls hexec

/-- Canonical AArch64 `EffProcessArch` instance over baseline `arm64Machine` (`MtState`) and
    `AtomSep.SepProp`. -/
@[expose, reducible] noncomputable def arm64EffProcessArch : EffProcessArch arm64Machine SepProp :=
  arm64EffProcessArchFor .baseline

/-! ## 1. Mode-Specialized Adequacy Wrappers -/

/-- Adequacy specialized for CT + finite memory-access budget `B`: automatically discards
    `effectsOwn []` and `syscallTraceOwn []` into persistent `ctModeCtx`. -/
theorem elf_adequacy_ct_memBound_at (g : VaGranularity) (B : Nat) {img : ElfImage}
    {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : State}
    {onExit : ProcessOutcome → Prop} {oom : MtState → Prop}
    {tracePost : ProcessOutcome → List Effect → Prop}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hrlim : inputs.init.rlimits = {})
    (hload : img.loadState inputs cpu = .ok s0)
    (hexec :
      (fullStateWorldAt g s0 ∗
        (ctModeCtx ∗ ctTraceOwn [] ∗ ditOwn .full false ∗ memBoundCap B ∗ memCredits B)) ⊢
      ExecAtEff (fun out tr => onExit out ∧ tracePost out tr) img.entry) :
    ProcessRunsTo Program.pureMem (MtState.ofSingle s0) onExit oom tracePost :=
  elf_adequacy_ct_memBound_atG (arm64EffProcessArchFor cpu) g B htop hrlim
    (loadStateFor_map_ofSingle hload)
    (by change (fullStateWorldAtMt g (MtState.ofSingle s0) ∗ _) ⊢ _; rw [fullStateWorldAtMt_ofSingle]; exact hexec)

/-- Adequacy specialized for CT + finite memory-access budget `B` (default `.gib64`). -/
theorem elf_adequacy_ct_memBound (B : Nat) {img : ElfImage}
    {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : State}
    {onExit : ProcessOutcome → Prop} {oom : MtState → Prop}
    {tracePost : ProcessOutcome → List Effect → Prop}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hrlim : inputs.init.rlimits = {})
    (hload : img.loadState inputs cpu = .ok s0)
    (hexec :
      (fullStateWorld s0 ∗
        (ctModeCtx ∗ ctTraceOwn [] ∗ ditOwn .full false ∗ memBoundCap B ∗ memCredits B)) ⊢
      ExecAtEff (fun out tr => onExit out ∧ tracePost out tr) img.entry) :
    ProcessRunsTo Program.pureMem (MtState.ofSingle s0) onExit oom tracePost :=
  elf_adequacy_ct_memBoundG (arm64EffProcessArchFor cpu) B htop hrlim
    (loadStateFor_map_ofSingle hload)
    (by change (fullStateWorldAtMt .gib64 (MtState.ofSingle s0) ∗ _) ⊢ _; rw [fullStateWorldAtMt_ofSingle, fullStateWorldAt_gib64]; exact hexec)

/-- Adequacy specialized for CT + finite memory-access budget `B` at VA slot granularity `g`,
    additionally minting persistent `cpuProfileOwn s0.cpu`. -/
theorem elf_adequacy_ct_memBound_at_cpu (g : VaGranularity) (B : Nat) {img : ElfImage}
    {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : State}
    {onExit : ProcessOutcome → Prop} {oom : MtState → Prop}
    {tracePost : ProcessOutcome → List Effect → Prop}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hrlim : inputs.init.rlimits = {})
    (hload : img.loadState inputs cpu = .ok s0)
    (hexec :
      ((fullStateWorldAt g s0 ∗ cpuProfileOwn s0.cpu) ∗
        (ctModeCtx ∗ ctTraceOwn [] ∗ ditOwn .full false ∗ memBoundCap B ∗ memCredits B)) ⊢
      ExecAtEff (fun out tr => onExit out ∧ tracePost out tr) img.entry) :
    ProcessRunsTo Program.pureMem (MtState.ofSingle s0) onExit oom tracePost :=
  elf_loadState_adequacy_eff_budget_at_cpu g B htop hrlim hload <|
    ExecAtEff.bupd_left
      ((sepConj_mono_right _ enter_ctModeCtx).trans (bupd_frame_l _ _))
      hexec

/-- Adequacy specialized for CT + finite memory-access budget `B` (default `.gib64`),
    additionally minting persistent `cpuProfileOwn s0.cpu`. -/
theorem elf_adequacy_ct_memBound_cpu (B : Nat) {img : ElfImage}
    {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : State}
    {onExit : ProcessOutcome → Prop} {oom : MtState → Prop}
    {tracePost : ProcessOutcome → List Effect → Prop}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hrlim : inputs.init.rlimits = {})
    (hload : img.loadState inputs cpu = .ok s0)
    (hexec :
      ((fullStateWorld s0 ∗ cpuProfileOwn s0.cpu) ∗
        (ctModeCtx ∗ ctTraceOwn [] ∗ ditOwn .full false ∗ memBoundCap B ∗ memCredits B)) ⊢
      ExecAtEff (fun out tr => onExit out ∧ tracePost out tr) img.entry) :
    ProcessRunsTo Program.pureMem (MtState.ofSingle s0) onExit oom tracePost :=
  elf_adequacy_ct_memBound_at_cpu .gib64 B htop hrlim hload (by rwa [fullStateWorldAt_gib64])

/-- Adequacy specialized for CT-only proofs (unbounded memory credits). -/
theorem elf_adequacy_ct_unbounded_at (g : VaGranularity) {img : ElfImage}
    {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : State}
    {onExit : ProcessOutcome → Prop} {oom : MtState → Prop}
    {tracePost : ProcessOutcome → List Effect → Prop}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hrlim : inputs.init.rlimits = {})
    (hload : img.loadState inputs cpu = .ok s0)
    (hexec :
      (fullStateWorldAt g s0 ∗ (ctUnboundedCtx ∗ ctTraceOwn [] ∗ ditOwn .full false)) ⊢
      ExecAtEff (fun out tr => onExit out ∧ tracePost out tr) img.entry) :
    ProcessRunsTo Program.pureMem (MtState.ofSingle s0) onExit oom tracePost :=
  elf_adequacy_ct_unbounded_atG (arm64EffProcessArchFor cpu) g htop hrlim
    (loadStateFor_map_ofSingle hload)
    (by change (fullStateWorldAtMt g (MtState.ofSingle s0) ∗ _) ⊢ _; rw [fullStateWorldAtMt_ofSingle]; exact hexec)

/-- Adequacy specialized for CT-only proofs (default `.gib64`). -/
theorem elf_adequacy_ct_unbounded {img : ElfImage}
    {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : State}
    {onExit : ProcessOutcome → Prop} {oom : MtState → Prop}
    {tracePost : ProcessOutcome → List Effect → Prop}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hrlim : inputs.init.rlimits = {})
    (hload : img.loadState inputs cpu = .ok s0)
    (hexec :
      (fullStateWorld s0 ∗ (ctUnboundedCtx ∗ ctTraceOwn [] ∗ ditOwn .full false)) ⊢
      ExecAtEff (fun out tr => onExit out ∧ tracePost out tr) img.entry) :
    ProcessRunsTo Program.pureMem (MtState.ofSingle s0) onExit oom tracePost :=
  elf_adequacy_ct_unboundedG (arm64EffProcessArchFor cpu) htop hrlim
    (loadStateFor_map_ofSingle hload)
    (by change (fullStateWorldAtMt .gib64 (MtState.ofSingle s0) ∗ _) ⊢ _; rw [fullStateWorldAtMt_ofSingle, fullStateWorldAt_gib64]; exact hexec)

/-- Adequacy specialized for memory-access-bound-only proofs (zero `ditOwn`, zero CT/raw/syscall
    churn). -/
theorem elf_adequacy_memBound_at (g : VaGranularity) (B : Nat) {img : ElfImage}
    {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : State}
    {onExit : ProcessOutcome → Prop} {oom : MtState → Prop}
    {tracePost : ProcessOutcome → List Effect → Prop}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hrlim : inputs.init.rlimits = {})
    (hload : img.loadState inputs cpu = .ok s0)
    (hexec :
      (fullStateWorldAt g s0 ∗ (memOnlyCtx ∗ memBoundCap B ∗ memCredits B)) ⊢
      ExecAtEff (fun out tr => onExit out ∧ tracePost out tr) img.entry) :
    ProcessRunsTo Program.pureMem (MtState.ofSingle s0) onExit oom tracePost :=
  elf_adequacy_memBound_atG (arm64EffProcessArchFor cpu) g B htop hrlim
    (loadStateFor_map_ofSingle hload)
    (by change (fullStateWorldAtMt g (MtState.ofSingle s0) ∗ _) ⊢ _; rw [fullStateWorldAtMt_ofSingle]; exact hexec)

/-- Adequacy specialized for memory-access-bound-only proofs (default `.gib64`). -/
theorem elf_adequacy_memBound (B : Nat) {img : ElfImage}
    {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : State}
    {onExit : ProcessOutcome → Prop} {oom : MtState → Prop}
    {tracePost : ProcessOutcome → List Effect → Prop}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hrlim : inputs.init.rlimits = {})
    (hload : img.loadState inputs cpu = .ok s0)
    (hexec :
      (fullStateWorld s0 ∗ (memOnlyCtx ∗ memBoundCap B ∗ memCredits B)) ⊢
      ExecAtEff (fun out tr => onExit out ∧ tracePost out tr) img.entry) :
    ProcessRunsTo Program.pureMem (MtState.ofSingle s0) onExit oom tracePost :=
  elf_adequacy_memBoundG (arm64EffProcessArchFor cpu) B htop hrlim
    (loadStateFor_map_ofSingle hload)
    (by change (fullStateWorldAtMt .gib64 (MtState.ofSingle s0) ∗ _) ⊢ _; rw [fullStateWorldAtMt_ofSingle, fullStateWorldAt_gib64]; exact hexec)

/-- Adequacy specialized for syscall-equivalence proofs (zero `ditOwn`, raw/CT discarded,
    memory credits unbounded). -/
theorem elf_adequacy_sysc_at (g : VaGranularity) {img : ElfImage}
    {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : State}
    {onExit : ProcessOutcome → Prop} {oom : MtState → Prop}
    {tracePost : ProcessOutcome → List Effect → Prop}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hrlim : inputs.init.rlimits = {})
    (hload : img.loadState inputs cpu = .ok s0)
    (hexec :
      (fullStateWorldAt g s0 ∗ (syscOnlyCtx ∗ syscallTraceOwn [])) ⊢
      ExecAtEff (fun out tr => onExit out ∧ tracePost out tr) img.entry) :
    ProcessRunsTo Program.pureMem (MtState.ofSingle s0) onExit oom tracePost :=
  elf_adequacy_sysc_atG (arm64EffProcessArchFor cpu) g htop hrlim
    (loadStateFor_map_ofSingle hload)
    (by change (fullStateWorldAtMt g (MtState.ofSingle s0) ∗ _) ⊢ _; rw [fullStateWorldAtMt_ofSingle]; exact hexec)

/-- Adequacy specialized for syscall-equivalence proofs (default `.gib64`). -/
theorem elf_adequacy_sysc {img : ElfImage}
    {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : State}
    {onExit : ProcessOutcome → Prop} {oom : MtState → Prop}
    {tracePost : ProcessOutcome → List Effect → Prop}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hrlim : inputs.init.rlimits = {})
    (hload : img.loadState inputs cpu = .ok s0)
    (hexec :
      (fullStateWorld s0 ∗ (syscOnlyCtx ∗ syscallTraceOwn [])) ⊢
      ExecAtEff (fun out tr => onExit out ∧ tracePost out tr) img.entry) :
    ProcessRunsTo Program.pureMem (MtState.ofSingle s0) onExit oom tracePost :=
  elf_adequacy_syscG (arm64EffProcessArchFor cpu) htop hrlim
    (loadStateFor_map_ofSingle hload)
    (by change (fullStateWorldAtMt .gib64 (MtState.ofSingle s0) ∗ _) ⊢ _; rw [fullStateWorldAtMt_ofSingle, fullStateWorldAt_gib64]; exact hexec)

/-! ## 2. Direct Whole-Binary Statement Bridges (`ElfRunsTo`, `ElfSyscallEquiv`) -/

/-- Direct bridge from a memory-bound `ExecAtEff` proof to `ElfRunsTo` with
    `memAccessBytes tr ≤ B inputs`, exposing `cpuPre cpu`, `cpu.AuxvConsistent inputs.init.auxv`,
    and `img.loadState inputs cpu = .ok s0`. -/
theorem elfRunsTo_memBound_of_exec_cpu
    (cpuPre : CpuProfile → Prop)
    {elfBytes : List (BitVec 8)} {valid : ProcessInputs → Prop}
    {post : ProcessInputs → ProcessOutcome → Prop}
    {B : ProcessInputs → Nat} {img : ElfImage}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (htop : ∀ inputs, valid inputs → inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hrlim : ∀ inputs, valid inputs → inputs.init.rlimits = {})
    (hload_ex : ∀ cpu inputs, cpuPre cpu → valid inputs → cpu.AuxvConsistent inputs.init.auxv →
      ∃ s0, img.loadState inputs cpu = .ok s0)
    (hexec : ∀ cpu inputs s0, cpuPre cpu → valid inputs → cpu.AuxvConsistent inputs.init.auxv →
      img.loadState inputs cpu = .ok s0 →
      (fullStateWorld s0 ∗ (memOnlyCtx ∗ memBoundCap (B inputs) ∗ memCredits (B inputs))) ⊢
        ExecAtEff (fun out tr => post inputs out ∧ memAccessBytes tr ≤ B inputs) img.entry) :
    ElfRunsTo elfBytes valid post (fun _ _ => False) Program.pureMem
      (fun inputs _ tr => memAccessBytes tr ≤ B inputs) (cpuPre := cpuPre) := by
  refine ⟨img, hparse, fun cpu hcpu inputs hv hauxv => ?_⟩
  obtain ⟨s0, hs0⟩ := hload_ex cpu inputs hcpu hv hauxv
  exact ⟨s0, hs0, elf_adequacy_memBound (B inputs) (htop inputs hv) (hrlim inputs hv) hs0
    (hexec cpu inputs s0 hcpu hv hauxv hs0)⟩

/-- Direct bridge from a memory-bound `ExecAtEff` proof to `ElfRunsTo` with
    `memAccessBytes tr ≤ B inputs`. -/
theorem elfRunsTo_memBound_of_exec
    {elfBytes : List (BitVec 8)} {valid : ProcessInputs → Prop}
    {post : ProcessInputs → ProcessOutcome → Prop}
    {B : ProcessInputs → Nat} {img : ElfImage}
    {cpuPre : CpuProfile → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (htop : ∀ inputs, valid inputs → inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hrlim : ∀ inputs, valid inputs → inputs.init.rlimits = {})
    (hload_ex : ∀ inputs, valid inputs → ∃ s0, img.loadState inputs = .ok s0)
    (hexec : ∀ inputs s0, valid inputs → img.loadState inputs = .ok s0 →
      (fullStateWorld s0 ∗ (memOnlyCtx ∗ memBoundCap (B inputs) ∗ memCredits (B inputs))) ⊢
        ExecAtEff (fun out tr => post inputs out ∧ memAccessBytes tr ≤ B inputs) img.entry) :
    ElfRunsTo elfBytes valid post (fun _ _ => False) Program.pureMem
      (fun inputs _ tr => memAccessBytes tr ≤ B inputs) (cpuPre := cpuPre) := by
  refine ⟨img, hparse, fun cpu _ inputs hv _ => ?_⟩
  obtain ⟨s0_base, hs0_base⟩ := hload_ex inputs hv
  obtain ⟨hs0, hw_eq⟩ := loadState_with_cpu hs0_base cpu
  refine ⟨_, hs0, elf_adequacy_memBound (B inputs) (htop inputs hv) (hrlim inputs hv) hs0 ?_⟩
  rw [hw_eq]
  exact hexec inputs s0_base hv hs0_base

/-- Direct bridge from an exact memory-access `ExecAtEff` proof to `ElfRunsTo` with
    `memAccessBytes tr = B inputs`, exposing `cpuPre cpu`, `cpu.AuxvConsistent inputs.init.auxv`,
    and `img.loadState inputs cpu = .ok s0`. -/
theorem elfRunsTo_memExact_of_exec_cpu
    (cpuPre : CpuProfile → Prop)
    {elfBytes : List (BitVec 8)} {valid : ProcessInputs → Prop}
    {post : ProcessInputs → ProcessOutcome → Prop}
    {B : ProcessInputs → Nat} {img : ElfImage}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (htop : ∀ inputs, valid inputs → inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hrlim : ∀ inputs, valid inputs → inputs.init.rlimits = {})
    (hload_ex : ∀ cpu inputs, cpuPre cpu → valid inputs → cpu.AuxvConsistent inputs.init.auxv →
      ∃ s0, img.loadState inputs cpu = .ok s0)
    (hexec : ∀ cpu inputs s0, cpuPre cpu → valid inputs → cpu.AuxvConsistent inputs.init.auxv →
      img.loadState inputs cpu = .ok s0 →
      (fullStateWorld s0 ∗ (memOnlyCtx ∗ memBoundCap (B inputs) ∗ memCredits (B inputs))) ⊢
        ExecAtEff (fun out tr => post inputs out ∧ memAccessBytes tr = B inputs) img.entry) :
    ElfRunsTo elfBytes valid post (fun _ _ => False) Program.pureMem
      (fun inputs _ tr => memAccessBytes tr = B inputs) (cpuPre := cpuPre) := by
  refine ⟨img, hparse, fun cpu hcpu inputs hv hauxv => ?_⟩
  obtain ⟨s0, hs0⟩ := hload_ex cpu inputs hcpu hv hauxv
  exact ⟨s0, hs0, elf_adequacy_memBound (B inputs) (htop inputs hv) (hrlim inputs hv) hs0
    (hexec cpu inputs s0 hcpu hv hauxv hs0)⟩

/-- Direct bridge from an exact memory-access `ExecAtEff` proof to `ElfRunsTo` with
    `memAccessBytes tr = B inputs`. -/
theorem elfRunsTo_memExact_of_exec
    {elfBytes : List (BitVec 8)} {valid : ProcessInputs → Prop}
    {post : ProcessInputs → ProcessOutcome → Prop}
    {B : ProcessInputs → Nat} {img : ElfImage}
    {cpuPre : CpuProfile → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (htop : ∀ inputs, valid inputs → inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hrlim : ∀ inputs, valid inputs → inputs.init.rlimits = {})
    (hload_ex : ∀ inputs, valid inputs → ∃ s0, img.loadState inputs = .ok s0)
    (hexec : ∀ inputs s0, valid inputs → img.loadState inputs = .ok s0 →
      (fullStateWorld s0 ∗ (memOnlyCtx ∗ memBoundCap (B inputs) ∗ memCredits (B inputs))) ⊢
        ExecAtEff (fun out tr => post inputs out ∧ memAccessBytes tr = B inputs) img.entry) :
    ElfRunsTo elfBytes valid post (fun _ _ => False) Program.pureMem
      (fun inputs _ tr => memAccessBytes tr = B inputs) (cpuPre := cpuPre) := by
  refine ⟨img, hparse, fun cpu _ inputs hv _ => ?_⟩
  obtain ⟨s0_base, hs0_base⟩ := hload_ex inputs hv
  obtain ⟨hs0, hw_eq⟩ := loadState_with_cpu hs0_base cpu
  refine ⟨_, hs0, elf_adequacy_memBound (B inputs) (htop inputs hv) (hrlim inputs hv) hs0 ?_⟩
  rw [hw_eq]
  exact hexec inputs s0_base hv hs0_base

/-- Direct bridge from two `syscOnlyCtx` `ExecAtEff` proofs to `ElfSyscallEquiv`, exposing
    `cpuPre cpu`, `cpu.AuxvConsistent inputs.init.auxv`, and
    `img.loadState inputs cpu = .ok s0`. -/
theorem elfSyscallEquiv_of_exec_cpu
    (cpuPre : CpuProfile → Prop)
    {elf₁ elf₂ : List (BitVec 8)} {valid : ProcessInputs → Prop}
    {img₁ img₂ : ElfImage}
    {outPost : ProcessInputs → ProcessOutcome → Prop}
    {syscOf : ProcessInputs → List SyscallEvent}
    (hparse₁ : ElfImage.parse elf₁ = .ok img₁)
    (hparse₂ : ElfImage.parse elf₂ = .ok img₂)
    (htop : ∀ inputs, valid inputs → inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hrlim : ∀ inputs, valid inputs → inputs.init.rlimits = {})
    (hload₁ : ∀ cpu inputs, cpuPre cpu → valid inputs → cpu.AuxvConsistent inputs.init.auxv →
      ∃ s0, img₁.loadState inputs cpu = .ok s0)
    (hload₂ : ∀ cpu inputs, cpuPre cpu → valid inputs → cpu.AuxvConsistent inputs.init.auxv →
      ∃ s0, img₂.loadState inputs cpu = .ok s0)
    (hexec₁ : ∀ cpu inputs s0, cpuPre cpu → valid inputs → cpu.AuxvConsistent inputs.init.auxv →
      img₁.loadState inputs cpu = .ok s0 →
      (fullStateWorld s0 ∗ (syscOnlyCtx ∗ syscallTraceOwn [])) ⊢
        ExecAtEff (fun out tr => outPost inputs out ∧ syscallTrace tr = syscOf inputs) img₁.entry)
    (hexec₂ : ∀ cpu inputs s0, cpuPre cpu → valid inputs → cpu.AuxvConsistent inputs.init.auxv →
      img₂.loadState inputs cpu = .ok s0 →
      (fullStateWorld s0 ∗ (syscOnlyCtx ∗ syscallTraceOwn [])) ⊢
        ExecAtEff (fun out tr => outPost inputs out ∧ syscallTrace tr = syscOf inputs) img₂.entry)
    (hobs_eq : ∀ inputs out₁ out₂, valid inputs → outPost inputs out₁ → outPost inputs out₂ →
      out₁.exitCode = out₂.exitCode ∧
      out₁.signal = out₂.signal ∧
      out₁.stdout = out₂.stdout ∧
      out₁.stderr = out₂.stderr ∧
      out₁.fs.entries = out₂.fs.entries) :
    ElfSyscallEquiv elf₁ elf₂ valid (cpuPre := cpuPre) := by
  refine ⟨img₁, img₂, hparse₁, hparse₂, fun cpu hcpu inputs hv hauxv => ?_⟩
  obtain ⟨s0₁, hs0₁⟩ := hload₁ cpu inputs hcpu hv hauxv
  obtain ⟨s0₂, hs0₂⟩ := hload₂ cpu inputs hcpu hv hauxv
  have hrun₁ : ProcessRunsTo Program.pureMem (MtState.ofSingle s0₁) (outPost inputs)
      (fun _ => False) (fun _ tr => syscallTrace tr = syscOf inputs) :=
    elf_adequacy_sysc (htop inputs hv) (hrlim inputs hv) hs0₁
      (hexec₁ cpu inputs s0₁ hcpu hv hauxv hs0₁)
  have hrun₂ : ProcessRunsTo Program.pureMem (MtState.ofSingle s0₂) (outPost inputs)
      (fun _ => False) (fun _ tr => syscallTrace tr = syscOf inputs) :=
    elf_adequacy_sysc (htop inputs hv) (hrlim inputs hv) hs0₂
      (hexec₂ cpu inputs s0₂ hcpu hv hauxv hs0₂)
  refine ⟨s0₁, s0₂, hs0₁, hs0₂,
    processRunsTo_mono_for hrun₁ (fun _ _ => trivial) (fun _ h => h) (fun _ _ _ _ => trivial),
    processRunsTo_mono_for hrun₂ (fun _ _ => trivial) (fun _ h => h) (fun _ _ _ _ => trivial),
    fun out₁ tr₁ out₂ tr₂ hex₁ hex₂ => ?_⟩
  obtain ⟨hp₁, hsysc₁⟩ := processRunsTo_exitsWithTrace_spec_for hrun₁ hex₁
  obtain ⟨hp₂, hsysc₂⟩ := processRunsTo_exitsWithTrace_spec_for hrun₂ hex₂
  exact ⟨hsysc₁.trans hsysc₂.symm, hobs_eq inputs out₁ out₂ hv hp₁ hp₂⟩

/-- Direct bridge from two `syscOnlyCtx` `ExecAtEff` proofs to `ElfSyscallEquiv`. -/
theorem elfSyscallEquiv_of_exec
    {elf₁ elf₂ : List (BitVec 8)} {valid : ProcessInputs → Prop}
    {img₁ img₂ : ElfImage}
    {outPost : ProcessInputs → ProcessOutcome → Prop}
    {syscOf : ProcessInputs → List SyscallEvent}
    {cpuPre : CpuProfile → Prop}
    (hparse₁ : ElfImage.parse elf₁ = .ok img₁)
    (hparse₂ : ElfImage.parse elf₂ = .ok img₂)
    (htop : ∀ inputs, valid inputs → inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hrlim : ∀ inputs, valid inputs → inputs.init.rlimits = {})
    (hload₁ : ∀ inputs, valid inputs → ∃ s0, img₁.loadState inputs = .ok s0)
    (hload₂ : ∀ inputs, valid inputs → ∃ s0, img₂.loadState inputs = .ok s0)
    (hexec₁ : ∀ inputs s0, valid inputs → img₁.loadState inputs = .ok s0 →
      (fullStateWorld s0 ∗ (syscOnlyCtx ∗ syscallTraceOwn [])) ⊢
        ExecAtEff (fun out tr => outPost inputs out ∧ syscallTrace tr = syscOf inputs) img₁.entry)
    (hexec₂ : ∀ inputs s0, valid inputs → img₂.loadState inputs = .ok s0 →
      (fullStateWorld s0 ∗ (syscOnlyCtx ∗ syscallTraceOwn [])) ⊢
        ExecAtEff (fun out tr => outPost inputs out ∧ syscallTrace tr = syscOf inputs) img₂.entry)
    (hobs_eq : ∀ inputs out₁ out₂, valid inputs → outPost inputs out₁ → outPost inputs out₂ →
      out₁.exitCode = out₂.exitCode ∧
      out₁.signal = out₂.signal ∧
      out₁.stdout = out₂.stdout ∧
      out₁.stderr = out₂.stderr ∧
      out₁.fs.entries = out₂.fs.entries) :
    ElfSyscallEquiv elf₁ elf₂ valid (cpuPre := cpuPre) :=
  elfSyscallEquiv_of_exec_cpu cpuPre hparse₁ hparse₂ htop hrlim
    (fun cpu inputs _ hv _ =>
      let ⟨s0_base, hs0_base⟩ := hload₁ inputs hv
      ⟨_, (loadState_with_cpu hs0_base cpu).1⟩)
    (fun cpu inputs _ hv _ =>
      let ⟨s0_base, hs0_base⟩ := hload₂ inputs hv
      ⟨_, (loadState_with_cpu hs0_base cpu).1⟩)
    (fun cpu inputs s0 _ hv _ hs0 => by
      obtain ⟨s0_base, hs0_base⟩ := hload₁ inputs hv
      obtain ⟨hs0', hw_eq⟩ := loadState_with_cpu hs0_base cpu
      rw [hs0'] at hs0; injection hs0 with hEq; subst hEq
      rw [hw_eq]
      exact hexec₁ inputs s0_base hv hs0_base)
    (fun cpu inputs s0 _ hv _ hs0 => by
      obtain ⟨s0_base, hs0_base⟩ := hload₂ inputs hv
      obtain ⟨hs0', hw_eq⟩ := loadState_with_cpu hs0_base cpu
      rw [hs0'] at hs0; injection hs0 with hEq; subst hEq
      rw [hw_eq]
      exact hexec₂ inputs s0_base hv hs0_base)
    hobs_eq

end AtomSep.Effects

end
