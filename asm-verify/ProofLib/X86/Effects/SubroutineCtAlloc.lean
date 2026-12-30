/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import SpecsX86.Ct
public import ProofLib.X86.Effects.SubroutineCt
public import ProofLib.X86.Core.Decode
import ProofLib.Core.LinuxMemHelpers
import ProofLib.X86.Core.ModelSyscalls

/-!
# Oracle-Coupled x86-64 `EnvModel.linuxAlloc` & `EnvModel.linuxAllocRand` Constant-Time Bridge (`ProofLib.X86.Effects.SubroutineCtAlloc`)

- **Layer / Role**: Opt-in untrusted verification infrastructure (`ProofLib:X86`, `Role::Proof`).
- **Purpose**: Bridges `ProofLib.X86.Logic.Core` (`X86.ReachesEff`, `X86.ReachesEffHistInv`) and
  oracle-coupled Linux x86-64 VM syscalls (`SYS_mmap` `9`, moving `SYS_mremap` `25`, `SYS_munmap`
  `11`, and strictly demonic `SYS_getrandom` `318`) directly into `SpecsX86.Ct`
  (`subroutine_ct_with`, `ComputesCT`, `ComputesCTDeclass`, `FnEncoding.TotalOnSecrets`, and
  `HasTraceDivergence` refutations) under `SpecsX86.LeakageModel.classicCt` and
  `SpecsX86.EnvModel.linuxAlloc` (`Program.alloc`) / `SpecsX86.EnvModel.linuxAllocRand`
  (`Program.allocRand`), with exclusive caller return-slot framing `(cenv.rsp ↦₆₄ cenv.retAddr)`:
  1. **Public VM metadata & query determinism (`AllocVmPub`)**: tracks the 7 public fields read by
     `SpecsX86.AllocQuery.ofState`, proves every non-`SYSCALL` instruction preserves `AllocVmPub`,
     `KeepsFrozen`, `fsBase`, and `gsBase`, and projects `AllocQuery.ofState tr s` purely from
     `AllocVmPub` and the accumulated CT history `ct`.
  2. **Public allocator oracle resolution & `RCX`/`R11` havoc**: resolves valid `AllocOracle`
     outcomes for non-fixed anonymous `SYS_mmap` (`PROT_RW` / `PROT_NONE`) and moving `SYS_mremap`
     (`MREMAP_MAYMOVE`, both move-success and `-ENOMEM` / `EFAULT_RET` refusals), plus
     deterministic `SYS_munmap` under `EnvModel.linuxAlloc` and strictly demonic `SYS_getrandom`
     under `EnvModel.linuxAllocRand`, matching `X86.evalSvcRel`'s nondeterministic `RCX`/`R11`
     clobbering (`X86.Reaches.afterSyscallRegs`).
  3. **Explicit VM-metadata-coupled framing invariant (`AllocVmFrameInv`) & `GroundHeap` range
     framing**: couples `AllocVmPub`, `ctTrace? tr = some ct` (under `X86.stepEffects`),
     `KeepsFrozen`, `UserVaMapped`, `SigStateInv`, `fsBase`, `gsBase`, and disjoint caller frame
     `h_fr`.
  4. **Composable `AllocCtExec` / `AllocCtExecRand` & direct `ReachesEffHistInv` adequacy**: lifts
     `X86.ReachesEff` blocks (`Program.pureMem` or `Program.noSyscalls`), direct
     `X86.ReachesEffHistInv` proofs, and allocator/random syscalls into
     `SpecsX86.ModelStepReaches .classicCt .linuxAlloc` / `.linuxAllocRand`,
     `SpecsX86.subroutine_ct_with`, `SpecsX86.ComputesCT`, and `SpecsX86.ComputesCTDeclass`.
  5. **Non-vacuity & negative-witness refutation**: `totalOnSecrets_linuxAlloc_of_patchRw` and
     unconditional refutation of `subroutine_ct_with` / `ComputesCT` from `HasTraceDivergence`
     under `EnvModel.linuxAlloc` and `EnvModel.linuxAllocRand`.
-/

set_option autoImplicit false

namespace X86.Effects

open AsmCore X86 X86.Process SpecsX86
open scoped SpecsX86

public section

/-! ## 1. Public VM Metadata (`AllocVmPub`), `AllocOracle.shift`, & Preservation -/

/-- The 7 public virtual-memory metadata fields read by `SpecsX86.AllocQuery.ofState` across
    compared runs of allocating Linux x86-64 subroutines (never byte contents or `isLazyFree`). -/
structure AllocVmPub where
  perm         : BitVec 64 → Option Perm
  isAnon       : BitVec 64 → Bool
  physMemAvail : Nat
  rlimits      : ResourceLimits
  totalVm      : Nat
  dataVm       : Nat
  isStackByte  : BitVec 64 → Bool

/-- Extract `AllocVmPub` from an x86-64 `(Memory, LinuxOsState)` pair. -/
@[expose] def AllocVmPub.ofMemOs (m : X86.Memory) (os : LinuxOsState) : AllocVmPub where
  perm         := fun a => m.perm a
  isAnon       := fun a => m.isAnon a
  physMemAvail := os.physMemAvail
  rlimits      := os.rlimits
  totalVm      := os.totalVm
  dataVm       := os.dataVm
  isStackByte  := os.isStackByte

/-- Extract `AllocVmPub` from a Linux x86-64 machine state. -/
@[expose] def AllocVmPub.ofState (s : X86.State) : AllocVmPub :=
  AllocVmPub.ofMemOs s.mem s.os

/-- Project `SpecsX86.LinuxVmPub` (the public entry state of `EnvModel.linuxAlloc`) onto
    `AllocVmPub`. -/
@[expose] def AllocVmPub.ofLinuxVmPub (v : SpecsX86.LinuxVmPub) : AllocVmPub where
  perm         := v.perm
  isAnon       := v.isAnon
  physMemAvail := v.physMemAvail
  rlimits      := v.rlimits
  totalVm      := v.totalVm
  dataVm       := v.dataVm
  isStackByte  := v.isStackByte

theorem AllocVmPub.ofState_eq_ofLinuxVmPub (s : X86.State) :
    AllocVmPub.ofState s = AllocVmPub.ofLinuxVmPub (SpecsX86.LinuxVmPub.ofState s) := rfl

/-- Canonical zero-byte `X86.Memory` carrying exact `perm` and `isAnon` metadata from `vm`. -/
@[expose] def AllocVmPub.toMem (vm : AllocVmPub) : X86.Memory :=
  ⟨fun a =>
    Option.casesOn (vm.perm a) none fun p =>
      some (some (p, { lazyFree := false, anon := vm.isAnon a }), 0#8)⟩

/-- Canonical `LinuxOsState` carrying exact `physMemAvail`, `rlimits`, `totalVm`, `dataVm`, and
    `isStackByte` metadata from `vm`. -/
@[expose] def AllocVmPub.toOs (vm : AllocVmPub) : LinuxOsState :=
  { (default : LinuxOsState) with
    physMemAvail := vm.physMemAvail
    rlimits      := vm.rlimits
    totalVm      := vm.totalVm
    dataVm       := vm.dataVm
    isStackByte  := vm.isStackByte }

/-- Build a `SpecsX86.AllocQuery` purely from public CT history `hist`, public VM metadata `vm`,
    and public syscall arguments `nr, a0..a5` (matching `SpecsX86.AllocQuery.ofState` argument
    masking). -/
@[expose] def AllocVmPub.mkQuery (hist : List X86.Effect) (vm : AllocVmPub)
    (nr a0 a1 a2 a3 a4 a5 : BitVec 64) : SpecsX86.AllocQuery where
  hist         := hist
  perm         := vm.perm
  isAnon       := vm.isAnon
  physMemAvail := vm.physMemAvail
  rlimits      := vm.rlimits
  totalVm      := vm.totalVm
  dataVm       := vm.dataVm
  isStackByte  := vm.isStackByte
  nr           := nr
  a0           := a0
  a1           := a1
  a2           := a2
  a3           := a3
  a4           :=
    if (nr == __NR_mmap && (a3 &&& 0x20#64) == 0#64) ||
       (nr == __NR_mremap && (a3 &&& 2#64) != 0#64) then a4 else 0#64
  a5           := if nr == __NR_mmap then a5 else 0#64

/-- Public `RLIMIT_AS` check over `AllocVmPub`. -/
@[expose] def AllocVmPub.rlimitAsExceeded (vm : AllocVmPub) (addBytes : Nat) : Bool :=
  vm.toOs.rlimitAsExceeded addBytes

/-- Public `RLIMIT_DATA` check over `AllocVmPub`. -/
@[expose] def AllocVmPub.rlimitDataExceeded (vm : AllocVmPub) (addBytes : Nat) : Bool :=
  vm.toOs.rlimitDataExceeded addBytes

/-- Deterministic `AllocVmPub` update for a succeeding non-fixed anonymous `SYS_mmap` at `base`. -/
@[expose] def AllocVmPub.afterMmapAnon (vm : AllocVmPub) (base : BitVec 64) (size : Nat)
    (prot : BitVec 64) : AllocVmPub :=
  let r := AsmCore.execMmapAt vm.toMem vm.toOs base size prot
  AllocVmPub.ofMemOs r.mem r.os

/-- Deterministic `AllocVmPub` update for a succeeding moving `SYS_mremap` from
    `[oldBase, oldBase + oldAligned)` onto `[newBase, newBase + newAligned)`. -/
@[expose] def AllocVmPub.afterMremapMove (vm : AllocVmPub)
    (oldBase : BitVec 64) (oldAligned : Nat) (newBase : BitVec 64) (newAligned : Nat) :
    AllocVmPub :=
  let isStackVma := vm.isStackByte oldBase
  let newTotal :=
    if decide (oldAligned ≤ newAligned) then vm.totalVm + (newAligned - oldAligned)
    else vm.totalVm - (oldAligned - newAligned)
  let newData :=
    if decide (oldAligned ≤ newAligned) then
      vm.dataVm + (if isStackVma then 0 else newAligned - oldAligned)
    else
      vm.dataVm - vm.toMem.countDataRw vm.isStackByte
        (oldBase + BitVec.ofNat 64 newAligned) (oldAligned - newAligned)
  let mem' := vm.toMem.remapRw oldBase oldAligned newBase newAligned
  let os' := ((vm.toOs.setPhysMemAvail (vm.physMemAvail + oldAligned - newAligned)).setVmAccounting
    newTotal newData).remapStackRange oldBase oldAligned newBase newAligned isStackVma
  AllocVmPub.ofMemOs mem' os'

/-- Deterministic `AllocVmPub` update for a succeeding `SYS_munmap` on `[addr, addr + size)`. -/
@[expose] def AllocVmPub.afterMunmap (vm : AllocVmPub) (addr : BitVec 64) (size : Nat) :
    AllocVmPub :=
  let unmappedTotal := vm.toMem.countPerm (·.mapped) addr size
  let unmappedData := vm.toMem.countDataRw vm.isStackByte addr size
  let reclaimed := vm.toMem.countRw addr size
  let os' := ((vm.toOs.setPhysMemAvail (vm.physMemAvail + reclaimed)).setVmAccounting
    (vm.totalVm - unmappedTotal) (vm.dataVm - unmappedData)).clearStackRange addr size
  AllocVmPub.ofMemOs (vm.toMem.unmapNonFrozen addr size) os'

/-! ### `ctEffect?`, `ctHistory`, `AllocOracle.shift`, & Reachability Combinators -/

/-- `ctEffect?` is idempotent on every projected x86-64 effect. -/
theorem ctEffect?_idem {e e' : X86.Effect} (h : AsmCore.ctEffect? e = some e') :
    AsmCore.ctEffect? e' = some e' := by
  cases e with
  | varTime => cases h
  | syscall ev =>
    cases ev with
    | write fd data ret =>
      cases data with
      | none => simp only [AsmCore.ctEffect?, Option.some.injEq] at h; subst h; rfl
      | some bs => simp only [AsmCore.ctEffect?, Option.some.injEq] at h; subst h; simp [AsmCore.ctEffect?]
    | pwrite64 fd data pos ret =>
      cases data with
      | none => simp only [AsmCore.ctEffect?, Option.some.injEq] at h; subst h; rfl
      | some bs => simp only [AsmCore.ctEffect?, Option.some.injEq] at h; subst h; simp [AsmCore.ctEffect?]
    | sendto fd data flags dest ret =>
      cases data with
      | none => simp only [AsmCore.ctEffect?, Option.some.injEq] at h; subst h; rfl
      | some bs => simp only [AsmCore.ctEffect?, Option.some.injEq] at h; subst h; simp [AsmCore.ctEffect?]
    | recvfrom fd data trunc ret =>
      cases data with
      | none => simp only [AsmCore.ctEffect?, Option.some.injEq] at h; subst h; rfl
      | some bs => simp only [AsmCore.ctEffect?, Option.some.injEq] at h; subst h; simp [AsmCore.ctEffect?]
    | _ => simp only [AsmCore.ctEffect?, Option.some.injEq] at h; subst h; rfl
  | _ => simp only [AsmCore.ctEffect?, Option.some.injEq] at h; subst h; rfl

private theorem ctTrace?_cons (e : X86.Effect) (es : List X86.Effect) :
    AsmCore.ctTrace? (e :: es) =
      match AsmCore.ctEffect? e, AsmCore.ctTrace? es with
      | some e', some es' => some (e' :: es')
      | _, _ => none := by
  unfold AsmCore.ctTrace?
  cases he : AsmCore.ctEffect? e <;> cases hes : es.mapM AsmCore.ctEffect? <;>
    simp [List.mapM_cons, he, hes]

private theorem ctTrace?_append (tr₁ tr₂ : List X86.Effect) :
    AsmCore.ctTrace? (tr₁ ++ tr₂) =
      match AsmCore.ctTrace? tr₁, AsmCore.ctTrace? tr₂ with
      | some t₁, some t₂ => some (t₁ ++ t₂)
      | _, _ => none := by
  induction tr₁ with
  | nil =>
    change AsmCore.ctTrace? tr₂ = _
    cases h2 : AsmCore.ctTrace? tr₂ <;> simp [AsmCore.ctTrace?]
  | cons e es ih =>
    rw [List.cons_append, ctTrace?_cons, ctTrace?_cons, ih]
    cases he : AsmCore.ctEffect? e <;>
      cases h1 : AsmCore.ctTrace? es <;>
      cases h2 : AsmCore.ctTrace? tr₂ <;> simp

private theorem ctTrace?_append_some {tr₁ tr₂ t₁ t₂ : List X86.Effect}
    (h1 : AsmCore.ctTrace? tr₁ = some t₁) (h2 : AsmCore.ctTrace? tr₂ = some t₂) :
    AsmCore.ctTrace? (tr₁ ++ tr₂) = some (t₁ ++ t₂) := by
  rw [ctTrace?_append, h1, h2]

/-- `SpecsX86.ctHistory` distributes over trace concatenation. -/
theorem ctHistory_append (tr₁ tr₂ : List X86.Effect) :
    SpecsX86.ctHistory (tr₁ ++ tr₂) = SpecsX86.ctHistory tr₁ ++ SpecsX86.ctHistory tr₂ := by
  simp [SpecsX86.ctHistory, List.filterMap_append]

/-- Whenever `ctTrace? tr = some t`, `SpecsX86.ctHistory tr` equals `t`. -/
theorem ctHistory_of_ctTrace? {tr t : List X86.Effect} (h : AsmCore.ctTrace? tr = some t) :
    SpecsX86.ctHistory tr = t := by
  induction tr generalizing t with
  | nil => change some [] = some t at h; cases h; rfl
  | cons e es ih =>
    rw [ctTrace?_cons] at h
    cases he : AsmCore.ctEffect? e <;> cases hes : AsmCore.ctTrace? es <;> simp [he, hes] at h
    subst h
    simp only [SpecsX86.ctHistory, List.filterMap_cons, he]
    exact congrArg (_ :: ·) (ih hes)

/-- Whenever `ctTrace? tr = some t`, projecting `t` again via `SpecsX86.ctHistory` is the identity. -/
theorem ctHistory_eq_self_of_ctTrace? {tr t : List X86.Effect} (h : AsmCore.ctTrace? tr = some t) :
    SpecsX86.ctHistory t = t := by
  induction tr generalizing t with
  | nil => change some [] = some t at h; cases h; rfl
  | cons e es ih =>
    rw [ctTrace?_cons] at h
    cases he : AsmCore.ctEffect? e <;> cases hes : AsmCore.ctTrace? es <;> simp [he, hes] at h
    subst h
    simp only [SpecsX86.ctHistory, List.filterMap_cons, ctEffect?_idem he]
    exact congrArg (_ :: ·) (ih hes)

/-- History-shifted x86-64 allocator oracle prepending `ctHistory pfx` to every query's history. -/
@[expose] def _root_.SpecsX86.AllocOracle.shift (pfx : List X86.Effect)
    (oracle : SpecsX86.AllocOracle) : SpecsX86.AllocOracle :=
  fun q => oracle { q with hist := SpecsX86.ctHistory pfx ++ q.hist }

/-- Shifting a valid `SpecsX86.AllocOracle` by any prefix preserves `AllocOracle.Valid`. -/
theorem _root_.SpecsX86.AllocOracle.shift_valid {oracle : SpecsX86.AllocOracle}
    (hval : oracle.Valid) (pfx : List X86.Effect) :
    (oracle.shift pfx).Valid := by
  intro tr s hrun halloc
  have hq :
      { SpecsX86.AllocQuery.ofState tr s with
          hist := SpecsX86.ctHistory pfx ++ (SpecsX86.AllocQuery.ofState tr s).hist } =
        SpecsX86.AllocQuery.ofState (pfx ++ tr) s := by
    simp [SpecsX86.AllocQuery.ofState, ctHistory_append]
  simpa [SpecsX86.AllocOracle.shift, hq] using hval (pfx ++ tr) s hrun halloc

/-- Shifting an `AllocOracle` by the empty prefix is the identity. -/
@[simp] theorem _root_.SpecsX86.AllocOracle.shift_nil (oracle : SpecsX86.AllocOracle) :
    oracle.shift [] = oracle := by
  funext q; simp [SpecsX86.AllocOracle.shift, SpecsX86.ctHistory]

/-- Shifting an `AllocOracle` by concatenated prefixes associates cleanly. -/
theorem _root_.SpecsX86.AllocOracle.shift_append (oracle : SpecsX86.AllocOracle)
    (pfx₁ pfx₂ : List X86.Effect) :
    oracle.shift (pfx₁ ++ pfx₂) = (oracle.shift pfx₁).shift pfx₂ := by
  funext q; simp [SpecsX86.AllocOracle.shift, ctHistory_append, List.append_assoc]

/-- Two prefixes with the same `ctHistory` induce the exact same shifted `AllocOracle`. -/
theorem _root_.SpecsX86.AllocOracle.shift_congr_ctHistory (oracle : SpecsX86.AllocOracle)
    {pfx₁ pfx₂ : List X86.Effect} (h : SpecsX86.ctHistory pfx₁ = SpecsX86.ctHistory pfx₂) :
    oracle.shift pfx₁ = oracle.shift pfx₂ := by
  funext q; simp [SpecsX86.AllocOracle.shift, h]

/-- Whenever `ctTrace? pfx = some t`, shifting by raw `pfx` agrees with shifting by public `t`. -/
theorem _root_.SpecsX86.AllocOracle.shift_eq_of_ctTrace? (oracle : SpecsX86.AllocOracle)
    {pfx t : List X86.Effect} (h : AsmCore.ctTrace? pfx = some t) :
    oracle.shift pfx = oracle.shift t :=
  oracle.shift_congr_ctHistory
    ((ctHistory_of_ctTrace? h).trans (ctHistory_eq_self_of_ctTrace? h).symm)

private theorem linuxAlloc_step_shift_iff (oracle : SpecsX86.AllocOracle)
    (pfx tr : List X86.Effect) (s s' : X86.State) :
    SpecsX86.EnvModel.linuxAlloc.step (oracle.shift pfx) tr s s' ↔
      SpecsX86.EnvModel.linuxAlloc.step oracle (pfx ++ tr) s s' := by
  have hq :
      { SpecsX86.AllocQuery.ofState tr s with
          hist := SpecsX86.ctHistory pfx ++ (SpecsX86.AllocQuery.ofState tr s).hist } =
        SpecsX86.AllocQuery.ofState (pfx ++ tr) s := by
    simp [SpecsX86.AllocQuery.ofState, ctHistory_append]
  simp [SpecsX86.EnvModel.linuxAlloc, SpecsX86.AllocOracle.shift, hq]

private theorem linuxAllocRand_step_shift_iff (oracle : SpecsX86.AllocOracle)
    (pfx tr : List X86.Effect) (s s' : X86.State) :
    SpecsX86.EnvModel.linuxAllocRand.step (oracle.shift pfx) tr s s' ↔
      SpecsX86.EnvModel.linuxAllocRand.step oracle (pfx ++ tr) s s' := by
  have hq :
      { SpecsX86.AllocQuery.ofState tr s with
          hist := SpecsX86.ctHistory pfx ++ (SpecsX86.AllocQuery.ofState tr s).hist } =
        SpecsX86.AllocQuery.ofState (pfx ++ tr) s := by
    simp [SpecsX86.AllocQuery.ofState, ctHistory_append]
  simp [SpecsX86.EnvModel.linuxAllocRand, SpecsX86.AllocOracle.shift, hq]

/-- Whenever `ctTrace? tr = some ct` and `AllocVmPub.ofState s = vm`, `AllocQuery.ofState tr s` is
    purely public (`vm.mkQuery`). -/
theorem allocQuery_ofState_eq_mkQuery {tr ct : List X86.Effect} {s : X86.State} {vm : AllocVmPub}
    (hct : AsmCore.ctTrace? tr = some ct) (hvm : AllocVmPub.ofState s = vm) :
    SpecsX86.AllocQuery.ofState tr s =
      vm.mkQuery ct (s.readReg64 .rax) (s.readReg64 .rdi) (s.readReg64 .rsi)
        (s.readReg64 .rdx) (s.readReg64 .r10) (s.readReg64 .r8) (s.readReg64 .r9) := by
  subst hvm
  simp only [SpecsX86.AllocQuery.ofState, AllocVmPub.mkQuery, AllocVmPub.ofState, AllocVmPub.ofMemOs,
    ctHistory_of_ctTrace? hct]

/-- No `.pc` event in `tr` hits any breakpoint address registered in `sites`. -/
@[expose] def traceAvoidsSites (sites : SpecsX86.CutMap) (tr : List X86.Effect) : Prop :=
  ∀ pc, AsmCore.Effect.pc pc ∈ tr → sites.lookup pc = none

/-- Single-effect boolean check that `e` is not a `.pc` event hitting any entry in `sites`. -/
@[expose] def effectAvoidsSitesB (sites : SpecsX86.CutMap) : X86.Effect → Bool
  | .pc pc => (sites.lookup pc).isNone
  | _ => true

/-- Boolean decision procedure for `traceAvoidsSites`. -/
@[expose] def traceAvoidsSitesB (sites : SpecsX86.CutMap) (tr : List X86.Effect) : Bool :=
  tr.all (effectAvoidsSitesB sites)

/-- `traceAvoidsSitesB` reflects `traceAvoidsSites`. -/
theorem traceAvoidsSites_iff_bool (sites : SpecsX86.CutMap) (tr : List X86.Effect) :
    traceAvoidsSites sites tr ↔ traceAvoidsSitesB sites tr = true := by
  unfold traceAvoidsSites traceAvoidsSitesB
  rw [List.all_eq_true]
  exact ⟨fun h e he => by cases e with | pc pc => simp [effectAvoidsSitesB, h pc he] | _ => rfl,
    fun h pc hpc => by simpa [effectAvoidsSitesB, Option.isNone_iff_eq_none] using h (.pc pc) hpc⟩

/-- Convenience constructor discharging `traceAvoidsSites` from a boolean check. -/
theorem traceAvoidsSites_of_bool {sites : SpecsX86.CutMap} {tr : List X86.Effect}
    (h : traceAvoidsSitesB sites tr = true) :
    traceAvoidsSites sites tr :=
  (traceAvoidsSites_iff_bool sites tr).mpr h

/-- The empty trace avoids every `CutMap`. -/
@[simp] theorem traceAvoidsSites_nil (sites : SpecsX86.CutMap) :
    traceAvoidsSites sites [] := by
  intro _ h; cases h

/-- Characterization of `traceAvoidsSites` across trace concatenation. -/
theorem traceAvoidsSites_append {sites : SpecsX86.CutMap} {tr₁ tr₂ : List X86.Effect} :
    traceAvoidsSites sites (tr₁ ++ tr₂) ↔
      traceAvoidsSites sites tr₁ ∧ traceAvoidsSites sites tr₂ :=
  ⟨fun h => ⟨fun pc hm => h pc (List.mem_append_left _ hm),
      fun pc hm => h pc (List.mem_append_right _ hm)⟩,
   fun ⟨h1, h2⟩ pc hm => (List.mem_append.mp hm).elim (h1 pc) (h2 pc)⟩

/-- For a singleton `CutMap`, `traceAvoidsSites` reduces to every recorded PC differing from `cutPc`. -/
theorem traceAvoidsSites_single_site {cutPc : BitVec 64} {tgt : SpecsX86.CutTarget}
    {tr : List X86.Effect} :
    traceAvoidsSites [(cutPc, tgt)] tr ↔ ∀ pc, AsmCore.Effect.pc pc ∈ tr → pc ≠ cutPc :=
  ⟨fun h pc hm heq => by have hl := h pc hm; subst heq; simp [SpecsX86.CutMap.lookup] at hl,
   fun h pc hm => by simp [SpecsX86.CutMap.lookup, beq_iff_eq, Ne.symm (h pc hm)]⟩

private theorem mem_ctTrace?_of_pc_mem {tr t : List X86.Effect} {pc : BitVec 64}
    (hct : AsmCore.ctTrace? tr = some t) (hmem : AsmCore.Effect.pc pc ∈ tr) :
    AsmCore.Effect.pc pc ∈ t := by
  induction tr generalizing t with
  | nil => cases hmem
  | cons e es ih =>
    rw [ctTrace?_cons] at hct
    cases he : AsmCore.ctEffect? e <;> cases hes : AsmCore.ctTrace? es <;> simp [he, hes] at hct
    subst hct
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · simp [AsmCore.ctEffect?] at he; subst he; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih hes hmem')

/-- `traceAvoidsSites` on a projected `ctTrace?` lifts back to the raw trace. -/
theorem traceAvoidsSites_of_ctTrace? {sites : SpecsX86.CutMap} {tr t : List X86.Effect}
    (hct : AsmCore.ctTrace? tr = some t) (hav : traceAvoidsSites sites t) :
    traceAvoidsSites sites tr :=
  fun pc hmem => hav pc (mem_ctTrace?_of_pc_mem hct hmem)

private theorem ctTrace?_suffix_of_append {pfx suf t_pfx t_suf : List X86.Effect}
    (hpfx : AsmCore.ctTrace? pfx = some t_pfx)
    (hall : AsmCore.ctTrace? (pfx ++ suf) = some (t_pfx ++ t_suf)) :
    AsmCore.ctTrace? suf = some t_suf := by
  rw [ctTrace?_append, hpfx] at hall
  cases hsuf : AsmCore.ctTrace? suf with
  | none => simp [hsuf] at hall
  | some r =>
    simp only [hsuf, Option.some.injEq] at hall
    exact congrArg some (List.append_cancel_left hall)

private theorem leakageModel_stepEffects_pc_mem (model : SpecsX86.LeakageModel)
    (prog : X86.Program) (s s' : X86.State) :
    AsmCore.Effect.pc s.rip ∈ model.stepEffects prog s s' := by
  cases model with
  | classicCt =>
    simp only [SpecsX86.LeakageModel.stepEffects, X86.stepEffects]
    cases prog.fetchMem s.mem s.rip with
    | none => simp
    | some p => simp

section ReachCombinators

variable {model : SpecsX86.LeakageModel} {envM : SpecsX86.EnvModel}
  {oracle oracle₁ oracle₂ : envM.Oracle} {entryRsp : BitVec 64}
  {sites : SpecsX86.CutMap} {splice : Bool}

/-- Monotonicity of `SpecsX86.ModelStepReaches` in its postcondition. -/
theorem _root_.SpecsX86.ModelStepReaches.mono {done₁ done₂ : X86.State → List X86.Effect → Prop}
    {s : X86.State} {tr : List X86.Effect}
    (h : SpecsX86.ModelStepReaches model envM oracle done₁ s tr)
    (himp : ∀ sf trf, done₁ sf trf → done₂ sf trf) :
    SpecsX86.ModelStepReaches model envM oracle done₂ s tr := by
  induction h with
  | here hd => exact .here (himp _ _ hd)
  | step hrun hprog _ ih => exact .step hrun hprog ih

/-- Sequential composition of `SpecsX86.ModelStepReaches` derivations. -/
theorem _root_.SpecsX86.ModelStepReaches.bind {mid done : X86.State → List X86.Effect → Prop}
    {s : X86.State} {tr : List X86.Effect}
    (h1 : SpecsX86.ModelStepReaches model envM oracle mid s tr)
    (h2 : ∀ s' tr', mid s' tr' → SpecsX86.ModelStepReaches model envM oracle done s' tr') :
    SpecsX86.ModelStepReaches model envM oracle done s tr := by
  induction h1 with
  | here hd => exact h2 _ _ hd
  | step hrun hprog _ ih => exact .step hrun hprog ih

/-- Prepend a trace prefix `pfx` to a `SpecsX86.ModelStepReaches` derivation across an
    oracle-shifting step equivalence. -/
theorem _root_.SpecsX86.ModelStepReaches.prepend_with {done : X86.State → List X86.Effect → Prop}
    {s : X86.State} {pfx tr : List X86.Effect}
    (hshift : ∀ tr' s s', envM.step oracle₁ tr' s s' ↔ envM.step oracle₂ (pfx ++ tr') s s')
    (h : SpecsX86.ModelStepReaches model envM oracle₁ done s tr) :
    SpecsX86.ModelStepReaches model envM oracle₂
      (fun sf trOut => ∃ tr₂, trOut = pfx ++ tr₂ ∧ done sf tr₂) s (pfx ++ tr) := by
  induction h with
  | here hd => exact .here ⟨_, rfl, hd⟩
  | @step s tr hrun hprog _ ih =>
    exact .step hrun (let ⟨s', hs'⟩ := hprog; ⟨s', (hshift tr s s').mp hs'⟩)
      fun s' hs' => by simpa [List.append_assoc] using ih s' ((hshift tr s s').mpr hs')

/-- Prepend a trace prefix `pfx` to a `SpecsX86.ModelStepReaches` derivation under
    `EnvModel.linuxAlloc` using the history-shifted oracle `oracle.shift pfx`. -/
theorem _root_.SpecsX86.ModelStepReaches.prepend_linuxAlloc {oracle : SpecsX86.AllocOracle}
    {done : X86.State → List X86.Effect → Prop} {s : X86.State} {pfx tr : List X86.Effect}
    (h : SpecsX86.ModelStepReaches model .linuxAlloc (oracle.shift pfx) done s tr) :
    SpecsX86.ModelStepReaches model .linuxAlloc oracle
      (fun sf trOut => ∃ tr₂, trOut = pfx ++ tr₂ ∧ done sf tr₂) s (pfx ++ tr) :=
  SpecsX86.ModelStepReaches.prepend_with (linuxAlloc_step_shift_iff oracle pfx) h

/-- Prepend a trace prefix `pfx` to a `SpecsX86.ModelStepReaches` derivation under
    `EnvModel.linuxAllocRand` using the history-shifted oracle `oracle.shift pfx`. -/
theorem _root_.SpecsX86.ModelStepReaches.prepend_linuxAllocRand {oracle : SpecsX86.AllocOracle}
    {done : X86.State → List X86.Effect → Prop} {s : X86.State} {pfx tr : List X86.Effect}
    (h : SpecsX86.ModelStepReaches model .linuxAllocRand (oracle.shift pfx) done s tr) :
    SpecsX86.ModelStepReaches model .linuxAllocRand oracle
      (fun sf trOut => ∃ tr₂, trOut = pfx ++ tr₂ ∧ done sf tr₂) s (pfx ++ tr) :=
  SpecsX86.ModelStepReaches.prepend_with (linuxAllocRand_step_shift_iff oracle pfx) h

private theorem syscallPreState_readReg64_rax (len : Nat) (s : X86.State) :
    (X86.syscallPreState len s).readReg64 .rax = s.readReg64 .rax := by
  simp [X86.syscallPreState, CpuState.readReg64, CpuState.writeReg64, RegFile.get, RegFile.set]

private theorem syscall_alloc_iff_allocRand_of_ne {s s' : X86.State}
    (hne : s.readReg64 .rax ≠ __NR_getrandom) :
    X86.Syscall.alloc s s' ↔ X86.Syscall.allocRand s s' := by
  have hfind : X86.Syscall.allocRandTable.find? (·.1 == s.readReg64 .rax) =
      X86.Syscall.allocTable.find? (·.1 == s.readReg64 .rax) := by
    unfold X86.Syscall.allocRandTable X86.Syscall.randomTable
    rw [List.find?_append]
    cases X86.Syscall.allocTable.find? (·.1 == s.readReg64 .rax) with
    | some _ => rfl
    | none =>
      unfold X86.liftTable AsmCore.Syscall.randomTable X86.x86RandomNrs
      simp only [Option.none_or, List.map, List.find?_cons, List.find?_nil]
      have hbf : (__NR_getrandom == s.readReg64 .rax) = false := beq_false_of_ne hne.symm
      rw [hbf]
  simp only [X86.Syscall.alloc, X86.Syscall.allocRand, X86.Syscall.dispatch, hfind]

/-- Any `EnvModel.linuxAlloc` transition from a state not invoking `SYS_getrandom` is also an
    `EnvModel.linuxAllocRand` transition. -/
theorem linuxAlloc_step_to_linuxAllocRand_of_ne {oracle : SpecsX86.AllocOracle}
    {tr : List X86.Effect} {s s' : X86.State}
    (hne : s.readReg64 .rax ≠ __NR_getrandom)
    (h : SpecsX86.EnvModel.linuxAlloc.step oracle tr s s') :
    SpecsX86.EnvModel.linuxAllocRand.step oracle tr s s' := by
  refine ⟨?_, h.2⟩
  cases h.1 with
  | exec hr hf hns hdet hag => exact .exec hr hf hns hdet hag
  | exec_nondet hr hf hnondet hhw => exact .exec_nondet hr hf hnondet hhw
  | halt_unmapped hr hf hext => exact .halt_unmapped hr hf hext
  | extern _ hext _ => cases hext
  | extern_fault _ hext _ => cases hext
  | exec_svc hr hf hsvc =>
    rcases hsvc with ⟨sRaw, rcx', r11', hsys, rfl⟩
    exact .exec_svc hr hf ⟨sRaw, rcx', r11',
      (syscall_alloc_iff_allocRand_of_ne (by rw [syscallPreState_readReg64_rax]; exact hne)).mp hsys, rfl⟩

/-- Every non-`SYSCALL` step of `Program.alloc` is also a step of `Program.pureMem`. -/
theorem step_alloc_to_pureMem_of_nonSyscall {s s' : X86.State}
    (hnsvc : ∀ len, X86.Program.alloc.fetchMem s.mem s.rip ≠ some (.syscall, len))
    (hstep : X86.Step X86.Program.alloc s s') :
    X86.Step X86.Program.pureMem s s' := by
  cases hstep with
  | exec hr hf hns hdet hag => exact .exec hr hf hns hdet hag
  | exec_nondet hr hf hnondet hhw => exact .exec_nondet hr hf hnondet hhw
  | exec_svc _ hf _ => exact absurd hf (hnsvc _)
  | halt_unmapped hr hf hext => exact .halt_unmapped hr hf hext
  | extern _ hext _ => cases hext
  | extern_fault _ hext _ => cases hext

private theorem syscall_alloc_to_standard_of_nonException {s s' : X86.State}
    (halloc : X86.Syscall.alloc s s')
    (hnoEx : s'.status ≠ .Exception "unmodeled syscall") :
    X86.Syscall.standard s s' := by
  unfold X86.Syscall.alloc X86.Syscall.dispatch at halloc
  unfold X86.Syscall.standard X86.Syscall.dispatch
  have hnr_cases :
      s.readReg64 .rax = __NR_brk ∨ s.readReg64 .rax = __NR_mmap ∨
      s.readReg64 .rax = __NR_munmap ∨ s.readReg64 .rax = __NR_mprotect ∨
      s.readReg64 .rax = __NR_mremap ∨ s.readReg64 .rax = __NR_madvise := by
    unfold X86.Syscall.allocTable X86.liftTable AsmCore.Syscall.allocTable X86.x86AllocNrs at halloc
    simp only [List.map, List.find?] at halloc
    by_cases h1 : (__NR_brk == s.readReg64 .rax) = true
    · exact Or.inl (beq_iff_eq.mp h1).symm
    · simp only [h1] at halloc
      by_cases h2 : (__NR_munmap == s.readReg64 .rax) = true
      · exact Or.inr (Or.inr (Or.inl (beq_iff_eq.mp h2).symm))
      · simp only [h2] at halloc
        by_cases h3 : (__NR_mremap == s.readReg64 .rax) = true
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (beq_iff_eq.mp h3).symm))))
        · simp only [h3] at halloc
          by_cases h4 : (__NR_mmap == s.readReg64 .rax) = true
          · exact Or.inr (Or.inl (beq_iff_eq.mp h4).symm)
          · simp only [h4] at halloc
            by_cases h5 : (__NR_mprotect == s.readReg64 .rax) = true
            · exact Or.inr (Or.inr (Or.inr (Or.inl (beq_iff_eq.mp h5).symm)))
            · simp only [h5] at halloc
              by_cases h6 : (__NR_madvise == s.readReg64 .rax) = true
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (beq_iff_eq.mp h6).symm))))
              · simp only [h6] at halloc
                exact absurd (by rw [halloc]; rfl) hnoEx
  rcases hnr_cases with h | h | h | h | h | h <;> (rw [h] at halloc ⊢; exact halloc)

/-- Every transition of `Program.alloc` ending in `.Running` also holds under `Program.pureMem`. -/
theorem step_alloc_to_pureMem_of_running {s s' : X86.State}
    (hstep : X86.Step X86.Program.alloc s s') (hrun' : s'.status = .Running) :
    X86.Step X86.Program.pureMem s s' := by
  cases hstep with
  | exec hr hf hns hdet hag => exact .exec hr hf hns hdet hag
  | exec_nondet hr hf hnondet hhw => exact .exec_nondet hr hf hnondet hhw
  | halt_unmapped hr hf hext => exact .halt_unmapped hr hf hext
  | extern _ hext _ => cases hext
  | extern_fault _ hext _ => cases hext
  | exec_svc hr hf hsvc =>
    rcases hsvc with ⟨sRaw, rcx', r11', halloc, rfl⟩
    have hnoEx : sRaw.status ≠ .Exception "unmodeled syscall" := by
      intro hex; change sRaw.status = .Running at hrun'; rw [hex] at hrun'; cases hrun'
    exact .exec_svc hr hf ⟨sRaw, rcx', r11',
      syscall_alloc_to_standard_of_nonException halloc hnoEx, rfl⟩

/-- Lift any `.Exception`-excluding `SpecsX86.ModelStepReaches` derivation from
    `EnvModel.linuxAlloc` (`Program.alloc`) to `EnvModel.linuxAllocRand` (`Program.allocRand`).
    Any state attempting `SYS_getrandom` traps with `.Exception` under `Program.alloc`,
    contradicting `hnoEx`. -/
theorem _root_.SpecsX86.ModelStepReaches.linuxAlloc_to_linuxAllocRand
    {oracle : SpecsX86.AllocOracle}
    {done : X86.State → List X86.Effect → Prop} {s : X86.State} {tr : List X86.Effect}
    (hnoEx : ∀ sf trf msg, sf.status = .Exception msg → ¬ done sf trf)
    (h : SpecsX86.ModelStepReaches model .linuxAlloc oracle done s tr) :
    SpecsX86.ModelStepReaches model .linuxAllocRand oracle done s tr := by
  induction h with
  | here hd => exact .here hd
  | @step s tr hrun hprog hnext ih =>
    by_cases hgr : ∃ len, X86.Program.alloc.fetchMem s.mem s.rip = some (.syscall, len) ∧
        s.readReg64 .rax = __NR_getrandom
    · rcases hgr with ⟨len, hfetch, hnr⟩
      have hnotAlloc : SpecsX86.isAllocSvc X86.Program.alloc s = false := by
        simp only [SpecsX86.isAllocSvc, hfetch, hnr]; decide
      let sPre := X86.syscallPreState len s
      let sRaw := sPre.setStatus (.Exception "unmodeled syscall")
      let sTrap := ((X86.wrapSvcState sPre sRaw).writeReg64 .rcx 0#64).writeReg64 .r11 0#64
      have hdisp : X86.Syscall.alloc sPre sRaw := by
        have hrax : sPre.readReg64 .rax = __NR_getrandom := hnr
        simp only [X86.Syscall.alloc, X86.Syscall.dispatch, hrax]
        exact rfl
      have hstepTrap : SpecsX86.EnvModel.linuxAlloc.step oracle tr s sTrap :=
        ⟨X86.Step.exec_svc hrun hfetch ⟨sRaw, 0#64, 0#64, hdisp, rfl⟩,
         fun h => by rw [hnotAlloc] at h; cases h⟩
      cases hnext sTrap hstepTrap with
      | here hd => exact False.elim (hnoEx sTrap _ "unmodeled syscall" rfl hd)
      | step hrun' _ _ => cases hrun'
    · have hstep_iff : ∀ s',
          SpecsX86.EnvModel.linuxAlloc.step oracle tr s s' ↔
          SpecsX86.EnvModel.linuxAllocRand.step oracle tr s s' := by
        intro s'
        have hstep_prog : X86.Step X86.Program.alloc s s' ↔ X86.Step X86.Program.allocRand s s' := by
          constructor
          · intro hs
            cases hs with
            | exec hr hf hns hdet hag => exact .exec hr hf hns hdet hag
            | exec_nondet hr hf hnondet hhw => exact .exec_nondet hr hf hnondet hhw
            | halt_unmapped hr hf hext => exact .halt_unmapped hr hf hext
            | extern _ hext _ => cases hext
            | extern_fault _ hext _ => cases hext
            | exec_svc hr hf hsvc =>
              have hne : s.readReg64 .rax ≠ __NR_getrandom := fun heq => hgr ⟨_, hf, heq⟩
              rcases hsvc with ⟨sRaw, rcx', r11', hsys, rfl⟩
              exact .exec_svc hr hf ⟨sRaw, rcx', r11',
                (syscall_alloc_iff_allocRand_of_ne (by rw [syscallPreState_readReg64_rax]; exact hne)).mp hsys, rfl⟩
          · intro hs
            cases hs with
            | exec hr hf hns hdet hag => exact .exec hr hf hns hdet hag
            | exec_nondet hr hf hnondet hhw => exact .exec_nondet hr hf hnondet hhw
            | halt_unmapped hr hf hext => exact .halt_unmapped hr hf hext
            | extern _ hext _ => cases hext
            | extern_fault _ hext _ => cases hext
            | exec_svc hr hf hsvc =>
              have hne : s.readReg64 .rax ≠ __NR_getrandom := fun heq => hgr ⟨_, hf, heq⟩
              rcases hsvc with ⟨sRaw, rcx', r11', hsys, rfl⟩
              exact .exec_svc hr hf ⟨sRaw, rcx', r11',
                (syscall_alloc_iff_allocRand_of_ne (by rw [syscallPreState_readReg64_rax]; exact hne)).mpr hsys, rfl⟩
        exact and_congr hstep_prog Iff.rfl
      exact .step hrun (let ⟨s', hs'⟩ := hprog; ⟨s', (hstep_iff s').mp hs'⟩) fun s' hs' =>
        ih s' ((hstep_iff s').mpr hs')

private theorem modelStepReaches_exists_done {done : X86.State → List X86.Effect → Prop}
    {s : X86.State} {tr : List X86.Effect}
    (h : SpecsX86.ModelStepReaches model envM oracle done s tr) :
    ∃ sf suf, done sf (tr ++ suf) := by
  induction h with
  | here hd => exact ⟨_, [], by simpa using hd⟩
  | step _ hprog _ ih =>
    rcases hprog with ⟨s', hs'⟩
    rcases ih s' hs' with ⟨sf, suf, hd⟩
    exact ⟨sf, _ ++ suf, by simpa [List.append_assoc] using hd⟩

/-- Monotonicity of `SpecsX86.DeclassReaches` in its postcondition. -/
theorem _root_.SpecsX86.DeclassReaches.mono {done₁ done₂ : X86.State → List X86.Effect → Prop}
    {leaks : List SpecsX86.Declass} {s : X86.State} {tr : List X86.Effect}
    (h : SpecsX86.DeclassReaches model envM oracle entryRsp sites splice done₁ leaks s tr)
    (himp : ∀ sf trf, done₁ sf trf → done₂ sf trf) :
    SpecsX86.DeclassReaches model envM oracle entryRsp sites splice done₂ leaks s tr := by
  induction h with
  | here hd => exact .here (himp _ _ hd)
  | stepNormal hrun hnoCut hprog _ ih => exact .stepNormal hrun hnoCut hprog ih
  | stepValue hrun hcut hact hprog _ ih => exact .stepValue hrun hcut hact hprog ih
  | stepBranch hrun hcut hfetch hbr hchk _ ih => exact .stepBranch hrun hcut hfetch hbr hchk ih

/-- Sequential composition of `SpecsX86.DeclassReaches` derivations, concatenating their consumed
    declassification lists `leaks₁ ++ leaks₂`. -/
theorem _root_.SpecsX86.DeclassReaches.bind {mid done : X86.State → List X86.Effect → Prop}
    {leaks₁ leaks₂ : List SpecsX86.Declass} {s : X86.State} {tr : List X86.Effect}
    (h1 : SpecsX86.DeclassReaches model envM oracle entryRsp sites splice mid leaks₁ s tr)
    (h2 : ∀ s' tr', mid s' tr' →
      SpecsX86.DeclassReaches model envM oracle entryRsp sites splice done leaks₂ s' tr') :
    SpecsX86.DeclassReaches model envM oracle entryRsp sites splice done (leaks₁ ++ leaks₂) s tr := by
  induction h1 with
  | here hd => exact h2 _ _ hd
  | stepNormal hrun hnoCut hprog _ ih => exact .stepNormal hrun hnoCut hprog ih
  | stepValue hrun hcut hact hprog _ ih => exact .stepValue hrun hcut hact hprog ih
  | stepBranch hrun hcut hfetch hbr hchk _ ih => exact .stepBranch hrun hcut hfetch hbr hchk ih

private theorem declassReaches_of_modelStepReaches_aux {done : X86.State → List X86.Effect → Prop}
    {s : X86.State} {tr : List X86.Effect}
    (h : SpecsX86.ModelStepReaches model envM oracle done s tr) :
    ∀ (pfx acc : List X86.Effect), tr = pfx ++ acc →
      (∀ sf suf, done sf (pfx ++ suf) → traceAvoidsSites sites suf) →
      SpecsX86.DeclassReaches model envM oracle entryRsp sites splice done [] s tr := by
  induction h with
  | here hd => intro _ _ _ _; exact .here hd
  | @step s tr hrun hprog hnext ih =>
    intro pfx acc htr havoid
    have hnoCut : sites.lookup s.rip = none := by
      rcases hprog with ⟨s', hs'⟩
      rcases modelStepReaches_exists_done (hnext s' hs') with ⟨sf, suf, hd⟩
      exact havoid sf _ (by simpa [htr, List.append_assoc] using hd) s.rip
        (List.mem_append_left suf
          (List.mem_append_right acc (leakageModel_stepEffects_pc_mem model envM.prog s s')))
    exact .stepNormal hrun hnoCut hprog fun s' hs' =>
      ih s' hs' pfx (acc ++ model.stepEffects envM.prog s s') (by simp [htr, List.append_assoc]) havoid

/-- Lift any `SpecsX86.ModelStepReaches` derivation whose newly emitted suffix after `pfx` avoids
    `sites` into a zero-leak `SpecsX86.DeclassReaches` derivation. -/
theorem _root_.SpecsX86.DeclassReaches.of_modelStepReaches_avoiding
    {done : X86.State → List X86.Effect → Prop} {s : X86.State} {pfx : List X86.Effect}
    (h : SpecsX86.ModelStepReaches model envM oracle done s pfx)
    (havoid : ∀ sf suf, done sf (pfx ++ suf) → traceAvoidsSites sites suf) :
    SpecsX86.DeclassReaches model envM oracle entryRsp sites splice done [] s pfx :=
  declassReaches_of_modelStepReaches_aux h pfx [] (by simp) havoid

/-- Lift any `SpecsX86.ModelStepReaches` derivation whose postcondition fixes
    `ctTrace? tr = some (t_pfx ++ t_suf)` from a prefix with `ctTrace? pfx = some t_pfx`, needing
    only `traceAvoidsSites sites t_suf`. -/
theorem _root_.SpecsX86.DeclassReaches.of_modelStepReaches_ctTrace_avoiding
    {done : X86.State → List X86.Effect → Prop} {s : X86.State}
    {pfx t_pfx t_suf : List X86.Effect}
    (hpfx : AsmCore.ctTrace? pfx = some t_pfx) (havoid : traceAvoidsSites sites t_suf)
    (hct : ∀ sf tr, done sf tr → AsmCore.ctTrace? tr = some (t_pfx ++ t_suf))
    (h : SpecsX86.ModelStepReaches model envM oracle done s pfx) :
    SpecsX86.DeclassReaches model envM oracle entryRsp sites splice done [] s pfx :=
  SpecsX86.DeclassReaches.of_modelStepReaches_avoiding h fun sf _ hd =>
    traceAvoidsSites_of_ctTrace? (ctTrace?_suffix_of_append hpfx (hct sf _ hd)) havoid

/-- Execute a single `.branch invert` cut at `cutPc` on x86-64 and continue with `hnext`. -/
theorem _root_.SpecsX86.DeclassReaches.branchCut {done : X86.State → List X86.Effect → Prop}
    {b : Bool} {rest : List SpecsX86.Declass} {s : X86.State} {tr : List X86.Effect}
    {cutPc : BitVec 64} {invert actual : Bool} {inst : Instr} {insnLen : Nat}
    {nextRip takenTarget : BitVec 64}
    (hrun : s.status = .Running) (hrip : s.rip = cutPc)
    (hcut : sites.lookup cutPc = some (.branch invert))
    (hfetch : envM.prog.fetchMem s.mem cutPc = some (inst, insnLen))
    (hbr : SpecsX86.condBranchInfo? s inst insnLen = some (actual, nextRip, takenTarget))
    (hchk : splice = false → actual = (b != invert))
    (hnext :
      let taken := b != invert
      let s' := s.setRip (if taken then takenTarget else nextRip)
      SpecsX86.DeclassReaches model envM oracle entryRsp sites splice done rest s'
        (tr ++ SpecsX86.forcedBranchEffects model s taken)) :
    SpecsX86.DeclassReaches model envM oracle entryRsp sites splice done (.bit b :: rest) s tr := by
  subst hrip; exact .stepBranch hrun hcut hfetch hbr hchk hnext

end ReachCombinators

/-! ### `AllocVmPub` Memory Congruence Helpers -/

theorem AllocVmPub.toMem_perm (vm : AllocVmPub) (a : BitVec 64) :
    vm.toMem.perm a = vm.perm a := by
  simp only [AllocVmPub.toMem, Mem.perm]
  cases vm.perm a <;> rfl

theorem AllocVmPub.toMem_isAnon_of_state {s : X86.State} {vm : AllocVmPub}
    (hvm : AllocVmPub.ofState s = vm) (a : BitVec 64) :
    vm.toMem.isAnon a = s.mem.isAnon a := by
  subst hvm
  simp only [AllocVmPub.toMem, AllocVmPub.ofState, AllocVmPub.ofMemOs, AsmCore.Mem.isAnon, Mem.perm]
  cases s.mem.cells a with
  | none => rfl
  | some p =>
    rcases p with ⟨op, b⟩
    cases op with
    | none => rfl
    | some pv => rfl

theorem AllocVmPub.toMem_perm_of_state {s : X86.State} {vm : AllocVmPub}
    (hvm : AllocVmPub.ofState s = vm) (a : BitVec 64) :
    vm.toMem.perm a = s.mem.perm a := by
  rw [vm.toMem_perm, ← hvm]; rfl

theorem AllocVmPub.rlimitAsExceeded_of_state {s : X86.State} {vm : AllocVmPub}
    (hvm : AllocVmPub.ofState s = vm) (addBytes : Nat) :
    s.os.rlimitAsExceeded addBytes = vm.rlimitAsExceeded addBytes := by
  subst hvm; rfl

theorem AllocVmPub.rlimitDataExceeded_of_state {s : X86.State} {vm : AllocVmPub}
    (hvm : AllocVmPub.ofState s = vm) (addBytes : Nat) :
    s.os.rlimitDataExceeded addBytes = vm.rlimitDataExceeded addBytes := by
  subst hvm; rfl

private theorem allPerm_congr_perm {m1 m2 : X86.Memory} (hp : ∀ a, m1.perm a = m2.perm a)
    (p : Option Perm → Bool) (addr : BitVec 64) :
    ∀ n, m1.allPerm p addr n = m2.allPerm p addr n
  | 0 => rfl
  | n + 1 => by
    simp only [Mem.allPerm, hp addr]
    exact congrArg _ (allPerm_congr_perm hp p (addr + 1#64) n)

private theorem allAnon_congr {m1 m2 : X86.Memory} (ha : ∀ a, m1.isAnon a = m2.isAnon a)
    (addr : BitVec 64) :
    ∀ n, m1.allAnon addr n = m2.allAnon addr n
  | 0 => rfl
  | n + 1 => by
    simp only [AsmCore.Mem.allAnon, ha addr]
    exact congrArg _ (allAnon_congr ha (addr + 1#64) n)

private theorem canMap_congr_perm {m1 m2 : X86.Memory} (hp : ∀ a, m1.perm a = m2.perm a)
    (addr : BitVec 64) (n : Nat) : m1.canMap addr n = m2.canMap addr n :=
  allPerm_congr_perm hp _ addr n

private theorem countPerm_congr_perm {m1 m2 : X86.Memory} (hp : ∀ a, m1.perm a = m2.perm a)
    (p : Option Perm → Bool) (addr : BitVec 64) :
    ∀ n, m1.countPerm p addr n = m2.countPerm p addr n
  | 0 => rfl
  | n + 1 => by
    simp only [AsmCore.Mem.countPerm, hp addr]
    exact congrArg _ (countPerm_congr_perm hp p (addr + 1#64) n)

private theorem countDataRw_congr_perm {m1 m2 : X86.Memory} (hp : ∀ a, m1.perm a = m2.perm a)
    (isStk : BitVec 64 → Bool) (addr : BitVec 64) :
    ∀ n, m1.countDataRw isStk addr n = m2.countDataRw isStk addr n
  | 0 => rfl
  | n + 1 => by
    simp only [AsmCore.Mem.countDataRw, hp addr]
    exact congrArg _ (countDataRw_congr_perm hp isStk (addr + 1#64) n)

private theorem countRw_congr_perm {m1 m2 : X86.Memory} (hp : ∀ a, m1.perm a = m2.perm a)
    (addr : BitVec 64) (n : Nat) : m1.countRw addr n = m2.countRw addr n :=
  countPerm_congr_perm hp _ addr n

theorem validMmapAddr_congr_perm {m1 m2 : X86.Memory}
    (hp : ∀ a, m1.perm a = m2.perm a) {base : BitVec 64} {size : Nat} :
    X86.ValidMmapAddr m1 base size ↔ X86.ValidMmapAddr m2 base size := by
  simp only [X86.ValidMmapAddr, AsmCore.ValidMmapAddr, canMap_congr_perm hp]

theorem validMmapAddr_toMem_iff {s : X86.State} {vm : AllocVmPub}
    (hvm : AllocVmPub.ofState s = vm) {base : BitVec 64} {size : Nat} :
    X86.ValidMmapAddr vm.toMem base size ↔ X86.ValidMmapAddr s.mem base size :=
  validMmapAddr_congr_perm (AllocVmPub.toMem_perm_of_state hvm)

private theorem unmapNonFrozen_perm (m : X86.Memory) (base : BitVec 64) (len : Nat) (a : BitVec 64) :
    (m.unmapNonFrozen base len).perm a =
      if (a - base).toNat < len && !(m.perm a).frozen then none else m.perm a := by
  by_cases h : ((a - base).toNat < len && !(m.perm a).frozen) = true
  · simp only [h, ↓reduceIte]
    have hcell : (m.unmapNonFrozen base len).cells a = none := by
      dsimp only [Mem.unmapNonFrozen]; simp only [h, ↓reduceIte]
    simp only [Mem.perm, hcell]
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    have hcell : (m.unmapNonFrozen base len).cells a = m.cells a := by
      dsimp only [Mem.unmapNonFrozen]; simp only [h, Bool.false_eq_true, ↓reduceIte]
    simp only [Mem.perm, hcell]

private theorem unmapNonFrozen_isAnon (m : X86.Memory) (base : BitVec 64) (len : Nat) (a : BitVec 64) :
    (m.unmapNonFrozen base len).isAnon a =
      if (a - base).toNat < len && !(m.perm a).frozen then false else m.isAnon a := by
  by_cases h : ((a - base).toNat < len && !(m.perm a).frozen) = true
  · simp only [h, ↓reduceIte]
    have hcell : (m.unmapNonFrozen base len).cells a = none := by
      dsimp only [Mem.unmapNonFrozen]; simp only [h, ↓reduceIte]
    simp only [AsmCore.Mem.isAnon, hcell]
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    have hcell : (m.unmapNonFrozen base len).cells a = m.cells a := by
      dsimp only [Mem.unmapNonFrozen]; simp only [h, Bool.false_eq_true, ↓reduceIte]
    simp only [AsmCore.Mem.isAnon, hcell]

private theorem mapZero_perm (m : X86.Memory) (base : BitVec 64) (len : Nat) (a : BitVec 64) :
    (m.mapZero base len).perm a =
      if (a - base).toNat < len && !(m.perm a).mapped then some Perm.rw else m.perm a := by
  by_cases h : ((a - base).toNat < len && !(m.perm a).mapped) = true
  · simp only [h, ↓reduceIte]
    have hcell : (m.mapZero base len).cells a = some (some (Perm.rw, VmMeta.defaultMeta), 0#8) := by
      dsimp only [Mem.mapZero]; simp only [h, ↓reduceIte]
    simp only [Mem.perm, hcell]
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    have hcell : (m.mapZero base len).cells a = m.cells a := by
      dsimp only [Mem.mapZero]; simp only [h, Bool.false_eq_true, ↓reduceIte]
    simp only [Mem.perm, hcell]

private theorem mapZero_isAnon (m : X86.Memory) (base : BitVec 64) (len : Nat) (a : BitVec 64) :
    (m.mapZero base len).isAnon a =
      if (a - base).toNat < len && !(m.perm a).mapped then true else m.isAnon a := by
  by_cases h : ((a - base).toNat < len && !(m.perm a).mapped) = true
  · simp only [h, ↓reduceIte]
    have hcell : (m.mapZero base len).cells a = some (some (Perm.rw, VmMeta.defaultMeta), 0#8) := by
      dsimp only [Mem.mapZero]; simp only [h, ↓reduceIte]
    simp only [AsmCore.Mem.isAnon, hcell, VmMeta.defaultMeta]
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    have hcell : (m.mapZero base len).cells a = m.cells a := by
      dsimp only [Mem.mapZero]; simp only [h, Bool.false_eq_true, ↓reduceIte]
    simp only [AsmCore.Mem.isAnon, hcell]

private theorem setPermNonFrozen_perm (m : X86.Memory) (base : BitVec 64) (len : Nat) (p : Perm)
    (a : BitVec 64) :
    (m.setPermNonFrozen base len p).perm a =
      if (a - base).toNat < len && (m.perm a).mapped && !(m.perm a).frozen then some p else m.perm a := by
  by_cases h : ((a - base).toNat < len && (m.perm a).mapped && !(m.perm a).frozen) = true
  · simp only [h, ↓reduceIte]
    have hcell : (m.setPermNonFrozen base len p).cells a =
        some (some (p, { lazyFree := m.isLazyFree a, anon := m.isAnon a }), m.read8 a) := by
      dsimp only [Mem.setPermNonFrozen]; simp only [h, ↓reduceIte]
    simp only [Mem.perm, hcell]
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    have hcell : (m.setPermNonFrozen base len p).cells a = m.cells a := by
      dsimp only [Mem.setPermNonFrozen]; simp only [h, Bool.false_eq_true, ↓reduceIte]
    simp only [Mem.perm, hcell]

private theorem setPermNonFrozen_isAnon (m : X86.Memory) (base : BitVec 64) (len : Nat) (p : Perm)
    (a : BitVec 64) :
    (m.setPermNonFrozen base len p).isAnon a = m.isAnon a := by
  by_cases h : ((a - base).toNat < len && (m.perm a).mapped && !(m.perm a).frozen) = true
  · have hcell : (m.setPermNonFrozen base len p).cells a =
        some (some (p, { lazyFree := m.isLazyFree a, anon := m.isAnon a }), m.read8 a) := by
      dsimp only [Mem.setPermNonFrozen]; simp only [h, ↓reduceIte]
    simp only [AsmCore.Mem.isAnon, hcell]
  · have hcell : (m.setPermNonFrozen base len p).cells a = m.cells a := by
      dsimp only [Mem.setPermNonFrozen]; simp only [h, Bool.false_eq_true, ↓reduceIte]
    simp only [AsmCore.Mem.isAnon, hcell]

private theorem remapRw_perm (m : X86.Memory) (oldBase : BitVec 64) (oldSize : Nat)
    (newBase : BitVec 64) (newSize : Nat) (a : BitVec 64) :
    (m.remapRw oldBase oldSize newBase newSize).perm a =
      if (m.perm a).frozen then m.perm a
      else if (a - newBase).toNat < newSize then some Perm.rw
      else if (a - oldBase).toNat < oldSize then none
      else m.perm a := by
  by_cases hf : (m.perm a).frozen = true
  · simp only [hf, ↓reduceIte]
    have hcell : (m.remapRw oldBase oldSize newBase newSize).cells a = m.cells a := by
      dsimp only [Mem.remapRw]; simp only [hf, ↓reduceIte]
    simp only [Mem.perm, hcell]
  · simp only [hf, Bool.false_eq_true, ↓reduceIte]
    by_cases hn : (a - newBase).toNat < newSize
    · simp only [hn, ↓reduceIte]
      have hcell : (m.remapRw oldBase oldSize newBase newSize).cells a =
          some (some (Perm.rw,
            if (a - newBase).toNat < oldSize then
              { lazyFree := m.isLazyFree (oldBase + BitVec.ofNat 64 (a - newBase).toNat),
                anon := m.isAnon (oldBase + BitVec.ofNat 64 (a - newBase).toNat) }
            else {}),
            if (a - newBase).toNat < oldSize then
              m.read8 (oldBase + BitVec.ofNat 64 (a - newBase).toNat)
            else 0#8) := by
        dsimp only [Mem.remapRw]; simp only [hf, Bool.false_eq_true, hn, ↓reduceIte]
      simp only [Mem.perm, hcell]
    · simp only [hn, ↓reduceIte]
      by_cases ho : (a - oldBase).toNat < oldSize
      · simp only [ho, ↓reduceIte]
        have hcell : (m.remapRw oldBase oldSize newBase newSize).cells a = none := by
          dsimp only [Mem.remapRw]; simp only [hf, Bool.false_eq_true, hn, ho, ↓reduceIte]
        simp only [Mem.perm, hcell]
      · simp only [ho, ↓reduceIte]
        have hcell : (m.remapRw oldBase oldSize newBase newSize).cells a = m.cells a := by
          dsimp only [Mem.remapRw]; simp only [hf, Bool.false_eq_true, hn, ho, ↓reduceIte]
        simp only [Mem.perm, hcell]

private theorem remapRw_isAnon (m : X86.Memory) (oldBase : BitVec 64) (oldSize : Nat)
    (newBase : BitVec 64) (newSize : Nat) (a : BitVec 64) :
    (m.remapRw oldBase oldSize newBase newSize).isAnon a =
      if (m.perm a).frozen then m.isAnon a
      else if (a - newBase).toNat < newSize then
        if (a - newBase).toNat < oldSize then
          m.isAnon (oldBase + BitVec.ofNat 64 (a - newBase).toNat)
        else true
      else if (a - oldBase).toNat < oldSize then false
      else m.isAnon a := by
  by_cases hf : (m.perm a).frozen = true
  · simp only [hf, ↓reduceIte]
    have hcell : (m.remapRw oldBase oldSize newBase newSize).cells a = m.cells a := by
      dsimp only [Mem.remapRw]; simp only [hf, ↓reduceIte]
    simp only [AsmCore.Mem.isAnon, hcell]
  · simp only [hf, Bool.false_eq_true, ↓reduceIte]
    by_cases hn : (a - newBase).toNat < newSize
    · simp only [hn, ↓reduceIte]
      by_cases hi : (a - newBase).toNat < oldSize
      · simp only [hi, ↓reduceIte]
        have hcell : (m.remapRw oldBase oldSize newBase newSize).cells a =
            some (some (Perm.rw,
              { lazyFree := m.isLazyFree (oldBase + BitVec.ofNat 64 (a - newBase).toNat),
                anon := m.isAnon (oldBase + BitVec.ofNat 64 (a - newBase).toNat) }),
              m.read8 (oldBase + BitVec.ofNat 64 (a - newBase).toNat)) := by
          dsimp only [Mem.remapRw]; simp only [hf, Bool.false_eq_true, hn, hi, ↓reduceIte]
        simp only [AsmCore.Mem.isAnon, hcell]
      · simp only [hi, ↓reduceIte]
        have hcell : (m.remapRw oldBase oldSize newBase newSize).cells a =
            some (some (Perm.rw, {}), 0#8) := by
          dsimp only [Mem.remapRw]; simp only [hf, Bool.false_eq_true, hn, hi, ↓reduceIte]
        simp only [AsmCore.Mem.isAnon, hcell]
    · simp only [hn, ↓reduceIte]
      by_cases ho : (a - oldBase).toNat < oldSize
      · simp only [ho, ↓reduceIte]
        have hcell : (m.remapRw oldBase oldSize newBase newSize).cells a = none := by
          dsimp only [Mem.remapRw]; simp only [hf, Bool.false_eq_true, hn, ho, ↓reduceIte]
        simp only [AsmCore.Mem.isAnon, hcell]
      · simp only [ho, ↓reduceIte]
        have hcell : (m.remapRw oldBase oldSize newBase newSize).cells a = m.cells a := by
          dsimp only [Mem.remapRw]; simp only [hf, Bool.false_eq_true, hn, ho, ↓reduceIte]
        simp only [AsmCore.Mem.isAnon, hcell]

theorem validMmapAddr_unmap_toMem_iff {s : X86.State} {vm : AllocVmPub}
    (hvm : AllocVmPub.ofState s = vm) {oldBase : BitVec 64} {oldSize : Nat}
    {base : BitVec 64} {size : Nat} :
    X86.ValidMmapAddr (vm.toMem.unmapNonFrozen oldBase oldSize) base size ↔
      X86.ValidMmapAddr (s.mem.unmapNonFrozen oldBase oldSize) base size :=
  validMmapAddr_congr_perm fun a => by
    simp only [unmapNonFrozen_perm, AllocVmPub.toMem_perm_of_state hvm]

/-! ### Preservation of `perm`, `isAnon`, `KeepsFrozen`, `os`, `fsBase`, & `gsBase` Across Every Non-`SYSCALL` Instruction -/

private theorem keepsFrozen_iff_cells {m m' : X86.Memory} :
    m.KeepsFrozen m' ↔ (∀ a, (m.perm a).frozen = true → m'.cells a = m.cells a) := by
  constructor
  · intro h a hf
    obtain ⟨hr, hp, hvm⟩ := h a hf
    cases hc : m.cells a with
    | none => simp [Mem.perm, hc] at hf
    | some p =>
      rcases p with ⟨op, b⟩
      cases op with
      | none => simp [Mem.perm, hc] at hf
      | some pv =>
        cases hc' : m'.cells a with
        | none => simp only [Mem.perm, hc, hc'] at hp; cases hp
        | some p' =>
          rcases p' with ⟨op', b'⟩
          cases op' with
          | none => simp only [Mem.perm, hc, hc'] at hp; cases hp
          | some pv' =>
            simp only [Mem.read8, hc, hc'] at hr
            simp only [Mem.perm, hc, hc', Option.some.injEq] at hp
            simp only [Mem.vmMeta, hc, hc', Option.some.injEq] at hvm
            rcases pv with ⟨pm, vm⟩
            rcases pv' with ⟨pm', vm'⟩
            subst hr; subst hp; subst hvm; rfl
  · intro h a hf
    have hc := h a hf
    exact ⟨by simp only [Mem.read8, hc], by simp only [Mem.perm, hc], by simp only [Mem.vmMeta, hc]⟩

private def MemPresVm (m m' : X86.Memory) : Prop :=
  (∀ a, m'.perm a = m.perm a) ∧ (∀ a, m'.isAnon a = m.isAnon a) ∧ m.KeepsFrozen m'

private theorem keepsFrozen_refl (m : X86.Memory) : m.KeepsFrozen m :=
  fun _ _ => ⟨rfl, rfl, rfl⟩

private theorem keepsFrozen_trans {m1 m2 m3 : X86.Memory}
    (h1 : m1.KeepsFrozen m2) (h2 : m2.KeepsFrozen m3) : m1.KeepsFrozen m3 := by
  intro a hf
  obtain ⟨hr1, hp1, hvm1⟩ := h1 a hf
  have hf2 : (m2.perm a).frozen = true := by rw [hp1]; exact hf
  obtain ⟨hr2, hp2, hvm2⟩ := h2 a hf2
  exact ⟨hr2.trans hr1, hp2.trans hp1, hvm2.trans hvm1⟩

private theorem memPresVm_refl (m : X86.Memory) : MemPresVm m m :=
  ⟨fun _ => rfl, fun _ => rfl, keepsFrozen_refl m⟩

private theorem memPresVm_trans {m1 m2 m3 : X86.Memory}
    (h1 : MemPresVm m1 m2) (h2 : MemPresVm m2 m3) : MemPresVm m1 m3 :=
  ⟨fun a => (h2.1 a).trans (h1.1 a),
   fun a => (h2.2.1 a).trans (h1.2.1 a),
   keepsFrozen_trans h1.2.2 h2.2.2⟩

private theorem write8_memPresVm_of_nonFrozen {m : X86.Memory} {addr : BitVec 64} {v : BitVec 8}
    (hnf : (m.perm addr).frozen = false) :
    MemPresVm m (m.write8 addr v) :=
  ⟨AtomSep.LinuxMem.write8_perm m addr v,
   AtomSep.LinuxMem.write8_anon m addr v,
   keepsFrozen_iff_cells.mpr (AtomSep.LinuxMem.write8_keepsFrozen v hnf)⟩

private theorem memPresVm_write8_step {m0 m1 : X86.Memory} {addr : BitVec 64} {v : BitVec 8}
    (h : MemPresVm m0 m1) (hnf : (m0.perm addr).frozen = false) :
    MemPresVm m0 (m1.write8 addr v) :=
  memPresVm_trans h (write8_memPresVm_of_nonFrozen (by rw [h.1]; exact hnf))

private theorem canWrite_perm_nonFrozen {m : X86.Memory} {va : BitVec 64} {n i : Nat}
    (hcw : m.canWrite va n = true) (hi : i < n) :
    (m.perm (va + BitVec.ofNat 64 i)).frozen = false := by
  have haux : ∀ (b : BitVec 64) (k j : Nat), j < k → m.canWrite b k = true →
      (m.perm (b + BitVec.ofNat 64 j)).frozen = false := by
    intro b k; induction k generalizing b with
    | zero => intro _ hj; exact absurd hj (Nat.not_lt_zero _)
    | succ r ih =>
      intro j hj hc
      simp only [Mem.canWrite, Mem.allPerm, Bool.and_eq_true, Bool.not_eq_true'] at hc
      cases j with
      | zero =>
        simp only [BitVec.add_zero]
        cases hp : m.perm b with
        | none => rfl
        | some pm => rw [hp] at hc; simp [Option.frozen, Perm.frozen, hc.1.1]
      | succ j' =>
        have h1 := ih (b + 1#64) j' (by omega) hc.2
        have hadd : (b + 1#64) + BitVec.ofNat 64 j' = b + BitVec.ofNat 64 (j' + 1) := by
          rw [BitVec.add_assoc]; congr 1; rw [BitVec.add_comm]; exact (BitVec.ofNat_add j' 1).symm
        rwa [hadd] at h1
  exact haux va n i hi hcw

private theorem write16_memPresVm_of_canWrite {m : X86.Memory} {va : BitVec 64} {v : BitVec 16}
    (hcw : m.canWrite va 2 = true) : MemPresVm m (m.write16 va v) := by
  have h0 : (m.perm (va + 0#64)).frozen = false := canWrite_perm_nonFrozen hcw (by omega : 0 < 2)
  have h1 : (m.perm (va + 1#64)).frozen = false := canWrite_perm_nonFrozen hcw (by omega : 1 < 2)
  unfold Mem.write16
  exact memPresVm_write8_step (write8_memPresVm_of_nonFrozen h0) h1

private theorem write32_memPresVm_of_canWrite {m : X86.Memory} {va : BitVec 64} {v : BitVec 32}
    (hcw : m.canWrite va 4 = true) : MemPresVm m (m.write32 va v) := by
  have hstep : ∀ i < 4, (m.perm (va + BitVec.ofNat 64 i)).frozen = false :=
    fun i hi => canWrite_perm_nonFrozen hcw hi
  have h0 : (m.perm (va + 0#64)).frozen = false := hstep 0 (by omega)
  have h1 : (m.perm (va + 1#64)).frozen = false := hstep 1 (by omega)
  have h2 : (m.perm (va + 2#64)).frozen = false := hstep 2 (by omega)
  have h3 : (m.perm (va + 3#64)).frozen = false := hstep 3 (by omega)
  unfold Mem.write32
  exact memPresVm_write8_step
    (memPresVm_write8_step
      (memPresVm_write8_step (write8_memPresVm_of_nonFrozen h0) h1) h2) h3

private theorem write64_memPresVm_of_canWrite {m : X86.Memory} {va : BitVec 64} {v : BitVec 64}
    (hcw : m.canWrite va 8 = true) : MemPresVm m (m.write64 va v) := by
  have hstep : ∀ i < 8, (m.perm (va + BitVec.ofNat 64 i)).frozen = false :=
    fun i hi => canWrite_perm_nonFrozen hcw hi
  have h0 : (m.perm (va + 0#64)).frozen = false := hstep 0 (by omega)
  have h1 : (m.perm (va + 1#64)).frozen = false := hstep 1 (by omega)
  have h2 : (m.perm (va + 2#64)).frozen = false := hstep 2 (by omega)
  have h3 : (m.perm (va + 3#64)).frozen = false := hstep 3 (by omega)
  have h4 : (m.perm (va + 4#64)).frozen = false := hstep 4 (by omega)
  have h5 : (m.perm (va + 5#64)).frozen = false := hstep 5 (by omega)
  have h6 : (m.perm (va + 6#64)).frozen = false := hstep 6 (by omega)
  have h7 : (m.perm (va + 7#64)).frozen = false := hstep 7 (by omega)
  unfold Mem.write64
  exact memPresVm_write8_step
    (memPresVm_write8_step
      (memPresVm_write8_step
        (memPresVm_write8_step
          (memPresVm_write8_step
            (memPresVm_write8_step
              (memPresVm_write8_step (write8_memPresVm_of_nonFrozen h0) h1) h2) h3) h4) h5) h6) h7

private theorem write128_memPresVm_of_canWrite {m : X86.Memory} {va : BitVec 64} {v : BitVec 128}
    (hcw : m.canWrite va 16 = true) : MemPresVm m (m.write128 va v) := by
  have hcwLo : m.canWrite va 8 = true := by
    simp only [Mem.canWrite, Mem.allPerm, Bool.and_eq_true] at hcw ⊢
    exact ⟨hcw.1, hcw.2.1, hcw.2.2.1, hcw.2.2.2.1, hcw.2.2.2.2.1, hcw.2.2.2.2.2.1,
      hcw.2.2.2.2.2.2.1, hcw.2.2.2.2.2.2.2.1, trivial⟩
  have hcwHi : m.canWrite (va + 8#64) 8 = true := by
    have hsplit : ∀ (b : BitVec 64) (n1 n2 : Nat),
        m.allPerm (fun p => p.w && !p.x) b (n1 + n2) = true →
        m.allPerm (fun p => p.w && !p.x) (b + BitVec.ofNat 64 n1) n2 = true := by
      intro b n1; induction n1 generalizing b with
      | zero => intro _ h; simpa using h
      | succ k ih =>
        intro n2 h
        rw [Nat.succ_add] at h
        simp only [Mem.allPerm, Bool.and_eq_true] at h
        have h1 := ih (b + 1#64) n2 h.2
        have hadd : (b + 1#64) + BitVec.ofNat 64 k = b + BitVec.ofNat 64 (k + 1) := by
          rw [BitVec.add_assoc]; congr 1; rw [BitVec.add_comm]; exact (BitVec.ofNat_add k 1).symm
        rwa [hadd] at h1
    exact hsplit va 8 8 hcw
  have h1 := write64_memPresVm_of_canWrite (v := v.extractLsb' 0 64) hcwLo
  have hcwHi' : (m.write64 va (v.extractLsb' 0 64)).canWrite (va + 8#64) 8 = true := by
    unfold Mem.canWrite
    rw [allPerm_congr_perm h1.1]; exact hcwHi
  unfold Mem.write128
  exact memPresVm_trans h1 (write64_memPresVm_of_canWrite hcwHi')

private theorem writeOpSize_memPresVm {m m' : X86.Memory} {sz : OpSize} {va v : BitVec 64}
    (h : X86.writeOpSize m sz va v = some m') : MemPresVm m m' := by
  unfold X86.writeOpSize at h
  cases hcw : m.canWrite va sz.bytes with
  | false => simp [hcw] at h
  | true =>
    simp only [hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
    subst h
    cases sz with
    | B8 =>
      exact write8_memPresVm_of_nonFrozen (by simpa using canWrite_perm_nonFrozen hcw (by decide : 0 < 1))
    | W16 => exact write16_memPresVm_of_canWrite hcw
    | D32 => exact write32_memPresVm_of_canWrite hcw
    | Q64 => exact write64_memPresVm_of_canWrite hcw

private theorem allPerm_split {m : X86.Memory} {P : Option AsmCore.Perm → Bool}
    (b : BitVec 64) (n1 n2 : Nat)
    (h : m.allPerm P b (n1 + n2) = true) :
    m.allPerm P b n1 = true ∧ m.allPerm P (b + BitVec.ofNat 64 n1) n2 = true := by
  induction n1 generalizing b with
  | zero => simpa [Mem.allPerm] using h
  | succ k ih =>
    rw [Nat.succ_add] at h
    simp only [Mem.allPerm, Bool.and_eq_true] at h ⊢
    obtain ⟨h1, h2⟩ := ih (b + 1#64) h.2
    have hadd : (b + 1#64) + BitVec.ofNat 64 k = b + BitVec.ofNat 64 (k + 1) := by
      rw [BitVec.add_assoc]; congr 1; rw [BitVec.add_comm]; exact (BitVec.ofNat_add k 1).symm
    exact ⟨⟨h.1, h1⟩, hadd ▸ h2⟩

private theorem writeMem128_memPresVm {m m' : X86.Memory} {va : BitVec 64} {v : BitVec 128}
    {al : Bool} (h : X86.writeMem128 m va v al = .ok m') : MemPresVm m m' := by
  unfold X86.writeMem128 at h
  split at h
  · cases h
  · cases hcw : m.canWrite va 16 with
    | false => simp [hcw] at h
    | true =>
      simp only [hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h
      subst h
      exact write128_memPresVm_of_canWrite hcw

private theorem writeMem256_memPresVm {m m' : X86.Memory} {va : BitVec 64} {v : BitVec 256}
    {al : Bool} (h : X86.writeMem256 m va v al = .ok m') : MemPresVm m m' := by
  unfold X86.writeMem256 at h
  split at h
  · cases h
  · cases hcw : m.canWrite va 32 with
    | false => simp [hcw] at h
    | true =>
      simp only [hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h
      subst h
      obtain ⟨hcwLo, hcwHi⟩ := allPerm_split va 16 16 hcw
      have h1 := write128_memPresVm_of_canWrite (v := v.extractLsb' 0 128) hcwLo
      have hcwHi' : (m.write128 va (v.extractLsb' 0 128)).canWrite (va + 16#64) 16 = true := by
        unfold Mem.canWrite
        rw [allPerm_congr_perm h1.1]; exact hcwHi
      exact memPresVm_trans h1 (write128_memPresVm_of_canWrite hcwHi')

private theorem writeMem512_memPresVm {m m' : X86.Memory} {va : BitVec 64} {v : BitVec 512}
    {al : Bool} (h : X86.writeMem512 m va v al = .ok m') : MemPresVm m m' := by
  unfold X86.writeMem512 at h
  split at h
  · cases h
  · cases hcw : m.canWrite va 64 with
    | false => simp [hcw] at h
    | true =>
      simp only [hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h
      subst h
      obtain ⟨hcw0, hcwRest1⟩ := allPerm_split va 16 48 hcw
      obtain ⟨hcw1, hcwRest2⟩ := allPerm_split (va + 16#64) 16 32 hcwRest1
      obtain ⟨hcw2, hcw3⟩ := allPerm_split ((va + 16#64) + 16#64) 16 16 hcwRest2
      have ha32 : (va + 16#64) + 16#64 = va + 32#64 := by bv_omega
      have ha48 : ((va + 16#64) + 16#64) + 16#64 = va + 48#64 := by bv_omega
      rw [ha32] at hcw2
      rw [ha48] at hcw3
      have h0 := write128_memPresVm_of_canWrite (v := v.extractLsb' 0 128) hcw0
      have hcw1' : (m.write128 va (v.extractLsb' 0 128)).canWrite (va + 16#64) 16 = true := by
        unfold Mem.canWrite; rw [allPerm_congr_perm h0.1]; exact hcw1
      have h1 := memPresVm_trans h0 (write128_memPresVm_of_canWrite (v := v.extractLsb' 128 128) hcw1')
      have hcw2' : ((m.write128 va (v.extractLsb' 0 128)).write128 (va + 16#64)
          (v.extractLsb' 128 128)).canWrite (va + 32#64) 16 = true := by
        unfold Mem.canWrite; rw [allPerm_congr_perm h1.1]; exact hcw2
      have h2 := memPresVm_trans h1 (write128_memPresVm_of_canWrite (v := v.extractLsb' 256 128) hcw2')
      have hcw3' : (((m.write128 va (v.extractLsb' 0 128)).write128 (va + 16#64)
          (v.extractLsb' 128 128)).write128 (va + 32#64)
          (v.extractLsb' 256 128)).canWrite (va + 48#64) 16 = true := by
        unfold Mem.canWrite; rw [allPerm_congr_perm h2.1]; exact hcw3
      exact memPresVm_trans h2 (write128_memPresVm_of_canWrite hcw3')

private theorem writeMemContig512_memPresVm {m m' : X86.Memory} {va : BitVec 64} {nBytes : Nat}
    {v : BitVec 512} (h : X86.writeMemContig512 m va nBytes v = .ok m') : MemPresVm m m' := by
  unfold X86.writeMemContig512 at h
  split at h
  · exact writeMem128_memPresVm h
  · exact writeMem256_memPresVm h
  · exact writeMem512_memPresVm h
  · cases h

private theorem evexWriteMaskedMem_memPresVm {nBytes : Nat} {elem : SseElemSize} {mask : EvexMask}
    {reqAl : Bool} {alMask : BitVec 64} {addr : MemAddr} {val : BitVec 512} {len : Nat}
    {s : X86.State} {m' : X86.Memory}
    (h : X86.evexWriteMaskedMem nBytes elem mask reqAl alMask addr val len s = .ok m') :
    MemPresVm s.mem m' := by
  unfold X86.evexWriteMaskedMem at h
  dsimp only [] at h
  split at h
  · cases h
  · split at h
    · exact writeMemContig512_memPresVm h
    · have hgo : ∀ (k i : Nat) (mem m1 : X86.Memory),
          nBytes / elem.bytes - i ≤ k →
          X86.evexWriteMaskedMem.go elem val (X86.evalAddr s addr len) (nBytes / elem.bytes)
            elem.bits (s.readKMask mask.mask) i mem = .ok m1 →
          MemPresVm mem m1 := by
        intro k
        induction k with
        | zero =>
          intro i mem m1 hk hres
          unfold X86.evexWriteMaskedMem.go at hres
          split at hres
          · omega
          · injection hres with hm; subst hm; exact memPresVm_refl mem
        | succ k ih =>
          intro i mem m1 hk hres
          unfold X86.evexWriteMaskedMem.go at hres
          split at hres
          · split at hres
            · dsimp only [] at hres
              split at hres
              · rename_i mNext hw
                exact memPresVm_trans (writeOpSize_memPresVm hw) (ih (i + 1) mNext m1 (by omega) hres)
              · cases hres
            · exact ih (i + 1) mem m1 (by omega) hres
          · injection hres with hm; subst hm; exact memPresVm_refl mem
      exact hgo (nBytes / elem.bytes) 0 s.mem m' (Nat.le_refl _) h

private theorem writeVexWidth_mem_eq (w : VexWidth) (r : XmmReg) (v : BitVec 256) (s : X86.State) :
    (X86.writeVexWidth w r v s).mem = s.mem := by cases w <;> rfl

private theorem writeVexWidth_os_eq (w : VexWidth) (r : XmmReg) (v : BitVec 256) (s : X86.State) :
    (X86.writeVexWidth w r v s).os = s.os := by cases w <;> rfl

private theorem writeVexWidth_fsBase_eq (w : VexWidth) (r : XmmReg) (v : BitVec 256) (s : X86.State) :
    (X86.writeVexWidth w r v s).fsBase = s.fsBase := by cases w <;> rfl

private theorem writeVexWidth_gsBase_eq (w : VexWidth) (r : XmmReg) (v : BitVec 256) (s : X86.State) :
    (X86.writeVexWidth w r v s).gsBase = s.gsBase := by cases w <;> rfl

@[local simp] private theorem writeKMask_mem_eq (s : X86.State) (k : KMaskReg) (v : BitVec 64) :
    (s.writeKMask k v).mem = s.mem := rfl
@[local simp] private theorem writeKMask_os_eq (s : X86.State) (k : KMaskReg) (v : BitVec 64) :
    (s.writeKMask k v).os = s.os := rfl
@[local simp] private theorem writeKMask_fsBase_eq (s : X86.State) (k : KMaskReg) (v : BitVec 64) :
    (s.writeKMask k v).fsBase = s.fsBase := rfl
@[local simp] private theorem writeKMask_gsBase_eq (s : X86.State) (k : KMaskReg) (v : BitVec 64) :
    (s.writeKMask k v).gsBase = s.gsBase := rfl
@[local simp] private theorem writeZmm_mem_eq (s : X86.State) (r : ZmmReg) (v : BitVec 512) :
    (s.writeZmm r v).mem = s.mem := by unfold CpuState.writeZmm; cases r.toXmm? <;> rfl
@[local simp] private theorem writeZmm_os_eq (s : X86.State) (r : ZmmReg) (v : BitVec 512) :
    (s.writeZmm r v).os = s.os := by unfold CpuState.writeZmm; cases r.toXmm? <;> rfl
@[local simp] private theorem writeZmm_fsBase_eq (s : X86.State) (r : ZmmReg) (v : BitVec 512) :
    (s.writeZmm r v).fsBase = s.fsBase := by unfold CpuState.writeZmm; cases r.toXmm? <;> rfl
@[local simp] private theorem writeZmm_gsBase_eq (s : X86.State) (r : ZmmReg) (v : BitVec 512) :
    (s.writeZmm r v).gsBase = s.gsBase := by unfold CpuState.writeZmm; cases r.toXmm? <;> rfl
@[local simp] private theorem writeZmmWidth_mem_eq (w : VecWidth) (r : ZmmReg) (v : BitVec 512) (s : X86.State) :
    (X86.writeZmmWidth w r v s).mem = s.mem := by cases w <;> simp [X86.writeZmmWidth]
@[local simp] private theorem writeZmmWidth_os_eq (w : VecWidth) (r : ZmmReg) (v : BitVec 512) (s : X86.State) :
    (X86.writeZmmWidth w r v s).os = s.os := by cases w <;> simp [X86.writeZmmWidth]
@[local simp] private theorem writeZmmWidth_fsBase_eq (w : VecWidth) (r : ZmmReg) (v : BitVec 512) (s : X86.State) :
    (X86.writeZmmWidth w r v s).fsBase = s.fsBase := by cases w <;> simp [X86.writeZmmWidth]
@[local simp] private theorem writeZmmWidth_gsBase_eq (w : VecWidth) (r : ZmmReg) (v : BitVec 512) (s : X86.State) :
    (X86.writeZmmWidth w r v s).gsBase = s.gsBase := by cases w <;> simp [X86.writeZmmWidth]

private def PresVm (s s' : X86.State) : Prop :=
  MemPresVm s.mem s'.mem ∧ s'.os = s.os ∧ s'.fsBase = s.fsBase ∧ s'.gsBase = s.gsBase

private theorem presVm_refl (s : X86.State) : PresVm s s :=
  ⟨memPresVm_refl s.mem, rfl, rfl, rfl⟩

private theorem presVm_trans {s1 s2 s3 : X86.State} (h1 : PresVm s1 s2) (h2 : PresVm s2 s3) :
    PresVm s1 s3 :=
  ⟨memPresVm_trans h1.1 h2.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩

private theorem presVm_of_fields {s s' : X86.State}
    (hm : MemPresVm s.mem s'.mem) (ho : s'.os = s.os)
    (hfs : s'.fsBase = s.fsBase) (hgs : s'.gsBase = s.gsBase) : PresVm s s' :=
  ⟨hm, ho, hfs, hgs⟩

private theorem evalVexMaskmovStore_presVm (w : VexWidth) (kind : VexMaskmovKind)
    (addr : MemAddr) (mask src : XmmReg) (len : Nat) (s : X86.State) :
    PresVm s (X86.evalVexMaskmovStore w kind addr mask src len s).state := by
  unfold X86.evalVexMaskmovStore
  split
  · exact presVm_refl s
  · dsimp only []
    have hgo : ∀ (k i : Nat) (mem m' : X86.Memory),
        w.bytes / kind.elemBytes - i ≤ k →
        X86.evalVexMaskmovStore.go (X86.evalAddr s addr len) (X86.readVexReg w mask s)
          (X86.readVexReg w src s) kind.elemBytes (kind.elemBytes * 8)
          (if kind.elemBytes == 4 then OpSize.D32 else OpSize.Q64)
          (w.bytes / kind.elemBytes) i mem = .ok m' →
        MemPresVm mem m' := by
      intro k
      induction k with
      | zero =>
        intro i mem m' hk hres
        unfold X86.evalVexMaskmovStore.go at hres
        split at hres
        · omega
        · injection hres with hm; subst hm; exact memPresVm_refl mem
      | succ k ih =>
        intro i mem m' hk hres
        unfold X86.evalVexMaskmovStore.go at hres
        split at hres
        · split at hres
          · dsimp only [] at hres
            split at hres
            · cases hres
            · rename_i m1 hw
              exact memPresVm_trans (writeOpSize_memPresVm hw) (ih (i + 1) m1 m' (by omega) hres)
          · exact ih (i + 1) mem m' (by omega) hres
        · injection hres with hm; subst hm; exact memPresVm_refl mem
    split
    · exact presVm_refl s
    · rename_i m' hres
      exact presVm_of_fields (hgo (w.bytes / kind.elemBytes) 0 s.mem m' (Nat.le_refl _) hres) rfl rfl rfl

@[local simp] private theorem writeRegSize_mem (s : X86.State) (sz : OpSize) (r : Reg64) (v : BitVec 64) :
    (s.writeRegSize sz r v).mem = s.mem := by cases sz <;> rfl
@[local simp] private theorem writeRegSize_os (s : X86.State) (sz : OpSize) (r : Reg64) (v : BitVec 64) :
    (s.writeRegSize sz r v).os = s.os := by cases sz <;> rfl
@[local simp] private theorem writeRegSize_fsBase (s : X86.State) (sz : OpSize) (r : Reg64) (v : BitVec 64) :
    (s.writeRegSize sz r v).fsBase = s.fsBase := by cases sz <;> rfl
@[local simp] private theorem writeRegSize_gsBase (s : X86.State) (sz : OpSize) (r : Reg64) (v : BitVec 64) :
    (s.writeRegSize sz r v).gsBase = s.gsBase := by cases sz <;> rfl
@[local simp] private theorem evalResult_pure_state (s : X86.State) : (EvalResult.pure s).state = s := rfl
@[local simp] private theorem evalResult_fault_state (s : X86.State) (msg : String) :
    (EvalResult.fault s msg).state = s.fault msg := rfl
@[local simp] private theorem setRip_mem (s : X86.State) (v : BitVec 64) : (s.setRip v).mem = s.mem := rfl
@[local simp] private theorem setRip_os (s : X86.State) (v : BitVec 64) : (s.setRip v).os = s.os := rfl
@[local simp] private theorem setRip_fsBase (s : X86.State) (v : BitVec 64) : (s.setRip v).fsBase = s.fsBase := rfl
@[local simp] private theorem setRip_gsBase (s : X86.State) (v : BitVec 64) : (s.setRip v).gsBase = s.gsBase := rfl
@[local simp] private theorem setRFlags_mem (s : X86.State) (f : RFlags) : (s.setRFlags f).mem = s.mem := rfl
@[local simp] private theorem setRFlags_os (s : X86.State) (f : RFlags) : (s.setRFlags f).os = s.os := rfl
@[local simp] private theorem setRFlags_fsBase (s : X86.State) (f : RFlags) : (s.setRFlags f).fsBase = s.fsBase := rfl
@[local simp] private theorem setRFlags_gsBase (s : X86.State) (f : RFlags) : (s.setRFlags f).gsBase = s.gsBase := rfl
@[local simp] private theorem writeReg64_mem (s : X86.State) (r : Reg64) (v : BitVec 64) :
    (s.writeReg64 r v).mem = s.mem := rfl
@[local simp] private theorem writeReg64_os (s : X86.State) (r : Reg64) (v : BitVec 64) :
    (s.writeReg64 r v).os = s.os := rfl
@[local simp] private theorem writeReg64_fsBase (s : X86.State) (r : Reg64) (v : BitVec 64) :
    (s.writeReg64 r v).fsBase = s.fsBase := rfl
@[local simp] private theorem writeReg64_gsBase (s : X86.State) (r : Reg64) (v : BitVec 64) :
    (s.writeReg64 r v).gsBase = s.gsBase := rfl
@[local simp] private theorem writeReg32_mem (s : X86.State) (r : Reg64) (v : BitVec 32) :
    (s.writeReg32 r v).mem = s.mem := rfl
@[local simp] private theorem writeReg32_os (s : X86.State) (r : Reg64) (v : BitVec 32) :
    (s.writeReg32 r v).os = s.os := rfl
@[local simp] private theorem writeReg32_fsBase (s : X86.State) (r : Reg64) (v : BitVec 32) :
    (s.writeReg32 r v).fsBase = s.fsBase := rfl
@[local simp] private theorem writeReg32_gsBase (s : X86.State) (r : Reg64) (v : BitVec 32) :
    (s.writeReg32 r v).gsBase = s.gsBase := rfl
@[local simp] private theorem writeReg8_mem (s : X86.State) (r : Reg8) (v : BitVec 8) :
    (s.writeReg8 r v).mem = s.mem := rfl
@[local simp] private theorem writeReg8_os (s : X86.State) (r : Reg8) (v : BitVec 8) :
    (s.writeReg8 r v).os = s.os := rfl
@[local simp] private theorem writeReg8_fsBase (s : X86.State) (r : Reg8) (v : BitVec 8) :
    (s.writeReg8 r v).fsBase = s.fsBase := rfl
@[local simp] private theorem writeReg8_gsBase (s : X86.State) (r : Reg8) (v : BitVec 8) :
    (s.writeReg8 r v).gsBase = s.gsBase := rfl
@[local simp] private theorem fault_mem (s : X86.State) (msg : String) : (s.fault msg).mem = s.mem := rfl
@[local simp] private theorem fault_os (s : X86.State) (msg : String) : (s.fault msg).os = s.os := rfl
@[local simp] private theorem fault_fsBase (s : X86.State) (msg : String) : (s.fault msg).fsBase = s.fsBase := rfl
@[local simp] private theorem fault_gsBase (s : X86.State) (msg : String) : (s.fault msg).gsBase = s.gsBase := rfl
@[local simp] private theorem syscallPreState_mem (n : Nat) (s : X86.State) :
    (X86.syscallPreState n s).mem = s.mem := rfl
@[local simp] private theorem syscallPreState_os (n : Nat) (s : X86.State) :
    (X86.syscallPreState n s).os = s.os := rfl
@[local simp] private theorem model_syscallPreState_mem (s : X86.State) :
    (X86.Model.syscallPreState s).mem = s.mem := rfl
@[local simp] private theorem model_syscallPreState_os (s : X86.State) :
    (X86.Model.syscallPreState s).os = s.os := rfl

private theorem presVm_of_eq {s s' : X86.State}
    (hm : s'.mem = s.mem) (ho : s'.os = s.os)
    (hfs : s'.fsBase = s.fsBase) (hgs : s'.gsBase = s.gsBase) : PresVm s s' :=
  ⟨hm ▸ memPresVm_refl s.mem, ho, hfs, hgs⟩

private theorem presVm_fault (msg : String) (s : X86.State) :
    PresVm s (EvalResult.fault s msg).state :=
  presVm_refl s

private theorem presVm_writeZmmWidth_setRip (w : VecWidth) (r : ZmmReg) (v : BitVec 512)
    (rip : BitVec 64) (s : X86.State) :
    PresVm s (EvalResult.pure ((X86.writeZmmWidth w r v s).setRip rip)).state :=
  presVm_of_eq (writeZmmWidth_mem_eq w r v s) (writeZmmWidth_os_eq w r v s)
    (writeZmmWidth_fsBase_eq w r v s) (writeZmmWidth_gsBase_eq w r v s)

private theorem presVm_writeKMask_setRip (k : KMaskReg) (v rip : BitVec 64) (s : X86.State) :
    PresVm s (EvalResult.pure ((s.writeKMask k v).setRip rip)).state :=
  presVm_refl s

private theorem presVm_setRFlags_setRip (f : RFlags) (rip : BitVec 64) (s : X86.State) :
    PresVm s (EvalResult.pure ((s.setRFlags f).setRip rip)).state :=
  presVm_refl s

private theorem evalEvexCompressExpand_presVm (isComp : Bool) (sz : SseElemSize) (w : VecWidth)
    (dst src : ZmmRm) (mask : EvexMask) (len : Nat) (s : X86.State) :
    PresVm s (X86.evalEvexCompressExpand isComp sz w dst src mask len s).state := by
  unfold X86.evalEvexCompressExpand
  split
  · exact presVm_refl s
  · dsimp only []
    cases isComp with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases dst with
      | mem _ => exact presVm_refl s
      | reg _ =>
        cases src with
        | reg _ => exact presVm_writeZmmWidth_setRip _ _ _ _ s
        | mem _ =>
          dsimp only []
          split
          · exact presVm_refl s
          · exact presVm_writeZmmWidth_setRip _ _ _ _ s
    | true =>
      simp only [↓reduceIte]
      cases src with
      | mem _ => exact presVm_refl s
      | reg _ =>
        cases dst with
        | reg _ => exact presVm_writeZmmWidth_setRip _ _ _ _ s
        | mem addr =>
          dsimp only []
          split
          · exact presVm_refl s
          · split
            · exact presVm_refl s
            · have hwd : ∀ (cnt : Nat) (va : BitVec 64) (dense : BitVec 512) (fuel k : Nat)
                  (mem : X86.Memory),
                  cnt - k ≤ fuel →
                  MemPresVm mem
                    (X86.evalEvexCompressExpand.writeDense sz sz.bits cnt dense va k mem) := by
                intro cnt va dense fuel
                induction fuel with
                | zero =>
                  intro k mem hle
                  unfold X86.evalEvexCompressExpand.writeDense
                  split
                  · omega
                  · exact memPresVm_refl mem
                | succ fuel ih =>
                  intro k mem hle
                  unfold X86.evalEvexCompressExpand.writeDense
                  split
                  · dsimp only []
                    split
                    · rename_i mNext hw
                      exact memPresVm_trans (writeOpSize_memPresVm hw) (ih (k + 1) mNext (by omega))
                    · exact memPresVm_refl mem
                  · exact memPresVm_refl mem
              exact presVm_of_fields
                (hwd (X86.evexMaskPopcount s mask (w.bytes / sz.bytes)) (X86.evalAddr s addr len)
                  _ (X86.evexMaskPopcount s mask (w.bytes / sz.bytes)) 0 s.mem (Nat.le_refl _))
                rfl rfl rfl

private theorem presVm_congr_right {s s1 s2 : X86.State} (h : PresVm s s1)
    (hm : s2.mem = s1.mem) (ho : s2.os = s1.os)
    (hfs : s2.fsBase = s1.fsBase) (hgs : s2.gsBase = s1.gsBase) : PresVm s s2 :=
  ⟨hm ▸ h.1, ho.trans h.2.1, hfs.trans h.2.2.1, hgs.trans h.2.2.2⟩

private theorem presVm_writeRegSize {s s' : X86.State} (h : PresVm s s') (sz : OpSize)
    (r : Reg64) (v : BitVec 64) : PresVm s (s'.writeRegSize sz r v) := by
  cases sz <;> exact h

private theorem writeRmOperand_presVm {s s' : X86.State} {sz : OpSize} {op : RmOperand}
    {v : BitVec 64} {len : Nat} (h : X86.writeRmOperand s sz op v len = .ok s') :
    PresVm s s' := by
  unfold X86.writeRmOperand at h
  cases op with
  | reg r => cases h; exact presVm_writeRegSize (presVm_refl s) sz r v
  | reg8 r => cases h; exact presVm_refl s
  | mem addr =>
    dsimp only [] at h
    cases hw : X86.writeOpSize s.mem sz (X86.evalAddr s addr len) v with
    | none => rw [hw] at h; cases h
    | some m' =>
      rw [hw] at h; cases h
      exact presVm_of_fields (writeOpSize_memPresVm hw) rfl rfl rfl

private theorem evalAlu_presVm (op : AluOp) (sz : OpSize) (dst : RmOperand) (src : Operand)
    (len : Nat) (s : X86.State) : PresVm s (X86.evalAlu op sz dst src len s).state := by
  unfold X86.evalAlu
  cases X86.readRmOperand s sz dst len <;> cases X86.readOperand s sz src len
  · exact presVm_refl s
  · exact presVm_refl s
  · exact presVm_refl s
  · cases op <;> simp only [↓reduceIte, Bool.false_eq_true]
    all_goals
      first
      | exact presVm_refl s
      | (cases hw : X86.writeRmOperand s sz dst _ len with
        | error _ => exact presVm_refl s
        | ok s' => exact presVm_congr_right (writeRmOperand_presVm hw) (by simp) (by simp) (by simp) (by simp))

private theorem evalTest_presVm (sz : OpSize) (lhs : RmOperand) (rhs : Operand) (len : Nat)
    (s : X86.State) : PresVm s (X86.evalTest sz lhs rhs len s).state := by
  unfold X86.evalTest
  cases X86.readRmOperand s sz lhs len <;> cases X86.readOperand s sz rhs len <;> exact presVm_refl s

private theorem evalUnary_presVm (op : UnaryOp) (sz : OpSize) (dst : RmOperand) (len : Nat)
    (s : X86.State) : PresVm s (X86.evalUnary op sz dst len s).state := by
  unfold X86.evalUnary
  cases X86.readRmOperand s sz dst len with
  | error _ => exact presVm_refl s
  | ok _ =>
    cases op <;> dsimp only []
    all_goals
      cases hw : X86.writeRmOperand s sz dst _ len with
      | error _ => exact presVm_refl s
      | ok s' => exact presVm_congr_right (writeRmOperand_presVm hw) (by simp) (by simp) (by simp) (by simp)

private theorem evalImul2_presVm (sz : OpSize) (dst : Reg64) (src : RmOperand) (len : Nat)
    (s : X86.State) : PresVm s (X86.evalImul2 sz dst src len s).state := by
  unfold X86.evalImul2 X86.evalImulBin
  cases X86.readRmOperand s sz src len with
  | error _ => exact presVm_refl s
  | ok _ => exact presVm_writeRegSize (presVm_refl s) sz dst _

private theorem evalImul3_presVm (sz : OpSize) (dst : Reg64) (src : RmOperand) (imm : BitVec 64)
    (len : Nat) (s : X86.State) : PresVm s (X86.evalImul3 sz dst src imm len s).state := by
  unfold X86.evalImul3 X86.evalImulBin
  cases X86.readRmOperand s sz src len with
  | error _ => exact presVm_refl s
  | ok _ => exact presVm_writeRegSize (presVm_refl s) sz dst _

private theorem evalMulDiv_presVm (op : MulDivOp) (sz : OpSize) (src : RmOperand) (len : Nat)
    (s : X86.State) : PresVm s (X86.evalMulDiv op sz src len s).state := by
  unfold X86.evalMulDiv
  cases X86.readRmOperand s sz src len with
  | error _ => exact presVm_refl s
  | ok _ =>
    cases op <;> cases sz <;> dsimp only [] <;>
      repeat (first | split | exact presVm_refl s)

private theorem evalShift_presVm (op : ShiftOp) (sz : OpSize) (dst : RmOperand) (cnt : ShiftCount)
    (len : Nat) (s : X86.State) : PresVm s (X86.evalShift op sz dst cnt len s).state := by
  unfold X86.evalShift
  cases X86.readRmOperand s sz dst len with
  | error _ => exact presVm_refl s
  | ok _ =>
    dsimp only []
    generalize (X86.readShiftCount s cnt &&& (if sz == .Q64 then 63 else 31)) = count
    split
    · cases hw : X86.writeRmOperand s sz dst _ len with
      | error _ => exact presVm_refl s
      | ok s' => exact presVm_congr_right (writeRmOperand_presVm hw) (by simp) (by simp) (by simp) (by simp)
    · cases op <;> dsimp only []
      all_goals
        cases hw : X86.writeRmOperand s sz dst _ len with
        | error _ => exact presVm_refl s
        | ok s' => exact presVm_congr_right (writeRmOperand_presVm hw) (by simp) (by simp) (by simp) (by simp)

private theorem evalShldShrd_presVm (isLeft : Bool) (sz : OpSize) (dst : RmOperand) (src : Reg64)
    (cnt : ShiftCount) (len : Nat) (s : X86.State) :
    PresVm s (X86.evalShldShrd isLeft sz dst src cnt len s).state := by
  unfold X86.evalShldShrd
  cases X86.readRmOperand s sz dst len with
  | error _ => exact presVm_refl s
  | ok _ =>
    dsimp only []
    generalize (X86.readShiftCount s cnt &&& (if sz == .Q64 then 63 else 31)) = count
    split
    · cases hw : X86.writeRmOperand s sz dst _ len with
      | error _ => exact presVm_refl s
      | ok s' => exact presVm_congr_right (writeRmOperand_presVm hw) (by simp) (by simp) (by simp) (by simp)
    · split
      · cases hw : X86.writeRmOperand s sz dst _ len with
        | error _ => exact presVm_refl s
        | ok s' =>
          have h := writeRmOperand_presVm hw
          cases dst with
          | reg _ => exact presVm_congr_right h rfl rfl rfl rfl
          | reg8 _ => exact presVm_of_fields (memPresVm_refl s.mem) h.2.1 h.2.2.1 h.2.2.2
          | mem _ => exact presVm_of_fields (memPresVm_refl s.mem) h.2.1 h.2.2.1 h.2.2.2
      · cases hw : X86.writeRmOperand s sz dst _ len with
        | error _ => exact presVm_refl s
        | ok s' => exact presVm_congr_right (writeRmOperand_presVm hw) (by simp) (by simp) (by simp) (by simp)

private theorem evalBitTest_presVm (op : BitTestOp) (sz : OpSize) (dst : RmOperand) (bit : Operand)
    (len : Nat) (s : X86.State) : PresVm s (X86.evalBitTest op sz dst bit len s).state := by
  unfold X86.evalBitTest
  cases dst with
  | reg r =>
    cases X86.readOperand s sz bit len with
    | error _ => exact presVm_refl s
    | ok _ =>
      dsimp only []
      split
      · exact presVm_refl s
      · exact presVm_of_eq (by simp) (by simp) (by simp) (by simp)
  | reg8 r =>
    cases X86.readOperand s .B8 bit len with
    | error _ => exact presVm_refl s
    | ok _ => dsimp only []; split <;> exact presVm_refl s
  | mem addr =>
    dsimp only []
    cases X86.readOpSize s.mem sz _ with
    | none => exact presVm_refl s
    | some _ =>
      dsimp only []
      split
      · exact presVm_refl s
      · cases hw : X86.writeOpSize s.mem sz _ _ with
        | none => exact presVm_refl s
        | some m' => exact presVm_of_fields (writeOpSize_memPresVm hw) rfl rfl rfl

private theorem evalBitScan_presVm (isRev : Bool) (sz : OpSize) (dst : Reg64) (src : RmOperand)
    (len : Nat) (s : X86.State) : PresVm s (X86.evalBitScan isRev sz dst src len s).state := by
  unfold X86.evalBitScan
  cases X86.readRmOperand s sz src len with
  | error _ => exact presVm_refl s
  | ok _ =>
    dsimp only []
    split
    · exact presVm_refl s
    · exact presVm_writeRegSize (presVm_refl s) sz dst _

private theorem evalBitCount_presVm (isLead : Bool) (sz : OpSize) (dst : Reg64) (src : RmOperand)
    (len : Nat) (s : X86.State) : PresVm s (X86.evalBitCount isLead sz dst src len s).state := by
  unfold X86.evalBitCount
  cases X86.readRmOperand s sz src len with
  | error _ => exact presVm_refl s
  | ok _ => exact presVm_writeRegSize (presVm_refl s) sz dst _

private theorem evalPopcnt_presVm (sz : OpSize) (dst : Reg64) (src : RmOperand) (len : Nat)
    (s : X86.State) : PresVm s (X86.evalPopcnt sz dst src len s).state := by
  unfold X86.evalPopcnt
  cases X86.readRmOperand s sz src len with
  | error _ => exact presVm_refl s
  | ok _ => exact presVm_writeRegSize (presVm_refl s) sz dst _

private theorem evalCmpxchg_presVm (sz : OpSize) (dst src : RmOperand) (len : Nat) (s : X86.State) :
    PresVm s (X86.evalCmpxchg sz dst src len s).state := by
  unfold X86.evalCmpxchg
  cases X86.readRmOperand s sz dst len <;> cases X86.readRmOperand s sz src len
  · exact presVm_refl s
  · exact presVm_refl s
  · exact presVm_refl s
  · dsimp only []
    split
    · cases hw : X86.writeRmOperand s sz dst _ len with
      | error _ => exact presVm_refl s
      | ok s' => exact presVm_congr_right (writeRmOperand_presVm hw) (by simp) (by simp) (by simp) (by simp)
    · cases dst <;> dsimp only []
      · exact presVm_of_eq (by simp) (by simp) (by simp) (by simp)
      · exact presVm_of_eq (by simp) (by simp) (by simp) (by simp)
      · split
        · exact presVm_refl s
        · exact presVm_of_eq (by simp) (by simp) (by simp) (by simp)

private theorem evalXadd_presVm (sz : OpSize) (dst src : RmOperand) (len : Nat) (s : X86.State) :
    PresVm s (X86.evalXadd sz dst src len s).state := by
  unfold X86.evalXadd
  cases X86.readRmOperand s sz dst len <;> cases X86.readRmOperand s sz src len
  · exact presVm_refl s
  · exact presVm_refl s
  · exact presVm_refl s
  · cases dst <;> dsimp only []
    all_goals
      split
      · exact presVm_refl s
      · next s1 hw1 =>
        split
        · exact presVm_refl s
        · next s2 hw2 =>
          exact presVm_congr_right (presVm_trans (writeRmOperand_presVm hw1) (writeRmOperand_presVm hw2))
            (by simp) (by simp) (by simp) (by simp)

private theorem evalSseMove128_presVm (kind : SseMoveKind) (dst src : XmmRm) (len : Nat)
    (s : X86.State) : PresVm s (X86.evalSseMove128 kind dst src len s).state := by
  unfold X86.evalSseMove128
  cases dst <;> cases src <;> dsimp only []
  · exact presVm_refl s
  · split <;> exact presVm_refl s
  · split
    · exact presVm_refl s
    · split
      · exact presVm_refl s
      · next m' hw => exact presVm_of_fields (writeMem128_memPresVm hw) rfl rfl rfl
  · exact presVm_refl s

private theorem evalMovScalar_presVm (isF64 : Bool) (dst src : XmmRm) (len : Nat) (s : X86.State) :
    PresVm s (X86.evalMovScalar isF64 dst src len s).state := by
  unfold X86.evalMovScalar
  cases dst <;> cases src <;> dsimp only []
  · exact presVm_refl s
  · split <;> exact presVm_refl s
  · split
    · exact presVm_refl s
    · next m' hw => exact presVm_of_fields (writeOpSize_memPresVm hw) rfl rfl rfl
  · exact presVm_refl s

private theorem evalMovqXmm_presVm (dst src : XmmRm) (len : Nat) (s : X86.State) :
    PresVm s (X86.evalMovqXmm dst src len s).state := by
  unfold X86.evalMovqXmm
  cases dst <;> cases src <;> dsimp only []
  · exact presVm_refl s
  · split <;> exact presVm_refl s
  · split
    · exact presVm_refl s
    · split
      · exact presVm_refl s
      · next m' hw => exact presVm_of_fields (writeOpSize_memPresVm hw) rfl rfl rfl
  · exact presVm_refl s

private theorem evalSseBitwise_presVm (op : SseBitOp) (dst : XmmReg) (src : XmmRm) (len : Nat)
    (s : X86.State) : PresVm s (X86.evalSseBitwise op dst src len s).state := by
  unfold X86.evalSseBitwise
  cases X86.readXmmRm128 s src len true <;> exact presVm_refl s

private theorem evalSsePackedInt_presVm (op : SsePackedIntOp) (dst : XmmReg) (src : XmmRm)
    (len : Nat) (s : X86.State) : PresVm s (X86.evalSsePackedInt op dst src len s).state := by
  unfold X86.evalSsePackedInt
  cases X86.readXmmRm128 s src len true <;> exact presVm_refl s

private theorem evalPinsrw_presVm (dst : XmmReg) (src : RmOperand) (imm : BitVec 8) (len : Nat)
    (s : X86.State) : PresVm s (X86.evalPinsrw dst src imm len s).state := by
  unfold X86.evalPinsrw
  cases X86.readRmOperand s .W16 src len <;> exact presVm_refl s

private theorem evalSseFpBin_presVm (op : SseFpBinOp) (w : SseScalarWidth) (dst : XmmReg)
    (src : XmmRm) (len : Nat) (s : X86.State) :
    PresVm s (X86.evalSseFpBin op w dst src len s).state := by
  unfold X86.evalSseFpBin
  split
  · exact presVm_refl s
  · cases w with
    | f32 => cases X86.readXmmRm32 s src len <;> exact presVm_refl s
    | f64 => cases X86.readXmmRm64 s src len <;> exact presVm_refl s

private theorem evalSseFpSqrt_presVm (w : SseScalarWidth) (dst : XmmReg) (src : XmmRm) (len : Nat)
    (s : X86.State) : PresVm s (X86.evalSseFpSqrt w dst src len s).state := by
  unfold X86.evalSseFpSqrt
  split
  · exact presVm_refl s
  · cases w with
    | f32 => cases X86.readXmmRm32 s src len <;> exact presVm_refl s
    | f64 => cases X86.readXmmRm64 s src len <;> exact presVm_refl s

private theorem evalSseFpCmp_presVm (ord : Bool) (w : SseScalarWidth) (lhs : XmmReg) (rhs : XmmRm)
    (len : Nat) (s : X86.State) : PresVm s (X86.evalSseFpCmp ord w lhs rhs len s).state := by
  unfold X86.evalSseFpCmp
  split
  · exact presVm_refl s
  · cases w with
    | f32 => cases X86.readXmmRm32 s rhs len <;> exact presVm_refl s
    | f64 => cases X86.readXmmRm64 s rhs len <;> exact presVm_refl s

private theorem evalCvtSi2S_presVm (w : SseScalarWidth) (srcSz : OpSize) (dst : XmmReg)
    (src : RmOperand) (len : Nat) (s : X86.State) :
    PresVm s (X86.evalCvtSi2S w srcSz dst src len s).state := by
  unfold X86.evalCvtSi2S
  split
  · exact presVm_refl s
  · cases X86.readRmOperand s srcSz src len with
    | error _ => exact presVm_refl s
    | ok _ => cases w <;> exact presVm_refl s

private theorem evalCvtS2Si_presVm (trunc : Bool) (w : SseScalarWidth) (dstSz : OpSize)
    (dst : Reg64) (src : XmmRm) (len : Nat) (s : X86.State) :
    PresVm s (X86.evalCvtS2Si trunc w dstSz dst src len s).state := by
  unfold X86.evalCvtS2Si
  split
  · exact presVm_refl s
  · cases w with
    | f32 =>
      cases X86.readXmmRm32 s src len with
      | error _ => exact presVm_refl s
      | ok _ => exact presVm_writeRegSize (presVm_refl s) dstSz dst _
    | f64 =>
      cases X86.readXmmRm64 s src len with
      | error _ => exact presVm_refl s
      | ok _ => exact presVm_writeRegSize (presVm_refl s) dstSz dst _

private theorem writePextrDst_presVm {s s' : X86.State} {sz : OpSize} {dst : RmOperand}
    {v : BitVec 64} {len : Nat}
    (hw : X86.writePextrDst s sz dst v len = .ok s') : PresVm s s' := by
  cases dst with
  | reg _ => injection hw with h; subst h; exact presVm_refl s
  | reg8 _ => injection hw with h; subst h; exact presVm_refl s
  | mem addr =>
    unfold X86.writePextrDst at hw; dsimp only [] at hw
    cases hwo : X86.writeOpSize s.mem sz (X86.evalAddr s addr len) v with
    | none => rw [hwo] at hw; cases hw
    | some m' =>
      rw [hwo] at hw; injection hw with h; subst h
      exact presVm_of_fields (writeOpSize_memPresVm hwo) rfl rfl rfl

private theorem execInstPure_presVm (inst : Instr) (len : Nat) (s : X86.State) :
    PresVm s (X86.execInstPure inst len s).state := by
  unfold X86.execInstPure
  cases inst with
  | alu op sz dst src => exact evalAlu_presVm op sz dst src len s
  | test sz lhs rhs => exact evalTest_presVm sz lhs rhs len s
  | unary op sz dst => exact evalUnary_presVm op sz dst len s
  | imul2 sz dst src => exact evalImul2_presVm sz dst src len s
  | imul3 sz dst src imm => exact evalImul3_presVm sz dst src imm len s
  | mulDiv op sz src => exact evalMulDiv_presVm op sz src len s
  | shift op sz dst cnt => exact evalShift_presVm op sz dst cnt len s
  | shld sz dst src cnt => exact evalShldShrd_presVm true sz dst src cnt len s
  | shrd sz dst src cnt => exact evalShldShrd_presVm false sz dst src cnt len s
  | bitTest op sz dst bit => exact evalBitTest_presVm op sz dst bit len s
  | bsf sz dst src => exact evalBitScan_presVm false sz dst src len s
  | bsr sz dst src => exact evalBitScan_presVm true sz dst src len s
  | tzcnt sz dst src =>
    dsimp only [X86.execInstWithSvc]
    split
    · exact evalBitCount_presVm false sz dst src len s
    · exact evalBitScan_presVm false sz dst src len s
  | lzcnt sz dst src =>
    dsimp only [X86.execInstWithSvc]
    split
    · exact evalBitCount_presVm true sz dst src len s
    · exact evalBitScan_presVm true sz dst src len s
  | popcnt sz dst src =>
    dsimp only [X86.execInstWithSvc]
    split
    · exact presVm_refl s
    · exact evalPopcnt_presVm sz dst src len s
  | cmpxchg sz dst src => exact evalCmpxchg_presVm sz dst src len s
  | xadd sz dst src => exact evalXadd_presVm sz dst src len s
  | lockAlu op sz addr src => exact evalAlu_presVm op sz (.mem addr) src len s
  | lockIncDec op sz addr => exact evalUnary_presVm op sz (.mem addr) len s
  | lockCmpxchg sz addr src => exact evalCmpxchg_presVm sz (.mem addr) src len s
  | lockXadd sz addr src => exact evalXadd_presVm sz (.mem addr) src len s
  | lockBitTest op sz addr bit => exact evalBitTest_presVm op sz (.mem addr) bit len s
  | sseMove128 kind dst src => exact evalSseMove128_presVm kind dst src len s
  | movss dst src => exact evalMovScalar_presVm false dst src len s
  | movsd dst src => exact evalMovScalar_presVm true dst src len s
  | movqXmm dst src => exact evalMovqXmm_presVm dst src len s
  | sseBitwise op dst src => exact evalSseBitwise_presVm op dst src len s
  | ssePackedInt op dst src => exact evalSsePackedInt_presVm op dst src len s
  | pinsrw dst src imm => exact evalPinsrw_presVm dst src imm len s
  | sseFpBin op w dst src => exact evalSseFpBin_presVm op w dst src len s
  | sseFpSqrt w dst src => exact evalSseFpSqrt_presVm w dst src len s
  | sseFpCmp ord w lhs rhs => exact evalSseFpCmp_presVm ord w lhs rhs len s
  | cvtsi2s w srcSz dst src => exact evalCvtSi2S_presVm w srcSz dst src len s
  | cvtts2si w dstSz dst src => exact evalCvtS2Si_presVm true w dstSz dst src len s
  | cvts2si w dstSz dst src => exact evalCvtS2Si_presVm false w dstSz dst src len s
  | mov sz dst src =>
    dsimp only [X86.execInstWithSvc]
    cases X86.readOperand s sz src len with
    | error _ => exact presVm_refl s
    | ok v =>
      dsimp only []
      cases hw : X86.writeRmOperand s sz dst v len with
      | error _ => exact presVm_refl s
      | ok s' => exact presVm_congr_right (writeRmOperand_presVm hw) (by simp) (by simp) (by simp) (by simp)
  | xchg sz dst src =>
    dsimp only [X86.execInstWithSvc]
    cases X86.readRmOperand s sz dst len <;> cases X86.readRmOperand s sz src len
    · exact presVm_refl s
    · exact presVm_refl s
    · exact presVm_refl s
    · cases dst <;> cases src <;> dsimp only []
      all_goals
        split
        · exact presVm_refl s
        · next s1 hw1 =>
          split
          · exact presVm_refl s
          · next s2 hw2 =>
            exact presVm_congr_right (presVm_trans (writeRmOperand_presVm hw1) (writeRmOperand_presVm hw2))
              (by simp) (by simp) (by simp) (by simp)
  | xchgMem sz addr reg =>
    dsimp only [X86.execInstWithSvc]
    cases X86.readRmOperand s sz (.mem addr) len <;> cases X86.readRmOperand s sz reg len
    · exact presVm_refl s
    · exact presVm_refl s
    · exact presVm_refl s
    · dsimp only []
      split
      · exact presVm_refl s
      · next s1 hw1 =>
        split
        · exact presVm_refl s
        · next s2 hw2 =>
          exact presVm_congr_right (presVm_trans (writeRmOperand_presVm hw1) (writeRmOperand_presVm hw2))
            (by simp) (by simp) (by simp) (by simp)
  | setcc cc dst =>
    dsimp only [X86.execInstWithSvc]
    split
    · exact presVm_refl s
    · next s' hw => exact presVm_congr_right (writeRmOperand_presVm hw) (by simp) (by simp) (by simp) (by simp)
  | push sz src =>
    dsimp only [X86.execInstWithSvc]
    cases X86.readOperand s sz src len with
    | error _ => exact presVm_refl s
    | ok _ =>
      dsimp only []
      split
      · exact presVm_refl s
      · next m' hw => exact presVm_of_fields (writeOpSize_memPresVm hw) rfl rfl rfl
  | pop sz dst =>
    dsimp only [X86.execInstWithSvc]
    cases X86.readOpSize s.mem sz (s.readReg64 .rsp) with
    | none => exact presVm_refl s
    | some v =>
      dsimp only []
      split
      · exact presVm_refl s
      · next s2 hw =>
        have h2 := writeRmOperand_presVm hw
        exact presVm_congr_right
          (presVm_trans (presVm_of_eq rfl rfl rfl rfl) h2)
          (by simp) (by simp) (by simp) (by simp)
  | callRel disp =>
    dsimp only [X86.execInstWithSvc]
    split
    · exact presVm_refl s
    · next m' hw => exact presVm_of_fields (writeOpSize_memPresVm hw) rfl rfl rfl
  | callInd target =>
    dsimp only [X86.execInstWithSvc]
    cases X86.readRmOperand s .Q64 target len with
    | error _ => exact presVm_refl s
    | ok _ =>
      dsimp only []
      split
      · exact presVm_refl s
      · next m' hw => exact presVm_of_fields (writeOpSize_memPresVm hw) rfl rfl rfl
  | movs sz pfx =>
    dsimp only [X86.execInstWithSvc]
    split
    · exact presVm_refl s
    · cases X86.readOpSize s.mem sz (s.readReg64 .rsi) with
      | none => exact presVm_refl s
      | some _ =>
        dsimp only []
        split
        · exact presVm_refl s
        · next m' hw =>
          split <;> exact presVm_of_fields (writeOpSize_memPresVm hw) rfl rfl rfl
  | stos sz pfx =>
    dsimp only [X86.execInstWithSvc]
    split
    · exact presVm_refl s
    · split
      · exact presVm_refl s
      · next m' hw =>
        split <;> exact presVm_of_fields (writeOpSize_memPresVm hw) rfl rfl rfl
  | movdFromXmm dst src =>
    dsimp only [X86.execInstWithSvc]
    split
    · exact presVm_refl s
    · next s' hw => exact presVm_congr_right (writeRmOperand_presVm hw) (by simp) (by simp) (by simp) (by simp)
  | movqFromXmm dst src =>
    dsimp only [X86.execInstWithSvc]
    split
    · exact presVm_refl s
    · next s' hw => exact presVm_congr_right (writeRmOperand_presVm hw) (by simp) (by simp) (by simp) (by simp)
  | stmxcsr dst =>
    dsimp only [X86.execInstWithSvc]
    split
    · exact presVm_refl s
    · next m' hw => exact presVm_of_fields (writeOpSize_memPresVm hw) rfl rfl rfl
  | movbeStore sz addr src =>
    dsimp only [X86.execInstWithSvc, X86.evalMovbeStore]
    split
    · exact presVm_refl s
    · split
      · exact presVm_refl s
      · next m' hw => exact presVm_of_fields (writeOpSize_memPresVm hw) rfl rfl rfl
  | pushf sz =>
    dsimp only [X86.execInstWithSvc, X86.evalPushf]
    split
    · exact presVm_refl s
    · next m' hw => exact presVm_of_fields (writeOpSize_memPresVm hw) rfl rfl rfl
  | cmpxchg16b addr | lockCmpxchg16b addr =>
    dsimp only [X86.execInstWithSvc, X86.evalCmpxchg16b]
    split
    · exact presVm_refl s
    · split
      · exact presVm_refl s
      · split
        · exact presVm_refl s
        · split
          · exact presVm_refl s
          · rename_i hcw
            have hcw' : s.mem.canWrite (X86.evalAddr s addr len) 16 = true := by
              cases h : s.mem.canWrite (X86.evalAddr s addr len) 16 <;> simp_all
            split
            · exact presVm_of_fields (write128_memPresVm_of_canWrite hcw') rfl rfl rfl
            · exact presVm_of_eq (by simp) (by simp) (by simp) (by simp)
  | popf _ | lahf | sahf | movbeLoad _ _ _
  | andn _ _ _ _ | bextr _ _ _ _ | blsi _ _ _ | blsmsk _ _ _ | blsr _ _ _
  | bzhi _ _ _ _ | mulx _ _ _ _ | pdep _ _ _ _ | pext _ _ _ _ | rorx _ _ _ _
  | shlx _ _ _ _ | shrx _ _ _ _ | sarx _ _ _ _ | adcx _ _ _ | adox _ _ _
  | cpuid | xgetbv | prefetch _ _ | prefetchw _ | lods _ _ =>
    dsimp only [X86.execInstWithSvc, X86.evalPopf, X86.evalLahf, X86.evalSahf, X86.evalMovbeLoad,
      X86.evalAndn, X86.evalBextr, X86.evalBlsi, X86.evalBlsmsk, X86.evalBlsr, X86.evalBzhi,
      X86.evalMulx, X86.evalPdep, X86.evalPext, X86.evalRorx, X86.evalShiftX, X86.evalAdcxAdox,
      X86.evalCpuid, X86.evalXgetbv, X86.evalLods]
    repeat (first
      | split
      | exact presVm_refl s
      | exact presVm_of_eq (by simp) (by simp) (by simp) (by simp)
      | (dsimp only [X86.EvalResult.pure, X86.CpuState.setRip, X86.CpuState.setRFlags,
          X86.CpuState.writeReg64, X86.CpuState.writeReg32, X86.CpuState.writeRegSize];
         split <;> exact presVm_of_eq (by simp) (by simp) (by simp) (by simp)))
  | sseHalfMem op reg addr =>
    dsimp only [X86.execInstWithSvc, X86.evalSseHalfMem]
    cases op <;> dsimp only [] <;> split
    all_goals first
      | exact presVm_refl s
      | (next m' hw => exact presVm_of_fields (writeOpSize_memPresVm hw) rfl rfl rfl)
  | movnti sz addr src =>
    dsimp only [X86.execInstWithSvc, X86.evalMovnti]
    split
    · exact presVm_refl s
    · next m' hw => exact presVm_of_fields (writeOpSize_memPresVm hw) rfl rfl rfl
  | movnt128 kind addr src =>
    dsimp only [X86.execInstWithSvc, X86.evalMovnt128]
    split
    · exact presVm_refl s
    · next m' hw => exact presVm_of_fields (writeMem128_memPresVm hw) rfl rfl rfl
  | pextr w dst src imm =>
    dsimp only [X86.execInstWithSvc, X86.evalPextr]
    split
    · exact presVm_refl s
    · cases hw : X86.writePextrDst s _ dst _ len with
      | error _ => exact presVm_refl s
      | ok s' => exact presVm_congr_right (writePextrDst_presVm hw) (by simp) (by simp) (by simp) (by simp)
  | pextrw41 dst src imm =>
    dsimp only [X86.execInstWithSvc, X86.evalPextrw41]
    split
    · exact presVm_refl s
    · cases hw : X86.writePextrDst s .W16 dst _ len with
      | error _ => exact presVm_refl s
      | ok s' => exact presVm_congr_right (writePextrDst_presVm hw) (by simp) (by simp) (by simp) (by simp)
  | extractps dst src imm =>
    dsimp only [X86.execInstWithSvc, X86.evalExtractps]
    split
    · exact presVm_refl s
    · cases hw : X86.writePextrDst s .D32 dst _ len with
      | error _ => exact presVm_refl s
      | ok s' => exact presVm_congr_right (writePextrDst_presVm hw) (by simp) (by simp) (by simp) (by simp)
  | ssePackedIntExt _ _ _ | ssePackedFp _ _ _ _ | ssePackedFpCmp _ _ _ _ | sseCvt _ _ _
  | sseRound _ _ _ _ | sseShufFp _ _ _ _ | sseFpLane _ _ _ | sseMovmskFp _ _ _
  | lddqu _ _ | palignr _ _ _ | sseBlendImm _ _ _ _ | sseBlendVar _ _ _ | ptest _ _
  | ssePmovExt _ _ _ | pinsr _ _ _ _ | insertps _ _ _ | movntdqa _ _ | crc32 _ _ _ _
  | pcmpStr _ _ _ _ =>
    dsimp only [X86.execInstWithSvc, X86.evalSsePackedIntExt, X86.evalSsePackedFp,
      X86.evalSsePackedFpCmp, X86.evalSseCvt, X86.evalSseRound, X86.evalSseShufFp,
      X86.evalSseFpLane, X86.evalSseMovmskFp, X86.evalLddqu, X86.evalPalignr,
      X86.evalSseBlendImm, X86.evalSseBlendVar, X86.evalPtest, X86.evalSsePmovExt,
      X86.evalPinsr, X86.evalInsertps, X86.evalMovntdqa, X86.evalCrc32, X86.evalPcmpStr]
    repeat (first
      | split
      | exact presVm_refl s
      | exact presVm_of_eq (by simp) (by simp) (by simp) (by simp))
  | vexMoveStore w kind addr src =>
    dsimp only [X86.execInstWithSvc, X86.evalVexMoveStore]
    split
    · exact presVm_refl s
    · cases w <;> dsimp only [] <;> split
      all_goals first
        | exact presVm_refl s
        | (next m' hw => exact presVm_of_fields (writeMem128_memPresVm hw) rfl rfl rfl)
        | (next m' hw => exact presVm_of_fields (writeMem256_memPresVm hw) rfl rfl rfl)
  | vexMovdFromXmm dst src =>
    dsimp only [X86.execInstWithSvc, X86.evalVexMovdFromXmm]
    split
    · exact presVm_refl s
    · cases hw : X86.writeRmOperand s .D32 dst _ len with
      | error _ => exact presVm_refl s
      | ok s' => exact presVm_congr_right (writeRmOperand_presVm hw) (by simp) (by simp) (by simp) (by simp)
  | vexMovqFromXmm dst src =>
    dsimp only [X86.execInstWithSvc, X86.evalVexMovqFromXmm]
    split
    · exact presVm_refl s
    · cases hw : X86.writeRmOperand s .Q64 dst _ len with
      | error _ => exact presVm_refl s
      | ok s' => exact presVm_congr_right (writeRmOperand_presVm hw) (by simp) (by simp) (by simp) (by simp)
  | vexMovqStore addr src =>
    dsimp only [X86.execInstWithSvc, X86.evalVexMovqStore]
    split
    · exact presVm_refl s
    · split
      · exact presVm_refl s
      · next m' hw => exact presVm_of_fields (writeOpSize_memPresVm hw) rfl rfl rfl
  | vexMovScalarStore isSd addr src =>
    dsimp only [X86.execInstWithSvc, X86.evalVexMovScalarStore]
    split
    · exact presVm_refl s
    · split
      · exact presVm_refl s
      · next m' hw => exact presVm_of_fields (writeOpSize_memPresVm hw) rfl rfl rfl
  | vexHalfMemStore op addr src =>
    dsimp only [X86.execInstWithSvc, X86.evalVexHalfMemStore]
    split
    · exact presVm_refl s
    · split
      · exact presVm_refl s
      · next m' hw => exact presVm_of_fields (writeOpSize_memPresVm hw) rfl rfl rfl
  | vexPextr w dst src imm =>
    dsimp only [X86.execInstWithSvc, X86.evalVexPextr]
    split
    · exact presVm_refl s
    · cases hw : X86.writePextrDst s _ dst _ len with
      | error _ => exact presVm_refl s
      | ok s' => exact presVm_congr_right (writePextrDst_presVm hw) (by simp) (by simp) (by simp) (by simp)
  | vexExtractps dst src imm =>
    dsimp only [X86.execInstWithSvc, X86.evalVexExtractps]
    split
    · exact presVm_refl s
    · cases hw : X86.writePextrDst s .D32 dst _ len with
      | error _ => exact presVm_refl s
      | ok s' => exact presVm_congr_right (writePextrDst_presVm hw) (by simp) (by simp) (by simp) (by simp)
  | vexExtract128 isInt dst src imm =>
    dsimp only [X86.execInstWithSvc, X86.evalVexExtract128]
    cases isInt <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split
    all_goals first
      | exact presVm_refl s
      | (cases dst with
        | xmm _ => exact presVm_of_eq rfl rfl rfl rfl
        | mem _ =>
          dsimp only []
          split
          · exact presVm_refl s
          · next m' hw => exact presVm_of_fields (writeMem128_memPresVm hw) rfl rfl rfl)
  | vexMaskmovStore w kind addr mask src =>
    exact evalVexMaskmovStore_presVm w kind addr mask src len s
  | vcvtps2ph w dst src imm =>
    dsimp only [X86.execInstWithSvc, X86.evalVcvtps2ph]
    split
    · exact presVm_refl s
    · split
      · exact presVm_refl s
      · cases w <;> cases dst <;> dsimp only []
        · exact presVm_of_eq rfl rfl rfl rfl
        · split
          · exact presVm_refl s
          · next m' hw => exact presVm_of_fields (writeOpSize_memPresVm hw) rfl rfl rfl
        · exact presVm_of_eq rfl rfl rfl rfl
        · split
          · exact presVm_refl s
          · next m' hw => exact presVm_of_fields (writeMem128_memPresVm hw) rfl rfl rfl
  | vexCvtFpToGp isSd trunc dstSz dst src =>
    dsimp only [X86.execInstWithSvc, X86.evalVexCvtFpToGp]
    split
    · exact presVm_refl s
    · exact evalCvtS2Si_presVm trunc _ dstSz dst src len s
  | vexUcomi isSd isComi dst src =>
    dsimp only [X86.execInstWithSvc, X86.evalVexUcomi]
    split
    · exact presVm_refl s
    · exact evalSseFpCmp_presVm isComi _ dst src len s
  | vzeroupper | vzeroall | vexMoveLoad _ _ _ _ | vexMovdToXmm _ _ | vexMovqToXmm _ _
  | vexMovqXmm _ _ | vexMovScalarLoad _ _ _ | vexMovScalarReg _ _ _ _ | vexHalfMemLoad _ _ _ _
  | vexBitwise _ _ _ _ _ _ | vexTest _ _ _ _ | vexMovmsk _ _ _ _ | vexPackedInt _ _ _ _ _
  | vexPackedIntExt _ _ _ _ _ | vexShuffle _ _ _ _ _ | vexShiftImm _ _ _ _ _
  | vexShiftReg _ _ _ _ _ | vexVarShift _ _ _ _ _ | vexPalignr _ _ _ _ _
  | vexBlendImm _ _ _ _ _ _ | vexBlendVar _ _ _ _ _ _ | vexPmovExt _ _ _ _
  | vexPinsr _ _ _ _ _ | vexInsertps _ _ _ _ | vexBroadcast _ _ _ _
  | vexInsert128 _ _ _ _ _ | vexPerm2x128 _ _ _ _ _ | vexPerm _ _ _ _ _ _
  | vexShufFp _ _ _ _ _ _ | vexFpLane _ _ _ _ _ | vexMaskmovLoad _ _ _ _ _
  | vexScalarFp _ _ _ _ _ | vexScalarFpCmp _ _ _ _ _
  | vexScalarCvt _ _ _ _ | vexCvtGpToFp _ _ _ _ _ | vexPackedFp _ _ _ _ _ _
  | vexPackedFpCmp _ _ _ _ _ _ | vexCvt _ _ _ _ | vexRound _ _ _ _ _ _
  | vcvtph2ps _ _ _ | vexFma _ _ _ _ _ _ =>
    dsimp only [X86.execInstWithSvc, X86.evalVzeroupper, X86.evalVzeroall, X86.evalVexMoveLoad,
      X86.evalVexMovdToXmm, X86.evalVexMovqToXmm, X86.evalVexMovqXmm, X86.evalVexMovScalarLoad,
      X86.evalVexMovScalarReg, X86.evalVexHalfMemLoad, X86.evalVexBitwise, X86.evalVexTest,
      X86.evalVexMovmsk, X86.evalVexPackedInt, X86.evalVexPackedIntExt, X86.evalVexShuffle,
      X86.evalVexShiftImm, X86.evalVexShiftReg, X86.evalVexVarShift, X86.evalVexPalignr,
      X86.evalVexBlendImm, X86.evalVexBlendVar, X86.evalVexPmovExt, X86.evalVexPinsr,
      X86.evalVexInsertps, X86.evalVexBroadcast, X86.evalVexInsert128, X86.evalVexPerm2x128,
      X86.evalVexPerm, X86.evalVexShufFp, X86.evalVexFpLane, X86.evalVexMaskmovLoad,
      X86.evalVexScalarFp, X86.evalVexScalarFpCmp, X86.evalVexScalarCvt,
      X86.evalVexCvtGpToFp, X86.evalVexPackedFp, X86.evalVexPackedFpCmp, X86.evalVexCvt,
      X86.evalVexRound, X86.evalVcvtph2ps, X86.evalVexFma]
    repeat (first
      | split
      | exact presVm_refl s
      | exact presVm_of_eq (by simp [writeVexWidth_mem_eq]) (by simp [writeVexWidth_os_eq])
          (by simp [writeVexWidth_fsBase_eq]) (by simp [writeVexWidth_gsBase_eq]))
  | aesRound _ _ _ | aesImc _ _ | aesKeygenAssist _ _ _
  | vaesRound _ _ _ _ _ | vaesImc _ _ | vaesKeygenAssist _ _ _
  | pclmulqdq _ _ _ | vpclmulqdq _ _ _ _ _
  | shaOp _ _ _ | sha1Rnds4 _ _ _
  | gf2p8Affine _ _ _ _ | gf2p8Mul _ _ | vgf2p8Affine _ _ _ _ _ _ | vgf2p8Mul _ _ _ _
  | rdrand _ _ | rdseed _ _ | rdtsc | rdtscp | cacheFlush _ _ =>
    dsimp only [X86.execInstWithSvc, X86.evalAesRound, X86.evalAesImc, X86.evalAesKeygenAssist,
      X86.evalVaesRound, X86.evalVaesImc, X86.evalVaesKeygenAssist, X86.evalPclmulqdq,
      X86.evalVpclmulqdq, X86.evalShaOp, X86.evalSha1Rnds4, X86.evalGf2p8Affine, X86.evalGf2p8Mul,
      X86.evalVgf2p8Affine, X86.evalVgf2p8Mul, X86.evalRdrand, X86.evalRdseed, X86.evalRdtsc,
      X86.evalRdtscp, X86.evalCacheFlush]
    repeat (first
      | split
      | exact presVm_refl s
      | exact presVm_of_eq (by simp [writeVexWidth_mem_eq]) (by simp [writeVexWidth_os_eq])
          (by simp [writeVexWidth_fsBase_eq]) (by simp [writeVexWidth_gsBase_eq]))
  | opmaskMov sz dst src =>
    dsimp only [X86.execInstWithSvc, X86.evalOpmaskMov]
    split
    · exact presVm_refl s
    · split
      · exact presVm_refl s
      · cases dst with
        | kreg _ =>
          exact presVm_of_eq (by simp only [evalResult_pure_state, setRip_mem, writeKMask_mem_eq])
            (by simp only [evalResult_pure_state, setRip_os, writeKMask_os_eq])
            (by simp only [evalResult_pure_state, setRip_fsBase, writeKMask_fsBase_eq])
            (by simp only [evalResult_pure_state, setRip_gsBase, writeKMask_gsBase_eq])
        | gpr _ =>
          exact presVm_of_eq (by simp only [evalResult_pure_state, setRip_mem, writeReg64_mem])
            (by simp only [evalResult_pure_state, setRip_os, writeReg64_os])
            (by simp only [evalResult_pure_state, setRip_fsBase, writeReg64_fsBase])
            (by simp only [evalResult_pure_state, setRip_gsBase, writeReg64_gsBase])
        | mem _ =>
          dsimp only []
          split
          · rename_i m' hw; exact presVm_of_fields (writeOpSize_memPresVm hw) rfl rfl rfl
          · exact presVm_refl s
  | evexMove kind w dst src mask =>
    dsimp only [X86.execInstWithSvc, X86.evalEvexMove]
    split
    · exact presVm_refl s
    · cases dst with
      | reg _ =>
        dsimp only []
        split
        · exact presVm_refl s
        · exact presVm_of_eq (by simp only [evalResult_pure_state, setRip_mem, writeZmmWidth_mem_eq])
            (by simp only [evalResult_pure_state, setRip_os, writeZmmWidth_os_eq])
            (by simp only [evalResult_pure_state, setRip_fsBase, writeZmmWidth_fsBase_eq])
            (by simp only [evalResult_pure_state, setRip_gsBase, writeZmmWidth_gsBase_eq])
      | mem _ =>
        cases src with
        | mem _ => exact presVm_refl s
        | reg _ =>
          dsimp only []
          split
          · exact presVm_refl s
          · rename_i m' hw; exact presVm_of_fields (evexWriteMaskedMem_memPresVm hw) rfl rfl rfl
  | evexMovGpr toVec isQ zreg rm =>
    dsimp only [X86.execInstWithSvc, X86.evalEvexMovGpr]
    split
    · exact presVm_refl s
    · cases toVec with
      | true =>
        simp only [↓reduceIte]
        split
        · exact presVm_refl s
        · exact presVm_of_eq (by simp only [evalResult_pure_state, setRip_mem, writeZmm_mem_eq])
            (by simp only [evalResult_pure_state, setRip_os, writeZmm_os_eq])
            (by simp only [evalResult_pure_state, setRip_fsBase, writeZmm_fsBase_eq])
            (by simp only [evalResult_pure_state, setRip_gsBase, writeZmm_gsBase_eq])
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases hw : X86.writeRmOperand s (if isQ then .Q64 else .D32) rm _ len with
        | error _ => exact presVm_refl s
        | ok s' => exact presVm_congr_right (writeRmOperand_presVm hw) (by simp) (by simp) (by simp) (by simp)
  | evexMovq dst src =>
    dsimp only [X86.execInstWithSvc, X86.evalEvexMovq]
    split
    · exact presVm_refl s
    · cases dst with
      | reg _ =>
        cases src with
        | reg _ =>
          exact presVm_of_eq (by simp only [evalResult_pure_state, setRip_mem, writeZmm_mem_eq])
            (by simp only [evalResult_pure_state, setRip_os, writeZmm_os_eq])
            (by simp only [evalResult_pure_state, setRip_fsBase, writeZmm_fsBase_eq])
            (by simp only [evalResult_pure_state, setRip_gsBase, writeZmm_gsBase_eq])
        | mem _ =>
          dsimp only []
          split
          · exact presVm_of_eq (by simp only [evalResult_pure_state, setRip_mem, writeZmm_mem_eq])
              (by simp only [evalResult_pure_state, setRip_os, writeZmm_os_eq])
              (by simp only [evalResult_pure_state, setRip_fsBase, writeZmm_fsBase_eq])
              (by simp only [evalResult_pure_state, setRip_gsBase, writeZmm_gsBase_eq])
          · exact presVm_refl s
      | mem _ =>
        cases src with
        | mem _ => exact presVm_refl s
        | reg _ =>
          dsimp only []
          split
          · rename_i m' hw; exact presVm_of_fields (writeOpSize_memPresVm hw) rfl rfl rfl
          · exact presVm_refl s
  | evexLaneXfer isExt op w dst src1 src2 imm mask =>
    dsimp only [X86.execInstWithSvc, X86.evalEvexLaneXfer]
    split
    · exact presVm_refl s
    · cases isExt with
      | true =>
        simp only [↓reduceIte]
        cases dst with
        | reg _ =>
          exact presVm_of_eq (by simp only [evalResult_pure_state, setRip_mem, writeZmmWidth_mem_eq])
            (by simp only [evalResult_pure_state, setRip_os, writeZmmWidth_os_eq])
            (by simp only [evalResult_pure_state, setRip_fsBase, writeZmmWidth_fsBase_eq])
            (by simp only [evalResult_pure_state, setRip_gsBase, writeZmmWidth_gsBase_eq])
        | mem _ =>
          dsimp only []
          split
          · exact presVm_refl s
          · split
            · exact presVm_refl s
            · rename_i m' hw; exact presVm_of_fields (evexWriteMaskedMem_memPresVm hw) rfl rfl rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases dst with
        | mem _ => exact presVm_refl s
        | reg _ =>
          dsimp only []
          split
          · exact presVm_refl s
          · exact presVm_of_eq (by simp only [evalResult_pure_state, setRip_mem, writeZmmWidth_mem_eq])
              (by simp only [evalResult_pure_state, setRip_os, writeZmmWidth_os_eq])
              (by simp only [evalResult_pure_state, setRip_fsBase, writeZmmWidth_fsBase_eq])
              (by simp only [evalResult_pure_state, setRip_gsBase, writeZmmWidth_gsBase_eq])
  | evexCompressExpand isComp sz w dst src mask =>
    exact evalEvexCompressExpand_presVm isComp sz w dst src mask len s
  | opmaskBin _ _ _ _ _ | opmaskNot _ _ _ | opmaskShift _ _ _ _ _ | opmaskTest _ _ _ _
  | evexUnary _ _ _ _ _ _ | evexBin _ _ _ _ _ _ | evexBinImm _ _ _ _ _ _ _
  | evexTernary _ _ _ _ _ _ _ | evexCmpMask _ _ _ _ _ _ | evexVecMaskCvt _ _ _ _ _
  | evexBroadcast _ _ _ _ _ | evexBroadcastGpr _ _ _ _ _ =>
    dsimp only [X86.execInstWithSvc, X86.evalOpmaskBin, X86.evalOpmaskNot, X86.evalOpmaskShift,
      X86.evalOpmaskTest, X86.evalEvexUnary, X86.evalEvexBin, X86.evalEvexBinImm,
      X86.evalEvexTernary, X86.evalEvexCmpMask, X86.evalEvexVecMaskCvt, X86.evalEvexBroadcast,
      X86.evalEvexBroadcastGpr]
    repeat (first
      | (with_reducible exact presVm_fault _ s)
      | (with_reducible exact presVm_writeZmmWidth_setRip _ _ _ _ s)
      | (with_reducible exact presVm_writeKMask_setRip _ _ _ s)
      | (with_reducible exact presVm_setRFlags_setRip _ _ s)
      | split)
  | movabs _ _ | movzx _ _ _ _ | movsx _ _ _ _ | movsxd _ _ _ | lea _ _ _
  | cmovcc _ _ _ _ | signExt _ | bswap _ _ | jmpRel _ | jmpInd _ | jccRel _ _
  | ret _ | syscall | hlt | ud2 | int3 | nop | pause | fence _ | cld | std
  | scas _ _ | cmps _ _ | movdToXmm _ _ | movqToXmm _ _ | pmovmskb _ _
  | sseShuffle _ _ _ _ | sseShiftImm _ _ _ | sseShiftReg _ _ _ | pextrw _ _ _
  | cvtss2sd _ _ | cvtsd2ss _ _ | ldmxcsr _ =>
    dsimp only [X86.execInstWithSvc]
    repeat (first | split | exact presVm_refl s | exact presVm_of_eq (by simp) (by simp) (by simp) (by simp))

/-- Every non-`SYSCALL` x86-64 instruction preserves `AllocVmPub`, `KeepsFrozen`, `os`, `fsBase`,
    and `gsBase` across `EvalResult.Agrees`. -/
theorem evalResult_agrees_presVm {inst : Instr} {len : Nat} {s s' : X86.State}
    (hag : (X86.execInstPure inst len s).Agrees s') :
    AllocVmPub.ofState s' = AllocVmPub.ofState s ∧
    s.mem.KeepsFrozen s'.mem ∧
    s'.os = s.os ∧ s'.fsBase = s.fsBase ∧ s'.gsBase = s.gsBase := by
  obtain ⟨⟨hp, ha, hkf⟩, ho, hfs, hgs⟩ := execInstPure_presVm inst len s
  rcases hag with ⟨_, _, _, _, _, _, _, hfs', hgs', hmem, _, _, hos⟩
  refine ⟨?_, hmem ▸ hkf, hos.trans ho, hfs'.trans hfs, hgs'.trans hgs⟩
  unfold AllocVmPub.ofState AllocVmPub.ofMemOs
  rw [hmem, hos, ho]
  congr 1
  · exact funext hp
  · exact funext ha

private theorem wrapSvcState_keepsFrozen (s sRaw : X86.State) :
    s.mem.KeepsFrozen (X86.wrapSvcState s sRaw).mem := by
  rw [keepsFrozen_iff_cells]
  intro a hfr
  unfold X86.wrapSvcState
  dsimp only []
  cases hc : s.mem.cells a with
  | none => simp [Mem.perm, hc] at hfr
  | some p =>
    rcases p with ⟨op, b⟩
    cases op with
    | none => simp [Mem.perm, hc] at hfr
    | some pv =>
      rcases pv with ⟨pm, vm⟩
      have hpf : pm.frozen = true := by simpa [Mem.perm, hc, Option.frozen] using hfr
      simp [hpf]

private theorem step_pureWithSvc_keepsFrozen {svc : X86.Syscall.SyscallRel}
    {threading : X86.ThreadingMode} {s s' : X86.State}
    (h : X86.Step (X86.Program.pureWithSvc svc threading) s s') :
    s.mem.KeepsFrozen s'.mem := by
  cases h with
  | exec _ _ _ _ hag => exact (evalResult_agrees_presVm hag).2.1
  | exec_nondet _ _ _ hhw =>
    rw [(X86.Model.nondetHwStep_preserves hhw).1]; exact keepsFrozen_refl s.mem
  | exec_svc _ _ hsvc =>
    rcases hsvc with ⟨sRaw, rcx', r11', _, rfl⟩
    exact wrapSvcState_keepsFrozen (X86.syscallPreState _ s) sRaw
  | halt_unmapped _ _ _ => exact keepsFrozen_refl s.mem
  | extern _ hext _ => cases hext
  | extern_fault _ hext _ => cases hext

/-- Every transition of `Step Program.pureMem` preserves frozen read-execute / read-only memory. -/
theorem step_pureMem_keepsFrozen {s s' : X86.State} (h : X86.Step X86.Program.pureMem s s') :
    s.mem.KeepsFrozen s'.mem :=
  step_pureWithSvc_keepsFrozen h

/-- Every transition of `Step Program.alloc` preserves frozen read-execute / read-only memory. -/
theorem step_alloc_keepsFrozen {s s' : X86.State} (h : X86.Step X86.Program.alloc s s') :
    s.mem.KeepsFrozen s'.mem :=
  step_pureWithSvc_keepsFrozen h

/-- Every transition of `Step Program.allocRand` preserves frozen read-execute / read-only memory. -/
theorem step_allocRand_keepsFrozen {s s' : X86.State} (h : X86.Step X86.Program.allocRand s s') :
    s.mem.KeepsFrozen s'.mem :=
  step_pureWithSvc_keepsFrozen h

/-- `Mem.writeBytes` preserves `AllocVmPub` identically (used by `SYS_getrandom`). -/
theorem writeBytes_allocVmPub (m : X86.Memory) (os : LinuxOsState) (addr : BitVec 64)
    (bs : List (BitVec 8)) :
    AllocVmPub.ofMemOs (m.writeBytes addr bs) os = AllocVmPub.ofMemOs m os := by
  unfold AllocVmPub.ofMemOs
  congr 1
  · exact funext (AtomSep.LinuxMem.writeBytes_perm m addr bs)
  · exact funext (AtomSep.LinuxMem.writeBytes_anon m addr bs)

/-! ## 2. Code-Loading Helpers & x86-64 Syscall Step Specifications -/

/-- `SpecsX86.CodeBytesLoaded` is preserved across any `KeepsFrozen` memory transition. -/
theorem codeBytesLoaded_of_keepsFrozen {base : BitVec 64} {bytes : List (BitVec 8)}
    {m0 m : X86.Memory} (hkf : m0.KeepsFrozen m)
    (hcode : SpecsX86.CodeBytesLoaded base bytes m0) :
    SpecsX86.CodeBytesLoaded base bytes m := by
  intro i hi
  obtain ⟨hp, hlf, hr⟩ := hcode i hi
  have hfr : (m0.perm (base + BitVec.ofNat 64 i)).frozen = true := by rw [hp]; decide
  have hcell := keepsFrozen_iff_cells.mp hkf (base + BitVec.ofNat 64 i) hfr
  exact ⟨by simp only [Mem.perm, hcell]; exact hp,
    by simp only [AsmCore.Mem.isLazyFree, hcell]; exact hlf,
    by simp only [Mem.read8, hcell]; exact hr⟩

/-- Extract a contiguous slice `SpecsX86.CodeBytesLoaded (base + off) ((code.drop off).take len)`
    from a larger `SpecsX86.CodeBytesLoaded base code m`. -/
theorem codeBytesLoaded_slice {base : BitVec 64} {code : List (BitVec 8)} {m : X86.Memory}
    (off len : Nat) (hle : off + len ≤ code.length)
    (hcode : SpecsX86.CodeBytesLoaded base code m) :
    SpecsX86.CodeBytesLoaded (base + BitVec.ofNat 64 off) ((code.drop off).take len) m := by
  intro i hi
  have hlen_slice : ((code.drop off).take len).length = len := by
    rw [List.length_take, List.length_drop]; omega
  have hi_len : i < len := hlen_slice ▸ hi
  have hadd : (base + BitVec.ofNat 64 off) + BitVec.ofNat 64 i = base + BitVec.ofNat 64 (off + i) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have h1 := hcode (off + i) (by omega)
  have hget : ((code.drop off).take len)[i]'hi = code[off + i]'(by omega) := by
    rw [List.getElem_take, List.getElem_drop]
  rw [hadd, hget]
  exact h1

/-- Any `SpecsX86.CodeBytesLoaded pc X86.Reaches.syscallBytes m` fetches `(.syscall, 2)` under
    `X86.Program.pureMem`. -/
theorem fetchMem_syscall_of_codeBytesLoaded {pc : BitVec 64} {m : X86.Memory}
    (hcode : SpecsX86.CodeBytesLoaded pc X86.Reaches.syscallBytes m) :
    X86.Program.pureMem.fetchMem m pc = some (.syscall, 2) := by
  unfold X86.CpuProgram.fetchMem
  dsimp only [X86.Program.pureMem, X86.Program.pureWithSvc, X86.CpuProgram.ofSvc,
    X86.CpuProgram.externAt?, X86.CpuProgram.hookAtOff?]
  exact X86.fetchInst_of_rx_bytes (bs := X86.Reaches.syscallBytes)
    (by decide) (by decide) (by decide) hcode

private theorem remapRw_keepsFrozen (m : X86.Memory) (oldBase : BitVec 64) (oldSize : Nat)
    (newBase : BitVec 64) (newSize : Nat) :
    m.KeepsFrozen (m.remapRw oldBase oldSize newBase newSize) := by
  rw [keepsFrozen_iff_cells]
  intro a hfr
  unfold Mem.remapRw
  simp [hfr]

private theorem bv64_toNat_lt_of_sub_lt {base a : BitVec 64} {len : Nat}
    (hlim : base.toNat + len ≤ X86_USER_VA_LIMIT.toNat) (hlt : (a - base).toNat < len) :
    a.toNat < X86_USER_VA_LIMIT.toNat := by
  have hba : base.toNat + (a - base).toNat < 2 ^ 64 := by
    have : X86_USER_VA_LIMIT.toNat < 2 ^ 64 := by decide
    omega
  have ha_eq : a.toNat = base.toNat + (a - base).toNat := by
    have h := congrArg BitVec.toNat (show a = base + (a - base) by bv_omega)
    rwa [BitVec.toNat_add, Nat.mod_eq_of_lt hba] at h
  omega

private theorem mapZero_userVaMapped {m : X86.Memory} {base : BitVec 64} {len : Nat}
    (hva : SpecsX86.UserVaMapped m) (hlim : base.toNat + len ≤ X86_USER_VA_LIMIT.toNat) :
    SpecsX86.UserVaMapped (m.mapZero base len) := fun a hm => by
  rw [mapZero_perm] at hm
  split at hm
  · next hc =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact bv64_toNat_lt_of_sub_lt hlim hc.1
  · exact hva a hm

private theorem setPermNonFrozen_userVaMapped {m : X86.Memory} {base : BitVec 64} {len : Nat}
    {p : Perm} (hva : SpecsX86.UserVaMapped m) :
    SpecsX86.UserVaMapped (m.setPermNonFrozen base len p) := fun a hm => by
  rw [setPermNonFrozen_perm] at hm
  split at hm
  · next hc =>
    simp only [Bool.and_eq_true] at hc
    exact hva a hc.1.2
  · exact hva a hm

private theorem unmapNonFrozen_userVaMapped {m : X86.Memory} {base : BitVec 64} {len : Nat}
    (hva : SpecsX86.UserVaMapped m) :
    SpecsX86.UserVaMapped (m.unmapNonFrozen base len) := fun a hm => by
  rw [unmapNonFrozen_perm] at hm
  split at hm
  · cases hm
  · exact hva a hm

private theorem remapRw_userVaMapped {m : X86.Memory} {oldBase newBase : BitVec 64}
    {oldSize newSize : Nat}
    (hva : SpecsX86.UserVaMapped m) (hlim : newBase.toNat + newSize ≤ X86_USER_VA_LIMIT.toNat) :
    SpecsX86.UserVaMapped (m.remapRw oldBase oldSize newBase newSize) := fun a hm => by
  rw [remapRw_perm] at hm
  split at hm
  · exact hva a hm
  · split at hm
    · next hlt => exact bv64_toNat_lt_of_sub_lt hlim hlt
    · split at hm
      · cases hm
      · exact hva a hm

private theorem writeBytes_userVaMapped {m : X86.Memory} {addr : BitVec 64} {bs : List (BitVec 8)}
    (hva : SpecsX86.UserVaMapped m) :
    SpecsX86.UserVaMapped (m.writeBytes addr bs) := fun a hm => by
  rw [AtomSep.LinuxMem.writeBytes_perm] at hm
  exact hva a hm

private theorem stepEffects_syscall_eq {prog : X86.Program} {s s' : X86.State}
    (hfetch : prog.fetchMem s.mem s.rip = some (.syscall, 2)) :
    X86.stepEffects prog s s' = .pc s.rip :: X86.linuxSvcEffects s s' := by
  unfold X86.stepEffects; rw [hfetch]; rfl

private theorem applySyscall_afterSyscall_regs (s : X86.State) (m' : X86.Memory)
    (os' : LinuxOsState) (ret rcx' r11' : BitVec 64) :
    let s' := ((X86.applySyscallResult (X86.syscallPreState 2 s)
        (SyscallResult.retVal m' os' ret)).writeReg64 .rcx rcx').writeReg64 .r11 r11'
    s'.mem = m' ∧ s'.os = os' ∧ s'.status = .Running ∧
    s'.rip = s.rip + 2#64 ∧
    s'.fsBase = s.fsBase ∧ s'.gsBase = s.gsBase ∧
    s'.readReg64 .rax = ret ∧
    X86Regs.ofState s' = X86.Reaches.afterSyscallRegs (X86Regs.ofState s) rcx' r11' ret := by
  unfold X86.applySyscallResult X86.syscallPreState X86.Reaches.afterSyscallRegs
  simp only [SyscallResult.retVal, ↓reduceIte, CpuState.writeReg64, CpuState.readReg64,
    CpuState.setRip, RegFile.get, RegFile.set]
  refine ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, rfl⟩

private theorem syscall_alloc_mmap {s s' : X86.State} (h : s.readReg64 .rax = __NR_mmap) :
    X86.Syscall.alloc s s' ↔ X86.execMmapRel s s' := by
  simp only [X86.Syscall.alloc, X86.Syscall.dispatch, h]; rfl

private theorem syscall_alloc_mremap {s s' : X86.State} (h : s.readReg64 .rax = __NR_mremap) :
    X86.Syscall.alloc s s' ↔ X86.execMremapRel s s' := by
  simp only [X86.Syscall.alloc, X86.Syscall.dispatch, h]; rfl

private theorem syscall_alloc_munmap {s s' : X86.State} (h : s.readReg64 .rax = __NR_munmap) :
    X86.Syscall.alloc s s' ↔ s' = X86.liftHandler AsmCore.execMunmap s := by
  simp only [X86.Syscall.alloc, X86.Syscall.dispatch, h]; rfl

private theorem syscall_allocRand_getrandom {s s' : X86.State}
    (h : s.readReg64 .rax = __NR_getrandom) :
    X86.Syscall.allocRand s s' ↔ X86.execGetrandomRel s s' := by
  simp only [X86.Syscall.allocRand, X86.Syscall.dispatch, h]; rfl

private theorem step_pureWithSvc_of_svc_handler {svc : X86.Syscall.SyscallRel}
    {s sRaw : X86.State} (rcx' r11' : BitVec 64)
    (hrun : s.status = .Running)
    (hfetch : (X86.Program.pureWithSvc svc).fetchMem s.mem s.rip = some (.syscall, 2))
    (hsvc : svc (X86.syscallPreState 2 s) sRaw)
    (hkf : s.mem.KeepsFrozen sRaw.mem) :
    X86.Step (X86.Program.pureWithSvc svc) s ((sRaw.writeReg64 .rcx rcx').writeReg64 .r11 r11') := by
  have hstep : X86.Step (X86.Program.pureWithSvc svc) s
      (((X86.wrapSvcState (X86.syscallPreState 2 s) sRaw).writeReg64 .rcx rcx').writeReg64 .r11 r11') :=
    X86.Step.exec_svc hrun hfetch ⟨sRaw, rcx', r11', hsvc, rfl⟩
  have hwrap : X86.wrapSvcState (X86.syscallPreState 2 s) sRaw = sRaw :=
    X86.Model.wrapSvcState_eq_of_keeps_frozen (keepsFrozen_iff_cells.mp hkf)
  rwa [hwrap] at hstep

private theorem pageAlignUp_pos_of_pos {n : Nat} (h : 0 < n) : 0 < AsmCore.pageAlignUp n := by
  unfold AsmCore.pageAlignUp AsmCore.PAGE_SIZE; omega

/-- Public base address chosen by `oracle` for a non-fixed anonymous `SYS_mmap` query. -/
@[expose] def allocMmapBase (oracle : SpecsX86.AllocOracle) (vm : AllocVmPub)
    (ct : List X86.Effect) (a0 a1 prot flags : BitVec 64) : BitVec 64 :=
  SpecsX86.AllocOutcome.casesOn (oracle (vm.mkQuery ct __NR_mmap a0 a1 prot flags 0#64 0#64))
    (fun b => b) 0#64 0#64

/-- Public return value chosen by `oracle` for a `SYS_mremap(..., MREMAP_MAYMOVE)` query. -/
@[expose] def allocMremapRet (oracle : SpecsX86.AllocOracle) (vm : AllocVmPub)
    (ct : List X86.Effect) (oldBase oldLen newLen : BitVec 64) : BitVec 64 :=
  SpecsX86.AllocOutcome.casesOn
    (oracle (vm.mkQuery ct __NR_mremap oldBase oldLen newLen MREMAP_MAYMOVE 0#64 0#64))
    (fun r => r) 0#64 0#64

/-- Public preconditions ensuring a non-fixed anonymous `SYS_mmap` (`PROT_RW` or `PROT_NONE`)
    cannot fail with `-ENOMEM`, `-EINVAL`, `.OutOfMemory`, or `.Exception`. -/
@[expose] def MmapAnonReady (vm : AllocVmPub) (len : BitVec 64) (prot flags : BitVec 64) : Prop :=
  0 < len.toNat ∧
  (prot = MMAP_PROT_RW ∨ prot = MMAP_PROT_NONE) ∧
  (flags = MMAP_FLAGS_PRIVATE_ANON ∨ flags = MMAP_FLAGS_PRIVATE_ANON_STACK) ∧
  let size := AsmCore.pageAlignUp len.toNat
  vm.rlimitAsExceeded size = false ∧
  (prot = MMAP_PROT_RW → vm.rlimitDataExceeded size = false ∧ size ≤ vm.physMemAvail) ∧
  (∃ b : BitVec 64, X86.ValidMmapAddr vm.toMem b size)

private theorem execMmapAt_rw_eq {m : X86.Memory} {os : LinuxOsState} {base : BitVec 64}
    {size : Nat} (hpos : 0 < size) (has : os.rlimitAsExceeded size = false)
    (hdata : os.rlimitDataExceeded size = false) (hphys : size ≤ os.physMemAvail) :
    AsmCore.execMmapAt m os base size MMAP_PROT_RW =
      SyscallResult.retVal (m.mapZero base size)
        (((os.setPhysMemAvail (os.physMemAvail - size)).setVmAccounting
          (os.totalVm + size) (os.dataVm + size)).clearStackRange base size)
        base := by
  unfold AsmCore.execMmapAt
  have hp_ne : (MMAP_PROT_RW == MMAP_PROT_NONE) = false := by decide
  have hp_ne_r : (MMAP_PROT_RW == MMAP_PROT_READ) = false := by decide
  simp [hp_ne, hp_ne_r, hpos, has, hdata, hphys]

private theorem execMmapAt_protNone_eq {m : X86.Memory} {os : LinuxOsState} {base : BitVec 64}
    {size : Nat} (hpos : 0 < size) (has : os.rlimitAsExceeded size = false) :
    AsmCore.execMmapAt m os base size MMAP_PROT_NONE =
      SyscallResult.retVal ((m.mapZero base size).setPermNonFrozen base size Perm.protNone)
        ((os.setVmAccounting (os.totalVm + size) os.dataVm).clearStackRange base size)
        base := by
  unfold AsmCore.execMmapAt
  simp [hpos, has]

private theorem execMmapAt_allocVmPub {s : X86.State} {vm : AllocVmPub} {base : BitVec 64}
    {size : Nat} {prot : BitVec 64}
    (hvm : AllocVmPub.ofState s = vm) (hpos : 0 < size)
    (hprot : prot = MMAP_PROT_RW ∨ prot = MMAP_PROT_NONE)
    (has : vm.rlimitAsExceeded size = false)
    (hrw : prot = MMAP_PROT_RW → vm.rlimitDataExceeded size = false ∧ size ≤ vm.physMemAvail) :
    let r := AsmCore.execMmapAt s.mem s.os base size prot
    AllocVmPub.ofMemOs r.mem r.os = vm.afterMmapAnon base size prot := by
  have has_s : s.os.rlimitAsExceeded size = false := by
    rw [AllocVmPub.rlimitAsExceeded_of_state hvm]; exact has
  have has_v : vm.toOs.rlimitAsExceeded size = false := has
  have hphys_eq : s.os.physMemAvail = vm.physMemAvail := congrArg AllocVmPub.physMemAvail hvm
  rcases hprot with rfl | rfl
  · obtain ⟨hdata, hphys⟩ := hrw rfl
    have hdata_s : s.os.rlimitDataExceeded size = false := by
      rw [AllocVmPub.rlimitDataExceeded_of_state hvm]; exact hdata
    have hphys_s : size ≤ s.os.physMemAvail := hphys_eq.symm ▸ hphys
    simp only [AllocVmPub.afterMmapAnon,
      execMmapAt_rw_eq hpos has_s hdata_s hphys_s,
      execMmapAt_rw_eq hpos has_v hdata hphys]
    have hperm_eq : (s.mem.mapZero base size).perm = (vm.toMem.mapZero base size).perm := by
      funext a; simp only [mapZero_perm, AllocVmPub.toMem_perm_of_state hvm]
    have hanon_eq : (s.mem.mapZero base size).isAnon = (vm.toMem.mapZero base size).isAnon := by
      funext a; simp only [mapZero_isAnon, AllocVmPub.toMem_perm_of_state hvm,
        AllocVmPub.toMem_isAnon_of_state hvm]
    unfold AllocVmPub.ofMemOs LinuxOsState.setPhysMemAvail LinuxOsState.setVmAccounting
      AsmCore.LinuxOsState.clearStackRange AllocVmPub.toOs
    dsimp only [SyscallResult.retVal]
    rw [hperm_eq, hanon_eq]
    subst hvm; rfl
  · simp only [AllocVmPub.afterMmapAnon,
      execMmapAt_protNone_eq hpos has_s,
      execMmapAt_protNone_eq hpos has_v]
    have hperm_eq : ((s.mem.mapZero base size).setPermNonFrozen base size Perm.protNone).perm =
        ((vm.toMem.mapZero base size).setPermNonFrozen base size Perm.protNone).perm := by
      funext a; simp only [setPermNonFrozen_perm, mapZero_perm, AllocVmPub.toMem_perm_of_state hvm]
    have hanon_eq : ((s.mem.mapZero base size).setPermNonFrozen base size Perm.protNone).isAnon =
        ((vm.toMem.mapZero base size).setPermNonFrozen base size Perm.protNone).isAnon := by
      funext a; simp only [setPermNonFrozen_isAnon, mapZero_isAnon,
        AllocVmPub.toMem_perm_of_state hvm, AllocVmPub.toMem_isAnon_of_state hvm]
    unfold AllocVmPub.ofMemOs LinuxOsState.setVmAccounting
      AsmCore.LinuxOsState.clearStackRange AllocVmPub.toOs
    dsimp only [SyscallResult.retVal]
    rw [hperm_eq, hanon_eq]
    subst hvm; rfl

/-- Oracle resolution and step specification for a non-fixed anonymous Linux x86-64 `SYS_mmap` (`9`,
    `PROT_RW` or `PROT_NONE`), havocing `rcx`/`r11` via `X86.Reaches.afterSyscallRegs`. -/
theorem allocOracle_mmap_anon_spec {oracle : SpecsX86.AllocOracle}
    (horacle : oracle.Valid) {s : X86.State} {tr ct : List X86.Effect} {vm : AllocVmPub}
    (hrun : s.status = .Running)
    (hfetch : X86.Program.pureMem.fetchMem s.mem s.rip = some (.syscall, 2))
    (hct : AsmCore.ctTrace? tr = some ct)
    (hvm : AllocVmPub.ofState s = vm)
    (hnr : s.readReg64 .rax = __NR_mmap)
    (hoff0 : s.readReg64 .r9 = 0#64)
    (hready : MmapAnonReady vm (s.readReg64 .rsi) (s.readReg64 .rdx) (s.readReg64 .r10)) :
    let a0 := s.readReg64 .rdi
    let a1 := s.readReg64 .rsi
    let prot := s.readReg64 .rdx
    let flags := s.readReg64 .r10
    let size := AsmCore.pageAlignUp a1.toNat
    let base := allocMmapBase oracle vm ct a0 a1 prot flags
    let r := AsmCore.execMmapAt s.mem s.os base size prot
    oracle (SpecsX86.AllocQuery.ofState tr s) = .ret base ∧
    X86.ValidMmapAddr vm.toMem base size ∧
    (∃ s', SpecsX86.EnvModel.linuxAlloc.step oracle tr s s') ∧
    (∀ s', SpecsX86.EnvModel.linuxAlloc.step oracle tr s s' →
      s'.mem = r.mem ∧
      s'.os = r.os ∧
      s'.status = .Running ∧
      s'.rip = s.rip + 2#64 ∧
      (∃ rcx' r11', X86Regs.ofState s' = X86.Reaches.afterSyscallRegs (X86Regs.ofState s) rcx' r11' base) ∧
      s'.fsBase = s.fsBase ∧
      s'.gsBase = s.gsBase ∧
      AllocVmPub.ofState s' = vm.afterMmapAnon base size prot ∧
      s.mem.KeepsFrozen s'.mem ∧
      X86.stepEffects X86.Program.pureMem s s' =
        [.pc s.rip, .svcObs __NR_mmap [a0, a1, prot, flags, 0#64, 0#64, base]]) := by
  intro a0 a1 prot flags size base r
  obtain ⟨hlen_pos, hprot, hflags, has, hrw, ⟨bEx, hbEx⟩⟩ := hready
  have hphys_eq : s.os.physMemAvail = vm.physMemAvail := congrArg AllocVmPub.physMemAvail hvm
  have hsize_pos : 0 < size := pageAlignUp_pos_of_pos hlen_pos
  have hflags_anon : ((flags &&& 0x20#64) == 0#64) = false := by
    dsimp only [flags]
    rcases hflags with h | h <;> rw [h] <;> decide
  have hq_eq : SpecsX86.AllocQuery.ofState tr s =
      vm.mkQuery ct __NR_mmap a0 a1 prot flags 0#64 0#64 := by
    rw [allocQuery_ofState_eq_mkQuery hct hvm, hnr, hoff0]
    have hne_mr : (__NR_mmap == __NR_mremap) = false := by decide
    simp only [AllocVmPub.mkQuery, a0, a1, prot, flags, hflags_anon, hne_mr, Bool.and_false,
      Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  have hfetch_a : X86.Program.alloc.fetchMem s.mem s.rip = some (.syscall, 2) := hfetch
  have halloc : SpecsX86.isAllocSvc X86.Program.alloc s = true := by
    simp [SpecsX86.isAllocSvc, hfetch_a, hnr]
  have has_s : s.os.rlimitAsExceeded size = false := by
    rw [AllocVmPub.rlimitAsExceeded_of_state hvm]; exact has
  have hstep_char : ∀ s', X86.Step X86.Program.alloc s s' →
      ∃ b rcx' r11', X86.ValidMmapAddr s.mem b size ∧
        s' = ((X86.applySyscallResult (X86.syscallPreState 2 s)
          (AsmCore.execMmapAt s.mem s.os b size prot)).writeReg64 .rcx rcx').writeReg64 .r11 r11' ∧
        s'.status = .Running ∧ s'.readReg64 .rax = b := by
    intro s' hs'
    cases hs' with
    | exec _ hfetch' hnsvc _ _ =>
      rw [hfetch_a] at hfetch'; injection hfetch' with hp; injection hp with hi _; exact absurd hi.symm hnsvc
    | exec_nondet _ hfetch' hnondet _ =>
      rw [hfetch_a] at hfetch'; injection hfetch' with hp; injection hp with hi _; subst hi; cases hnondet
    | halt_unmapped _ hfetch' _ => rw [hfetch_a] at hfetch'; cases hfetch'
    | extern _ hext _ => cases hext
    | extern_fault _ hext _ => cases hext
    | exec_svc _ hfetch' hsvc =>
      rw [hfetch_a] at hfetch'; injection hfetch' with hp; injection hp with _ hl; subst hl
      rcases hsvc with ⟨sRaw, rcx', r11', hstd, rfl⟩
      have hpre_eq : X86.syscallPreState 2 s = X86.Model.syscallPreState s := rfl
      rw [hpre_eq] at hstd ⊢
      have hrax_pre : (X86.Model.syscallPreState s).readReg64 .rax = __NR_mmap := by
        rw [X86.Model.rax_syscallPreState]; exact hnr
      have hrel := (syscall_alloc_mmap hrax_pre).mp hstd
      unfold X86.execMmapRel X86.liftRel AsmCore.execMmapRel at hrel
      rw [X86.Model.x86Args_syscallPreState] at hrel
      dsimp only [X86.x86Args, X86.x86Abi] at hrel
      have hc1 : ((s.readReg64 .rdx != MMAP_PROT_RW && s.readReg64 .rdx != MMAP_PROT_NONE &&
            s.readReg64 .rdx != MMAP_PROT_READ) ||
          !AsmCore.mmapFlagsSupported (s.readReg64 .r10) ||
          s.readReg64 .r9 != 0#64) = false := by
        rw [hoff0]
        rcases hprot with h1 | h1 <;> rcases hflags with h2 | h2 <;> rw [h1, h2] <;> decide
      have hlen_ne : ((s.readReg64 .rsi).toNat == 0) = false := beq_false_of_ne (by omega)
      have hlen_le : (!decide ((s.readReg64 .rsi).toNat ≤ 2 ^ 64 - PAGE_SIZE)) = false := by
        have hsz_le : AsmCore.pageAlignUp (s.readReg64 .rsi).toNat ≤ X86_USER_VA_LIMIT.toNat := by
          have := hbEx.2.2.2.2.1; omega
        have hle : (s.readReg64 .rsi).toNat ≤ AsmCore.pageAlignUp (s.readReg64 .rsi).toNat := by
          unfold AsmCore.pageAlignUp PAGE_SIZE; omega
        have hva : X86_USER_VA_LIMIT.toNat ≤ 2 ^ 64 - PAGE_SIZE := by decide
        have : (s.readReg64 .rsi).toNat ≤ 2 ^ 64 - PAGE_SIZE := by omega
        simp [this]
      have hfix_nr : ((s.readReg64 .r10 &&& MAP_FIXED_NOREPLACE) != 0#64) = false := by
        rcases hflags with h | h <;> rw [h] <;> decide
      have hfix_ne : ((s.readReg64 .r10 &&& MAP_FIXED) != 0#64) = false := by
        rcases hflags with h | h <;> rw [h] <;> decide
      simp only [hc1, hlen_ne, hlen_le, hfix_nr, hfix_ne, Bool.false_eq_true, ↓reduceIte] at hrel
      rcases hrel with ⟨b, hb, hsRaw⟩ | ⟨hno, _⟩
      · have hres_eq : ∃ m' os', AsmCore.execMmapAt s.mem s.os b size prot = SyscallResult.retVal m' os' b ∧
            s.mem.KeepsFrozen m' := by
          dsimp only [prot]
          rcases hprot with hp | hp
          · obtain ⟨hdata, hphys⟩ := hrw hp
            have hdata_s : s.os.rlimitDataExceeded size = false := by
              rw [AllocVmPub.rlimitDataExceeded_of_state hvm]; exact hdata
            have hphys_s : size ≤ s.os.physMemAvail := hphys_eq.symm ▸ hphys
            rw [hp, execMmapAt_rw_eq hsize_pos has_s hdata_s hphys_s]
            exact ⟨_, _, rfl, keepsFrozen_iff_cells.mpr (AtomSep.LinuxMem.mapZero_keepsFrozen s.mem b size)⟩
          · rw [hp, execMmapAt_protNone_eq hsize_pos has_s]
            exact ⟨_, _, rfl, keepsFrozen_trans
              (keepsFrozen_iff_cells.mpr (AtomSep.LinuxMem.mapZero_keepsFrozen s.mem b size))
              (keepsFrozen_iff_cells.mpr (AtomSep.LinuxMem.setPermNonFrozen_keepsFrozen _ b size Perm.protNone))⟩
        obtain ⟨m', os', hrv, hkf⟩ := hres_eq
        have hwrap : X86.wrapSvcState (X86.Model.syscallPreState s) sRaw = sRaw :=
          X86.Model.wrapSvcState_eq_of_keeps_frozen (keepsFrozen_iff_cells.mp (by
            rw [hsRaw]; change s.mem.KeepsFrozen (X86.applySyscallResult (X86.Model.syscallPreState s)
              (AsmCore.execMmapAt s.mem s.os b size prot)).mem
            rw [hrv]; exact hkf))
        have hf := applySyscall_afterSyscall_regs s m' os' b rcx' r11'
        rw [hwrap, hsRaw, ← hpre_eq]
        refine ⟨b, rcx', r11', hb, rfl, ?_, ?_⟩
        · simp only [syscallPreState_mem, syscallPreState_os]; rw [hrv]; exact hf.2.2.1
        · simp only [syscallPreState_mem, syscallPreState_os]; rw [hrv]; exact hf.2.2.2.2.2.2.1
      · exact False.elim (hno ⟨bEx, (validMmapAddr_toMem_iff hvm).mp hbEx⟩)
  obtain ⟨sW, hsW_step, hsW_match⟩ := horacle tr s hrun halloc
  obtain ⟨bW, rcxW, r11W, hbW, hsW_eq, hsW_run, hsW_rax⟩ := hstep_char sW hsW_step
  have hor_ret : oracle (SpecsX86.AllocQuery.ofState tr s) = .ret bW := by
    cases ho : oracle (SpecsX86.AllocQuery.ofState tr s) with
    | ret rax =>
      rw [ho] at hsW_match
      exact congrArg SpecsX86.AllocOutcome.ret (hsW_rax.symm.trans hsW_match.2).symm
    | oom =>
      rw [ho] at hsW_match; dsimp only [SpecsX86.AllocOutcome.Matches] at hsW_match
      rw [hsW_run] at hsW_match; cases hsW_match
    | trap =>
      rw [ho] at hsW_match; dsimp only [SpecsX86.AllocOutcome.Matches] at hsW_match
      rcases hsW_match with ⟨_, h⟩; rw [hsW_run] at h; cases h
  have hbase_eq : base = bW := by
    dsimp only [base, allocMmapBase]
    rw [← hq_eq, hor_ret]
  have hb_valid_vm : X86.ValidMmapAddr vm.toMem base size := by
    rw [hbase_eq]; exact (validMmapAddr_toMem_iff hvm).mpr hbW
  have hbase_ret : oracle (SpecsX86.AllocQuery.ofState tr s) = .ret base := hbase_eq ▸ hor_ret
  refine ⟨hbase_ret, hb_valid_vm, ⟨sW, hsW_step, fun _ => hsW_match⟩, fun s' ⟨hs'_step, hs'_match⟩ => ?_⟩
  obtain ⟨b', rcx', r11', hb', hs'_eq, hs'_run, hs'_rax⟩ := hstep_char s' hs'_step
  have hmatch' := hs'_match halloc
  rw [hbase_ret] at hmatch'
  have hb'_eq : b' = base := hs'_rax.symm.trans hmatch'.2
  subst hb'_eq
  have hres_eq : ∃ m' os', r = SyscallResult.retVal m' os' base ∧ s.mem.KeepsFrozen m' := by
    dsimp only [r, prot]
    rcases hprot with hp | hp
    · obtain ⟨hdata, hphys⟩ := hrw hp
      have hdata_s : s.os.rlimitDataExceeded size = false := by
        rw [AllocVmPub.rlimitDataExceeded_of_state hvm]; exact hdata
      have hphys_s : size ≤ s.os.physMemAvail := hphys_eq.symm ▸ hphys
      rw [hp, execMmapAt_rw_eq hsize_pos has_s hdata_s hphys_s]
      exact ⟨_, _, rfl, keepsFrozen_iff_cells.mpr (AtomSep.LinuxMem.mapZero_keepsFrozen s.mem base size)⟩
    · rw [hp, execMmapAt_protNone_eq hsize_pos has_s]
      exact ⟨_, _, rfl, keepsFrozen_trans
        (keepsFrozen_iff_cells.mpr (AtomSep.LinuxMem.mapZero_keepsFrozen s.mem base size))
        (keepsFrozen_iff_cells.mpr (AtomSep.LinuxMem.setPermNonFrozen_keepsFrozen _ base size Perm.protNone))⟩
  obtain ⟨m', os', hrv, hkf⟩ := hres_eq
  have hrv' : AsmCore.execMmapAt s.mem s.os base size prot = SyscallResult.retVal m' os' base := hrv
  have hf := applySyscall_afterSyscall_regs s m' os' base rcx' r11'
  have hmem_s' : s'.mem = r.mem := by rw [hs'_eq, hrv', hrv]; exact hf.1
  have hos_s' : s'.os = r.os := by rw [hs'_eq, hrv', hrv]; exact hf.2.1
  refine ⟨hmem_s', hos_s', hs'_run, by rw [hs'_eq, hrv']; exact hf.2.2.2.1,
    ⟨rcx', r11', by rw [hs'_eq, hrv']; exact hf.2.2.2.2.2.2.2⟩,
    by rw [hs'_eq, hrv']; exact hf.2.2.2.2.1,
    by rw [hs'_eq, hrv']; exact hf.2.2.2.2.2.1, ?_, ?_, ?_⟩
  · unfold AllocVmPub.ofState; rw [hmem_s', hos_s']
    exact execMmapAt_allocVmPub hvm hsize_pos hprot has hrw
  · rw [hmem_s', hrv]; exact hkf
  · rw [stepEffects_syscall_eq hfetch]
    simp only [X86.linuxSvcEffects, hs'_run, hnr, hs'_rax, hoff0, a0, a1, prot, flags, hflags_anon,
      __NR_mmap, Bool.false_eq_true, ↓reduceIte]
    rfl

/-- Public preconditions ensuring Linux x86-64 `SYS_mremap(oldBase, oldLen, newLen, MREMAP_MAYMOVE)`
    cannot trap, `-EINVAL`, or `.OutOfMemory`. -/
@[expose] def MremapMaymoveReady (vm : AllocVmPub) (oldBase oldLen newLen : BitVec 64) : Prop :=
  let oldAligned := AsmCore.pageAlignUp oldLen.toNat
  let newAligned := AsmCore.pageAlignUp newLen.toNat
  oldBase.toNat % PAGE_SIZE = 0 ∧
  0 < oldLen.toNat ∧ oldLen.toNat ≤ 2 ^ 64 - PAGE_SIZE ∧
  0 < newLen.toNat ∧ newLen.toNat ≤ X86_USER_VA_LIMIT.toNat ∧
  oldBase.toNat + oldAligned ≤ X86_USER_VA_LIMIT.toNat ∧
  vm.toMem.allPerm (· == some Perm.rw) oldBase oldAligned = true ∧
  vm.toMem.allAnon oldBase oldAligned = true ∧
  (oldAligned < newAligned →
    vm.rlimitAsExceeded (newAligned - oldAligned) = false ∧
    (!vm.isStackByte oldBase → vm.rlimitDataExceeded (newAligned - oldAligned) = false)) ∧
  newAligned ≤ vm.physMemAvail + oldAligned

private theorem enomem_ge_userVa : X86_USER_VA_LIMIT.toNat ≤ (-ENOMEM : BitVec 64).toNat := by decide
private theorem efault_ge_userVa : X86_USER_VA_LIMIT.toNat ≤ (EFAULT_RET : BitVec 64).toNat := by decide

private theorem mremapMove_allocVmPub {s : X86.State} {vm : AllocVmPub}
    {oldBase newBase : BitVec 64} {oldAligned newAligned : Nat}
    (hvm : AllocVmPub.ofState s = vm) :
    let isStackVma := s.os.isStackByte oldBase
    let newTotal :=
      if decide (oldAligned ≤ newAligned) then s.os.totalVm + (newAligned - oldAligned)
      else s.os.totalVm - (oldAligned - newAligned)
    let newData :=
      if decide (oldAligned ≤ newAligned) then
        s.os.dataVm + (if isStackVma then 0 else newAligned - oldAligned)
      else
        s.os.dataVm - s.mem.countDataRw s.os.isStackByte
          (oldBase + BitVec.ofNat 64 newAligned) (oldAligned - newAligned)
    let mem' := s.mem.remapRw oldBase oldAligned newBase newAligned
    let os' := ((s.os.setPhysMemAvail (s.os.physMemAvail + oldAligned - newAligned)).setVmAccounting
      newTotal newData).remapStackRange oldBase oldAligned newBase newAligned isStackVma
    AllocVmPub.ofMemOs mem' os' = vm.afterMremapMove oldBase oldAligned newBase newAligned := by
  dsimp only [AllocVmPub.afterMremapMove, AllocVmPub.ofMemOs,
    LinuxOsState.setPhysMemAvail, LinuxOsState.setVmAccounting, AsmCore.LinuxOsState.remapStackRange,
    AllocVmPub.toOs]
  have hcnt :
      vm.toMem.countDataRw vm.isStackByte (oldBase + BitVec.ofNat 64 newAligned) (oldAligned - newAligned) =
      s.mem.countDataRw s.os.isStackByte (oldBase + BitVec.ofNat 64 newAligned) (oldAligned - newAligned) := by
    have hstk : vm.isStackByte = s.os.isStackByte := by rw [← hvm]; rfl
    rw [hstk]
    exact countDataRw_congr_perm (AllocVmPub.toMem_perm_of_state hvm) _ _ _
  rw [hcnt]
  have h1 : AllocVmPub.ofState s = vm := hvm
  subst h1
  congr 1
  · funext a
    simp only [remapRw_perm, AllocVmPub.toMem_perm_of_state rfl]
  · funext a
    simp only [remapRw_isAnon, AllocVmPub.toMem_perm_of_state rfl,
      AllocVmPub.toMem_isAnon_of_state rfl]

/-- Oracle resolution and step specification for moving Linux x86-64 `SYS_mremap` (`25`,
    `MREMAP_MAYMOVE`), havocing `rcx`/`r11` via `X86.Reaches.afterSyscallRegs`. -/
theorem allocOracle_mremap_maymove_spec {oracle : SpecsX86.AllocOracle}
    (horacle : oracle.Valid) {s : X86.State} {tr ct : List X86.Effect} {vm : AllocVmPub}
    (hrun : s.status = .Running)
    (hfetch : X86.Program.pureMem.fetchMem s.mem s.rip = some (.syscall, 2))
    (hct : AsmCore.ctTrace? tr = some ct)
    (hvm : AllocVmPub.ofState s = vm)
    (hnr : s.readReg64 .rax = __NR_mremap)
    (hflags : s.readReg64 .r10 = MREMAP_MAYMOVE)
    (hready : MremapMaymoveReady vm (s.readReg64 .rdi) (s.readReg64 .rsi) (s.readReg64 .rdx)) :
    let oldBase := s.readReg64 .rdi
    let oldLen := s.readReg64 .rsi
    let newLen := s.readReg64 .rdx
    let oldAligned := AsmCore.pageAlignUp oldLen.toNat
    let newAligned := AsmCore.pageAlignUp newLen.toNat
    let ret := allocMremapRet oracle vm ct oldBase oldLen newLen
    oracle (SpecsX86.AllocQuery.ofState tr s) = .ret ret ∧
    (X86.ValidMmapAddr (vm.toMem.unmapNonFrozen oldBase oldAligned) ret newAligned ∨
      ret = -ENOMEM ∨ ret = EFAULT_RET) ∧
    (∃ s', SpecsX86.EnvModel.linuxAlloc.step oracle tr s s') ∧
    (∀ s', SpecsX86.EnvModel.linuxAlloc.step oracle tr s s' →
      s'.status = .Running ∧
      s'.rip = s.rip + 2#64 ∧
      (∃ rcx' r11', X86Regs.ofState s' = X86.Reaches.afterSyscallRegs (X86Regs.ofState s) rcx' r11' ret) ∧
      s'.fsBase = s.fsBase ∧
      s'.gsBase = s.gsBase ∧
      s.mem.KeepsFrozen s'.mem ∧
      X86.stepEffects X86.Program.pureMem s s' =
        [.pc s.rip, .svcObs __NR_mremap [oldBase, oldLen, newLen, MREMAP_MAYMOVE, 0#64, ret]] ∧
      (X86.ValidMmapAddr (vm.toMem.unmapNonFrozen oldBase oldAligned) ret newAligned →
        s'.mem = s.mem.remapRw oldBase oldAligned ret newAligned ∧
        AllocVmPub.ofState s' = vm.afterMremapMove oldBase oldAligned ret newAligned ∧
        s'.os.sigMask = s.os.sigMask ∧ s'.os.sigPending = s.os.sigPending ∧
        s'.os.rlimits = s.os.rlimits) ∧
      ((ret = -ENOMEM ∨ ret = EFAULT_RET) →
        s'.mem = s.mem ∧ s'.os = s.os ∧ AllocVmPub.ofState s' = vm)) := by
  intro oldBase oldLen newLen oldAligned newAligned ret
  obtain ⟨hpg, hold_pos, hold_le, hnew_pos, hnew_le, hold_lim, hallRw_v, hallAnon_v, hrlim, hphys⟩ := hready
  have hold_al_pos : 0 < oldAligned := pageAlignUp_pos_of_pos hold_pos
  have hnew_al_pos : 0 < newAligned := pageAlignUp_pos_of_pos hnew_pos
  have hq_eq : SpecsX86.AllocQuery.ofState tr s =
      vm.mkQuery ct __NR_mremap oldBase oldLen newLen MREMAP_MAYMOVE 0#64 0#64 := by
    rw [allocQuery_ofState_eq_mkQuery hct hvm, hnr, hflags]
    simp only [AllocVmPub.mkQuery, oldBase, oldLen, newLen]
    have h1 : (__NR_mremap == __NR_mmap) = false := by decide
    have h2 : ((MREMAP_MAYMOVE &&& 2#64) != 0#64) = false := by decide
    simp [h1, h2]
  have hfetch_a : X86.Program.alloc.fetchMem s.mem s.rip = some (.syscall, 2) := hfetch
  have halloc : SpecsX86.isAllocSvc X86.Program.alloc s = true := by
    simp [SpecsX86.isAllocSvc, hfetch_a, hnr]
  have hallRw_s : s.mem.allPerm (· == some Perm.rw) oldBase oldAligned = true := by
    rw [← allPerm_congr_perm (AllocVmPub.toMem_perm_of_state hvm)]; exact hallRw_v
  have hallAnon_s : s.mem.allAnon oldBase oldAligned = true := by
    rw [← allAnon_congr (AllocVmPub.toMem_isAnon_of_state hvm)]; exact hallAnon_v
  have hallNf_s : s.mem.allPerm (fun p => !p.frozen) oldBase oldAligned = true := by
    have haux : ∀ (addr : BitVec 64) (n : Nat),
        s.mem.allPerm (· == some Perm.rw) addr n = true →
        s.mem.allPerm (fun p => !p.frozen) addr n = true := by
      intro addr n; induction n generalizing addr with
      | zero => intro _; rfl
      | succ k ih =>
        simp only [Mem.allPerm, Bool.and_eq_true, beq_iff_eq]
        rintro ⟨h1, h2⟩
        exact ⟨by rw [h1]; rfl, ih _ h2⟩
    exact haux oldBase oldAligned hallRw_s
  have hnotCanMap : s.mem.canMap oldBase oldAligned = false := by
    cases h0 : oldAligned with
    | zero => omega
    | succ k =>
      rw [h0] at hallRw_s
      simp only [Mem.allPerm, Bool.and_eq_true, beq_iff_eq] at hallRw_s
      simp [Mem.canMap, Mem.allPerm, hallRw_s.1]
  have hrlim_s : (decide (oldAligned < newAligned) &&
      (s.os.rlimitAsExceeded (newAligned - oldAligned) ||
        (!s.os.isStackByte oldBase && s.os.rlimitDataExceeded (newAligned - oldAligned)))) = false := by
    by_cases hlt : oldAligned < newAligned
    · obtain ⟨has, hdata⟩ := hrlim hlt
      have has_s : s.os.rlimitAsExceeded (newAligned - oldAligned) = false := by
        rw [AllocVmPub.rlimitAsExceeded_of_state hvm]; exact has
      have hstk : s.os.isStackByte oldBase = vm.isStackByte oldBase := by rw [← hvm]; rfl
      cases hsb : vm.isStackByte oldBase with
      | true => simp [hlt, has_s, hstk, hsb]
      | false =>
        have hd_s : s.os.rlimitDataExceeded (newAligned - oldAligned) = false := by
          rw [AllocVmPub.rlimitDataExceeded_of_state hvm]
          exact hdata (by dsimp only [oldBase] at hsb; simp [hsb])
        simp [hlt, has_s, hstk, hsb, hd_s]
    · simp [hlt]
  have hphys_eq : s.os.physMemAvail = vm.physMemAvail := congrArg AllocVmPub.physMemAvail hvm
  have hphys_s : newAligned ≤ s.os.physMemAvail + oldAligned := hphys_eq.symm ▸ hphys
  have hstep_char : ∀ s', X86.Step X86.Program.alloc s s' →
      ∃ ret' rcx' r11',
        s'.status = .Running ∧ s'.rip = s.rip + 2#64 ∧
        X86Regs.ofState s' = X86.Reaches.afterSyscallRegs (X86Regs.ofState s) rcx' r11' ret' ∧
        s'.readReg64 .rax = ret' ∧
        s'.fsBase = s.fsBase ∧ s'.gsBase = s.gsBase ∧
        s.mem.KeepsFrozen s'.mem ∧
        ((X86.ValidMmapAddr (s.mem.unmapNonFrozen oldBase oldAligned) ret' newAligned ∧
          s'.mem = s.mem.remapRw oldBase oldAligned ret' newAligned ∧
          AllocVmPub.ofState s' = vm.afterMremapMove oldBase oldAligned ret' newAligned ∧
          s'.os.sigMask = s.os.sigMask ∧ s'.os.sigPending = s.os.sigPending ∧
          s'.os.rlimits = s.os.rlimits) ∨
         ((ret' = -ENOMEM ∨ ret' = EFAULT_RET) ∧
          s'.mem = s.mem ∧ s'.os = s.os ∧ AllocVmPub.ofState s' = vm)) := by
    intro s' hs'
    cases hs' with
    | exec _ hfetch' hnsvc _ _ =>
      rw [hfetch_a] at hfetch'; injection hfetch' with hp; injection hp with hi _; exact absurd hi.symm hnsvc
    | exec_nondet _ hfetch' hnondet _ =>
      rw [hfetch_a] at hfetch'; injection hfetch' with hp; injection hp with hi _; subst hi; cases hnondet
    | halt_unmapped _ hfetch' _ => rw [hfetch_a] at hfetch'; cases hfetch'
    | extern _ hext _ => cases hext
    | extern_fault _ hext _ => cases hext
    | exec_svc _ hfetch' hsvc =>
      rw [hfetch_a] at hfetch'; injection hfetch' with hp; injection hp with _ hl; subst hl
      rcases hsvc with ⟨sRaw, rcx', r11', hstd, rfl⟩
      have hpre_eq : X86.syscallPreState 2 s = X86.Model.syscallPreState s := rfl
      rw [hpre_eq] at hstd ⊢
      have hrax_pre : (X86.Model.syscallPreState s).readReg64 .rax = __NR_mremap := by
        rw [X86.Model.rax_syscallPreState]; exact hnr
      have hrel := (syscall_alloc_mremap hrax_pre).mp hstd
      unfold X86.execMremapRel X86.liftRel AsmCore.execMremapRel at hrel
      rw [X86.Model.x86Args_syscallPreState] at hrel
      dsimp only [X86.x86Args, X86.x86Abi, id] at hrel
      change (if (s.readReg64 .r10 != 0#64 && s.readReg64 .r10 != MREMAP_MAYMOVE) then _ else _) at hrel
      have hf1 : (s.readReg64 .r10 != 0#64 && s.readReg64 .r10 != MREMAP_MAYMOVE) = false := by
        rw [hflags]; decide
      have hf2 : (s.readReg64 .r10 == 0#64) = false := by rw [hflags]; decide
      have hc2 : ((s.readReg64 .rdi).toNat % PAGE_SIZE != 0 || (s.readReg64 .rdx).toNat == 0 ||
          !decide ((s.readReg64 .rdx).toNat ≤ X86_USER_VA_LIMIT.toNat)) = false := by
        simp [hpg, Nat.ne_of_gt hnew_pos, hnew_le]
      have hc3 : ((s.readReg64 .rsi).toNat == 0 ||
          !decide ((s.readReg64 .rsi).toNat ≤ 2 ^ 64 - PAGE_SIZE)) = false := by
        simp [Nat.ne_of_gt hold_pos, hold_le]
      have hlim_c : (!decide ((s.readReg64 .rdi).toNat + AsmCore.pageAlignUp (s.readReg64 .rsi).toNat ≤
          X86_USER_VA_LIMIT.toNat)) = false := by
        simp [hold_lim]
      have hallNf_s' : s.mem.allPerm (fun p => !p.frozen) (s.readReg64 .rdi)
          (AsmCore.pageAlignUp (s.readReg64 .rsi).toNat) = true := hallNf_s
      have hnotCanMap' : s.mem.canMap (s.readReg64 .rdi)
          (AsmCore.pageAlignUp (s.readReg64 .rsi).toNat) = false := hnotCanMap
      have hallRw_s' : s.mem.allPerm (· == some Perm.rw) (s.readReg64 .rdi)
          (AsmCore.pageAlignUp (s.readReg64 .rsi).toNat) = true := hallRw_s
      have hallAnon_s' : s.mem.allAnon (s.readReg64 .rdi)
          (AsmCore.pageAlignUp (s.readReg64 .rsi).toNat) = true := hallAnon_s
      have hrlim_s' : (decide (AsmCore.pageAlignUp (s.readReg64 .rsi).toNat <
            AsmCore.pageAlignUp (s.readReg64 .rdx).toNat) &&
          (s.os.rlimitAsExceeded (AsmCore.pageAlignUp (s.readReg64 .rdx).toNat -
              AsmCore.pageAlignUp (s.readReg64 .rsi).toNat) ||
            (!s.os.isStackByte (s.readReg64 .rdi) &&
              s.os.rlimitDataExceeded (AsmCore.pageAlignUp (s.readReg64 .rdx).toNat -
                AsmCore.pageAlignUp (s.readReg64 .rsi).toNat)))) = false :=
        hrlim_s
      simp only [model_syscallPreState_mem, model_syscallPreState_os,
        hf1, hc2, hc3, hlim_c, hallNf_s', hnotCanMap', hallRw_s', hallAnon_s',
        hf2, hrlim_s', Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrel
      rcases hrel with hsRaw | hsRaw | hmain
      · have hwrap : X86.wrapSvcState (X86.Model.syscallPreState s) sRaw = sRaw :=
          X86.Model.wrapSvcState_eq_of_keeps_frozen (keepsFrozen_iff_cells.mp (by rw [hsRaw]; exact keepsFrozen_refl s.mem))
        rw [hwrap, hsRaw, ← hpre_eq]
        have hf := applySyscall_afterSyscall_regs s s.mem s.os (-ENOMEM) rcx' r11'
        exact ⟨-ENOMEM, rcx', r11', hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.2.2.2, hf.2.2.2.2.2.2.1,
          hf.2.2.2.2.1, hf.2.2.2.2.2.1, keepsFrozen_refl s.mem, Or.inr ⟨Or.inl rfl, rfl, rfl, hvm⟩⟩
      · have hwrap : X86.wrapSvcState (X86.Model.syscallPreState s) sRaw = sRaw :=
          X86.Model.wrapSvcState_eq_of_keeps_frozen (keepsFrozen_iff_cells.mp (by rw [hsRaw]; exact keepsFrozen_refl s.mem))
        rw [hwrap, hsRaw, ← hpre_eq]
        have hf := applySyscall_afterSyscall_regs s s.mem s.os EFAULT_RET rcx' r11'
        exact ⟨EFAULT_RET, rcx', r11', hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.2.2.2, hf.2.2.2.2.2.2.1,
          hf.2.2.2.2.1, hf.2.2.2.2.2.1, keepsFrozen_refl s.mem, Or.inr ⟨Or.inr rfl, rfl, rfl, hvm⟩⟩
      · rcases hmain with ⟨newBase, hnb, hsRaw⟩ | ⟨_, hsRaw⟩
        · have hphys_s' : AsmCore.pageAlignUp (s.readReg64 .rdx).toNat ≤
              s.os.physMemAvail + AsmCore.pageAlignUp (s.readReg64 .rsi).toNat := hphys_s
          simp only [hphys_s', decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hsRaw
          have hkf : s.mem.KeepsFrozen (s.mem.remapRw oldBase oldAligned newBase newAligned) :=
            remapRw_keepsFrozen s.mem oldBase oldAligned newBase newAligned
          have hwrap : X86.wrapSvcState (X86.Model.syscallPreState s) sRaw = sRaw :=
            X86.Model.wrapSvcState_eq_of_keeps_frozen (keepsFrozen_iff_cells.mp (by rw [hsRaw]; exact hkf))
          rw [hwrap, hsRaw]
          let osMove :=
            ((s.os.setPhysMemAvail (s.os.physMemAvail + oldAligned - newAligned)).setVmAccounting
              (if decide (oldAligned ≤ newAligned) then s.os.totalVm + (newAligned - oldAligned)
               else s.os.totalVm - (oldAligned - newAligned))
              (if decide (oldAligned ≤ newAligned) then
                 s.os.dataVm + (if s.os.isStackByte oldBase then 0 else newAligned - oldAligned)
               else
                 s.os.dataVm - s.mem.countDataRw s.os.isStackByte
                   (oldBase + BitVec.ofNat 64 newAligned) (oldAligned - newAligned))).remapStackRange
              oldBase oldAligned newBase newAligned (s.os.isStackByte oldBase)
          have hf := applySyscall_afterSyscall_regs s
            (s.mem.remapRw oldBase oldAligned newBase newAligned) osMove newBase rcx' r11'
          refine ⟨newBase, rcx', r11', hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.2.2.2, hf.2.2.2.2.2.2.1,
            hf.2.2.2.2.1, hf.2.2.2.2.2.1, hkf,
            Or.inl ⟨hnb, rfl, mremapMove_allocVmPub hvm, rfl, rfl, rfl⟩⟩
        · have hwrap : X86.wrapSvcState (X86.Model.syscallPreState s) sRaw = sRaw :=
            X86.Model.wrapSvcState_eq_of_keeps_frozen (keepsFrozen_iff_cells.mp (by rw [hsRaw]; exact keepsFrozen_refl s.mem))
          rw [hwrap, hsRaw, ← hpre_eq]
          have hf := applySyscall_afterSyscall_regs s s.mem s.os (-ENOMEM) rcx' r11'
          exact ⟨-ENOMEM, rcx', r11', hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.2.2.2, hf.2.2.2.2.2.2.1,
            hf.2.2.2.2.1, hf.2.2.2.2.2.1, keepsFrozen_refl s.mem, Or.inr ⟨Or.inl rfl, rfl, rfl, hvm⟩⟩
  obtain ⟨sW, hsW_step, hsW_match⟩ := horacle tr s hrun halloc
  obtain ⟨retW, _, _, hsW_run, _, _, hsW_rax, _, _, _, hsW_cases⟩ := hstep_char sW hsW_step
  have hor_ret : oracle (SpecsX86.AllocQuery.ofState tr s) = .ret retW := by
    cases ho : oracle (SpecsX86.AllocQuery.ofState tr s) with
    | ret rax =>
      rw [ho] at hsW_match
      exact congrArg SpecsX86.AllocOutcome.ret (hsW_rax.symm.trans hsW_match.2).symm
    | oom =>
      rw [ho] at hsW_match; dsimp only [SpecsX86.AllocOutcome.Matches] at hsW_match
      rw [hsW_run] at hsW_match; cases hsW_match
    | trap =>
      rw [ho] at hsW_match; dsimp only [SpecsX86.AllocOutcome.Matches] at hsW_match
      rcases hsW_match with ⟨_, h⟩; rw [hsW_run] at h; cases h
  have hret_eq : ret = retW := by
    dsimp only [ret, allocMremapRet]
    rw [← hq_eq, hor_ret]
  have hret_or : oracle (SpecsX86.AllocQuery.ofState tr s) = .ret ret := hret_eq ▸ hor_ret
  have hret_cases :
      X86.ValidMmapAddr (vm.toMem.unmapNonFrozen oldBase oldAligned) ret newAligned ∨
      ret = -ENOMEM ∨ ret = EFAULT_RET := by
    rw [hret_eq]
    rcases hsW_cases with ⟨hv, _⟩ | ⟨he, _⟩
    · exact Or.inl ((validMmapAddr_unmap_toMem_iff hvm).mpr hv)
    · exact Or.inr he
  refine ⟨hret_or, hret_cases, ⟨sW, hsW_step, fun _ => hsW_match⟩, fun s' ⟨hs'_step, hs'_match⟩ => ?_⟩
  obtain ⟨ret', rcx', r11', hs'_run, hs'_rip, hs'_regs, hs'_rax, hs'_fs, hs'_gs, hs'_kf, hs'_cases⟩ :=
    hstep_char s' hs'_step
  have hmatch' := hs'_match halloc
  rw [hret_or] at hmatch'
  have hret'_eq : ret' = ret := hs'_rax.symm.trans hmatch'.2
  subst hret'_eq
  have heff_eq : X86.stepEffects X86.Program.pureMem s s' =
      [.pc s.rip, .svcObs __NR_mremap [oldBase, oldLen, newLen, MREMAP_MAYMOVE, 0#64, ret]] := by
    rw [stepEffects_syscall_eq hfetch]
    have h2 : ((MREMAP_MAYMOVE &&& 2#64) != 0#64) = false := by decide
    simp only [X86.linuxSvcEffects, hs'_run, hnr, hflags, hs'_rax, oldBase, oldLen, newLen, h2,
      __NR_mremap, Bool.false_eq_true, ↓reduceIte]
    rfl
  refine ⟨hs'_run, hs'_rip, ⟨rcx', r11', hs'_regs⟩, hs'_fs, hs'_gs, hs'_kf, heff_eq, ?_, ?_⟩
  · intro hv_vm
    rcases hs'_cases with ⟨_, hm', hvm', hsm, hsp, hrl⟩ | ⟨herr, _⟩
    · exact ⟨hm', hvm', hsm, hsp, hrl⟩
    · exfalso
      have hlt : ret.toNat < X86_USER_VA_LIMIT.toNat := by
        have := hv_vm.2.2.2.2.1; omega
      rcases herr with h | h <;> rw [h] at hlt
      · exact Nat.not_le_of_lt hlt enomem_ge_userVa
      · exact Nat.not_le_of_lt hlt efault_ge_userVa
  · intro herr
    rcases hs'_cases with ⟨hv_s, _⟩ | ⟨_, hm', ho', hvm'⟩
    · exfalso
      have hlt : ret.toNat < X86_USER_VA_LIMIT.toNat := by
        have := hv_s.2.2.2.2.1; omega
      rcases herr with h | h <;> rw [h] at hlt
      · exact Nat.not_le_of_lt hlt enomem_ge_userVa
      · exact Nat.not_le_of_lt hlt efault_ge_userVa
    · exact ⟨hm', ho', hvm'⟩

/-- Deterministic-VM step specification for Linux x86-64 `SYS_munmap` (`11`) under
    `EnvModel.linuxAlloc`, havocing `rcx`/`r11` via `X86.Reaches.afterSyscallRegs`. -/
theorem munmap_step_spec (oracle : SpecsX86.AllocOracle)
    {s : X86.State} {tr : List X86.Effect} {vm : AllocVmPub}
    (hrun : s.status = .Running)
    (hfetch : X86.Program.pureMem.fetchMem s.mem s.rip = some (.syscall, 2))
    (hvm : AllocVmPub.ofState s = vm)
    (hnr : s.readReg64 .rax = __NR_munmap)
    (hpg : (s.readReg64 .rdi).toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < (s.readReg64 .rsi).toNat)
    (hlim : (s.readReg64 .rdi).toNat + AsmCore.pageAlignUp (s.readReg64 .rsi).toNat ≤
      X86_USER_VA_LIMIT.toNat)
    (hnf : vm.toMem.allPerm (fun p => !p.frozen) (s.readReg64 .rdi)
      (AsmCore.pageAlignUp (s.readReg64 .rsi).toNat) = true) :
    let addr := s.readReg64 .rdi
    let len := s.readReg64 .rsi
    let size := AsmCore.pageAlignUp len.toNat
    (∃ s', SpecsX86.EnvModel.linuxAlloc.step oracle tr s s') ∧
    (∀ s', SpecsX86.EnvModel.linuxAlloc.step oracle tr s s' →
      s'.status = .Running ∧
      s'.rip = s.rip + 2#64 ∧
      (∃ rcx' r11', X86Regs.ofState s' = X86.Reaches.afterSyscallRegs (X86Regs.ofState s) rcx' r11' 0#64) ∧
      s'.fsBase = s.fsBase ∧
      s'.gsBase = s.gsBase ∧
      s'.mem = s.mem.unmapNonFrozen addr size ∧
      AllocVmPub.ofState s' = vm.afterMunmap addr size ∧
      s.mem.KeepsFrozen s'.mem ∧
      s'.os.sigMask = s.os.sigMask ∧ s'.os.sigPending = s.os.sigPending ∧
      s'.os.rlimits = s.os.rlimits ∧
      X86.stepEffects X86.Program.pureMem s s' =
        [.pc s.rip, .svcObs __NR_munmap [addr, len, 0#64]]) := by
  intro addr len size
  have hnf_s : s.mem.allPerm (fun p => !p.frozen) (s.readReg64 .rdi)
      (AsmCore.pageAlignUp (s.readReg64 .rsi).toNat) = true := by
    rw [← allPerm_congr_perm (AllocVmPub.toMem_perm_of_state hvm)]; exact hnf
  have hfetch_a : X86.Program.alloc.fetchMem s.mem s.rip = some (.syscall, 2) := hfetch
  have hnotAlloc : SpecsX86.isAllocSvc X86.Program.alloc s = false := by
    simp only [SpecsX86.isAllocSvc, hfetch_a, hnr]; decide
  have hexec : AsmCore.execMunmap X86.x86Abi (X86.x86Args s) s.mem s.os =
      SyscallResult.retVal (s.mem.unmapNonFrozen addr size)
        (((s.os.setPhysMemAvail (s.os.physMemAvail + s.mem.countRw addr size)).setVmAccounting
          (s.os.totalVm - s.mem.countPerm (·.mapped) addr size)
          (s.os.dataVm - s.mem.countDataRw s.os.isStackByte addr size)).clearStackRange addr size)
        0#64 := by
    unfold AsmCore.execMunmap
    dsimp only [X86.x86Abi, X86.x86Args, id, addr, len, size]
    have hne : ((s.readReg64 .rsi).toNat == 0) = false := beq_false_of_ne (by omega)
    simp only [hpg, hne, hlim, hnf_s, bne_self_eq_false,
      Bool.false_or, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hkf : s.mem.KeepsFrozen (s.mem.unmapNonFrozen addr size) :=
    keepsFrozen_iff_cells.mpr (AtomSep.LinuxMem.unmapNonFrozen_keepsFrozen s.mem addr size)
  have hpre_eq : X86.syscallPreState 2 s = X86.Model.syscallPreState s := rfl
  have hrax_pre : (X86.Model.syscallPreState s).readReg64 .rax = __NR_munmap := by
    rw [X86.Model.rax_syscallPreState]; exact hnr
  have hs0_step : X86.Step X86.Program.alloc s
      (((X86.liftHandler AsmCore.execMunmap (X86.syscallPreState 2 s)).writeReg64 .rcx 0#64).writeReg64
        .r11 0#64) :=
    step_pureWithSvc_of_svc_handler (svc := X86.Syscall.alloc) 0#64 0#64 hrun hfetch_a
      (by rw [hpre_eq, syscall_alloc_munmap hrax_pre])
      (by
        change s.mem.KeepsFrozen (X86.applySyscallResult (X86.Model.syscallPreState s)
          (AsmCore.execMunmap X86.x86Abi (X86.x86Args (X86.Model.syscallPreState s)) s.mem s.os)).mem
        rw [X86.Model.x86Args_syscallPreState, hexec]; exact hkf)
  refine ⟨⟨_, hs0_step, fun h => by rw [hnotAlloc] at h; cases h⟩, fun s' ⟨hs'_step, _⟩ => ?_⟩
  cases hs'_step with
  | exec _ hfetch' hnsvc _ _ =>
    rw [hfetch_a] at hfetch'; injection hfetch' with hp; injection hp with hi _; exact absurd hi.symm hnsvc
  | exec_nondet _ hfetch' hnondet _ =>
    rw [hfetch_a] at hfetch'; injection hfetch' with hp; injection hp with hi _; subst hi; cases hnondet
  | halt_unmapped _ hfetch' _ => rw [hfetch_a] at hfetch'; cases hfetch'
  | extern _ hext _ => cases hext
  | extern_fault _ hext _ => cases hext
  | exec_svc _ hfetch' hsvc =>
    rw [hfetch_a] at hfetch'; injection hfetch' with hp; injection hp with _ hl; subst hl
    rcases hsvc with ⟨sRaw, rcx', r11', hstd, rfl⟩
    rw [hpre_eq] at hstd ⊢
    have hsRaw : sRaw = X86.liftHandler AsmCore.execMunmap (X86.Model.syscallPreState s) :=
      (syscall_alloc_munmap hrax_pre).mp hstd
    let osUnmap :=
      (((s.os.setPhysMemAvail (s.os.physMemAvail + s.mem.countRw addr size)).setVmAccounting
        (s.os.totalVm - s.mem.countPerm (·.mapped) addr size)
        (s.os.dataVm - s.mem.countDataRw s.os.isStackByte addr size)).clearStackRange addr size)
    have hsRaw' : sRaw = X86.applySyscallResult (X86.syscallPreState 2 s)
        (SyscallResult.retVal (s.mem.unmapNonFrozen addr size) osUnmap 0#64) := by
      rw [hsRaw]; unfold X86.liftHandler
      rw [X86.Model.x86Args_syscallPreState, model_syscallPreState_mem, model_syscallPreState_os, hexec]; rfl
    have hwrap : X86.wrapSvcState (X86.Model.syscallPreState s) sRaw = sRaw :=
      X86.Model.wrapSvcState_eq_of_keeps_frozen (keepsFrozen_iff_cells.mp (by rw [hsRaw']; exact hkf))
    rw [hwrap, hsRaw']
    have hf := applySyscall_afterSyscall_regs s (s.mem.unmapNonFrozen addr size) osUnmap 0#64 rcx' r11'
    have hvm' : AllocVmPub.ofState
        (((X86.applySyscallResult (X86.syscallPreState 2 s)
          (SyscallResult.retVal (s.mem.unmapNonFrozen addr size) osUnmap 0#64)).writeReg64 .rcx rcx').writeReg64
          .r11 r11') =
        vm.afterMunmap addr size := by
      have hperm_eq : (s.mem.unmapNonFrozen addr size).perm = (vm.toMem.unmapNonFrozen addr size).perm := by
        funext a; simp only [unmapNonFrozen_perm, AllocVmPub.toMem_perm_of_state hvm]
      have hanon_eq : (s.mem.unmapNonFrozen addr size).isAnon = (vm.toMem.unmapNonFrozen addr size).isAnon := by
        funext a; simp only [unmapNonFrozen_isAnon, AllocVmPub.toMem_perm_of_state hvm,
          AllocVmPub.toMem_isAnon_of_state hvm]
      have h1 := countPerm_congr_perm (AllocVmPub.toMem_perm_of_state hvm) (·.mapped) addr size
      have h2 := countRw_congr_perm (AllocVmPub.toMem_perm_of_state hvm) addr size
      have h3 : vm.toMem.countDataRw vm.isStackByte addr size =
          s.mem.countDataRw s.os.isStackByte addr size := by
        have hstk : vm.isStackByte = s.os.isStackByte := by rw [← hvm]; rfl
        rw [hstk]; exact countDataRw_congr_perm (AllocVmPub.toMem_perm_of_state hvm) _ _ _
      unfold AllocVmPub.ofState
      rw [hf.1, hf.2.1]
      unfold AllocVmPub.afterMunmap AllocVmPub.ofMemOs osUnmap
        LinuxOsState.setPhysMemAvail LinuxOsState.setVmAccounting AsmCore.LinuxOsState.clearStackRange
        AllocVmPub.toOs
      dsimp only []
      rw [h1, h2, h3, hperm_eq, hanon_eq]
      subst hvm; rfl
    refine ⟨hf.2.2.1, hf.2.2.2.1, ⟨rcx', r11', hf.2.2.2.2.2.2.2⟩, hf.2.2.2.2.1, hf.2.2.2.2.2.1,
      hf.1, hvm', hkf, rfl, rfl, rfl, ?_⟩
    rw [stepEffects_syscall_eq hfetch]
    simp only [X86.linuxSvcEffects, hf.2.2.1, hnr, hf.2.2.2.2.2.2.1, addr, len, __NR_munmap]
    rfl

/-- Strictly demonic step specification for Linux x86-64 `SYS_getrandom` (`318`) under
    `EnvModel.linuxAllocRand`: `isAllocSvc = false` so `oracle` NEVER constrains the random bytes,
    universally quantifying over every output byte list `randBytes` of length `countBv.toNat` and
    havocing `rcx`/`r11` via `X86.Reaches.afterSyscallRegs`. -/
theorem getrandom_step_spec (oracle : SpecsX86.AllocOracle)
    {s : X86.State} {tr : List X86.Effect} {vm : AllocVmPub}
    (hrun : s.status = .Running)
    (hfetch : X86.Program.pureMem.fetchMem s.mem s.rip = some (.syscall, 2))
    (hvm : AllocVmPub.ofState s = vm)
    (hnr : s.readReg64 .rax = __NR_getrandom)
    (hflags_mask : (s.readReg64 .rdx).truncate 32 &&& ~~~GRND_KNOWN_MASK = 0#32)
    (hflags_excl :
      (s.readReg64 .rdx).truncate 32 &&& (GRND_RANDOM ||| GRND_INSECURE) ≠
        (GRND_RANDOM ||| GRND_INSECURE))
    (hpos : 0 < (s.readReg64 .rsi).toNat)
    (hmax : (s.readReg64 .rsi).toNat ≤ MAX_RW_COUNT)
    (hcw : s.mem.canWrite (s.readReg64 .rdi) (s.readReg64 .rsi).toNat = true) :
    let buf := s.readReg64 .rdi
    let countBv := s.readReg64 .rsi
    let flags := s.readReg64 .rdx
    (∃ s', SpecsX86.EnvModel.linuxAllocRand.step oracle tr s s') ∧
    (∀ s', SpecsX86.EnvModel.linuxAllocRand.step oracle tr s s' →
      ∃ randBytes : List (BitVec 8),
        randBytes.length = countBv.toNat ∧
        s'.status = .Running ∧
        s'.rip = s.rip + 2#64 ∧
        (∃ rcx' r11', X86Regs.ofState s' = X86.Reaches.afterSyscallRegs (X86Regs.ofState s) rcx' r11' countBv) ∧
        s'.fsBase = s.fsBase ∧
        s'.gsBase = s.gsBase ∧
        s'.mem = s.mem.writeBytes buf randBytes ∧
        s'.os = s.os ∧
        AllocVmPub.ofState s' = vm ∧
        s.mem.KeepsFrozen s'.mem ∧
        X86.stepEffects X86.Program.pureMem s s' =
          [.pc s.rip, .svcObs __NR_getrandom [buf, countBv, flags],
           .memWrite buf countBv.toNat,
           .syscall (.getrandom countBv.toNat (flags.truncate 32) countBv)]) := by
  intro buf countBv flags
  have hfetch_r : X86.Program.allocRand.fetchMem s.mem s.rip = some (.syscall, 2) := hfetch
  have hnotAlloc : SpecsX86.isAllocSvc X86.Program.allocRand s = false := by
    simp only [SpecsX86.isAllocSvc, hfetch_r, hnr]; decide
  have hf1 : ((flags.truncate 32 &&& ~~~GRND_KNOWN_MASK) != 0#32 ||
      (flags.truncate 32 &&& (GRND_RANDOM ||| GRND_INSECURE)) == (GRND_RANDOM ||| GRND_INSECURE)) = false := by
    dsimp only [flags]
    simp only [hflags_mask, beq_false_of_ne hflags_excl, bne_self_eq_false, Bool.false_or]
  have hf2 : ¬ (s.readReg64 .rsi).toNat > MAX_RW_COUNT := by omega
  have hf3 : ((s.readReg64 .rsi) == 0#64) = false :=
    beq_false_of_ne (fun h => by rw [h] at hpos; simp at hpos)
  have hslt : countBv.slt 0#64 = false := by
    have hlt : 2 * countBv.toNat < 2 ^ 64 := by
      have : MAX_RW_COUNT < 2 ^ 63 := by decide
      dsimp only [countBv]; omega
    rw [BitVec.slt_eq_decide, BitVec.toInt_eq_toNat_of_lt hlt]
    simp [decide_eq_false_iff_not]
  have hkf_of_len : ∀ (bs : List (BitVec 8)), bs.length = countBv.toNat →
      s.mem.KeepsFrozen (s.mem.writeBytes buf bs) := fun bs hbs =>
    keepsFrozen_iff_cells.mpr (AtomSep.LinuxMem.writeBytes_keepsFrozen_of_nonFrozen fun i hi =>
      canWrite_perm_nonFrozen hcw (hbs ▸ hi))
  have hpre_eq : X86.syscallPreState 2 s = X86.Model.syscallPreState s := rfl
  have hrax_pre : (X86.Model.syscallPreState s).readReg64 .rax = __NR_getrandom := by
    rw [X86.Model.rax_syscallPreState]; exact hnr
  have hs0_step : X86.Step X86.Program.allocRand s
      (((X86.applySyscallResult (X86.syscallPreState 2 s)
        (SyscallResult.retVal (s.mem.writeBytes buf (List.replicate countBv.toNat 0#8)) s.os countBv)).writeReg64
        .rcx 0#64).writeReg64 .r11 0#64) := by
    refine step_pureWithSvc_of_svc_handler (svc := X86.Syscall.allocRand) 0#64 0#64 hrun hfetch_r ?_ ?_
    · rw [hpre_eq, syscall_allocRand_getrandom hrax_pre]
      unfold X86.execGetrandomRel X86.liftRel AsmCore.execGetrandomRel
      rw [X86.Model.x86Args_syscallPreState]
      dsimp only [X86.x86Args]
      change (if ((flags.truncate 32 &&& ~~~GRND_KNOWN_MASK) != 0#32 ||
          (flags.truncate 32 &&& (GRND_RANDOM ||| GRND_INSECURE)) == (GRND_RANDOM ||| GRND_INSECURE)) then _ else _)
      simp only [model_syscallPreState_mem, model_syscallPreState_os,
        hf1, hf2, hf3, hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact ⟨List.replicate countBv.toNat 0#8, List.length_replicate, rfl⟩
    · exact hkf_of_len _ List.length_replicate
  refine ⟨⟨_, hs0_step, fun h => by rw [hnotAlloc] at h; cases h⟩, fun s' ⟨hs'_step, _⟩ => ?_⟩
  cases hs'_step with
  | exec _ hfetch' hnsvc _ _ =>
    rw [hfetch_r] at hfetch'; injection hfetch' with hp; injection hp with hi _; exact absurd hi.symm hnsvc
  | exec_nondet _ hfetch' hnondet _ =>
    rw [hfetch_r] at hfetch'; injection hfetch' with hp; injection hp with hi _; subst hi; cases hnondet
  | halt_unmapped _ hfetch' _ => rw [hfetch_r] at hfetch'; cases hfetch'
  | extern _ hext _ => cases hext
  | extern_fault _ hext _ => cases hext
  | exec_svc _ hfetch' hsvc =>
    rw [hfetch_r] at hfetch'; injection hfetch' with hp; injection hp with _ hl; subst hl
    rcases hsvc with ⟨sRaw, rcx', r11', hstd, rfl⟩
    rw [hpre_eq] at hstd ⊢
    have hrel := (syscall_allocRand_getrandom hrax_pre).mp hstd
    unfold X86.execGetrandomRel X86.liftRel AsmCore.execGetrandomRel at hrel
    rw [X86.Model.x86Args_syscallPreState] at hrel
    dsimp only [X86.x86Args] at hrel
    change (if ((flags.truncate 32 &&& ~~~GRND_KNOWN_MASK) != 0#32 ||
        (flags.truncate 32 &&& (GRND_RANDOM ||| GRND_INSECURE)) == (GRND_RANDOM ||| GRND_INSECURE)) then _ else _) at hrel
    simp only [model_syscallPreState_mem, model_syscallPreState_os,
      hf1, hf2, hf3, hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrel
    rcases hrel with ⟨bs, hbs_len, hsRaw⟩
    have hkf : s.mem.KeepsFrozen (s.mem.writeBytes buf bs) := hkf_of_len bs hbs_len
    have hwrap : X86.wrapSvcState (X86.Model.syscallPreState s) sRaw = sRaw :=
      X86.Model.wrapSvcState_eq_of_keeps_frozen (keepsFrozen_iff_cells.mp (by rw [hsRaw]; exact hkf))
    rw [hwrap, hsRaw, ← hpre_eq]
    have hf := applySyscall_afterSyscall_regs s (s.mem.writeBytes buf bs) s.os countBv rcx' r11'
    refine ⟨bs, hbs_len, hf.2.2.1, hf.2.2.2.1, ⟨rcx', r11', hf.2.2.2.2.2.2.2⟩,
      hf.2.2.2.2.1, hf.2.2.2.2.2.1, hf.1, hf.2.1, ?_, hkf, ?_⟩
    · unfold AllocVmPub.ofState; rw [hf.1, hf.2.1, writeBytes_allocVmPub]; exact hvm
    · rw [stepEffects_syscall_eq hfetch]
      unfold X86.linuxSvcEffects
      rw [hf.2.2.1, hnr, hf.2.2.2.2.2.2.1]
      simp only [__NR_getrandom]
      dsimp only [buf, countBv, flags] at hslt ⊢
      rw [hslt]
      simp only [hpos, decide_true]
      rfl

/-- Demonic non-determinism witness for `SYS_getrandom` (`318`) under `EnvModel.linuxAllocRand`:
    regardless of `oracle` or accumulated trace `tr`, for **every** byte list `bytes` of length
    `countBv.toNat`, there exists a valid `EnvModel.linuxAllocRand.step` writing `bytes` into `buf`
    (with `RCX`/`R11` havoced and `RAX = countBv`), confirming that `SYS_getrandom` is strictly
    demonic and never coupled to `AllocOracle`. -/
theorem getrandom_step_bytes_exists (oracle : SpecsX86.AllocOracle)
    {s : X86.State} {tr : List X86.Effect} {bytes : List (BitVec 8)}
    (hrun : s.status = .Running)
    (hfetch : X86.Program.pureMem.fetchMem s.mem s.rip = some (.syscall, 2))
    (hnr : s.readReg64 .rax = __NR_getrandom)
    (hflags_mask : (s.readReg64 .rdx).truncate 32 &&& ~~~GRND_KNOWN_MASK = 0#32)
    (hflags_excl :
      (s.readReg64 .rdx).truncate 32 &&& (GRND_RANDOM ||| GRND_INSECURE) ≠
        (GRND_RANDOM ||| GRND_INSECURE))
    (hpos : 0 < (s.readReg64 .rsi).toNat)
    (hmax : (s.readReg64 .rsi).toNat ≤ MAX_RW_COUNT)
    (hcw : s.mem.canWrite (s.readReg64 .rdi) (s.readReg64 .rsi).toNat = true)
    (hlen : bytes.length = (s.readReg64 .rsi).toNat) :
    let buf := s.readReg64 .rdi
    let countBv := s.readReg64 .rsi
    let flags := s.readReg64 .rdx
    ∃ s' : X86.State,
      SpecsX86.EnvModel.linuxAllocRand.step oracle tr s s' ∧
      s'.status = .Running ∧
      s'.rip = s.rip + 2#64 ∧
      (∃ rcx' r11', X86Regs.ofState s' = X86.Reaches.afterSyscallRegs (X86Regs.ofState s) rcx' r11' countBv) ∧
      s'.mem = s.mem.writeBytes buf bytes ∧
      s'.os = s.os ∧
      X86.stepEffects X86.Program.pureMem s s' =
        [.pc s.rip, .svcObs __NR_getrandom [buf, countBv, flags],
         .memWrite buf countBv.toNat,
         .syscall (.getrandom countBv.toNat (flags.truncate 32) countBv)] := by
  intro buf countBv flags
  have hfetch_r : X86.Program.allocRand.fetchMem s.mem s.rip = some (.syscall, 2) := hfetch
  have hnotAlloc : SpecsX86.isAllocSvc X86.Program.allocRand s = false := by
    simp only [SpecsX86.isAllocSvc, hfetch_r, hnr]; decide
  have hf1 : ((flags.truncate 32 &&& ~~~GRND_KNOWN_MASK) != 0#32 ||
      (flags.truncate 32 &&& (GRND_RANDOM ||| GRND_INSECURE)) == (GRND_RANDOM ||| GRND_INSECURE)) = false := by
    dsimp only [flags]
    simp only [hflags_mask, beq_false_of_ne hflags_excl, bne_self_eq_false, Bool.false_or]
  have hf2 : ¬ (s.readReg64 .rsi).toNat > MAX_RW_COUNT := by omega
  have hf3 : ((s.readReg64 .rsi) == 0#64) = false :=
    beq_false_of_ne (fun h => by rw [h] at hpos; simp at hpos)
  have hslt : countBv.slt 0#64 = false := by
    have hlt : 2 * countBv.toNat < 2 ^ 64 := by
      have : MAX_RW_COUNT < 2 ^ 63 := by decide
      dsimp only [countBv]; omega
    rw [BitVec.slt_eq_decide, BitVec.toInt_eq_toNat_of_lt hlt]
    simp [decide_eq_false_iff_not]
  have hkf : s.mem.KeepsFrozen (s.mem.writeBytes buf bytes) :=
    keepsFrozen_iff_cells.mpr (AtomSep.LinuxMem.writeBytes_keepsFrozen_of_nonFrozen fun i hi =>
      canWrite_perm_nonFrozen hcw (hlen ▸ hi))
  have hpre_eq : X86.syscallPreState 2 s = X86.Model.syscallPreState s := rfl
  have hrax_pre : (X86.Model.syscallPreState s).readReg64 .rax = __NR_getrandom := by
    rw [X86.Model.rax_syscallPreState]; exact hnr
  let s' := (((X86.applySyscallResult (X86.syscallPreState 2 s)
      (SyscallResult.retVal (s.mem.writeBytes buf bytes) s.os countBv)).writeReg64
      .rcx 0#64).writeReg64 .r11 0#64)
  have hs'_step : X86.Step X86.Program.allocRand s s' := by
    refine step_pureWithSvc_of_svc_handler (svc := X86.Syscall.allocRand) 0#64 0#64 hrun hfetch_r ?_ hkf
    rw [hpre_eq, syscall_allocRand_getrandom hrax_pre]
    unfold X86.execGetrandomRel X86.liftRel AsmCore.execGetrandomRel
    rw [X86.Model.x86Args_syscallPreState]
    dsimp only [X86.x86Args]
    change (if ((flags.truncate 32 &&& ~~~GRND_KNOWN_MASK) != 0#32 ||
        (flags.truncate 32 &&& (GRND_RANDOM ||| GRND_INSECURE)) == (GRND_RANDOM ||| GRND_INSECURE)) then _ else _)
    simp only [model_syscallPreState_mem, model_syscallPreState_os,
      hf1, hf2, hf3, hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact ⟨bytes, hlen, rfl⟩
  have hf := applySyscall_afterSyscall_regs s (s.mem.writeBytes buf bytes) s.os countBv 0#64 0#64
  refine ⟨s', ⟨hs'_step, fun h => by rw [hnotAlloc] at h; cases h⟩,
    hf.2.2.1, hf.2.2.2.1, ⟨0#64, 0#64, hf.2.2.2.2.2.2.2⟩, hf.1, hf.2.1, ?_⟩
  rw [stepEffects_syscall_eq hfetch]
  unfold X86.linuxSvcEffects
  rw [hf.2.2.1, hnr, hf.2.2.2.2.2.2.1]
  simp only [__NR_getrandom]
  dsimp only [buf, countBv, flags] at hslt ⊢
  rw [hslt]
  simp only [hpos, decide_true]
  rfl

/-! ## 3. `GroundHeap` Range Framing Helpers -/

/-- Byte-granular exclusive RW `AtomSep.GroundHeap` over `[base, base + bs.length)` matching
    `X86.GroundHoldsExact.ptsTo_full`. -/
@[expose] def rwGroundHeap (base : BitVec 64) (bs : List (BitVec 8)) : AtomSep.GroundHeap :=
  { phys := fun a =>
      if h : (a - base).toNat < bs.length then some (.rw (bs[(a - base).toNat]'h)) else none }

/-- Exclusive `PROT_NONE` `AtomSep.GroundHeap` over `[base, base + len)` matching
    `X86.GroundHoldsExact.protNoneRange`. -/
@[expose] def protNoneGroundHeap (base : BitVec 64) (len : Nat) : AtomSep.GroundHeap :=
  { phys := fun a => if (a - base).toNat < len then some .protNone else none }

theorem rwGroundHeap_ghostValid (base : BitVec 64) (bs : List (BitVec 8)) :
    (rwGroundHeap base bs).GhostValid :=
  AtomSep.GroundHeap.empty_ghostValid

theorem protNoneGroundHeap_ghostValid (base : BitVec 64) (len : Nat) :
    (protNoneGroundHeap base len).GhostValid :=
  AtomSep.GroundHeap.empty_ghostValid

/-- Exact separation-logic embedding of `rwGroundHeap base bs` as `X86.ptsTo base .full bs`. -/
theorem rwGroundHeap_holdsExact_ptsTo (base : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length ≤ 2 ^ 64) :
    X86.GroundHoldsExact (rwGroundHeap base bs) (X86.ptsTo base .full bs) :=
  X86.GroundHoldsExact.ptsTo_full base bs hlen

/-- Exact separation-logic embedding of `protNoneGroundHeap base len` as
    `X86.protNoneRange base len`. -/
theorem protNoneGroundHeap_holdsExact (base : BitVec 64) (len : Nat) (hlen : len ≤ 2 ^ 64) :
    X86.GroundHoldsExact (protNoneGroundHeap base len) (X86.protNoneRange base len) :=
  X86.GroundHoldsExact.protNoneRange base len hlen

private theorem allPerm_at_sub {m : X86.Memory} {p : Option Perm → Bool} {base a : BitVec 64}
    {len : Nat} (hall : m.allPerm p base len = true) (hlt : (a - base).toNat < len) :
    p (m.perm a) = true := by
  have haux : ∀ (b : BitVec 64) (n i : Nat), i < n → m.allPerm p b n = true →
      p (m.perm (b + BitVec.ofNat 64 i)) = true := by
    intro b n; induction n generalizing b with
    | zero => intro _ hi; exact absurd hi (Nat.not_lt_zero _)
    | succ k ih =>
      intro i hi ha
      simp only [Mem.allPerm, Bool.and_eq_true] at ha
      cases i with
      | zero => simpa using ha.1
      | succ j =>
        have h1 := ih (b + 1#64) j (by omega) ha.2
        have hadd : (b + 1#64) + BitVec.ofNat 64 j = b + BitVec.ofNat 64 (j + 1) := by
          rw [BitVec.add_assoc]; congr 1; rw [BitVec.add_comm]; exact (BitVec.ofNat_add j 1).symm
        rwa [hadd] at h1
  have h1 := haux base len (a - base).toNat hlt hall
  have heq : base + BitVec.ofNat 64 (a - base).toNat = a := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega
  rwa [heq] at h1

private theorem groundHeap_phys_mapped {h : AtomSep.GroundHeap} {m : X86.Memory} {a : BitVec 64}
    {c : AtomSep.GroundCell} (hm : h.Matches m) (hc : h.phys a = some c) :
    (m.perm a).mapped = true := by
  have h1 := hm.1 a c hc
  cases c with
  | rw b => rw [h1.2.1]; rfl
  | ro b =>
    cases hp : m.perm a with
    | none => rw [hp] at h1; cases h1.2.1
    | some _ => rfl
  | protNone => rw [h1.1]; rfl
  | lazy => rw [h1]; rfl

private theorem gh_union_disjoint_left {h1 h2 h3 : AtomSep.GroundHeap}
    (h13 : h1.Disjoint h3) (h23 : h2.Disjoint h3) : (h1.union h2).Disjoint h3 := by
  refine ⟨fun a => ?_, fun γ => ?_, fun γ k => ?_, fun γ m k v h => ?_⟩
  · simp only [AtomSep.GroundHeap.union]
    cases hp1 : h1.phys a with
    | none => exact h23.1 a
    | some _ =>
      rcases h13.1 a with h | h | ⟨b, h1b, h3b⟩
      · rw [h] at hp1; cases hp1
      · exact Or.inr (Or.inl h)
      · rw [h1b] at hp1; cases hp1; exact Or.inr (Or.inr ⟨b, rfl, h3b⟩)
  · simp only [AtomSep.GroundHeap.union]
    cases ha1 : h1.auth γ with
    | none => exact h23.2.1 γ
    | some _ =>
      rcases h13.2.1 γ with h | h
      · rw [h] at ha1; cases ha1
      · exact Or.inr h
  · simp only [AtomSep.GroundHeap.union]
    cases hf1 : h1.frag γ k with
    | none => exact h23.2.2.1 γ k
    | some _ =>
      rcases h13.2.2.1 γ k with h | h
      · rw [h] at hf1; cases hf1
      · exact Or.inr h
  · rcases h with ⟨hua, h3f⟩ | ⟨h3a, huf⟩
    · simp only [AtomSep.GroundHeap.union] at hua
      cases ha1 : h1.auth γ with
      | some _ => rw [ha1] at hua; cases hua; exact h13.2.2.2 γ m k v (Or.inl ⟨ha1, h3f⟩)
      | none => rw [ha1] at hua; exact h23.2.2.2 γ m k v (Or.inl ⟨hua, h3f⟩)
    · simp only [AtomSep.GroundHeap.union] at huf
      cases hf1 : h1.frag γ k with
      | some _ => rw [hf1] at huf; cases huf; exact h13.2.2.2 γ m k v (Or.inr ⟨h3a, hf1⟩)
      | none => rw [hf1] at huf; exact h23.2.2.2 γ m k v (Or.inr ⟨h3a, huf⟩)

private theorem gh_disjoint_of_right_union_left {a b c : AtomSep.GroundHeap}
    (h : a.Disjoint (b.union c)) : a.Disjoint b :=
  AtomSep.GroundHeap.disjoint_symm
    (groundHeap_disjoint_union_right_fst (AtomSep.GroundHeap.disjoint_symm h))

private theorem gh_disjoint_of_right_union_right {a b c : AtomSep.GroundHeap}
    (hbc : b.Disjoint c) (h : a.Disjoint (b.union c)) : a.Disjoint c :=
  AtomSep.GroundHeap.disjoint_symm
    (groundHeap_disjoint_union_right_snd hbc (AtomSep.GroundHeap.disjoint_symm h))

/-- Any freshly `canMap`-verified range `[base, base + bs.length)` is automatically disjoint from
    every `GroundHeap` matching `m`. -/
theorem rwGroundHeap_disjoint_of_canMap {m : X86.Memory} {h : AtomSep.GroundHeap}
    {base : BitVec 64} {bs : List (BitVec 8)}
    (hm : h.Matches m) (hcm : m.canMap base bs.length = true) :
    (rwGroundHeap base bs).Disjoint h := by
  refine ⟨fun a => ?_, fun _ => Or.inl rfl, fun _ _ => Or.inl rfl,
    fun _ _ _ _ h' => by rcases h' with ⟨h1, _⟩ | ⟨_, h1⟩ <;> nomatch h1⟩
  by_cases ha : (a - base).toNat < bs.length
  · right; left
    cases hp : h.phys a with
    | none => rfl
    | some c =>
      have hmap := groundHeap_phys_mapped hm hp
      have hunm : m.perm a = none := by simpa using allPerm_at_sub hcm ha
      rw [hunm] at hmap; cases hmap
  · left; simp only [rwGroundHeap, ha, ↓reduceDIte]

theorem protNoneGroundHeap_disjoint_of_canMap {m : X86.Memory} {h : AtomSep.GroundHeap}
    {base : BitVec 64} {len : Nat}
    (hm : h.Matches m) (hcm : m.canMap base len = true) :
    (protNoneGroundHeap base len).Disjoint h := by
  refine ⟨fun a => ?_, fun _ => Or.inl rfl, fun _ _ => Or.inl rfl,
    fun _ _ _ _ h' => by rcases h' with ⟨h1, _⟩ | ⟨_, h1⟩ <;> nomatch h1⟩
  by_cases ha : (a - base).toNat < len
  · right; left
    cases hp : h.phys a with
    | none => rfl
    | some c =>
      have hmap := groundHeap_phys_mapped hm hp
      have hunm : m.perm a = none := by simpa using allPerm_at_sub hcm ha
      rw [hunm] at hmap; cases hmap
  · left; simp only [protNoneGroundHeap, ha, ↓reduceIte]

theorem rwGroundHeap_union_matches_mapZero {m : X86.Memory} {h : AtomSep.GroundHeap}
    {base : BitVec 64} {size : Nat}
    (hm : h.Matches m) (hcm : m.canMap base size = true) :
    ((rwGroundHeap base (List.replicate size 0#8)).union h).Matches (m.mapZero base size) := by
  have hd : (rwGroundHeap base (List.replicate size 0#8)).Disjoint h :=
    rwGroundHeap_disjoint_of_canMap hm (by rw [List.length_replicate]; exact hcm)
  refine AtomSep.GroundHeap.union_matches hd ?_ ?_
  · refine ⟨fun a c hc => ?_, rwGroundHeap_ghostValid _ _⟩
    dsimp only [rwGroundHeap] at hc
    split at hc
    · next hlt =>
      cases hc
      have hlt' : (a - base).toNat < size := by simpa using hlt
      have hunm : m.perm a = none := by simpa using allPerm_at_sub hcm hlt'
      have hcell : (m.mapZero base size).cells a = some (some (Perm.rw, VmMeta.defaultMeta), 0#8) := by
        dsimp only [Mem.mapZero]; simp only [hlt', hunm, decide_true]; rfl
      exact ⟨by simp [Mem.read8, hcell], by simp [Mem.perm, hcell],
        by simp [AsmCore.Mem.isLazyFree, hcell, VmMeta.defaultMeta]⟩
    · cases hc
  · refine ⟨fun a c hc => ?_, hm.2⟩
    have hmap := groundHeap_phys_mapped hm hc
    have hcell : (m.mapZero base size).cells a = m.cells a := by
      dsimp only [Mem.mapZero]
      simp only [hmap, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    have h1 := hm.1 a c hc
    cases c <;> simpa [Mem.read8, Mem.perm, AsmCore.Mem.isLazyFree, hcell] using h1

theorem protNoneGroundHeap_union_matches_mapProtNone {m : X86.Memory} {h : AtomSep.GroundHeap}
    {base : BitVec 64} {size : Nat}
    (hm : h.Matches m) (hcm : m.canMap base size = true) :
    ((protNoneGroundHeap base size).union h).Matches
      ((m.mapZero base size).setPermNonFrozen base size Perm.protNone) := by
  have hd : (protNoneGroundHeap base size).Disjoint h :=
    protNoneGroundHeap_disjoint_of_canMap hm hcm
  refine AtomSep.GroundHeap.union_matches hd ?_ ?_
  · refine ⟨fun a c hc => ?_, protNoneGroundHeap_ghostValid _ _⟩
    dsimp only [protNoneGroundHeap] at hc
    split at hc
    · next hlt =>
      cases hc
      have hunm : m.perm a = none := by simpa using allPerm_at_sub hcm hlt
      have hcell0 : (m.mapZero base size).cells a = some (some (Perm.rw, VmMeta.defaultMeta), 0#8) := by
        dsimp only [Mem.mapZero]; simp only [hlt, hunm, decide_true]; rfl
      have hperm0 : (m.mapZero base size).perm a = some Perm.rw := by simp only [Mem.perm, hcell0]
      have hcell : ((m.mapZero base size).setPermNonFrozen base size Perm.protNone).cells a =
          some (some (Perm.protNone, VmMeta.defaultMeta), 0#8) := by
        dsimp only [Mem.setPermNonFrozen]
        simp only [hlt, hperm0, decide_true, AsmCore.Mem.isLazyFree, AsmCore.Mem.isAnon,
          Mem.read8, hcell0, VmMeta.defaultMeta]; rfl
      exact ⟨by simp only [Mem.perm, hcell], by simp only [AsmCore.Mem.isLazyFree, hcell, VmMeta.defaultMeta]⟩
    · cases hc
  · refine ⟨fun a c hc => ?_, hm.2⟩
    have hmap := groundHeap_phys_mapped hm hc
    have hnot : ¬ (a - base).toNat < size := fun hlt => by
      have hunm : m.perm a = none := by simpa using allPerm_at_sub hcm hlt
      rw [hunm] at hmap; cases hmap
    have hcell0 : (m.mapZero base size).cells a = m.cells a := by
      dsimp only [Mem.mapZero]
      simp only [hmap, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    have hcell : ((m.mapZero base size).setPermNonFrozen base size Perm.protNone).cells a = m.cells a := by
      dsimp only [Mem.setPermNonFrozen]
      simp only [hnot, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hcell0]
    have h1 := hm.1 a c hc
    cases c <;> simpa [Mem.read8, Mem.perm, AsmCore.Mem.isLazyFree, hcell] using h1

theorem rwGroundHeap_remapRw_matches {m : X86.Memory} {h_rest : AtomSep.GroundHeap}
    {oldBase newBase : BitVec 64} {oldBs : List (BitVec 8)} {newAligned : Nat}
    (hd_old : (rwGroundHeap oldBase oldBs).Disjoint h_rest)
    (hm : ((rwGroundHeap oldBase oldBs).union h_rest).Matches m)
    (hvalid_new : X86.ValidMmapAddr (m.unmapNonFrozen oldBase oldBs.length) newBase newAligned) :
    let newBs := oldBs.take newAligned ++ List.replicate (newAligned - oldBs.length) 0#8
    (rwGroundHeap newBase newBs).Disjoint h_rest ∧
    ((rwGroundHeap newBase newBs).union h_rest).Matches
      (m.remapRw oldBase oldBs.length newBase newAligned) := by
  intro newBs
  have hnewBs_len : newBs.length = newAligned := by
    dsimp only [newBs]; simp only [List.length_append, List.length_take, List.length_replicate]; omega
  have hcm_new : (m.unmapNonFrozen oldBase oldBs.length).canMap newBase newAligned = true :=
    hvalid_new.2.2.2.2.2
  have hm_old : (rwGroundHeap oldBase oldBs).Matches m := AtomSep.GroundHeap.matches_union_left hd_old hm
  have hm_rest : h_rest.Matches m := AtomSep.GroundHeap.matches_union_right hd_old hm
  have hrest_out_old : ∀ a c, h_rest.phys a = some c → ¬ (a - oldBase).toNat < oldBs.length := by
    intro a c hc hlt
    rcases hd_old.1 a with h1 | h2 | ⟨_, hro, _⟩
    · simp only [rwGroundHeap, hlt, ↓reduceDIte] at h1; cases h1
    · rw [hc] at h2; cases h2
    · simp only [rwGroundHeap, hlt, ↓reduceDIte] at hro; cases hro
  have hrest_out_new : ∀ a c, h_rest.phys a = some c → ¬ (a - newBase).toNat < newAligned := by
    intro a c hc hlt
    have hunm : (m.unmapNonFrozen oldBase oldBs.length).perm a = none := by
      simpa using allPerm_at_sub hcm_new hlt
    rw [unmapNonFrozen_perm] at hunm
    have hnot_old := hrest_out_old a c hc
    simp only [hnot_old, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hunm
    have hmap := groundHeap_phys_mapped hm_rest hc
    rw [hunm] at hmap; cases hmap
  have hd_new : (rwGroundHeap newBase newBs).Disjoint h_rest := by
    refine ⟨fun a => ?_, fun _ => Or.inl rfl, fun _ _ => Or.inl rfl,
      fun _ _ _ _ h' => by rcases h' with ⟨h1, _⟩ | ⟨_, h1⟩ <;> nomatch h1⟩
    by_cases ha : (a - newBase).toNat < newBs.length
    · right; left
      cases hc : h_rest.phys a with
      | none => rfl
      | some c => exact absurd (hnewBs_len ▸ ha) (hrest_out_new a c hc)
    · left; simp only [rwGroundHeap, ha, ↓reduceDIte]
  refine ⟨hd_new, AtomSep.GroundHeap.union_matches hd_new ?_ ?_⟩
  · refine ⟨fun a c hc => ?_, rwGroundHeap_ghostValid _ _⟩
    dsimp only [rwGroundHeap] at hc
    split at hc
    · next hlt =>
      cases hc
      have hlt_new : (a - newBase).toNat < newAligned := hnewBs_len ▸ hlt
      have hunm : (m.unmapNonFrozen oldBase oldBs.length).perm a = none := by
        simpa using allPerm_at_sub hcm_new hlt_new
      have hnf_a : (m.perm a).frozen = false := by
        rw [unmapNonFrozen_perm] at hunm
        cases hfr : (m.perm a).frozen with
        | false => rfl
        | true =>
          simp only [hfr, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hunm
          rw [hunm] at hfr; cases hfr
      have hcell : (m.remapRw oldBase oldBs.length newBase newAligned).cells a =
          some (some (Perm.rw,
            if (a - newBase).toNat < oldBs.length then
              { lazyFree := m.isLazyFree (oldBase + BitVec.ofNat 64 (a - newBase).toNat),
                anon := m.isAnon (oldBase + BitVec.ofNat 64 (a - newBase).toNat) }
            else {}),
            if (a - newBase).toNat < oldBs.length then
              m.read8 (oldBase + BitVec.ofNat 64 (a - newBase).toNat)
            else 0#8) := by
        dsimp only [Mem.remapRw]
        simp only [hnf_a, hlt_new, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt_old : (a - newBase).toNat < oldBs.length
      · let off := (a - newBase).toNat
        have hoff_lt64 : off < 2 ^ 64 := (a - newBase).isLt
        have hsub_old : ((oldBase + BitVec.ofNat 64 off) - oldBase).toNat = off := by
          have : (oldBase + BitVec.ofNat 64 off) - oldBase = BitVec.ofNat 64 off := by bv_omega
          rw [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff_lt64]
        have hold_cell : (rwGroundHeap oldBase oldBs).phys (oldBase + BitVec.ofNat 64 off) =
            some (.rw (oldBs[off]'hlt_old)) := by
          dsimp only [rwGroundHeap]
          have h1 : ((oldBase + BitVec.ofNat 64 off) - oldBase).toNat < oldBs.length := by
            rw [hsub_old]; exact hlt_old
          simp only [h1, ↓reduceDIte]
          congr 2; simp only [hsub_old]
        obtain ⟨hr_old, _, hlf_old⟩ := hm_old.1 _ _ hold_cell
        have hget : newBs[off]'hlt = oldBs[off]'hlt_old := by
          dsimp only [newBs]
          have hlt_take : off < (oldBs.take newAligned).length := by
            rw [List.length_take]; omega
          rw [List.getElem_append_left hlt_take, List.getElem_take]
        refine ⟨?_, ?_, ?_⟩
        · simp only [Mem.read8, hcell, hlt_old, ↓reduceIte]
          exact hr_old.trans hget.symm
        · simp only [Mem.perm, hcell]
        · simp only [AsmCore.Mem.isLazyFree, hcell, hlt_old, ↓reduceIte]
          exact hlf_old
      · have hget : newBs[(a - newBase).toNat]'hlt = 0#8 := by
          dsimp only [newBs]
          have hge_take : (oldBs.take newAligned).length ≤ (a - newBase).toNat := by
            rw [List.length_take]; omega
          rw [List.getElem_append_right hge_take, List.getElem_replicate]
        refine ⟨?_, ?_, ?_⟩
        · simp only [Mem.read8, hcell, hlt_old, ↓reduceIte, hget]
        · simp only [Mem.perm, hcell]
        · simp only [AsmCore.Mem.isLazyFree, hcell, hlt_old, ↓reduceIte]
    · cases hc
  · refine ⟨fun a c hc => ?_, hm_rest.2⟩
    have hnot_old := hrest_out_old a c hc
    have hnot_new := hrest_out_new a c hc
    have hcell : (m.remapRw oldBase oldBs.length newBase newAligned).cells a = m.cells a := by
      dsimp only [Mem.remapRw]
      by_cases hfr : (m.perm a).frozen = true
      · simp only [hfr, ↓reduceIte]
      · simp only [hfr, hnot_new, hnot_old, Bool.false_eq_true, ↓reduceIte]
    have h1 := hm_rest.1 a c hc
    cases c <;> simpa [Mem.read8, Mem.perm, AsmCore.Mem.isLazyFree, hcell] using h1

theorem groundHeap_unmapNonFrozen_matches {m : X86.Memory} {h_free h_rest : AtomSep.GroundHeap}
    {addr : BitVec 64} {size : Nat}
    (hd : h_free.Disjoint h_rest)
    (hm : (h_free.union h_rest).Matches m)
    (hcover : ∀ a, (a - addr).toNat < size → h_free.phys a ≠ none ∧ ∀ b, h_free.phys a ≠ some (.ro b)) :
    h_rest.Matches (m.unmapNonFrozen addr size) := by
  have hm_rest : h_rest.Matches m := AtomSep.GroundHeap.matches_union_right hd hm
  refine ⟨fun a c hc => ?_, hm_rest.2⟩
  have hnot : ¬ (a - addr).toNat < size := fun hlt => by
    have ⟨hne, hnro⟩ := hcover a hlt
    rcases hd.1 a with h1 | h2 | ⟨b, hro, _⟩
    · exact hne h1
    · rw [hc] at h2; cases h2
    · exact hnro b hro
  have hcell : (m.unmapNonFrozen addr size).cells a = m.cells a := by
    dsimp only [Mem.unmapNonFrozen]
    simp only [hnot, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have h1 := hm_rest.1 a c hc
  cases c <;> simpa [Mem.read8, Mem.perm, AsmCore.Mem.isLazyFree, hcell] using h1

theorem rwGroundHeap_writeBytes_matches {m : X86.Memory} {h_rest : AtomSep.GroundHeap}
    {buf : BitVec 64} {oldBs newBs : List (BitVec 8)}
    (hlen : oldBs.length = newBs.length)
    (hlen64 : newBs.length ≤ 2 ^ 64)
    (hd : (rwGroundHeap buf oldBs).Disjoint h_rest)
    (hm : ((rwGroundHeap buf oldBs).union h_rest).Matches m) :
    (rwGroundHeap buf newBs).Disjoint h_rest ∧
    ((rwGroundHeap buf newBs).union h_rest).Matches (m.writeBytes buf newBs) := by
  have hm_old : (rwGroundHeap buf oldBs).Matches m := AtomSep.GroundHeap.matches_union_left hd hm
  have hm_rest : h_rest.Matches m := AtomSep.GroundHeap.matches_union_right hd hm
  have hd_new : (rwGroundHeap buf newBs).Disjoint h_rest := by
    refine ⟨fun a => ?_, fun _ => Or.inl rfl, fun _ _ => Or.inl rfl,
      fun _ _ _ _ h' => by rcases h' with ⟨h1, _⟩ | ⟨_, h1⟩ <;> nomatch h1⟩
    rcases hd.1 a with h1 | h2 | ⟨_, hro, _⟩
    · left
      dsimp only [rwGroundHeap] at h1 ⊢
      split at h1
      · cases h1
      · next hnot =>
        have hnot' : ¬ (a - buf).toNat < newBs.length := by omega
        simp only [hnot', ↓reduceDIte]
    · exact Or.inr (Or.inl h2)
    · dsimp only [rwGroundHeap] at hro
      split at hro <;> cases hro
  have hperm_buf : ∀ i < newBs.length, m.perm (buf + BitVec.ofNat 64 i) = some Perm.rw := by
    intro i hi
    have hi_old : i < oldBs.length := hlen.symm ▸ hi
    have hsub : ((buf + BitVec.ofNat 64 i) - buf).toNat = i := by
      have : (buf + BitVec.ofNat 64 i) - buf = BitVec.ofNat 64 i := by bv_omega
      rw [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hcell : (rwGroundHeap buf oldBs).phys (buf + BitVec.ofNat 64 i) =
        some (.rw (oldBs[i]'hi_old)) := by
      dsimp only [rwGroundHeap]
      have hlt : ((buf + BitVec.ofNat 64 i) - buf).toNat < oldBs.length := by rw [hsub]; exact hi_old
      simp only [hlt, ↓reduceDIte]
      congr 2; simp only [hsub]
    exact (hm_old.1 _ _ hcell).2.1
  refine ⟨hd_new, AtomSep.GroundHeap.union_matches hd_new ?_ ?_⟩
  · refine ⟨fun a c hc => ?_, rwGroundHeap_ghostValid _ _⟩
    dsimp only [rwGroundHeap] at hc
    split at hc
    · next hlt =>
      cases hc
      have ha_eq : buf + BitVec.ofNat 64 (a - buf).toNat = a := by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega
      have hw := AtomSep.LinuxMem.writeBytes_in m buf newBs hlen64 (a - buf).toNat hlt
      rw [ha_eq] at hw
      have hp : m.perm a = some Perm.rw := by
        have h1 := hperm_buf (a - buf).toNat hlt; rwa [ha_eq] at h1
      exact ⟨hw.2, by rw [AtomSep.LinuxMem.writeBytes_perm, hp], hw.1⟩
    · cases hc
  · refine ⟨fun a c hc => ?_, hm_rest.2⟩
    have hnot : ¬ (a - buf).toNat < newBs.length := fun hlt => by
      rcases hd_new.1 a with h1 | h2 | ⟨_, hro, _⟩
      · simp only [rwGroundHeap, hlt, ↓reduceDIte] at h1; cases h1
      · rw [hc] at h2; cases h2
      · simp only [rwGroundHeap, hlt, ↓reduceDIte] at hro; cases hro
    have hcell := AtomSep.LinuxMem.writeBytes_cells_out m buf newBs hlen64 hnot
    have h1 := hm_rest.1 a c hc
    cases c <;> simpa [Mem.read8, Mem.perm, AsmCore.Mem.isLazyFree, hcell] using h1

/-- Exact splitting / joining of contiguous writable byte ranges in `rwGroundHeap`. -/
theorem rwGroundHeap_append (base : BitVec 64) (bs1 bs2 : List (BitVec 8))
    (hlen : bs1.length + bs2.length ≤ 2 ^ 64) :
    (rwGroundHeap base bs1).Disjoint (rwGroundHeap (base + BitVec.ofNat 64 bs1.length) bs2) ∧
    (rwGroundHeap base bs1).union (rwGroundHeap (base + BitVec.ofNat 64 bs1.length) bs2) =
      rwGroundHeap base (bs1 ++ bs2) := by
  have hsub_shift : ∀ a : BitVec 64,
      ¬ (a - base).toNat < bs1.length →
      (a - (base + BitVec.ofNat 64 bs1.length)).toNat = (a - base).toNat - bs1.length := by
    intro a hge
    have hdiff : a - (base + BitVec.ofNat 64 bs1.length) = (a - base) - BitVec.ofNat 64 bs1.length := by
      bv_omega
    rw [hdiff, BitVec.toNat_sub]
    have hlt64 : bs1.length < 2 ^ 64 := by
      have : (a - base).toNat < 2 ^ 64 := (a - base).isLt
      omega
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
    have hlt2 : (a - base).toNat < 2 ^ 64 := (a - base).isLt
    have heq : 2 ^ 64 - bs1.length + (a - base).toNat = 2 ^ 64 + ((a - base).toNat - bs1.length) := by
      omega
    rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hsub_lt : ∀ a : BitVec 64,
      (a - base).toNat < bs1.length →
      ¬ (a - (base + BitVec.ofNat 64 bs1.length)).toNat < bs2.length := by
    intro a hlt hlt2
    have hdiff : a - (base + BitVec.ofNat 64 bs1.length) = (a - base) - BitVec.ofNat 64 bs1.length := by
      bv_omega
    rw [hdiff, BitVec.toNat_sub] at hlt2
    have hlt64 : bs1.length < 2 ^ 64 := by
      have : (a - base).toNat < 2 ^ 64 := (a - base).isLt
      omega
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64] at hlt2
    have hmod : (2 ^ 64 - bs1.length + (a - base).toNat) % 2 ^ 64 =
        2 ^ 64 - bs1.length + (a - base).toNat := Nat.mod_eq_of_lt (by omega)
    rw [hmod] at hlt2
    omega
  refine ⟨⟨fun a => ?_, fun _ => Or.inl rfl, fun _ _ => Or.inl rfl,
    fun _ _ _ _ h' => by rcases h' with ⟨h1, _⟩ | ⟨_, h1⟩ <;> nomatch h1⟩, ?_⟩
  · by_cases h1 : (a - base).toNat < bs1.length
    · right; left
      have h2 := hsub_lt a h1
      simp only [rwGroundHeap, h2, ↓reduceDIte]
    · left
      simp only [rwGroundHeap, h1, ↓reduceDIte]
  · unfold AtomSep.GroundHeap.union rwGroundHeap
    congr 1
    funext a
    by_cases ha1 : (a - base).toNat < bs1.length
    · have ha12 : (a - base).toNat < (bs1 ++ bs2).length := by simp only [List.length_append]; omega
      simp only [ha1, ha12, ↓reduceDIte, List.getElem_append_left ha1]
    · simp only [ha1, ↓reduceDIte]
      have hs := hsub_shift a ha1
      by_cases ha2 : (a - (base + BitVec.ofNat 64 bs1.length)).toNat < bs2.length
      · have ha12 : (a - base).toNat < (bs1 ++ bs2).length := by simp only [List.length_append]; omega
        simp only [ha2, ha12, ↓reduceDIte]
        congr 2
        rw [List.getElem_append_right (by omega)]
        simp only [hs]
      · have ha12 : ¬ (a - base).toNat < (bs1 ++ bs2).length := by simp only [List.length_append]; omega
        simp only [ha2, ha12, ↓reduceDIte]

/-! ## 4. Explicit VM-Metadata-Coupled Framing Invariant (`AllocVmFrameInv`) & `AllocCtExec` -/

/-- Explicit VM-metadata-coupled framing invariant for x86-64 `EnvModel.linuxAlloc` executions under
    `.classicCt`: couples the 7 public VM-metadata fields (`AllocVmPub`), the accumulated projected
    effect trace `tr` (`ctTrace? tr = some ct`), frozen code/rodata preservation (`KeepsFrozen`),
    well-formedness (`UserVaMapped`, signal/rlimit invariant), TLS segment bases (`fsBase`,
    `gsBase`), and disjoint caller frame `h_fr` against the subroutine's owned `GroundHeap` `h_own`. -/
structure AllocVmFrameInv (s0 : X86.State) (h_fr : AtomSep.GroundHeap)
    (pc : BitVec 64) (vm : AllocVmPub) (ct : List X86.Effect)
    (s : X86.State) (tr : List X86.Effect) (h_own : AtomSep.GroundHeap) : Prop where
  running     : s.status = .Running
  rip_eq      : s.rip = pc
  vm_eq       : AllocVmPub.ofState s = vm
  ct_eq       : AsmCore.ctTrace? tr = some ct
  keepsFrozen : s0.mem.KeepsFrozen s.mem
  userVa      : SpecsX86.UserVaMapped s.mem
  sigInv      : (s.os.sigPending &&& ~~~s.os.sigMask) = 0#64 ∧
                (s.os.sigPending &&& ~~~AsmCore.SIGABRT_MASK) = 0#64 ∧
                s.os.rlimits = {}
  fsBase_eq   : s.fsBase = s0.fsBase
  gsBase_eq   : s.gsBase = s0.gsBase
  disjoint_fr : h_own.Disjoint h_fr
  matches_mem : (h_own.union h_fr).Matches s.mem

/-- Shrink the owned `GroundHeap` inside `AllocVmFrameInv` along any `GroundHeap.Sub` witness,
    preserving the disjoint caller frame `h_fr` and all VM-metadata / trace couplings. -/
theorem AllocVmFrameInv.mono_own {s0 : X86.State} {h_fr : AtomSep.GroundHeap}
    {pc : BitVec 64} {vm : AllocVmPub} {ct : List X86.Effect}
    {s : X86.State} {tr : List X86.Effect} {h_own h_own' : AtomSep.GroundHeap}
    (hinv : AllocVmFrameInv s0 h_fr pc vm ct s tr h_own)
    (hsub : h_own'.Sub h_own) :
    AllocVmFrameInv s0 h_fr pc vm ct s tr h_own' :=
  { running := hinv.running
    rip_eq := hinv.rip_eq
    vm_eq := hinv.vm_eq
    ct_eq := hinv.ct_eq
    keepsFrozen := hinv.keepsFrozen
    userVa := hinv.userVa
    sigInv := hinv.sigInv
    fsBase_eq := hinv.fsBase_eq
    gsBase_eq := hinv.gsBase_eq
    disjoint_fr := AtomSep.GroundHeap.sub_disjoint_left hsub hinv.disjoint_fr
    matches_mem := AtomSep.GroundHeap.sub_union_matches_left hsub hinv.disjoint_fr hinv.matches_mem }

/-- Parameterized composable oracle-coupled constant-time execution judgment under `.classicCt`
    and an environment model `envM` (specialized below to `EnvModel.linuxAlloc` and
    `EnvModel.linuxAllocRand`). -/
@[expose] def AllocCtExecFor (envM : SpecsX86.EnvModel) (oracle : envM.Oracle)
    (s0 : X86.State) (h_fr : AtomSep.GroundHeap)
    (pc : BitVec 64) (vm : AllocVmPub) (ct : List X86.Effect)
    (P : X86.State → AtomSep.GroundHeap → Prop)
    (Q : BitVec 64 → AllocVmPub → List X86.Effect → X86.State → AtomSep.GroundHeap → Prop) : Prop :=
  ∀ s tr h_own,
    AllocVmFrameInv s0 h_fr pc vm ct s tr h_own →
    P s h_own →
    SpecsX86.ModelStepReaches .classicCt envM oracle
      (fun sf tr' =>
        ∃ pc' vm' ct' h_post,
          AllocVmFrameInv s0 h_fr pc' vm' ct' sf tr' h_post ∧
          Q pc' vm' ct' sf h_post)
      s tr

/-- Composable oracle-coupled constant-time execution judgment under `.classicCt` and
    `SpecsX86.EnvModel.linuxAlloc` for a fixed valid allocator oracle `oracle`, entry state `s0`,
    and caller frame `h_fr`. -/
abbrev AllocCtExec (oracle : SpecsX86.AllocOracle) :=
  AllocCtExecFor SpecsX86.EnvModel.linuxAlloc oracle

/-- Composable oracle-coupled constant-time execution judgment under `.classicCt` and
    `SpecsX86.EnvModel.linuxAllocRand` (permitting `SYS_getrandom` in addition to `Syscall.alloc`). -/
abbrev AllocCtExecRand (oracle : SpecsX86.AllocOracle) :=
  AllocCtExecFor SpecsX86.EnvModel.linuxAllocRand oracle

namespace AllocCtExecFor

theorem ret {envM : SpecsX86.EnvModel} {oracle : envM.Oracle}
    {s0 : X86.State} {h_fr : AtomSep.GroundHeap}
    {pc : BitVec 64} {vm : AllocVmPub} {ct : List X86.Effect}
    {P : X86.State → AtomSep.GroundHeap → Prop} :
    AllocCtExecFor envM oracle s0 h_fr pc vm ct P
      (fun pc' vm' ct' sf h_post => pc' = pc ∧ vm' = vm ∧ ct' = ct ∧ P sf h_post) :=
  fun _ _ h_own hinv hP => .here ⟨pc, vm, ct, h_own, hinv, rfl, rfl, rfl, hP⟩

theorem conseq {envM : SpecsX86.EnvModel} {oracle : envM.Oracle}
    {s0 : X86.State} {h_fr : AtomSep.GroundHeap}
    {pc : BitVec 64} {vm : AllocVmPub} {ct : List X86.Effect}
    {P P' : X86.State → AtomSep.GroundHeap → Prop}
    {Q Q' : BitVec 64 → AllocVmPub → List X86.Effect → X86.State → AtomSep.GroundHeap → Prop}
    (hpre : ∀ s tr h, AllocVmFrameInv s0 h_fr pc vm ct s tr h → P' s h → P s h)
    (h1 : AllocCtExecFor envM oracle s0 h_fr pc vm ct P Q)
    (hpost : ∀ pc' vm' ct' sf tr' h,
      AllocVmFrameInv s0 h_fr pc' vm' ct' sf tr' h →
      Q pc' vm' ct' sf h → Q' pc' vm' ct' sf h) :
    AllocCtExecFor envM oracle s0 h_fr pc vm ct P' Q' :=
  fun s tr h_own hinv hP' =>
    (h1 s tr h_own hinv (hpre s tr h_own hinv hP')).mono
      fun sf tr' ⟨pc', vm', ct', h_post, hinv', hq⟩ =>
        ⟨pc', vm', ct', h_post, hinv', hpost pc' vm' ct' sf tr' h_post hinv' hq⟩

/-- Consequence rule allowing the postcondition to shrink owned heap (`h_post'.Sub h_post`). -/
theorem conseq_shrink {envM : SpecsX86.EnvModel} {oracle : envM.Oracle}
    {s0 : X86.State} {h_fr : AtomSep.GroundHeap}
    {pc : BitVec 64} {vm : AllocVmPub} {ct : List X86.Effect}
    {P P' : X86.State → AtomSep.GroundHeap → Prop}
    {Q Q' : BitVec 64 → AllocVmPub → List X86.Effect → X86.State → AtomSep.GroundHeap → Prop}
    (hpre : ∀ s tr h, AllocVmFrameInv s0 h_fr pc vm ct s tr h → P' s h → P s h)
    (h1 : AllocCtExecFor envM oracle s0 h_fr pc vm ct P Q)
    (hpost : ∀ pc' vm' ct' sf tr' h,
      AllocVmFrameInv s0 h_fr pc' vm' ct' sf tr' h →
      Q pc' vm' ct' sf h →
      ∃ h', h'.Sub h ∧ Q' pc' vm' ct' sf h') :
    AllocCtExecFor envM oracle s0 h_fr pc vm ct P' Q' :=
  fun s tr h_own hinv hP' =>
    (h1 s tr h_own hinv (hpre s tr h_own hinv hP')).mono
      fun sf tr' ⟨pc', vm', ct', h_post, hinv', hq⟩ =>
        let ⟨h_post', hsub, hq'⟩ := hpost pc' vm' ct' sf tr' h_post hinv' hq
        ⟨pc', vm', ct', h_post', hinv'.mono_own hsub, hq'⟩

theorem bind {envM : SpecsX86.EnvModel} {oracle : envM.Oracle}
    {s0 : X86.State} {h_fr : AtomSep.GroundHeap}
    {pc : BitVec 64} {vm : AllocVmPub} {ct : List X86.Effect}
    {P : X86.State → AtomSep.GroundHeap → Prop}
    {M Q : BitVec 64 → AllocVmPub → List X86.Effect → X86.State → AtomSep.GroundHeap → Prop}
    (h1 : AllocCtExecFor envM oracle s0 h_fr pc vm ct P M)
    (h2 : ∀ pc1 vm1 ct1,
      AllocCtExecFor envM oracle s0 h_fr pc1 vm1 ct1 (M pc1 vm1 ct1) Q) :
    AllocCtExecFor envM oracle s0 h_fr pc vm ct P Q :=
  fun s tr h_own hinv hP =>
    (h1 s tr h_own hinv hP).bind fun sf tr' ⟨pc1, vm1, ct1, h1_own, hinv1, hM⟩ =>
      h2 pc1 vm1 ct1 sf tr' h1_own hinv1 hM

theorem bind_fixed {envM : SpecsX86.EnvModel} {oracle : envM.Oracle}
    {s0 : X86.State} {h_fr : AtomSep.GroundHeap}
    {pc pc1 : BitVec 64} {vm vm1 : AllocVmPub} {ct ct1 : List X86.Effect}
    {P M : X86.State → AtomSep.GroundHeap → Prop}
    {Q : BitVec 64 → AllocVmPub → List X86.Effect → X86.State → AtomSep.GroundHeap → Prop}
    (h1 : AllocCtExecFor envM oracle s0 h_fr pc vm ct P
      (fun pc' vm' ct' sf h => pc' = pc1 ∧ vm' = vm1 ∧ ct' = ct1 ∧ M sf h))
    (h2 : AllocCtExecFor envM oracle s0 h_fr pc1 vm1 ct1 M Q) :
    AllocCtExecFor envM oracle s0 h_fr pc vm ct P Q :=
  bind h1 fun _ _ _ s tr h_own hinv ⟨hpc, hvm, hct, hM⟩ => by
    subst hpc; subst hvm; subst hct
    exact h2 s tr h_own hinv hM

/-- State- and heap-introspecting sequential composition for `AllocCtExecFor`. -/
theorem bind_state {envM : SpecsX86.EnvModel} {oracle : envM.Oracle}
    {s0 : X86.State} {h_fr : AtomSep.GroundHeap}
    {pc : BitVec 64} {vm : AllocVmPub} {ct : List X86.Effect}
    {P : X86.State → AtomSep.GroundHeap → Prop}
    {M Q : BitVec 64 → AllocVmPub → List X86.Effect → X86.State → AtomSep.GroundHeap → Prop}
    (h1 : AllocCtExecFor envM oracle s0 h_fr pc vm ct P M)
    (h2 : ∀ pc1 vm1 ct1 st1 h1,
      M pc1 vm1 ct1 st1 h1 →
      AllocCtExecFor envM oracle s0 h_fr pc1 vm1 ct1 (fun st h => st = st1 ∧ h = h1) Q) :
    AllocCtExecFor envM oracle s0 h_fr pc vm ct P Q :=
  bind h1 fun pc1 vm1 ct1 st1 tr1 h1 hinv1 hM =>
    h2 pc1 vm1 ct1 st1 h1 hM st1 tr1 h1 hinv1 ⟨rfl, rfl⟩

/-- Lift any `AllocCtExec` (`EnvModel.linuxAlloc`) segment into `AllocCtExecRand`
    (`EnvModel.linuxAllocRand`). -/
theorem toRand {oracle : SpecsX86.AllocOracle} {s0 : X86.State} {h_fr : AtomSep.GroundHeap}
    {pc : BitVec 64} {vm : AllocVmPub} {ct : List X86.Effect}
    {P : X86.State → AtomSep.GroundHeap → Prop}
    {Q : BitVec 64 → AllocVmPub → List X86.Effect → X86.State → AtomSep.GroundHeap → Prop}
    (h : AllocCtExec oracle s0 h_fr pc vm ct P Q) :
    AllocCtExecRand oracle s0 h_fr pc vm ct P Q :=
  fun s tr h_own hinv hP =>
    (h s tr h_own hinv hP).linuxAlloc_to_linuxAllocRand
      fun _ _ _ hex ⟨_, _, _, _, hinv', _⟩ => by rw [hinv'.running] at hex; cases hex

end AllocCtExecFor

namespace AllocCtExec

export AllocCtExecFor (ret conseq conseq_shrink bind bind_fixed bind_state toRand)

/-! ### Lifting Non-`SYSCALL` `X86.ReachesEff` Blocks into `AllocCtExec` -/

private def noSvcEffects (eff : List X86.Effect) : Prop :=
  ∀ e ∈ eff, match e with
    | .svcObs _ _ => False
    | .syscall _ => False
    | .varTime => False
    | _ => True

private theorem noSvcEffects_of_ctTrace_noSvc {eff ct : List X86.Effect}
    (hct : AsmCore.ctTrace? eff = some ct)
    (hno : ∀ e ∈ ct, match e with | .svcObs _ _ => False | .syscall _ => False | _ => True) :
    noSvcEffects eff := by
  intro e he
  induction eff generalizing ct with
  | nil => cases he
  | cons a tl ih =>
    rw [ctTrace?_cons] at hct
    cases ha : AsmCore.ctEffect? a with
    | none => simp [ha] at hct
    | some a' =>
      cases htl : AsmCore.ctTrace? tl with
      | none => simp [ha, htl] at hct
      | some tl' =>
        simp only [ha, htl, Option.some.injEq] at hct
        subst hct
        rcases List.mem_cons.mp he with rfl | hmem
        · have ha' := hno a' (List.mem_cons_self ..)
          cases e with
          | svcObs _ _ => simp [AsmCore.ctEffect?] at ha; subst ha; exact False.elim ha'
          | syscall _ =>
            unfold AsmCore.ctEffect? at ha
            split at ha <;> cases ha <;> exact False.elim ha'
          | varTime => simp [AsmCore.ctEffect?] at ha
          | _ => trivial
        · exact ih htl (fun x hx => hno x (List.mem_cons_of_mem a' hx)) hmem

private theorem linuxSvcEffects_not_noSvc (s s' : X86.State) :
    ¬ noSvcEffects (X86.linuxSvcEffects s s') := by
  intro h
  have hmem : ∀ (hd : X86.Effect) (tl : List X86.Effect),
      X86.linuxSvcEffects s s' = hd :: tl →
      (match hd with | .svcObs _ _ => False | .syscall _ => False | .varTime => False | _ => True) :=
    fun hd tl heq => h hd (heq ▸ List.mem_cons_self ..)
  unfold X86.linuxSvcEffects at h
  cases hs : s'.status with
  | Halted | Panicked | OutOfMemory | Exception _ =>
    simp only [hs] at h; exact h .varTime (List.mem_cons_self ..)
  | Exited code =>
    simp only [hs] at h
    split at h <;> exact h _ (List.mem_cons_self ..)
  | Signaled sig =>
    simp only [hs] at h
    split at h <;> exact h _ (List.mem_cons_self ..)
  | Running =>
    simp only [hs] at h
    split at h
    all_goals
      try exact h _ (List.mem_cons_self ..)
      repeat (first | split at h | exact h _ (List.mem_cons_self ..))

private theorem not_syscall_of_noSvcEffects_step {prog : X86.Program} {s s' : X86.State}
    (hno : noSvcEffects (X86.stepEffects prog s s')) :
    ∀ len, prog.fetchMem s.mem s.rip ≠ some (.syscall, len) := by
  intro len hfetch
  apply linuxSvcEffects_not_noSvc s s'
  intro e he
  have hste : X86.stepEffects prog s s' = .pc s.rip :: X86.linuxSvcEffects s s' := by
    unfold X86.stepEffects; rw [hfetch]; rfl
  exact hno e (hste ▸ List.mem_cons_of_mem _ he)

private theorem stepReachesTrace_exists_done_prefix {prog : X86.Program}
    {done : X86.State → List X86.Effect → Prop} {s : X86.State} {tr : List X86.Effect}
    (h : X86.StepReachesTrace prog done s tr) :
    ∃ sf suf, done sf (tr ++ suf) := by
  induction h with
  | here hd => exact ⟨_, [], by simpa using hd⟩
  | step _ hprog _ ih =>
    rcases hprog with ⟨s', hs'⟩
    rcases ih s' hs' with ⟨sf, suf, hd⟩
    exact ⟨sf, _ ++ suf, by simpa [List.append_assoc] using hd⟩

private theorem step_nonSyscall_iff_alloc {prog : X86.Program} {s s' : X86.State}
    (hnoExt : ∀ pc, prog.externAt? pc = none)
    (hnsvc : ∀ len, prog.fetchMem s.mem s.rip ≠ some (.syscall, len)) :
    X86.Step prog s s' ↔ X86.Step X86.Program.alloc s s' := by
  have hfeq : prog.fetchMem s.mem s.rip = X86.Program.alloc.fetchMem s.mem s.rip := by
    unfold X86.CpuProgram.fetchMem
    rw [hnoExt s.rip]
    rfl
  constructor
  · intro hs
    cases hs with
    | exec hrun hfetch hns hdet hag => exact .exec hrun (hfeq ▸ hfetch) hns hdet hag
    | exec_nondet hrun hfetch hnondet hhw => exact .exec_nondet hrun (hfeq ▸ hfetch) hnondet hhw
    | exec_svc _ hfetch _ => exact absurd hfetch (hnsvc _)
    | halt_unmapped hrun hfetch _ => exact .halt_unmapped hrun (hfeq ▸ hfetch) rfl
    | extern _ hext _ => rw [hnoExt] at hext; cases hext
    | extern_fault _ hext _ => rw [hnoExt] at hext; cases hext
  · intro hs
    cases hs with
    | exec hrun hfetch hns hdet hag => exact .exec hrun (hfeq.symm ▸ hfetch) hns hdet hag
    | exec_nondet hrun hfetch hnondet hhw => exact .exec_nondet hrun (hfeq.symm ▸ hfetch) hnondet hhw
    | exec_svc _ hfetch _ => exact absurd (hfeq.symm ▸ hfetch) (hnsvc _)
    | halt_unmapped hrun hfetch _ => exact .halt_unmapped hrun (hfeq.symm ▸ hfetch) (hnoExt _)
    | extern _ hext _ => cases hext
    | extern_fault _ hext _ => cases hext

private theorem stepReachesTrace_nonSvc_to_modelStepReaches_linuxAlloc
    {prog : X86.Program} (hnoExt : ∀ pc, prog.externAt? pc = none)
    (oracle : SpecsX86.AllocOracle)
    {sInit : X86.State} {pfx : List X86.Effect}
    {done done' : X86.State → List X86.Effect → Prop}
    (hnoSvc : ∀ sf eff, done sf eff → noSvcEffects eff)
    (hreach : X86.StepReachesTrace prog done sInit [])
    (hdone : ∀ sf eff, done sf eff →
      AllocVmPub.ofState sf = AllocVmPub.ofState sInit →
      sInit.mem.KeepsFrozen sf.mem →
      sf.os = sInit.os →
      sf.fsBase = sInit.fsBase →
      sf.gsBase = sInit.gsBase →
      done' sf (pfx ++ eff)) :
    SpecsX86.ModelStepReaches .classicCt SpecsX86.EnvModel.linuxAlloc oracle done' sInit pfx := by
  have hgen : ∀ (s : X86.State) (eff : List X86.Effect),
      X86.StepReachesTrace prog done s eff →
      AllocVmPub.ofState s = AllocVmPub.ofState sInit →
      sInit.mem.KeepsFrozen s.mem →
      s.os = sInit.os →
      s.fsBase = sInit.fsBase →
      s.gsBase = sInit.gsBase →
      SpecsX86.ModelStepReaches .classicCt SpecsX86.EnvModel.linuxAlloc oracle done' s (pfx ++ eff) := by
    intro s eff hsr
    induction hsr with
    | @here sf eff hd =>
      intro hvm hkf hos hfs hgs
      exact .here (hdone sf eff hd hvm hkf hos hfs hgs)
    | @step s eff hrun hprog hnext ih =>
      intro hvm hkf hos hfs hgs
      obtain ⟨s1, hs1⟩ := hprog
      obtain ⟨sf0, suf0, hdone0⟩ := stepReachesTrace_exists_done_prefix (hnext s1 hs1)
      have hnoSvc0 : noSvcEffects (eff ++ X86.stepEffects prog s s1 ++ suf0) := hnoSvc sf0 _ hdone0
      have hnoSvc_step : noSvcEffects (X86.stepEffects prog s s1) :=
        fun e he => hnoSvc0 e (List.mem_append_left _ (List.mem_append_right _ he))
      have hnsvc : ∀ len, prog.fetchMem s.mem s.rip ≠ some (.syscall, len) :=
        not_syscall_of_noSvcEffects_step hnoSvc_step
      have hfeq : prog.fetchMem s.mem s.rip = X86.Program.alloc.fetchMem s.mem s.rip := by
        unfold X86.CpuProgram.fetchMem; rw [hnoExt s.rip]; rfl
      have hnotAlloc : SpecsX86.isAllocSvc X86.Program.alloc s = false := by
        unfold SpecsX86.isAllocSvc
        rw [← hfeq]
        cases hf : prog.fetchMem s.mem s.rip with
        | none => rfl
        | some p =>
          rcases p with ⟨inst, len⟩
          cases inst with
          | syscall => exact absurd hf (hnsvc len)
          | _ => rfl
      have hs1_alloc : X86.Step X86.Program.alloc s s1 :=
        (step_nonSyscall_iff_alloc hnoExt hnsvc).mp hs1
      refine .step hrun ⟨s1, hs1_alloc, fun h => by rw [hnotAlloc] at h; cases h⟩ fun s' ⟨hs'_alloc, _⟩ => ?_
      have hs'_prog : X86.Step prog s s' :=
        (step_nonSyscall_iff_alloc hnoExt hnsvc).mpr hs'_alloc
      have hpres : AllocVmPub.ofState s' = AllocVmPub.ofState s ∧ s.mem.KeepsFrozen s'.mem ∧
          s'.os = s.os ∧ s'.fsBase = s.fsBase ∧ s'.gsBase = s.gsBase := by
        cases hs'_prog with
        | exec _ _ _ _ hag => exact evalResult_agrees_presVm hag
        | exec_nondet _ _ _ hhw =>
          obtain ⟨hm, ho, hfs, hgs, _⟩ := X86.Model.nondetHwStep_preserves hhw
          refine ⟨?_, hm ▸ keepsFrozen_refl s.mem, ho, hfs, hgs⟩
          unfold AllocVmPub.ofState; rw [hm, ho]
        | exec_svc _ hfetch' _ => exact absurd hfetch' (hnsvc _)
        | halt_unmapped _ _ _ => exact ⟨rfl, keepsFrozen_refl s.mem, rfl, rfl, rfl⟩
        | extern _ hext _ => rw [hnoExt] at hext; cases hext
        | extern_fault _ hext _ => rw [hnoExt] at hext; cases hext
      have hste_eq : SpecsX86.LeakageModel.stepEffects .classicCt SpecsX86.EnvModel.linuxAlloc.prog s s' =
          X86.stepEffects prog s s' := by
        simp only [SpecsX86.LeakageModel.stepEffects, SpecsX86.EnvModel.linuxAlloc, X86.stepEffects, hfeq]
      rw [hste_eq, List.append_assoc]
      exact ih s' hs'_prog (hpres.1.trans hvm) (keepsFrozen_trans hkf hpres.2.1)
        (hpres.2.2.1.trans hos) (hpres.2.2.2.1.trans hfs) (hpres.2.2.2.2.trans hgs)
  simpa using hgen sInit [] hreach rfl (keepsFrozen_refl sInit.mem) rfl rfl rfl

/-- Lift any hook-free non-`SYSCALL` `X86.ReachesEff prog` block (for example `Program.pureMem` or
    `Program.noSyscalls`) directly into `AllocCtExec`, preserving `AllocVmPub`, `KeepsFrozen`,
    `fsBase`, `gsBase`, the exact framed owned heap `h_rest`, and arbitrary caller frame `h_fr`. -/
theorem of_reachesEff_prog {prog : X86.Program} (hnoExt : ∀ pc, prog.externAt? pc = none)
    (oracle : SpecsX86.AllocOracle)
    {s0 : X86.State} {h_fr h_rest : AtomSep.GroundHeap}
    {pc : BitVec 64} {vm : AllocVmPub} {ct : List X86.Effect}
    {frozenDom : BitVec 64 → Bool} {ctx : X86.SepProp}
    {P_pre : X86.State → X86.SepProp}
    {P_reg : BitVec 64 → X86Regs → Prop}
    {R_post : BitVec 64 → X86Regs → X86.SepProp}
    {ctDelta : BitVec 64 → X86Regs → List X86.Effect}
    [hns : ∀ pc' rb', X86.SepNoStop (R_post pc' rb')]
    {P : X86.State → AtomSep.GroundHeap → Prop}
    (hfrozen : ∀ a, frozenDom a = true →
      (s0.mem.perm a = some Perm.rx ∨ s0.mem.perm a = some Perm.ro) ∧ s0.mem.isLazyFree a = false)
    (hctx : ∀ (s : X86.State), s0.mem.KeepsFrozen s.mem →
      X86.Entails (X86.memPool s.mem frozenDom) (X86.bupd ctx))
    (hpre_split : ∀ s h_own, P s h_own →
      ∃ h_use, h_use.Disjoint h_rest ∧ h_own = h_use.union h_rest ∧
        X86.GroundHoldsExact h_use (P_pre s))
    (hreaches : ∀ s h_own, P s h_own →
      X86.ReachesEff prog (fun _ _ => False) pc
        (X86.sepConj ctx
          (X86.sepConj (X86.regsOwn (X86Regs.ofState s))
            (X86.sepConj (P_pre s)
              (X86.sepConj X86.ctUnboundedCtx (X86.ctTraceOwn [])))))
        (fun pc' =>
          X86.sepExists fun rb' =>
            X86.sepConj (X86.pure (P_reg pc' rb'))
              (X86.sepConj (X86.regsOwn rb')
                (X86.sepConj (R_post pc' rb') (X86.ctTraceOwn (ctDelta pc' rb'))))))
    (hnoSvc : ∀ pc' rb', P_reg pc' rb' →
      ∀ e ∈ ctDelta pc' rb', match e with | .svcObs _ _ => False | .syscall _ => False | _ => True) :
    AllocCtExec oracle s0 h_fr pc vm ct P
      (fun pc' vm' ct' sf h_post =>
        vm' = vm ∧
        P_reg pc' (X86Regs.ofState sf) ∧
        ct' = ct ++ ctDelta pc' (X86Regs.ofState sf) ∧
        ∃ h_out, h_out.Disjoint h_rest ∧ h_post = h_out.union h_rest ∧
          X86.GroundHoldsAt sf h_out (R_post pc' (X86Regs.ofState sf))) := by
  intro s tr h_own hinv hP
  obtain ⟨h_use, hd_ur, rfl, hpre_ex⟩ := hpre_split s h_own hP
  have hd_u_fr : h_use.Disjoint h_fr :=
    groundHeap_disjoint_union_right_fst hinv.disjoint_fr
  have hd_r_fr : h_rest.Disjoint h_fr :=
    groundHeap_disjoint_union_right_snd hd_ur hinv.disjoint_fr
  have hd_u_rfr : h_use.Disjoint (h_rest.union h_fr) :=
    AtomSep.GroundHeap.disjoint_symm
      (gh_union_disjoint_left (AtomSep.GroundHeap.disjoint_symm hd_ur)
        (AtomSep.GroundHeap.disjoint_symm hd_u_fr))
  have hm_u_rfr : (h_use.union (h_rest.union h_fr)).Matches s.mem := by
    rw [← groundHeap_union_assoc]; exact hinv.matches_mem
  have hm_use : h_use.Matches s.mem := AtomSep.GroundHeap.matches_union_left hd_u_rfr hm_u_rfr
  have hpre_at : X86.GroundHoldsAt s h_use (P_pre s) :=
    X86.GroundHoldsExact.to_holdsAt hinv.userVa hinv.sigInv hm_use hpre_ex
  have hfrozen_s : ∀ a, frozenDom a = true →
      (s.mem.perm a = some Perm.rx ∨ s.mem.perm a = some Perm.ro) ∧ s.mem.isLazyFree a = false := by
    intro a ha
    have ⟨hp0, hnlf0⟩ := hfrozen a ha
    have hfr0 : (s0.mem.perm a).frozen = true := by rcases hp0 with h | h <;> rw [h] <;> decide
    have hcells := keepsFrozen_iff_cells.mp hinv.keepsFrozen a hfr0
    exact ⟨by simp only [Mem.perm, hcells]; exact hp0,
      by simp only [AsmCore.Mem.isLazyFree, hcells]; exact hnlf0⟩
  have hstep := X86.ReachesEff.ground_adequacy_stepReachesTrace
    (prog := prog) (s0 := s) (entryPc := pc)
    (h_pre := h_use) (h_frame := h_rest.union h_fr)
    (frozenDom := frozenDom) (ctx := ctx)
    (P_pre := P_pre s) (P_reg := P_reg) (R_post := R_post) (ctPost := ctDelta)
    hinv.running hinv.rip_eq hinv.userVa hinv.sigInv
    hd_u_rfr hm_u_rfr hfrozen_s (hctx s hinv.keepsFrozen) hpre_at (hreaches s (h_use.union h_rest) hP)
  refine stepReachesTrace_nonSvc_to_modelStepReaches_linuxAlloc hnoExt oracle
    (fun sf eff ⟨_, _, hPreg, _, _, _, hct_eff⟩ => noSvcEffects_of_ctTrace_noSvc hct_eff (hnoSvc sf.rip _ hPreg))
    hstep
    (fun sf eff ⟨h_out, hsf_run, hPreg, hd_post, hm_post, hRPost, hct_eff⟩
      hvm_sf hkf_sf hos_sf hfs_sf hgs_sf => ?_)
  have hd_out_rest : h_out.Disjoint h_rest := gh_disjoint_of_right_union_left hd_post
  have hd_out_fr : h_out.Disjoint h_fr := gh_disjoint_of_right_union_right hd_r_fr hd_post
  have hd_or_fr : (h_out.union h_rest).Disjoint h_fr := gh_union_disjoint_left hd_out_fr hd_r_fr
  have hm_or_fr : ((h_out.union h_rest).union h_fr).Matches sf.mem := by
    rw [groundHeap_union_assoc]; exact hm_post
  have hva_sf : SpecsX86.UserVaMapped sf.mem := fun a hm => by
    have hp : sf.mem.perm a = s.mem.perm a := congrFun (congrArg AllocVmPub.perm hvm_sf) a
    rw [hp] at hm; exact hinv.userVa a hm
  have hsig_sf :
      (sf.os.sigPending &&& ~~~sf.os.sigMask) = 0#64 ∧
      (sf.os.sigPending &&& ~~~AsmCore.SIGABRT_MASK) = 0#64 ∧
      sf.os.rlimits = {} := by
    rw [hos_sf]; exact hinv.sigInv
  exact ⟨sf.rip, vm, ct ++ ctDelta sf.rip (X86Regs.ofState sf), h_out.union h_rest,
    { running := hsf_run
      rip_eq := rfl
      vm_eq := hvm_sf.trans hinv.vm_eq
      ct_eq := ctTrace?_append_some hinv.ct_eq hct_eff
      keepsFrozen := keepsFrozen_trans hinv.keepsFrozen hkf_sf
      userVa := hva_sf
      sigInv := hsig_sf
      fsBase_eq := hfs_sf.trans hinv.fsBase_eq
      gsBase_eq := hgs_sf.trans hinv.gsBase_eq
      disjoint_fr := hd_or_fr
      matches_mem := hm_or_fr },
    rfl, hPreg, rfl, h_out, hd_out_rest, rfl, hRPost⟩

/-- Lift any non-`SYSCALL` `X86.ReachesEff Program.pureMem` block into `AllocCtExec`. -/
theorem of_reachesEff (oracle : SpecsX86.AllocOracle)
    {s0 : X86.State} {h_fr h_rest : AtomSep.GroundHeap}
    {pc : BitVec 64} {vm : AllocVmPub} {ct : List X86.Effect}
    {frozenDom : BitVec 64 → Bool} {ctx : X86.SepProp}
    {P_pre : X86.State → X86.SepProp}
    {P_reg : BitVec 64 → X86Regs → Prop}
    {R_post : BitVec 64 → X86Regs → X86.SepProp}
    {ctDelta : BitVec 64 → X86Regs → List X86.Effect}
    [hns : ∀ pc' rb', X86.SepNoStop (R_post pc' rb')]
    {P : X86.State → AtomSep.GroundHeap → Prop}
    (hfrozen : ∀ a, frozenDom a = true →
      (s0.mem.perm a = some Perm.rx ∨ s0.mem.perm a = some Perm.ro) ∧ s0.mem.isLazyFree a = false)
    (hctx : ∀ (s : X86.State), s0.mem.KeepsFrozen s.mem →
      X86.Entails (X86.memPool s.mem frozenDom) (X86.bupd ctx))
    (hpre_split : ∀ s h_own, P s h_own →
      ∃ h_use, h_use.Disjoint h_rest ∧ h_own = h_use.union h_rest ∧
        X86.GroundHoldsExact h_use (P_pre s))
    (hreaches : ∀ s h_own, P s h_own →
      X86.ReachesEff X86.Program.pureMem (fun _ _ => False) pc
        (X86.sepConj ctx
          (X86.sepConj (X86.regsOwn (X86Regs.ofState s))
            (X86.sepConj (P_pre s)
              (X86.sepConj X86.ctUnboundedCtx (X86.ctTraceOwn [])))))
        (fun pc' =>
          X86.sepExists fun rb' =>
            X86.sepConj (X86.pure (P_reg pc' rb'))
              (X86.sepConj (X86.regsOwn rb')
                (X86.sepConj (R_post pc' rb') (X86.ctTraceOwn (ctDelta pc' rb'))))))
    (hnoSvc : ∀ pc' rb', P_reg pc' rb' →
      ∀ e ∈ ctDelta pc' rb', match e with | .svcObs _ _ => False | .syscall _ => False | _ => True) :
    AllocCtExec oracle s0 h_fr pc vm ct P
      (fun pc' vm' ct' sf h_post =>
        vm' = vm ∧
        P_reg pc' (X86Regs.ofState sf) ∧
        ct' = ct ++ ctDelta pc' (X86Regs.ofState sf) ∧
        ∃ h_out, h_out.Disjoint h_rest ∧ h_post = h_out.union h_rest ∧
          X86.GroundHoldsAt sf h_out (R_post pc' (X86Regs.ofState sf))) :=
  of_reachesEff_prog (prog := X86.Program.pureMem) (fun _ => rfl) oracle
    hfrozen hctx hpre_split hreaches hnoSvc

/-- Lift any non-`SYSCALL` `X86.ReachesEff Program.noSyscalls` block directly into `AllocCtExec`. -/
theorem of_reachesEff_noSyscalls (oracle : SpecsX86.AllocOracle)
    {s0 : X86.State} {h_fr h_rest : AtomSep.GroundHeap}
    {pc : BitVec 64} {vm : AllocVmPub} {ct : List X86.Effect}
    {frozenDom : BitVec 64 → Bool} {ctx : X86.SepProp}
    {P_pre : X86.State → X86.SepProp}
    {P_reg : BitVec 64 → X86Regs → Prop}
    {R_post : BitVec 64 → X86Regs → X86.SepProp}
    {ctDelta : BitVec 64 → X86Regs → List X86.Effect}
    [hns : ∀ pc' rb', X86.SepNoStop (R_post pc' rb')]
    {P : X86.State → AtomSep.GroundHeap → Prop}
    (hfrozen : ∀ a, frozenDom a = true →
      (s0.mem.perm a = some Perm.rx ∨ s0.mem.perm a = some Perm.ro) ∧ s0.mem.isLazyFree a = false)
    (hctx : ∀ (s : X86.State), s0.mem.KeepsFrozen s.mem →
      X86.Entails (X86.memPool s.mem frozenDom) (X86.bupd ctx))
    (hpre_split : ∀ s h_own, P s h_own →
      ∃ h_use, h_use.Disjoint h_rest ∧ h_own = h_use.union h_rest ∧
        X86.GroundHoldsExact h_use (P_pre s))
    (hreaches : ∀ s h_own, P s h_own →
      X86.ReachesEff X86.Program.noSyscalls (fun _ _ => False) pc
        (X86.sepConj ctx
          (X86.sepConj (X86.regsOwn (X86Regs.ofState s))
            (X86.sepConj (P_pre s)
              (X86.sepConj X86.ctUnboundedCtx (X86.ctTraceOwn [])))))
        (fun pc' =>
          X86.sepExists fun rb' =>
            X86.sepConj (X86.pure (P_reg pc' rb'))
              (X86.sepConj (X86.regsOwn rb')
                (X86.sepConj (R_post pc' rb') (X86.ctTraceOwn (ctDelta pc' rb'))))))
    (hnoSvc : ∀ pc' rb', P_reg pc' rb' →
      ∀ e ∈ ctDelta pc' rb', match e with | .svcObs _ _ => False | .syscall _ => False | _ => True) :
    AllocCtExec oracle s0 h_fr pc vm ct P
      (fun pc' vm' ct' sf h_post =>
        vm' = vm ∧
        P_reg pc' (X86Regs.ofState sf) ∧
        ct' = ct ++ ctDelta pc' (X86Regs.ofState sf) ∧
        ∃ h_out, h_out.Disjoint h_rest ∧ h_post = h_out.union h_rest ∧
          X86.GroundHoldsAt sf h_out (R_post pc' (X86Regs.ofState sf))) :=
  of_reachesEff_prog (prog := X86.Program.noSyscalls) (fun _ => rfl) oracle
    hfrozen hctx hpre_split hreaches hnoSvc

/-- Lift a direct history-indexed separation-logic `X86.ReachesEffHistInv` derivation into
    `AllocCtExec` under `SpecsX86.EnvModel.linuxAlloc`. -/
theorem of_reachesEffHistInv {oracle : SpecsX86.AllocOracle}
    {s0 : X86.State} {h_fr : AtomSep.GroundHeap}
    {pc : BitVec 64} {vm : AllocVmPub} {ct : List X86.Effect}
    {Pstate : X86.State → Prop} {Pstate' : BitVec 64 → X86.State → Prop}
    {frozenDom : BitVec 64 → Bool} {ctx : X86.SepProp}
    {P_pre : X86.State → X86.SepProp}
    {P_reg : BitVec 64 → X86Regs → Prop}
    {R_post : BitVec 64 → X86Regs → X86.SepProp}
    {vmPost : BitVec 64 → AllocVmPub}
    {ctDelta : BitVec 64 → X86Regs → List X86.Effect}
    [hns : ∀ pc' rb', X86.SepNoStop (R_post pc' rb')]
    {P : X86.State → AtomSep.GroundHeap → Prop}
    (hfrozen : ∀ a, frozenDom a = true →
      (s0.mem.perm a = some Perm.rx ∨ s0.mem.perm a = some Perm.ro) ∧ s0.mem.isLazyFree a = false)
    (hctx : ∀ (s : X86.State), s0.mem.KeepsFrozen s.mem →
      X86.Entails (X86.memPool s.mem frozenDom) (X86.bupd ctx))
    (hpre_inv : ∀ s h_own, P s h_own →
      Pstate s ∧ X86.GroundHoldsAt s h_own (P_pre s))
    (hpost_inv : ∀ pc' sf, Pstate' pc' sf →
      AllocVmPub.ofState sf = vmPost pc' ∧
      s0.mem.KeepsFrozen sf.mem ∧
      SpecsX86.UserVaMapped sf.mem ∧
      ((sf.os.sigPending &&& ~~~sf.os.sigMask) = 0#64 ∧
       (sf.os.sigPending &&& ~~~AsmCore.SIGABRT_MASK) = 0#64 ∧
       sf.os.rlimits = {}) ∧
      sf.fsBase = s0.fsBase ∧
      sf.gsBase = s0.gsBase)
    (hreaches : ∀ s h_own, P s h_own →
      X86.ReachesEffHistInv (SpecsX86.EnvModel.linuxAlloc.step (oracle.shift ct))
        (X86.stepEffects X86.Program.pureMem) (fun _ _ => False) Pstate Pstate' pc
        (X86.sepConj ctx
          (X86.sepConj (X86.regsOwn (X86Regs.ofState s))
            (X86.sepConj (P_pre s)
              (X86.sepConj X86.ctUnboundedCtx (X86.ctTraceOwn [])))))
        (fun pc' =>
          X86.sepExists fun rb' =>
            X86.sepConj (X86.pure (P_reg pc' rb'))
              (X86.sepConj (X86.regsOwn rb')
                (X86.sepConj (R_post pc' rb') (X86.ctTraceOwn (ctDelta pc' rb')))))) :
    AllocCtExec oracle s0 h_fr pc vm ct P
      (fun pc' vm' ct' sf h_post =>
        vm' = vmPost pc' ∧
        P_reg pc' (X86Regs.ofState sf) ∧
        ct' = ct ++ ctDelta pc' (X86Regs.ofState sf) ∧
        X86.GroundHoldsAt sf h_post (R_post pc' (X86Regs.ofState sf))) := by
  intro s tr h_own hinv hP
  obtain ⟨hpst0, hpre_at⟩ := hpre_inv s h_own hP
  have hfrozen_s : ∀ a, frozenDom a = true →
      (s.mem.perm a = some Perm.rx ∨ s.mem.perm a = some Perm.ro) ∧ s.mem.isLazyFree a = false := by
    intro a ha
    have ⟨hp0, hnlf0⟩ := hfrozen a ha
    have hfr0 : (s0.mem.perm a).frozen = true := by rcases hp0 with h | h <;> rw [h] <;> decide
    have hcells := keepsFrozen_iff_cells.mp hinv.keepsFrozen a hfr0
    exact ⟨by simp only [Mem.perm, hcells]; exact hp0,
      by simp only [AsmCore.Mem.isLazyFree, hcells]; exact hnlf0⟩
  have hraw := X86.ReachesEffHistInv.ground_adequacy_reaches
    (stepRel := SpecsX86.EnvModel.linuxAlloc.step (oracle.shift ct))
    (stepEffects := X86.stepEffects X86.Program.pureMem)
    (SRT := SpecsX86.ModelStepReaches .classicCt SpecsX86.EnvModel.linuxAlloc (oracle.shift ct))
    (hHere := SpecsX86.ModelStepReaches.here)
    (hStep := SpecsX86.ModelStepReaches.step)
    (Pstate := Pstate) (Pstate' := Pstate')
    (s0 := s) (entryPc := pc) (h_pre := h_own) (h_frame := h_fr)
    (frozenDom := frozenDom) (ctx := ctx) (P_pre := P_pre s) (P_reg := P_reg) (R_post := R_post)
    (ctPost := ctDelta)
    hinv.running hinv.rip_eq hpst0 hinv.userVa hinv.sigInv
    hinv.disjoint_fr hinv.matches_mem hfrozen_s (hctx s hinv.keepsFrozen) hpre_at
    (hreaches s h_own hP)
  rw [← oracle.shift_eq_of_ctTrace? hinv.ct_eq] at hraw
  have hp := hraw.prepend_linuxAlloc
  rw [List.append_nil] at hp
  refine hp.mono fun sf trOut ⟨tr2, htr, h_post, hsf_run, hPst', hPreg, hd_post, hm_post,
      hRPost, hct_tr2⟩ => ?_
  obtain ⟨hvm', hkf', hva', hsig', hfs', hgs'⟩ := hpost_inv sf.rip sf hPst'
  exact ⟨sf.rip, vmPost sf.rip, ct ++ ctDelta sf.rip (X86Regs.ofState sf), h_post,
    { running := hsf_run
      rip_eq := rfl
      vm_eq := hvm'
      ct_eq := htr ▸ ctTrace?_append_some hinv.ct_eq hct_tr2
      keepsFrozen := hkf'
      userVa := hva'
      sigInv := hsig'
      fsBase_eq := hfs'
      gsBase_eq := hgs'
      disjoint_fr := hd_post
      matches_mem := hm_post },
    rfl, hPreg, rfl, hRPost⟩

/-! ### Oracle-Coupled Linux x86-64 `SYSCALL` Step Rules in `AllocCtExec` -/

/-- Single-step oracle-coupled non-fixed anonymous `SYS_mmap` (`9`, `PROT_READ | PROT_WRITE`) in
    `AllocCtExec`, havocing `rcx`/`r11` via `X86.Reaches.afterSyscallRegs`. -/
theorem step_mmap_anon_rw {oracle : SpecsX86.AllocOracle} (horacle : oracle.Valid)
    {s0 : X86.State} {h_fr : AtomSep.GroundHeap}
    {pc : BitVec 64} {vm : AllocVmPub} {ct : List X86.Effect}
    {rb : X86Regs} {h_prev : AtomSep.GroundHeap}
    (hcode : SpecsX86.CodeBytesLoaded pc X86.Reaches.syscallBytes s0.mem)
    (hnr : rb.readReg64 .rax = __NR_mmap)
    (hprot : rb.readReg64 .rdx = MMAP_PROT_RW)
    (hoff0 : rb.readReg64 .r9 = 0#64)
    (hready : MmapAnonReady vm (rb.readReg64 .rsi) MMAP_PROT_RW (rb.readReg64 .r10)) :
    let size := AsmCore.pageAlignUp (rb.readReg64 .rsi).toNat
    let base := allocMmapBase oracle vm ct (rb.readReg64 .rdi) (rb.readReg64 .rsi) MMAP_PROT_RW
      (rb.readReg64 .r10)
    let ctD : List X86.Effect :=
      [.pc pc, .svcObs __NR_mmap [rb.readReg64 .rdi, rb.readReg64 .rsi, MMAP_PROT_RW,
        rb.readReg64 .r10, 0#64, 0#64, base]]
    AllocCtExec oracle s0 h_fr pc vm ct
      (fun s h_own => X86Regs.ofState s = rb ∧ h_own = h_prev)
      (fun pc' vm' ct' sf h_post =>
        pc' = pc + 2#64 ∧
        vm' = vm.afterMmapAnon base size MMAP_PROT_RW ∧
        ct' = ct ++ ctD ∧
        X86.ValidMmapAddr vm.toMem base size ∧
        (∃ rcx' r11', X86Regs.ofState sf = X86.Reaches.afterSyscallRegs rb rcx' r11' base) ∧
        (rwGroundHeap base (List.replicate size 0#8)).Disjoint h_prev ∧
        h_post = (rwGroundHeap base (List.replicate size 0#8)).union h_prev) := by
  intro size base ctD s tr h_own hinv ⟨hrb, hown_eq⟩
  rcases hown_eq.symm with rfl
  have hfetch_s : X86.Program.pureMem.fetchMem s.mem s.rip = some (.syscall, 2) := by
    rw [hinv.rip_eq]
    exact fetchMem_syscall_of_codeBytesLoaded (codeBytesLoaded_of_keepsFrozen hinv.keepsFrozen hcode)
  have hrdi : s.readReg64 .rdi = rb.readReg64 .rdi := by rw [← hrb]; rfl
  have hrsi : s.readReg64 .rsi = rb.readReg64 .rsi := by rw [← hrb]; rfl
  have hrdx : s.readReg64 .rdx = MMAP_PROT_RW := by rw [← hprot, ← hrb]; rfl
  have hr10 : s.readReg64 .r10 = rb.readReg64 .r10 := by rw [← hrb]; rfl
  have hr9  : s.readReg64 .r9 = 0#64 := by rw [← hoff0, ← hrb]; rfl
  have hrax : s.readReg64 .rax = __NR_mmap := by rw [← hnr, ← hrb]; rfl
  have hspec := allocOracle_mmap_anon_spec horacle hinv.running hfetch_s hinv.ct_eq hinv.vm_eq
    hrax hr9 (by rw [hrsi, hrdx, hr10]; exact hready)
  simp only [hrdi, hrsi, hrdx, hr10] at hspec
  obtain ⟨_, hbase_valid, hprog, hnext⟩ := hspec
  have hbase_s : X86.ValidMmapAddr s.mem base size :=
    (validMmapAddr_toMem_iff hinv.vm_eq).mp hbase_valid
  have hsize_pos : 0 < size := hbase_valid.1
  have has_s : s.os.rlimitAsExceeded size = false := by
    rw [AllocVmPub.rlimitAsExceeded_of_state hinv.vm_eq]; exact hready.2.2.2.1
  have hdata_s : s.os.rlimitDataExceeded size = false := by
    rw [AllocVmPub.rlimitDataExceeded_of_state hinv.vm_eq]; exact (hready.2.2.2.2.1 rfl).1
  have hphys_s : size ≤ s.os.physMemAvail := by
    have hpe : s.os.physMemAvail = vm.physMemAvail := congrArg AllocVmPub.physMemAvail hinv.vm_eq
    rw [hpe]; exact (hready.2.2.2.2.1 rfl).2
  refine .step hinv.running hprog fun s' hs' => ?_
  obtain ⟨hm_r, ho_r, hrun', hrip', hregs', hfs', hgs', hvm', hkf', heff'⟩ := hnext s' hs'
  have hm_eq : s'.mem = s.mem.mapZero base size := by
    rw [hm_r, execMmapAt_rw_eq hsize_pos has_s hdata_s hphys_s]; rfl
  have hsig' :
      (s'.os.sigPending &&& ~~~s'.os.sigMask) = 0#64 ∧
      (s'.os.sigPending &&& ~~~AsmCore.SIGABRT_MASK) = 0#64 ∧
      s'.os.rlimits = {} := by
    have ho_eq : s'.os =
        (((s.os.setPhysMemAvail (s.os.physMemAvail - size)).setVmAccounting
          (s.os.totalVm + size) (s.os.dataVm + size)).clearStackRange base size) := by
      rw [ho_r, execMmapAt_rw_eq hsize_pos has_s hdata_s hphys_s]; rfl
    rw [ho_eq]; exact hinv.sigInv
  have hva' : SpecsX86.UserVaMapped s'.mem := by
    rw [hm_eq]; exact mapZero_userVaMapped hinv.userVa hbase_s.2.2.2.2.1
  have hcm : s.mem.canMap base size = true := hbase_s.2.2.2.2.2
  have hd_new_all : (rwGroundHeap base (List.replicate size 0#8)).Disjoint (h_prev.union h_fr) :=
    rwGroundHeap_disjoint_of_canMap hinv.matches_mem (by rw [List.length_replicate]; exact hcm)
  have hd_new_own : (rwGroundHeap base (List.replicate size 0#8)).Disjoint h_prev :=
    gh_disjoint_of_right_union_left hd_new_all
  have hd_new_fr : (rwGroundHeap base (List.replicate size 0#8)).Disjoint h_fr :=
    gh_disjoint_of_right_union_right hinv.disjoint_fr hd_new_all
  have hd_post_fr : ((rwGroundHeap base (List.replicate size 0#8)).union h_prev).Disjoint h_fr :=
    gh_union_disjoint_left hd_new_fr hinv.disjoint_fr
  have hm_post : (((rwGroundHeap base (List.replicate size 0#8)).union h_prev).union h_fr).Matches s'.mem := by
    rw [groundHeap_union_assoc, hm_eq]
    exact rwGroundHeap_union_matches_mapZero hinv.matches_mem hcm
  have hct_step : AsmCore.ctTrace? (X86.stepEffects X86.Program.pureMem s s') = some ctD := by
    rw [heff', hinv.rip_eq]; rfl
  refine .here ⟨pc + 2#64, vm.afterMmapAnon base size MMAP_PROT_RW, ct ++ ctD,
    (rwGroundHeap base (List.replicate size 0#8)).union h_prev,
    { running := hrun'
      rip_eq := hrip'.trans (congrArg (· + 2#64) hinv.rip_eq)
      vm_eq := hvm'
      ct_eq := ctTrace?_append_some hinv.ct_eq hct_step
      keepsFrozen := keepsFrozen_trans hinv.keepsFrozen hkf'
      userVa := hva'
      sigInv := hsig'
      fsBase_eq := hfs'.trans hinv.fsBase_eq
      gsBase_eq := hgs'.trans hinv.gsBase_eq
      disjoint_fr := hd_post_fr
      matches_mem := hm_post },
    rfl, rfl, rfl, hbase_valid, by simpa [hrb] using hregs', hd_new_own, rfl⟩

/-- Single-step oracle-coupled non-fixed anonymous `SYS_mmap` (`9`, `PROT_NONE`) in `AllocCtExec`. -/
theorem step_mmap_anon_protNone {oracle : SpecsX86.AllocOracle} (horacle : oracle.Valid)
    {s0 : X86.State} {h_fr : AtomSep.GroundHeap}
    {pc : BitVec 64} {vm : AllocVmPub} {ct : List X86.Effect}
    {rb : X86Regs} {h_prev : AtomSep.GroundHeap}
    (hcode : SpecsX86.CodeBytesLoaded pc X86.Reaches.syscallBytes s0.mem)
    (hnr : rb.readReg64 .rax = __NR_mmap)
    (hprot : rb.readReg64 .rdx = MMAP_PROT_NONE)
    (hoff0 : rb.readReg64 .r9 = 0#64)
    (hready : MmapAnonReady vm (rb.readReg64 .rsi) MMAP_PROT_NONE (rb.readReg64 .r10)) :
    let size := AsmCore.pageAlignUp (rb.readReg64 .rsi).toNat
    let base := allocMmapBase oracle vm ct (rb.readReg64 .rdi) (rb.readReg64 .rsi) MMAP_PROT_NONE
      (rb.readReg64 .r10)
    let ctD : List X86.Effect :=
      [.pc pc, .svcObs __NR_mmap [rb.readReg64 .rdi, rb.readReg64 .rsi, MMAP_PROT_NONE,
        rb.readReg64 .r10, 0#64, 0#64, base]]
    AllocCtExec oracle s0 h_fr pc vm ct
      (fun s h_own => X86Regs.ofState s = rb ∧ h_own = h_prev)
      (fun pc' vm' ct' sf h_post =>
        pc' = pc + 2#64 ∧
        vm' = vm.afterMmapAnon base size MMAP_PROT_NONE ∧
        ct' = ct ++ ctD ∧
        X86.ValidMmapAddr vm.toMem base size ∧
        (∃ rcx' r11', X86Regs.ofState sf = X86.Reaches.afterSyscallRegs rb rcx' r11' base) ∧
        (protNoneGroundHeap base size).Disjoint h_prev ∧
        h_post = (protNoneGroundHeap base size).union h_prev) := by
  intro size base ctD s tr h_own hinv ⟨hrb, hown_eq⟩
  rcases hown_eq.symm with rfl
  have hfetch_s : X86.Program.pureMem.fetchMem s.mem s.rip = some (.syscall, 2) := by
    rw [hinv.rip_eq]
    exact fetchMem_syscall_of_codeBytesLoaded (codeBytesLoaded_of_keepsFrozen hinv.keepsFrozen hcode)
  have hrdi : s.readReg64 .rdi = rb.readReg64 .rdi := by rw [← hrb]; rfl
  have hrsi : s.readReg64 .rsi = rb.readReg64 .rsi := by rw [← hrb]; rfl
  have hrdx : s.readReg64 .rdx = MMAP_PROT_NONE := by rw [← hprot, ← hrb]; rfl
  have hr10 : s.readReg64 .r10 = rb.readReg64 .r10 := by rw [← hrb]; rfl
  have hr9  : s.readReg64 .r9 = 0#64 := by rw [← hoff0, ← hrb]; rfl
  have hrax : s.readReg64 .rax = __NR_mmap := by rw [← hnr, ← hrb]; rfl
  have hspec := allocOracle_mmap_anon_spec horacle hinv.running hfetch_s hinv.ct_eq hinv.vm_eq
    hrax hr9 (by rw [hrsi, hrdx, hr10]; exact hready)
  simp only [hrdi, hrsi, hrdx, hr10] at hspec
  obtain ⟨_, hbase_valid, hprog, hnext⟩ := hspec
  have hbase_s : X86.ValidMmapAddr s.mem base size :=
    (validMmapAddr_toMem_iff hinv.vm_eq).mp hbase_valid
  have hsize_pos : 0 < size := hbase_valid.1
  have has_s : s.os.rlimitAsExceeded size = false := by
    rw [AllocVmPub.rlimitAsExceeded_of_state hinv.vm_eq]; exact hready.2.2.2.1
  refine .step hinv.running hprog fun s' hs' => ?_
  obtain ⟨hm_r, ho_r, hrun', hrip', hregs', hfs', hgs', hvm', hkf', heff'⟩ := hnext s' hs'
  have hm_eq : s'.mem = (s.mem.mapZero base size).setPermNonFrozen base size Perm.protNone := by
    rw [hm_r, execMmapAt_protNone_eq hsize_pos has_s]; rfl
  have hsig' :
      (s'.os.sigPending &&& ~~~s'.os.sigMask) = 0#64 ∧
      (s'.os.sigPending &&& ~~~AsmCore.SIGABRT_MASK) = 0#64 ∧
      s'.os.rlimits = {} := by
    have ho_eq : s'.os =
        ((s.os.setVmAccounting (s.os.totalVm + size) s.os.dataVm).clearStackRange base size) := by
      rw [ho_r, execMmapAt_protNone_eq hsize_pos has_s]; rfl
    rw [ho_eq]; exact hinv.sigInv
  have hva' : SpecsX86.UserVaMapped s'.mem := by
    rw [hm_eq]; exact setPermNonFrozen_userVaMapped (mapZero_userVaMapped hinv.userVa hbase_s.2.2.2.2.1)
  have hcm : s.mem.canMap base size = true := hbase_s.2.2.2.2.2
  have hd_new_all : (protNoneGroundHeap base size).Disjoint (h_prev.union h_fr) :=
    protNoneGroundHeap_disjoint_of_canMap hinv.matches_mem hcm
  have hd_new_own : (protNoneGroundHeap base size).Disjoint h_prev :=
    gh_disjoint_of_right_union_left hd_new_all
  have hd_new_fr : (protNoneGroundHeap base size).Disjoint h_fr :=
    gh_disjoint_of_right_union_right hinv.disjoint_fr hd_new_all
  have hd_post_fr : ((protNoneGroundHeap base size).union h_prev).Disjoint h_fr :=
    gh_union_disjoint_left hd_new_fr hinv.disjoint_fr
  have hm_post : (((protNoneGroundHeap base size).union h_prev).union h_fr).Matches s'.mem := by
    rw [groundHeap_union_assoc, hm_eq]
    exact protNoneGroundHeap_union_matches_mapProtNone hinv.matches_mem hcm
  have hct_step : AsmCore.ctTrace? (X86.stepEffects X86.Program.pureMem s s') = some ctD := by
    rw [heff', hinv.rip_eq]; rfl
  refine .here ⟨pc + 2#64, vm.afterMmapAnon base size MMAP_PROT_NONE, ct ++ ctD,
    (protNoneGroundHeap base size).union h_prev,
    { running := hrun'
      rip_eq := hrip'.trans (congrArg (· + 2#64) hinv.rip_eq)
      vm_eq := hvm'
      ct_eq := ctTrace?_append_some hinv.ct_eq hct_step
      keepsFrozen := keepsFrozen_trans hinv.keepsFrozen hkf'
      userVa := hva'
      sigInv := hsig'
      fsBase_eq := hfs'.trans hinv.fsBase_eq
      gsBase_eq := hgs'.trans hinv.gsBase_eq
      disjoint_fr := hd_post_fr
      matches_mem := hm_post },
    rfl, rfl, rfl, hbase_valid, by simpa [hrb] using hregs', hd_new_own, rfl⟩

/-- Single-step oracle-coupled moving `SYS_mremap` (`25`, `MREMAP_MAYMOVE`) in `AllocCtExec`,
    handling both move/resize success and `-ENOMEM`/`EFAULT_RET` refusals, and havocing `rcx`/`r11`. -/
theorem step_mremap_maymove {oracle : SpecsX86.AllocOracle} (horacle : oracle.Valid)
    {s0 : X86.State} {h_fr : AtomSep.GroundHeap}
    {pc : BitVec 64} {vm : AllocVmPub} {ct : List X86.Effect}
    {rb : X86Regs} {oldBs : List (BitVec 8)} {h_rest : AtomSep.GroundHeap}
    (hcode : SpecsX86.CodeBytesLoaded pc X86.Reaches.syscallBytes s0.mem)
    (hnr : rb.readReg64 .rax = __NR_mremap)
    (hflags : rb.readReg64 .r10 = MREMAP_MAYMOVE)
    (hlen_old : oldBs.length = AsmCore.pageAlignUp (rb.readReg64 .rsi).toNat)
    (hready : MremapMaymoveReady vm (rb.readReg64 .rdi) (rb.readReg64 .rsi) (rb.readReg64 .rdx)) :
    let oldAligned := AsmCore.pageAlignUp (rb.readReg64 .rsi).toNat
    let newAligned := AsmCore.pageAlignUp (rb.readReg64 .rdx).toNat
    let ret := allocMremapRet oracle vm ct (rb.readReg64 .rdi) (rb.readReg64 .rsi) (rb.readReg64 .rdx)
    let newBs := oldBs.take newAligned ++ List.replicate (newAligned - oldAligned) 0#8
    let ctD : List X86.Effect :=
      [.pc pc, .svcObs __NR_mremap [rb.readReg64 .rdi, rb.readReg64 .rsi, rb.readReg64 .rdx,
        MREMAP_MAYMOVE, 0#64, ret]]
    AllocCtExec oracle s0 h_fr pc vm ct
      (fun s h_own =>
        X86Regs.ofState s = rb ∧
        (rwGroundHeap (rb.readReg64 .rdi) oldBs).Disjoint h_rest ∧
        h_own = (rwGroundHeap (rb.readReg64 .rdi) oldBs).union h_rest)
      (fun pc' vm' ct' sf h_post =>
        pc' = pc + 2#64 ∧
        ct' = ct ++ ctD ∧
        (∃ rcx' r11', X86Regs.ofState sf = X86.Reaches.afterSyscallRegs rb rcx' r11' ret) ∧
        ((X86.ValidMmapAddr (vm.toMem.unmapNonFrozen (rb.readReg64 .rdi) oldAligned) ret newAligned ∧
          vm' = vm.afterMremapMove (rb.readReg64 .rdi) oldAligned ret newAligned ∧
          (rwGroundHeap ret newBs).Disjoint h_rest ∧
          h_post = (rwGroundHeap ret newBs).union h_rest) ∨
         ((ret = -ENOMEM ∨ ret = EFAULT_RET) ∧
          vm' = vm ∧
          h_post = (rwGroundHeap (rb.readReg64 .rdi) oldBs).union h_rest))) := by
  intro oldAligned newAligned ret newBs ctD s tr h_own hinv ⟨hrb, hd_old_rest, hown_eq⟩
  subst hown_eq
  have hfetch_s : X86.Program.pureMem.fetchMem s.mem s.rip = some (.syscall, 2) := by
    rw [hinv.rip_eq]
    exact fetchMem_syscall_of_codeBytesLoaded (codeBytesLoaded_of_keepsFrozen hinv.keepsFrozen hcode)
  have hrdi : s.readReg64 .rdi = rb.readReg64 .rdi := by rw [← hrb]; rfl
  have hrsi : s.readReg64 .rsi = rb.readReg64 .rsi := by rw [← hrb]; rfl
  have hrdx : s.readReg64 .rdx = rb.readReg64 .rdx := by rw [← hrb]; rfl
  have hr10 : s.readReg64 .r10 = MREMAP_MAYMOVE := by rw [← hflags, ← hrb]; rfl
  have hrax : s.readReg64 .rax = __NR_mremap := by rw [← hnr, ← hrb]; rfl
  have hspec := allocOracle_mremap_maymove_spec horacle hinv.running hfetch_s hinv.ct_eq hinv.vm_eq
    hrax hr10 (by rw [hrdi, hrsi, hrdx]; exact hready)
  simp only [hrdi, hrsi, hrdx] at hspec
  obtain ⟨_, hret_cases, hprog, hnext⟩ := hspec
  refine .step hinv.running hprog fun s' hs' => ?_
  obtain ⟨hrun', hrip', hregs', hfs', hgs', hkf', heff', hmove, hrefuse⟩ := hnext s' hs'
  have hct_step : AsmCore.ctTrace? (X86.stepEffects X86.Program.pureMem s s') = some ctD := by
    rw [heff', hinv.rip_eq]; rfl
  rcases hret_cases with hvalid_vm | herr
  · obtain ⟨hm', hvm', hsm, hsp, hrl⟩ := hmove hvalid_vm
    have hvalid_s : X86.ValidMmapAddr (s.mem.unmapNonFrozen (rb.readReg64 .rdi) oldBs.length)
        ret newAligned := by
      rw [hlen_old]; exact (validMmapAddr_unmap_toMem_iff hinv.vm_eq).mp hvalid_vm
    have hd_old_all : (rwGroundHeap (rb.readReg64 .rdi) oldBs).Disjoint (h_rest.union h_fr) :=
      AtomSep.GroundHeap.disjoint_symm
        (gh_union_disjoint_left (AtomSep.GroundHeap.disjoint_symm hd_old_rest)
          (AtomSep.GroundHeap.disjoint_symm (groundHeap_disjoint_union_right_fst hinv.disjoint_fr)))
    have hm_all : ((rwGroundHeap (rb.readReg64 .rdi) oldBs).union (h_rest.union h_fr)).Matches s.mem := by
      rw [← groundHeap_union_assoc]; exact hinv.matches_mem
    have ⟨hd_new_all, hm_new_all⟩ := rwGroundHeap_remapRw_matches hd_old_all hm_all hvalid_s
    have hnewBs_eq : oldBs.take newAligned ++ List.replicate (newAligned - oldBs.length) 0#8 = newBs := by
      dsimp only [newBs]; rw [hlen_old]
    rw [hnewBs_eq] at hd_new_all hm_new_all
    have hd_rest_fr : h_rest.Disjoint h_fr :=
      groundHeap_disjoint_union_right_snd hd_old_rest hinv.disjoint_fr
    have hd_new_rest : (rwGroundHeap ret newBs).Disjoint h_rest :=
      gh_disjoint_of_right_union_left hd_new_all
    have hd_new_fr : (rwGroundHeap ret newBs).Disjoint h_fr :=
      gh_disjoint_of_right_union_right hd_rest_fr hd_new_all
    have hd_post_fr : ((rwGroundHeap ret newBs).union h_rest).Disjoint h_fr :=
      gh_union_disjoint_left hd_new_fr hd_rest_fr
    have hm_post : (((rwGroundHeap ret newBs).union h_rest).union h_fr).Matches s'.mem := by
      rw [groundHeap_union_assoc, hm', ← hlen_old]; exact hm_new_all
    have hva' : SpecsX86.UserVaMapped s'.mem := by
      rw [hm']; exact remapRw_userVaMapped hinv.userVa hvalid_s.2.2.2.2.1
    have hsig' :
        (s'.os.sigPending &&& ~~~s'.os.sigMask) = 0#64 ∧
        (s'.os.sigPending &&& ~~~AsmCore.SIGABRT_MASK) = 0#64 ∧
        s'.os.rlimits = {} := by
      rw [hsp, hsm, hrl]; exact hinv.sigInv
    refine .here ⟨pc + 2#64, vm.afterMremapMove (rb.readReg64 .rdi) oldAligned ret newAligned,
      ct ++ ctD, (rwGroundHeap ret newBs).union h_rest,
      { running := hrun'
        rip_eq := hrip'.trans (congrArg (· + 2#64) hinv.rip_eq)
        vm_eq := hvm'
        ct_eq := ctTrace?_append_some hinv.ct_eq hct_step
        keepsFrozen := keepsFrozen_trans hinv.keepsFrozen hkf'
        userVa := hva'
        sigInv := hsig'
        fsBase_eq := hfs'.trans hinv.fsBase_eq
        gsBase_eq := hgs'.trans hinv.gsBase_eq
        disjoint_fr := hd_post_fr
        matches_mem := hm_post },
      rfl, rfl, by simpa [hrb] using hregs', Or.inl ⟨hvalid_vm, rfl, hd_new_rest, rfl⟩⟩
  · obtain ⟨hm', ho', hvm'⟩ := hrefuse herr
    have hsig' :
        (s'.os.sigPending &&& ~~~s'.os.sigMask) = 0#64 ∧
        (s'.os.sigPending &&& ~~~AsmCore.SIGABRT_MASK) = 0#64 ∧
        s'.os.rlimits = {} := by
      rw [ho']; exact hinv.sigInv
    refine .here ⟨pc + 2#64, vm, ct ++ ctD, (rwGroundHeap (rb.readReg64 .rdi) oldBs).union h_rest,
      { running := hrun'
        rip_eq := hrip'.trans (congrArg (· + 2#64) hinv.rip_eq)
        vm_eq := hvm'
        ct_eq := ctTrace?_append_some hinv.ct_eq hct_step
        keepsFrozen := keepsFrozen_trans hinv.keepsFrozen hkf'
        userVa := hm' ▸ hinv.userVa
        sigInv := hsig'
        fsBase_eq := hfs'.trans hinv.fsBase_eq
        gsBase_eq := hgs'.trans hinv.gsBase_eq
        disjoint_fr := hinv.disjoint_fr
        matches_mem := hm' ▸ hinv.matches_mem },
      rfl, rfl, by simpa [hrb] using hregs', Or.inr ⟨herr, rfl, rfl⟩⟩

/-- Single-step `SYS_munmap` (`11`) in `AllocCtExec`, havocing `rcx`/`r11`. -/
theorem step_munmap (oracle : SpecsX86.AllocOracle)
    {s0 : X86.State} {h_fr : AtomSep.GroundHeap}
    {pc : BitVec 64} {vm : AllocVmPub} {ct : List X86.Effect}
    {rb : X86Regs} {h_free h_rest : AtomSep.GroundHeap}
    (hcode : SpecsX86.CodeBytesLoaded pc X86.Reaches.syscallBytes s0.mem)
    (hnr : rb.readReg64 .rax = __NR_munmap)
    (hpg : (rb.readReg64 .rdi).toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < (rb.readReg64 .rsi).toNat)
    (hlim : (rb.readReg64 .rdi).toNat + AsmCore.pageAlignUp (rb.readReg64 .rsi).toNat ≤
      X86_USER_VA_LIMIT.toNat)
    (hnf : vm.toMem.allPerm (fun p => !p.frozen) (rb.readReg64 .rdi)
      (AsmCore.pageAlignUp (rb.readReg64 .rsi).toNat) = true)
    (hcover : ∀ a, (a - rb.readReg64 .rdi).toNat < AsmCore.pageAlignUp (rb.readReg64 .rsi).toNat →
      h_free.phys a ≠ none ∧ ∀ b, h_free.phys a ≠ some (.ro b)) :
    let size := AsmCore.pageAlignUp (rb.readReg64 .rsi).toNat
    let ctD : List X86.Effect := [.pc pc, .svcObs __NR_munmap [rb.readReg64 .rdi, rb.readReg64 .rsi, 0#64]]
    AllocCtExec oracle s0 h_fr pc vm ct
      (fun s h_own =>
        X86Regs.ofState s = rb ∧ h_free.Disjoint h_rest ∧ h_own = h_free.union h_rest)
      (fun pc' vm' ct' sf h_post =>
        pc' = pc + 2#64 ∧
        vm' = vm.afterMunmap (rb.readReg64 .rdi) size ∧
        ct' = ct ++ ctD ∧
        (∃ rcx' r11', X86Regs.ofState sf = X86.Reaches.afterSyscallRegs rb rcx' r11' 0#64) ∧
        h_post = h_rest) := by
  intro size ctD s tr h_own hinv ⟨hrb, hd_fr_r, hown_eq⟩
  subst hown_eq
  have hfetch_s : X86.Program.pureMem.fetchMem s.mem s.rip = some (.syscall, 2) := by
    rw [hinv.rip_eq]
    exact fetchMem_syscall_of_codeBytesLoaded (codeBytesLoaded_of_keepsFrozen hinv.keepsFrozen hcode)
  have hrdi : s.readReg64 .rdi = rb.readReg64 .rdi := by rw [← hrb]; rfl
  have hrsi : s.readReg64 .rsi = rb.readReg64 .rsi := by rw [← hrb]; rfl
  have hrax : s.readReg64 .rax = __NR_munmap := by rw [← hnr, ← hrb]; rfl
  have hspec := munmap_step_spec oracle (tr := tr) hinv.running hfetch_s hinv.vm_eq hrax
    (by rw [hrdi]; exact hpg) (by rw [hrsi]; exact hlen_pos)
    (by rw [hrdi, hrsi]; exact hlim) (by rw [hrdi, hrsi]; exact hnf)
  simp only [hrdi, hrsi] at hspec
  obtain ⟨hprog, hnext⟩ := hspec
  refine .step hinv.running hprog fun s' hs' => ?_
  obtain ⟨hrun', hrip', hregs', hfs', hgs', hm', hvm', hkf', hsm, hsp, hrl, heff'⟩ := hnext s' hs'
  have hd_free_all : h_free.Disjoint (h_rest.union h_fr) :=
    AtomSep.GroundHeap.disjoint_symm
      (gh_union_disjoint_left (AtomSep.GroundHeap.disjoint_symm hd_fr_r)
        (AtomSep.GroundHeap.disjoint_symm (groundHeap_disjoint_union_right_fst hinv.disjoint_fr)))
  have hm_all : (h_free.union (h_rest.union h_fr)).Matches s.mem := by
    rw [← groundHeap_union_assoc]; exact hinv.matches_mem
  have hm_post : (h_rest.union h_fr).Matches s'.mem := by
    rw [hm']; exact groundHeap_unmapNonFrozen_matches hd_free_all hm_all hcover
  have hva' : SpecsX86.UserVaMapped s'.mem := by rw [hm']; exact unmapNonFrozen_userVaMapped hinv.userVa
  have hsig' :
      (s'.os.sigPending &&& ~~~s'.os.sigMask) = 0#64 ∧
      (s'.os.sigPending &&& ~~~AsmCore.SIGABRT_MASK) = 0#64 ∧
      s'.os.rlimits = {} := by
    rw [hsp, hsm, hrl]; exact hinv.sigInv
  have hct_step : AsmCore.ctTrace? (X86.stepEffects X86.Program.pureMem s s') = some ctD := by
    rw [heff', hinv.rip_eq]; rfl
  refine .here ⟨pc + 2#64, vm.afterMunmap (rb.readReg64 .rdi) size, ct ++ ctD, h_rest,
    { running := hrun'
      rip_eq := hrip'.trans (congrArg (· + 2#64) hinv.rip_eq)
      vm_eq := hvm'
      ct_eq := ctTrace?_append_some hinv.ct_eq hct_step
      keepsFrozen := keepsFrozen_trans hinv.keepsFrozen hkf'
      userVa := hva'
      sigInv := hsig'
      fsBase_eq := hfs'.trans hinv.fsBase_eq
      gsBase_eq := hgs'.trans hinv.gsBase_eq
      disjoint_fr := groundHeap_disjoint_union_right_snd hd_fr_r hinv.disjoint_fr
      matches_mem := hm_post },
    rfl, rfl, rfl, by simpa [hrb] using hregs', rfl⟩

/-- Strictly demonic single-step `SYS_getrandom` (`318`) in `AllocCtExecRand`: never coupled to
    `oracle`, universally quantifying over every `randBytes` of length `(rb.readReg64 .rsi).toNat`
    and havocing `rcx`/`r11`. -/
theorem step_getrandom (oracle : SpecsX86.AllocOracle)
    {s0 : X86.State} {h_fr : AtomSep.GroundHeap}
    {pc : BitVec 64} {vm : AllocVmPub} {ct : List X86.Effect}
    {rb : X86Regs} {oldBs : List (BitVec 8)} {h_rest : AtomSep.GroundHeap}
    (hcode : SpecsX86.CodeBytesLoaded pc X86.Reaches.syscallBytes s0.mem)
    (hnr : rb.readReg64 .rax = __NR_getrandom)
    (hflags_mask : (rb.readReg64 .rdx).truncate 32 &&& ~~~GRND_KNOWN_MASK = 0#32)
    (hflags_excl :
      (rb.readReg64 .rdx).truncate 32 &&& (GRND_RANDOM ||| GRND_INSECURE) ≠
        (GRND_RANDOM ||| GRND_INSECURE))
    (hpos : 0 < (rb.readReg64 .rsi).toNat)
    (hmax : (rb.readReg64 .rsi).toNat ≤ MAX_RW_COUNT)
    (hlen : oldBs.length = (rb.readReg64 .rsi).toNat) :
    let ctD : List X86.Effect :=
      [.pc pc, .svcObs __NR_getrandom [rb.readReg64 .rdi, rb.readReg64 .rsi, rb.readReg64 .rdx],
       .memWrite (rb.readReg64 .rdi) (rb.readReg64 .rsi).toNat,
       .syscall (.getrandom (rb.readReg64 .rsi).toNat ((rb.readReg64 .rdx).truncate 32)
         (rb.readReg64 .rsi))]
    AllocCtExecRand oracle s0 h_fr pc vm ct
      (fun s h_own =>
        X86Regs.ofState s = rb ∧
        (rwGroundHeap (rb.readReg64 .rdi) oldBs).Disjoint h_rest ∧
        h_own = (rwGroundHeap (rb.readReg64 .rdi) oldBs).union h_rest)
      (fun pc' vm' ct' sf h_post =>
        pc' = pc + 2#64 ∧
        vm' = vm ∧
        ct' = ct ++ ctD ∧
        (∃ rcx' r11', X86Regs.ofState sf = X86.Reaches.afterSyscallRegs rb rcx' r11' (rb.readReg64 .rsi)) ∧
        ∃ randBytes : List (BitVec 8),
          randBytes.length = (rb.readReg64 .rsi).toNat ∧
          (rwGroundHeap (rb.readReg64 .rdi) randBytes).Disjoint h_rest ∧
          h_post = (rwGroundHeap (rb.readReg64 .rdi) randBytes).union h_rest) := by
  intro ctD s tr h_own hinv ⟨hrb, hd_old_rest, hown_eq⟩
  subst hown_eq
  have hfetch_s : X86.Program.pureMem.fetchMem s.mem s.rip = some (.syscall, 2) := by
    rw [hinv.rip_eq]
    exact fetchMem_syscall_of_codeBytesLoaded (codeBytesLoaded_of_keepsFrozen hinv.keepsFrozen hcode)
  have hrdi : s.readReg64 .rdi = rb.readReg64 .rdi := by rw [← hrb]; rfl
  have hrsi : s.readReg64 .rsi = rb.readReg64 .rsi := by rw [← hrb]; rfl
  have hrdx : s.readReg64 .rdx = rb.readReg64 .rdx := by rw [← hrb]; rfl
  have hrax : s.readReg64 .rax = __NR_getrandom := by rw [← hnr, ← hrb]; rfl
  have hlen64 : (rb.readReg64 .rsi).toNat ≤ 2 ^ 64 := by
    have : MAX_RW_COUNT ≤ 2 ^ 64 := by decide
    omega
  have hd_old_all : (rwGroundHeap (rb.readReg64 .rdi) oldBs).Disjoint (h_rest.union h_fr) :=
    AtomSep.GroundHeap.disjoint_symm
      (gh_union_disjoint_left (AtomSep.GroundHeap.disjoint_symm hd_old_rest)
        (AtomSep.GroundHeap.disjoint_symm (groundHeap_disjoint_union_right_fst hinv.disjoint_fr)))
  have hm_all : ((rwGroundHeap (rb.readReg64 .rdi) oldBs).union (h_rest.union h_fr)).Matches s.mem := by
    rw [← groundHeap_union_assoc]; exact hinv.matches_mem
  have hm_old : (rwGroundHeap (rb.readReg64 .rdi) oldBs).Matches s.mem :=
    AtomSep.GroundHeap.matches_union_left hd_old_all hm_all
  have hcw : s.mem.canWrite (rb.readReg64 .rdi) (rb.readReg64 .rsi).toNat = true := by
    have haux : ∀ (off len : Nat), off + len ≤ oldBs.length →
        s.mem.canWrite (rb.readReg64 .rdi + BitVec.ofNat 64 off) len = true := by
      intro off len; induction len generalizing off with
      | zero => intro _; rfl
      | succ k ih =>
        intro hle
        simp only [Mem.canWrite, Mem.allPerm, Bool.and_eq_true, Bool.not_eq_true']
        have hoff_lt : off < oldBs.length := by omega
        have hsub : ((rb.readReg64 .rdi + BitVec.ofNat 64 off) - rb.readReg64 .rdi).toNat = off := by
          have : (rb.readReg64 .rdi + BitVec.ofNat 64 off) - rb.readReg64 .rdi = BitVec.ofNat 64 off := by
            bv_omega
          rw [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hcell : (rwGroundHeap (rb.readReg64 .rdi) oldBs).phys (rb.readReg64 .rdi + BitVec.ofNat 64 off) =
            some (.rw (oldBs[off]'hoff_lt)) := by
          dsimp only [rwGroundHeap]
          have h1 : ((rb.readReg64 .rdi + BitVec.ofNat 64 off) - rb.readReg64 .rdi).toNat < oldBs.length := by
            rw [hsub]; exact hoff_lt
          simp only [h1, ↓reduceDIte]
          congr 2; simp only [hsub]
        have hp := (hm_old.1 _ _ hcell).2.1
        refine ⟨by rw [hp]; decide, ?_⟩
        have hadd : (rb.readReg64 .rdi + BitVec.ofNat 64 off) + 1#64 =
            rb.readReg64 .rdi + BitVec.ofNat 64 (off + 1) := by
          rw [BitVec.add_assoc]; congr 1; exact (BitVec.ofNat_add off 1).symm
        have hih := ih (off + 1) (by omega)
        rwa [← hadd] at hih
    simpa [hlen] using haux 0 (rb.readReg64 .rsi).toNat (by omega)
  have hspec := getrandom_step_spec oracle (tr := tr) hinv.running hfetch_s hinv.vm_eq hrax
    (by rw [hrdx]; exact hflags_mask) (by rw [hrdx]; exact hflags_excl)
    (by rw [hrsi]; exact hpos) (by rw [hrsi]; exact hmax) (by rw [hrdi, hrsi]; exact hcw)
  simp only [hrdi, hrsi, hrdx] at hspec
  obtain ⟨hprog, hnext⟩ := hspec
  refine .step hinv.running hprog fun s' hs' => ?_
  obtain ⟨randBytes, hrand_len, hrun', hrip', hregs', hfs', hgs', hm', ho', hvm', hkf', heff'⟩ :=
    hnext s' hs'
  have ⟨hd_new_all, hm_new_all⟩ :=
    rwGroundHeap_writeBytes_matches (hlen.trans hrand_len.symm) (hrand_len ▸ hlen64) hd_old_all hm_all
  have hd_rest_fr : h_rest.Disjoint h_fr :=
    groundHeap_disjoint_union_right_snd hd_old_rest hinv.disjoint_fr
  have hd_new_rest : (rwGroundHeap (rb.readReg64 .rdi) randBytes).Disjoint h_rest :=
    gh_disjoint_of_right_union_left hd_new_all
  have hd_new_fr : (rwGroundHeap (rb.readReg64 .rdi) randBytes).Disjoint h_fr :=
    gh_disjoint_of_right_union_right hd_rest_fr hd_new_all
  have hd_post_fr : ((rwGroundHeap (rb.readReg64 .rdi) randBytes).union h_rest).Disjoint h_fr :=
    gh_union_disjoint_left hd_new_fr hd_rest_fr
  have hm_post : (((rwGroundHeap (rb.readReg64 .rdi) randBytes).union h_rest).union h_fr).Matches s'.mem := by
    rw [groundHeap_union_assoc, hm']; exact hm_new_all
  have hva' : SpecsX86.UserVaMapped s'.mem := by rw [hm']; exact writeBytes_userVaMapped hinv.userVa
  have hsig' :
      (s'.os.sigPending &&& ~~~s'.os.sigMask) = 0#64 ∧
      (s'.os.sigPending &&& ~~~AsmCore.SIGABRT_MASK) = 0#64 ∧
      s'.os.rlimits = {} := by
    rw [ho']; exact hinv.sigInv
  have hct_step : AsmCore.ctTrace? (X86.stepEffects X86.Program.pureMem s s') = some ctD := by
    rw [heff', hinv.rip_eq]; rfl
  refine .here ⟨pc + 2#64, vm, ct ++ ctD, (rwGroundHeap (rb.readReg64 .rdi) randBytes).union h_rest,
    { running := hrun'
      rip_eq := hrip'.trans (congrArg (· + 2#64) hinv.rip_eq)
      vm_eq := hvm'
      ct_eq := ctTrace?_append_some hinv.ct_eq hct_step
      keepsFrozen := keepsFrozen_trans hinv.keepsFrozen hkf'
      userVa := hva'
      sigInv := hsig'
      fsBase_eq := hfs'.trans hinv.fsBase_eq
      gsBase_eq := hgs'.trans hinv.gsBase_eq
      disjoint_fr := hd_post_fr
      matches_mem := hm_post },
    rfl, rfl, rfl, by simpa [hrb] using hregs', randBytes, hrand_len, hd_new_rest, rfl⟩

end AllocCtExec

/-! ## 5. Top-Level Adequacy Bridges into `SpecsX86.Ct`, `TotalOnSecrets`, & Refutations -/

private theorem split_entry_ret_pre_fr {cenv : SpecsX86.CallEnv}
    {P R : SpecsX86.SepProp} {m : X86.Memory}
    (hsat : m ⊨ (cenv.rsp ↦₆₄ cenv.retAddr) ∗ P ∗ R) :
    ∃ h_ret h_pre h_fr : SpecsX86.Heap,
      (cenv.rsp ↦₆₄ cenv.retAddr).holds h_ret ∧
      P.holds h_pre ∧
      R.holds h_fr ∧
      (toGroundHeap h_ret).Disjoint (toGroundHeap h_pre) ∧
      ((toGroundHeap h_ret).union (toGroundHeap h_pre)).Disjoint (toGroundHeap h_fr) ∧
      (((toGroundHeap h_ret).union (toGroundHeap h_pre)).union (toGroundHeap h_fr)).Matches m := by
  rcases hsat with ⟨_, ⟨h_ret, h_rest, hd_ret_rest, rfl, h_ret_holds,
    ⟨h_pre, h_fr, hd_pre_fr, rfl, h_pre_holds, h_fr_holds⟩⟩, h_matches⟩
  let g_ret := toGroundHeap h_ret
  let g_pre := toGroundHeap h_pre
  let g_fr := toGroundHeap h_fr
  have hd_ret_pf : g_ret.Disjoint (g_pre.union g_fr) := by
    rw [← toGroundHeap_union]; exact toGroundHeap_disjoint hd_ret_rest
  have hd_pre_fr' : g_pre.Disjoint g_fr := toGroundHeap_disjoint hd_pre_fr
  have hd_ret_pre : g_ret.Disjoint g_pre := gh_disjoint_of_right_union_left hd_ret_pf
  have hd_ret_fr : g_ret.Disjoint g_fr := gh_disjoint_of_right_union_right hd_pre_fr' hd_ret_pf
  have hd_rp_fr : (g_ret.union g_pre).Disjoint g_fr := gh_union_disjoint_left hd_ret_fr hd_pre_fr'
  have hm_all : ((g_ret.union g_pre).union g_fr).Matches m := by
    rw [groundHeap_union_assoc]
    have hm0 := toGroundHeap_matches h_matches
    rw [toGroundHeap_union, toGroundHeap_union] at hm0
    exact hm0
  exact ⟨h_ret, h_pre, h_fr, h_ret_holds, h_pre_holds, h_fr_holds, hd_ret_pre, hd_rp_fr, hm_all⟩

private theorem combine_exit_ret_spec_fr {cenv : SpecsX86.CallEnv} {s0 sf : X86.State}
    {P R : SpecsX86.SepProp} {h_fr : SpecsX86.Heap} {h_post h_ret' h_spec : AtomSep.GroundHeap}
    (hrsp_eq : s0.readReg64 .rsp = cenv.rsp)
    (hfr_holds : R.holds h_fr)
    (hd_post_fr : h_post.Disjoint (toGroundHeap h_fr))
    (hm_post_fr : (h_post.union (toGroundHeap h_fr)).Matches sf.mem)
    (hd_ret_spec : h_ret'.Disjoint h_spec)
    (hsub : (h_ret'.union h_spec).Sub h_post)
    (hret'_holds : (cenv.rsp ↦₆₄ cenv.retAddr).holds (ofGroundHeap h_ret'))
    (hspec_holds : P.holds (ofGroundHeap h_spec)) :
    sf.mem ⊨ (s0.readReg64 .rsp ↦₆₄ cenv.retAddr) ∗ P ∗ R := by
  let g_fr := toGroundHeap h_fr
  have hd_rs_fr : (h_ret'.union h_spec).Disjoint g_fr :=
    AtomSep.GroundHeap.sub_disjoint_left hsub hd_post_fr
  have hm_rs_fr : ((h_ret'.union h_spec).union g_fr).Matches sf.mem :=
    AtomSep.GroundHeap.sub_union_matches_left hsub hd_post_fr hm_post_fr
  have hd_spec_fr : h_spec.Disjoint g_fr :=
    groundHeap_disjoint_union_right_snd hd_ret_spec hd_rs_fr
  have hd_ret_specfr : h_ret'.Disjoint (h_spec.union g_fr) :=
    groundHeap_disjoint_union_left hd_ret_spec hd_rs_fr
  refine ⟨ofGroundHeap (h_ret'.union (h_spec.union g_fr)), ?_, ?_⟩
  · rw [ofGroundHeap_union, ofGroundHeap_union]
    refine ⟨ofGroundHeap h_ret', (ofGroundHeap h_spec).union (ofGroundHeap g_fr),
      by rw [← ofGroundHeap_union]; exact ofGroundHeap_disjoint hd_ret_specfr, rfl,
      by rwa [hrsp_eq], ?_⟩
    exact ⟨ofGroundHeap h_spec, ofGroundHeap g_fr, ofGroundHeap_disjoint hd_spec_fr, rfl,
      hspec_holds, by dsimp only [g_fr]; rwa [ofGroundHeap_toGroundHeap]⟩
  · rw [← groundHeap_union_assoc]
    exact ofGroundHeap_matches hm_rs_fr

private theorem exitEnv_of_callingConvention {cenv : SpecsX86.CallEnv} {s0 sf : X86.State}
    (hcenv : SpecsX86.CallEnv.ofState s0 = cenv)
    (hcc : SpecsX86.CallingConventionPreserved s0 sf) :
    SpecsX86.ExitEnv.ofState sf = ⟨cenv.fsBase, cenv.gsBase, false, cenv.mxcsrCtrl⟩ := by
  have hfs0 : s0.fsBase = cenv.fsBase := congrArg SpecsX86.CallEnv.fsBase hcenv
  have hgs0 : s0.gsBase = cenv.gsBase := congrArg SpecsX86.CallEnv.gsBase hcenv
  have hmx0 : (s0.mxcsr &&& SpecsX86.mxcsrCtrlMask) = cenv.mxcsrCtrl :=
    congrArg SpecsX86.CallEnv.mxcsrCtrl hcenv
  obtain ⟨_, _, hfs, hgs, hdf, hmx, _⟩ := hcc
  simp only [SpecsX86.ExitEnv.ofState, hfs, hgs, hfs0, hgs0, hdf, hmx, hmx0]

private theorem abiPolicyPreserved_of_sysv (abi : SpecsX86.AbiPolicy) (s0 sf : X86.State) :
    SpecsX86.AbiPolicyPreserved abi s0 sf := by
  cases abi; trivial

/-- Top-level adequacy bridge from `AllocCtExecFor` into `SpecsX86.subroutine_ct_with .classicCt`
    for `EnvModel.linuxAlloc` or `EnvModel.linuxAllocRand`. -/
private theorem subroutine_ct_with_allocEnv_of_allocCtExecFor
    {Layout Pub : Type} {Sec : Pub → Type}
    (envM : SpecsX86.EnvModel)
    (hOracle : envM.Oracle = SpecsX86.AllocOracle)
    (hValid : ∀ o, envM.Valid o ↔ SpecsX86.AllocOracle.Valid (hOracle ▸ o))
    (hPub : envM.PubState = SpecsX86.LinuxVmPub)
    (hPubOf : ∀ s, (hPub ▸ envM.pubState s) = SpecsX86.LinuxVmPub.ofState s)
    (abi : SpecsX86.AbiPolicy)
    (codeLoaded : X86.Memory → Prop) (entry_rip : BitVec 64)
    (validLayout : BitVec 64 → Layout → Pub → Prop)
    (spec : SpecsX86.Spec (Layout × Sigma Sec))
    {entryInv : X86.State → Prop}
    (hEntryWf : ∀ s0, entryInv s0 → SpecsX86.WellFormedEntry s0)
    (traceOf : SpecsX86.AllocOracle → SpecsX86.CallEnv → SpecsX86.LinuxVmPub → Layout → Pub →
      List X86.Effect)
    (hExec : ∀ (oracle : envM.Oracle), envM.Valid oracle →
      ∀ (cenv : SpecsX86.CallEnv) (envPub : SpecsX86.LinuxVmPub) (loc : Layout) (p : Pub),
        validLayout cenv.rsp loc p →
        ∀ (s : Sec p) (R : SpecsX86.SepProp) (s0 : X86.State) (h_ret h_pre h_fr : SpecsX86.Heap),
          SpecsX86.CtEntryOk .classicCt codeLoaded entry_rip entryInv cenv s0 →
          SpecsX86.LinuxVmPub.ofState s0 = envPub →
          (cenv.rsp ↦₆₄ cenv.retAddr).holds h_ret →
          (spec.pre (loc, ⟨p, s⟩) s0).holds h_pre →
          R.holds h_fr →
          (toGroundHeap h_ret).Disjoint (toGroundHeap h_pre) →
          ((toGroundHeap h_ret).union (toGroundHeap h_pre)).Disjoint (toGroundHeap h_fr) →
          (((toGroundHeap h_ret).union (toGroundHeap h_pre)).union (toGroundHeap h_fr)).Matches s0.mem →
          AllocCtExecFor envM oracle s0 (toGroundHeap h_fr) entry_rip
            (AllocVmPub.ofLinuxVmPub envPub) []
            (fun st h_own => st = s0 ∧ h_own = (toGroundHeap h_ret).union (toGroundHeap h_pre))
            (fun pc' _ ct' sf h_post =>
              pc' = cenv.retAddr ∧
              ct' = traceOf (hOracle ▸ oracle) cenv envPub loc p ∧
              SpecsX86.CallingConventionPreserved s0 sf ∧
              ∃ h_ret' h_spec : AtomSep.GroundHeap,
                h_ret'.Disjoint h_spec ∧
                (h_ret'.union h_spec).Sub h_post ∧
                (cenv.rsp ↦₆₄ cenv.retAddr).holds (ofGroundHeap h_ret') ∧
                (spec.post (loc, ⟨p, s⟩) s0 sf).holds (ofGroundHeap h_spec))) :
    SpecsX86.subroutine_ct_with .classicCt envM abi codeLoaded entry_rip
      validLayout spec entryInv := by
  intro oracle horacle cenv envPub loc p hvloc
  let _ := hValid
  let envPubVm : SpecsX86.LinuxVmPub := hPub ▸ envPub
  refine ⟨traceOf (hOracle ▸ oracle) cenv envPubVm loc p,
    ⟨cenv.fsBase, cenv.gsBase, false, cenv.mxcsrCtrl⟩, .Running, ?_⟩
  intro s R s0 hentry hpub hsep
  have hpubVm : SpecsX86.LinuxVmPub.ofState s0 = envPubVm := by
    rw [← hPubOf s0, hpub]
  obtain ⟨h_ret, h_pre, h_fr, hret_holds, hpre_holds, hfr_holds, hd_rp, hd_rp_fr, hm_all⟩ :=
    split_entry_ret_pre_fr hsep
  have hwf := hEntryWf s0 hentry.2.2.2.1
  have hinv0 : AllocVmFrameInv s0 (toGroundHeap h_fr) entry_rip
      (AllocVmPub.ofLinuxVmPub envPubVm) [] s0 [] ((toGroundHeap h_ret).union (toGroundHeap h_pre)) :=
    { running := hentry.1.2.1
      rip_eq := hentry.1.1
      vm_eq := by rw [AllocVmPub.ofState_eq_ofLinuxVmPub, hpubVm]
      ct_eq := rfl
      keepsFrozen := keepsFrozen_refl s0.mem
      userVa := hwf.1
      sigInv := wellFormedEntry_hsig hwf
      fsBase_eq := rfl
      gsBase_eq := rfl
      disjoint_fr := hd_rp_fr
      matches_mem := hm_all }
  have hm := hExec oracle horacle cenv envPubVm loc p hvloc s R s0 h_ret h_pre h_fr
    hentry hpubVm hret_holds hpre_holds hfr_holds hd_rp hd_rp_fr hm_all
    s0 [] ((toGroundHeap h_ret).union (toGroundHeap h_pre)) hinv0 ⟨rfl, rfl⟩
  refine hm.mono fun sf tr' ⟨pc', _, ct', h_post, hinv', hpc_ret, hct_eq, hcc,
      h_ret', h_spec, hd_rs, hsub_rs, hret'_holds, hspec_holds⟩ => ?_
  have hrsp_eq : s0.readReg64 .rsp = cenv.rsp := congrArg SpecsX86.CallEnv.rsp hentry.2.1
  have hret_ok : SpecsX86.Returned cenv.retAddr s0 sf :=
    ⟨hinv'.rip_eq.trans hpc_ret, hcc.1, hinv'.running⟩
  have hsat_post := combine_exit_ret_spec_fr hrsp_eq hfr_holds hinv'.disjoint_fr hinv'.matches_mem
    hd_rs hsub_rs hret'_holds hspec_holds
  refine ⟨Or.inl ⟨hret_ok, ⟨hcc, abiPolicyPreserved_of_sysv abi s0 sf⟩, hsat_post⟩,
    hinv'.running, fun _ => ⟨trivial, exitEnv_of_callingConvention hentry.2.1 hcc⟩,
    by rw [hinv'.ct_eq, hct_eq]⟩

/-- Top-level adequacy bridge from `AllocCtExec` into `SpecsX86.subroutine_ct_with .classicCt
    EnvModel.linuxAlloc`, framing the exclusive caller return-address slot
    `(cenv.rsp ↦₆₄ cenv.retAddr)` automatically on entry and normal return. -/
theorem subroutine_ct_with_linuxAlloc_of_allocCtExec
    {Layout Pub : Type} {Sec : Pub → Type}
    (abi : SpecsX86.AbiPolicy)
    (codeLoaded : X86.Memory → Prop) (entry_rip : BitVec 64)
    (validLayout : BitVec 64 → Layout → Pub → Prop)
    (spec : SpecsX86.Spec (Layout × Sigma Sec))
    {entryInv : X86.State → Prop}
    (hEntryWf : ∀ s0, entryInv s0 → SpecsX86.WellFormedEntry s0)
    (traceOf : SpecsX86.AllocOracle → SpecsX86.CallEnv → SpecsX86.LinuxVmPub → Layout → Pub →
      List X86.Effect)
    (hExec : ∀ (oracle : SpecsX86.AllocOracle), oracle.Valid →
      ∀ (cenv : SpecsX86.CallEnv) (envPub : SpecsX86.LinuxVmPub) (loc : Layout) (p : Pub),
        validLayout cenv.rsp loc p →
        ∀ (s : Sec p) (R : SpecsX86.SepProp) (s0 : X86.State) (h_ret h_pre h_fr : SpecsX86.Heap),
          SpecsX86.CtEntryOk .classicCt codeLoaded entry_rip entryInv cenv s0 →
          SpecsX86.LinuxVmPub.ofState s0 = envPub →
          (cenv.rsp ↦₆₄ cenv.retAddr).holds h_ret →
          (spec.pre (loc, ⟨p, s⟩) s0).holds h_pre →
          R.holds h_fr →
          (toGroundHeap h_ret).Disjoint (toGroundHeap h_pre) →
          ((toGroundHeap h_ret).union (toGroundHeap h_pre)).Disjoint (toGroundHeap h_fr) →
          (((toGroundHeap h_ret).union (toGroundHeap h_pre)).union (toGroundHeap h_fr)).Matches s0.mem →
          AllocCtExec oracle s0 (toGroundHeap h_fr) entry_rip
            (AllocVmPub.ofLinuxVmPub envPub) []
            (fun st h_own => st = s0 ∧ h_own = (toGroundHeap h_ret).union (toGroundHeap h_pre))
            (fun pc' _ ct' sf h_post =>
              pc' = cenv.retAddr ∧
              ct' = traceOf oracle cenv envPub loc p ∧
              SpecsX86.CallingConventionPreserved s0 sf ∧
              ∃ h_ret' h_spec : AtomSep.GroundHeap,
                h_ret'.Disjoint h_spec ∧
                (h_ret'.union h_spec).Sub h_post ∧
                (cenv.rsp ↦₆₄ cenv.retAddr).holds (ofGroundHeap h_ret') ∧
                (spec.post (loc, ⟨p, s⟩) s0 sf).holds (ofGroundHeap h_spec))) :
    SpecsX86.subroutine_ct_with .classicCt SpecsX86.EnvModel.linuxAlloc abi codeLoaded entry_rip
      validLayout spec entryInv :=
  subroutine_ct_with_allocEnv_of_allocCtExecFor SpecsX86.EnvModel.linuxAlloc
    rfl (fun _ => Iff.rfl) rfl (fun _ => rfl)
    abi codeLoaded entry_rip validLayout spec hEntryWf traceOf hExec

/-- Top-level adequacy bridge from `AllocCtExecRand` into `SpecsX86.subroutine_ct_with .classicCt
    EnvModel.linuxAllocRand`, framing the exclusive caller return-address slot
    `(cenv.rsp ↦₆₄ cenv.retAddr)` automatically on entry and normal return. -/
theorem subroutine_ct_with_linuxAllocRand_of_allocCtExecRand
    {Layout Pub : Type} {Sec : Pub → Type}
    (abi : SpecsX86.AbiPolicy)
    (codeLoaded : X86.Memory → Prop) (entry_rip : BitVec 64)
    (validLayout : BitVec 64 → Layout → Pub → Prop)
    (spec : SpecsX86.Spec (Layout × Sigma Sec))
    {entryInv : X86.State → Prop}
    (hEntryWf : ∀ s0, entryInv s0 → SpecsX86.WellFormedEntry s0)
    (traceOf : SpecsX86.AllocOracle → SpecsX86.CallEnv → SpecsX86.LinuxVmPub → Layout → Pub →
      List X86.Effect)
    (hExec : ∀ (oracle : SpecsX86.AllocOracle), oracle.Valid →
      ∀ (cenv : SpecsX86.CallEnv) (envPub : SpecsX86.LinuxVmPub) (loc : Layout) (p : Pub),
        validLayout cenv.rsp loc p →
        ∀ (s : Sec p) (R : SpecsX86.SepProp) (s0 : X86.State) (h_ret h_pre h_fr : SpecsX86.Heap),
          SpecsX86.CtEntryOk .classicCt codeLoaded entry_rip entryInv cenv s0 →
          SpecsX86.LinuxVmPub.ofState s0 = envPub →
          (cenv.rsp ↦₆₄ cenv.retAddr).holds h_ret →
          (spec.pre (loc, ⟨p, s⟩) s0).holds h_pre →
          R.holds h_fr →
          (toGroundHeap h_ret).Disjoint (toGroundHeap h_pre) →
          ((toGroundHeap h_ret).union (toGroundHeap h_pre)).Disjoint (toGroundHeap h_fr) →
          (((toGroundHeap h_ret).union (toGroundHeap h_pre)).union (toGroundHeap h_fr)).Matches s0.mem →
          AllocCtExecRand oracle s0 (toGroundHeap h_fr) entry_rip
            (AllocVmPub.ofLinuxVmPub envPub) []
            (fun st h_own => st = s0 ∧ h_own = (toGroundHeap h_ret).union (toGroundHeap h_pre))
            (fun pc' _ ct' sf h_post =>
              pc' = cenv.retAddr ∧
              ct' = traceOf oracle cenv envPub loc p ∧
              SpecsX86.CallingConventionPreserved s0 sf ∧
              ∃ h_ret' h_spec : AtomSep.GroundHeap,
                h_ret'.Disjoint h_spec ∧
                (h_ret'.union h_spec).Sub h_post ∧
                (cenv.rsp ↦₆₄ cenv.retAddr).holds (ofGroundHeap h_ret') ∧
                (spec.post (loc, ⟨p, s⟩) s0 sf).holds (ofGroundHeap h_spec))) :
    SpecsX86.subroutine_ct_with .classicCt SpecsX86.EnvModel.linuxAllocRand abi codeLoaded entry_rip
      validLayout spec entryInv :=
  subroutine_ct_with_allocEnv_of_allocCtExecFor SpecsX86.EnvModel.linuxAllocRand
    rfl (fun _ => Iff.rfl) rfl (fun _ => rfl)
    abi codeLoaded entry_rip validLayout spec hEntryWf traceOf hExec

/-- Lift any `SpecsX86.subroutine_ct_with` judgment from `EnvModel.linuxAlloc` to
    `EnvModel.linuxAllocRand` (since `SubroutineOutcomeWith` excludes `.Exception`). -/
theorem subroutine_ct_with_linuxAlloc_to_linuxAllocRand
    {Layout Pub : Type} {Sec : Pub → Type}
    {model : SpecsX86.LeakageModel} {abi : SpecsX86.AbiPolicy}
    {codeLoaded : X86.Memory → Prop} {entry_rip : BitVec 64}
    {validLayout : BitVec 64 → Layout → Pub → Prop}
    {spec : SpecsX86.Spec (Layout × Sigma Sec)} {entryInv : X86.State → Prop}
    (h : SpecsX86.subroutine_ct_with model SpecsX86.EnvModel.linuxAlloc abi
      codeLoaded entry_rip validLayout spec entryInv) :
    SpecsX86.subroutine_ct_with model SpecsX86.EnvModel.linuxAllocRand abi
      codeLoaded entry_rip validLayout spec entryInv := by
  intro oracle horacle cenv envPub loc p hvl
  obtain ⟨trace, exEnv, exSt, hruns⟩ := h oracle horacle cenv envPub loc p hvl
  refine ⟨trace, exEnv, exSt, fun s R s0 hentry hpub hsep => ?_⟩
  exact (hruns s R s0 hentry hpub hsep).linuxAlloc_to_linuxAllocRand fun sf _ _ hex hd => by
    rcases hd.1 with ⟨⟨_, _, hr⟩, _⟩ | ⟨hp, _⟩ | ⟨_, hx, _⟩ | ⟨ho, _⟩
    · rw [hex] at hr; cases hr
    · rw [hex] at hp; cases hp
    · rw [hex] at hx; cases hx
    · rw [hex] at ho; cases ho

/-- Top-level `SpecsX86.ComputesCT .classicCt EnvModel.linuxAlloc` bridge from `AllocCtExec`. -/
theorem computesCt_linuxAlloc_of_allocCtExec
    {Layout Pub : Type} {Sec Out : Pub → Type}
    (codeLoaded : X86.Memory → Prop) (entry_rip : BitVec 64)
    (f : (p : Pub) → Sec p → Out p) (enc : SpecsX86.FnEncoding Layout Pub Sec Out)
    (abi : SpecsX86.AbiPolicy := .sysv)
    {entryInv : X86.State → Prop}
    (hEntryWf : ∀ s0, entryInv s0 → SpecsX86.WellFormedEntry s0)
    (htotal : enc.TotalOnSecrets .classicCt SpecsX86.EnvModel.linuxAlloc codeLoaded entry_rip entryInv)
    (traceOf : SpecsX86.AllocOracle → SpecsX86.CallEnv → SpecsX86.LinuxVmPub → Layout → Pub →
      List X86.Effect)
    (hExec : ∀ (oracle : SpecsX86.AllocOracle), oracle.Valid →
      ∀ (cenv : SpecsX86.CallEnv) (envPub : SpecsX86.LinuxVmPub) (loc : Layout) (p : Pub),
        enc.validLayout cenv.rsp loc p →
        ∀ (s : Sec p) (R : SpecsX86.SepProp) (s0 : X86.State) (h_ret h_pre h_fr : SpecsX86.Heap),
          SpecsX86.CtEntryOk .classicCt codeLoaded entry_rip entryInv cenv s0 →
          SpecsX86.LinuxVmPub.ofState s0 = envPub →
          (cenv.rsp ↦₆₄ cenv.retAddr).holds h_ret →
          (enc.pre loc p s s0).holds h_pre →
          R.holds h_fr →
          (toGroundHeap h_ret).Disjoint (toGroundHeap h_pre) →
          ((toGroundHeap h_ret).union (toGroundHeap h_pre)).Disjoint (toGroundHeap h_fr) →
          (((toGroundHeap h_ret).union (toGroundHeap h_pre)).union (toGroundHeap h_fr)).Matches s0.mem →
          AllocCtExec oracle s0 (toGroundHeap h_fr) entry_rip
            (AllocVmPub.ofLinuxVmPub envPub) []
            (fun st h_own => st = s0 ∧ h_own = (toGroundHeap h_ret).union (toGroundHeap h_pre))
            (fun pc' _ ct' sf h_post =>
              pc' = cenv.retAddr ∧
              ct' = traceOf oracle cenv envPub loc p ∧
              SpecsX86.CallingConventionPreserved s0 sf ∧
              ∃ h_ret' h_spec : AtomSep.GroundHeap,
                h_ret'.Disjoint h_spec ∧
                (h_ret'.union h_spec).Sub h_post ∧
                (cenv.rsp ↦₆₄ cenv.retAddr).holds (ofGroundHeap h_ret') ∧
                (enc.post loc p s (f p s) s0 sf).holds (ofGroundHeap h_spec))) :
    SpecsX86.ComputesCT .classicCt SpecsX86.EnvModel.linuxAlloc codeLoaded entry_rip f enc abi entryInv :=
  ⟨htotal, subroutine_ct_with_linuxAlloc_of_allocCtExec abi codeLoaded entry_rip enc.validLayout
    (enc.toSpec f) hEntryWf traceOf hExec⟩

/-- Top-level `SpecsX86.ComputesCT .classicCt EnvModel.linuxAllocRand` bridge from
    `AllocCtExecRand`. -/
theorem computesCt_linuxAllocRand_of_allocCtExecRand
    {Layout Pub : Type} {Sec Out : Pub → Type}
    (codeLoaded : X86.Memory → Prop) (entry_rip : BitVec 64)
    (f : (p : Pub) → Sec p → Out p) (enc : SpecsX86.FnEncoding Layout Pub Sec Out)
    (abi : SpecsX86.AbiPolicy := .sysv)
    {entryInv : X86.State → Prop}
    (hEntryWf : ∀ s0, entryInv s0 → SpecsX86.WellFormedEntry s0)
    (htotal : enc.TotalOnSecrets .classicCt SpecsX86.EnvModel.linuxAllocRand codeLoaded entry_rip entryInv)
    (traceOf : SpecsX86.AllocOracle → SpecsX86.CallEnv → SpecsX86.LinuxVmPub → Layout → Pub →
      List X86.Effect)
    (hExec : ∀ (oracle : SpecsX86.AllocOracle), oracle.Valid →
      ∀ (cenv : SpecsX86.CallEnv) (envPub : SpecsX86.LinuxVmPub) (loc : Layout) (p : Pub),
        enc.validLayout cenv.rsp loc p →
        ∀ (s : Sec p) (R : SpecsX86.SepProp) (s0 : X86.State) (h_ret h_pre h_fr : SpecsX86.Heap),
          SpecsX86.CtEntryOk .classicCt codeLoaded entry_rip entryInv cenv s0 →
          SpecsX86.LinuxVmPub.ofState s0 = envPub →
          (cenv.rsp ↦₆₄ cenv.retAddr).holds h_ret →
          (enc.pre loc p s s0).holds h_pre →
          R.holds h_fr →
          (toGroundHeap h_ret).Disjoint (toGroundHeap h_pre) →
          ((toGroundHeap h_ret).union (toGroundHeap h_pre)).Disjoint (toGroundHeap h_fr) →
          (((toGroundHeap h_ret).union (toGroundHeap h_pre)).union (toGroundHeap h_fr)).Matches s0.mem →
          AllocCtExecRand oracle s0 (toGroundHeap h_fr) entry_rip
            (AllocVmPub.ofLinuxVmPub envPub) []
            (fun st h_own => st = s0 ∧ h_own = (toGroundHeap h_ret).union (toGroundHeap h_pre))
            (fun pc' _ ct' sf h_post =>
              pc' = cenv.retAddr ∧
              ct' = traceOf oracle cenv envPub loc p ∧
              SpecsX86.CallingConventionPreserved s0 sf ∧
              ∃ h_ret' h_spec : AtomSep.GroundHeap,
                h_ret'.Disjoint h_spec ∧
                (h_ret'.union h_spec).Sub h_post ∧
                (cenv.rsp ↦₆₄ cenv.retAddr).holds (ofGroundHeap h_ret') ∧
                (enc.post loc p s (f p s) s0 sf).holds (ofGroundHeap h_spec))) :
    SpecsX86.ComputesCT .classicCt SpecsX86.EnvModel.linuxAllocRand codeLoaded entry_rip f enc abi entryInv :=
  ⟨htotal, subroutine_ct_with_linuxAllocRand_of_allocCtExecRand abi codeLoaded entry_rip enc.validLayout
    (enc.toSpec f) hEntryWf traceOf hExec⟩

/-- Direct top-level adequacy bridge from history-indexed separation logic
    (`X86.ReachesEffHistInv` fed with `X86.stepEffects Program.pureMem`) into
    `SpecsX86.subroutine_ct_with .classicCt EnvModel.linuxAlloc`. -/
theorem subroutine_ct_with_linuxAlloc_of_reachesEffHistInv
    {Layout Pub : Type} {Sec : Pub → Type}
    (abi : SpecsX86.AbiPolicy)
    (codeLoaded : X86.Memory → Prop) (entry_rip : BitVec 64)
    (validLayout : BitVec 64 → Layout → Pub → Prop)
    (spec : SpecsX86.Spec (Layout × Sigma Sec))
    {entryInv : X86.State → Prop}
    (hEntryWf : ∀ s0, entryInv s0 → SpecsX86.WellFormedEntry s0)
    (traceOf : SpecsX86.AllocOracle → SpecsX86.CallEnv → SpecsX86.LinuxVmPub → Layout → Pub →
      List X86.Effect)
    (hHist : ∀ (oracle : SpecsX86.AllocOracle), oracle.Valid →
      ∀ (cenv : SpecsX86.CallEnv) (envPub : SpecsX86.LinuxVmPub) (loc : Layout) (p : Pub),
        validLayout cenv.rsp loc p →
        ∀ (s : Sec p) (s0 : X86.State) (h_ret h_pre : SpecsX86.Heap),
          SpecsX86.CtEntryOk .classicCt codeLoaded entry_rip entryInv cenv s0 →
          SpecsX86.LinuxVmPub.ofState s0 = envPub →
          (cenv.rsp ↦₆₄ cenv.retAddr).holds h_ret →
          (spec.pre (loc, ⟨p, s⟩) s0).holds h_pre →
          (toGroundHeap h_ret).Disjoint (toGroundHeap h_pre) →
          ((toGroundHeap h_ret).union (toGroundHeap h_pre)).Matches s0.mem →
          ∃ (frozenDom : BitVec 64 → Bool) (ctx P_pre : X86.SepProp)
            (Pstate : X86.State → Prop) (Pstate' : BitVec 64 → X86.State → Prop)
            (P_reg : BitVec 64 → X86Regs → Prop)
            (R_post : BitVec 64 → X86Regs → X86.SepProp),
            (∀ pc' rb', X86.SepNoStop (R_post pc' rb')) ∧
            (∀ a, frozenDom a = true →
              (s0.mem.perm a = some Perm.rx ∨ s0.mem.perm a = some Perm.ro) ∧
              s0.mem.isLazyFree a = false) ∧
            X86.Entails (X86.memPool s0.mem frozenDom) (X86.bupd ctx) ∧
            Pstate s0 ∧
            X86.GroundHoldsAt s0 ((toGroundHeap h_ret).union (toGroundHeap h_pre)) P_pre ∧
            X86.ReachesEffHistInv (SpecsX86.EnvModel.linuxAlloc.step oracle)
              (X86.stepEffects X86.Program.pureMem) (fun _ _ => False) Pstate Pstate' entry_rip
              (X86.sepConj ctx
                (X86.sepConj (X86.regsOwn (X86Regs.ofState s0))
                  (X86.sepConj P_pre
                    (X86.sepConj X86.ctUnboundedCtx (X86.ctTraceOwn [])))))
              (fun pc' =>
                X86.sepExists fun rb' =>
                  X86.sepConj (X86.pure (P_reg pc' rb'))
                    (X86.sepConj (X86.regsOwn rb')
                      (X86.sepConj (R_post pc' rb')
                        (X86.ctTraceOwn (traceOf oracle cenv envPub loc p))))) ∧
            (∀ sf h_post,
              Pstate' sf.rip sf →
              P_reg sf.rip (X86Regs.ofState sf) →
              X86.GroundHoldsAt sf h_post (R_post sf.rip (X86Regs.ofState sf)) →
              sf.rip = cenv.retAddr ∧
              SpecsX86.CallingConventionPreserved s0 sf ∧
              ∃ h_ret' h_spec : AtomSep.GroundHeap,
                h_ret'.Disjoint h_spec ∧
                (h_ret'.union h_spec).Sub h_post ∧
                (cenv.rsp ↦₆₄ cenv.retAddr).holds (ofGroundHeap h_ret') ∧
                (spec.post (loc, ⟨p, s⟩) s0 sf).holds (ofGroundHeap h_spec))) :
    SpecsX86.subroutine_ct_with .classicCt SpecsX86.EnvModel.linuxAlloc abi codeLoaded entry_rip
      validLayout spec entryInv := by
  intro oracle horacle cenv envPub loc p hvloc
  change SpecsX86.AllocOracle at oracle
  change oracle.Valid at horacle
  change SpecsX86.LinuxVmPub at envPub
  refine ⟨traceOf oracle cenv envPub loc p,
    ⟨cenv.fsBase, cenv.gsBase, false, cenv.mxcsrCtrl⟩, .Running, ?_⟩
  intro s R s0 hentry hpub hsep
  change SpecsX86.LinuxVmPub.ofState s0 = envPub at hpub
  obtain ⟨h_ret, h_pre, h_fr, hret_holds, hpre_holds, hfr_holds, hd_rp, hd_rp_fr, hm_all⟩ :=
    split_entry_ret_pre_fr hsep
  have hm_rp : ((toGroundHeap h_ret).union (toGroundHeap h_pre)).Matches s0.mem :=
    AtomSep.GroundHeap.matches_union_left hd_rp_fr hm_all
  have hwf := hEntryWf s0 hentry.2.2.2.1
  obtain ⟨frozenDom, ctx, P_pre, Pstate, Pstate', P_reg, R_post,
    hns, hfrozen, hctx, hpst0, hpre_at, hreaches, hpost⟩ :=
    hHist oracle horacle cenv envPub loc p hvloc s s0 h_ret h_pre
      hentry hpub hret_holds hpre_holds hd_rp hm_rp
  have hraw := @X86.ReachesEffHistInv.ground_adequacy_reaches
    (SpecsX86.EnvModel.linuxAlloc.step oracle) (X86.stepEffects X86.Program.pureMem)
    (SpecsX86.ModelStepReaches .classicCt SpecsX86.EnvModel.linuxAlloc oracle)
    SpecsX86.ModelStepReaches.here SpecsX86.ModelStepReaches.step
    Pstate Pstate' s0 entry_rip
    ((toGroundHeap h_ret).union (toGroundHeap h_pre)) (toGroundHeap h_fr)
    frozenDom ctx P_pre P_reg R_post
    (fun _ _ => traceOf oracle cenv envPub loc p) hns
    hentry.1.2.1 hentry.1.1 hpst0 hwf.1 (wellFormedEntry_hsig hwf)
    hd_rp_fr hm_all hfrozen hctx hpre_at hreaches
  refine hraw.mono fun sf eff_raw ⟨h_post, hsf_run, hPst', hPreg, hd_post, hm_post, hRPost, hct_eq⟩ => ?_
  obtain ⟨hrip_ret, hcc, h_ret', h_spec, hd_rs, hsub_rs, hret'_holds, hspec_holds⟩ :=
    hpost sf h_post hPst' hPreg hRPost
  have hrsp_eq : s0.readReg64 .rsp = cenv.rsp := congrArg SpecsX86.CallEnv.rsp hentry.2.1
  have hret_ok : SpecsX86.Returned cenv.retAddr s0 sf := ⟨hrip_ret, hcc.1, hsf_run⟩
  have hsat_post := combine_exit_ret_spec_fr hrsp_eq hfr_holds hd_post hm_post
    hd_rs hsub_rs hret'_holds hspec_holds
  exact ⟨Or.inl ⟨hret_ok, ⟨hcc, abiPolicyPreserved_of_sysv abi s0 sf⟩, hsat_post⟩,
    hsf_run, fun _ => ⟨trivial, exitEnv_of_callingConvention hentry.2.1 hcc⟩, hct_eq⟩

/-- Direct `SpecsX86.ComputesCT .classicCt EnvModel.linuxAlloc` bridge via `X86.ReachesEffHistInv`. -/
theorem computesCt_linuxAlloc_of_reachesEffHistInv
    {Layout Pub : Type} {Sec Out : Pub → Type}
    (codeLoaded : X86.Memory → Prop) (entry_rip : BitVec 64)
    (f : (p : Pub) → Sec p → Out p) (enc : SpecsX86.FnEncoding Layout Pub Sec Out)
    (abi : SpecsX86.AbiPolicy := .sysv)
    {entryInv : X86.State → Prop}
    (hEntryWf : ∀ s0, entryInv s0 → SpecsX86.WellFormedEntry s0)
    (htotal : enc.TotalOnSecrets .classicCt SpecsX86.EnvModel.linuxAlloc codeLoaded entry_rip entryInv)
    (traceOf : SpecsX86.AllocOracle → SpecsX86.CallEnv → SpecsX86.LinuxVmPub → Layout → Pub →
      List X86.Effect)
    (hHist : ∀ (oracle : SpecsX86.AllocOracle), oracle.Valid →
      ∀ (cenv : SpecsX86.CallEnv) (envPub : SpecsX86.LinuxVmPub) (loc : Layout) (p : Pub),
        enc.validLayout cenv.rsp loc p →
        ∀ (s : Sec p) (s0 : X86.State) (h_ret h_pre : SpecsX86.Heap),
          SpecsX86.CtEntryOk .classicCt codeLoaded entry_rip entryInv cenv s0 →
          SpecsX86.LinuxVmPub.ofState s0 = envPub →
          (cenv.rsp ↦₆₄ cenv.retAddr).holds h_ret →
          (enc.pre loc p s s0).holds h_pre →
          (toGroundHeap h_ret).Disjoint (toGroundHeap h_pre) →
          ((toGroundHeap h_ret).union (toGroundHeap h_pre)).Matches s0.mem →
          ∃ (frozenDom : BitVec 64 → Bool) (ctx P_pre : X86.SepProp)
            (Pstate : X86.State → Prop) (Pstate' : BitVec 64 → X86.State → Prop)
            (P_reg : BitVec 64 → X86Regs → Prop)
            (R_post : BitVec 64 → X86Regs → X86.SepProp),
            (∀ pc' rb', X86.SepNoStop (R_post pc' rb')) ∧
            (∀ a, frozenDom a = true →
              (s0.mem.perm a = some Perm.rx ∨ s0.mem.perm a = some Perm.ro) ∧
              s0.mem.isLazyFree a = false) ∧
            X86.Entails (X86.memPool s0.mem frozenDom) (X86.bupd ctx) ∧
            Pstate s0 ∧
            X86.GroundHoldsAt s0 ((toGroundHeap h_ret).union (toGroundHeap h_pre)) P_pre ∧
            X86.ReachesEffHistInv (SpecsX86.EnvModel.linuxAlloc.step oracle)
              (X86.stepEffects X86.Program.pureMem) (fun _ _ => False) Pstate Pstate' entry_rip
              (X86.sepConj ctx
                (X86.sepConj (X86.regsOwn (X86Regs.ofState s0))
                  (X86.sepConj P_pre
                    (X86.sepConj X86.ctUnboundedCtx (X86.ctTraceOwn [])))))
              (fun pc' =>
                X86.sepExists fun rb' =>
                  X86.sepConj (X86.pure (P_reg pc' rb'))
                    (X86.sepConj (X86.regsOwn rb')
                      (X86.sepConj (R_post pc' rb')
                        (X86.ctTraceOwn (traceOf oracle cenv envPub loc p))))) ∧
            (∀ sf h_post,
              Pstate' sf.rip sf →
              P_reg sf.rip (X86Regs.ofState sf) →
              X86.GroundHoldsAt sf h_post (R_post sf.rip (X86Regs.ofState sf)) →
              sf.rip = cenv.retAddr ∧
              SpecsX86.CallingConventionPreserved s0 sf ∧
              ∃ h_ret' h_spec : AtomSep.GroundHeap,
                h_ret'.Disjoint h_spec ∧
                (h_ret'.union h_spec).Sub h_post ∧
                (cenv.rsp ↦₆₄ cenv.retAddr).holds (ofGroundHeap h_ret') ∧
                (enc.post loc p s (f p s) s0 sf).holds (ofGroundHeap h_spec))) :
    SpecsX86.ComputesCT .classicCt SpecsX86.EnvModel.linuxAlloc codeLoaded entry_rip f enc abi entryInv :=
  ⟨htotal, subroutine_ct_with_linuxAlloc_of_reachesEffHistInv abi codeLoaded entry_rip
    enc.validLayout (enc.toSpec f) hEntryWf traceOf hHist⟩

/-- Lift an `AllocCtExec` segment whose emitted CT trace avoids all breakpoint sites `sites`
    directly into `SpecsX86.DeclassReaches .classicCt .linuxAlloc oracle entryRsp sites splice ... []`. -/
theorem allocCtExec_to_declassReaches_avoiding
    {oracle : SpecsX86.AllocOracle} {entryRsp : BitVec 64}
    {sites : SpecsX86.CutMap} {splice : Bool}
    {s0 s : X86.State} {h_fr h_own : AtomSep.GroundHeap}
    {pc : BitVec 64} {vm : AllocVmPub} {ct ctEnd : List X86.Effect}
    {tr : List X86.Effect}
    {P : X86.State → AtomSep.GroundHeap → Prop}
    {Q : BitVec 64 → AllocVmPub → List X86.Effect → X86.State → AtomSep.GroundHeap → Prop}
    (hinv : AllocVmFrameInv s0 h_fr pc vm ct s tr h_own)
    (hP : P s h_own)
    (hExec : AllocCtExec oracle s0 h_fr pc vm ct P
      (fun pc' vm' ct' sf h_post => ct' = ct ++ ctEnd ∧ Q pc' vm' ct' sf h_post))
    (havoid : traceAvoidsSites sites ctEnd) :
    SpecsX86.DeclassReaches .classicCt SpecsX86.EnvModel.linuxAlloc oracle entryRsp sites splice
      (fun sf tr' =>
        ∃ pc' vm' h_post,
          AllocVmFrameInv s0 h_fr pc' vm' (ct ++ ctEnd) sf tr' h_post ∧
          Q pc' vm' (ct ++ ctEnd) sf h_post)
      [] s tr := by
  have hm := hExec s tr h_own hinv hP
  refine SpecsX86.DeclassReaches.of_modelStepReaches_ctTrace_avoiding hinv.ct_eq havoid
    (fun sf tr' ⟨_, _, _, hinv', _⟩ => hinv'.ct_eq)
    (hm.mono fun sf tr' ⟨pc', vm', ct', h_post, hinv', hct', hq⟩ => by
      subst hct'
      exact ⟨pc', vm', h_post, hinv', hq⟩)

/-- Single-branch `SpecsX86.ComputesCTDeclass .classicCt EnvModel.linuxAlloc` adequacy bridge
    composing a Phase-1 `AllocCtExec` prefix (before a `.branch invert` cut at `cutPc`) and a
    Phase-2 `AllocCtExec` suffix (after the forced or real conditional branch), framing the
    exclusive caller return-address slot `(cenv.rsp ↦₆₄ cenv.retAddr)` automatically. -/
theorem computesCtDeclass_linuxAlloc_of_single_branch_alloc
    {Layout Pub : Type} {Sec Out : Pub → Type}
    (codeLoaded : X86.Memory → Prop) (entry_rip : BitVec 64)
    (f : (p : Pub) → Sec p → Out p)
    (bOf : (p : Pub) → Sec p → Bool)
    (enc : SpecsX86.FnEncoding Layout Pub Sec Out)
    (cutPc : BitVec 64) (invert : Bool)
    (abi : SpecsX86.AbiPolicy := .sysv)
    {entryInv : X86.State → Prop}
    (hEntryWf : ∀ s0, entryInv s0 → SpecsX86.WellFormedEntry s0)
    (htotal : enc.TotalOnSecrets .classicCt SpecsX86.EnvModel.linuxAlloc codeLoaded entry_rip entryInv)
    (t1Of : SpecsX86.AllocOracle → SpecsX86.CallEnv → SpecsX86.LinuxVmPub → Layout → Pub →
      List X86.Effect)
    (vm1Of : SpecsX86.AllocOracle → SpecsX86.CallEnv → SpecsX86.LinuxVmPub → Layout → Pub →
      AllocVmPub)
    (t2Of : SpecsX86.AllocOracle → SpecsX86.CallEnv → SpecsX86.LinuxVmPub → Layout → Pub → Bool →
      List X86.Effect)
    (Mid : SpecsX86.AllocOracle → SpecsX86.CallEnv → SpecsX86.LinuxVmPub → Layout →
      (p : Pub) → Sec p → X86.State → X86.State → AtomSep.GroundHeap → Prop)
    (ht1_avoid : ∀ oracle cenv envPub loc p,
      traceAvoidsSites [(cutPc, .branch invert)] (t1Of oracle cenv envPub loc p))
    (ht2_avoid : ∀ oracle cenv envPub loc p b,
      traceAvoidsSites [(cutPc, .branch invert)] (t2Of oracle cenv envPub loc p b))
    (hPhase1 : ∀ (oracle : SpecsX86.AllocOracle), oracle.Valid →
      ∀ (cenv : SpecsX86.CallEnv) (envPub : SpecsX86.LinuxVmPub) (loc : Layout) (p : Pub),
        enc.validLayout cenv.rsp loc p →
        ∀ (s : Sec p) (R : SpecsX86.SepProp) (s0 : X86.State) (h_ret h_pre h_fr : SpecsX86.Heap),
          SpecsX86.CtEntryOk .classicCt codeLoaded entry_rip entryInv cenv s0 →
          SpecsX86.LinuxVmPub.ofState s0 = envPub →
          (cenv.rsp ↦₆₄ cenv.retAddr).holds h_ret →
          (enc.pre loc p s s0).holds h_pre →
          R.holds h_fr →
          (toGroundHeap h_ret).Disjoint (toGroundHeap h_pre) →
          ((toGroundHeap h_ret).union (toGroundHeap h_pre)).Disjoint (toGroundHeap h_fr) →
          (((toGroundHeap h_ret).union (toGroundHeap h_pre)).union (toGroundHeap h_fr)).Matches s0.mem →
          AllocCtExec oracle s0 (toGroundHeap h_fr) entry_rip
            (AllocVmPub.ofLinuxVmPub envPub) []
            (fun st h_own => st = s0 ∧ h_own = (toGroundHeap h_ret).union (toGroundHeap h_pre))
            (fun pc' vm' ct' s1 h1 =>
              pc' = cutPc ∧
              vm' = vm1Of oracle cenv envPub loc p ∧
              ct' = t1Of oracle cenv envPub loc p ∧
              (∃ inst insnLen actual nextRip takenTarget,
                X86.Program.pureMem.fetchMem s1.mem cutPc = some (inst, insnLen) ∧
                SpecsX86.condBranchInfo? s1 inst insnLen = some (actual, nextRip, takenTarget) ∧
                actual = (bOf p s != invert)) ∧
              Mid oracle cenv envPub loc p s s0 s1 h1))
    (hPhase2 : ∀ (oracle : SpecsX86.AllocOracle), oracle.Valid →
      ∀ (cenv : SpecsX86.CallEnv) (envPub : SpecsX86.LinuxVmPub) (loc : Layout) (p : Pub),
        enc.validLayout cenv.rsp loc p →
        ∀ (b : Bool), (∃ s : Sec p, bOf p s = b) →
        ∀ (s : Sec p) (R : SpecsX86.SepProp) (s0 s1 : X86.State) (h1 : AtomSep.GroundHeap)
          (h_fr : SpecsX86.Heap) (inst : Instr) (insnLen : Nat) (actual : Bool)
          (nextRip takenTarget : BitVec 64),
          SpecsX86.CtEntryOk .classicCt codeLoaded entry_rip entryInv cenv s0 →
          SpecsX86.LinuxVmPub.ofState s0 = envPub →
          R.holds h_fr →
          Mid oracle cenv envPub loc p s s0 s1 h1 →
          s1.status = .Running →
          s1.rip = cutPc →
          X86.Program.pureMem.fetchMem s1.mem cutPc = some (inst, insnLen) →
          SpecsX86.condBranchInfo? s1 inst insnLen = some (actual, nextRip, takenTarget) →
          actual = (bOf p s != invert) →
          let taken := b != invert
          let st_after := s1.setRip (if taken then takenTarget else nextRip)
          let tCut : List X86.Effect := [.pc cutPc, .branch taken]
          AllocCtExec oracle s0 (toGroundHeap h_fr) st_after.rip
            (vm1Of oracle cenv envPub loc p)
            (t1Of oracle cenv envPub loc p ++ tCut)
            (fun st h_own => st = st_after ∧ h_own = h1)
            (fun pc' _ ct' sf h_post =>
              pc' = cenv.retAddr ∧
              ct' = (t1Of oracle cenv envPub loc p ++ tCut) ++ t2Of oracle cenv envPub loc p b ∧
              SpecsX86.CallingConventionPreserved s0 sf ∧
              (bOf p s = b →
                ∃ h_ret' h_spec : AtomSep.GroundHeap,
                  h_ret'.Disjoint h_spec ∧
                  (h_ret'.union h_spec).Sub h_post ∧
                  (cenv.rsp ↦₆₄ cenv.retAddr).holds (ofGroundHeap h_ret') ∧
                  (enc.post loc p s (f p s) s0 sf).holds (ofGroundHeap h_spec)))) :
    SpecsX86.ComputesCTDeclass .classicCt SpecsX86.EnvModel.linuxAlloc codeLoaded entry_rip f
      (fun p s => [.bit (bOf p s)]) enc abi entryInv := by
  refine ⟨htotal, [(cutPc, .branch invert)], ?_⟩
  intro oracle horacle cenv envPub loc p hvloc vs ⟨sWit, hvs⟩
  change SpecsX86.AllocOracle at oracle
  change oracle.Valid at horacle
  change SpecsX86.LinuxVmPub at envPub
  subst hvs
  let b : Bool := bOf p sWit
  have hb : ∃ s : Sec p, bOf p s = b := ⟨sWit, rfl⟩
  let taken : Bool := b != invert
  let tCut : List X86.Effect := [.pc cutPc, .branch taken]
  let fullTrace : List X86.Effect :=
    (t1Of oracle cenv envPub loc p ++ tCut) ++ t2Of oracle cenv envPub loc p b
  refine ⟨fullTrace, ⟨cenv.fsBase, cenv.gsBase, false, cenv.mxcsrCtrl⟩, .Running, ?_⟩
  have hrun_both : ∀ (splice : Bool) (s : Sec p) (R : SpecsX86.SepProp) (s0 : X86.State),
      (splice = false → bOf p s = b) →
      SpecsX86.CtEntryOk .classicCt codeLoaded entry_rip entryInv cenv s0 →
      SpecsX86.LinuxVmPub.ofState s0 = envPub →
      (s0.mem ⊨ (cenv.rsp ↦₆₄ cenv.retAddr) ∗ enc.pre loc p s s0 ∗ R) →
      SpecsX86.DeclassReaches .classicCt SpecsX86.EnvModel.linuxAlloc oracle cenv.rsp
        [(cutPc, .branch invert)] splice
        (fun sf tr =>
          (if splice then SpecsX86.SubroutineStop cenv.retAddr s0 sf
           else SpecsX86.SubroutineOutcomeWith abi (enc.toSpec f) cenv.retAddr (loc, ⟨p, s⟩) R s0 sf) ∧
          sf.status = .Running ∧
          (SpecsX86.Returned cenv.retAddr s0 sf →
            SpecsX86.LeakageModel.classicCt.Exit s0 sf ∧
              SpecsX86.ExitEnv.ofState sf = ⟨cenv.fsBase, cenv.gsBase, false, cenv.mxcsrCtrl⟩) ∧
          AsmCore.ctTrace? tr = some fullTrace)
        [.bit b] s0 [] := by
    intro splice s R s0 hbleq hentry hpub hsep
    obtain ⟨h_ret, h_pre, h_fr, hret_holds, hpre_holds, hfr_holds, hd_rp, hd_rp_fr, hm_all⟩ :=
      split_entry_ret_pre_fr hsep
    have hwf := hEntryWf s0 hentry.2.2.2.1
    have hinv0 : AllocVmFrameInv s0 (toGroundHeap h_fr) entry_rip
        (AllocVmPub.ofLinuxVmPub envPub) [] s0 [] ((toGroundHeap h_ret).union (toGroundHeap h_pre)) :=
      { running := hentry.1.2.1
        rip_eq := hentry.1.1
        vm_eq := by rw [AllocVmPub.ofState_eq_ofLinuxVmPub, hpub]
        ct_eq := rfl
        keepsFrozen := keepsFrozen_refl s0.mem
        userVa := hwf.1
        sigInv := wellFormedEntry_hsig hwf
        fsBase_eq := rfl
        gsBase_eq := rfl
        disjoint_fr := hd_rp_fr
        matches_mem := hm_all }
    have hp1 := hPhase1 oracle horacle cenv envPub loc p hvloc s R s0 h_ret h_pre h_fr
      hentry hpub hret_holds hpre_holds hfr_holds hd_rp hd_rp_fr hm_all
    have hp1' : AllocCtExec oracle s0 (toGroundHeap h_fr) entry_rip (AllocVmPub.ofLinuxVmPub envPub) []
        (fun st h => st = s0 ∧ h = (toGroundHeap h_ret).union (toGroundHeap h_pre))
        (fun pc' vm' ct' s1 h1 =>
          ct' = [] ++ t1Of oracle cenv envPub loc p ∧
          pc' = cutPc ∧
          vm' = vm1Of oracle cenv envPub loc p ∧
          (∃ inst insnLen actual nextRip takenTarget,
            X86.Program.pureMem.fetchMem s1.mem cutPc = some (inst, insnLen) ∧
            SpecsX86.condBranchInfo? s1 inst insnLen = some (actual, nextRip, takenTarget) ∧
            actual = (bOf p s != invert)) ∧
          Mid oracle cenv envPub loc p s s0 s1 h1) :=
      AllocCtExecFor.conseq (fun _ _ _ _ h => h) hp1
        fun _ _ _ _ _ _ _ ⟨hpc, hvm, hct, hbr, hmid⟩ => ⟨by simpa using hct, hpc, hvm, hbr, hmid⟩
    have hd1 := allocCtExec_to_declassReaches_avoiding (entryRsp := cenv.rsp) (splice := splice)
      (sites := [(cutPc, .branch invert)]) hinv0 ⟨rfl, rfl⟩ hp1'
      (ht1_avoid oracle cenv envPub loc p)
    refine hd1.bind fun s1 tr1 ⟨pc1, vm1, h1, hinv1, hpc1, hvm1,
        ⟨inst, insnLen, actual, nextRip, takenTarget, hfetch1, hbr1, hact1⟩, hmid1⟩ => ?_
    rcases hpc1.symm with rfl
    rcases hvm1.symm with rfl
    have hcut_eq : SpecsX86.CutMap.lookup [(cutPc, SpecsX86.CutTarget.branch invert)] cutPc =
        some (.branch invert) := by
      simp [SpecsX86.CutMap.lookup]
    refine SpecsX86.DeclassReaches.branchCut hinv1.running hinv1.rip_eq hcut_eq hfetch1 hbr1
      (fun hsf => by rw [hact1, hbleq hsf]) ?_
    let st_after := s1.setRip (if taken then takenTarget else nextRip)
    have hct_cut : AsmCore.ctTrace? (SpecsX86.forcedBranchEffects .classicCt s1 taken) = some tCut := by
      simp only [SpecsX86.forcedBranchEffects, hinv1.rip_eq, tCut]; rfl
    have hinv_after : AllocVmFrameInv s0 (toGroundHeap h_fr) st_after.rip
        (vm1Of oracle cenv envPub loc p)
        (t1Of oracle cenv envPub loc p ++ tCut)
        st_after (tr1 ++ SpecsX86.forcedBranchEffects .classicCt s1 taken) h1 :=
      { running := hinv1.running
        rip_eq := rfl
        vm_eq := hinv1.vm_eq
        ct_eq := by
          have h1ct : AsmCore.ctTrace? tr1 = some (t1Of oracle cenv envPub loc p) := by
            simpa using hinv1.ct_eq
          exact ctTrace?_append_some h1ct hct_cut
        keepsFrozen := hinv1.keepsFrozen
        userVa := hinv1.userVa
        sigInv := hinv1.sigInv
        fsBase_eq := hinv1.fsBase_eq
        gsBase_eq := hinv1.gsBase_eq
        disjoint_fr := hinv1.disjoint_fr
        matches_mem := hinv1.matches_mem }
    have hp2 := hPhase2 oracle horacle cenv envPub loc p hvloc b hb s R s0 s1 h1 h_fr
      inst insnLen actual nextRip takenTarget hentry hpub hfr_holds hmid1
      hinv1.running hinv1.rip_eq hfetch1 hbr1 hact1
    have hp2' : AllocCtExec oracle s0 (toGroundHeap h_fr) st_after.rip
        (vm1Of oracle cenv envPub loc p) (t1Of oracle cenv envPub loc p ++ tCut)
        (fun st h => st = st_after ∧ h = h1)
        (fun pc' _vm' ct' sf h_post =>
          ct' = (t1Of oracle cenv envPub loc p ++ tCut) ++ t2Of oracle cenv envPub loc p b ∧
          pc' = cenv.retAddr ∧
          SpecsX86.CallingConventionPreserved s0 sf ∧
          (bOf p s = b →
            ∃ h_ret' h_spec : AtomSep.GroundHeap,
              h_ret'.Disjoint h_spec ∧
              (h_ret'.union h_spec).Sub h_post ∧
              (cenv.rsp ↦₆₄ cenv.retAddr).holds (ofGroundHeap h_ret') ∧
              (enc.post loc p s (f p s) s0 sf).holds (ofGroundHeap h_spec))) :=
      AllocCtExecFor.conseq (fun _ _ _ _ h => h) hp2
        fun _ _ _ _ _ _ _ ⟨hpc, hct, hcc, hpost⟩ => ⟨hct, hpc, hcc, hpost⟩
    have hd2 := allocCtExec_to_declassReaches_avoiding (entryRsp := cenv.rsp) (splice := splice)
      (sites := [(cutPc, .branch invert)]) hinv_after ⟨rfl, rfl⟩ hp2'
      (ht2_avoid oracle cenv envPub loc p b)
    refine hd2.mono fun sf tr' ⟨pc', _, h_post, hinv', hpc_ret, hcc, hpost_real⟩ => ?_
    have hrsp_eq : s0.readReg64 .rsp = cenv.rsp := congrArg SpecsX86.CallEnv.rsp hentry.2.1
    have hret_ok : SpecsX86.Returned cenv.retAddr s0 sf :=
      ⟨hinv'.rip_eq.trans hpc_ret, hcc.1, hinv'.running⟩
    refine ⟨?_, hinv'.running, fun _ => ⟨trivial, exitEnv_of_callingConvention hentry.2.1 hcc⟩, hinv'.ct_eq⟩
    cases splice with
    | true => exact Or.inl hret_ok
    | false =>
      obtain ⟨h_ret', h_spec, hd_rs, hsub_rs, hret'_holds, hspec_holds⟩ := hpost_real (hbleq rfl)
      have hsat_post := combine_exit_ret_spec_fr hrsp_eq hfr_holds hinv'.disjoint_fr
        hinv'.matches_mem hd_rs hsub_rs hret'_holds hspec_holds
      exact Or.inl ⟨hret_ok, ⟨hcc, abiPolicyPreserved_of_sysv abi s0 sf⟩, hsat_post⟩
  refine ⟨fun s R st hleak hentry hpub hsep => ?_, fun s₀ R₀ st₀ hentry hpub hsep => ?_⟩
  · have hbeq : bOf p s = b := by
      have h1 := List.cons.inj hleak
      exact SpecsX86.Declass.bit.inj h1.1
    simpa only [b, Bool.false_eq_true, ↓reduceIte] using
      hrun_both false s R st (fun _ => hbeq) hentry hpub hsep
  · simpa only [b, ↓reduceIte] using
      hrun_both true s₀ R₀ st₀ (fun h => by cases h) hentry hpub hsep

/-- Generalized `SpecsX86.FnEncoding.TotalOnSecrets` automation for `SpecsX86.EnvModel.linuxAlloc`
    with an arbitrary `(mem.perm, os)`-invariant `entryInv : X86.State → Prop` (for example,
    `WellFormedEntry s ∧ s.os.physMemAvail ≥ 16384 ∧ ...`), discharging all three conjuncts cleanly
    via metadata-preserving `patchRwBytesOnlyList` with automatic SysV return-slot patching at
    `[rsp, rsp + 8)`. -/
theorem totalOnSecrets_linuxAlloc_of_patchRw_inv
    {Layout Pub : Type} {Sec Out : Pub → Type}
    {codeLoaded : X86.Memory → Prop} {entry_rip : BitVec 64}
    {enc : SpecsX86.FnEncoding Layout Pub Sec Out}
    {entryInv : X86.State → Prop}
    (hInv_perm_os : ∀ s1 s2 : X86.State,
      s2.mem.perm = s1.mem.perm → s2.os = s1.os → entryInv s1 → entryInv s2)
    (hcode_patch : ∀ m patches, codeLoaded m → codeLoaded (patchRwBytesOnlyList m patches))
    (mkLayout : Pub → BitVec 64 × Layout)
    (hlayout_ok : ∀ p : Pub,
      ((mkLayout p).1 &&& 0xF#64) = 8#64 ∧ enc.validLayout (mkLayout p).1 (mkLayout p).2 p)
    (baseMem : BitVec 64 → Layout → Pub → X86.Memory)
    (baseOs : BitVec 64 → Layout → Pub → LinuxOsState)
    (baseFs baseGs : BitVec 64 → Layout → Pub → BitVec 64)
    (mkRegs : SpecsX86.CallEnv → Layout → (p : Pub) → Sec p → X86.RegFile)
    (mkXmms : SpecsX86.CallEnv → Layout → (p : Pub) → Sec p → X86.XmmRegFile)
    (mkPatches : Layout → (p : Pub) → Sec p → List (BitVec 64 × List (BitVec 8)))
    (hbase_inv : ∀ rsp loc p, (rsp &&& 0xF#64) = 8#64 → enc.validLayout rsp loc p →
      entryInv { mem := baseMem rsp loc p, os := baseOs rsp loc p } ∧
      codeLoaded (baseMem rsp loc p) ∧
      (∀ i, i < 8 →
        (baseMem rsp loc p).perm (rsp + BitVec.ofNat 64 i) = some Perm.rw ∧
        (baseMem rsp loc p).isLazyFree (rsp + BitVec.ofNat 64 i) = false))
    (hmkRegs_rsp : ∀ cenv loc p s, (mkRegs cenv loc p s).get .rsp = cenv.rsp)
    (hpatches_disj_ret : ∀ rsp loc p s a bs,
      enc.validLayout rsp loc p →
      (a, bs) ∈ mkPatches loc p s →
      ∀ i, i < 8 → ¬ ((rsp + BitVec.ofNat 64 i) - a).toNat < bs.length)
    (hbase_pre : ∀ rsp loc p retAddr mxcsrCtrl (s : Sec p),
      (rsp &&& 0xF#64) = 8#64 → enc.validLayout rsp loc p →
      (mxcsrCtrl &&& SpecsX86.mxcsrCtrlMask) = mxcsrCtrl →
      let cenv : SpecsX86.CallEnv :=
        ⟨rsp, retAddr, baseFs rsp loc p, baseGs rsp loc p, mxcsrCtrl, .baseline⟩
      let s0 : X86.State :=
        { regs := mkRegs cenv loc p s
          xmms := mkXmms cenv loc p s
          rip := entry_rip
          rflags := RFlags.zero
          mxcsr := mxcsrCtrl
          fsBase := baseFs rsp loc p
          gsBase := baseGs rsp loc p
          mem := patchRwBytesOnlyList (baseMem rsp loc p)
                   ((rsp, AsmCore.leBytes64 retAddr) :: mkPatches loc p s)
          os := baseOs rsp loc p }
      ∃ R : SpecsX86.SepProp, s0.mem ⊨ (rsp ↦₆₄ retAddr) ∗ enc.pre loc p s s0 ∗ R)
    (hfiber : ∀ cenv loc p (s₁ : Sec p) (R₁ : SpecsX86.SepProp) (s0₁ : X86.State) (s₂ : Sec p),
      enc.validLayout cenv.rsp loc p →
      SpecsX86.CtEntryOk .classicCt codeLoaded entry_rip entryInv cenv s0₁ →
      (s0₁.mem ⊨ (cenv.rsp ↦₆₄ cenv.retAddr) ∗ enc.pre loc p s₁ s0₁ ∗ R₁) →
      let s0₂ : X86.State :=
        { s0₁ with
          regs := mkRegs cenv loc p s₂
          xmms := mkXmms cenv loc p s₂
          mem := patchRwBytesOnlyList s0₁.mem (mkPatches loc p s₂) }
      ∃ R₂ : SpecsX86.SepProp, s0₂.mem ⊨ (cenv.rsp ↦₆₄ cenv.retAddr) ∗ enc.pre loc p s₂ s0₂ ∗ R₂)
    (hpubNe : Nonempty Pub := by infer_instance)
    (hsecNe : ∀ p : Pub, Nonempty (Sec p) := by intro _; infer_instance) :
    enc.TotalOnSecrets .classicCt SpecsX86.EnvModel.linuxAlloc codeLoaded entry_rip entryInv := by
  have hread64_patches_untouched : ∀ (m : X86.Memory) (rsp : BitVec 64)
      (ps : List (BitVec 64 × List (BitVec 8))),
      (∀ a bs, (a, bs) ∈ ps → ∀ i, i < 8 → ¬ ((rsp + BitVec.ofNat 64 i) - a).toNat < bs.length) →
      (patchRwBytesOnlyList m ps).read64 rsp = m.read64 rsp := by
    intro m rsp ps hdisj
    induction ps generalizing m with
    | nil => rfl
    | cons p rest ih =>
      have hfold : patchRwBytesOnlyList m (p :: rest) =
          patchRwBytesOnlyList (patchRwBytesOnly m p.1 p.2) rest := rfl
      rw [hfold, ih (patchRwBytesOnly m p.1 p.2) (fun a bs hm => hdisj a bs (List.mem_cons_of_mem p hm))]
      have hp : ∀ i, i < 8 →
          (patchRwBytesOnly m p.1 p.2).read8 (rsp + BitVec.ofNat 64 i) =
            m.read8 (rsp + BitVec.ofNat 64 i) := fun i hi => by
        have hc := patchRwBytesOnly_other (m := m) (hdisj p.1 p.2 List.mem_cons_self i hi)
        simp only [AsmCore.Mem.read8, hc]
      simp only [AsmCore.Mem.read64]
      have h0 := hp 0 (by omega); have h1 := hp 1 (by omega)
      have h2 := hp 2 (by omega); have h3 := hp 3 (by omega)
      have h4 := hp 4 (by omega); have h5 := hp 5 (by omega)
      have h6 := hp 6 (by omega); have h7 := hp 7 (by omega)
      change (patchRwBytesOnly m p.1 p.2).read8 (rsp + BitVec.ofNat 64 7) ++
        (patchRwBytesOnly m p.1 p.2).read8 (rsp + BitVec.ofNat 64 6) ++
        (patchRwBytesOnly m p.1 p.2).read8 (rsp + BitVec.ofNat 64 5) ++
        (patchRwBytesOnly m p.1 p.2).read8 (rsp + BitVec.ofNat 64 4) ++
        (patchRwBytesOnly m p.1 p.2).read8 (rsp + BitVec.ofNat 64 3) ++
        (patchRwBytesOnly m p.1 p.2).read8 (rsp + BitVec.ofNat 64 2) ++
        (patchRwBytesOnly m p.1 p.2).read8 (rsp + BitVec.ofNat 64 1) ++
        (patchRwBytesOnly m p.1 p.2).read8 (rsp + BitVec.ofNat 64 0) =
        m.read8 (rsp + BitVec.ofNat 64 7) ++ m.read8 (rsp + BitVec.ofNat 64 6) ++
        m.read8 (rsp + BitVec.ofNat 64 5) ++ m.read8 (rsp + BitVec.ofNat 64 4) ++
        m.read8 (rsp + BitVec.ofNat 64 3) ++ m.read8 (rsp + BitVec.ofNat 64 2) ++
        m.read8 (rsp + BitVec.ofNat 64 1) ++ m.read8 (rsp + BitVec.ofNat 64 0)
      rw [h0, h1, h2, h3, h4, h5, h6, h7]
  have hvm_patch : ∀ (m : X86.Memory) (os : LinuxOsState) (ps : List (BitVec 64 × List (BitVec 8)))
      (s1 s2 : X86.State), s1.mem = patchRwBytesOnlyList m ps → s1.os = os →
      s2.mem = m → s2.os = os → SpecsX86.LinuxVmPub.ofState s1 = SpecsX86.LinuxVmPub.ofState s2 := by
    intro m os ps s1 s2 hm1 ho1 hm2 ho2
    unfold SpecsX86.LinuxVmPub.ofState
    rw [hm1, ho1, hm2, ho2]
    congr 1
    · funext a; exact patchRwBytesOnlyList_perm m ps a
    · funext a; exact patchRwBytesOnlyList_isAnon m ps a
    · funext a; exact patchRwBytesOnlyList_isLazyFree m ps a
  refine ⟨hpubNe, hsecNe, linuxAlloc_valid_nonempty, fun p => ⟨(mkLayout p).1, (mkLayout p).2, hlayout_ok p⟩, ?_, ?_⟩
  · intro rsp loc p hrsp hvl
    obtain ⟨hinvRef, hcode0, hrwRet⟩ := hbase_inv rsp loc p hrsp hvl
    let sRef : X86.State := { mem := baseMem rsp loc p, os := baseOs rsp loc p }
    refine ⟨baseFs rsp loc p, baseGs rsp loc p, .baseline, SpecsX86.LinuxVmPub.ofState sRef,
      by decide, fun retAddr mxcsrCtrl hmx s => ?_⟩
    let cenv : SpecsX86.CallEnv :=
      ⟨rsp, retAddr, baseFs rsp loc p, baseGs rsp loc p, mxcsrCtrl, .baseline⟩
    let s0 : X86.State :=
      { regs := mkRegs cenv loc p s
        xmms := mkXmms cenv loc p s
        rip := entry_rip
        rflags := RFlags.zero
        mxcsr := mxcsrCtrl
        fsBase := baseFs rsp loc p
        gsBase := baseGs rsp loc p
        mem := patchRwBytesOnlyList (baseMem rsp loc p)
                 ((rsp, AsmCore.leBytes64 retAddr) :: mkPatches loc p s)
        os := baseOs rsp loc p }
    obtain ⟨R, hsat⟩ := hbase_pre rsp loc p retAddr mxcsrCtrl s hrsp hvl hmx
    have hmx_res : (mxcsrCtrl &&& SpecsX86.mxcsrReservedMask) = 0#32 := by
      have hmask : (mxcsrCtrl &&& 0x0000FFC0#32) &&& 0xFFFF0000#32 = 0#32 := by
        rw [BitVec.and_assoc]; change mxcsrCtrl &&& 0#32 = 0#32; exact BitVec.and_zero
      change mxcsrCtrl &&& 0xFFFF0000#32 = 0#32
      have h1 : mxcsrCtrl &&& 0x0000FFC0#32 = mxcsrCtrl := hmx
      rw [← h1]; exact hmask
    have hsysv : SpecsX86.SysvEntry s0 entry_rip := by
      refine ⟨rfl, rfl, ?_, rfl, hmx_res⟩
      simp [CpuState.readReg64, s0, hmkRegs_rsp, cenv, hrsp]
    have hret_read : s0.mem.read64 rsp = retAddr := by
      have hfold : s0.mem = patchRwBytesOnlyList
          (patchRwBytesOnly (baseMem rsp loc p) rsp (AsmCore.leBytes64 retAddr))
          (mkPatches loc p s) := rfl
      rw [hfold, hread64_patches_untouched _ rsp (mkPatches loc p s)
            (fun a bs hm => hpatches_disj_ret rsp loc p s a bs hvl hm)]
      exact patchRwBytesOnly_read64_self hrwRet
    have hcenv : SpecsX86.CallEnv.ofState s0 = cenv := by
      simp only [SpecsX86.CallEnv.ofState, CpuState.readReg64, s0, hmkRegs_rsp, cenv]
      rw [hret_read, hmx]
    have hperm0 : s0.mem.perm = sRef.mem.perm := funext (patchRwBytesOnlyList_perm _ _)
    have hvm0 : SpecsX86.LinuxVmPub.ofState s0 = SpecsX86.LinuxVmPub.ofState sRef :=
      hvm_patch (baseMem rsp loc p) (baseOs rsp loc p) _ s0 sRef rfl rfl rfl rfl
    exact ⟨s0, R, ⟨hsysv, hcenv, trivial, hInv_perm_os sRef s0 hperm0 rfl hinvRef, hcode_patch _ _ hcode0⟩,
      hvm0, hsat⟩
  · intro cenv envPub loc p s₁ R₁ s0₁ hvl hentry₁ hpub₁ hsat₁ s₂
    obtain ⟨hsysv₁, hcenv₁, _, hinv₁, hcode₁⟩ := hentry₁
    let s0₂ : X86.State :=
      { s0₁ with
        regs := mkRegs cenv loc p s₂
        xmms := mkXmms cenv loc p s₂
        mem := patchRwBytesOnlyList s0₁.mem (mkPatches loc p s₂) }
    obtain ⟨R₂, hsat₂⟩ := hfiber cenv loc p s₁ R₁ s0₁ s₂ hvl
      ⟨hsysv₁, hcenv₁, trivial, hinv₁, hcode₁⟩ hsat₁
    have hrsp₁ : s0₁.readReg64 .rsp = cenv.rsp := congrArg SpecsX86.CallEnv.rsp hcenv₁
    have hret₁ : s0₁.mem.read64 cenv.rsp = cenv.retAddr := by
      have h := congrArg SpecsX86.CallEnv.retAddr hcenv₁
      simpa [SpecsX86.CallEnv.ofState, hrsp₁] using h
    have hsysv₂ : SpecsX86.SysvEntry s0₂ entry_rip := by
      refine ⟨hsysv₁.1, hsysv₁.2.1, ?_, hsysv₁.2.2.2.1, hsysv₁.2.2.2.2⟩
      simp only [CpuState.readReg64, s0₂, hmkRegs_rsp]
      simpa [hrsp₁] using hsysv₁.2.2.1
    have hcenv₂ : SpecsX86.CallEnv.ofState s0₂ = cenv := by
      have hfs₁ : s0₁.fsBase = cenv.fsBase := congrArg SpecsX86.CallEnv.fsBase hcenv₁
      have hgs₁ : s0₁.gsBase = cenv.gsBase := congrArg SpecsX86.CallEnv.gsBase hcenv₁
      have hmx₁ : (s0₁.mxcsr &&& SpecsX86.mxcsrCtrlMask) = cenv.mxcsrCtrl :=
        congrArg SpecsX86.CallEnv.mxcsrCtrl hcenv₁
      have hcpu₁ : s0₁.cpu = cenv.cpu := congrArg SpecsX86.CallEnv.cpu hcenv₁
      simp only [SpecsX86.CallEnv.ofState, CpuState.readReg64, s0₂, hmkRegs_rsp]
      rw [hread64_patches_untouched s0₁.mem cenv.rsp (mkPatches loc p s₂)
            (fun a bs hm => hpatches_disj_ret cenv.rsp loc p s₂ a bs hvl hm),
          hret₁, hfs₁, hgs₁, hmx₁, hcpu₁]
    have hperm₂ : s0₂.mem.perm = s0₁.mem.perm := funext (patchRwBytesOnlyList_perm _ _)
    have hvm₂ : SpecsX86.LinuxVmPub.ofState s0₂ = SpecsX86.LinuxVmPub.ofState s0₁ :=
      hvm_patch s0₁.mem s0₁.os (mkPatches loc p s₂) s0₂ s0₁ rfl rfl rfl rfl
    exact ⟨s0₂, R₂, ⟨hsysv₂, hcenv₂, trivial, hInv_perm_os s0₁ s0₂ hperm₂ rfl hinv₁, hcode_patch _ _ hcode₁⟩,
      hvm₂.trans hpub₁, hsat₂⟩

/-- Reusable `SpecsX86.FnEncoding.TotalOnSecrets` automation for `SpecsX86.EnvModel.linuxAlloc`
    specialized to `SpecsX86.WellFormedEntry`. -/
theorem totalOnSecrets_linuxAlloc_of_patchRw
    {Layout Pub : Type} {Sec Out : Pub → Type}
    {codeLoaded : X86.Memory → Prop} {entry_rip : BitVec 64}
    {enc : SpecsX86.FnEncoding Layout Pub Sec Out}
    (hcode_patch : ∀ m patches, codeLoaded m → codeLoaded (patchRwBytesOnlyList m patches))
    (mkLayout : Pub → BitVec 64 × Layout)
    (hlayout_ok : ∀ p : Pub,
      ((mkLayout p).1 &&& 0xF#64) = 8#64 ∧ enc.validLayout (mkLayout p).1 (mkLayout p).2 p)
    (baseMem : BitVec 64 → Layout → Pub → X86.Memory)
    (baseOs : BitVec 64 → Layout → Pub → LinuxOsState)
    (baseFs baseGs : BitVec 64 → Layout → Pub → BitVec 64)
    (mkRegs : SpecsX86.CallEnv → Layout → (p : Pub) → Sec p → X86.RegFile)
    (mkXmms : SpecsX86.CallEnv → Layout → (p : Pub) → Sec p → X86.XmmRegFile)
    (mkPatches : Layout → (p : Pub) → Sec p → List (BitVec 64 × List (BitVec 8)))
    (hbase_wf : ∀ rsp loc p, (rsp &&& 0xF#64) = 8#64 → enc.validLayout rsp loc p →
      SpecsX86.UserVaMapped (baseMem rsp loc p) ∧
      ((baseOs rsp loc p).sigPending &&& ~~~(baseOs rsp loc p).sigMask) = 0#64 ∧
      ((baseOs rsp loc p).sigPending &&& ~~~AsmCore.SIGABRT_MASK) = 0#64 ∧
      (baseOs rsp loc p).rlimits.rlimAs = none ∧
      (baseOs rsp loc p).rlimits.rlimData = none ∧
      (baseOs rsp loc p).rlimits.rlimFsize = none ∧
      codeLoaded (baseMem rsp loc p) ∧
      (∀ i, i < 8 →
        (baseMem rsp loc p).perm (rsp + BitVec.ofNat 64 i) = some Perm.rw ∧
        (baseMem rsp loc p).isLazyFree (rsp + BitVec.ofNat 64 i) = false))
    (hmkRegs_rsp : ∀ cenv loc p s, (mkRegs cenv loc p s).get .rsp = cenv.rsp)
    (hpatches_disj_ret : ∀ rsp loc p s a bs,
      enc.validLayout rsp loc p →
      (a, bs) ∈ mkPatches loc p s →
      ∀ i, i < 8 → ¬ ((rsp + BitVec.ofNat 64 i) - a).toNat < bs.length)
    (hbase_pre : ∀ rsp loc p retAddr mxcsrCtrl (s : Sec p),
      (rsp &&& 0xF#64) = 8#64 → enc.validLayout rsp loc p →
      (mxcsrCtrl &&& SpecsX86.mxcsrCtrlMask) = mxcsrCtrl →
      let cenv : SpecsX86.CallEnv :=
        ⟨rsp, retAddr, baseFs rsp loc p, baseGs rsp loc p, mxcsrCtrl, .baseline⟩
      let s0 : X86.State :=
        { regs := mkRegs cenv loc p s
          xmms := mkXmms cenv loc p s
          rip := entry_rip
          rflags := RFlags.zero
          mxcsr := mxcsrCtrl
          fsBase := baseFs rsp loc p
          gsBase := baseGs rsp loc p
          mem := patchRwBytesOnlyList (baseMem rsp loc p)
                   ((rsp, AsmCore.leBytes64 retAddr) :: mkPatches loc p s)
          os := baseOs rsp loc p }
      ∃ R : SpecsX86.SepProp, s0.mem ⊨ (rsp ↦₆₄ retAddr) ∗ enc.pre loc p s s0 ∗ R)
    (hfiber : ∀ cenv loc p (s₁ : Sec p) (R₁ : SpecsX86.SepProp) (s0₁ : X86.State) (s₂ : Sec p),
      enc.validLayout cenv.rsp loc p →
      SpecsX86.CtEntryOk .classicCt codeLoaded entry_rip SpecsX86.WellFormedEntry cenv s0₁ →
      (s0₁.mem ⊨ (cenv.rsp ↦₆₄ cenv.retAddr) ∗ enc.pre loc p s₁ s0₁ ∗ R₁) →
      let s0₂ : X86.State :=
        { s0₁ with
          regs := mkRegs cenv loc p s₂
          xmms := mkXmms cenv loc p s₂
          mem := patchRwBytesOnlyList s0₁.mem (mkPatches loc p s₂) }
      ∃ R₂ : SpecsX86.SepProp, s0₂.mem ⊨ (cenv.rsp ↦₆₄ cenv.retAddr) ∗ enc.pre loc p s₂ s0₂ ∗ R₂)
    (hpubNe : Nonempty Pub := by infer_instance)
    (hsecNe : ∀ p : Pub, Nonempty (Sec p) := by intro _; infer_instance) :
    enc.TotalOnSecrets .classicCt SpecsX86.EnvModel.linuxAlloc codeLoaded entry_rip
      SpecsX86.WellFormedEntry :=
  totalOnSecrets_linuxAlloc_of_patchRw_inv
    (fun s1 s2 hperm hos ⟨hva, hsig, hrlim⟩ =>
      ⟨fun a hm => hva a (by rw [← congrFun hperm a]; exact hm),
       by simpa only [SpecsX86.SigStateInv, CpuState.sigPending, CpuState.sigMask, hos] using hsig,
       by rw [hos]; exact hrlim⟩)
    hcode_patch mkLayout hlayout_ok baseMem baseOs baseFs baseGs mkRegs mkXmms mkPatches
    (fun rsp loc p hrsp hvl =>
      let ⟨hva0, hact0, halt0, has0, hdata0, hfsize0, hcode0, hrwRet⟩ := hbase_wf rsp loc p hrsp hvl
      ⟨⟨hva0, ⟨hact0, halt0⟩, ⟨has0, hdata0, hfsize0⟩⟩, hcode0, hrwRet⟩)
    hmkRegs_rsp hpatches_disj_ret hbase_pre hfiber hpubNe hsecNe

/-! ### Unconditional `HasTraceDivergence` Refutations under `EnvModel.linuxAlloc` & `EnvModel.linuxAllocRand` -/

private theorem stepsUntilTrace_implies_done_allocEnv {model : SpecsX86.LeakageModel}
    {envM : SpecsX86.EnvModel} {oracle : envM.Oracle} {retAddr : BitVec 64} {st0 : X86.State}
    {done : X86.State → List X86.Effect → Prop}
    (hhalt_step : ∀ (tr : List X86.Effect) (s : X86.State),
      s.status = .Running → envM.prog.fetchMem s.mem s.rip = none →
      envM.step oracle tr s (s.setStatus .Halted))
    (hdone_stop : ∀ s' tr', done s' tr' → SpecsX86.SubroutineStop retAddr st0 s')
    (hdone_noHalt : ∀ s' tr', s'.status = .Halted → ¬ done s' tr')
    {hist : List X86.Effect} {s sf : X86.State} {tr : List X86.Effect}
    (hU : SpecsX86.StepsUntilTrace model envM oracle
      (SpecsX86.SubroutineStop retAddr st0) hist s sf tr)
    (hR : SpecsX86.ModelStepReaches model envM oracle done s hist)
    (hret_nofetch : SpecsX86.Returned retAddr st0 sf →
      envM.prog.fetchMem sf.mem sf.rip = none) :
    done sf (hist ++ tr) := by
  induction hU with
  | @done _ s hstop =>
    cases hR with
    | here hd => simpa using hd
    | step hrun _ hnext =>
      have hret : SpecsX86.Returned retAddr st0 s := by
        rcases hstop with h | h | ⟨_, h⟩ | h
        · exact h
        · rw [hrun] at h; cases h
        · rw [hrun] at h; cases h
        · rw [hrun] at h; cases h
      have hhalt : SpecsX86.ModelStepReaches model envM oracle done _ _ :=
        hnext _ (hhalt_step _ s hrun (hret_nofetch hret))
      cases hhalt with
      | here hd => exact (hdone_noHalt _ _ rfl hd).elim
      | step hrun' _ _ => cases hrun'
  | step hnot h1 _ ih =>
    cases hR with
    | here hd => exact absurd (hdone_stop _ _ hd) hnot
    | step _ _ hnext =>
      simpa [List.append_assoc] using ih (hnext _ h1) hret_nofetch

private theorem outcome_implies_stop_alloc {abi : SpecsX86.AbiPolicy} {α : Type}
    {spec : SpecsX86.Spec α} {retAddr : BitVec 64} {x : α} {R : SpecsX86.SepProp}
    {s0 sf : X86.State} (h : SpecsX86.SubroutineOutcomeWith abi spec retAddr x R s0 sf) :
    SpecsX86.SubroutineStop retAddr s0 sf := by
  rcases h with ⟨hret, _, _⟩ | ⟨hp, _⟩ | ⟨code, hex, _⟩ | ⟨hoom, _⟩
  · exact Or.inl hret
  · exact Or.inr (Or.inl hp)
  · exact Or.inr (Or.inr (Or.inl ⟨code, hex⟩))
  · exact Or.inr (Or.inr (Or.inr hoom))

private theorem outcome_not_halted_alloc {abi : SpecsX86.AbiPolicy} {α : Type}
    {spec : SpecsX86.Spec α} {retAddr : BitVec 64} {x : α} {R : SpecsX86.SepProp}
    {s0 sf : X86.State} (hhalt : sf.status = .Halted)
    (h : SpecsX86.SubroutineOutcomeWith abi spec retAddr x R s0 sf) : False := by
  rcases outcome_implies_stop_alloc h with ⟨_, _, hr⟩ | hr | ⟨_, hr⟩ | hr <;>
    (rw [hhalt] at hr; cases hr)

/-- Any `SpecsX86.HasTraceDivergence` witness under `EnvModel.linuxAlloc` unconditionally refutes
    `SpecsX86.subroutine_ct_with`. -/
theorem not_subroutine_ct_linuxAlloc_of_hasTraceDivergence {Layout Pub : Type} {Sec : Pub → Type}
    {model : SpecsX86.LeakageModel} {abi : SpecsX86.AbiPolicy}
    {codeLoaded : X86.Memory → Prop} {entry_rip : BitVec 64}
    {validLayout : BitVec 64 → Layout → Pub → Prop}
    {spec : SpecsX86.Spec (Layout × Sigma Sec)} {entryInv : X86.State → Prop}
    (hdiv : SpecsX86.HasTraceDivergence model .linuxAlloc codeLoaded entry_rip validLayout
      (fun loc p s st => spec.pre (loc, ⟨p, s⟩) st) entryInv) :
    ¬ SpecsX86.subroutine_ct_with model .linuxAlloc abi codeLoaded entry_rip validLayout spec entryInv := by
  intro hct
  rcases hdiv with ⟨oracle, cenv, envPub, loc, p, s₁, s₂, R₁, R₂, st₁, st₂, sf₁, sf₂,
    tr₁, tr₂, t₁, t₂, hval, hvl, hok₁, hpub₁, hpre₁, hok₂, hpub₂, hpre₂,
    hU₁, hU₂, hnf₁, hnf₂, ht₁, ht₂, hne⟩
  obtain ⟨trace, _ex, _st, hruns⟩ := hct oracle hval cenv envPub loc p hvl
  have hhalt : ∀ tr s, s.status = .Running → SpecsX86.EnvModel.linuxAlloc.prog.fetchMem s.mem s.rip = none →
      SpecsX86.EnvModel.linuxAlloc.step oracle tr s (s.setStatus .Halted) := fun _ s hrun hnf =>
    ⟨X86.Step.halt_unmapped hrun hnf rfl, fun h => by
      have hnf' : X86.Program.alloc.fetchMem s.mem s.rip = none := hnf
      unfold SpecsX86.isAllocSvc at h; rw [hnf'] at h; cases h⟩
  have hd₁ := stepsUntilTrace_implies_done_allocEnv (envM := .linuxAlloc) (oracle := oracle) hhalt
    (fun _ _ hd => outcome_implies_stop_alloc hd.1)
    (fun _ _ hh hd => outcome_not_halted_alloc hh hd.1)
    hU₁ (hruns s₁ R₁ st₁ hok₁ hpub₁ hpre₁) hnf₁
  have hd₂ := stepsUntilTrace_implies_done_allocEnv (envM := .linuxAlloc) (oracle := oracle) hhalt
    (fun _ _ hd => outcome_implies_stop_alloc hd.1)
    (fun _ _ hh hd => outcome_not_halted_alloc hh hd.1)
    hU₂ (hruns s₂ R₂ st₂ hok₂ hpub₂ hpre₂) hnf₂
  have h1 : some t₁ = some trace := ht₁.symm.trans (by rw [List.nil_append] at hd₁; exact hd₁.2.2.2)
  have h2 : some t₂ = some trace := ht₂.symm.trans (by rw [List.nil_append] at hd₂; exact hd₂.2.2.2)
  exact hne (Option.some.inj (h1.trans h2.symm))

/-- Any `SpecsX86.HasTraceDivergence` witness under `EnvModel.linuxAlloc` unconditionally refutes
    `SpecsX86.ComputesCT`. -/
theorem not_computesCt_linuxAlloc_of_hasTraceDivergence {Layout Pub : Type} {Sec Out : Pub → Type}
    {model : SpecsX86.LeakageModel} {abi : SpecsX86.AbiPolicy}
    {codeLoaded : X86.Memory → Prop} {entry_rip : BitVec 64}
    {f : (p : Pub) → Sec p → Out p} {enc : SpecsX86.FnEncoding Layout Pub Sec Out}
    {entryInv : X86.State → Prop}
    (hdiv : SpecsX86.HasTraceDivergence model .linuxAlloc codeLoaded entry_rip enc.validLayout
      enc.pre entryInv) :
    ¬ SpecsX86.ComputesCT model .linuxAlloc codeLoaded entry_rip f enc abi entryInv :=
  fun h => not_subroutine_ct_linuxAlloc_of_hasTraceDivergence hdiv h.2

/-- Any `SpecsX86.HasTraceDivergence` witness under `EnvModel.linuxAllocRand` unconditionally
    refutes `SpecsX86.subroutine_ct_with`. -/
theorem not_subroutine_ct_linuxAllocRand_of_hasTraceDivergence {Layout Pub : Type} {Sec : Pub → Type}
    {model : SpecsX86.LeakageModel} {abi : SpecsX86.AbiPolicy}
    {codeLoaded : X86.Memory → Prop} {entry_rip : BitVec 64}
    {validLayout : BitVec 64 → Layout → Pub → Prop}
    {spec : SpecsX86.Spec (Layout × Sigma Sec)} {entryInv : X86.State → Prop}
    (hdiv : SpecsX86.HasTraceDivergence model .linuxAllocRand codeLoaded entry_rip validLayout
      (fun loc p s st => spec.pre (loc, ⟨p, s⟩) st) entryInv) :
    ¬ SpecsX86.subroutine_ct_with model .linuxAllocRand abi codeLoaded entry_rip validLayout spec entryInv := by
  intro hct
  rcases hdiv with ⟨oracle, cenv, envPub, loc, p, s₁, s₂, R₁, R₂, st₁, st₂, sf₁, sf₂,
    tr₁, tr₂, t₁, t₂, hval, hvl, hok₁, hpub₁, hpre₁, hok₂, hpub₂, hpre₂,
    hU₁, hU₂, hnf₁, hnf₂, ht₁, ht₂, hne⟩
  obtain ⟨trace, _ex, _st, hruns⟩ := hct oracle hval cenv envPub loc p hvl
  have hhalt : ∀ tr s, s.status = .Running → SpecsX86.EnvModel.linuxAllocRand.prog.fetchMem s.mem s.rip = none →
      SpecsX86.EnvModel.linuxAllocRand.step oracle tr s (s.setStatus .Halted) := fun _ s hrun hnf =>
    ⟨X86.Step.halt_unmapped hrun hnf rfl, fun h => by
      have hnf' : X86.Program.allocRand.fetchMem s.mem s.rip = none := hnf
      unfold SpecsX86.isAllocSvc at h; rw [hnf'] at h; cases h⟩
  have hd₁ := stepsUntilTrace_implies_done_allocEnv (envM := .linuxAllocRand) (oracle := oracle) hhalt
    (fun _ _ hd => outcome_implies_stop_alloc hd.1)
    (fun _ _ hh hd => outcome_not_halted_alloc hh hd.1)
    hU₁ (hruns s₁ R₁ st₁ hok₁ hpub₁ hpre₁) hnf₁
  have hd₂ := stepsUntilTrace_implies_done_allocEnv (envM := .linuxAllocRand) (oracle := oracle) hhalt
    (fun _ _ hd => outcome_implies_stop_alloc hd.1)
    (fun _ _ hh hd => outcome_not_halted_alloc hh hd.1)
    hU₂ (hruns s₂ R₂ st₂ hok₂ hpub₂ hpre₂) hnf₂
  have h1 : some t₁ = some trace := ht₁.symm.trans (by rw [List.nil_append] at hd₁; exact hd₁.2.2.2)
  have h2 : some t₂ = some trace := ht₂.symm.trans (by rw [List.nil_append] at hd₂; exact hd₂.2.2.2)
  exact hne (Option.some.inj (h1.trans h2.symm))

/-- Any `SpecsX86.HasTraceDivergence` witness under `EnvModel.linuxAllocRand` unconditionally
    refutes `SpecsX86.ComputesCT`. -/
theorem not_computesCt_linuxAllocRand_of_hasTraceDivergence {Layout Pub : Type} {Sec Out : Pub → Type}
    {model : SpecsX86.LeakageModel} {abi : SpecsX86.AbiPolicy}
    {codeLoaded : X86.Memory → Prop} {entry_rip : BitVec 64}
    {f : (p : Pub) → Sec p → Out p} {enc : SpecsX86.FnEncoding Layout Pub Sec Out}
    {entryInv : X86.State → Prop}
    (hdiv : SpecsX86.HasTraceDivergence model .linuxAllocRand codeLoaded entry_rip enc.validLayout
      enc.pre entryInv) :
    ¬ SpecsX86.ComputesCT model .linuxAllocRand codeLoaded entry_rip f enc abi entryInv :=
  fun h => not_subroutine_ct_linuxAllocRand_of_hasTraceDivergence hdiv h.2

end

end X86.Effects
