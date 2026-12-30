/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import X86.Trusted.Process
public import ProofLib.X86.Core.Regs
public import ProofLib.Core.LinuxWorld
public import ProofLib.Core.WorldCore
public import ProofLib.Core.ModelEffectsCore
public import ProofLib.Core.VaSlotsCore
public import ProofLib.Core.SyscallArch

/-!
# Minimal x86-64 Resource Algebra & Machine View Relation (`ProofLib.X86.Core.World`)

- **Layer / Role**: Internal engine algebra (`ProofLib.X86:Proof`, imported privately via
  `ProofLib.X86.Core.Model` into `ProofLib.X86.Logic.Core`).
- **Purpose**: Constructs the step-indexed separation-logic camera `X86WorldUR := X86MachineUR × AtomSep.GhostUR`
  over `X86.State`, embedding `AtomSep.LinuxMemFrag` directly alongside x86-64 CPU registers
  (`regs`, `fsBase`, `gsBase`) so all generic Linux memory/OS invariants and syscalls lift cleanly:
  1. `X86MachineFrag`: 4-field discrete unital camera (`regs`, `fsBase`, `gsBase`, `linux`) with
     trivial `toLinux` / `ofLinux` UCMRA homomorphisms.
  2. `x86VaSlotConfig`, `x86SyscallEnv`, `X86MachineRel`, `X86WorldRel`, and `X86WorldViewRel`
     connecting `X86.State` to `X86MachineFrag`, plus frame-preserving update lemmas.
  3. Concrete fragment constructors (`fragRegs`, `fragFsBaseAt`, `fragFsBase`, `fragGsBase`,
     `fragPtsTo`, `fragPtsToUninit`, `fragCodeAt`, `fragStdin`, `fragStdout`, `fragStderr`,
     `fragFsEntries`), byte-slice split/merge equalities, persistence (`CoreId`), VA bounds,
     agreement, and disjointness.
-/

public section

local stepindex Nat

set_option autoImplicit false

namespace X86.World

open Iris
open AtomSep (DiscreteVal VaGranularity DataCellUR DataCellRel dataCellRel_valid DataExclTag
  CodeCellUR ExclOptRel DfracAgreeOptRel GhostUR badAgreeByte agree_eq_of_op_eq_toAgree)

/-! ## 1. Minimal x86-64 Machine Fragment Camera (`X86MachineFrag`) -/

private theorem core_mono_total {α : Type} [UCMRA α] {x y : α} (h : x ≼ y) :
    ORA.core x ≼ ORA.core y := by
  have hx : ORA.pcore x = some (ORA.core x) := ORA.pcore_eq_core x
  obtain ⟨cy, hcy, hinc⟩ := ORA.pcore_mono' h hx
  have hcy' : cy = ORA.core y := by
    rw [ORA.pcore_eq_core y] at hcy
    exact (Option.some.inj hcy).symm
  subst hcy'
  exact hinc
/-- Discrete unital camera pairing x86-64 CPU register/segment/profile resources with `AtomSep.LinuxMemFrag`. -/
@[ext]
structure X86MachineFrag where
  regs      : Option (Excl (DiscreteVal X86Regs)) := none
  fsBase    : Option (DFrac × Agree (DiscreteVal (BitVec 64))) := none
  gsBase    : Option (Excl (DiscreteVal (BitVec 64))) := none
  cpu       : Option (Agree (DiscreteVal CpuProfile)) := none
  mxcsrCtrl : Option (Agree (DiscreteVal (BitVec 32))) := none
  linux     : AtomSep.LinuxMemFrag := {}
namespace X86MachineFrag
instance : Inhabited X86MachineFrag := ⟨{}⟩
instance : COFE X86MachineFrag := COFE.ofDiscrete X86MachineFrag
instance : OFE.Discrete X86MachineFrag := ⟨fun h => h⟩
instance (x : X86MachineFrag) : OFE.DiscreteE x := ⟨fun h => h⟩
@[expose] def ValidProp (f : X86MachineFrag) : Prop :=
  ✓ f.regs ∧ ✓ f.fsBase ∧ ✓ f.gsBase ∧ ✓ f.cpu ∧ ✓ f.mxcsrCtrl ∧ ✓ f.linux
@[expose] def coreVal (f : X86MachineFrag) : X86MachineFrag where
  regs      := ORA.core f.regs
  fsBase    := ORA.core f.fsBase
  gsBase    := ORA.core f.gsBase
  cpu       := ORA.core f.cpu
  mxcsrCtrl := ORA.core f.mxcsrCtrl
  linux     := ORA.core f.linux
@[expose] def opVal (a b : X86MachineFrag) : X86MachineFrag where
  regs      := a.regs • b.regs
  fsBase    := a.fsBase • b.fsBase
  gsBase    := a.gsBase • b.gsBase
  cpu       := a.cpu • b.cpu
  mxcsrCtrl := a.mxcsrCtrl • b.mxcsrCtrl
  linux     := a.linux • b.linux
instance : CMRA X86MachineFrag :=
  CMRA.ofDiscreteTotal
    coreVal opVal ValidProp
    (by intro x y z; apply X86MachineFrag.ext <;> exact ORA.assoc)
    (by intro x y; apply X86MachineFrag.ext <;> exact ORA.comm)
    (by intro x; apply X86MachineFrag.ext <;> exact ORA.core_op _)
    (fun x => X86MachineFrag.ext
      (ORA.core_idem x.regs) (ORA.core_idem x.fsBase)
      (ORA.core_idem x.gsBase) (ORA.core_idem x.cpu)
      (ORA.core_idem x.mxcsrCtrl) (ORA.core_idem x.linux))
    (fun _ _ hv => by
      rcases hv with ⟨h1, h2, h3, h4, h5, h6⟩
      exact ⟨ORA.valid_op_left h1, ORA.valid_op_left h2, ORA.valid_op_left h3,
        ORA.valid_op_left h4, ORA.valid_op_left h5, ORA.valid_op_left h6⟩)
    (by
      intro x y
      obtain ⟨z1, hz1⟩ := core_mono_total (x := x.regs) (y := (opVal x y).regs) ⟨y.regs, rfl⟩
      obtain ⟨z2, hz2⟩ := core_mono_total (x := x.fsBase) (y := (opVal x y).fsBase) ⟨y.fsBase, rfl⟩
      obtain ⟨z3, hz3⟩ := core_mono_total (x := x.gsBase) (y := (opVal x y).gsBase) ⟨y.gsBase, rfl⟩
      obtain ⟨z4, hz4⟩ := core_mono_total (x := x.cpu) (y := (opVal x y).cpu) ⟨y.cpu, rfl⟩
      obtain ⟨z5, hz5⟩ := core_mono_total (x := x.mxcsrCtrl) (y := (opVal x y).mxcsrCtrl) ⟨y.mxcsrCtrl, rfl⟩
      obtain ⟨z6, hz6⟩ := core_mono_total (x := x.linux) (y := (opVal x y).linux) ⟨y.linux, rfl⟩
      exact ⟨⟨z1, z2, z3, z4, z5, z6⟩, X86MachineFrag.ext hz1 hz2 hz3 hz4 hz5 hz6⟩)
instance : ORA.Discrete X86MachineFrag where
  discrete_valid h := h
instance : UCMRA X86MachineFrag := UORA.ofUCMRAData {
  unit := {}
  unit_valid := ⟨trivial, trivial, trivial, trivial, trivial, UORA.unit_valid⟩
  unit_left_id {x} :=
    X86MachineFrag.ext
      (UORA.unit_left_id (x := x.regs)) (UORA.unit_left_id (x := x.fsBase))
      (UORA.unit_left_id (x := x.gsBase)) (UORA.unit_left_id (x := x.cpu))
      (UORA.unit_left_id (x := x.mxcsrCtrl)) (UORA.unit_left_id (x := x.linux))
  pcore_unit := by
    apply congrArg some
    apply X86MachineFrag.ext
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact Option.some.inj (UORA.pcore_unit (α := AtomSep.LinuxMemFrag))
}
@[simp] theorem unit_eq : (UORA.unit : X86MachineFrag) = {} := rfl
@[simp] theorem op_regs (a b : X86MachineFrag) : (a • b).regs = a.regs • b.regs := rfl
@[simp] theorem op_fsBase (a b : X86MachineFrag) : (a • b).fsBase = a.fsBase • b.fsBase := rfl
@[simp] theorem op_gsBase (a b : X86MachineFrag) : (a • b).gsBase = a.gsBase • b.gsBase := rfl
@[simp] theorem op_cpu (a b : X86MachineFrag) : (a • b).cpu = a.cpu • b.cpu := rfl
@[simp] theorem op_mxcsrCtrl (a b : X86MachineFrag) : (a • b).mxcsrCtrl = a.mxcsrCtrl • b.mxcsrCtrl := rfl
@[simp] theorem op_linux (a b : X86MachineFrag) : (a • b).linux = a.linux • b.linux := rfl

end X86MachineFrag

/-! ## 2. Machine State Interpretation & `X86WorldViewRel` -/

/-- Canonical 47-bit Linux x86-64 user virtual-address mapping invariant: every mapped byte lies strictly below `X86_USER_VA_LIMIT` (`2^47 - 4096`). -/
abbrev X86UserVaMapped (m : X86.Memory) : Prop :=
  AtomSep.UserVaMappedCore X86_USER_VA_LIMIT.toNat m
/-- Inductive invariant on per-thread blocked/pending signal masks across `.Running` states. -/
abbrev X86SigStateInv (s : X86.State) : Prop :=
  AtomSep.SigStateInvCore s.os
/-- Initial virtual-address slot supply available after `execve` in `[2^38, X86_USER_VA_LIMIT)`. -/
@[expose] def x86VaInitSupply : VaGranularity → Nat
  | .gib64  => 1998
  | .gib2   => 65200
  | .gib1   => 130400
  | .mib512 => 260800
  | .mib256 => 521600
  | .mib64  => 2090000
/-- 47-bit Linux x86-64 `AtomSep.VaSlotConfig` parameters (`[2^38, 2^47 - 4096)`). -/
@[expose] def x86VaSlotConfig : AtomSep.VaSlotConfig where
  vaLimit := X86_USER_VA_LIMIT.toNat
  initSupply := x86VaInitSupply
  vaLimit_le := by decide
  vaLimit_ge_base := by decide
  initSupply_ge_one g := by cases g <;> decide
  initSupply_le_numSlots g := by cases g <;> decide
  gap_bound g := by
    have hlim : X86_USER_VA_LIMIT.toNat = 0x7ffffffff000 := rfl
    rw [hlim]
    cases g <;> (dsimp only [x86VaInitSupply, VaGranularity.maxVmaBytes, VaGranularity.slotBytes]; omega)
/-- Linux `7.3` x86-64 `AtomSep.LinuxSyscallEnv` instantiation connecting `x86VaSlotConfig` and `X86.x86Abi` for architecture-neutral `LinuxSyscallStep` proofs. -/
@[expose] def x86SyscallEnv : AtomSep.LinuxSyscallEnv where
  cfg := x86VaSlotConfig
  abi := X86.x86Abi
  vaLimit_eq := rfl
  untag_of_le _ _ := rfl
  statLen := 144
  length_encodeStat _ _ _ := by
    simp [X86.x86Abi, X86.encodeX86Stat, AsmCore.leBytes64, AsmCore.leBytes32]
  length_encodeDevStat_pos _ _ := by
    simp [X86.x86Abi, X86.encodeX86DevStat, AsmCore.leBytes64, AsmCore.leBytes32]
/-- Project the architecture-neutral Linux memory + OS portion of `X86MachineFrag`. -/
@[expose] def toLinux (f : X86MachineFrag) : AtomSep.LinuxMemFrag := f.linux
/-- Inject an architecture-neutral `AtomSep.LinuxMemFrag` into `X86MachineFrag`. -/
@[expose] def ofLinux (l : AtomSep.LinuxMemFrag) : X86MachineFrag := { linux := l }
@[simp] theorem toLinux_unit : toLinux ({} : X86MachineFrag) = {} := rfl
@[simp] theorem toLinux_op (a b : X86MachineFrag) : toLinux (a • b) = toLinux a • toLinux b := rfl
@[simp] theorem ofLinux_unit : ofLinux ({} : AtomSep.LinuxMemFrag) = {} := rfl
@[simp] theorem ofLinux_op (a b : AtomSep.LinuxMemFrag) :
    ofLinux (a • b) = ofLinux a • ofLinux b := rfl
@[simp] theorem toLinux_ofLinux (l : AtomSep.LinuxMemFrag) : toLinux (ofLinux l) = l := rfl
/-- Optional persistent agreement predicate tying `s.cpu` to `f.cpu`. -/
@[expose] def CpuAgreeOptRel (c : CpuProfile) (f : Option (Agree (DiscreteVal CpuProfile))) : Prop :=
  match f with
  | some a => a = toAgree (DiscreteVal.mk c)
  | none => True

theorem cpuAgreeOptRel_valid {c : CpuProfile} {f : Option (Agree (DiscreteVal CpuProfile))}
    (h : CpuAgreeOptRel c f) : ✓ f := by
  cases f with
  | none => trivial
  | some a => subst h; exact Agree.toAgree_valid

theorem cpuAgreeOptRel_mono_left {c : CpuProfile} {f1 f2 : Option (Agree (DiscreteVal CpuProfile))}
    (h : CpuAgreeOptRel c (f1 • f2)) : CpuAgreeOptRel c f1 := by
  cases f1 with
  | none => trivial
  | some a1 =>
    cases f2 with
    | none => exact h
    | some a2 => exact agree_eq_of_op_eq_toAgree h

theorem cpuAgreeOptRel_op {c : CpuProfile} {f1 f2 : Option (Agree (DiscreteVal CpuProfile))}
    (h1 : CpuAgreeOptRel c f1) (h2 : CpuAgreeOptRel c f2) : CpuAgreeOptRel c (f1 • f2) := by
  cases f1 with
  | none => exact h2
  | some a1 =>
    cases f2 with
    | none => exact h1
    | some a2 =>
      subst h1; subst h2
      exact Agree.idemp

/-- Bitmask covering MXCSR control and reserved bits (`[31:6]`), leaving only the 6 sticky
    floating-point exception status bits (`[5:0]`) free. -/
@[expose] def mxcsrCtrlMaskAll : BitVec 32 := 0xFFFFFFC0#32

/-- Optional persistent agreement predicate tying `(s.mxcsr &&& mxcsrCtrlMaskAll)` to `f.mxcsrCtrl`. -/
@[expose] def MxcsrCtrlAgreeOptRel (ctrl : BitVec 32)
    (f : Option (Agree (DiscreteVal (BitVec 32)))) : Prop :=
  match f with
  | some a => a = toAgree (DiscreteVal.mk ctrl)
  | none => True

theorem mxcsrCtrlAgreeOptRel_valid {ctrl : BitVec 32}
    {f : Option (Agree (DiscreteVal (BitVec 32)))}
    (h : MxcsrCtrlAgreeOptRel ctrl f) : ✓ f := by
  cases f with
  | none => trivial
  | some a => subst h; exact Agree.toAgree_valid

theorem mxcsrCtrlAgreeOptRel_mono_left {ctrl : BitVec 32}
    {f1 f2 : Option (Agree (DiscreteVal (BitVec 32)))}
    (h : MxcsrCtrlAgreeOptRel ctrl (f1 • f2)) : MxcsrCtrlAgreeOptRel ctrl f1 := by
  cases f1 with
  | none => trivial
  | some a1 =>
    cases f2 with
    | none => exact h
    | some a2 => exact agree_eq_of_op_eq_toAgree h

theorem mxcsrCtrlAgreeOptRel_op {ctrl : BitVec 32}
    {f1 f2 : Option (Agree (DiscreteVal (BitVec 32)))}
    (h1 : MxcsrCtrlAgreeOptRel ctrl f1) (h2 : MxcsrCtrlAgreeOptRel ctrl f2) :
    MxcsrCtrlAgreeOptRel ctrl (f1 • f2) := by
  cases f1 with
  | none => exact h2
  | some a1 =>
    cases f2 with
    | none => exact h1
    | some a2 =>
      subst h1; subst h2
      exact Agree.idemp

/-- Authoritative-fragment relation tying concrete `X86.State` to `X86MachineFrag`. -/
@[expose] def X86MachineRel (s : X86.State) (f : X86MachineFrag) : Prop :=
  ExclOptRel (fun rb => X86Regs.ofState s = rb) f.regs ∧
  DfracAgreeOptRel s.fsBase f.fsBase ∧
  ExclOptRel (fun v => s.gsBase = v) f.gsBase ∧
  CpuAgreeOptRel s.cpu f.cpu ∧
  MxcsrCtrlAgreeOptRel (s.mxcsr &&& mxcsrCtrlMaskAll) f.mxcsrCtrl ∧
  AtomSep.LinuxMemRel x86VaSlotConfig s.mem s.os f.linux
/-- Combined state-fragment relation enforced by `X86WorldViewRel`. -/
@[expose] def X86WorldRel (s : X86.State) (f : X86MachineFrag) : Prop :=
  X86UserVaMapped s.mem ∧ X86SigStateInv s ∧ X86MachineRel s f
/-- Step-indexed `ViewRel` for the x86-64 authoritative machine camera. -/
@[expose] def X86WorldViewRel : ViewRel (DiscreteVal X86.State) X86MachineFrag :=
  fun _ s f => X86WorldRel s.val f
theorem x86MachineRel_iff_linux (s : X86.State) (f : X86MachineFrag) :
    X86MachineRel s f ↔
      ExclOptRel (fun rb => X86Regs.ofState s = rb) f.regs ∧
      DfracAgreeOptRel s.fsBase f.fsBase ∧
      ExclOptRel (fun v => s.gsBase = v) f.gsBase ∧
      CpuAgreeOptRel s.cpu f.cpu ∧
      MxcsrCtrlAgreeOptRel (s.mxcsr &&& mxcsrCtrlMaskAll) f.mxcsrCtrl ∧
      AtomSep.LinuxMemRel x86VaSlotConfig s.mem s.os (toLinux f) :=
  Iff.rfl
theorem x86MachineRel_valid {s : X86.State} {f : X86MachineFrag} (h : X86MachineRel s f) : ✓ f :=
  ⟨AtomSep.exclOptRel_valid h.1, AtomSep.dfracAgreeOptRel_valid h.2.1,
   AtomSep.exclOptRel_valid h.2.2.1, cpuAgreeOptRel_valid h.2.2.2.1,
   mxcsrCtrlAgreeOptRel_valid h.2.2.2.2.1,
   AtomSep.linuxMemRel_valid h.2.2.2.2.2⟩
theorem x86MachineRel_mono_left {s : X86.State} {f1 f2 : X86MachineFrag}
    (h : X86MachineRel s (f1 • f2)) : X86MachineRel s f1 :=
  ⟨AtomSep.exclOptRel_mono_left h.1, AtomSep.dfracAgreeOptRel_mono_left h.2.1,
   AtomSep.exclOptRel_mono_left h.2.2.1, cpuAgreeOptRel_mono_left h.2.2.2.1,
   mxcsrCtrlAgreeOptRel_mono_left h.2.2.2.2.1,
   AtomSep.linuxMemRel_mono_left h.2.2.2.2.2⟩
instance instIsViewRelX86 : IsViewRel X86WorldViewRel :=
  IsViewRel.ofMonoInc
    (mono := fun {_ a1 b1 _ a2 b2} hrel ha hb _ => by
      have ha_eq : a1 = a2 := ha
      subst ha_eq
      rcases hb with ⟨bf, hbf⟩
      have hEq : b1 = b2 • bf := hbf
      subst hEq
      exact ⟨hrel.1, hrel.2.1, x86MachineRel_mono_left hrel.2.2⟩)
    (rel_validN := fun _ _ _ hrel => x86MachineRel_valid hrel.2.2)
    (rel_unit := fun _ => by
      refine ⟨⟨{ os := default }⟩, ?_, ?_, ?_⟩
      · intro a hm; cases hm
      · exact ⟨by decide, by decide, rfl⟩
      · exact ⟨trivial, trivial, trivial, trivial, trivial, AtomSep.linuxMemRel_unit x86VaSlotConfig _ _⟩)
instance instIsViewRelDiscreteX86 : IsViewRelDiscrete X86WorldViewRel where
  discrete _ _ _ h := h
/-- Authoritative-fragment x86-64 machine camera. -/
abbrev X86MachineUR : Type := View X86WorldViewRel
/-- Stop-predicate, state-trace, and orthogonal effect-channel camera over `X86.State` and `X86.X86DivW`. -/
abbrev X86StopTraceUR : Type := AtomSep.StopTraceURCore X86.State X86.X86DivW
/-- Complete x86-64 separation-logic world camera (`X86MachineUR × (X86StopTraceUR × AtomSep.GhostUR)`). -/
abbrev X86WorldUR : Type := X86MachineUR × (X86StopTraceUR × GhostUR)

/-! ## 3. Authoritative State & Fragment Ownership in `UPred X86WorldUR` -/

/-- Authoritative `X86MachineUR` element for concrete state `s`. -/
@[expose] def authState (s : X86.State) : X86MachineUR :=
  ●V (DiscreteVal.mk s)
/-- Embed an `X86MachineFrag` into `X86WorldUR` (`(◯V f, unit)`). -/
@[expose] def fragWorld (f : X86MachineFrag) : X86WorldUR :=
  (◯V f, UORA.unit)
/-- Authoritative state ownership assertion in `UPred X86WorldUR`. -/
@[expose] def StateInterp (s : X86.State) : UPred X86WorldUR :=
  UPred.ownM (authState s, UORA.unit)
/-- Fragment ownership assertion in `UPred X86WorldUR`. -/
@[expose] def ownFrag (f : X86MachineFrag) : UPred X86WorldUR :=
  UPred.ownM (fragWorld f)
theorem fragWorld_unit : fragWorld ({} : X86MachineFrag) = UORA.unit :=
  Prod.ext rfl rfl
theorem fragWorld_op (f1 f2 : X86MachineFrag) :
    fragWorld (f1 • f2) = fragWorld f1 • fragWorld f2 :=
  Prod.ext rfl UORA.unit_left_id.symm
theorem ownFrag_unit : ownFrag ({} : X86MachineFrag) = iprop(emp) := by
  rw [ownFrag, fragWorld_unit]
  exact UPred.ownM_unit'.to_eq.trans BI.true_emp.to_eq
theorem ownFrag_op (f1 f2 : X86MachineFrag) :
    ownFrag (f1 • f2) = iprop(ownFrag f1 ∗ ownFrag f2) := by
  rw [ownFrag, fragWorld_op]
  exact (UPred.ownM_op _ _).to_eq

/-! ## 4. Primitive Frame-Preserving Update & Agreement Lemmas -/

/-- Agreement between authoritative `StateInterp s` and fragment `ownFrag f`. -/
theorem own_state_frag_agree (s : X86.State) (f : X86MachineFrag) :
    iprop(StateInterp s ∗ ownFrag f) ⊢ ⌜X86WorldRel s f⌝ := by
  have hop :
      iprop(StateInterp s ∗ ownFrag f) =
        UPred.ownM (ORA.op (authState s) (◯V f), (UORA.unit : X86StopTraceUR × GhostUR)) := by
    unfold StateInterp ownFrag fragWorld
    rw [← (UPred.ownM_op _ _).to_eq]
    exact congrArg UPred.ownM (Prod.ext rfl UORA.unit_left_id)
  rw [hop]
  intro n x hx
  have hv0 : ✓{0} ((ORA.op (authState s) (◯V f) : X86MachineUR), (UORA.unit : X86StopTraceUR × GhostUR)) :=
    ORA.validN_of_ordN (hx.le (Nat.zero_le n)) (ORA.validN_of_le (Nat.zero_le n) x.property)
  exact (View.auth_one_op_frag_validN_iff (R := X86WorldViewRel) (n := 0)).mp hv0.1
/-- Unconditional validity extraction from `ownFrag f` without `StateInterp`. -/
theorem own_frag_valid (f : X86MachineFrag) :
    ownFrag f ⊢ ⌜∃ s : X86.State, X86WorldRel s f⌝ := by
  intro n x hx
  have hv0 : ✓{0} (fragWorld f : X86WorldUR) :=
    ORA.validN_of_ordN (hx.le (Nat.zero_le n)) (ORA.validN_of_le (Nat.zero_le n) x.property)
  obtain ⟨s, hs⟩ := hv0.1
  exact ⟨s.val, hs⟩
/-- Frame-preserving authoritative + fragment transition `(s, f1) ~~> (s', f2)`. -/
theorem own_state_frag_update {s s' : X86.State} {f1 f2 : X86MachineFrag}
    (hupd : ∀ frame : X86MachineFrag,
      X86WorldRel s (f1 • frame) → X86WorldRel s' (f2 • frame)) :
    iprop(StateInterp s ∗ ownFrag f1) ⊢ |==> iprop(StateInterp s' ∗ ownFrag f2) := by
  have hop_in :
      iprop(StateInterp s ∗ ownFrag f1) =
        UPred.ownM (ORA.op (authState s) (◯V f1), (UORA.unit : X86StopTraceUR × GhostUR)) := by
    unfold StateInterp ownFrag fragWorld
    rw [← (UPred.ownM_op _ _).to_eq]
    exact congrArg UPred.ownM (Prod.ext rfl UORA.unit_left_id)
  have hop_out :
      iprop(StateInterp s' ∗ ownFrag f2) =
        UPred.ownM (ORA.op (authState s') (◯V f2), (UORA.unit : X86StopTraceUR × GhostUR)) := by
    unfold StateInterp ownFrag fragWorld
    rw [← (UPred.ownM_op _ _).to_eq]
    exact congrArg UPred.ownM (Prod.ext rfl UORA.unit_left_id)
  rw [hop_in, hop_out]
  apply UPred.bupd_ownM_update
  refine Iris.Update.prod _ ?_ Iris.Update.id
  exact View.auth_one_op_frag_update (R := X86WorldViewRel) fun _ frame hr => hupd frame hr
/-- Frame-preserving fragment-only update `f1 ~~> f2` (leaving `s` unchanged). -/
theorem own_frag_update {f1 f2 : X86MachineFrag}
    (hupd : ∀ (s : X86.State) (frame : X86MachineFrag),
      X86WorldRel s (f1 • frame) → X86WorldRel s (f2 • frame)) :
    ownFrag f1 ⊢ |==> ownFrag f2 := by
  apply UPred.bupd_ownM_update
  refine Iris.Update.prod _ ?_ Iris.Update.id
  exact View.frag_update fun a _ frame hr => hupd a.val frame hr
@[expose] def ghostWorld (g : GhostUR) : X86WorldUR := (UORA.unit, (UORA.unit, g))
@[expose] def ownGhostSlot (s : AtomSep.GhostSchemaRaw) (γ : Nat) (x : AtomSep.GhostSlotCMRA s) :
    UPred X86WorldUR := UPred.ownM (ghostWorld (AtomSep.ghostSingleton s γ x))
theorem ownGhostSlot_alloc (s : AtomSep.GhostSchemaRaw) (x : AtomSep.GhostSlotCMRA s) (hv : ✓ x) :
    (iprop(emp) : UPred X86WorldUR) ⊢ |==> ∃ γ : Nat, ownGhostSlot s γ x := by
  rw [(UPred.ownM_unit'.to_eq.trans BI.true_emp.to_eq).symm]
  have hupdP : (UORA.unit : X86WorldUR) ~~>:
      fun w => ∃ γ : Nat, w = ghostWorld (AtomSep.ghostSingleton s γ x) := by
    refine UpdateP.total.mpr fun n ⟨mf, stf, gf⟩ hwf => ?_
    obtain ⟨γ, hfree⟩ := (gf s).exists_fresh
    refine ⟨ghostWorld (AtomSep.ghostSingleton s γ x), ⟨γ, rfl⟩, hwf.1, hwf.2.1, fun s' => ?_⟩
    have hgf : ✓{n} gf := by simpa only [UORA.unit_left_id] using hwf.2.2
    change ✓{n} (AtomSep.ghostSingleton s γ x s' • gf s'); unfold AtomSep.ghostSingleton
    by_cases hs : s = s'
    · subst hs; rw [discreteFunSingleton_self]; intro k
      change ✓{n} (((GenMap.singleton γ x).car k) • ((gf s).car k))
      by_cases hk : γ = k
      · subst hk; rw [GenMap.singleton_map_in, hfree]; exact hv.validN
      · rw [GenMap.singleton_map_none (Ne.symm hk)]; exact hgf s k
    · rw [discreteFunSingleton_of_ne _ hs, UORA.unit_left_id]; exact hgf s'
  refine (UPred.bupd_ownM_updateP _ _ hupdP).trans (BIUpdate.mono ?_)
  exact BI.exists_elim fun _ => BI.pure_elim_left fun ⟨γ, hw⟩ =>
    hw ▸ BI.exists_intro (Ψ := fun γ' : Nat => ownGhostSlot s γ' x) γ
theorem ownGhostSlot_bupd_update {s : AtomSep.GhostSchemaRaw} {γ : Nat}
    {x y : AtomSep.GhostSlotCMRA s} (hupd : x ~~> y) : ownGhostSlot s γ x ⊢ |==> ownGhostSlot s γ y := by
  apply UPred.bupd_ownM_update
  refine Update.prod _ Update.id (Update.prod _ Update.id (Update.total.mpr fun n gf hgf s' => ?_))
  have hv : ✓{n} (AtomSep.ghostSingleton s γ x s' • gf s') := hgf s'
  change ✓{n} (AtomSep.ghostSingleton s γ y s' • gf s'); unfold AtomSep.ghostSingleton at hv ⊢
  by_cases hs : s = s'
  · subst hs; rw [discreteFunSingleton_self] at hv ⊢; intro k
    have hvk : ✓{n} (((GenMap.singleton γ x).car k) • ((gf s).car k)) := hv k
    change ✓{n} (((GenMap.singleton γ y).car k) • ((gf s).car k))
    by_cases hk : γ = k
    · subst hk; rw [GenMap.singleton_map_in] at hvk ⊢
      revert hvk; cases (gf s).car γ with | none => exact hupd n none | some z => exact hupd n (some z)
    · rw [GenMap.singleton_map_none (Ne.symm hk)] at hvk ⊢; exact hvk
  · rw [discreteFunSingleton_of_ne _ hs] at hv ⊢; exact hv
theorem ownGhostSlot_op (s : AtomSep.GhostSchemaRaw) (γ : Nat) (x y : AtomSep.GhostSlotCMRA s) :
    ownGhostSlot s γ (x • y) = iprop(ownGhostSlot s γ x ∗ ownGhostSlot s γ y) := by
  unfold ownGhostSlot ghostWorld; rw [← (UPred.ownM_op _ _).to_eq]; congr 1
  refine Prod.ext UORA.unit_left_id.symm (Prod.ext UORA.unit_left_id.symm ?_); funext s'
  show AtomSep.ghostSingleton s γ (x • y) s' = ORA.op (AtomSep.ghostSingleton s γ x s') (AtomSep.ghostSingleton s γ y s')
  unfold AtomSep.ghostSingleton
  by_cases hs : s = s'
  · subst hs; simp only [discreteFunSingleton_self]; exact (GenMap.singleton_map_op _ γ x y).symm
  · simp only [discreteFunSingleton_of_ne _ hs]; exact UORA.unit_left_id.symm
theorem ownGhostSlot_validN_zero {s : AtomSep.GhostSchemaRaw} {γ : Nat}
    {x : AtomSep.GhostSlotCMRA s} : ownGhostSlot s γ x ⊢ ⌜✓{0} x⌝ := by
  intro n w hw
  have hslot : ✓{0} ((AtomSep.ghostSingleton s γ x s).car γ) :=
    (ORA.validN_of_ordN (hw.le (Nat.zero_le n)) (ORA.validN_of_le (Nat.zero_le n) w.property)).2.2 s γ
  unfold AtomSep.ghostSingleton at hslot; rw [discreteFunSingleton_self] at hslot
  exact GenMap.validN_singleton_map_in (AtomSep.GhostSlotCMRA s) γ x 0 hslot
instance instCoreIdGhostSlot {s : AtomSep.GhostSchemaRaw} {γ : Nat}
    {x : AtomSep.GhostSlotCMRA s} [hx : ORA.CoreId x] :
    ORA.CoreId (ghostWorld (AtomSep.ghostSingleton s γ x)) where
  core_id := by
    refine Iris.Prod.pcore_eq_some.mpr ⟨UORA.pcore_unit,
      Iris.Prod.pcore_eq_some.mpr ⟨UORA.pcore_unit, congrArg some ?_⟩⟩
    funext s'; change ORA.core (AtomSep.ghostSingleton s γ x s') = AtomSep.ghostSingleton s γ x s'
    unfold AtomSep.ghostSingleton
    by_cases hs : s = s'
    · subst hs; rw [discreteFunSingleton_self]; apply GenMap.ext; funext k
      change ORA.core ((GenMap.singleton γ x).car k) = (GenMap.singleton γ x).car k
      by_cases hk : γ = k
      · subst hk; rw [GenMap.singleton_map_in]; exact hx.core_id
      · rw [GenMap.singleton_map_none (Ne.symm hk)]; rfl
    · rw [discreteFunSingleton_of_ne _ hs]; exact ORA.core_eqv_self (UORA.unit : GenMap (AtomSep.GhostSlotCMRA s'))
theorem ownGhostSlot_persistent {s : AtomSep.GhostSchemaRaw} {γ : Nat}
    {x : AtomSep.GhostSlotCMRA s} [hx : ORA.CoreId x] : BI.Persistent (ownGhostSlot s γ x) := by
  unfold ownGhostSlot; infer_instance

/-! ## 4b. Stop-Trace & Orthogonal Effect-Channel Resources (`StopTraceURCore`) -/

/-- Embed a `X86StopTraceUR` element into `X86WorldUR` (`(unit, (x, unit))`). -/
@[expose] def stopTraceWorld (x : X86StopTraceUR) : X86WorldUR :=
  (UORA.unit, (x, UORA.unit))

/-- Authoritative stop-predicate, state-trace, and effect-channel interpretation in `UPred X86WorldUR`
    (with x86 `.classicCt` having no hardware DIT flag, fixed to `false`). -/
@[expose] def StopTraceEffInterp (onStop : AtomSep.StopPredCore X86.State)
    (tr : List X86.State) (trackEff : Bool) (eff : List X86.Effect)
    (memCap : Option Nat := none) (horizon : Option Nat := none) (synced : Bool := false) :
    UPred X86WorldUR :=
  UPred.ownM (stopTraceWorld
    (AtomSep.authStopTraceEffCore onStop tr trackEff eff false memCap horizon synced))

/-- Persistent fragment owning the active stop predicate `onStop`. -/
@[expose] def ownStopTrace (onStop : AtomSep.StopPredCore X86.State) : UPred X86WorldUR :=
  UPred.ownM (stopTraceWorld (AtomSep.fragStopTraceCore onStop))

/-- Fragment owning orthogonal effect-channel resources `f : EffFragCore X86.X86DivW`. -/
@[expose] def ownEffFrag (f : AtomSep.EffFragCore X86.X86DivW) : UPred X86WorldUR :=
  UPred.ownM (stopTraceWorld (AtomSep.fragEffCore f))

@[expose] def fragEffEffects (eff : List X86.Effect) : AtomSep.EffFragCore X86.X86DivW :=
  { eff := .own eff }
@[expose] def fragEffEffectsIgnored : AtomSep.EffFragCore X86.X86DivW :=
  { eff := .ignored }
@[expose] def fragEffCtTrace (ct : List X86.Effect) : AtomSep.EffFragCore X86.X86DivW :=
  { ct := .own ct }
@[expose] def fragEffCtTraceIgnored : AtomSep.EffFragCore X86.X86DivW :=
  { ct := .ignored }
@[expose] def fragEffSyscallTrace (st : List AsmCore.SyscallEvent) : AtomSep.EffFragCore X86.X86DivW :=
  { sysc := .own st }
@[expose] def fragEffSyscallTraceIgnored : AtomSep.EffFragCore X86.X86DivW :=
  { sysc := .ignored }
@[expose] def fragEffMemCap (cap : Option Nat) : AtomSep.EffFragCore X86.X86DivW :=
  { memCap := some (toAgree ⟨cap⟩) }
@[expose] def fragEffMemCredits (k : Nat) : AtomSep.EffFragCore X86.X86DivW :=
  { memCred := .finite k }
@[expose] def fragEffMemCreditsUnbounded : AtomSep.EffFragCore X86.X86DivW :=
  { memCred := .unbounded }
@[expose] def fragEffMemSpent (k : Nat) : AtomSep.EffFragCore X86.X86DivW :=
  { memSpent := ⟨k⟩ }
@[expose] def fragEffSynced (synced : Bool := true) : AtomSep.EffFragCore X86.X86DivW :=
  { synced := some (toAgree ⟨synced⟩) }
@[expose] def initEffFrag (memCap : Option Nat) : AtomSep.EffFragCore X86.X86DivW :=
  AtomSep.initEffFragCore false memCap

theorem stopTraceWorld_unit : stopTraceWorld (UORA.unit : X86StopTraceUR) = UORA.unit :=
  Prod.ext rfl (Prod.ext rfl rfl)

theorem stopTraceWorld_op (x y : X86StopTraceUR) :
    stopTraceWorld (x • y) = stopTraceWorld x • stopTraceWorld y :=
  Prod.ext UORA.unit_left_id.symm (Prod.ext rfl UORA.unit_left_id.symm)

theorem ownEffFrag_unit : ownEffFrag ({} : AtomSep.EffFragCore X86.X86DivW) = iprop(emp) := by
  have hu : stopTraceWorld (AtomSep.fragEffCore (State := X86.State) ({} : AtomSep.EffFragCore X86.X86DivW)) =
      (UORA.unit : X86WorldUR) := rfl
  rw [ownEffFrag, hu]
  exact UPred.ownM_unit'.to_eq.trans BI.true_emp.to_eq

theorem ownEffFrag_op (f1 f2 : AtomSep.EffFragCore X86.X86DivW) :
    ownEffFrag (f1 • f2) = iprop(ownEffFrag f1 ∗ ownEffFrag f2) := by
  unfold ownEffFrag
  have hfe : AtomSep.fragEffCore (State := X86.State) (f1 • f2) =
      AtomSep.fragEffCore f1 • AtomSep.fragEffCore f2 := rfl
  rw [hfe, stopTraceWorld_op]
  exact (UPred.ownM_op _ _).to_eq

theorem ownEffFrag_memCredits_zero :
    ownEffFrag (fragEffMemCredits 0) = iprop(emp) :=
  ownEffFrag_unit

theorem ownEffFrag_memCredits_add (a b : Nat) :
    ownEffFrag (fragEffMemCredits (a + b)) =
      iprop(ownEffFrag (fragEffMemCredits a) ∗ ownEffFrag (fragEffMemCredits b)) := by
  rw [← ownEffFrag_op]
  rfl

theorem ownEffFrag_memCredits_unbounded_mint (k : Nat) :
    ownEffFrag fragEffMemCreditsUnbounded ⊢ ownEffFrag (fragEffMemCredits k) := by
  have heq : fragEffMemCreditsUnbounded = fragEffMemCreditsUnbounded • fragEffMemCredits k := by
    apply AtomSep.EffFragCore.ext <;> rfl
  conv => lhs; rw [heq, ownEffFrag_op]
  exact BI.sep_elim_right

private theorem coreId_effFrag_of_coreVal {f : AtomSep.EffFragCore X86.X86DivW}
    (h : AtomSep.EffFragCore.coreVal f = f) : ORA.CoreId f where
  core_id := congrArg some h

private local instance instCoreIdOptionAgreeX86 {α : Type} (mx : Option (Agree (DiscreteVal α))) :
    ORA.CoreId mx where
  core_id := by
    cases mx with
    | none => rfl
    | some ag => exact congrArg some (ORA.CoreId.core_id (x := ag))

private local instance instCoreIdTraceMapX86
    (m : Nat → Option (Agree (DiscreteVal X86.State))) : ORA.CoreId m where
  core_id := by
    change some (fun k => ORA.core (m k)) = some m
    congr 1; funext k
    cases hmk : m k with
    | none => rfl
    | some ag => exact Option.some.inj (ORA.CoreId.core_id (x := some ag))

private local instance instCoreIdEffFragUnitX86 :
    ORA.CoreId ({} : AtomSep.EffFragCore X86.X86DivW) :=
  coreId_effFrag_of_coreVal (by apply AtomSep.EffFragCore.ext <;> rfl)

theorem coreId_stopTraceWorld_fragStopTrace (onStop : AtomSep.StopPredCore X86.State) :
    ORA.CoreId (stopTraceWorld (AtomSep.fragStopTraceCore onStop)) := by
  unfold stopTraceWorld AtomSep.fragStopTraceCore AtomSep.fragStopTraceMonCore
  infer_instance

theorem ownStopTrace_persistent (onStop : AtomSep.StopPredCore X86.State) :
    BI.Persistent (ownStopTrace onStop) := by
  haveI := coreId_stopTraceWorld_fragStopTrace onStop
  unfold ownStopTrace
  infer_instance

theorem coreId_stopTraceWorld_fragEff {f : AtomSep.EffFragCore X86.X86DivW}
    (h : AtomSep.EffFragCore.coreVal f = f) :
    ORA.CoreId (stopTraceWorld (AtomSep.fragEffCore f)) := by
  haveI : ORA.CoreId f := coreId_effFrag_of_coreVal h
  unfold stopTraceWorld AtomSep.fragEffCore
  infer_instance

theorem ownEffFrag_persistent_of_coreVal {f : AtomSep.EffFragCore X86.X86DivW}
    (h : AtomSep.EffFragCore.coreVal f = f) : BI.Persistent (ownEffFrag f) := by
  haveI := coreId_stopTraceWorld_fragEff h
  unfold ownEffFrag
  infer_instance

theorem ownEffFrag_effectsIgnored_persistent : BI.Persistent (ownEffFrag fragEffEffectsIgnored) :=
  ownEffFrag_persistent_of_coreVal (by apply AtomSep.EffFragCore.ext <;> rfl)

theorem ownEffFrag_ctTraceIgnored_persistent : BI.Persistent (ownEffFrag fragEffCtTraceIgnored) :=
  ownEffFrag_persistent_of_coreVal (by apply AtomSep.EffFragCore.ext <;> rfl)

theorem ownEffFrag_syscallTraceIgnored_persistent :
    BI.Persistent (ownEffFrag fragEffSyscallTraceIgnored) :=
  ownEffFrag_persistent_of_coreVal (by apply AtomSep.EffFragCore.ext <;> rfl)

theorem ownEffFrag_memCap_persistent (cap : Option Nat) :
    BI.Persistent (ownEffFrag (fragEffMemCap cap)) :=
  ownEffFrag_persistent_of_coreVal (by apply AtomSep.EffFragCore.ext <;> rfl)

theorem ownEffFrag_memCreditsUnbounded_persistent :
    BI.Persistent (ownEffFrag fragEffMemCreditsUnbounded) :=
  ownEffFrag_persistent_of_coreVal (by apply AtomSep.EffFragCore.ext <;> rfl)

theorem ownEffFrag_synced_persistent (synced : Bool := true) :
    BI.Persistent (ownEffFrag (fragEffSynced synced)) :=
  ownEffFrag_persistent_of_coreVal (by apply AtomSep.EffFragCore.ext <;> rfl)

theorem own_stopTrace_agree (onStop onStop' : AtomSep.StopPredCore X86.State)
    (tr : List X86.State) (trackEff : Bool) (eff : List X86.Effect)
    (memCap : Option Nat) (horizon : Option Nat) (synced : Bool) :
    iprop(StopTraceEffInterp onStop tr trackEff eff memCap horizon synced ∗ ownStopTrace onStop') ⊢
      ⌜onStop' = onStop⌝ := by
  have hop :
      iprop(StopTraceEffInterp onStop tr trackEff eff memCap horizon synced ∗ ownStopTrace onStop') =
        UPred.ownM (stopTraceWorld
          (ORA.op (AtomSep.authStopTraceEffCore onStop tr trackEff eff false memCap horizon synced)
            (AtomSep.fragStopTraceCore onStop'))) := by
    unfold StopTraceEffInterp ownStopTrace
    rw [← (UPred.ownM_op _ _).to_eq, stopTraceWorld_op]
  rw [hop]
  intro n x hx
  have hv0 : ✓{0} (ORA.op
      (AtomSep.authStopTraceEffCore onStop tr trackEff eff false memCap horizon synced)
      (AtomSep.fragStopTraceCore onStop')) :=
    (ORA.validN_of_ordN (hx.le (Nat.zero_le n))
      (ORA.validN_of_le (Nat.zero_le n) x.property)).2.1
  have hrel := (View.auth_one_op_frag_validN_iff
    (R := AtomSep.StopTraceViewRelCore X86.State X86.X86DivW) (n := 0)).mp hv0
  have hdist := hrel.1 (toAgree ⟨Sum.inl (fun _ => onStop')⟩) rfl
  have hinj : (DiscreteVal.mk (Sum.inl (fun _ => onStop') :
      Sum (AtomSep.StopPredMonCore X86.State) (Bool → X86.State → Prop))) =
      DiscreteVal.mk (Sum.inl (fun _ => onStop)) := Agree.toAgree_injN hdist
  have hsum := congrArg DiscreteVal.val hinj
  exact congrFun (Sum.inl.inj hsum) false

theorem own_eff_interp_frag_agree (onStop : AtomSep.StopPredCore X86.State)
    (tr : List X86.State) (eff : List X86.Effect) (memCap : Option Nat)
    (horizon : Option Nat) (synced : Bool) (f : AtomSep.EffFragCore X86.X86DivW) :
    iprop(StopTraceEffInterp onStop tr true eff memCap horizon synced ∗ ownEffFrag f) ⊢
      ⌜AtomSep.EffFragRelCore ⟨eff, false, memCap, synced⟩ f⌝ := by
  have hop :
      iprop(StopTraceEffInterp onStop tr true eff memCap horizon synced ∗ ownEffFrag f) =
        UPred.ownM (stopTraceWorld
          (ORA.op (AtomSep.authStopTraceEffCore onStop tr true eff false memCap horizon synced)
            (AtomSep.fragEffCore f))) := by
    unfold StopTraceEffInterp ownEffFrag
    rw [← (UPred.ownM_op _ _).to_eq, stopTraceWorld_op]
  rw [hop]
  intro n x hx
  have hv0 : ✓{0} (ORA.op
      (AtomSep.authStopTraceEffCore onStop tr true eff false memCap horizon synced)
      (AtomSep.fragEffCore f)) :=
    (ORA.validN_of_ordN (hx.le (Nat.zero_le n))
      (ORA.validN_of_le (Nat.zero_le n) x.property)).2.1
  exact ((View.auth_one_op_frag_validN_iff
    (R := AtomSep.StopTraceViewRelCore X86.State X86.X86DivW) (n := 0)).mp hv0).2.2.2

theorem own_eff_interp_step_update {Pdelta : List X86.Effect → Prop}
    {fPre fPost : AtomSep.EffFragCore X86.X86DivW}
    (hEffStep : AtomSep.EffFragStepCore Pdelta (fun _ => True) id fPre fPost)
    (onStop : AtomSep.StopPredCore X86.State) (tr : List X86.State) (s' : X86.State)
    (eff delta : List X86.Effect) (memCap : Option Nat) (horizon : Option Nat) (synced : Bool)
    (hpd : Pdelta delta) :
    iprop(StopTraceEffInterp onStop tr true eff memCap horizon synced ∗ ownEffFrag fPre) ⊢
      |==> iprop(StopTraceEffInterp onStop (tr ++ [s']) true (eff ++ delta) memCap horizon synced ∗
        ownEffFrag fPost) := by
  have hop_in :
      iprop(StopTraceEffInterp onStop tr true eff memCap horizon synced ∗ ownEffFrag fPre) =
        UPred.ownM (stopTraceWorld
          (ORA.op (AtomSep.authStopTraceEffCore onStop tr true eff false memCap horizon synced)
            (AtomSep.fragEffCore fPre))) := by
    unfold StopTraceEffInterp ownEffFrag
    rw [← (UPred.ownM_op _ _).to_eq, stopTraceWorld_op]
  have hop_out :
      iprop(StopTraceEffInterp onStop (tr ++ [s']) true (eff ++ delta) memCap horizon synced ∗
          ownEffFrag fPost) =
        UPred.ownM (stopTraceWorld
          (ORA.op (AtomSep.authStopTraceEffCore onStop (tr ++ [s']) true (eff ++ delta) false memCap horizon synced)
            (AtomSep.fragEffCore fPost))) := by
    unfold StopTraceEffInterp ownEffFrag
    rw [← (UPred.ownM_op _ _).to_eq, stopTraceWorld_op]
  rw [hop_in, hop_out]
  apply UPred.bupd_ownM_update
  refine Update.prod _ Update.id (Update.prod _ ?_ Update.id)
  refine View.auth_one_op_frag_update
    (R := AtomSep.StopTraceViewRelCore X86.State X86.X86DivW) fun _ frame hr => ?_
  refine ⟨hr.1, hr.2.1, ?_, ?_⟩
  · intro idx ag hag
    obtain ⟨st, hdist, hget⟩ := hr.2.2.1 idx ag hag
    have hlt : idx < tr.length := Decidable.byContradiction fun hge => by
      have hnone : tr[idx]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hge)
      change tr[idx]? = some st at hget
      rw [hnone] at hget
      cases hget
    exact ⟨st, hdist, by change (tr ++ [s'])[idx]? = some st; rw [List.getElem?_append_left hlt]; exact hget⟩
  · exact hEffStep.upd eff delta false memCap synced frame.2 hpd hr.2.2.2

/-- Decompose `ownEffFrag (initEffFrag memCap)` into individual channel resources (discarding
    unused `dit` ownership since x86 `.classicCt` has no hardware DIT flag). -/
theorem ownEffFrag_initEffFrag_split (memCap : Option Nat) :
    ownEffFrag (initEffFrag memCap) ⊢
      iprop(ownEffFrag (fragEffEffects []) ∗
        ownEffFrag (fragEffCtTrace []) ∗
        ownEffFrag (fragEffSyscallTrace []) ∗
        ownEffFrag (fragEffMemCap memCap) ∗
        (match memCap with
         | none => ownEffFrag fragEffMemCreditsUnbounded
         | some B => ownEffFrag (fragEffMemCredits B))) := by
  let fCred : AtomSep.EffFragCore X86.X86DivW :=
    match memCap with
    | none => fragEffMemCreditsUnbounded
    | some B => fragEffMemCredits B
  have heq :
      initEffFrag memCap =
        fragEffEffects [] •
        (fragEffCtTrace [] •
        (fragEffSyscallTrace [] •
        (fragEffMemCap memCap •
        (fCred •
        ({ dit := some (.own 1, toAgree ⟨false⟩) } : AtomSep.EffFragCore X86.X86DivW))))) := by
    cases memCap with
    | none => apply AtomSep.EffFragCore.ext <;> rfl
    | some B =>
      apply AtomSep.EffFragCore.ext
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · show AtomSep.MemCredit.finite B = AtomSep.MemCredit.finite (0 + (0 + (0 + (0 + (B + 0)))))
        exact congrArg AtomSep.MemCredit.finite (by omega)
      · rfl
      · rfl
      · rfl
  rw [heq, ownEffFrag_op, ownEffFrag_op, ownEffFrag_op, ownEffFrag_op, ownEffFrag_op]
  refine BI.sep_mono .rfl (BI.sep_mono .rfl (BI.sep_mono .rfl (BI.sep_mono .rfl ?_)))
  cases memCap <;> exact BI.sep_elim_left

/-- Permanently ignore the raw-effect channel from exclusive `ownEffFrag (fragEffEffects eff)`. -/
theorem ownEffFrag_effects_to_ignored (eff : List X86.Effect) :
    ownEffFrag (fragEffEffects eff) ⊢ |==> ownEffFrag fragEffEffectsIgnored := by
  unfold ownEffFrag
  apply UPred.bupd_ownM_update
  refine Update.prod _ Update.id (Update.prod _ ?_ Update.id)
  refine View.frag_update (R := AtomSep.StopTraceViewRelCore X86.State X86.X86DivW) fun a _ frame hr => ?_
  dsimp only [AtomSep.StopTraceViewRelCore] at hr ⊢
  refine ⟨hr.1, hr.2.1, hr.2.2.1, ?_⟩
  have h4 := hr.2.2.2
  cases htr : a.val.2.1 with
  | false =>
    rw [htr] at h4
    have hbad := (AtomSep.EffFragCore.isErasedOnly_op_left h4).1
    rcases hbad with h | h <;> exact nomatch h
  | true =>
    rw [htr] at h4
    rcases h4 with ⟨h1, h2, h3, h4d, h5, h6, h7, h8, h9⟩
    obtain ⟨hfrNone, _⟩ := AtomSep.TrackSlot.op_own_frame_none h1
    refine ⟨?_, h2, h3, h4d, h5, h6, h7, ?_, h9⟩
    · change AtomSep.TrackSlot.Rel _ (AtomSep.TrackSlot.ignored • frame.2.eff)
      rw [hfrNone]; trivial
    · intro hlock
      have hbad := (AtomSep.EffFragCore.isErasedOnly_op_left (h8 hlock)).1
      rcases hbad with h | h <;> exact nomatch h

/-- Permanently ignore the syscall-trace channel from exclusive `ownEffFrag (fragEffSyscallTrace st)`. -/
theorem ownEffFrag_syscallTrace_to_ignored (st : List AsmCore.SyscallEvent) :
    ownEffFrag (fragEffSyscallTrace st) ⊢ |==> ownEffFrag fragEffSyscallTraceIgnored := by
  unfold ownEffFrag
  apply UPred.bupd_ownM_update
  refine Update.prod _ Update.id (Update.prod _ ?_ Update.id)
  refine View.frag_update (R := AtomSep.StopTraceViewRelCore X86.State X86.X86DivW) fun a _ frame hr => ?_
  dsimp only [AtomSep.StopTraceViewRelCore] at hr ⊢
  refine ⟨hr.1, hr.2.1, hr.2.2.1, ?_⟩
  have h4 := hr.2.2.2
  cases htr : a.val.2.1 with
  | false =>
    rw [htr] at h4
    have hbad := (AtomSep.EffFragCore.isErasedOnly_op_left h4).2.2.1
    rcases hbad with h | h <;> exact nomatch h
  | true =>
    rw [htr] at h4
    rcases h4 with ⟨h1, h2, h3, h4d, h5, h6, h7, h8, h9⟩
    obtain ⟨hfrNone, _⟩ := AtomSep.TrackSlot.op_own_frame_none h3
    refine ⟨h1, h2, ?_, h4d, h5, h6, h7, ?_, h9⟩
    · change AtomSep.TrackSlot.Rel _ (AtomSep.TrackSlot.ignored • frame.2.sysc)
      rw [hfrNone]; trivial
    · intro hlock
      have hbad := (AtomSep.EffFragCore.isErasedOnly_op_left (h8 hlock)).2.2.1
      rcases hbad with h | h <;> exact nomatch h

/-- Permanently ignore the CT-trace channel from exclusive `ownEffFrag (fragEffCtTrace ct)`. -/
theorem ownEffFrag_ctTrace_to_ignored (ct : List X86.Effect) :
    ownEffFrag (fragEffCtTrace ct) ⊢ |==> ownEffFrag fragEffCtTraceIgnored := by
  unfold ownEffFrag
  apply UPred.bupd_ownM_update
  refine Update.prod _ Update.id (Update.prod _ ?_ Update.id)
  refine View.frag_update (R := AtomSep.StopTraceViewRelCore X86.State X86.X86DivW) fun a _ frame hr => ?_
  dsimp only [AtomSep.StopTraceViewRelCore] at hr ⊢
  refine ⟨hr.1, hr.2.1, hr.2.2.1, ?_⟩
  have h4 := hr.2.2.2
  cases htr : a.val.2.1 with
  | false =>
    rw [htr] at h4
    have hbad := (AtomSep.EffFragCore.isErasedOnly_op_left h4).2.1
    rcases hbad with h | h <;> exact nomatch h
  | true =>
    rw [htr] at h4
    rcases h4 with ⟨h1, h2, h3, h4d, h5, h6, h7, h8, h9⟩
    obtain ⟨hfrNone, _⟩ := AtomSep.TrackSlot.op_own_frame_none h2
    refine ⟨h1, ?_, h3, h4d, h5, h6, h7, ?_, h9⟩
    · change AtomSep.TrackSlot.Rel _ (AtomSep.TrackSlot.ignored • frame.2.ct)
      rw [hfrNone]; trivial
    · intro hlock
      have hbad := (AtomSep.EffFragCore.isErasedOnly_op_left (h8 hlock)).2.1
      rcases hbad with h | h <;> exact nomatch h

/-! ## 5. Concrete Resource Fragment Constructors & `LinuxMemFrag` Lifts -/

@[expose] def fragRegs (rb : X86Regs) : X86MachineFrag :=
  { regs := some (.excl ⟨rb⟩) }
@[expose] def fragFsBaseAt (dq : DFrac) (v : BitVec 64) : X86MachineFrag :=
  { fsBase := some (dq, toAgree ⟨v⟩) }
abbrev fragFsBase (v : BitVec 64) : X86MachineFrag :=
  fragFsBaseAt (.own 1) v
@[expose] def fragGsBase (v : BitVec 64) : X86MachineFrag :=
  { gsBase := some (.excl ⟨v⟩) }
@[expose] def fragCpu (c : CpuProfile) : X86MachineFrag :=
  { cpu := some (toAgree ⟨c⟩) }
@[expose] def fragMxcsrCtrl (ctrl : BitVec 32) : X86MachineFrag :=
  { mxcsrCtrl := some (toAgree ⟨ctrl⟩) }
/-- `O(1)` byte-slice data fragment `[addr, addr + bs.length)`. -/
@[expose] def fragPtsTo (addr : BitVec 64) (dq : DFrac) (bs : List (BitVec 8)) : X86MachineFrag :=
  ofLinux (AtomSep.LinuxMemFrag.fragPtsTo addr dq bs)
/-- `O(1)` byte-slice uninitialized writable data fragment `[addr, addr + len)`. -/
@[expose] def fragPtsToUninit (addr : BitVec 64) (len : Nat) : X86MachineFrag :=
  ofLinux (AtomSep.LinuxMemFrag.fragPtsToUninit addr len)
/-- `O(1)` byte-slice read-execute code fragment `[addr, addr + bs.length)`. -/
@[expose] def fragCodeAt (addr : BitVec 64) (bs : List (BitVec 8)) : X86MachineFrag :=
  ofLinux (AtomSep.LinuxMemFrag.fragCodeAt addr bs)
@[expose] def fragStdin (rem : List (BitVec 8)) : X86MachineFrag :=
  ofLinux (AtomSep.LinuxMemFrag.fragStdin rem)
@[expose] def fragStdout (bs : List (BitVec 8)) : X86MachineFrag :=
  ofLinux (AtomSep.LinuxMemFrag.fragStdout bs)
@[expose] def fragStderr (bs : List (BitVec 8)) : X86MachineFrag :=
  ofLinux (AtomSep.LinuxMemFrag.fragStderr bs)
@[expose] def fragFsEntries (dq : DFrac) (entries : AsmCore.FsPath → Option AsmCore.FsEntry) : X86MachineFrag :=
  ofLinux (AtomSep.LinuxMemFrag.fragFsEntries dq entries)
@[expose] def fragMappedPageTok (p : Nat) : X86MachineFrag :=
  ofLinux (AtomSep.LinuxMemFrag.fragMappedPageTok p)
@[expose] def fragMappedPageRange (basePage count : Nat) : X86MachineFrag :=
  ofLinux (AtomSep.LinuxMemFrag.fragMappedPageRange basePage count)
@[simp] theorem toLinux_fragRegs (rb : X86Regs) : toLinux (fragRegs rb) = {} := rfl
@[simp] theorem toLinux_fragFsBaseAt (dq : DFrac) (v : BitVec 64) :
    toLinux (fragFsBaseAt dq v) = {} := rfl
@[simp] theorem toLinux_fragGsBase (v : BitVec 64) : toLinux (fragGsBase v) = {} := rfl
@[simp] theorem toLinux_fragCpu (c : CpuProfile) : toLinux (fragCpu c) = {} := rfl
@[simp] theorem toLinux_fragMxcsrCtrl (ctrl : BitVec 32) : toLinux (fragMxcsrCtrl ctrl) = {} := rfl
@[simp] theorem ofLinux_fragPtsTo (addr : BitVec 64) (dq : DFrac) (bs : List (BitVec 8)) :
    ofLinux (AtomSep.LinuxMemFrag.fragPtsTo addr dq bs) = fragPtsTo addr dq bs := rfl
@[simp] theorem ofLinux_fragPtsToUninit (addr : BitVec 64) (len : Nat) :
    ofLinux (AtomSep.LinuxMemFrag.fragPtsToUninit addr len) = fragPtsToUninit addr len := rfl
@[simp] theorem ofLinux_fragCodeAt (addr : BitVec 64) (bs : List (BitVec 8)) :
    ofLinux (AtomSep.LinuxMemFrag.fragCodeAt addr bs) = fragCodeAt addr bs := rfl
@[simp] theorem ofLinux_fragStdin (bs : List (BitVec 8)) :
    ofLinux (AtomSep.LinuxMemFrag.fragStdin bs) = fragStdin bs := rfl
@[simp] theorem ofLinux_fragStdout (bs : List (BitVec 8)) :
    ofLinux (AtomSep.LinuxMemFrag.fragStdout bs) = fragStdout bs := rfl
@[simp] theorem ofLinux_fragStderr (bs : List (BitVec 8)) :
    ofLinux (AtomSep.LinuxMemFrag.fragStderr bs) = fragStderr bs := rfl
@[simp] theorem ofLinux_fragFsEntries (dq : DFrac) (entries : AsmCore.FsPath → Option AsmCore.FsEntry) :
    ofLinux (AtomSep.LinuxMemFrag.fragFsEntries dq entries) = fragFsEntries dq entries := rfl
@[simp] theorem ofLinux_fragMappedPageTok (p : Nat) :
    ofLinux (AtomSep.LinuxMemFrag.fragMappedPageTok p) = fragMappedPageTok p := rfl
@[simp] theorem ofLinux_fragMappedPageRange (basePage count : Nat) :
    ofLinux (AtomSep.LinuxMemFrag.fragMappedPageRange basePage count) = fragMappedPageRange basePage count := rfl
/-- Lift a frame-preserving `AtomSep.LinuxMemRel` transition `(s.mem, s.os, fPre) ~~> (s'.mem, s'.os, fPost)` to `X86WorldRel` when architectural registers update to `rb'` and `fsBase`/`gsBase` are unchanged. -/
theorem x86WorldRel_upd_linux {s s' : X86.State} {rb rb' : X86Regs}
    {fPre fPost : AtomSep.LinuxMemFrag}
    (hupd : ∀ frame : AtomSep.LinuxMemFrag,
      AtomSep.LinuxMemRel x86VaSlotConfig s.mem s.os (fPre • frame) →
      AtomSep.LinuxMemRel x86VaSlotConfig s'.mem s'.os (fPost • frame))
    (hregs : X86Regs.ofState s' = rb')
    (hfs : s'.fsBase = s.fsBase)
    (hgs : s'.gsBase = s.gsBase)
    (hva' : X86UserVaMapped s'.mem)
    (hsig' : X86SigStateInv s')
    (hcpu : s'.cpu = s.cpu := by rfl)
    (hmxcsr : (s'.mxcsr &&& mxcsrCtrlMaskAll) = (s.mxcsr &&& mxcsrCtrlMaskAll) := by rfl) :
    ∀ frame : X86MachineFrag,
      X86WorldRel s ((fragRegs rb • ofLinux fPre) • frame) →
      X86WorldRel s' ((fragRegs rb' • ofLinux fPost) • frame) := by
  intro frame hrel
  obtain ⟨hregIn, hfsIn, hgsIn, hcpuIn, hmxIn, hlinIn⟩ := hrel.2.2
  have hframeRegs : frame.regs = none := by
    cases hfr : frame.regs with
    | none => rfl
    | some _ =>
      have hbad : ((fragRegs rb • ofLinux fPre) • frame).regs = some .invalid := by
        change (some (Excl.excl ⟨rb⟩) • (none : Option (Excl (DiscreteVal X86Regs)))) • frame.regs = _
        rw [hfr]; rfl
      rw [hbad] at hregIn
      exact False.elim hregIn
  have hlinIn' : AtomSep.LinuxMemRel x86VaSlotConfig s.mem s.os (fPre • frame.linux) := by
    simpa only [X86MachineFrag.op_linux, fragRegs, ofLinux, AtomSep.LinuxMemFrag.empty_op] using hlinIn
  have hlinOut := hupd frame.linux hlinIn'
  refine ⟨hva', hsig', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hregsEq : ((fragRegs rb' • ofLinux fPost) • frame).regs = some (.excl ⟨rb'⟩) := by
      change (some (Excl.excl ⟨rb'⟩) • (none : Option (Excl (DiscreteVal X86Regs)))) • frame.regs = _
      rw [hframeRegs]; rfl
    rw [hregsEq]
    exact hregs
  · rw [hfs]; exact hfsIn
  · rw [hgs]; exact hgsIn
  · rw [hcpu]; exact hcpuIn
  · rw [hmxcsr]; exact hmxIn
  · simpa only [X86MachineFrag.op_linux, fragRegs, ofLinux, AtomSep.LinuxMemFrag.empty_op] using hlinOut
/-- Lift a frame-preserving `AtomSep.LinuxMemRel` transition through a leading `fragCodeAt` instruction prefix (dropping `fragCodeAt` from the post-fragment). -/
theorem x86WorldRel_upd_linux_code {s s' : X86.State} {pc : BitVec 64} {codeBs : List (BitVec 8)}
    {rb rb' : X86Regs} {fPre fPost : AtomSep.LinuxMemFrag}
    (hupd : ∀ frame : AtomSep.LinuxMemFrag,
      AtomSep.LinuxMemRel x86VaSlotConfig s.mem s.os (fPre • frame) →
      AtomSep.LinuxMemRel x86VaSlotConfig s'.mem s'.os (fPost • frame))
    (hregs : X86Regs.ofState s' = rb')
    (hfs : s'.fsBase = s.fsBase)
    (hgs : s'.gsBase = s.gsBase)
    (hva' : X86UserVaMapped s'.mem)
    (hsig' : X86SigStateInv s')
    (hcpu : s'.cpu = s.cpu := by rfl)
    (hmxcsr : (s'.mxcsr &&& mxcsrCtrlMaskAll) = (s.mxcsr &&& mxcsrCtrlMaskAll) := by rfl) :
    ∀ frame : X86MachineFrag,
      X86WorldRel s ((fragCodeAt pc codeBs • (fragRegs rb • ofLinux fPre)) • frame) →
      X86WorldRel s' ((fragRegs rb' • ofLinux fPost) • frame) := by
  intro frame hrel
  refine x86WorldRel_upd_linux (rb := rb) hupd hregs hfs hgs hva' hsig' hcpu hmxcsr frame ⟨hrel.1, hrel.2.1, ?_⟩
  have hreassoc :
      (fragCodeAt pc codeBs • (fragRegs rb • ofLinux fPre)) • frame =
        ((fragRegs rb • ofLinux fPre) • frame) • fragCodeAt pc codeBs := by
    rw [ORA.comm (x := fragCodeAt pc codeBs), ← ORA.assoc,
      ORA.comm (x := fragCodeAt pc codeBs), ORA.assoc]
  rw [hreassoc] at hrel
  exact x86MachineRel_mono_left hrel.2.2

/-! ## 6. Byte-Slice Algebra & Persistence (`CoreId`) -/

private theorem sub_add_ofNat_toNat {a addr : BitVec 64} {n : Nat}
    (hn : n ≤ 2 ^ 64) (hge : n ≤ (a - addr).toNat) :
    (a - (addr + BitVec.ofNat 64 n)).toNat = (a - addr).toNat - n := by
  have hsub : a - (addr + BitVec.ofNat 64 n) = (a - addr) - BitVec.ofNat 64 n := by bv_omega
  rw [hsub, BitVec.toNat_sub]
  have hlt : (a - addr).toNat < 2 ^ 64 := (a - addr).isLt
  have hnlt : n < 2 ^ 64 := by omega
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnlt]
  omega
private theorem sub_add_ofNat_ge_of_lt {a addr : BitVec 64} {n m : Nat}
    (hsum : n + m ≤ 2 ^ 64) (hlt : (a - addr).toNat < n) :
    m ≤ (a - (addr + BitVec.ofNat 64 n)).toNat := by
  by_cases hm : m = 0
  · omega
  have hsub : a - (addr + BitVec.ofNat 64 n) = (a - addr) - BitVec.ofNat 64 n := by bv_omega
  rw [hsub, BitVec.toNat_sub]
  have hlt64 : (a - addr).toNat < 2 ^ 64 := (a - addr).isLt
  have hnlt : n < 2 ^ 64 := by omega
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnlt]
  omega
theorem fragPtsTo_nil (addr : BitVec 64) (dq : DFrac) :
    fragPtsTo addr dq [] = ({} : X86MachineFrag) := by
  apply X86MachineFrag.ext <;> rfl
theorem fragPtsTo_append {addr : BitVec 64} {dq : DFrac} {bs1 bs2 : List (BitVec 8)}
    (hlen : bs1.length + bs2.length ≤ 2 ^ 64) :
    fragPtsTo addr dq (bs1 ++ bs2) =
      fragPtsTo addr dq bs1 • fragPtsTo (addr + BitVec.ofNat 64 bs1.length) dq bs2 := by
  apply X86MachineFrag.ext <;> try exact (UORA.unit_left_id).symm
  apply AtomSep.LinuxMemFrag.ext <;> try exact (UORA.unit_left_id).symm
  funext a
  have h1 : bs1.length ≤ 2 ^ 64 := by omega
  have h2 : bs2.length ≤ 2 ^ 64 := by omega
  have h12 : (bs1 ++ bs2).length ≤ 2 ^ 64 := by simp [List.length_append]; exact hlen
  change (AtomSep.LinuxMemFrag.fragPtsTo addr dq (bs1 ++ bs2)).dataMem a =
    (AtomSep.LinuxMemFrag.fragPtsTo addr dq bs1).dataMem a •
      (AtomSep.LinuxMemFrag.fragPtsTo (addr + BitVec.ofNat 64 bs1.length) dq bs2).dataMem a
  simp only [AtomSep.LinuxMemFrag.fragPtsTo, h1, h2, h12, ↓reduceIte]
  by_cases hlt1 : (a - addr).toNat < bs1.length
  · have hlt12 : (a - addr).toNat < (bs1 ++ bs2).length := by rw [List.length_append]; omega
    have hge2 : ¬ (a - (addr + BitVec.ofNat 64 bs1.length)).toNat < bs2.length := by
      have := sub_add_ofNat_ge_of_lt (a := a) (addr := addr) hlen hlt1; omega
    simp only [hlt1, hlt12, hge2, ↓reduceDIte, List.getElem_append_left hlt1]; rfl
  · have hge1 : bs1.length ≤ (a - addr).toNat := by omega
    have hsub := sub_add_ofNat_toNat (a := a) (addr := addr) h1 hge1
    by_cases hlt2 : (a - (addr + BitVec.ofNat 64 bs1.length)).toNat < bs2.length
    · have hlt12 : (a - addr).toNat < (bs1 ++ bs2).length := by rw [List.length_append]; omega
      simp only [hlt1, hlt12, hlt2, ↓reduceDIte]
      have hget : (bs1 ++ bs2)[(a - addr).toNat]'hlt12 =
          bs2[(a - (addr + BitVec.ofNat 64 bs1.length)).toNat]'hlt2 := by
        rw [List.getElem_append_right hge1]; congr 1; exact hsub.symm
      rw [hget]; rfl
    · have hge12 : ¬ (a - addr).toNat < (bs1 ++ bs2).length := by rw [List.length_append]; omega
      simp only [hlt1, hge12, hlt2, ↓reduceDIte]; rfl
theorem fragPtsToUninit_zero (addr : BitVec 64) :
    fragPtsToUninit addr 0 = ({} : X86MachineFrag) := by
  apply X86MachineFrag.ext <;> rfl
theorem fragPtsToUninit_add {addr : BitVec 64} {n m : Nat} (hlen : n + m ≤ 2 ^ 64) :
    fragPtsToUninit addr (n + m) =
      fragPtsToUninit addr n • fragPtsToUninit (addr + BitVec.ofNat 64 n) m := by
  apply X86MachineFrag.ext <;> try exact (UORA.unit_left_id).symm
  apply AtomSep.LinuxMemFrag.ext <;> try exact (UORA.unit_left_id).symm
  funext a
  have h1 : n ≤ 2 ^ 64 := by omega
  have h2 : m ≤ 2 ^ 64 := by omega
  change (AtomSep.LinuxMemFrag.fragPtsToUninit addr (n + m)).dataMem a =
    (AtomSep.LinuxMemFrag.fragPtsToUninit addr n).dataMem a •
      (AtomSep.LinuxMemFrag.fragPtsToUninit (addr + BitVec.ofNat 64 n) m).dataMem a
  simp only [AtomSep.LinuxMemFrag.fragPtsToUninit, h1, h2, hlen, ↓reduceIte]
  by_cases hlt1 : (a - addr).toNat < n
  · have hlt12 : (a - addr).toNat < n + m := by omega
    have hge2 : ¬ (a - (addr + BitVec.ofNat 64 n)).toNat < m := by
      have := sub_add_ofNat_ge_of_lt (a := a) (addr := addr) hlen hlt1; omega
    simp only [hlt1, hlt12, hge2, ↓reduceIte]; rfl
  · have hge1 : n ≤ (a - addr).toNat := by omega
    have hsub := sub_add_ofNat_toNat (a := a) (addr := addr) h1 hge1
    by_cases hlt2 : (a - (addr + BitVec.ofNat 64 n)).toNat < m
    · have hlt12 : (a - addr).toNat < n + m := by omega
      simp only [hlt1, hlt12, hlt2, ↓reduceIte]; rfl
    · have hge12 : ¬ (a - addr).toNat < n + m := by omega
      simp only [hlt1, hge12, hlt2, ↓reduceIte]; rfl
theorem fragCodeAt_nil (addr : BitVec 64) :
    fragCodeAt addr [] = ({} : X86MachineFrag) := by
  apply X86MachineFrag.ext <;> rfl
theorem fragCodeAt_append {addr : BitVec 64} {bs1 bs2 : List (BitVec 8)}
    (hlen : bs1.length + bs2.length ≤ 2 ^ 64) :
    fragCodeAt addr (bs1 ++ bs2) =
      fragCodeAt addr bs1 • fragCodeAt (addr + BitVec.ofNat 64 bs1.length) bs2 := by
  apply X86MachineFrag.ext <;> try exact (UORA.unit_left_id).symm
  apply AtomSep.LinuxMemFrag.ext <;> try exact (UORA.unit_left_id).symm
  funext a
  have h1 : bs1.length ≤ 2 ^ 64 := by omega
  have h2 : bs2.length ≤ 2 ^ 64 := by omega
  have h12 : (bs1 ++ bs2).length ≤ 2 ^ 64 := by simp [List.length_append]; exact hlen
  change (AtomSep.LinuxMemFrag.fragCodeAt addr (bs1 ++ bs2)).codeMem a =
    (AtomSep.LinuxMemFrag.fragCodeAt addr bs1).codeMem a •
      (AtomSep.LinuxMemFrag.fragCodeAt (addr + BitVec.ofNat 64 bs1.length) bs2).codeMem a
  simp only [AtomSep.LinuxMemFrag.fragCodeAt, h1, h2, h12, ↓reduceIte]
  by_cases hlt1 : (a - addr).toNat < bs1.length
  · have hlt12 : (a - addr).toNat < (bs1 ++ bs2).length := by rw [List.length_append]; omega
    have hge2 : ¬ (a - (addr + BitVec.ofNat 64 bs1.length)).toNat < bs2.length := by
      have := sub_add_ofNat_ge_of_lt (a := a) (addr := addr) hlen hlt1; omega
    simp only [hlt1, hlt12, hge2, ↓reduceDIte, List.getElem_append_left hlt1]; rfl
  · have hge1 : bs1.length ≤ (a - addr).toNat := by omega
    have hsub := sub_add_ofNat_toNat (a := a) (addr := addr) h1 hge1
    by_cases hlt2 : (a - (addr + BitVec.ofNat 64 bs1.length)).toNat < bs2.length
    · have hlt12 : (a - addr).toNat < (bs1 ++ bs2).length := by rw [List.length_append]; omega
      simp only [hlt1, hlt12, hlt2, ↓reduceDIte]
      have hget : (bs1 ++ bs2)[(a - addr).toNat]'hlt12 =
          bs2[(a - (addr + BitVec.ofNat 64 bs1.length)).toNat]'hlt2 := by
        rw [List.getElem_append_right hge1]; congr 1; exact hsub.symm
      rw [hget]; rfl
    · have hge12 : ¬ (a - addr).toNat < (bs1 ++ bs2).length := by rw [List.length_append]; omega
      simp only [hlt1, hge12, hlt2, ↓reduceDIte]; rfl
theorem fragPtsTo_add_frac (addr : BitVec 64) (q1 q2 : Iris.Qp) (bs : List (BitVec 8)) :
    fragPtsTo addr (.own (q1 + q2)) bs =
      fragPtsTo addr (.own q1) bs • fragPtsTo addr (.own q2) bs := by
  apply X86MachineFrag.ext <;> try exact (UORA.unit_left_id).symm
  apply AtomSep.LinuxMemFrag.ext <;> try exact (UORA.unit_left_id).symm
  funext a
  change (AtomSep.LinuxMemFrag.fragPtsTo addr (.own (q1 + q2)) bs).dataMem a =
    (AtomSep.LinuxMemFrag.fragPtsTo addr (.own q1) bs).dataMem a •
      (AtomSep.LinuxMemFrag.fragPtsTo addr (.own q2) bs).dataMem a
  simp only [AtomSep.LinuxMemFrag.fragPtsTo]
  split
  · split
    · show some (Csum.inr (DFrac.own (q1 + q2), toAgree (DiscreteVal.mk _)) : DataCellUR) =
        some (Csum.inr (DFrac.own q1 • DFrac.own q2,
          (toAgree (DiscreteVal.mk _) : Agree (DiscreteVal (BitVec 8))) • toAgree (DiscreteVal.mk _)) : DataCellUR)
      rw [Agree.idemp]; rfl
    · rfl
  · split
    · show some (Csum.inr (DFrac.discard, badAgreeByte) : DataCellUR) =
        some (Csum.inr (DFrac.discard • DFrac.discard, badAgreeByte • badAgreeByte) : DataCellUR)
      rw [Agree.idemp]; rfl
    · rfl
instance instCoreIdFragCodeAt (addr : BitVec 64) (bs : List (BitVec 8)) :
    ORA.CoreId (fragCodeAt addr bs) where
  core_id := by
    apply congrArg some
    apply X86MachineFrag.ext <;> try rfl
    apply AtomSep.LinuxMemFrag.ext <;> try rfl
    funext a
    change ORA.core ((AtomSep.LinuxMemFrag.fragCodeAt addr bs).codeMem a) =
      (AtomSep.LinuxMemFrag.fragCodeAt addr bs).codeMem a
    simp only [AtomSep.LinuxMemFrag.fragCodeAt]
    split <;> (split <;> rfl)
instance instCoreIdFragPtsToDiscard (addr : BitVec 64) (bs : List (BitVec 8)) :
    ORA.CoreId (fragPtsTo addr .discard bs) where
  core_id := by
    apply congrArg some
    apply X86MachineFrag.ext <;> try rfl
    apply AtomSep.LinuxMemFrag.ext <;> try rfl
    funext a
    change ORA.core ((AtomSep.LinuxMemFrag.fragPtsTo addr .discard bs).dataMem a) =
      (AtomSep.LinuxMemFrag.fragPtsTo addr .discard bs).dataMem a
    simp only [AtomSep.LinuxMemFrag.fragPtsTo]
    split <;> (split <;> rfl)
instance instCoreIdFragFsBaseDiscard (v : BitVec 64) :
    ORA.CoreId (fragFsBaseAt .discard v) where
  core_id := by
    apply congrArg some
    apply X86MachineFrag.ext
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact Option.some.inj (UORA.pcore_unit (α := AtomSep.LinuxMemFrag))
instance instCoreIdFragCpu (c : CpuProfile) :
    ORA.CoreId (fragCpu c) where
  core_id := by
    apply congrArg some
    apply X86MachineFrag.ext
    · rfl
    · rfl
    · rfl
    · exact Option.some.inj (ORA.CoreId.core_id (x := (some (toAgree (DiscreteVal.mk c)) : Option (Agree (DiscreteVal CpuProfile)))))
    · rfl
    · exact Option.some.inj (UORA.pcore_unit (α := AtomSep.LinuxMemFrag))
instance instCoreIdFragMxcsrCtrl (ctrl : BitVec 32) :
    ORA.CoreId (fragMxcsrCtrl ctrl) where
  core_id := by
    apply congrArg some
    apply X86MachineFrag.ext
    · rfl
    · rfl
    · rfl
    · rfl
    · exact Option.some.inj (ORA.CoreId.core_id (x := (some (toAgree (DiscreteVal.mk ctrl)) : Option (Agree (DiscreteVal (BitVec 32))))))
    · exact Option.some.inj (UORA.pcore_unit (α := AtomSep.LinuxMemFrag))
instance instCoreIdFragFsEntriesDiscard (entries : AsmCore.FsPath → Option AsmCore.FsEntry) :
    ORA.CoreId (fragFsEntries .discard entries) where
  core_id := by
    apply congrArg some
    apply X86MachineFrag.ext <;> rfl
instance instCoreIdFragWorld {f : X86MachineFrag} [ORA.CoreId f] :
    ORA.CoreId (fragWorld f) where
  core_id := by
    show ORA.pcore ((◯V f : X86MachineUR), (UORA.unit : X86StopTraceUR × GhostUR)) = some (◯V f, UORA.unit)
    have hf : ORA.pcore f = some f := ORA.CoreId.core_id
    have h1 : ORA.pcore (◯V f : X86MachineUR) = some (◯V f) := by
      show Option.map (fun cf => View.mk none cf) (ORA.pcore f) = some (◯V f)
      rw [hf]; rfl
    have h2 : ORA.pcore (UORA.unit : X86StopTraceUR × GhostUR) = some UORA.unit := UORA.pcore_unit
    change Option.map (fun p => (p.1, p.2)) (Option.bind (ORA.pcore (◯V f : X86MachineUR))
      fun c1 => Option.map (fun c2 => (c1, c2)) (ORA.pcore (UORA.unit : X86StopTraceUR × GhostUR))) = _
    rw [h1, h2]; rfl
theorem ownFrag_persistent {f : X86MachineFrag} [ORA.CoreId f] :
    BI.Persistent (ownFrag f) := by
  unfold ownFrag
  infer_instance

/-! ## 7. Byte-Slice Update, VA-Bound, Agreement, & Disjointness Theorems -/

theorem dfrac_own_one_op_not_valid {dq : DFrac} (hv : ✓ (DFrac.own 1 • dq)) : False := by
  cases dq with
  | own q =>
    have h1 : (1 : Rat) + q.val ≤ 1 := hv
    have hpos : (0 : Rat) < q.val := q.2
    grind
  | discard =>
    have h1 : (1 : Rat) < 1 := hv
    grind
  | ownDiscard q =>
    have h1 : (1 : Rat) + q.val < 1 := hv
    have hpos : (0 : Rat) < q.val := q.2
    grind
theorem x86MachineRel_fsBase_eq {s : X86.State} {dq : DFrac} {v : BitVec 64}
    (h : X86MachineRel s (fragFsBaseAt dq v)) : s.fsBase = v :=
  (congrArg DiscreteVal.val (Agree.toAgree_inj h.2.1.2)).symm
theorem fragFsBaseAt_add_frac (q1 q2 : Iris.Qp) (v : BitVec 64) :
    fragFsBaseAt (.own (q1 + q2)) v = fragFsBaseAt (.own q1) v • fragFsBaseAt (.own q2) v := by
  apply X86MachineFrag.ext <;> try exact (UORA.unit_left_id).symm
  show (some (DFrac.own (q1 + q2), toAgree (DiscreteVal.mk v)) :
      Option (DFrac × Agree (DiscreteVal (BitVec 64)))) =
    some (DFrac.own q1 • DFrac.own q2,
      (toAgree (DiscreteVal.mk v) : Agree (DiscreteVal (BitVec 64))) • toAgree (DiscreteVal.mk v))
  rw [Agree.idemp]; rfl
/-- Permanently discard fractional ownership on `fragFsBaseAt (.own q) v` into persistent `.discard`. -/
theorem own_fsBase_persist (q : Iris.Qp) (v : BitVec 64) :
    ownFrag (fragFsBaseAt (.own q) v) ⊢ |==> ownFrag (fragFsBaseAt .discard v) := by
  refine own_frag_update fun s frame hrel => ?_
  refine ⟨hrel.1, hrel.2.1, hrel.2.2.1, ?_, hrel.2.2.2.2.1, hrel.2.2.2.2.2⟩
  have h2 := hrel.2.2.2.1
  cases hfa : frame.fsBase with
  | none =>
    change DfracAgreeOptRel s.fsBase
      ((some (DFrac.own q, toAgree (DiscreteVal.mk v)) :
        Option (DFrac × Agree (DiscreteVal (BitVec 64)))) • frame.fsBase) at h2
    rw [hfa] at h2
    change DfracAgreeOptRel s.fsBase
      ((some (DFrac.discard, toAgree (DiscreteVal.mk v)) :
        Option (DFrac × Agree (DiscreteVal (BitVec 64)))) • frame.fsBase)
    rw [hfa]
    exact ⟨trivial, h2.2⟩
  | some p =>
    rcases p with ⟨dqf, agf⟩
    change DfracAgreeOptRel s.fsBase
      ((some (DFrac.own q, toAgree (DiscreteVal.mk v)) :
        Option (DFrac × Agree (DiscreteVal (BitVec 64)))) • frame.fsBase) at h2
    rw [hfa] at h2
    change DfracAgreeOptRel s.fsBase
      ((some (DFrac.discard, toAgree (DiscreteVal.mk v)) :
        Option (DFrac × Agree (DiscreteVal (BitVec 64)))) • frame.fsBase)
    rw [hfa]
    have hdq' : ✓ (DFrac.discard • dqf) := by
      cases dqf with
      | discard => trivial
      | own qf =>
        have hsum : q.val + qf.val ≤ 1 := h2.1
        have hqpos : (0 : Rat) < q.val := q.2
        show qf.val < 1; grind
      | ownDiscard qf =>
        have hsum : q.val + qf.val < 1 := h2.1
        have hqpos : (0 : Rat) < q.val := q.2
        show qf.val < 1; grind
    exact ⟨hdq', h2.2⟩
theorem own_fsBase_agree {dq1 dq2 : DFrac} {v1 v2 : BitVec 64} :
    iprop(ownFrag (fragFsBaseAt dq1 v1) ∗ ownFrag (fragFsBaseAt dq2 v2)) ⊢ ⌜v1 = v2⌝ := by
  rw [← ownFrag_op]
  refine (own_frag_valid _).trans (BI.pure_mono ?_)
  rintro ⟨s, _, _, hrel⟩
  have h1 : s.fsBase = v1 := x86MachineRel_fsBase_eq (x86MachineRel_mono_left hrel)
  have h2 : s.fsBase = v2 := x86MachineRel_fsBase_eq
    (x86MachineRel_mono_left (by rw [ORA.comm] at hrel; exact hrel))
  exact h1.symm.trans h2
theorem x86MachineRel_cpu_eq {s : X86.State} {c : CpuProfile}
    (h : X86MachineRel s (fragCpu c)) : s.cpu = c :=
  (congrArg DiscreteVal.val (Agree.toAgree_inj h.2.2.2.1)).symm

theorem own_cpu_agree {c1 c2 : CpuProfile} :
    iprop(ownFrag (fragCpu c1) ∗ ownFrag (fragCpu c2)) ⊢ ⌜c1 = c2⌝ := by
  rw [← ownFrag_op]
  refine (own_frag_valid _).trans (BI.pure_mono ?_)
  rintro ⟨s, _, _, hrel⟩
  have h1 : s.cpu = c1 := x86MachineRel_cpu_eq (x86MachineRel_mono_left hrel)
  have h2 : s.cpu = c2 := x86MachineRel_cpu_eq
    (x86MachineRel_mono_left (by rw [ORA.comm] at hrel; exact hrel))
  exact h1.symm.trans h2

theorem x86MachineRel_mxcsrCtrl_eq {s : X86.State} {ctrl : BitVec 32}
    (h : X86MachineRel s (fragMxcsrCtrl ctrl)) : (s.mxcsr &&& mxcsrCtrlMaskAll) = ctrl :=
  (congrArg DiscreteVal.val (Agree.toAgree_inj h.2.2.2.2.1)).symm

theorem own_mxcsrCtrl_agree {c1 c2 : BitVec 32} :
    iprop(ownFrag (fragMxcsrCtrl c1) ∗ ownFrag (fragMxcsrCtrl c2)) ⊢ ⌜c1 = c2⌝ := by
  rw [← ownFrag_op]
  refine (own_frag_valid _).trans (BI.pure_mono ?_)
  rintro ⟨s, _, _, hrel⟩
  have h1 : (s.mxcsr &&& mxcsrCtrlMaskAll) = c1 := x86MachineRel_mxcsrCtrl_eq (x86MachineRel_mono_left hrel)
  have h2 : (s.mxcsr &&& mxcsrCtrlMaskAll) = c2 := x86MachineRel_mxcsrCtrl_eq
    (x86MachineRel_mono_left (by rw [ORA.comm] at hrel; exact hrel))
  exact h1.symm.trans h2

private theorem ptsTo_len_le_of_rel {s : X86.State} {addr : BitVec 64} {dq : DFrac}
    {bs : List (BitVec 8)} (hrel : X86MachineRel s (fragPtsTo addr dq bs)) :
    bs.length ≤ 2 ^ 64 :=
  Classical.byContradiction fun hgt => by
    have h0 := hrel.2.2.2.2.2.1 0#64 (Csum.inr (DFrac.discard, badAgreeByte)) (by
      simp only [fragPtsTo, ofLinux, AtomSep.LinuxMemFrag.fragPtsTo, hgt, ↓reduceIte, beq_self_eq_true])
    exact AtomSep.badAgreeByte_not_valid (dataCellRel_valid h0).2
private theorem ptsToUninit_len_le_of_rel {s : X86.State} {addr : BitVec 64} {n : Nat}
    (hrel : X86MachineRel s (fragPtsToUninit addr n)) :
    n ≤ 2 ^ 64 :=
  Classical.byContradiction fun hgt =>
    hrel.2.2.2.2.2.1 0#64 Csum.invalid (by
      simp only [fragPtsToUninit, ofLinux, AtomSep.LinuxMemFrag.fragPtsToUninit, hgt, ↓reduceIte,
        beq_self_eq_true])
private theorem dataCell_at_ptsTo_some {addr a : BitVec 64} {dq : DFrac} {bs : List (BitVec 8)}
    (hlen : bs.length ≤ 2 ^ 64) (hIdx : (a - addr).toNat < bs.length) :
    (fragPtsTo addr dq bs).linux.dataMem a =
      some (Csum.inr (dq, toAgree ⟨bs[(a - addr).toNat]'hIdx⟩) : DataCellUR) := by
  simp only [fragPtsTo, ofLinux, AtomSep.LinuxMemFrag.fragPtsTo, hlen, ↓reduceIte, hIdx, ↓reduceDIte]
private theorem dataCell_at_ptsTo_none {addr a : BitVec 64} {dq : DFrac} {bs : List (BitVec 8)}
    (hlen : bs.length ≤ 2 ^ 64) (hIdx : ¬ (a - addr).toNat < bs.length) :
    (fragPtsTo addr dq bs).linux.dataMem a = none := by
  simp only [fragPtsTo, ofLinux, AtomSep.LinuxMemFrag.fragPtsTo, hlen, ↓reduceIte, hIdx, ↓reduceDIte]
private theorem dataCell_at_uninit_some {addr a : BitVec 64} {n : Nat}
    (hlen : n ≤ 2 ^ 64) (hIdx : (a - addr).toNat < n) :
    (fragPtsToUninit addr n).linux.dataMem a = some (Csum.inl (Excl.excl ⟨DataExclTag.uninit⟩) : DataCellUR) := by
  simp only [fragPtsToUninit, ofLinux, AtomSep.LinuxMemFrag.fragPtsToUninit, hlen, ↓reduceIte, hIdx]
private theorem dataCell_at_uninit_none {addr a : BitVec 64} {n : Nat}
    (hlen : n ≤ 2 ^ 64) (hIdx : ¬ (a - addr).toNat < n) :
    (fragPtsToUninit addr n).linux.dataMem a = none := by
  simp only [fragPtsToUninit, ofLinux, AtomSep.LinuxMemFrag.fragPtsToUninit, hlen, ↓reduceIte, hIdx]
/-- Discard byte contents of exclusively owned `fragPtsTo addr (.own 1) bs` into `fragPtsToUninit`. -/
theorem own_ptsTo_to_uninit (addr : BitVec 64) (bs : List (BitVec 8)) :
    ownFrag (fragPtsTo addr (.own 1) bs) ⊢ |==> ownFrag (fragPtsToUninit addr bs.length) := by
  refine own_frag_update fun s frame hrel => ?_
  have hlen : bs.length ≤ 2 ^ 64 := ptsTo_len_le_of_rel (x86MachineRel_mono_left hrel.2.2)
  refine ⟨hrel.1, hrel.2.1, hrel.2.2.1, hrel.2.2.2.1, hrel.2.2.2.2.1, hrel.2.2.2.2.2.1, hrel.2.2.2.2.2.2.1, ?_, hrel.2.2.2.2.2.2.2.2⟩
  have h4 := hrel.2.2.2.2.2.2.2.1
  intro a c hc
  by_cases hIdx : (a - addr).toNat < bs.length
  · have hda := dataCell_at_ptsTo_some (dq := DFrac.own 1) hlen hIdx
    have hua := dataCell_at_uninit_some hlen hIdx
    have hfNone : frame.linux.dataMem a = none := by
      cases hfa : frame.linux.dataMem a with
      | none => rfl
      | some cf =>
        have hrelA := h4 a ((Csum.inr (DFrac.own 1, toAgree ⟨bs[(a - addr).toNat]'hIdx⟩) : DataCellUR) • cf) (by
          show (fragPtsTo addr (.own 1) bs).linux.dataMem a • frame.linux.dataMem a = _
          rw [hda, hfa]; rfl)
        have hv := dataCellRel_valid hrelA
        rcases cf with _ | ⟨dqf, _⟩ | _
        · exact False.elim hv
        · exact False.elim (dfrac_own_one_op_not_valid hv.1)
        · exact False.elim hv
    have hrelA := h4 a (Csum.inr (DFrac.own 1, toAgree ⟨bs[(a - addr).toNat]'hIdx⟩) : DataCellUR) (by
      show (fragPtsTo addr (.own 1) bs).linux.dataMem a • frame.linux.dataMem a = _
      rw [hda, hfNone]; rfl)
    obtain ⟨_, _, _, hnlf, _, hperm⟩ := hrelA
    have hcEq : c = Csum.inl (Excl.excl ⟨DataExclTag.uninit⟩) := by
      change (fragPtsToUninit addr bs.length).linux.dataMem a • frame.linux.dataMem a = some c at hc
      rw [hua, hfNone] at hc
      exact (Option.some.inj hc).symm
    subst hcEq
    exact ⟨hperm, hnlf⟩
  · have hda := dataCell_at_ptsTo_none (dq := DFrac.own 1) hlen hIdx
    have hua := dataCell_at_uninit_none hlen hIdx
    have hcEq : frame.linux.dataMem a = some c := by
      change (fragPtsToUninit addr bs.length).linux.dataMem a • frame.linux.dataMem a = some c at hc
      rw [hua] at hc
      exact hc
    exact h4 a c (by
      show (fragPtsTo addr (.own 1) bs).linux.dataMem a • frame.linux.dataMem a = some c
      rw [hda, hcEq]; rfl)
/-- Permanently discard fractional ownership on `fragPtsTo addr (.own q) bs` into persistent `.discard`. -/
theorem own_ptsTo_persist (addr : BitVec 64) (q : Iris.Qp) (bs : List (BitVec 8)) :
    ownFrag (fragPtsTo addr (.own q) bs) ⊢ |==> ownFrag (fragPtsTo addr .discard bs) := by
  refine own_frag_update fun s frame hrel => ?_
  have hlen : bs.length ≤ 2 ^ 64 := ptsTo_len_le_of_rel (x86MachineRel_mono_left hrel.2.2)
  refine ⟨hrel.1, hrel.2.1, hrel.2.2.1, hrel.2.2.2.1, hrel.2.2.2.2.1, hrel.2.2.2.2.2.1, hrel.2.2.2.2.2.2.1, ?_, hrel.2.2.2.2.2.2.2.2⟩
  have h4 := hrel.2.2.2.2.2.2.2.1
  intro a c hc
  by_cases hIdx : (a - addr).toNat < bs.length
  · have hda := dataCell_at_ptsTo_some (dq := DFrac.own q) hlen hIdx
    have hdd := dataCell_at_ptsTo_some (dq := DFrac.discard) hlen hIdx
    cases hfa : frame.linux.dataMem a with
    | none =>
      have hrelA := h4 a (Csum.inr (DFrac.own q, toAgree ⟨bs[(a - addr).toNat]'hIdx⟩) : DataCellUR) (by
        show (fragPtsTo addr (.own q) bs).linux.dataMem a • frame.linux.dataMem a = _
        rw [hda, hfa]; rfl)
      obtain ⟨_, b, hag, hnlf, hr8, hperm⟩ := hrelA
      have hcEq : c = Csum.inr (DFrac.discard, toAgree ⟨bs[(a - addr).toNat]'hIdx⟩) := by
        change (fragPtsTo addr .discard bs).linux.dataMem a • frame.linux.dataMem a = some c at hc
        rw [hdd, hfa] at hc
        exact (Option.some.inj hc).symm
      subst hcEq
      refine ⟨trivial, b, hag, hnlf, hr8, ?_⟩
      change s.mem.perm a = some AsmCore.Perm.rw at hperm
      rw [hperm]; rfl
    | some cf =>
      have hrelA := h4 a ((Csum.inr (DFrac.own q, toAgree ⟨bs[(a - addr).toNat]'hIdx⟩) : DataCellUR) • cf) (by
        show (fragPtsTo addr (.own q) bs).linux.dataMem a • frame.linux.dataMem a = _
        rw [hda, hfa]; rfl)
      rcases cf with _ | ⟨dqf, agf⟩ | _
      · exact False.elim hrelA
      · obtain ⟨hdq, b, hag, hnlf, hr8, hperm⟩ := hrelA
        have hcEq : c = Csum.inr (DFrac.discard • dqf,
            (toAgree (DiscreteVal.mk (bs[(a - addr).toNat]'hIdx)) : Agree (DiscreteVal (BitVec 8))) • agf) := by
          change (fragPtsTo addr .discard bs).linux.dataMem a • frame.linux.dataMem a = some c at hc
          rw [hdd, hfa] at hc
          exact (Option.some.inj hc).symm
        subst hcEq
        have hdq' : ✓ (DFrac.discard • dqf) := by
          cases dqf with
          | discard => trivial
          | own qf =>
            have hsum : q.val + qf.val ≤ 1 := hdq
            have hqpos : (0 : Rat) < q.val := q.2
            show qf.val < 1; grind
          | ownDiscard qf =>
            have hsum : q.val + qf.val < 1 := hdq
            have hqpos : (0 : Rat) < q.val := q.2
            show qf.val < 1; grind
        refine ⟨hdq', b, hag, hnlf, hr8, ?_⟩
        cases dqf with
        | discard =>
          change s.mem.perm a = some AsmCore.Perm.rw at hperm
          show (s.mem.perm a).r = true
          rw [hperm]; rfl
        | own _ | ownDiscard _ =>
          exact hperm
      · exact False.elim hrelA
  · have hda := dataCell_at_ptsTo_none (dq := DFrac.own q) hlen hIdx
    have hdd := dataCell_at_ptsTo_none (dq := DFrac.discard) hlen hIdx
    have hcEq : frame.linux.dataMem a = some c := by
      change (fragPtsTo addr .discard bs).linux.dataMem a • frame.linux.dataMem a = some c at hc
      rw [hdd] at hc
      exact hc
    exact h4 a c (by
      show (fragPtsTo addr (.own q) bs).linux.dataMem a • frame.linux.dataMem a = some c
      rw [hda, hcEq]; rfl)
theorem own_ptsTo_length_le (addr : BitVec 64) (dq : DFrac) (bs : List (BitVec 8)) :
    ownFrag (fragPtsTo addr dq bs) ⊢ ⌜bs.length ≤ 2 ^ 64⌝ :=
  (own_frag_valid _).trans (BI.pure_mono fun ⟨_, _, _, hrel⟩ => ptsTo_len_le_of_rel hrel)
theorem own_ptsToUninit_length_le (addr : BitVec 64) (n : Nat) :
    ownFrag (fragPtsToUninit addr n) ⊢ ⌜n ≤ 2 ^ 64⌝ :=
  (own_frag_valid _).trans (BI.pure_mono fun ⟨_, _, _, hrel⟩ => ptsToUninit_len_le_of_rel hrel)
private theorem va_bound_of_all_mapped {m : X86.Memory} (hva : X86UserVaMapped m)
    {addr : BitVec 64} {n : Nat} (hpos : 0 < n) (hn : n ≤ 2 ^ 64)
    (hm : ∀ i < n, (m.perm (addr + BitVec.ofNat 64 i)).mapped = true) :
    addr.toNat + n ≤ X86_USER_VA_LIMIT.toNat :=
  AtomSep.va_bound_of_userVaMappedCore x86VaSlotConfig.vaLimit_le hva hpos hn hm
private theorem ptsTo_va_bound_of_rel {s : X86.State} (hva : X86UserVaMapped s.mem)
    {addr : BitVec 64} {dq : DFrac} {bs : List (BitVec 8)}
    (hpos : 0 < bs.length) (hrel : X86MachineRel s (fragPtsTo addr dq bs)) :
    addr.toNat + bs.length ≤ X86_USER_VA_LIMIT.toNat := by
  have hlen := ptsTo_len_le_of_rel hrel
  refine va_bound_of_all_mapped hva hpos hlen fun i hi => ?_
  have hi64 : i < 2 ^ 64 := by omega
  have hdiff : ((addr + BitVec.ofNat 64 i) - addr).toNat = i := by
    have : (addr + BitVec.ofNat 64 i) - addr = BitVec.ofNat 64 i := by bv_omega
    rw [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64]
  have hIdx : ((addr + BitVec.ofNat 64 i) - addr).toNat < bs.length := by rw [hdiff]; exact hi
  have hc := hrel.2.2.2.2.2.1 (addr + BitVec.ofNat 64 i) _ (dataCell_at_ptsTo_some hlen hIdx)
  obtain ⟨_, _, _, _, _, hp⟩ := hc
  cases dq with
  | discard =>
    cases hpa : s.mem.perm (addr + BitVec.ofNat 64 i) with
    | none => rw [hpa] at hp; cases hp
    | some _ => rfl
  | own _ | ownDiscard _ =>
    change s.mem.perm (addr + BitVec.ofNat 64 i) = some AsmCore.Perm.rw at hp
    rw [hp]; rfl
private theorem ptsToUninit_va_bound_of_rel {s : X86.State} (hva : X86UserVaMapped s.mem)
    {addr : BitVec 64} {n : Nat}
    (hpos : 0 < n) (hrel : X86MachineRel s (fragPtsToUninit addr n)) :
    addr.toNat + n ≤ X86_USER_VA_LIMIT.toNat := by
  have hlen := ptsToUninit_len_le_of_rel hrel
  refine va_bound_of_all_mapped hva hpos hlen fun i hi => ?_
  have hi64 : i < 2 ^ 64 := by omega
  have hdiff : ((addr + BitVec.ofNat 64 i) - addr).toNat = i := by
    have : (addr + BitVec.ofNat 64 i) - addr = BitVec.ofNat 64 i := by bv_omega
    rw [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64]
  have hIdx : ((addr + BitVec.ofNat 64 i) - addr).toNat < n := by rw [hdiff]; exact hi
  have hc := hrel.2.2.2.2.2.1 (addr + BitVec.ofNat 64 i) _ (dataCell_at_uninit_some hlen hIdx)
  rw [hc.1]; rfl
theorem own_ptsTo_va_bound {addr : BitVec 64} {dq : DFrac} {bs : List (BitVec 8)}
    (hne : bs ≠ []) :
    ownFrag (fragPtsTo addr dq bs) ⊢ ⌜addr.toNat + bs.length ≤ X86_USER_VA_LIMIT.toNat⌝ := by
  refine (own_frag_valid _).trans (BI.pure_mono ?_)
  rintro ⟨s, hva, _, hrel⟩
  have hpos : 0 < bs.length := by cases bs with | nil => exact absurd rfl hne | cons _ _ => exact Nat.zero_lt_succ _
  exact ptsTo_va_bound_of_rel hva hpos hrel
theorem own_ptsToUninit_va_bound {addr : BitVec 64} {n : Nat} (hpos : 0 < n) :
    ownFrag (fragPtsToUninit addr n) ⊢ ⌜addr.toNat + n ≤ X86_USER_VA_LIMIT.toNat⌝ :=
  (own_frag_valid _).trans (BI.pure_mono fun ⟨_, hva, _, hrel⟩ => ptsToUninit_va_bound_of_rel hva hpos hrel)
theorem own_ptsToUninit_disjoint_ptsTo {a1 : BitVec 64} {n : Nat} {a2 : BitVec 64}
    {dq : DFrac} {bs : List (BitVec 8)} :
    iprop(ownFrag (fragPtsToUninit a1 n) ∗ ownFrag (fragPtsTo a2 dq bs)) ⊢
      ⌜n = 0 ∨ bs.length = 0 ∨ a1.toNat + n ≤ a2.toNat ∨ a2.toNat + bs.length ≤ a1.toNat⌝ := by
  rw [← ownFrag_op]
  refine (own_frag_valid _).trans (BI.pure_mono ?_)
  rintro ⟨s, hva, _, hrel⟩
  by_cases hn0 : n = 0
  · exact Or.inl hn0
  by_cases hbs0 : bs.length = 0
  · exact Or.inr (Or.inl hbs0)
  have h1 : X86MachineRel s (fragPtsToUninit a1 n) := x86MachineRel_mono_left hrel
  have h2 : X86MachineRel s (fragPtsTo a2 dq bs) :=
    x86MachineRel_mono_left (by rw [ORA.comm] at hrel; exact hrel)
  have hlen1 := ptsToUninit_len_le_of_rel h1
  have hlen2 := ptsTo_len_le_of_rel h2
  have hbnd1 := ptsToUninit_va_bound_of_rel hva (by omega) h1
  have hbnd2 := ptsTo_va_bound_of_rel hva (by omega) h2
  exact Classical.byContradiction fun hover => by
    let p : BitVec 64 := BitVec.ofNat 64 (max a1.toNat a2.toNat)
    have hlim64 : X86_USER_VA_LIMIT.toNat < 2 ^ 64 := by decide
    have hp_toNat : p.toNat = max a1.toNat a2.toNat := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hd1 : (p - a1).toNat < n := by rw [BitVec.toNat_sub, hp_toNat]; omega
    have hd2 : (p - a2).toNat < bs.length := by rw [BitVec.toNat_sub, hp_toNat]; omega
    have heq : (fragPtsToUninit a1 n • fragPtsTo a2 dq bs).linux.dataMem p =
        some ((Csum.inl (Excl.excl ⟨DataExclTag.uninit⟩) : DataCellUR) •
          (Csum.inr (dq, toAgree (DiscreteVal.mk (bs[(p - a2).toNat]'hd2))) : DataCellUR)) := by
      show (fragPtsToUninit a1 n).linux.dataMem p • (fragPtsTo a2 dq bs).linux.dataMem p = _
      rw [dataCell_at_uninit_some hlen1 hd1, dataCell_at_ptsTo_some hlen2 hd2]; rfl
    exact hrel.2.2.2.2.2.1 p _ heq
theorem own_ptsToUninit_disjoint_uninit {a1 : BitVec 64} {n1 : Nat} {a2 : BitVec 64} {n2 : Nat} :
    iprop(ownFrag (fragPtsToUninit a1 n1) ∗ ownFrag (fragPtsToUninit a2 n2)) ⊢
      ⌜n1 = 0 ∨ n2 = 0 ∨ a1.toNat + n1 ≤ a2.toNat ∨ a2.toNat + n2 ≤ a1.toNat⌝ := by
  rw [← ownFrag_op]
  refine (own_frag_valid _).trans (BI.pure_mono ?_)
  rintro ⟨s, hva, _, hrel⟩
  by_cases hn1 : n1 = 0
  · exact Or.inl hn1
  by_cases hn2 : n2 = 0
  · exact Or.inr (Or.inl hn2)
  have h1 : X86MachineRel s (fragPtsToUninit a1 n1) := x86MachineRel_mono_left hrel
  have h2 : X86MachineRel s (fragPtsToUninit a2 n2) :=
    x86MachineRel_mono_left (by rw [ORA.comm] at hrel; exact hrel)
  have hlen1 := ptsToUninit_len_le_of_rel h1
  have hlen2 := ptsToUninit_len_le_of_rel h2
  have hbnd1 := ptsToUninit_va_bound_of_rel hva (by omega) h1
  have hbnd2 := ptsToUninit_va_bound_of_rel hva (by omega) h2
  exact Classical.byContradiction fun hover => by
    let p : BitVec 64 := BitVec.ofNat 64 (max a1.toNat a2.toNat)
    have hlim64 : X86_USER_VA_LIMIT.toNat < 2 ^ 64 := by decide
    have hp_toNat : p.toNat = max a1.toNat a2.toNat := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hd1 : (p - a1).toNat < n1 := by rw [BitVec.toNat_sub, hp_toNat]; omega
    have hd2 : (p - a2).toNat < n2 := by rw [BitVec.toNat_sub, hp_toNat]; omega
    have heq : (fragPtsToUninit a1 n1 • fragPtsToUninit a2 n2).linux.dataMem p =
        some ((Csum.inl (Excl.excl ⟨DataExclTag.uninit⟩) : DataCellUR) •
          Csum.inl (Excl.excl ⟨DataExclTag.uninit⟩)) := by
      show (fragPtsToUninit a1 n1).linux.dataMem p • (fragPtsToUninit a2 n2).linux.dataMem p = _
      rw [dataCell_at_uninit_some hlen1 hd1, dataCell_at_uninit_some hlen2 hd2]; rfl
    exact hrel.2.2.2.2.2.1 p _ heq
theorem own_codeAt_length_le (addr : BitVec 64) (bs : List (BitVec 8)) :
    ownFrag (fragCodeAt addr bs) ⊢ ⌜bs.length ≤ 2 ^ 64⌝ := by
  refine (own_frag_valid _).trans (BI.pure_mono ?_)
  rintro ⟨s, _, _, hrel⟩
  exact Classical.byContradiction fun hgt => by
    obtain ⟨b, hag, _⟩ := hrel.2.2.2.2.2.2.1 0#64 badAgreeByte (by
      simp only [fragCodeAt, ofLinux, AtomSep.LinuxMemFrag.fragCodeAt, hgt, ↓reduceIte,
        beq_self_eq_true])
    have hv : ✓ badAgreeByte := by rw [hag]; exact Agree.toAgree_valid
    exact AtomSep.badAgreeByte_not_valid hv
theorem own_ptsTo_agree {addr : BitVec 64} {dq1 dq2 : DFrac} {bs1 bs2 : List (BitVec 8)} :
    iprop(ownFrag (fragPtsTo addr dq1 bs1) ∗ ownFrag (fragPtsTo addr dq2 bs2)) ⊢
      ⌜bs1.length = bs2.length → bs1 = bs2⌝ := by
  rw [← ownFrag_op]
  refine (own_frag_valid _).trans (BI.pure_mono ?_)
  rintro ⟨s, _, _, hrel⟩ hlenEq
  have h1 : X86MachineRel s (fragPtsTo addr dq1 bs1) := x86MachineRel_mono_left hrel
  have h2 : X86MachineRel s (fragPtsTo addr dq2 bs2) :=
    x86MachineRel_mono_left (by rw [ORA.comm] at hrel; exact hrel)
  have hle1 := ptsTo_len_le_of_rel h1
  have hle2 := ptsTo_len_le_of_rel h2
  refine List.ext_getElem hlenEq fun i hi1 hi2 => ?_
  have hi64 : i < 2 ^ 64 := by omega
  have hdiff : ((addr + BitVec.ofNat 64 i) - addr).toNat = i := by
    have : (addr + BitVec.ofNat 64 i) - addr = BitVec.ofNat 64 i := by bv_omega
    rw [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64]
  have hidx1 : ((addr + BitVec.ofNat 64 i) - addr).toNat < bs1.length := by rw [hdiff]; exact hi1
  have hidx2 : ((addr + BitVec.ofNat 64 i) - addr).toNat < bs2.length := by rw [hdiff]; exact hi2
  obtain ⟨_, b1, hag1, _, hr1, _⟩ := h1.2.2.2.2.2.1 _ _ (dataCell_at_ptsTo_some hle1 hidx1)
  obtain ⟨_, b2, hag2, _, hr2, _⟩ := h2.2.2.2.2.2.1 _ _ (dataCell_at_ptsTo_some hle2 hidx2)
  have hb1 : bs1[i]'hi1 = b1 := by
    have h' : bs1[(addr + BitVec.ofNat 64 i - addr).toNat]'hidx1 = b1 :=
      congrArg DiscreteVal.val (Agree.toAgree_inj hag1)
    simpa only [hdiff] using h'
  have hb2 : bs2[i]'hi2 = b2 := by
    have h' : bs2[(addr + BitVec.ofNat 64 i - addr).toNat]'hidx2 = b2 :=
      congrArg DiscreteVal.val (Agree.toAgree_inj hag2)
    simpa only [hdiff] using h'
  rw [hb1, hb2, ← hr1, ← hr2]
theorem own_mappedPageTok_excl (p : Nat) :
    iprop(ownFrag (fragMappedPageTok p) ∗ ownFrag (fragMappedPageTok p)) ⊢ ⌜False⌝ := by
  rw [← ownFrag_op]
  refine (own_frag_valid _).trans (BI.pure_mono ?_)
  rintro ⟨s, _, _, hrel⟩
  exact AtomSep.LinuxMemFrag.fragMappedPageTok_op_self_not_valid p
    (AtomSep.linuxMemRel_valid hrel.2.2.2.2.2)

/-! ## 7. Initial Memory Pool & Whole-State World Fragments (`fragMemPool`, `initWorldFrag`) -/

/-- Memory-pool fragment owning every byte in `dom` of concrete memory `m`: - `Perm.rw` non-lazy-free bytes with full ownership `.own 1`, - `Perm.ro` / `Perm.rx` non-lazy-free bytes with persistent `.discard` data ownership, - `Perm.rx` non-lazy-free bytes with persistent code-memory ownership. -/
@[expose] def fragMemPool (m : X86.Memory) (dom : BitVec 64 → Bool) : X86MachineFrag :=
  ofLinux {
    dataMem := fun a =>
      if dom a then
        if m.perm a == some AsmCore.Perm.rw then
          if !m.isLazyFree a then
            some (.inr (.own 1, toAgree ⟨m.read8 a⟩))
          else
            none
        else if (m.perm a == some AsmCore.Perm.ro || m.perm a == some AsmCore.Perm.rx) &&
            !m.isLazyFree a then
          some (.inr (.discard, toAgree ⟨m.read8 a⟩))
        else
          none
      else
        none
    codeMem := fun a =>
      if dom a && m.perm a == some AsmCore.Perm.rx && !m.isLazyFree a then
        some (toAgree ⟨m.read8 a⟩)
      else
        none
    os := {}
  }
theorem fragMemPool_false (m : X86.Memory) :
    fragMemPool m (fun _ => false) = ({} : X86MachineFrag) := by
  apply X86MachineFrag.ext <;> rfl
private theorem opt_op_none_x86 {α : Type} [CMRA α] (x : Option α) :
    x • (none : Option α) = x := by cases x <;> rfl
theorem fragMemPool_disjoint (m : X86.Memory) {d1 d2 : BitVec 64 → Bool}
    (hdisj : ∀ a, !(d1 a && d2 a) = true) :
    fragMemPool m (fun a => d1 a || d2 a) = fragMemPool m d1 • fragMemPool m d2 := by
  apply X86MachineFrag.ext <;> try exact (UORA.unit_left_id).symm
  apply AtomSep.LinuxMemFrag.ext <;> try exact (UORA.unit_left_id).symm
  · funext a
    have hd := hdisj a
    change (fragMemPool m (fun x => d1 x || d2 x)).linux.dataMem a =
      (fragMemPool m d1).linux.dataMem a • (fragMemPool m d2).linux.dataMem a
    cases h1 : d1 a <;> cases h2 : d2 a
    · simp only [fragMemPool, ofLinux, h1, h2, Bool.false_or, Bool.false_eq_true, ↓reduceIte]; rfl
    · simp only [fragMemPool, ofLinux, h1, h2, Bool.false_or, Bool.false_eq_true, ↓reduceIte]; rfl
    · have hr : (fragMemPool m d2).linux.dataMem a = none := by
        simp only [fragMemPool, ofLinux, h2, Bool.false_eq_true, ↓reduceIte]
      rw [hr, opt_op_none_x86]
      simp only [fragMemPool, ofLinux, h1, Bool.true_or]
    · simp only [h1, h2, Bool.and_true] at hd; cases hd
  · funext a
    have hd := hdisj a
    change (fragMemPool m (fun x => d1 x || d2 x)).linux.codeMem a =
      (fragMemPool m d1).linux.codeMem a • (fragMemPool m d2).linux.codeMem a
    cases h1 : d1 a <;> cases h2 : d2 a
    · simp only [fragMemPool, ofLinux, h1, h2, Bool.false_or, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; rfl
    · simp only [fragMemPool, ofLinux, h1, h2, Bool.false_or, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; rfl
    · have hr : (fragMemPool m d2).linux.codeMem a = none := by
        simp only [fragMemPool, ofLinux, h2, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [hr, opt_op_none_x86]
      simp only [fragMemPool, ofLinux, h1, Bool.true_or]
    · simp only [h1, h2, Bool.and_true] at hd; cases hd
theorem fragMemPool_carve (m : X86.Memory) {dom sub : BitVec 64 → Bool}
    (hsub : ∀ a, sub a = true → dom a = true) :
    fragMemPool m dom = fragMemPool m sub • fragMemPool m (fun a => dom a && !sub a) := by
  have heq : dom = (fun a => sub a || (dom a && !sub a)) := by
    funext a
    cases hs : sub a
    · simp
    · simp [hsub a hs]
  conv => lhs; rw [heq]
  exact fragMemPool_disjoint m fun a => by cases sub a <;> simp
private theorem memPool_addr_eq (addr a : BitVec 64) :
    addr + BitVec.ofNat 64 (a - addr).toNat = a := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
theorem fragMemPool_range_rx (m : X86.Memory) (addr : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length ≤ 2 ^ 64)
    (hrx : ∀ i (hi : i < bs.length),
      m.perm (addr + BitVec.ofNat 64 i) = some AsmCore.Perm.rx ∧
      m.isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
      m.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi) :
    fragMemPool m (fun a => decide ((a - addr).toNat < bs.length)) =
      fragCodeAt addr bs • fragPtsTo addr .discard bs := by
  apply X86MachineFrag.ext <;> try exact (UORA.unit_left_id).symm
  apply AtomSep.LinuxMemFrag.ext <;> try exact (UORA.unit_left_id).symm
  · funext a
    change (fragMemPool m (fun x => decide ((x - addr).toNat < bs.length))).linux.dataMem a =
      (fragCodeAt addr bs).linux.dataMem a • (fragPtsTo addr .discard bs).linux.dataMem a
    have hcl : (fragCodeAt addr bs).linux.dataMem a = none := rfl
    rw [hcl, show (none : Option DataCellUR) • _ = _ from rfl]
    by_cases hlt : (a - addr).toNat < bs.length
    · have ⟨hp, hlf, hr⟩ := hrx (a - addr).toNat hlt
      rw [memPool_addr_eq] at hp hlf hr
      simp only [fragMemPool, fragPtsTo, ofLinux, AtomSep.LinuxMemFrag.fragPtsTo,
        hlen, hlt, decide_eq_true_eq, ↓reduceIte, ↓reduceDIte, hp, hlf, hr]
      rfl
    · simp only [fragMemPool, fragPtsTo, ofLinux, AtomSep.LinuxMemFrag.fragPtsTo,
        hlen, hlt, decide_eq_true_eq, ↓reduceIte, ↓reduceDIte]; rfl
  · funext a
    change (fragMemPool m (fun x => decide ((x - addr).toNat < bs.length))).linux.codeMem a =
      (fragCodeAt addr bs).linux.codeMem a • (fragPtsTo addr .discard bs).linux.codeMem a
    have hcr : (fragPtsTo addr .discard bs).linux.codeMem a = none := rfl
    rw [hcr, opt_op_none_x86]
    by_cases hlt : (a - addr).toNat < bs.length
    · have ⟨hp, hlf, hr⟩ := hrx (a - addr).toNat hlt
      rw [memPool_addr_eq] at hp hlf hr
      simp only [fragMemPool, fragCodeAt, ofLinux, AtomSep.LinuxMemFrag.fragCodeAt,
        hlen, hlt, decide_eq_true_eq, ↓reduceIte, ↓reduceDIte, hp, hlf, hr]
      rfl
    · simp only [fragMemPool, fragCodeAt, ofLinux, AtomSep.LinuxMemFrag.fragCodeAt,
        hlen, hlt, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
theorem fragMemPool_range_ro (m : X86.Memory) (addr : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length ≤ 2 ^ 64)
    (hro : ∀ i (hi : i < bs.length),
      m.perm (addr + BitVec.ofNat 64 i) = some AsmCore.Perm.ro ∧
      m.isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
      m.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi) :
    fragMemPool m (fun a => decide ((a - addr).toNat < bs.length)) =
      fragPtsTo addr .discard bs := by
  apply X86MachineFrag.ext <;> try rfl
  apply AtomSep.LinuxMemFrag.ext <;> try rfl
  · funext a
    by_cases hlt : (a - addr).toNat < bs.length
    · have ⟨hp, hlf, hr⟩ := hro (a - addr).toNat hlt
      rw [memPool_addr_eq] at hp hlf hr
      simp only [fragMemPool, fragPtsTo, ofLinux, AtomSep.LinuxMemFrag.fragPtsTo,
        hlen, hlt, decide_eq_true_eq, ↓reduceIte, ↓reduceDIte, hp, hlf, hr]
      rfl
    · simp only [fragMemPool, fragPtsTo, ofLinux, AtomSep.LinuxMemFrag.fragPtsTo,
        hlen, hlt, decide_eq_true_eq, ↓reduceIte, ↓reduceDIte]
  · funext a
    by_cases hlt : (a - addr).toNat < bs.length
    · have ⟨hp, _, _⟩ := hro (a - addr).toNat hlt
      rw [memPool_addr_eq] at hp
      simp only [fragMemPool, fragPtsTo, ofLinux, AtomSep.LinuxMemFrag.fragPtsTo,
        hlen, hlt, decide_eq_true_eq, hp]
      rfl
    · have hdf : decide ((a - addr).toNat < bs.length) = false := decide_eq_false hlt
      simp only [fragMemPool, fragPtsTo, ofLinux, AtomSep.LinuxMemFrag.fragPtsTo,
        hdf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
theorem fragMemPool_range_rw (m : X86.Memory) (addr : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length ≤ 2 ^ 64)
    (hrw : ∀ i (hi : i < bs.length),
      m.perm (addr + BitVec.ofNat 64 i) = some AsmCore.Perm.rw ∧
      m.isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
      m.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi) :
    fragMemPool m (fun a => decide ((a - addr).toNat < bs.length)) =
      fragPtsTo addr (.own 1) bs := by
  apply X86MachineFrag.ext <;> try rfl
  apply AtomSep.LinuxMemFrag.ext <;> try rfl
  · funext a
    by_cases hlt : (a - addr).toNat < bs.length
    · have ⟨hp, hlf, hr⟩ := hrw (a - addr).toNat hlt
      rw [memPool_addr_eq] at hp hlf hr
      simp only [fragMemPool, fragPtsTo, ofLinux, AtomSep.LinuxMemFrag.fragPtsTo,
        hlen, hlt, decide_eq_true_eq, ↓reduceIte, ↓reduceDIte, hp, hlf, hr]
      rfl
    · simp only [fragMemPool, fragPtsTo, ofLinux, AtomSep.LinuxMemFrag.fragPtsTo,
        hlen, hlt, decide_eq_true_eq, ↓reduceIte, ↓reduceDIte]
  · funext a
    by_cases hlt : (a - addr).toNat < bs.length
    · have ⟨hp, _, _⟩ := hrw (a - addr).toNat hlt
      rw [memPool_addr_eq] at hp
      simp only [fragMemPool, fragPtsTo, ofLinux, AtomSep.LinuxMemFrag.fragPtsTo,
        hlen, hlt, decide_eq_true_eq, hp]
      rfl
    · have hdf : decide ((a - addr).toNat < bs.length) = false := decide_eq_false hlt
      simp only [fragMemPool, fragPtsTo, ofLinux, AtomSep.LinuxMemFrag.fragPtsTo,
        hdf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
/-- Complete initial machine fragment for a freshly loaded x86-64 process state `s`. -/
@[expose] def initWorldFrag (s : X86.State) : X86MachineFrag :=
  (fragRegs (X86Regs.ofState s)) •
  ((fragFsBase s.fsBase) •
  ((fragGsBase s.gsBase) •
  ((fragStdin s.os.fs.stdin) •
  ((fragStdout (AsmCore.Process.ProcessOutcome.traceStreamBytes .stdout s.os.trace)) •
  ((fragStderr (AsmCore.Process.ProcessOutcome.traceStreamBytes .stderr s.os.trace)) •
  ((fragFsEntries (.own 1) s.os.fs.entries) •
  (fragMemPool s.mem (fun _ => true))))))))
/-- `X86WorldRel` holds for `initWorldFrag s` whenever `s` satisfies user-VA bounds, signal invariants, and initial stdin fd `0`. -/
theorem x86WorldRel_initWorldFrag {s : X86.State}
    (hva : X86UserVaMapped s.mem)
    (hsig : X86SigStateInv s)
    (hstdin : s.os.fs.fds 0#64 = some (AtomSep.stdioStdinFd 0))
    (hfd1 : s.os.fs.fds 1#64 = some AtomSep.stdioOutFd := by rfl)
    (hfd2 : s.os.fs.fds 2#64 = some AtomSep.stdioOutFd := by rfl)
    (hstd : s.os.fs.stdioClosed = 0#3 := by rfl)
    (hpos : s.os.fs.stdinPos = 0 := by rfl)
    (hq : s.os.fs.stdinQueue = [] := by rfl)
    (hcwd : s.os.fs.cwd = AsmCore.rootInodeId := by rfl)
    (humask : s.os.fs.umask = 0o022#16 := by rfl)
    (hofd : AtomSep.FsOfdInv s.os.fs := by first | exact AtomSep.fsOfdInv_ofTree _ | exact AtomSep.fsOfdInv_empty) :
    X86WorldRel s (initWorldFrag s) := by
  refine ⟨hva, hsig, ?_, ?_, ?_, trivial, trivial, ?_⟩
  · show ExclOptRel (fun rb => X86Regs.ofState s = rb) (some (.excl ⟨X86Regs.ofState s⟩))
    rfl
  · show DfracAgreeOptRel s.fsBase (some (.own 1, toAgree ⟨s.fsBase⟩))
    exact ⟨Iris.DFrac.valid_own_one, rfl⟩
  · show ExclOptRel (fun v => s.gsBase = v) (some (.excl ⟨s.gsBase⟩))
    rfl
  · refine ⟨?_, ?_, (fun _ _ h => by cases h), trivial, Nat.zero_le _,
      ⟨fun _ => hofd, fun _ _ h => by cases h⟩, Nat.zero_le _, ?_, ?_, ?_, ?_,
      AtomSep.vaSlotsRelCore_unit x86VaSlotConfig s.mem,
      trivial, trivial, trivial, trivial, (fun _ h => by cases h), fun _ => trivial⟩
    · intro a c hc
      change (fragMemPool s.mem (fun _ => true)).linux.dataMem a = some c at hc
      simp only [fragMemPool, ofLinux, ↓reduceIte] at hc
      split at hc
      · rename_i hrw
        split at hc
        · rename_i hnlf
          injection hc with hc_eq; subst hc_eq
          refine ⟨Iris.DFrac.valid_own_one, s.mem.read8 a, rfl, ?_, rfl, ?_⟩
          · cases h : s.mem.isLazyFree a <;> simp_all
          · exact beq_iff_eq.mp hrw
        · cases hc
      · split at hc
        · rename_i hro_rx
          injection hc with hc_eq; subst hc_eq
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hro_rx
          refine ⟨trivial, s.mem.read8 a, rfl, hro_rx.2, rfl, ?_⟩
          rcases hro_rx.1 with hro | hrx
          · rw [hro]; rfl
          · rw [hrx]; rfl
        · cases hc
    · intro a ag hag
      change (fragMemPool s.mem (fun _ => true)).linux.codeMem a = some ag at hag
      simp only [fragMemPool, ofLinux, Bool.true_and] at hag
      split at hag
      · rename_i hrx
        injection hag with hag_eq; subst hag_eq
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hrx
        exact ⟨s.mem.read8 a, rfl, hrx.1, hrx.2, rfl⟩
      · cases hag
    · exact ⟨(fun _ h => by cases h), hstd, 0, hstdin, hpos, hq, List.drop_zero⟩
    · refine ⟨?_, ⟨AtomSep.stdioOutFd, hfd1, rfl, rfl⟩, rfl⟩
      simp [AsmCore.FsState.isStdioClosed, AsmCore.ProcFsState.isStdioClosed,
        show s.os.fs.proc.stdioClosed = 0#3 from hstd]
    · refine ⟨?_, ⟨AtomSep.stdioOutFd, hfd2, rfl, rfl⟩, rfl⟩
      simp [AsmCore.FsState.isStdioClosed, AsmCore.ProcFsState.isStdioClosed,
        show s.os.fs.proc.stdioClosed = 0#3 from hstd]
    · exact ⟨Iris.DFrac.valid_own_one, _, rfl, rfl, hcwd, humask⟩
/-- Initial machine fragment including VM, FD-credit, VA-slot (`g`), and signal resources. -/
@[expose] noncomputable def initWorldFragAt (g : VaGranularity) (s : X86.State) : X86MachineFrag :=
  (initWorldFrag s) •
  ((ofLinux (AtomSep.LinuxMemFrag.fragBrk s.os.brkStart s.os.brk)) •
  ((ofLinux (AtomSep.LinuxMemFrag.fragPhysMem s.os.physMemAvail)) •
  ((ofLinux (AtomSep.LinuxMemFrag.fragFdCredit (AtomSep.freeDynamicFds s.os.fs))) •
  ((ofLinux (AtomSep.LinuxMemFrag.fragVaSlotsAt g (AtomSep.freeVaSlotsAtCore x86VaSlotConfig g s.mem))) •
  ((ofLinux (AtomSep.LinuxMemFrag.fragSigActions s.os.sigActions)) •
  ((ofLinux (AtomSep.LinuxMemFrag.fragSigAltStack s.os.sigAltStack)) •
  ((ofLinux (AtomSep.LinuxMemFrag.fragSigMask s.os.sigMask)) •
  (ofLinux (AtomSep.LinuxMemFrag.fragSigPending s.os.sigPending)))))))))
private theorem initWorldFrag_vaSlots_unit (s : X86.State) :
    (initWorldFrag s).linux.os.vaSlots = UORA.unit := by
  change ({} : AtomSep.VaAccount) • (({} : AtomSep.VaAccount) • (({} : AtomSep.VaAccount) •
    (({} : AtomSep.VaAccount) • (({} : AtomSep.VaAccount) • (({} : AtomSep.VaAccount) •
    (({} : AtomSep.VaAccount) • ({} : AtomSep.VaAccount))))))) = UORA.unit
  simp only [← AtomSep.VaAccount.unit_eq, UORA.unit_left_id]
private theorem initWorldFrag_op_os (s : X86.State)
    (brk : Option (Excl (DiscreteVal (BitVec 64 × BitVec 64))))
    (pm fd : Nat) (va : AtomSep.VaAccount)
    (sa : Option (Excl (DiscreteVal (BitVec 32 → AsmCore.SigAction))))
    (sas : Option (Excl (DiscreteVal AsmCore.SigAltStack)))
    (sm sp : Option (Excl (DiscreteVal (BitVec 64)))) :
    initWorldFrag s • ofLinux
      { os := { brk := brk, physBudget := { val := pm }, fdCredit := { val := fd }, vaSlots := va,
                sigActions := sa, sigAltStack := sas, sigMask := sm, sigPending := sp } } =
      { regs := (initWorldFrag s).regs, fsBase := (initWorldFrag s).fsBase, gsBase := (initWorldFrag s).gsBase,
        cpu := (initWorldFrag s).cpu, mxcsrCtrl := (initWorldFrag s).mxcsrCtrl,
        linux :=
          { dataMem := (initWorldFrag s).linux.dataMem, codeMem := (initWorldFrag s).linux.codeMem,
            os := { (initWorldFrag s).linux.os with
              brk := brk, physBudget := { val := pm }, fdCredit := { val := fd }, vaSlots := va,
              sigActions := sa, sigAltStack := sas, sigMask := sm, sigPending := sp } } } := by
  apply X86MachineFrag.ext <;> try exact opt_op_none_x86 _
  apply AtomSep.LinuxMemFrag.ext <;> try (funext a; exact opt_op_none_x86 _)
  apply AtomSep.LinuxUR.ext <;> try exact opt_op_none_x86 _
  · funext a; exact opt_op_none_x86 _
  · rfl
  · apply AtomSep.NatAdd.ext; change (initWorldFrag s).linux.os.physBudget.val + pm = pm
    have hz : (initWorldFrag s).linux.os.physBudget.val = 0 := rfl; rw [hz, Nat.zero_add]
  · funext f; exact opt_op_none_x86 _
  · apply AtomSep.NatAdd.ext; change (initWorldFrag s).linux.os.fdCredit.val + fd = fd
    have hz : (initWorldFrag s).linux.os.fdCredit.val = 0 := rfl; rw [hz, Nat.zero_add]
  · change (initWorldFrag s).linux.os.vaSlots • va = va; rw [initWorldFrag_vaSlots_unit, UORA.unit_left_id]
  · rfl
  · rfl
  · rfl
  · rfl
  · funext p; exact opt_op_none_x86 _
/-- `X86WorldRel` holds for `initWorldFragAt g s` under user-VA, signal, and stdin invariants. -/
theorem x86WorldRel_initWorldFragAt {g : VaGranularity} {s : X86.State}
    (hva : X86UserVaMapped s.mem) (hsig : X86SigStateInv s)
    (hstdin : s.os.fs.fds 0#64 = some (AtomSep.stdioStdinFd 0))
    (hfd1 : s.os.fs.fds 1#64 = some AtomSep.stdioOutFd := by rfl)
    (hfd2 : s.os.fs.fds 2#64 = some AtomSep.stdioOutFd := by rfl)
    (hstd : s.os.fs.stdioClosed = 0#3 := by rfl)
    (hpos : s.os.fs.stdinPos = 0 := by rfl)
    (hq : s.os.fs.stdinQueue = [] := by rfl)
    (hcwd : s.os.fs.cwd = AsmCore.rootInodeId := by rfl)
    (humask : s.os.fs.umask = 0o022#16 := by rfl)
    (hofd : AtomSep.FsOfdInv s.os.fs := by first | exact AtomSep.fsOfdInv_ofTree _ | exact AtomSep.fsOfdInv_empty) :
    X86WorldRel s (initWorldFragAt g s) := by
  unfold initWorldFragAt
  have hrel_va := AtomSep.vaSlotsRelCore_freeVaSlots_at x86VaSlotConfig g s.mem
  generalize AtomSep.freeVaSlotsAtCore x86VaSlotConfig g s.mem = nVa at hrel_va ⊢
  generalize hnFd : AtomSep.freeDynamicFds s.os.fs = nFd
  have hvm :
      ((ofLinux (AtomSep.LinuxMemFrag.fragBrk s.os.brkStart s.os.brk)) •
      ((ofLinux (AtomSep.LinuxMemFrag.fragPhysMem s.os.physMemAvail)) •
      ((ofLinux (AtomSep.LinuxMemFrag.fragFdCredit nFd)) •
      ((ofLinux (AtomSep.LinuxMemFrag.fragVaSlotsAt g nVa)) •
      ((ofLinux (AtomSep.LinuxMemFrag.fragSigActions s.os.sigActions)) •
      ((ofLinux (AtomSep.LinuxMemFrag.fragSigAltStack s.os.sigAltStack)) •
      ((ofLinux (AtomSep.LinuxMemFrag.fragSigMask s.os.sigMask)) •
      (ofLinux (AtomSep.LinuxMemFrag.fragSigPending s.os.sigPending))))))))) = ofLinux
        { os := { brk := some (.excl ⟨(s.os.brkStart, s.os.brk)⟩), physBudget := { val := s.os.physMemAvail },
                  fdCredit := { val := nFd }, vaSlots := AtomSep.VaAccount.ofPool g { val := nVa },
                  sigActions := some (.excl ⟨s.os.sigActions⟩), sigAltStack := some (.excl ⟨s.os.sigAltStack⟩),
                  sigMask := some (.excl ⟨s.os.sigMask⟩), sigPending := some (.excl ⟨s.os.sigPending⟩) } } := by
    apply X86MachineFrag.ext <;> try rfl
    apply AtomSep.LinuxMemFrag.ext <;> try rfl
    apply AtomSep.LinuxUR.ext <;> try rfl
    · apply AtomSep.NatAdd.ext
      change 0 + (s.os.physMemAvail + (0 + (0 + (0 + (0 + (0 + 0)))))) = s.os.physMemAvail; omega
    · apply AtomSep.NatAdd.ext
      change 0 + (0 + (nFd + (0 + (0 + (0 + (0 + 0)))))) = nFd; omega
    · change ({} : AtomSep.VaAccount) • (({} : AtomSep.VaAccount) • (({} : AtomSep.VaAccount) •
        (AtomSep.VaAccount.ofPool g { val := nVa } • (({} : AtomSep.VaAccount) • (({} : AtomSep.VaAccount) •
        (({} : AtomSep.VaAccount) • ({} : AtomSep.VaAccount))))))) = _
      simp only [← AtomSep.VaAccount.unit_eq, UORA.unit_left_id]; exact ORA.comm.trans UORA.unit_left_id
  obtain ⟨_, _, hreg, hfs, hgs, hcpu, hmx, hd, hc, hanon, _, _, hfds, _, hsi, hso, hse, hfe, _, _, _, _, _, hoom⟩ :=
    x86WorldRel_initWorldFrag hva hsig hstdin hfd1 hfd2 hstd hpos hq hcwd humask hofd
  rw [hvm, initWorldFrag_op_os]
  exact ⟨hva, hsig, hreg, hfs, hgs, hcpu, hmx, hd, hc, hanon, ⟨rfl, rfl⟩, Nat.le_refl _, ⟨fun _ => hofd, hfds.2⟩,
    (by rw [hnFd] : nFd ≤ AtomSep.freeDynamicFds s.os.fs), hsi, hso, hse, hfe, hrel_va, rfl, rfl, rfl, rfl, hoom⟩
/-- Initial machine fragment including `brk`, `brkUnmapped [lo, hi)`, and physical-memory budget ownership. -/
@[expose] def initWorldFragBrk (lo hi : Nat) (s : X86.State) : X86MachineFrag :=
  (initWorldFrag s) • ((ofLinux (AtomSep.LinuxMemFrag.fragBrk s.os.brkStart s.os.brk)) •
  ((ofLinux (AtomSep.LinuxMemFrag.fragBrkUnmapped lo hi)) •
  (ofLinux (AtomSep.LinuxMemFrag.fragPhysMem s.os.physMemAvail))))
/-- `X86WorldRel` holds for `initWorldFragBrk lo hi s` whenever `[lo, hi) ⊆ [0, X86_USER_VA_LIMIT)` is unmapped in `s.mem`. -/
theorem x86WorldRel_initWorldFragBrk {lo hi : Nat} {s : X86.State}
    (hva : X86UserVaMapped s.mem) (hsig : X86SigStateInv s)
    (hstdin : s.os.fs.fds 0#64 = some (AtomSep.stdioStdinFd 0))
    (hlo : lo ≤ hi) (hhi : hi ≤ X86_USER_VA_LIMIT.toNat)
    (hunmap : ∀ a : BitVec 64, lo ≤ a.toNat → a.toNat < hi → s.mem.perm a = none)
    (hfd1 : s.os.fs.fds 1#64 = some AtomSep.stdioOutFd := by rfl)
    (hfd2 : s.os.fs.fds 2#64 = some AtomSep.stdioOutFd := by rfl)
    (hstd : s.os.fs.stdioClosed = 0#3 := by rfl)
    (hpos : s.os.fs.stdinPos = 0 := by rfl)
    (hq : s.os.fs.stdinQueue = [] := by rfl)
    (hcwd : s.os.fs.cwd = AsmCore.rootInodeId := by rfl)
    (humask : s.os.fs.umask = 0o022#16 := by rfl)
    (hofd : AtomSep.FsOfdInv s.os.fs := by first | exact AtomSep.fsOfdInv_ofTree _ | exact AtomSep.fsOfdInv_empty) :
    X86WorldRel s (initWorldFragBrk lo hi s) := by
  unfold initWorldFragBrk
  have hrel_va := AtomSep.vaSlotsRelCore_brkWindow x86VaSlotConfig hlo hhi fun a h1 h2 => by
    rw [hunmap a h1 h2]; rfl
  have hvm :
      ((ofLinux (AtomSep.LinuxMemFrag.fragBrk s.os.brkStart s.os.brk)) •
      ((ofLinux (AtomSep.LinuxMemFrag.fragBrkUnmapped lo hi)) •
      (ofLinux (AtomSep.LinuxMemFrag.fragPhysMem s.os.physMemAvail)))) = ofLinux
        { os := { brk := some (.excl ⟨(s.os.brkStart, s.os.brk)⟩), physBudget := { val := s.os.physMemAvail },
                  fdCredit := { val := 0 }, vaSlots := (AtomSep.LinuxMemFrag.fragBrkUnmapped lo hi).os.vaSlots,
                  sigActions := none, sigAltStack := none, sigMask := none, sigPending := none } } := by
    apply X86MachineFrag.ext <;> try rfl
    apply AtomSep.LinuxMemFrag.ext <;> try rfl
    apply AtomSep.LinuxUR.ext <;> try rfl
    apply AtomSep.NatAdd.ext; change 0 + (0 + s.os.physMemAvail) = s.os.physMemAvail; omega
  obtain ⟨_, _, hreg, hfs, hgs, hcpu, hmx, hd, hc, hanon, _, _, hfds, _, hsi, hso, hse, hfe, _, _, _, _, _, hoom⟩ :=
    x86WorldRel_initWorldFrag hva hsig hstdin hfd1 hfd2 hstd hpos hq hcwd humask hofd
  rw [hvm, initWorldFrag_op_os]
  exact ⟨hva, hsig, hreg, hfs, hgs, hcpu, hmx, hd, hc, hanon, ⟨rfl, rfl⟩, Nat.le_refl _, ⟨fun _ => hofd, hfds.2⟩,
    Nat.zero_le _, hsi, hso, hse, hfe, hrel_va, trivial, trivial, trivial, trivial, hoom⟩

end X86.World
