/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.ISA.Syntax
public import Arm64.Trusted.ISA.State
public import ProofLib.Core.V4.L1.Machine
public import ProofLib.Core.V4.L1.StateRel
public import ProofLib.Core.V4.L1.Prologue
public import ProofLib.Core.V4.L1.IslandCheck
public import ProofLib.Arm64.V4.Arm64Loc
public import ProofLib.Arm64.V4.Arm64AtomTypes
public import ProofLib.Arm64.V4.Arm64Raw
public import ProofLib.Arm64.V4.Arm64CallConv
public import ProofLib.Arm64.V4.Arm64Syscall
public import ProofLib.Arm64.V4.Arm64V4Arch
public import ProofLib.Arm64.Effects.Hoare
public import ProofLib.Arm64.BV.EvalPure
public import ProofLib.Arm64.BV.MemEval
public import ProofLib.Arm64.BV.Atomics

import ProofLib.Arm64.Effects.Theory
import ProofLib.Arm64.Logic.World
import ProofLib.Core.IPM.Dsl

/-!
# Concrete AArch64 `L0Machine` & `IslandMachineBridge` (`ProofLib.Arm64.V4.Arm64L0Machine`)

Instantiates `ProofLib.V4.L1.L0Machine` (`arm64L0Machine`) and `ProofLib.V4.L1.IslandMachineBridge`
(`arm64IslandMachineBridge`) connecting `Arm64.Trusted.ISA.Eval` (`AtomSep.ExecAtEff` /
`AtomSep.Effects.WpAtEff`) with `arm64V4Arch`, `Arm64Loc`, `arm64IslandSpec`,
`arm64DefaultCallConvTable`, and `arm64SyscallContract`.

- **Layer / Role**: AArch64 V4 L0 → L1 machine carrier (`prooflib-arm64`, `Role::Proof`, `0 TCB`).
- **Dual Leakage Mode**:
  - `LeakModel.erased`: zero trace or `ditOwn` overhead (`ditCtx = emp`, `leakRes = emp`).
  - `LeakModel.traced`: persistent `ditOwn .discarded true` in `□ctx`, `ctTraceOwn tr`, and
    fail-closed `⌜AsmCore.ctTrace? tr = some tr⌝` trace validity.
-/

namespace ProofLib.Arm64.V4

open _root_.Arm64
open ProofLib.V4
open ProofLib.V4.L1

public section

/-! ## 1. Cross-Module Kernel-Reducible `Nodup` (`arm64LocIdx` / `arm64LocDecEq` in `Arm64AtomTypes`) -/

/-- Kernel-reducible duplicate check on `List Arm64Loc`. -/
@[expose] def arm64LocsNodup : List Arm64Loc → Bool
  | [] => true
  | l :: rest => !rest.any (fun x => arm64LocIdx x == arm64LocIdx l) && arm64LocsNodup rest

theorem arm64LocsNodup_sound : ∀ ls : List Arm64Loc, arm64LocsNodup ls = true → ls.Nodup
  | [], _ => List.nodup_nil
  | l :: rest, h => by
    simp only [arm64LocsNodup, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
      beq_iff_eq] at h
    refine List.nodup_cons.mpr ⟨?_, arm64LocsNodup_sound rest h.2⟩
    intro hmem
    exact h.1 l hmem rfl

/-! ## 2. Concrete AArch64 `L0Machine` Instance (`arm64L0Machine`) -/

/-- Dynamic concrete effects emitted for `.leakInputs` raw islands (`nonDit` operand words). -/
@[expose] def arm64RawInputsEffs (id : RawId) (ins : List Val) :
    List (AsmCore.Effect RegWidth) :=
  [.nonDit (arm64RawSimdLeakWords id ins)]

theorem arm64RawInputsEffs_ctSafe (id : RawId) (ins : List Val) :
    CtSafeEffects (arm64RawInputsEffs id ins) := by
  intro e he
  simp only [arm64RawInputsEffs, List.mem_singleton] at he
  subst he
  rfl

/-- Concrete `LeakEvent` → `List (AsmCore.Effect RegWidth)` translator for AArch64. -/
@[expose] def arm64TranslateLeak : LeakEvent → List (AsmCore.Effect RegWidth) :=
  defaultTranslateLeakEvent arm64DivWidth arm64RawInputsEffs

/-- Optional discarded `tpidrOwn` ownership controlled by `useTpidr`:
    `true` yields `tpidrOwn .discarded tp` (definitionally identical to `arm64StateOwn`);
    `false` yields `emp` (zero `tpidrOwn` obligations for `MRS TPIDR_EL0`-free / `SVC #0`-free code). -/
@[expose] def arm64TpidrOwnOpt (useTpidr : Bool) (tp : BitVec 64) : AtomSep.SepProp :=
  if useTpidr then AtomSep.tpidrOwn .discarded tp else AtomSep.emp

/-- Parameterized architectural state ownership (`regsOwn` + optional discarded `tpidrOwn`). -/
@[expose] def arm64StateOwnOpt (useTpidr : Bool) (s : _root_.Arm64.State) : AtomSep.SepProp :=
  AtomSep.regsOwn (AtomSep.MachineRegs.ofState s) ∗ arm64TpidrOwnOpt useTpidr s.tpidrEl0

/-- Full architectural state ownership (`regsOwn` + discarded `tpidrOwn`) for `arm64L0Machine`.
    Definitionally equal to `arm64StateOwnOpt true`. -/
@[expose] def arm64StateOwn (s : _root_.Arm64.State) : AtomSep.SepProp :=
  AtomSep.regsOwn (AtomSep.MachineRegs.ofState s) ∗ AtomSep.tpidrOwn .discarded s.tpidrEl0

/-- Monitor-indexed architectural state ownership (`none` = unmonitored `arm64StateOwnOpt`,
    `some (ea, sz)` = armed local exclusive reservation `regsOwnExclAt` at `(ea, sz)` + optional
    discarded `tpidrOwn`). -/
@[expose] def arm64StateOwnMonOpt (useTpidr : Bool) (mon : Option (BitVec 64 × Nat))
    (s : _root_.Arm64.State) : AtomSep.SepProp :=
  match mon with
  | none => arm64StateOwnOpt useTpidr s
  | some (ea, sz) =>
      AtomSep.regsOwnExclAt (AtomSep.MachineRegs.ofState s) ea sz ∗
        arm64TpidrOwnOpt useTpidr s.tpidrEl0

/-- Monitor-indexed full architectural state ownership for `arm64L0Machine`.
    Definitionally equal to `arm64StateOwnMonOpt true`. -/
@[expose] def arm64StateOwnMon (mon : Option (BitVec 64 × Nat)) (s : _root_.Arm64.State) :
    AtomSep.SepProp :=
  match mon with
  | none => arm64StateOwn s
  | some (ea, sz) =>
      AtomSep.regsOwnExclAt (AtomSep.MachineRegs.ofState s) ea sz ∗
        AtomSep.tpidrOwn .discarded s.tpidrEl0

theorem arm64StateOwnMonOpt_forget_execAtEff (useTpidr : Bool)
    (m : Option (BitVec 64 × Nat)) (s : _root_.Arm64.State)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (pc : BitVec 64) (R : AtomSep.SepProp)
    (h : (arm64StateOwnOpt useTpidr s ∗ R) ⊢ AtomSep.ExecAtEff onExit pc) :
    (arm64StateOwnMonOpt useTpidr m s ∗ R) ⊢ AtomSep.ExecAtEff onExit pc := by
  cases m with
  | none => exact h
  | some p =>
    rcases p with ⟨ea, sz⟩
    dsimp only [arm64StateOwnMonOpt]
    dsimp only [arm64StateOwnOpt] at h
    have hr : AtomSep.ReachesEff onExit pc
        (AtomSep.regsOwn (AtomSep.MachineRegs.ofState s) ∗
          (arm64TpidrOwnOpt useTpidr s.tpidrEl0 ∗ R))
        (fun _ => AtomSep.pure False) :=
      AtomSep.ReachesEff.of_exec (AtomSep.Entails.trans (by sep_perm) h)
    have hr' := AtomSep.ReachesEff.weaken_regsOwnExclAt (ea := ea) (sz := sz) hr
    have h' := AtomSep.ReachesEff.to_exec hr' (fun _ => by
      ipm enter as [pure hF]; exact False.elim hF)
    exact AtomSep.Entails.trans (by sep_perm) h'

theorem arm64StateOwnMon_forget_execAtEff
    (m : Option (BitVec 64 × Nat)) (s : _root_.Arm64.State)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (pc : BitVec 64) (R : AtomSep.SepProp)
    (h : (arm64StateOwn s ∗ R) ⊢ AtomSep.ExecAtEff onExit pc) :
    (arm64StateOwnMon m s ∗ R) ⊢ AtomSep.ExecAtEff onExit pc :=
  arm64StateOwnMonOpt_forget_execAtEff true m s onExit pc R h

/-- True iff `insn` directly reads or threads `TPIDR_EL0` (`MRS Xt, TPIDR_EL0` or `SVC #0`). -/
@[expose] def insnUsesTpidr : Instr → Bool
  | .sysReg true 0x5e82#15 _ => true
  | .system false 0#16 => true
  | _ => false

/-- True iff `insn` directly reads `TPIDR_EL0` (`MRS Xt, TPIDR_EL0`). Unlike `insnUsesTpidr`,
    returns `false` for `SVC #0`. -/
@[expose] def insnReadsTpidr : Instr → Bool
  | .sysReg true 0x5e82#15 _ => true
  | _ => false

theorem insnUsesTpidr_of_insnReadsTpidr {insn : Instr} (h : insnReadsTpidr insn = true) :
    insnUsesTpidr insn = true := by
  cases insn with
  | sysReg isRead sysCode rt =>
      cases isRead with
      | false => simp [insnReadsTpidr] at h
      | true =>
          by_cases hc : sysCode = 0x5e82#15
          · subst hc; rfl
          · simp [insnReadsTpidr, hc] at h
  | _ => simp [insnReadsTpidr] at h

theorem insnReadsTpidr_false_of_insnUsesTpidr_false {insn : Instr}
    (h : insnUsesTpidr insn = false) : insnReadsTpidr insn = false := by
  cases hR : insnReadsTpidr insn with
  | false => rfl
  | true => exact absurd (insnUsesTpidr_of_insnReadsTpidr hR) (by rw [h]; decide)

/-- Concrete traced-mode trace invariant certifying every accumulated effect is CT-admissible. -/
@[expose] def arm64LeakInv (tr : List (AsmCore.Effect RegWidth)) : AtomSep.SepProp :=
  AtomSep.pure (AsmCore.ctTrace? tr = some tr)

theorem arm64_leakInv_pc_proof (pc : BitVec 64) (tr : List (AsmCore.Effect RegWidth)) :
    (AtomSep.ditOwn .discarded true ∗ arm64LeakInv tr) ⊢
      AtomSep.bupd (arm64LeakInv (tr ++ [.pc pc])) := by
  dsimp only [arm64LeakInv]
  ipm enter as [_, pure htr]
  ipm update intro
  ipm goal pure
  exact ctTrace?_append htr (ctTrace?_pc pc)

theorem arm64_leakInv_event_proof (ev : LeakEvent) (tr : List (AsmCore.Effect RegWidth)) :
    (arm64EmitLeak .traced ev ∗ arm64LeakInv tr) ⊢
      AtomSep.bupd (arm64LeakInv (tr ++ arm64TranslateLeak ev)) := by
  dsimp only [arm64LeakInv]
  cases ev with
  | rawVarTime id =>
    simp only [arm64EmitLeak]
    ipm enter as [pure hF, _]
    exact False.elim hF
  | blockEntry _ | branch _ _ | switchArm _ _ | memRead _ _ | memWrite _ _
  | divOp _ _ _ _ | indTarget _ | rawInputs _ _ | syscallObs _ _ =>
    ipm enter as [_, pure htr]
    ipm update intro
    ipm goal pure
    exact ctTrace?_append htr
      (ctTrace?_defaultTranslateLeakEvent arm64DivWidth arm64RawInputsEffs
        arm64RawInputsEffs_ctSafe rfl)

/-- Parameterized concrete AArch64 `L0Machine` connecting `AtomSep.ExecAtEff` /
    `AtomSep.Effects.WpAtEff`, `arm64V4Arch`, `Arm64Loc`, `arm64DefaultCallConvTable`, and
    `arm64SyscallContract`. `useTpidr = true` is definitionally identical to `arm64L0Machine`;
    `useTpidr = false` omits `tpidrOwn .discarded` from `stateOwn`. -/
@[expose] def arm64L0MachineOpt (useTpidr : Bool) :
    L0Machine AtomSep.SepProp arm64V4Arch _root_.Arm64.Instr where
  State := _root_.Arm64.State
  locDecEq := arm64LocDecEq
  execAtEff := AtomSep.ExecAtEff
  execAtEff_mono := fun pc h => AtomSep.ExecAtEff.mono h pc
  execAtEff_bupd := fun _ _ => AtomSep.ExecAtEff.bupd
  stateOwn := arm64StateOwnOpt useTpidr
  stateOwnMon := arm64StateOwnMonOpt useTpidr
  stateOwnMon_none := fun _ => rfl
  stateOwnMon_forget_execAtEff := arm64StateOwnMonOpt_forget_execAtEff useTpidr
  locTy := Arm64Loc.ty
  readLoc := Arm64Loc.readLoc
  readLoc_ty := Arm64Loc.readLoc_ty
  writeLoc := Arm64Loc.writeLoc
  readLoc_writeLoc_eq := Arm64Loc.readLoc_writeLoc_same
  readLoc_writeLoc_ne := fun s _ _ v hne => Arm64Loc.readLoc_writeLoc_other s hne.symm v
  spLoc := Arm64Loc.sp
  lrLoc? := some Arm64Loc.x30
  readSp := fun s => s.sp
  readLoc_sp := fun _ => rfl
  readTls := fun s => s.tpidrEl0
  ctTraceOwn := AtomSep.ctTraceOwn
  ditOwn := AtomSep.ditOwn
  ditOwn_discarded_pers := fun b => AtomSep.sepPersistent_ditOwn_discarded b
  leakInv := arm64LeakInv
  divWOf := arm64DivWidth
  translateLeak := arm64TranslateLeak
  leakInv_pc := arm64_leakInv_pc_proof
  leakInv_event := arm64_leakInv_event_proof

/-- Concrete AArch64 `L0Machine` connecting `AtomSep.ExecAtEff` / `AtomSep.Effects.WpAtEff`,
    `arm64V4Arch`, `Arm64Loc`, `arm64DefaultCallConvTable`, and `arm64SyscallContract`.
    Definitionally equal to `arm64L0MachineOpt true`. -/
@[expose] def arm64L0Machine : L0Machine AtomSep.SepProp arm64V4Arch _root_.Arm64.Instr where
  State := _root_.Arm64.State
  locDecEq := arm64LocDecEq
  execAtEff := AtomSep.ExecAtEff
  execAtEff_mono := fun pc h => AtomSep.ExecAtEff.mono h pc
  execAtEff_bupd := fun _ _ => AtomSep.ExecAtEff.bupd
  stateOwn := arm64StateOwn
  stateOwnMon := arm64StateOwnMon
  stateOwnMon_none := fun _ => rfl
  stateOwnMon_forget_execAtEff := arm64StateOwnMon_forget_execAtEff
  locTy := Arm64Loc.ty
  readLoc := Arm64Loc.readLoc
  readLoc_ty := Arm64Loc.readLoc_ty
  writeLoc := Arm64Loc.writeLoc
  readLoc_writeLoc_eq := Arm64Loc.readLoc_writeLoc_same
  readLoc_writeLoc_ne := fun s _ _ v hne => Arm64Loc.readLoc_writeLoc_other s hne.symm v
  spLoc := Arm64Loc.sp
  lrLoc? := some Arm64Loc.x30
  readSp := fun s => s.sp
  readLoc_sp := fun _ => rfl
  readTls := fun s => s.tpidrEl0
  ctTraceOwn := AtomSep.ctTraceOwn
  ditOwn := AtomSep.ditOwn
  ditOwn_discarded_pers := fun b => AtomSep.sepPersistent_ditOwn_discarded b
  leakInv := arm64LeakInv
  divWOf := arm64DivWidth
  translateLeak := arm64TranslateLeak
  leakInv_pc := arm64_leakInv_pc_proof
  leakInv_event := arm64_leakInv_event_proof

@[simp] theorem arm64L0MachineOpt_true :
    arm64L0MachineOpt true = arm64L0Machine := rfl

@[simp] theorem arm64L0MachineOpt_wpAtEff_eq (useTpidr : Bool)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (pc : BitVec 64) (Q : BitVec 64 → AtomSep.SepProp) :
    (arm64L0MachineOpt useTpidr).wpAtEff onExit pc Q = AtomSep.Effects.WpAtEff onExit pc Q := rfl

@[simp] theorem arm64L0MachineOpt_ditCtx_erased (useTpidr : Bool) :
    (arm64L0MachineOpt useTpidr).ditCtx .erased = AtomSep.emp := rfl

@[simp] theorem arm64L0MachineOpt_ditCtx_traced (useTpidr : Bool) :
    (arm64L0MachineOpt useTpidr).ditCtx .traced = AtomSep.ditOwn .discarded true := rfl

@[simp] theorem arm64L0MachineOpt_leakRes_erased (useTpidr : Bool)
    (tr : List (AsmCore.Effect RegWidth)) :
    (arm64L0MachineOpt useTpidr).leakRes .erased tr = AtomSep.emp := rfl

@[simp] theorem arm64L0MachineOpt_leakRes_traced (useTpidr : Bool)
    (tr : List (AsmCore.Effect RegWidth)) :
    (arm64L0MachineOpt useTpidr).leakRes .traced tr = (AtomSep.ctTraceOwn tr ∗ arm64LeakInv tr) := rfl

@[simp] theorem arm64L0Machine_wpAtEff_eq
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (pc : BitVec 64) (Q : BitVec 64 → AtomSep.SepProp) :
    arm64L0Machine.wpAtEff onExit pc Q = AtomSep.Effects.WpAtEff onExit pc Q := rfl

@[simp] theorem arm64L0Machine_ditCtx_erased :
    arm64L0Machine.ditCtx .erased = AtomSep.emp := rfl

@[simp] theorem arm64L0Machine_ditCtx_traced :
    arm64L0Machine.ditCtx .traced = AtomSep.ditOwn .discarded true := rfl

@[simp] theorem arm64L0Machine_leakRes_erased (tr : List (AsmCore.Effect RegWidth)) :
    arm64L0Machine.leakRes .erased tr = AtomSep.emp := rfl

@[simp] theorem arm64L0Machine_leakRes_traced (tr : List (AsmCore.Effect RegWidth)) :
    arm64L0Machine.leakRes .traced tr = (AtomSep.ctTraceOwn tr ∗ arm64LeakInv tr) := rfl

/-! ## 3. Persistent Decoded-Code & Mode Contexts -/

/-- Persistent witness that aligned address `pc` holds a 32-bit instruction word decoding to `insn`
    (with canonical encoding `svc0InstrWord` for `SVC #0`). -/
@[expose] def arm64DecodedAt (pc : BitVec 64) (insn : Instr) : AtomSep.SepProp :=
  ∃ₛ word : BitVec 32,
    ⌜pc.toNat % 4 = 0 ∧ _root_.Arm64.decode word = some insn ∧
      (insn = .system false 0#16 → word = AtomSep.svc0InstrWord)⌝ ∗
    AtomSep.codeAt pc (AsmCore.leBytes32 word)

instance sepPersistent_arm64DecodedAt (pc : BitVec 64) (insn : Instr) :
    AtomSep.SepPersistent (arm64DecodedAt pc insn) := by
  unfold arm64DecodedAt
  infer_instance

/-- Persistent decoded-code ownership for every `(pc, insn)` pair in a machine basic block `mb`. -/
@[expose] def arm64BlockCode (mb : MachBlock Instr) : AtomSep.SepProp :=
  (mb.staticPcs.zip mb.insns).foldr (fun p acc => arm64DecodedAt p.1 p.2 ∗ acc) AtomSep.emp

private theorem sepPersistent_foldr_decoded (ps : List (BitVec 64 × Instr)) :
    AtomSep.SepPersistent (ps.foldr (fun p acc => arm64DecodedAt p.1 p.2 ∗ acc) AtomSep.emp) := by
  induction ps with
  | nil => exact AtomSep.sepPersistent_emp
  | cons p rest ih => exact AtomSep.sepPersistent_sepConj _ _

instance sepPersistent_arm64BlockCode (mb : MachBlock Instr) :
    AtomSep.SepPersistent (arm64BlockCode mb) :=
  sepPersistent_foldr_decoded _

/-- Persistent decoded-code ownership for all blocks in a `MachCFG Instr`. -/
@[expose] def arm64CfgCode (mcfg : MachCFG Instr) : AtomSep.SepProp :=
  mcfg.blocks.foldr (fun mb acc => arm64BlockCode mb ∗ acc) AtomSep.emp

private theorem sepPersistent_foldr_blockCode (bs : List (MachBlock Instr)) :
    AtomSep.SepPersistent (bs.foldr (fun mb acc => arm64BlockCode mb ∗ acc) AtomSep.emp) := by
  induction bs with
  | nil => exact AtomSep.sepPersistent_emp
  | cons mb rest ih => exact AtomSep.sepPersistent_sepConj _ _

instance sepPersistent_arm64CfgCode (mcfg : MachCFG Instr) :
    AtomSep.SepPersistent (arm64CfgCode mcfg) :=
  sepPersistent_foldr_blockCode _

/-- Persistent effect-channel mode context:
    - `.erased`: ignores raw/CT/syscall traces with unbounded memory credits (zero overhead).
    - `.traced`: ignores raw trace (`ctTraceOwn`, `ditOwn`, and `memCredits` are active). -/
@[expose] def arm64ModeCtx : LeakModel → AtomSep.SepProp
  | .erased =>
      AtomSep.effectsIgnored ∗ AtomSep.ctTraceIgnored ∗
        AtomSep.syscallTraceIgnored ∗ AtomSep.memCreditsUnbounded
  | .traced => AtomSep.effectsIgnored

instance sepPersistent_arm64ModeCtx (lm : LeakModel) :
    AtomSep.SepPersistent (arm64ModeCtx lm) := by
  cases lm with
  | erased =>
    unfold arm64ModeCtx
    exact AtomSep.sepPersistent_sepConj _ _
  | traced =>
    unfold arm64ModeCtx
    exact AtomSep.sepPersistent_effectsIgnored

/-- Combined persistent L1 context for checking a concrete `MachCFG Instr` under `lm`. -/
@[expose] def arm64CfgCtx (lm : LeakModel) (mcfg : MachCFG Instr) : AtomSep.SepProp :=
  arm64ModeCtx lm ∗ arm64CfgCode mcfg

instance sepPersistent_arm64CfgCtx (lm : LeakModel) (mcfg : MachCFG Instr) :
    AtomSep.SepPersistent (arm64CfgCtx lm mcfg) :=
  AtomSep.sepPersistent_sepConj _ _

private theorem foldr_blockCode_extract {bs : List (MachBlock Instr)} {mb : MachBlock Instr}
    (hmem : mb ∈ bs) :
    bs.foldr (fun b acc => arm64BlockCode b ∗ acc) AtomSep.emp ⊢ arm64BlockCode mb := by
  induction bs with
  | nil => cases hmem
  | cons b rest ih =>
    simp only [List.foldr_cons]
    cases List.mem_cons.mp hmem with
    | inl heq =>
      subst heq
      ipm enter as [hHead, _]
      ipm goal exact hHead
    | inr hrest =>
      ipm enter as [_, hTail]
      ipm goal apply by ih hrest
      ipm goal exact hTail

theorem arm64CfgCode_extract_block {mcfg : MachCFG Instr} {blkId : BlockId} {mb : MachBlock Instr}
    (h : mcfg.blocks[blkId]? = some mb) :
    arm64CfgCode mcfg ⊢ arm64BlockCode mb :=
  foldr_blockCode_extract (List.mem_of_getElem? h)

theorem arm64BlockCode_extract_pair {ps : List (BitVec 64 × Instr)} {p : BitVec 64 × Instr}
    (hmem : p ∈ ps) :
    ps.foldr (fun q acc => arm64DecodedAt q.1 q.2 ∗ acc) AtomSep.emp ⊢
      arm64DecodedAt p.1 p.2 := by
  induction ps with
  | nil => cases hmem
  | cons q rest ih =>
    simp only [List.foldr_cons]
    cases List.mem_cons.mp hmem with
    | inl heq =>
      subst heq
      ipm enter as [hHead, _]
      ipm goal exact hHead
    | inr hrest =>
      ipm enter as [_, hTail]
      ipm goal apply by ih hrest
      ipm goal exact hTail

/-! ## 4. Unified Dual-Mode Single-Step WP Bridges (`.erased` & `.traced`) -/

/-- Apply `MachineRegs` update `rb'` onto `s : State` while preserving `tpidrEl0`, yielding an
    `arm64StateOwn`-compatible successor state `s'`. -/
@[expose] def arm64ApplyRegs (rb' : AtomSep.MachineRegs) (s : _root_.Arm64.State) :
    _root_.Arm64.State :=
  rb'.applyToState s

@[simp] theorem arm64ApplyRegs_ofState (rb' : AtomSep.MachineRegs) (s : _root_.Arm64.State) :
    AtomSep.MachineRegs.ofState (arm64ApplyRegs rb' s) = rb' :=
  AtomSep.MachineRegs.ofState_applyToState rb' s

@[simp] theorem arm64ApplyRegs_tpidr (rb' : AtomSep.MachineRegs) (s : _root_.Arm64.State) :
    (arm64ApplyRegs rb' s).tpidrEl0 = s.tpidrEl0 := rfl

@[simp] theorem arm64ApplyRegs_readLoc (rb' : AtomSep.MachineRegs) (s : _root_.Arm64.State)
    (l : Arm64Loc) :
    Arm64Loc.readLoc (arm64ApplyRegs rb' s) l = Arm64Loc.readMachineRegs rb' l := by
  rw [← Arm64Loc.readMachineRegs_ofState, arm64ApplyRegs_ofState]

private theorem arm64_wpAtEffAt_of_reachesEffAt
    {useTpidr : Bool}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc nextPc : BitVec 64} {P Q1 Q2 R : AtomSep.SepProp}
    (hStep : AtomSep.Effects.ReachesEffAt onExit pc P nextPc Q1)
    (hPost : (Q1 ∗ R) ⊢ Q2) :
    (P ∗ R) ⊢ (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc Q2 := by
  have h1 : AtomSep.Effects.ReachesEffAt onExit pc (P ∗ R) nextPc (Q1 ∗ R) :=
    AtomSep.Effects.ReachesEffAt.frame R hStep
  have h2 : AtomSep.Effects.ReachesEffAt onExit pc (P ∗ R) nextPc Q2 :=
    AtomSep.Effects.ReachesEffAt.conseq (AtomSep.IPM.instIpmLogicAtomSep.entails_refl _) h1 hPost
  exact AtomSep.Effects.wpAtEff_of_reachesEff h2

/-- Parameterized `.erased` + `.traced` single-step WP for any `isCtPureNoEff` instruction whose
    `evalPureInstr?` succeeds and preserves `PSTATE.DIT`. -/
theorem arm64_step_pure_wp_opt
    (useTpidr : Bool) (lm : LeakModel)
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc nextPc : BitVec 64} {insn : Instr} {s : _root_.Arm64.State}
    {rb' : AtomSep.MachineRegs} {tr : List (AsmCore.Effect RegWidth)}
    (heval : AtomSep.evalPureInstr? pc insn (AtomSep.MachineRegs.ofState s) = some (nextPc, rb'))
    (hpure : AtomSep.Effects.isCtPureNoEff insn = true)
    (hdit_pres : ∀ st : _root_.Arm64.State, (execInstPure insn st).dit = st.dit)
    (hcpu : AtomSep.instrSupportedBy .baseline insn = true := by rfl) :
    (arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64DecodedAt pc insn ∗
      arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc
        (arm64StateOwnOpt useTpidr (arm64ApplyRegs rb' s) ∗
          (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ [.pc pc])) := by
  cases lm with
  | erased =>
    simp only [arm64ModeCtx, arm64DecodedAt, arm64StateOwnOpt,
      L0Machine.ditCtx, L0Machine.leakRes,
      arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr]
    ipm enter as [[hEff, hCt, hSysc, hMem], _, exists word, [pure hDecP, hCode], [hRegs, hTpidr], _]
    rcases hDecP with ⟨hAlign, hDecWord, _⟩
    have hstep := AtomSep.Effects.step_pure_mem (onExit := onExit)
      hAlign hDecWord heval (AtomSep.Effects.isZeroMemNoSvc_of_isCtPureNoEff hpure) hdit_pres hcpu
    ipm goal apply by arm64_wpAtEffAt_of_reachesEffAt (R := arm64TpidrOwnOpt useTpidr s.tpidrEl0) hstep (by
      ipm enter as [[_, hRegs'], hTp]
      ipm frame!)
    ipm frame!
  | traced =>
    simp only [arm64ModeCtx, arm64DecodedAt, arm64StateOwnOpt, arm64LeakInv,
      L0Machine.ditCtx, L0Machine.leakRes, arm64L0MachineOpt,
      arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr]
    ipm enter as [hEff, hDit, exists word, [pure hDecP, hCode], [hRegs, hTpidr], [hCt, pure hTr]]
    rcases hDecP with ⟨hAlign, hDecWord, _⟩
    have hstep := AtomSep.Effects.step_pure_ct (onExit := onExit) (dq := .discarded) (ct0 := tr)
      hAlign hDecWord heval hpure hdit_pres hcpu
    ipm goal apply by arm64_wpAtEffAt_of_reachesEffAt (R := arm64TpidrOwnOpt useTpidr s.tpidrEl0) hstep (by
      ipm enter as [[[_, hCt', _], hRegs'], hTp]
      ipm frame!
      ipm goal pure
      exact ctTrace?_append hTr (ctTrace?_pc pc))
    ipm frame!

/-- Unified `.erased` + `.traced` single-step WP for any `isCtPureNoEff` instruction whose
    `evalPureInstr?` succeeds and preserves `PSTATE.DIT`. -/
theorem arm64_step_pure_wp
    (lm : LeakModel)
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc nextPc : BitVec 64} {insn : Instr} {s : _root_.Arm64.State}
    {rb' : AtomSep.MachineRegs} {tr : List (AsmCore.Effect RegWidth)}
    (heval : AtomSep.evalPureInstr? pc insn (AtomSep.MachineRegs.ofState s) = some (nextPc, rb'))
    (hpure : AtomSep.Effects.isCtPureNoEff insn = true)
    (hdit_pres : ∀ st : _root_.Arm64.State, (execInstPure insn st).dit = st.dit)
    (hcpu : AtomSep.instrSupportedBy .baseline insn = true := by rfl) :
    (arm64ModeCtx lm ∗ arm64L0Machine.ditCtx lm ∗ arm64DecodedAt pc insn ∗
      arm64StateOwn s ∗ arm64L0Machine.leakRes lm tr) ⊢
      arm64L0Machine.wpAtEffAt onExit pc nextPc
        (arm64StateOwn (arm64ApplyRegs rb' s) ∗ arm64L0Machine.leakRes lm (tr ++ [.pc pc])) :=
  arm64_step_pure_wp_opt true lm heval hpure hdit_pres hcpu

/-- Parameterized erased-mode single-step WP for ANY `isZeroMemNoSvc` pure instruction. -/
theorem arm64_step_pure_erased_wp_opt
    (useTpidr : Bool)
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc nextPc : BitVec 64} {insn : Instr} {s : _root_.Arm64.State}
    {rb' : AtomSep.MachineRegs} {tr : List (AsmCore.Effect RegWidth)}
    (heval : AtomSep.evalPureInstr? pc insn (AtomSep.MachineRegs.ofState s) = some (nextPc, rb'))
    (hzero : AtomSep.Effects.isZeroMemNoSvc insn = true)
    (hdit_pres : ∀ st : _root_.Arm64.State, (execInstPure insn st).dit = st.dit)
    (hcpu : AtomSep.instrSupportedBy .baseline insn = true := by rfl) :
    (arm64ModeCtx .erased ∗ (arm64L0MachineOpt useTpidr).ditCtx .erased ∗ arm64DecodedAt pc insn ∗
      arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes .erased tr) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc
        (arm64StateOwnOpt useTpidr (arm64ApplyRegs rb' s) ∗
          (arm64L0MachineOpt useTpidr).leakRes .erased (tr ++ [.pc pc])) := by
  simp only [arm64ModeCtx, arm64DecodedAt, arm64StateOwnOpt,
    L0Machine.ditCtx, L0Machine.leakRes,
    arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr]
  ipm enter as [[hEff, hCt, hSysc, hMem], _, exists word, [pure hDecP, hCode], [hRegs, hTpidr], _]
  rcases hDecP with ⟨hAlign, hDecWord, _⟩
  have hstep := AtomSep.Effects.step_pure_mem (onExit := onExit)
    hAlign hDecWord heval hzero hdit_pres hcpu
  ipm goal apply by arm64_wpAtEffAt_of_reachesEffAt (R := arm64TpidrOwnOpt useTpidr s.tpidrEl0) hstep (by
    ipm enter as [[_, hRegs'], hTp]
    ipm frame!)
  ipm frame!

/-- Erased-mode single-step WP for ANY `isZeroMemNoSvc` pure instruction (including `.varTime`
    floating-point and `.leakInputs` non-DIT SIMD islands). -/
theorem arm64_step_pure_erased_wp
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc nextPc : BitVec 64} {insn : Instr} {s : _root_.Arm64.State}
    {rb' : AtomSep.MachineRegs} {tr : List (AsmCore.Effect RegWidth)}
    (heval : AtomSep.evalPureInstr? pc insn (AtomSep.MachineRegs.ofState s) = some (nextPc, rb'))
    (hzero : AtomSep.Effects.isZeroMemNoSvc insn = true)
    (hdit_pres : ∀ st : _root_.Arm64.State, (execInstPure insn st).dit = st.dit)
    (hcpu : AtomSep.instrSupportedBy .baseline insn = true := by rfl) :
    (arm64ModeCtx .erased ∗ arm64L0Machine.ditCtx .erased ∗ arm64DecodedAt pc insn ∗
      arm64StateOwn s ∗ arm64L0Machine.leakRes .erased tr) ⊢
      arm64L0Machine.wpAtEffAt onExit pc nextPc
        (arm64StateOwn (arm64ApplyRegs rb' s) ∗ arm64L0Machine.leakRes .erased (tr ++ [.pc pc])) :=
  arm64_step_pure_erased_wp_opt true heval hzero hdit_pres hcpu

/-- Parameterized `.erased` + `.traced` single-step WP for `UDIV` / `SDIV`. -/
theorem arm64_step_div_wp_opt
    (useTpidr : Bool) (lm : LeakModel)
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc nextPc : BitVec 64} {w : RegWidth} {op : DataProc2Op} {rd rn rm : Reg}
    {s : _root_.Arm64.State} {rb' : AtomSep.MachineRegs}
    {tr : List (AsmCore.Effect RegWidth)}
    (hdiv : op = .UDIV ∨ op = .SDIV)
    (heval : AtomSep.evalPureInstr? pc (.dataProc2 w op rd rn rm) (AtomSep.MachineRegs.ofState s) =
      some (nextPc, rb')) :
    let ev := AsmCore.Effect.divOp w (op == .SDIV)
      ((AtomSep.MachineRegs.ofState s).readReg w rn)
      ((AtomSep.MachineRegs.ofState s).readReg w rm)
    (arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗
      arm64DecodedAt pc (.dataProc2 w op rd rn rm) ∗
      arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc
        (arm64StateOwnOpt useTpidr (arm64ApplyRegs rb' s) ∗
          (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ [.pc pc, ev])) := by
  intro ev
  cases lm with
  | erased =>
    simp only [arm64ModeCtx, arm64DecodedAt, arm64StateOwnOpt,
      arm64L0MachineOpt_ditCtx_erased, arm64L0MachineOpt_leakRes_erased,
      arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr]
    ipm enter as [[hEff, hCt, hSysc, hMem], _, exists word, [pure hDecP, hCode], [hRegs, hTpidr], _]
    rcases hDecP with ⟨hAlign, hDecWord, _⟩
    have hstep := AtomSep.Effects.step_pure_mem (onExit := onExit) hAlign hDecWord heval rfl
      (AtomSep.Effects.execInstPure_dit_of_isPureAluBranch rfl)
    ipm goal apply by arm64_wpAtEffAt_of_reachesEffAt (R := arm64TpidrOwnOpt useTpidr s.tpidrEl0) hstep (by
      ipm enter as [[_, hRegs'], hTp]
      ipm frame!)
    ipm frame!
  | traced =>
    simp only [arm64ModeCtx, arm64DecodedAt, arm64StateOwnOpt, arm64LeakInv,
      arm64L0MachineOpt_ditCtx_traced, arm64L0MachineOpt_leakRes_traced,
      arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr]
    ipm enter as [hEff, hDit, exists word, [pure hDecP, hCode], [hRegs, hTpidr], [hCt, pure hTr]]
    rcases hDecP with ⟨hAlign, hDecWord, _⟩
    have hstep := AtomSep.Effects.step_div_ct (onExit := onExit) (dq := .discarded) (ct0 := tr)
      hAlign hDecWord hdiv heval
    ipm goal apply by arm64_wpAtEffAt_of_reachesEffAt (R := arm64TpidrOwnOpt useTpidr s.tpidrEl0) hstep (by
      ipm enter as [[[_, hCt', _], hRegs'], hTp]
      ipm frame!
      ipm goal pure
      have hEv : AsmCore.ctTrace? [.pc pc, ev] = some [.pc pc, ev] := rfl
      exact ctTrace?_append hTr hEv)
    ipm frame!

private theorem instrSupportedBy_of_condBrTaken? {inst : Instr} {rb : AtomSep.MachineRegs}
    {taken : Bool} (h : AtomSep.Effects.condBrTaken? inst rb = some taken) :
    AtomSep.instrSupportedBy .baseline inst = true := by
  cases inst <;> first | rfl | cases h

private theorem instrSupportedBy_of_evalMemReadEff? {pc : BitVec 64} {inst : Instr}
    {rb : AtomSep.MachineRegs} {effs : List (AsmCore.Effect RegWidth)}
    (h : AtomSep.Effects.evalMemReadEff? pc inst rb = some effs) :
    AtomSep.instrSupportedBy .baseline inst = true := by
  cases inst <;> first | rfl | cases h

/-- Parameterized `.erased` + `.traced` single-step WP for a conditional branch (`B.<cond>`,
    `CBZ`/`CBNZ`, `TBZ`/`TBNZ`), emitting `[.pc pc, .branch taken]` in `.traced` mode. -/
theorem arm64_step_condBr_wp_opt
    (useTpidr : Bool) (lm : LeakModel)
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc nextPc : BitVec 64} {insn : Instr} {s : _root_.Arm64.State}
    {rb' : AtomSep.MachineRegs} {taken : Bool}
    {tr : List (AsmCore.Effect RegWidth)}
    (heval : AtomSep.evalPureInstr? pc insn (AtomSep.MachineRegs.ofState s) = some (nextPc, rb'))
    (htaken : AtomSep.Effects.condBrTaken? insn (AtomSep.MachineRegs.ofState s) = some taken) :
    (arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64DecodedAt pc insn ∗
      arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc
        (arm64StateOwnOpt useTpidr (arm64ApplyRegs rb' s) ∗
          (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ [.pc pc, .branch taken])) := by
  cases lm with
  | erased =>
    exact arm64_step_pure_erased_wp_opt useTpidr heval
      (AtomSep.Effects.isZeroMemNoSvc_of_condBrTaken? htaken)
      (AtomSep.Effects.execInstPure_dit_of_condBrTaken? htaken)
      (instrSupportedBy_of_condBrTaken? htaken)
  | traced =>
    simp only [arm64ModeCtx, arm64DecodedAt, arm64StateOwnOpt, arm64LeakInv,
      arm64L0MachineOpt_ditCtx_traced, arm64L0MachineOpt_leakRes_traced,
      arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr]
    ipm enter as [hEff, hDit, exists word, [pure hDecP, hCode], [hRegs, hTpidr], [hCt, pure hTr]]
    rcases hDecP with ⟨hAlign, hDecWord, _⟩
    have hstep := AtomSep.Effects.step_condBr_ct (onExit := onExit) (dq := .discarded) (ct0 := tr)
      hAlign hDecWord heval htaken
    have hEv : AsmCore.ctTrace? ([.pc pc, .branch taken] : List (AsmCore.Effect RegWidth)) =
        some [.pc pc, .branch taken] := rfl
    have hPost :
        (((AtomSep.effectsIgnored ∗ AtomSep.ctTraceOwn (tr ++ [.pc pc, .branch taken]) ∗
            AtomSep.ditOwn .discarded true) ∗ AtomSep.regsOwn rb') ∗
          arm64TpidrOwnOpt useTpidr s.tpidrEl0) ⊢
        ((AtomSep.regsOwn rb' ∗ arm64TpidrOwnOpt useTpidr s.tpidrEl0) ∗
          (AtomSep.ctTraceOwn (tr ++ [.pc pc, .branch taken]) ∗
            ⌜AsmCore.ctTrace? (tr ++ [.pc pc, .branch taken]) =
              some (tr ++ [.pc pc, .branch taken])⌝)) := by
      ipm enter as [[[_, hCt', _], hRegs'], hTp]
      ipm frame!
      ipm goal pure
      exact ctTrace?_append hTr hEv
    ipm goal apply by arm64_wpAtEffAt_of_reachesEffAt (R := arm64TpidrOwnOpt useTpidr s.tpidrEl0) hstep hPost
    ipm frame!

/-- Unified `.erased` + `.traced` single-step WP for a conditional branch (`B.<cond>`, `CBZ`/`CBNZ`,
    `TBZ`/`TBNZ`), emitting `[.pc pc, .branch taken]` in `.traced` mode. -/
theorem arm64_step_condBr_wp
    (lm : LeakModel)
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc nextPc : BitVec 64} {insn : Instr} {s : _root_.Arm64.State}
    {rb' : AtomSep.MachineRegs} {taken : Bool}
    {tr : List (AsmCore.Effect RegWidth)}
    (heval : AtomSep.evalPureInstr? pc insn (AtomSep.MachineRegs.ofState s) = some (nextPc, rb'))
    (htaken : AtomSep.Effects.condBrTaken? insn (AtomSep.MachineRegs.ofState s) = some taken) :
    (arm64ModeCtx lm ∗ arm64L0Machine.ditCtx lm ∗ arm64DecodedAt pc insn ∗
      arm64StateOwn s ∗ arm64L0Machine.leakRes lm tr) ⊢
      arm64L0Machine.wpAtEffAt onExit pc nextPc
        (arm64StateOwn (arm64ApplyRegs rb' s) ∗
          arm64L0Machine.leakRes lm (tr ++ [.pc pc, .branch taken])) :=
  arm64_step_condBr_wp_opt true lm heval htaken

/-- Unified `.erased` + `.traced` single-step WP for `UDIV` / `SDIV`, emitting `.divOp` in
    `.traced` mode and zero leakage overhead in `.erased` mode. -/
theorem arm64_step_div_wp
    (lm : LeakModel)
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc nextPc : BitVec 64} {w : RegWidth} {op : DataProc2Op} {rd rn rm : Reg}
    {s : _root_.Arm64.State} {rb' : AtomSep.MachineRegs}
    {tr : List (AsmCore.Effect RegWidth)}
    (hdiv : op = .UDIV ∨ op = .SDIV)
    (heval : AtomSep.evalPureInstr? pc (.dataProc2 w op rd rn rm) (AtomSep.MachineRegs.ofState s) =
      some (nextPc, rb')) :
    let ev := AsmCore.Effect.divOp w (op == .SDIV)
      ((AtomSep.MachineRegs.ofState s).readReg w rn)
      ((AtomSep.MachineRegs.ofState s).readReg w rm)
    (arm64ModeCtx lm ∗ arm64L0Machine.ditCtx lm ∗
      arm64DecodedAt pc (.dataProc2 w op rd rn rm) ∗
      arm64StateOwn s ∗ arm64L0Machine.leakRes lm tr) ⊢
      arm64L0Machine.wpAtEffAt onExit pc nextPc
        (arm64StateOwn (arm64ApplyRegs rb' s) ∗ arm64L0Machine.leakRes lm (tr ++ [.pc pc, ev])) :=
  arm64_step_div_wp_opt true lm hdiv heval

/-- Unified `.erased` + `.traced` single-step WP for `MRS Xt, TPIDR_EL0` (`0x5e82#15`). -/
theorem arm64_step_mrs_tpidr_wp
    (lm : LeakModel)
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc : BitVec 64} {rt : Reg} {s : _root_.Arm64.State}
    {tr : List (AsmCore.Effect RegWidth)} :
    let rb' := (AtomSep.MachineRegs.ofState s).writeReg64 rt s.tpidrEl0
    let dynEff := AsmCore.Effect.nonDit [s.tpidrEl0]
    (arm64ModeCtx lm ∗ arm64L0Machine.ditCtx lm ∗
      arm64DecodedAt pc (.sysReg true 0x5e82#15 rt) ∗
      arm64StateOwn s ∗ arm64L0Machine.leakRes lm tr) ⊢
      arm64L0Machine.wpAtEffAt onExit pc (pc + 4#64)
        (arm64StateOwn (arm64ApplyRegs rb' s) ∗ arm64L0Machine.leakRes lm (tr ++ [.pc pc, dynEff])) := by
  intro rb' dynEff
  cases lm with
  | erased =>
    simp only [arm64ModeCtx, arm64DecodedAt, arm64StateOwn,
      L0Machine.ditCtx, L0Machine.leakRes,
      arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr]
    ipm enter as [[hEff, hCt, hSysc, hMem], _, exists word, [pure hDecP, hCode], [hRegs, hTpidr], _]
    rcases hDecP with ⟨hAlign, hDecWord, _⟩
    have heff : AtomSep.EffStep (fun d => d = [.pc pc, dynEff]) (fun _ => True) id
        (AtomSep.effectsIgnored ∗ AtomSep.ctTraceIgnored ∗ AtomSep.emp ∗ AtomSep.emp ∗ AtomSep.emp)
        (AtomSep.effectsIgnored ∗ AtomSep.ctTraceIgnored ∗ AtomSep.emp ∗ AtomSep.emp ∗ AtomSep.emp) :=
      AtomSep.EffStep.ofChannels
        .ignored .ignored
        (.unchanged fun d hd => by rw [hd]; rfl)
        .any
        (.zero fun d hd => by rw [hd]; rfl)
    have hstep : AtomSep.Effects.ReachesEffAt onExit pc _ (pc + 4#64) _ :=
      AtomSep.ReachesEff.step_mrs_tpidr_eff (onExit := onExit)
        (rb := AtomSep.MachineRegs.ofState s) (dqTp := .discarded) (tp := s.tpidrEl0)
        hAlign hDecWord heff (fun _ _ => rfl)
    ipm goal apply by arm64_wpAtEffAt_of_reachesEffAt (useTpidr := true) (R := AtomSep.emp) hstep (by
      ipm enter as [[_, [hRegs', hTp']], _]
      ipm frame!)
    ipm frame!
  | traced =>
    simp only [arm64ModeCtx, arm64DecodedAt, arm64StateOwn, arm64LeakInv,
      L0Machine.ditCtx, L0Machine.leakRes, arm64L0Machine,
      arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr]
    ipm enter as [hEff, hDit, exists word, [pure hDecP, hCode], [hRegs, hTpidr], [hCt, pure hTr]]
    rcases hDecP with ⟨hAlign, hDecWord, _⟩
    have hstep := AtomSep.Effects.step_mrs_tpidr_ct (onExit := onExit)
      (rb := AtomSep.MachineRegs.ofState s) (dqTp := .discarded) (dqDit := .discarded)
      (tp := s.tpidrEl0) (ct0 := tr) hAlign hDecWord
    ipm goal apply by arm64_wpAtEffAt_of_reachesEffAt (useTpidr := true) (R := AtomSep.emp) hstep (by
      ipm enter as [[[_, hCt', _], [hRegs', hTp']], _]
      ipm frame!
      ipm goal pure
      have hEv : AsmCore.ctTrace? [.pc pc, dynEff] = some [.pc pc, dynEff] := rfl
      exact ctTrace?_append hTr hEv)
    ipm frame!

/-- Parameterized `.erased` + `.traced` single-step WP for any `FEAT_DIT`-covered scalar, pair, or
    SIMD memory load (`LDR*`, `LDP`). -/
theorem arm64_step_mem_read_wp_opt
    (useTpidr : Bool) (lm : LeakModel)
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc nextPc ea : BitVec 64} {insn : Instr} {s : _root_.Arm64.State}
    {rb' : AtomSep.MachineRegs} {dq : AtomSep.Dfrac} {width : Nat}
    {bs : List (BitVec 8)} {tr effs : List (AsmCore.Effect RegWidth)}
    (hsp : AtomSep.checkMemSPAligned insn (AtomSep.MachineRegs.ofState s) = true)
    (had : AtomSep.evalMemReadAddr? pc insn (AtomSep.MachineRegs.ofState s) = some (ea, width))
    (hlen : bs.length = width)
    (hfin : AtomSep.evalMemReadFinish? pc insn (AtomSep.MachineRegs.ofState s) bs = some (nextPc, rb'))
    (heff : AtomSep.Effects.evalMemReadEff? pc insn (AtomSep.MachineRegs.ofState s) = some effs)
    (hditCov : _root_.Arm64.isDitCovered insn = true)
    (hEffCt : AsmCore.ctTrace? effs = some effs) :
    (arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64DecodedAt pc insn ∗
      (match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits width) ∗
      arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗ AtomSep.ptsTo ea dq bs) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc
        (arm64StateOwnOpt useTpidr (arm64ApplyRegs rb' s) ∗
          (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ (.pc pc :: effs)) ∗
          AtomSep.ptsTo ea dq bs) := by
  cases lm with
  | erased =>
    simp only [arm64ModeCtx, arm64DecodedAt, arm64StateOwnOpt,
      arm64L0MachineOpt_ditCtx_erased, arm64L0MachineOpt_leakRes_erased,
      arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr]
    ipm enter as [[hEff, hCt, hSysc, hMem], _, exists word, [pure hDecP, hCode], _, [hRegs, hTpidr], _, hPts]
    rcases hDecP with ⟨hAlign, hDecWord, _⟩
    have hstep := AtomSep.Effects.step_mem_read_mem_spend (onExit := onExit) (dq := dq)
      hAlign hDecWord hsp had hlen hfin heff
    ipm have hMC consuming hMem by AtomSep.memCreditsUnbounded_mint width
    ipm goal apply by arm64_wpAtEffAt_of_reachesEffAt (R := arm64TpidrOwnOpt useTpidr s.tpidrEl0) hstep (by
      ipm enter as [[_, [hRegs', hPts']], hTp]
      ipm frame!)
    ipm frame!
  | traced =>
    simp only [arm64ModeCtx, arm64DecodedAt, arm64StateOwnOpt, arm64LeakInv,
      arm64L0MachineOpt_ditCtx_traced, arm64L0MachineOpt_leakRes_traced,
      arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr]
    ipm enter as [hEff, hDit, exists word, [pure hDecP, hCode], hCred, [hRegs, hTpidr], [hCt, pure hTr], hPts]
    rcases hDecP with ⟨hAlign, hDecWord, _⟩
    have hstep := AtomSep.Effects.step_mem_read_ct_spend (onExit := onExit) (dq := dq) (dqDit := .discarded) (ct0 := tr)
      hAlign hDecWord hsp had hlen hfin heff hditCov
    ipm goal apply by arm64_wpAtEffAt_of_reachesEffAt (R := arm64TpidrOwnOpt useTpidr s.tpidrEl0) hstep (by
      ipm enter as [[[_, hCt', _, _], [hRegs', hPts']], hTp]
      ipm frame!
      ipm goal pure
      have hCons : AsmCore.ctTrace? (.pc pc :: effs) = some (.pc pc :: effs) := by
        rw [AtomSep.Effects.ctTrace?_cons, hEffCt]; rfl
      exact ctTrace?_append hTr hCons)
    ipm frame!

/-- Unified `.erased` + `.traced` single-step WP for any `FEAT_DIT`-covered scalar, pair, or SIMD
    memory load (`LDR*`, `LDP`). -/
theorem arm64_step_mem_read_wp
    (lm : LeakModel)
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc nextPc ea : BitVec 64} {insn : Instr} {s : _root_.Arm64.State}
    {rb' : AtomSep.MachineRegs} {dq : AtomSep.Dfrac} {width : Nat}
    {bs : List (BitVec 8)} {tr effs : List (AsmCore.Effect RegWidth)}
    (hsp : AtomSep.checkMemSPAligned insn (AtomSep.MachineRegs.ofState s) = true)
    (had : AtomSep.evalMemReadAddr? pc insn (AtomSep.MachineRegs.ofState s) = some (ea, width))
    (hlen : bs.length = width)
    (hfin : AtomSep.evalMemReadFinish? pc insn (AtomSep.MachineRegs.ofState s) bs = some (nextPc, rb'))
    (heff : AtomSep.Effects.evalMemReadEff? pc insn (AtomSep.MachineRegs.ofState s) = some effs)
    (hditCov : _root_.Arm64.isDitCovered insn = true)
    (hEffCt : AsmCore.ctTrace? effs = some effs) :
    (arm64ModeCtx lm ∗ arm64L0Machine.ditCtx lm ∗ arm64DecodedAt pc insn ∗
      (match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits width) ∗
      arm64StateOwn s ∗ arm64L0Machine.leakRes lm tr ∗ AtomSep.ptsTo ea dq bs) ⊢
      arm64L0Machine.wpAtEffAt onExit pc nextPc
        (arm64StateOwn (arm64ApplyRegs rb' s) ∗
          arm64L0Machine.leakRes lm (tr ++ (.pc pc :: effs)) ∗
          AtomSep.ptsTo ea dq bs) :=
  arm64_step_mem_read_wp_opt true lm hsp had hlen hfin heff hditCov hEffCt

/-- Parameterized `.erased` + `.traced` single-step WP for any scalar, pair, or SIMD memory store
    (`STR*`, `STP`) over `wpWritable`. -/
theorem arm64_step_mem_write_wp_opt
    (useTpidr : Bool) (lm : LeakModel)
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc nextPc ea : BitVec 64} {insn : Instr} {s : _root_.Arm64.State}
    {rb' : AtomSep.MachineRegs} {newBs : List (BitVec 8)}
    {tr effs : List (AsmCore.Effect RegWidth)}
    (hsp : AtomSep.checkMemSPAligned insn (AtomSep.MachineRegs.ofState s) = true)
    (heval : AtomSep.evalMemWrite? pc insn (AtomSep.MachineRegs.ofState s) =
      some (ea, newBs, nextPc, rb'))
    (heff : AtomSep.Effects.evalMemWriteEff? insn (AtomSep.MachineRegs.ofState s) = some effs)
    (hEffCt : AsmCore.ctTrace? effs = some effs) :
    (arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64DecodedAt pc insn ∗
      (match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits newBs.length) ∗
      arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
      wpWritable arm64V4Arch.logic ea newBs.length) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc
        (arm64StateOwnOpt useTpidr (arm64ApplyRegs rb' s) ∗
          (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ (.pc pc :: effs)) ∗
          AtomSep.ptsTo ea .full newBs) := by
  cases lm with
  | erased =>
    simp only [arm64ModeCtx, arm64DecodedAt, arm64StateOwnOpt, wpWritable,
      arm64L0MachineOpt_ditCtx_erased, arm64L0MachineOpt_leakRes_erased,
      arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr]
    ipm enter as [[hEff, hCt, hSysc, hMem], _, exists word, [pure hDecP, hCode], _, [hRegs, hTpidr], _, (hUninit | exists oldBs, [pure hOldLen, hPts])]
    · rcases hDecP with ⟨hAlign, hDecWord, _⟩
      ipm have hMC consuming hMem by AtomSep.memCreditsUnbounded_mint newBs.length
      have hstep := AtomSep.Effects.step_mem_write_uninit_mem_spend (onExit := onExit)
        hAlign hDecWord hsp heval heff
      ipm goal apply by arm64_wpAtEffAt_of_reachesEffAt (R := arm64TpidrOwnOpt useTpidr s.tpidrEl0) hstep (by
        ipm enter as [[_, [hRegs', hPts']], hTp]
        ipm frame!)
      ipm frame!
    · rcases hDecP with ⟨hAlign, hDecWord, _⟩
      ipm have hMC consuming hMem by AtomSep.memCreditsUnbounded_mint newBs.length
      have hstep := AtomSep.Effects.step_mem_write_mem_spend (onExit := onExit)
        hAlign hDecWord hsp heval hOldLen heff
      ipm goal apply by arm64_wpAtEffAt_of_reachesEffAt (R := arm64TpidrOwnOpt useTpidr s.tpidrEl0) hstep (by
        ipm enter as [[_, [hRegs', hPts']], hTp]
        ipm frame!)
      ipm frame!
  | traced =>
    simp only [arm64ModeCtx, arm64DecodedAt, arm64StateOwnOpt, arm64LeakInv, wpWritable,
      arm64L0MachineOpt_ditCtx_traced, arm64L0MachineOpt_leakRes_traced,
      arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr]
    ipm enter as [hEff, hDit, exists word, [pure hDecP, hCode], hCred, [hRegs, hTpidr], [hCt, pure hTr], (hUninit | exists oldBs, [pure hOldLen, hPts])]
    · rcases hDecP with ⟨hAlign, hDecWord, _⟩
      have hstep := AtomSep.Effects.step_mem_write_uninit_ct_spend (onExit := onExit) (dqDit := .discarded) (ct0 := tr)
        hAlign hDecWord hsp heval heff
      ipm goal apply by arm64_wpAtEffAt_of_reachesEffAt (R := arm64TpidrOwnOpt useTpidr s.tpidrEl0) hstep (by
        ipm enter as [[[_, hCt', _, _], [hRegs', hPts']], hTp]
        ipm frame!
        ipm goal pure
        have hCons : AsmCore.ctTrace? (.pc pc :: effs) = some (.pc pc :: effs) := by
          rw [AtomSep.Effects.ctTrace?_cons, hEffCt]; rfl
        exact ctTrace?_append hTr hCons)
      ipm frame!
    · rcases hDecP with ⟨hAlign, hDecWord, _⟩
      have hstep := AtomSep.Effects.step_mem_write_ct_spend (onExit := onExit) (dqDit := .discarded) (ct0 := tr)
        hAlign hDecWord hsp heval hOldLen heff
      ipm goal apply by arm64_wpAtEffAt_of_reachesEffAt (R := arm64TpidrOwnOpt useTpidr s.tpidrEl0) hstep (by
        ipm enter as [[[_, hCt', _, _], [hRegs', hPts']], hTp]
        ipm frame!
        ipm goal pure
        have hCons : AsmCore.ctTrace? (.pc pc :: effs) = some (.pc pc :: effs) := by
          rw [AtomSep.Effects.ctTrace?_cons, hEffCt]; rfl
        exact ctTrace?_append hTr hCons)
      ipm frame!

/-- Unified `.erased` + `.traced` single-step WP for any scalar, pair, or SIMD memory store
    (`STR*`, `STP`) over `wpWritable` (handling both `ptsToUninit` and initialized `ptsTo .full`). -/
theorem arm64_step_mem_write_wp
    (lm : LeakModel)
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc nextPc ea : BitVec 64} {insn : Instr} {s : _root_.Arm64.State}
    {rb' : AtomSep.MachineRegs} {newBs : List (BitVec 8)}
    {tr effs : List (AsmCore.Effect RegWidth)}
    (hsp : AtomSep.checkMemSPAligned insn (AtomSep.MachineRegs.ofState s) = true)
    (heval : AtomSep.evalMemWrite? pc insn (AtomSep.MachineRegs.ofState s) =
      some (ea, newBs, nextPc, rb'))
    (heff : AtomSep.Effects.evalMemWriteEff? insn (AtomSep.MachineRegs.ofState s) = some effs)
    (hEffCt : AsmCore.ctTrace? effs = some effs) :
    (arm64ModeCtx lm ∗ arm64L0Machine.ditCtx lm ∗ arm64DecodedAt pc insn ∗
      (match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits newBs.length) ∗
      arm64StateOwn s ∗ arm64L0Machine.leakRes lm tr ∗
      wpWritable arm64V4Arch.logic ea newBs.length) ⊢
      arm64L0Machine.wpAtEffAt onExit pc nextPc
        (arm64StateOwn (arm64ApplyRegs rb' s) ∗
          arm64L0Machine.leakRes lm (tr ++ (.pc pc :: effs)) ∗
          AtomSep.ptsTo ea .full newBs) :=
  arm64_step_mem_write_wp_opt true lm hsp heval heff hEffCt

/-! ### Monitor-Tracked Single-Step WP Bridges (`mon : Bool`) -/

/-- Instruction preserves the local LL/SC exclusive reservation (`exclMonOwn (some true)`). -/
@[expose] def arm64InsnPreservesExcl (inst : Instr) : Prop :=
  (∀ sz acq rn rt, inst ≠ .ldxr sz acq rn rt) ∧
  (∀ sz acq rn rt rt2, inst ≠ .ldxp sz acq rn rt rt2) ∧
  (∀ sz rel rs rn rt, inst ≠ .stxr sz rel rs rn rt) ∧
  (∀ sz rel rs rn rt rt2, inst ≠ .stxp sz rel rs rn rt rt2) ∧
  (∀ crm, inst ≠ .barrier crm 2#3) ∧
  inst ≠ .system false 0#16

theorem arm64InsnPreservesExcl_of_evalPureInstr? {pc nextPc : BitVec 64} {inst : Instr}
    {rb rb' : AtomSep.MachineRegs}
    (heval : AtomSep.evalPureInstr? pc inst rb = some (nextPc, rb'))
    (hNotClrex : ∀ crm, inst ≠ .barrier crm 2#3) :
    arm64InsnPreservesExcl inst := by
  refine ⟨?_, ?_, ?_, ?_, hNotClrex, ?_⟩ <;>
    (intros; intro h; subst h; cases heval)

theorem arm64InsnPreservesExcl_of_evalMemReadEff? {pc : BitVec 64} {inst : Instr}
    {rb : AtomSep.MachineRegs} {effs : List (AsmCore.Effect RegWidth)}
    (heff : AtomSep.Effects.evalMemReadEff? pc inst rb = some effs) :
    arm64InsnPreservesExcl inst := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intros; intro h; subst h; cases heff)

theorem arm64InsnPreservesExcl_of_evalMemWrite? {pc ea nextPc : BitVec 64} {inst : Instr}
    {rb rb' : AtomSep.MachineRegs} {bs : List (BitVec 8)}
    (heval : AtomSep.evalMemWrite? pc inst rb = some (ea, bs, nextPc, rb')) :
    arm64InsnPreservesExcl inst := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intros; intro h; subst h; cases heval)

theorem arm64InsnPreservesExcl_of_condBrTaken? {inst : Instr} {rb : AtomSep.MachineRegs}
    {taken : Bool} (htaken : AtomSep.Effects.condBrTaken? inst rb = some taken) :
    arm64InsnPreservesExcl inst := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intros; intro h; subst h; cases htaken)

private theorem arm64_isDetPureInst_of_evalPureInstr? {pc nextPc : BitVec 64} {inst : Instr}
    {rb rb' : AtomSep.MachineRegs}
    (heval : AtomSep.evalPureInstr? pc inst rb = some (nextPc, rb')) :
    AtomSep.isDetPureInst inst = true := by
  cases inst with
  | sve s => cases s <;> first | rfl | cases heval
  | sysReg isRead _ _ => cases isRead <;> first | rfl | cases heval
  | _ => rfl

private theorem arm64_isMovprfxInst_of_evalPureInstr? {pc nextPc : BitVec 64} {inst : Instr}
    {rb rb' : AtomSep.MachineRegs}
    (heval : AtomSep.evalPureInstr? pc inst rb = some (nextPc, rb')) :
    AtomSep.isMovprfxInst inst = false := by
  cases inst with
  | sve s => cases s <;> first | rfl | cases heval
  | _ => rfl

private theorem arm64_isExclLoadInst_of_evalPureInstr? {pc nextPc : BitVec 64} {inst : Instr}
    {rb rb' : AtomSep.MachineRegs}
    (heval : AtomSep.evalPureInstr? pc inst rb = some (nextPc, rb')) :
    AtomSep.isExclLoadInst inst = false := by
  cases inst <;> first | rfl | cases heval

private theorem arm64_notDitWrite_of_evalPureInstr? {pc nextPc : BitVec 64} {inst : Instr}
    {rb rb' : AtomSep.MachineRegs}
    (heval : AtomSep.evalPureInstr? pc inst rb = some (nextPc, rb')) :
    (match (generalizing := false) inst with
      | .msrDitImm _ => true
      | .sysReg false sysreg _ => sysreg == 0x5a15#15
      | _ => false) = false := by
  cases inst with
  | msrDitImm _ => cases heval
  | sysReg isRead _ _ => cases isRead <;> first | rfl | cases heval
  | _ => rfl

private theorem arm64_isDetPureInst_of_evalMemReadEff? {pc : BitVec 64} {inst : Instr}
    {rb : AtomSep.MachineRegs} {effs : List (AsmCore.Effect RegWidth)}
    (heff : AtomSep.Effects.evalMemReadEff? pc inst rb = some effs) :
    AtomSep.isDetPureInst inst = true := by
  cases inst with
  | sve _ | sysReg _ _ _ => cases heff
  | _ => rfl

private theorem arm64_isMovprfxInst_of_evalMemReadEff? {pc : BitVec 64} {inst : Instr}
    {rb : AtomSep.MachineRegs} {effs : List (AsmCore.Effect RegWidth)}
    (heff : AtomSep.Effects.evalMemReadEff? pc inst rb = some effs) :
    AtomSep.isMovprfxInst inst = false := by
  cases inst with
  | sve _ => cases heff
  | _ => rfl

private theorem arm64_isDetPureInst_of_evalMemWrite? {pc ea nextPc : BitVec 64} {inst : Instr}
    {rb rb' : AtomSep.MachineRegs} {bs : List (BitVec 8)}
    (heval : AtomSep.evalMemWrite? pc inst rb = some (ea, bs, nextPc, rb')) :
    AtomSep.isDetPureInst inst = true := by
  cases inst with
  | sve _ | sysReg _ _ _ => cases heval
  | _ => rfl

private theorem arm64_isMovprfxInst_of_evalMemWrite? {pc ea nextPc : BitVec 64} {inst : Instr}
    {rb rb' : AtomSep.MachineRegs} {bs : List (BitVec 8)}
    (heval : AtomSep.evalMemWrite? pc inst rb = some (ea, bs, nextPc, rb')) :
    AtomSep.isMovprfxInst inst = false := by
  cases inst with
  | sve _ => cases heval
  | _ => rfl

private theorem arm64_evalPure_to_state_eq {pc nextPc : BitVec 64} {inst : Instr}
    {rb rb' : AtomSep.MachineRegs} {s : _root_.Arm64.State}
    (hrun : s.status = .Running) (hpc : s.pc = pc) (hrb : AtomSep.MachineRegs.ofState s = rb)
    (hfpcr : s.fpcr = 0#32)
    (heval : AtomSep.evalPureInstr? pc inst rb = some (nextPc, rb'))
    (hdit_eq : (execInstPure inst s).dit = s.dit)
    (hcpu : AtomSep.instrSupportedBy s.cpu inst = true) :
    let s' := execInstPure inst s
    s'.status = .Running ∧ s'.pc = nextPc ∧ AtomSep.MachineRegs.ofState s' = rb' ∧
    s'.mem = s.mem ∧ s'.tpidrEl0 = s.tpidrEl0 ∧ s'.brkStart = s.brkStart ∧ s'.brk = s.brk ∧
    s'.physMemAvail = s.physMemAvail ∧ s'.fs = s.fs ∧ s'.trace = s.trace ∧
    s'.sigActions = s.sigActions ∧ s'.sigAltStack = s.sigAltStack ∧ s'.sigMask = s.sigMask ∧
    s'.sigPending = s.sigPending ∧ s'.exclFails = s.exclFails ∧ s'.dit = s.dit ∧
    s'.fpcr = s.fpcr := by
  have hs := AtomSep.evalPureInstr?_sound (s := s) hpc hfpcr (hrb ▸ heval) hcpu
  rw [hdit_eq] at hs
  dsimp only
  rw [hs]
  exact ⟨hrun, rfl, AtomSep.MachineRegs.ofState_applyToState _ _,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem arm64_bv_add_ofNat_succ (addr : BitVec 64) (n : Nat) :
    addr + 1#64 + BitVec.ofNat 64 n = addr + BitVec.ofNat 64 (n + 1) := by
  rw [BitVec.add_assoc, show (1#64 : BitVec 64) + BitVec.ofNat 64 n = BitVec.ofNat 64 (n + 1) by
    rw [BitVec.add_comm]; exact (BitVec.ofNat_add n 1).symm]

private theorem arm64_allPerm_add (m : AsmCore.Memory) (p : Option AsmCore.Perm → Bool) (addr : BitVec 64) :
    ∀ n1 n2 : Nat,
      m.allPerm p addr (n1 + n2) =
        (m.allPerm p addr n1 && m.allPerm p (addr + BitVec.ofNat 64 n1) n2)
  | 0, n2 => by simp [AsmCore.Mem.allPerm]
  | n1 + 1, n2 => by
    rw [Nat.succ_add]
    simp only [AsmCore.Mem.allPerm]
    rw [arm64_allPerm_add m p (addr + 1#64) n1 n2, arm64_bv_add_ofNat_succ, Bool.and_assoc]

private theorem arm64_allMetaReadable_add (m : AsmCore.Memory) (addr : BitVec 64) :
    ∀ n1 n2 : Nat,
      m.allMetaReadable addr (n1 + n2) =
        (m.allMetaReadable addr n1 && m.allMetaReadable (addr + BitVec.ofNat 64 n1) n2)
  | 0, n2 => by simp [AsmCore.Mem.allMetaReadable]
  | n1 + 1, n2 => by
    rw [Nat.succ_add]
    simp only [AsmCore.Mem.allMetaReadable]
    rw [arm64_allMetaReadable_add m (addr + 1#64) n1 n2, arm64_bv_add_ofNat_succ, Bool.and_assoc]

private theorem arm64_canRead_split {m : AsmCore.Memory} {a : BitVec 64} {n1 n2 : Nat}
    (h : m.canRead a (n1 + n2) = true) :
    m.canRead a n1 = true ∧ m.canRead (a + BitVec.ofNat 64 n1) n2 = true := by
  simp only [AsmCore.Mem.canRead, arm64_allPerm_add, arm64_allMetaReadable_add, Bool.and_eq_true] at h ⊢
  exact ⟨⟨h.1.1, h.2.1⟩, ⟨h.1.2, h.2.2⟩⟩

private theorem arm64_canWrite_split {m : AsmCore.Memory} {a : BitVec 64} {n1 n2 : Nat}
    (h : m.canWrite a (n1 + n2) = true) :
    m.canWrite a n1 = true ∧ m.canWrite (a + BitVec.ofNat 64 n1) n2 = true := by
  simp only [AsmCore.Mem.canWrite, arm64_allPerm_add, Bool.and_eq_true] at h ⊢
  exact h

private theorem arm64_memWidth_bytes_pos (sz : MemWidth) : 0 < sz.bytes := by
  cases sz <;> decide

private theorem arm64_simdMemSize_bytes_pos (sz : SimdMemSize) : 0 < sz.bytes := by
  cases sz <;> decide

private theorem arm64_evalMemReadEff?_sound {pc ea : BitVec 64} {inst : Instr}
    {rb : AtomSep.MachineRegs} {width : Nat} {effs : List (AsmCore.Effect RegWidth)}
    {s s' : _root_.Arm64.State}
    (hpc : s.pc = pc) (hrb : AtomSep.MachineRegs.ofState s = rb)
    (hva : AtomSep.UserVaMappedMem s.mem)
    (hsp : AtomSep.checkMemSPAligned inst rb = true)
    (had : AtomSep.evalMemReadAddr? pc inst rb = some (ea, width))
    (heff : AtomSep.Effects.evalMemReadEff? pc inst rb = some effs)
    (hcan : s.mem.canRead ea width = true) :
    instEffectsBase s s' inst = effs ∧
    AsmCore.memAccessBytes effs = width ∧
    AsmCore.syscallTrace effs = [] ∧
    AsmCore.ctTrace? effs = some effs ∧
    inst ≠ .system false 0#16 := by
  subst hrb
  cases inst with
  | ldr w sz signed rt addr =>
    dsimp only [AtomSep.evalMemReadAddr?] at had; injection had with hp; rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
    dsimp only [AtomSep.Effects.evalMemReadEff?] at heff; injection heff with he; subst he
    have hsp' : checkAddrSPAligned s addr = true := by rwa [← AtomSep.checkAddrSPAlignedPure_ofState]
    have hea : (evalAddrMode s addr).1 = (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).1 :=
      congrArg Prod.fst (AtomSep.evalAddrModePure_ofState s addr).symm
    have hu := AtomSep.untagDataAddr_eq_of_canReadMem s hva (arm64_memWidth_bytes_pos sz) hcan
    refine ⟨?_, by simp [AsmCore.memAccessBytes], rfl, rfl, by intro h; cases h⟩
    change (if !checkAddrSPAligned s addr then ([] : List (AsmCore.Effect RegWidth))
      else let ea' := s.untagDataAddr (evalAddrMode s addr).1;
        if s.mem.canRead ea' sz.bytes then [.memRead ea' sz.bytes] else []) = _
    rw [hsp']; dsimp only; rw [hea, hu, hcan]; rfl
  | ldrLit w signed rt offset =>
    dsimp only [AtomSep.evalMemReadAddr?] at had; injection had with hp; rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
    dsimp only [AtomSep.Effects.evalMemReadEff?] at heff; injection heff with he; subst he
    have hu := AtomSep.untagDataAddr_eq_of_canReadMem s hva (arm64_memWidth_bytes_pos _) hcan
    refine ⟨?_, by simp [AsmCore.memAccessBytes], rfl, rfl, by intro h; cases h⟩
    change (let sz : MemWidth := if signed then .W32 else (w : MemWidth)
      let ea' := s.untagDataAddr (s.pc + offset);
      if s.mem.canRead ea' sz.bytes then ([.memRead ea' sz.bytes] : List (AsmCore.Effect RegWidth)) else []) = _
    dsimp only; rw [hpc, hu, hcan]; rfl
  | ldp w signed rt1 rt2 addr =>
    dsimp only [AtomSep.evalMemReadAddr?] at had; injection had with hp; rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
    dsimp only [AtomSep.Effects.evalMemReadEff?] at heff; injection heff with he; subst he
    have hsp' : checkAddrSPAligned s addr = true := by rwa [← AtomSep.checkAddrSPAlignedPure_ofState]
    have hea : (evalAddrMode s addr).1 = (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).1 :=
      congrArg Prod.fst (AtomSep.evalAddrModePure_ofState s addr).symm
    have hbase : instEffectsBase s s' (.ldp w signed rt1 rt2 addr) =
        if !checkAddrSPAligned s addr then ([] : List (AsmCore.Effect RegWidth))
        else
          let rawEa := (evalAddrMode s addr).1; let sz := pairMemWidth w signed
          let step := BitVec.ofNat 64 sz.bytes
          let ea1 := s.untagDataAddr rawEa; let ea2 := s.untagDataAddr (rawEa + step)
          if s.mem.canRead ea1 sz.bytes && s.mem.canRead ea2 sz.bytes then
            [.memRead ea1 sz.bytes, .memRead ea2 sz.bytes]
          else [] := rfl
    cases signed <;> cases w <;>
    · obtain ⟨hc1, hc2⟩ := arm64_canRead_split hcan
      simp only [Bool.false_eq_true, ↓reduceIte, MemWidth.bytes] at hc1 hc2
      have hu1 := AtomSep.untagDataAddr_eq_of_canReadMem s hva (by decide) hc1
      have hu2 := AtomSep.untagDataAddr_eq_of_canReadMem s hva (by decide) hc2
      refine ⟨?_, by simp [AsmCore.memAccessBytes, pairMemWidth, MemWidth.bytes], rfl, rfl, by intro h; cases h⟩
      rw [hbase, hsp']
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, pairMemWidth, MemWidth.bytes]
      rw [hea, hu1, hu2, hc1, hc2]; rfl
  | ldnp sz rn rt rt2 offset =>
    dsimp only [AtomSep.evalMemReadAddr?] at had; injection had with hp; rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
    dsimp only [AtomSep.Effects.evalMemReadEff?] at heff; injection heff with he; subst he
    have hsp' : checkAddrSPAligned s (.Offset rn offset) = true := by
      have h1 : checkRegSPAligned s rn = true := by rwa [← AtomSep.checkRegSPAlignedPure_ofState]
      exact h1
    cases sz with
    | X64 =>
      obtain ⟨hc1, hc2⟩ := arm64_canRead_split hcan
      simp only [MemWidth.bytes, AtomSep.MachineRegs.readReg64_ofState] at hc1 hc2
      have hu1 := AtomSep.untagDataAddr_eq_of_canReadMem s hva (by decide) hc1
      have hu2 := AtomSep.untagDataAddr_eq_of_canReadMem s hva (by decide) hc2
      refine ⟨?_, by simp [AsmCore.memAccessBytes, MemWidth.bytes], rfl, rfl, by intro h; cases h⟩
      change (if !checkAddrSPAligned s (.Offset rn offset) then ([] : List (AsmCore.Effect RegWidth))
        else
          let rawEa := (evalAddrMode s (.Offset rn offset)).1
          let ea1 := s.untagDataAddr rawEa; let ea2 := s.untagDataAddr (rawEa + 8#64)
          if s.mem.canRead ea1 8 && s.mem.canRead ea2 8 then
            [.memRead ea1 8, .memRead ea2 8] else []) = _
      rw [hsp']; dsimp only [evalAddrMode]; rw [hu1, hu2, hc1, hc2, AtomSep.MachineRegs.readReg64_ofState]; rfl
    | B8 | H16 | W32 =>
      obtain ⟨hc1, hc2⟩ := arm64_canRead_split hcan
      simp only [MemWidth.bytes, AtomSep.MachineRegs.readReg64_ofState] at hc1 hc2
      have hu1 := AtomSep.untagDataAddr_eq_of_canReadMem s hva (by decide) hc1
      have hu2 := AtomSep.untagDataAddr_eq_of_canReadMem s hva (by decide) hc2
      refine ⟨?_, by simp [AsmCore.memAccessBytes, MemWidth.bytes], rfl, rfl, by intro h; cases h⟩
      change (if !checkAddrSPAligned s (.Offset rn offset) then ([] : List (AsmCore.Effect RegWidth))
        else
          let rawEa := (evalAddrMode s (.Offset rn offset)).1
          let ea1 := s.untagDataAddr rawEa; let ea2 := s.untagDataAddr (rawEa + 4#64)
          if s.mem.canRead ea1 4 && s.mem.canRead ea2 4 then
            [.memRead ea1 4, .memRead ea2 4] else []) = _
      rw [hsp']; dsimp only [evalAddrMode]; rw [hu1, hu2, hc1, hc2, AtomSep.MachineRegs.readReg64_ofState]; rfl
  | ldrSimd sz vt addr =>
    dsimp only [AtomSep.evalMemReadAddr?] at had; injection had with hp; rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
    dsimp only [AtomSep.Effects.evalMemReadEff?] at heff; injection heff with he; subst he
    have hsp' : checkAddrSPAligned s addr = true := by rwa [← AtomSep.checkAddrSPAlignedPure_ofState]
    have hea : (evalAddrMode s addr).1 = (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).1 :=
      congrArg Prod.fst (AtomSep.evalAddrModePure_ofState s addr).symm
    have hu := AtomSep.untagDataAddr_eq_of_canReadMem s hva (arm64_simdMemSize_bytes_pos sz) hcan
    refine ⟨?_, by simp [AsmCore.memAccessBytes], rfl, rfl, by intro h; cases h⟩
    change (if !checkAddrSPAligned s addr then ([] : List (AsmCore.Effect RegWidth))
      else let ea' := s.untagDataAddr (evalAddrMode s addr).1;
        if s.mem.canRead ea' sz.bytes then [.memRead ea' sz.bytes] else []) = _
    rw [hsp']; dsimp only; rw [hea, hu, hcan]; rfl
  | ldrSimdLit sz vt offset =>
    dsimp only [AtomSep.evalMemReadAddr?] at had; injection had with hp; rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
    dsimp only [AtomSep.Effects.evalMemReadEff?] at heff; injection heff with he; subst he
    have hu := AtomSep.untagDataAddr_eq_of_canReadMem s hva (arm64_simdMemSize_bytes_pos sz) hcan
    refine ⟨?_, by simp [AsmCore.memAccessBytes], rfl, rfl, by intro h; cases h⟩
    change (let ea' := s.untagDataAddr (s.pc + offset);
      if s.mem.canRead ea' sz.bytes then ([.memRead ea' sz.bytes] : List (AsmCore.Effect RegWidth)) else []) = _
    dsimp only; rw [hpc, hu, hcan]; rfl
  | ldpSimd sz vt1 vt2 addr =>
    dsimp only [AtomSep.evalMemReadAddr?] at had; injection had with hp; rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
    dsimp only [AtomSep.Effects.evalMemReadEff?] at heff; injection heff with he; subst he
    have hsp' : checkAddrSPAligned s addr = true := by rwa [← AtomSep.checkAddrSPAlignedPure_ofState]
    have hea : (evalAddrMode s addr).1 = (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).1 :=
      congrArg Prod.fst (AtomSep.evalAddrModePure_ofState s addr).symm
    obtain ⟨hc1, hc2⟩ := arm64_canRead_split hcan
    have hu1 := AtomSep.untagDataAddr_eq_of_canReadMem s hva (arm64_simdMemSize_bytes_pos sz) hc1
    have hu2 := AtomSep.untagDataAddr_eq_of_canReadMem s hva (arm64_simdMemSize_bytes_pos sz) hc2
    refine ⟨?_, by simp [AsmCore.memAccessBytes], rfl, rfl, by intro h; cases h⟩
    change (if !checkAddrSPAligned s addr then ([] : List (AsmCore.Effect RegWidth))
      else
        let rawEa := (evalAddrMode s addr).1; let step := BitVec.ofNat 64 sz.bytes
        let ea1 := s.untagDataAddr rawEa; let ea2 := s.untagDataAddr (rawEa + step)
        if s.mem.canRead ea1 sz.bytes && s.mem.canRead ea2 sz.bytes then
          [.memRead ea1 sz.bytes, .memRead ea2 sz.bytes]
        else []) = _
    rw [hsp']; dsimp only; rw [hea, hu1, hu2, hc1, hc2]; rfl
  | ldnpSimd sz vt1 vt2 rn offset =>
    dsimp only [AtomSep.evalMemReadAddr?] at had; injection had with hp; rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
    dsimp only [AtomSep.Effects.evalMemReadEff?] at heff; injection heff with he; subst he
    have hsp' : checkRegSPAligned s rn = true := by rwa [← AtomSep.checkRegSPAlignedPure_ofState]
    obtain ⟨hc1, hc2⟩ := arm64_canRead_split hcan
    simp only [AtomSep.MachineRegs.readReg64_ofState] at hc1 hc2
    have hu1 := AtomSep.untagDataAddr_eq_of_canReadMem s hva (arm64_simdMemSize_bytes_pos sz) hc1
    have hu2 := AtomSep.untagDataAddr_eq_of_canReadMem s hva (arm64_simdMemSize_bytes_pos sz) hc2
    refine ⟨?_, by simp [AsmCore.memAccessBytes], rfl, rfl, by intro h; cases h⟩
    change (if !checkRegSPAligned s rn then ([] : List (AsmCore.Effect RegWidth))
      else
        let rawEa := s.readReg64 rn + offset; let step := BitVec.ofNat 64 sz.bytes
        let ea1 := s.untagDataAddr rawEa; let ea2 := s.untagDataAddr (rawEa + step)
        if s.mem.canRead ea1 sz.bytes && s.mem.canRead ea2 sz.bytes then
          [.memRead ea1 sz.bytes, .memRead ea2 sz.bytes]
        else []) = _
    rw [hsp']; dsimp only; rw [hu1, hu2, hc1, hc2, AtomSep.MachineRegs.readReg64_ofState]; rfl
  | _ => cases heff

private theorem arm64_evalMemWriteEff?_sound {pc ea nextPc : BitVec 64} {inst : Instr}
    {rb rb' : AtomSep.MachineRegs} {newBs : List (BitVec 8)}
    {effs : List (AsmCore.Effect RegWidth)} {s s' : _root_.Arm64.State}
    (hrb : AtomSep.MachineRegs.ofState s = rb)
    (hva : AtomSep.UserVaMappedMem s.mem)
    (hsp : AtomSep.checkMemSPAligned inst rb = true)
    (heval : AtomSep.evalMemWrite? pc inst rb = some (ea, newBs, nextPc, rb'))
    (heff : AtomSep.Effects.evalMemWriteEff? inst rb = some effs)
    (hcan : s.mem.canWrite ea newBs.length = true) :
    instEffectsBase s s' inst = effs ∧
    AsmCore.memAccessBytes effs = newBs.length ∧
    AsmCore.syscallTrace effs = [] ∧
    AsmCore.ctTrace? effs = some effs ∧
    isDitCovered inst = true ∧
    inst ≠ .system false 0#16 := by
  subst hrb
  cases inst with
  | str sz rt addr =>
    dsimp only [AtomSep.evalMemWrite?] at heval; injection heval with hp; rcases hp with ⟨⟩
    dsimp only [AtomSep.Effects.evalMemWriteEff?] at heff; injection heff with he; subst he
    have hsp' : checkAddrSPAligned s addr = true := by rwa [← AtomSep.checkAddrSPAlignedPure_ofState]
    have hea : (evalAddrMode s addr).1 = (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).1 :=
      congrArg Prod.fst (AtomSep.evalAddrModePure_ofState s addr).symm
    have hlen : (AtomSep.encodeMemSizedPure sz ((AtomSep.MachineRegs.ofState s).readReg64 rt)).length = sz.bytes :=
      AtomSep.length_encodeMemSizedPure _ _
    rw [hlen] at hcan
    have hu := AtomSep.untagDataAddr_eq_of_canWriteMem s hva (arm64_memWidth_bytes_pos sz) hcan
    refine ⟨?_, by rw [hlen]; simp [AsmCore.memAccessBytes], rfl, rfl, rfl, by intro h; cases h⟩
    change (if !checkAddrSPAligned s addr then ([] : List (AsmCore.Effect RegWidth))
      else let ea' := s.untagDataAddr (evalAddrMode s addr).1;
        if s.mem.canWrite ea' sz.bytes then [.memWrite ea' sz.bytes] else []) = _
    rw [hsp']; dsimp only; rw [hea, hu, hcan]; rfl
  | stp w rt1 rt2 addr =>
    dsimp only [AtomSep.evalMemWrite?] at heval; injection heval with hp; rcases hp with ⟨⟩
    dsimp only [AtomSep.Effects.evalMemWriteEff?] at heff; injection heff with he; subst he
    have hsp' : checkAddrSPAligned s addr = true := by rwa [← AtomSep.checkAddrSPAlignedPure_ofState]
    have hea : (evalAddrMode s addr).1 = (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).1 :=
      congrArg Prod.fst (AtomSep.evalAddrModePure_ofState s addr).symm
    have hbase : instEffectsBase s s' (.stp w rt1 rt2 addr) =
        if !checkAddrSPAligned s addr then ([] : List (AsmCore.Effect RegWidth))
        else
          let rawEa := (evalAddrMode s addr).1; let sz := pairMemWidth w false
          let step := BitVec.ofNat 64 sz.bytes
          let ea1 := s.untagDataAddr rawEa; let ea2 := s.untagDataAddr (rawEa + step)
          if s.mem.canWrite ea1 sz.bytes && s.mem.canWrite ea2 sz.bytes then
            [.memWrite ea1 sz.bytes, .memWrite ea2 sz.bytes]
          else [] := rfl
    cases w <;>
    · rw [List.length_append, AtomSep.length_encodeMemSizedPure, AtomSep.length_encodeMemSizedPure] at hcan
      obtain ⟨hc1, hc2⟩ := arm64_canWrite_split hcan
      simp only [MemWidth.bytes] at hc1 hc2
      have hu1 := AtomSep.untagDataAddr_eq_of_canWriteMem s hva (by decide) hc1
      have hu2 := AtomSep.untagDataAddr_eq_of_canWriteMem s hva (by decide) hc2
      refine ⟨?_, by simp [AsmCore.memAccessBytes, AtomSep.length_encodeMemSizedPure, pairMemWidth, MemWidth.bytes],
        rfl, rfl, rfl, by intro h; cases h⟩
      rw [hbase, hsp']
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, pairMemWidth, MemWidth.bytes]
      rw [hea, hu1, hu2, hc1, hc2]; rfl
  | stnp sz rn rt rt2 offset =>
    dsimp only [AtomSep.evalMemWrite?] at heval; injection heval with hp; rcases hp with ⟨⟩
    dsimp only [AtomSep.Effects.evalMemWriteEff?] at heff; injection heff with he; subst he
    have hsp' : checkAddrSPAligned s (.Offset rn offset) = true := by
      have h1 : checkRegSPAligned s rn = true := by rwa [← AtomSep.checkRegSPAlignedPure_ofState]
      exact h1
    cases sz with
    | X64 =>
      rw [List.length_append, AtomSep.length_encodeMemSizedPure, AtomSep.length_encodeMemSizedPure] at hcan
      obtain ⟨hc1, hc2⟩ := arm64_canWrite_split hcan
      simp only [MemWidth.bytes, AtomSep.MachineRegs.readReg64_ofState] at hc1 hc2
      have hu1 := AtomSep.untagDataAddr_eq_of_canWriteMem s hva (by decide) hc1
      have hu2 := AtomSep.untagDataAddr_eq_of_canWriteMem s hva (by decide) hc2
      refine ⟨?_, by simp [AsmCore.memAccessBytes, AtomSep.length_encodeMemSizedPure, MemWidth.bytes],
        rfl, rfl, rfl, by intro h; cases h⟩
      change (if !checkAddrSPAligned s (.Offset rn offset) then ([] : List (AsmCore.Effect RegWidth))
        else
          let rawEa := (evalAddrMode s (.Offset rn offset)).1
          let ea1 := s.untagDataAddr rawEa; let ea2 := s.untagDataAddr (rawEa + 8#64)
          if s.mem.canWrite ea1 8 && s.mem.canWrite ea2 8 then
            [.memWrite ea1 8, .memWrite ea2 8] else []) = _
      rw [hsp']; dsimp only [evalAddrMode]; rw [hu1, hu2, hc1, hc2, AtomSep.MachineRegs.readReg64_ofState]; rfl
    | B8 | H16 | W32 =>
      rw [List.length_append, AtomSep.length_encodeMemSizedPure, AtomSep.length_encodeMemSizedPure] at hcan
      obtain ⟨hc1, hc2⟩ := arm64_canWrite_split hcan
      simp only [MemWidth.bytes, AtomSep.MachineRegs.readReg64_ofState] at hc1 hc2
      have hu1 := AtomSep.untagDataAddr_eq_of_canWriteMem s hva (by decide) hc1
      have hu2 := AtomSep.untagDataAddr_eq_of_canWriteMem s hva (by decide) hc2
      refine ⟨?_, by simp [AsmCore.memAccessBytes, AtomSep.length_encodeMemSizedPure, MemWidth.bytes],
        rfl, rfl, rfl, by intro h; cases h⟩
      change (if !checkAddrSPAligned s (.Offset rn offset) then ([] : List (AsmCore.Effect RegWidth))
        else
          let rawEa := (evalAddrMode s (.Offset rn offset)).1
          let ea1 := s.untagDataAddr rawEa; let ea2 := s.untagDataAddr (rawEa + 4#64)
          if s.mem.canWrite ea1 4 && s.mem.canWrite ea2 4 then
            [.memWrite ea1 4, .memWrite ea2 4] else []) = _
      rw [hsp']; dsimp only [evalAddrMode]; rw [hu1, hu2, hc1, hc2, AtomSep.MachineRegs.readReg64_ofState]; rfl
  | strSimd sz vt addr =>
    dsimp only [AtomSep.evalMemWrite?] at heval; injection heval with hp; rcases hp with ⟨⟩
    dsimp only [AtomSep.Effects.evalMemWriteEff?] at heff; injection heff with he; subst he
    have hsp' : checkAddrSPAligned s addr = true := by rwa [← AtomSep.checkAddrSPAlignedPure_ofState]
    have hea : (evalAddrMode s addr).1 = (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).1 :=
      congrArg Prod.fst (AtomSep.evalAddrModePure_ofState s addr).symm
    have hlen : (AtomSep.encodeSimdSizedPure sz ((AtomSep.MachineRegs.ofState s).readVReg128 vt)).length = sz.bytes :=
      AtomSep.length_encodeSimdSizedPure _ _
    rw [hlen] at hcan
    have hu := AtomSep.untagDataAddr_eq_of_canWriteMem s hva (arm64_simdMemSize_bytes_pos sz) hcan
    refine ⟨?_, by rw [hlen]; simp [AsmCore.memAccessBytes], rfl, rfl, rfl, by intro h; cases h⟩
    change (if !checkAddrSPAligned s addr then ([] : List (AsmCore.Effect RegWidth))
      else let ea' := s.untagDataAddr (evalAddrMode s addr).1;
        if s.mem.canWrite ea' sz.bytes then [.memWrite ea' sz.bytes] else []) = _
    rw [hsp']; dsimp only; rw [hea, hu, hcan]; rfl
  | stpSimd sz vt1 vt2 addr =>
    dsimp only [AtomSep.evalMemWrite?] at heval; injection heval with hp; rcases hp with ⟨⟩
    dsimp only [AtomSep.Effects.evalMemWriteEff?] at heff; injection heff with he; subst he
    have hsp' : checkAddrSPAligned s addr = true := by rwa [← AtomSep.checkAddrSPAlignedPure_ofState]
    have hea : (evalAddrMode s addr).1 = (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).1 :=
      congrArg Prod.fst (AtomSep.evalAddrModePure_ofState s addr).symm
    have hlen :
        (AtomSep.encodeSimdSizedPure sz ((AtomSep.MachineRegs.ofState s).readVReg128 vt1) ++
         AtomSep.encodeSimdSizedPure sz ((AtomSep.MachineRegs.ofState s).readVReg128 vt2)).length =
        sz.bytes + sz.bytes := by
      simp [AtomSep.length_encodeSimdSizedPure]
    rw [hlen] at hcan
    obtain ⟨hc1, hc2⟩ := arm64_canWrite_split hcan
    have hu1 := AtomSep.untagDataAddr_eq_of_canWriteMem s hva (arm64_simdMemSize_bytes_pos sz) hc1
    have hu2 := AtomSep.untagDataAddr_eq_of_canWriteMem s hva (arm64_simdMemSize_bytes_pos sz) hc2
    refine ⟨?_, by rw [hlen]; simp [AsmCore.memAccessBytes], rfl, rfl, rfl, by intro h; cases h⟩
    change (if !checkAddrSPAligned s addr then ([] : List (AsmCore.Effect RegWidth))
      else
        let rawEa := (evalAddrMode s addr).1; let step := BitVec.ofNat 64 sz.bytes
        let ea1 := s.untagDataAddr rawEa; let ea2 := s.untagDataAddr (rawEa + step)
        if s.mem.canWrite ea1 sz.bytes && s.mem.canWrite ea2 sz.bytes then
          [.memWrite ea1 sz.bytes, .memWrite ea2 sz.bytes]
        else []) = _
    rw [hsp']; dsimp only; rw [hea, hu1, hu2, hc1, hc2]; rfl
  | stnpSimd sz vt1 vt2 rn offset =>
    dsimp only [AtomSep.evalMemWrite?] at heval; injection heval with hp; rcases hp with ⟨⟩
    dsimp only [AtomSep.Effects.evalMemWriteEff?] at heff; injection heff with he; subst he
    have hsp' : checkRegSPAligned s rn = true := by rwa [← AtomSep.checkRegSPAlignedPure_ofState]
    have hlen :
        (AtomSep.encodeSimdSizedPure sz ((AtomSep.MachineRegs.ofState s).readVReg128 vt1) ++
         AtomSep.encodeSimdSizedPure sz ((AtomSep.MachineRegs.ofState s).readVReg128 vt2)).length =
        sz.bytes + sz.bytes := by
      simp [AtomSep.length_encodeSimdSizedPure]
    rw [hlen] at hcan
    obtain ⟨hc1, hc2⟩ := arm64_canWrite_split hcan
    simp only [AtomSep.MachineRegs.readReg64_ofState] at hc1 hc2
    have hu1 := AtomSep.untagDataAddr_eq_of_canWriteMem s hva (arm64_simdMemSize_bytes_pos sz) hc1
    have hu2 := AtomSep.untagDataAddr_eq_of_canWriteMem s hva (arm64_simdMemSize_bytes_pos sz) hc2
    refine ⟨?_, by rw [hlen]; simp [AsmCore.memAccessBytes], rfl, rfl, rfl, by intro h; cases h⟩
    change (if !checkRegSPAligned s rn then ([] : List (AsmCore.Effect RegWidth))
      else
        let rawEa := s.readReg64 rn + offset; let step := BitVec.ofNat 64 sz.bytes
        let ea1 := s.untagDataAddr rawEa; let ea2 := s.untagDataAddr (rawEa + step)
        if s.mem.canWrite ea1 sz.bytes && s.mem.canWrite ea2 sz.bytes then
          [.memWrite ea1 sz.bytes, .memWrite ea2 sz.bytes]
        else []) = _
    rw [hsp']; dsimp only; rw [hu1, hu2, hc1, hc2, AtomSep.MachineRegs.readReg64_ofState]; rfl
  | _ => cases heff

/-- Monitor-aware `.erased` + `.traced` single-step WP for `isCtPureNoEff` instructions preserving
    the local exclusive monitor (`mon → mon`). -/
theorem arm64_step_pure_wp_mon_opt
    (useTpidr : Bool) (lm : LeakModel) (mon : Option (BitVec 64 × Nat))
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc nextPc : BitVec 64} {insn : Instr} {s : _root_.Arm64.State}
    {rb' : AtomSep.MachineRegs} {tr : List (AsmCore.Effect RegWidth)}
    (heval : AtomSep.evalPureInstr? pc insn (AtomSep.MachineRegs.ofState s) = some (nextPc, rb'))
    (hpure : AtomSep.Effects.isCtPureNoEff insn = true)
    (hdit_pres : ∀ st : _root_.Arm64.State, (execInstPure insn st).dit = st.dit)
    (hNotClrex : mon.isSome = true → ∀ crm, insn ≠ .barrier crm 2#3)
    (hcpu : AtomSep.instrSupportedBy .baseline insn = true := by rfl) :
    (arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64DecodedAt pc insn ∗
      arm64StateOwnMonOpt useTpidr mon s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc
        (arm64StateOwnMonOpt useTpidr mon (arm64ApplyRegs rb' s) ∗
          (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ [.pc pc])) := by
  cases mon with
  | none => exact arm64_step_pure_wp_opt useTpidr lm heval hpure hdit_pres hcpu
  | some p =>
    rcases p with ⟨ea0, sz0⟩
    have hPres := arm64InsnPreservesExcl_of_evalPureInstr? heval (hNotClrex rfl)
    cases lm with
    | erased =>
      simp only [arm64ModeCtx, arm64DecodedAt, arm64StateOwnMonOpt,
        L0Machine.ditCtx, L0Machine.leakRes,
        arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr]
      ipm enter as [[hEff, hCt, hSysc, hMem], _, exists word, [pure hDecP, hCode], [hRegs, hTpidr], _]
      rcases hDecP with ⟨hAlign, hDecWord, _⟩
      have hzero := AtomSep.Effects.isZeroMemNoSvc_of_isCtPureNoEff hpure
      have hstep : AtomSep.Effects.ReachesEffAt onExit pc
          (AtomSep.codeAt pc (AsmCore.leBytes32 word) ∗
            (AtomSep.effectsIgnored ∗ AtomSep.ctTraceIgnored) ∗
            AtomSep.regsOwnExclAt (AtomSep.MachineRegs.ofState s) ea0 sz0)
          nextPc
          ((AtomSep.effectsIgnored ∗ AtomSep.ctTraceIgnored) ∗ AtomSep.regsOwnExclAt rb' ea0 sz0) := by
        refine AtomSep.ReachesEff.step_pure_instr_exclAt_eff_inv hAlign hDecWord
          (AtomSep.EffStep.mem_zero (Pdelta := fun d => AsmCore.syscallTrace d = [] ∧ AsmCore.memAccessBytes d = 0)
            (fun _ h => h.1) (fun _ h => h.2)) ?_ hPres
          (arm64_isDetPureInst_of_evalPureInstr? heval) (arm64_isMovprfxInst_of_evalPureInstr? heval)
          (fun u _ hpc hrb _ hfpcr => by
            rw [AtomSep.evalPureInstr?_sound hpc hfpcr (hrb ▸ heval)
              (AtomSep.instrSupportedBy_of_baseline hcpu u.cpu)]; rfl)
        intro u hrun hpc hrb _ _ hfpcr
        have hst := arm64_evalPure_to_state_eq hrun hpc hrb hfpcr heval (hdit_pres u)
          (AtomSep.instrSupportedBy_of_baseline hcpu u.cpu)
        have hsy0 := AtomSep.Effects.syscallTrace_instEffects_nil_of_isZeroMemNoSvc
          (s := u) (s' := execInstPure insn u) hzero
        exact ⟨hst.1, hst.2.1, hst.2.2.1,
          ⟨hsy0, by rw [AtomSep.Effects.memAccessBytes_cons, AtomSep.Effects.memAccessBytes_pc,
            Nat.zero_add, AtomSep.Effects.memAccessBytes_instEffects_zero_of_isZeroMemNoSvc hzero]⟩,
          hst.2.2.2⟩
      ipm goal apply by arm64_wpAtEffAt_of_reachesEffAt (R := arm64TpidrOwnOpt useTpidr s.tpidrEl0) hstep (by
        ipm enter as [[_, hRegs'], hTp]
        ipm frame!)
      ipm frame!
    | traced =>
      simp only [arm64ModeCtx, arm64DecodedAt, arm64StateOwnMonOpt, arm64LeakInv,
        L0Machine.ditCtx, L0Machine.leakRes, arm64L0MachineOpt,
        arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr]
      ipm enter as [hEff, hDit, exists word, [pure hDecP, hCode], [hRegs, hTpidr], [hCt, pure hTr]]
      rcases hDecP with ⟨hAlign, hDecWord, _⟩
      have hstep : AtomSep.Effects.ReachesEffAt onExit pc
          (AtomSep.codeAt pc (AsmCore.leBytes32 word) ∗
            (AtomSep.effectsIgnored ∗ AtomSep.ctTraceOwn tr ∗ AtomSep.ditOwn .discarded true) ∗
            AtomSep.regsOwnExclAt (AtomSep.MachineRegs.ofState s) ea0 sz0)
          nextPc
          ((AtomSep.effectsIgnored ∗ AtomSep.ctTraceOwn (tr ++ [.pc pc]) ∗ AtomSep.ditOwn .discarded true) ∗
            AtomSep.regsOwnExclAt rb' ea0 sz0) := by
        refine AtomSep.ReachesEff.step_pure_instr_exclAt_eff_inv hAlign hDecWord
          (AtomSep.EffStep.ct_zero (Pdelta := fun d => d = [.pc pc])
            (fun _ h => by subst h; rfl) (fun _ h => by subst h; rfl) (fun _ h => by subst h; rfl))
          ?_ hPres
          (arm64_isDetPureInst_of_evalPureInstr? heval) (arm64_isMovprfxInst_of_evalPureInstr? heval)
          (fun u _ hpc hrb _ hfpcr => by
            rw [AtomSep.evalPureInstr?_sound hpc hfpcr (hrb ▸ heval)
              (AtomSep.instrSupportedBy_of_baseline hcpu u.cpu)]; rfl)
        intro u hrun hpc hrb hdit _ hfpcr
        have hst := arm64_evalPure_to_state_eq hrun hpc hrb hfpcr heval (hdit_pres u)
          (AtomSep.instrSupportedBy_of_baseline hcpu u.cpu)
        have hie := AtomSep.Effects.instEffects_dit_eq_nil_of_isCtPureNoEff (s := u) (s' := execInstPure insn u) hdit hpure
        exact ⟨hst.1, hst.2.1, hst.2.2.1, by rw [hie], hst.2.2.2⟩
      ipm goal apply by arm64_wpAtEffAt_of_reachesEffAt (R := arm64TpidrOwnOpt useTpidr s.tpidrEl0) hstep (by
        ipm enter as [[[_, hCt', _], hRegs'], hTp]
        ipm frame!
        ipm goal pure
        exact ctTrace?_append hTr (ctTrace?_pc pc))
      ipm frame!

/-- Monitor-aware erased-mode single-step WP for any `isZeroMemNoSvc` pure instruction. -/
theorem arm64_step_pure_erased_wp_mon_opt
    (useTpidr : Bool) (mon : Option (BitVec 64 × Nat))
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc nextPc : BitVec 64} {insn : Instr} {s : _root_.Arm64.State}
    {rb' : AtomSep.MachineRegs} {tr : List (AsmCore.Effect RegWidth)}
    (heval : AtomSep.evalPureInstr? pc insn (AtomSep.MachineRegs.ofState s) = some (nextPc, rb'))
    (hzero : AtomSep.Effects.isZeroMemNoSvc insn = true)
    (hdit_pres : ∀ st : _root_.Arm64.State, (execInstPure insn st).dit = st.dit)
    (hNotClrex : mon.isSome = true → ∀ crm, insn ≠ .barrier crm 2#3)
    (hcpu : AtomSep.instrSupportedBy .baseline insn = true := by rfl) :
    (arm64ModeCtx .erased ∗ (arm64L0MachineOpt useTpidr).ditCtx .erased ∗ arm64DecodedAt pc insn ∗
      arm64StateOwnMonOpt useTpidr mon s ∗ (arm64L0MachineOpt useTpidr).leakRes .erased tr) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc
        (arm64StateOwnMonOpt useTpidr mon (arm64ApplyRegs rb' s) ∗
          (arm64L0MachineOpt useTpidr).leakRes .erased (tr ++ [.pc pc])) := by
  cases mon with
  | none => exact arm64_step_pure_erased_wp_opt useTpidr heval hzero hdit_pres hcpu
  | some p =>
    rcases p with ⟨ea0, sz0⟩
    have hPres := arm64InsnPreservesExcl_of_evalPureInstr? heval (hNotClrex rfl)
    simp only [arm64ModeCtx, arm64DecodedAt, arm64StateOwnMonOpt,
      L0Machine.ditCtx, L0Machine.leakRes,
      arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr]
    ipm enter as [[hEff, hCt, hSysc, hMem], _, exists word, [pure hDecP, hCode], [hRegs, hTpidr], _]
    rcases hDecP with ⟨hAlign, hDecWord, _⟩
    have hstep : AtomSep.Effects.ReachesEffAt onExit pc
        (AtomSep.codeAt pc (AsmCore.leBytes32 word) ∗
          (AtomSep.effectsIgnored ∗ AtomSep.ctTraceIgnored) ∗
          AtomSep.regsOwnExclAt (AtomSep.MachineRegs.ofState s) ea0 sz0)
        nextPc
        ((AtomSep.effectsIgnored ∗ AtomSep.ctTraceIgnored) ∗ AtomSep.regsOwnExclAt rb' ea0 sz0) := by
      refine AtomSep.ReachesEff.step_pure_instr_exclAt_eff_inv hAlign hDecWord
        (AtomSep.EffStep.mem_zero (Pdelta := fun d => AsmCore.syscallTrace d = [] ∧ AsmCore.memAccessBytes d = 0)
          (fun _ h => h.1) (fun _ h => h.2)) ?_ hPres
        (arm64_isDetPureInst_of_evalPureInstr? heval) (arm64_isMovprfxInst_of_evalPureInstr? heval)
        (fun u _ hpc hrb _ hfpcr => by
          rw [AtomSep.evalPureInstr?_sound hpc hfpcr (hrb ▸ heval)
            (AtomSep.instrSupportedBy_of_baseline hcpu u.cpu)]; rfl)
      intro u hrun hpc hrb _ _ hfpcr
      have hst := arm64_evalPure_to_state_eq hrun hpc hrb hfpcr heval (hdit_pres u)
        (AtomSep.instrSupportedBy_of_baseline hcpu u.cpu)
      have hsy0 := AtomSep.Effects.syscallTrace_instEffects_nil_of_isZeroMemNoSvc
        (s := u) (s' := execInstPure insn u) hzero
      exact ⟨hst.1, hst.2.1, hst.2.2.1,
        ⟨hsy0, by rw [AtomSep.Effects.memAccessBytes_cons, AtomSep.Effects.memAccessBytes_pc,
          Nat.zero_add, AtomSep.Effects.memAccessBytes_instEffects_zero_of_isZeroMemNoSvc hzero]⟩,
        hst.2.2.2⟩
    ipm goal apply by arm64_wpAtEffAt_of_reachesEffAt (R := arm64TpidrOwnOpt useTpidr s.tpidrEl0) hstep (by
      ipm enter as [[_, hRegs'], hTp]
      ipm frame!)
    ipm frame!

/-- Monitor-aware `.erased` + `.traced` single-step WP for any pure instruction gated on
    persistent `cpuProp (fun c => instrSupportedBy c insn = true)` (covers optional ISA
    extensions such as `FEAT_AES`, `FEAT_PMULL`, `FEAT_SHA*`, `FEAT_DotProd`, `FEAT_RDM`,
    `FEAT_FP16`, and `FEAT_CRC32`). -/
theorem arm64_step_pure_wp_mon_cpu_opt
    (useTpidr : Bool) (lm : LeakModel) (mon : Option (BitVec 64 × Nat))
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc nextPc : BitVec 64} {insn : Instr} {s : _root_.Arm64.State}
    {rb' : AtomSep.MachineRegs} {tr : List (AsmCore.Effect RegWidth)}
    (heval : AtomSep.evalPureInstr? pc insn (AtomSep.MachineRegs.ofState s) = some (nextPc, rb'))
    (hzero : AtomSep.Effects.isZeroMemNoSvc insn = true)
    (hdit_pres : ∀ st : _root_.Arm64.State, (execInstPure insn st).dit = st.dit)
    (hct_nil : lm = .traced → ∀ u : _root_.Arm64.State,
      u.dit = true → AtomSep.instrSupportedBy u.cpu insn = true →
      instEffects u (execInstPure insn u) insn = [])
    (hNotClrex : mon.isSome = true → ∀ crm, insn ≠ .barrier crm 2#3) :
    (arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64DecodedAt pc insn ∗
      AtomSep.cpuProp (fun c => AtomSep.instrSupportedBy c insn = true) ∗
      arm64StateOwnMonOpt useTpidr mon s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc
        (arm64StateOwnMonOpt useTpidr mon (arm64ApplyRegs rb' s) ∗
          (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ [.pc pc])) := by
  have hNotSvc : insn ≠ .system false 0#16 := fun h => by subst h; cases heval
  cases mon with
  | none =>
    cases lm with
    | erased =>
      simp only [arm64ModeCtx, arm64DecodedAt, arm64StateOwnMonOpt, arm64StateOwnOpt,
        L0Machine.ditCtx, L0Machine.leakRes, arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr]
      ipm enter as [[hEff, hCt, hSysc, hMem], _, exists word, [pure hDecP, hCode], hCpu, [hRegs, hTpidr], _]
      rcases hDecP with ⟨hAlign, hDecWord, _⟩
      have hstep := AtomSep.ReachesEff.step_pure_instr_eff_inv_cpu (onExit := onExit)
        (nextPc := nextPc) (rb := AtomSep.MachineRegs.ofState s) (rb' := rb')
        (Pcpu := fun c => AtomSep.instrSupportedBy c insn = true)
        hAlign hDecWord
        (AtomSep.EffStep.mem_zero (Pdelta := fun d => AsmCore.syscallTrace d = [] ∧ AsmCore.memAccessBytes d = 0)
          (fun _ h => h.1) (fun _ h => h.2))
        (by
          intro u hrun hpc hrb _ _ hfpcr hcpu_u
          have hst := arm64_evalPure_to_state_eq hrun hpc hrb hfpcr heval (hdit_pres u) hcpu_u
          have hsy0 := AtomSep.Effects.syscallTrace_instEffects_nil_of_isZeroMemNoSvc
            (s := u) (s' := execInstPure insn u) hzero
          exact ⟨hst.1, hst.2.1, hst.2.2.1,
            ⟨hsy0, by rw [AtomSep.Effects.memAccessBytes_cons, AtomSep.Effects.memAccessBytes_pc,
              Nat.zero_add, AtomSep.Effects.memAccessBytes_instEffects_zero_of_isZeroMemNoSvc hzero]⟩,
            hst.2.2.2⟩)
        (h_not_svc := hNotSvc)
        (h_not_dit := arm64_notDitWrite_of_evalPureInstr? heval)
        (hdet := arm64_isDetPureInst_of_evalPureInstr? heval)
        (hnm := arm64_isMovprfxInst_of_evalPureInstr? heval)
        (hnot_ldxr := arm64_isExclLoadInst_of_evalPureInstr? heval)
      ipm goal apply by arm64_wpAtEffAt_of_reachesEffAt (R := arm64TpidrOwnOpt useTpidr s.tpidrEl0) hstep (by
        ipm enter as [[_, hRegs'], hTp]
        ipm frame!)
      ipm frame!
    | traced =>
      simp only [arm64ModeCtx, arm64DecodedAt, arm64StateOwnMonOpt, arm64StateOwnOpt, arm64LeakInv,
        L0Machine.ditCtx, L0Machine.leakRes, arm64L0MachineOpt,
        arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr]
      ipm enter as [hEff, hDit, exists word, [pure hDecP, hCode], hCpu, [hRegs, hTpidr], [hCt, pure hTr]]
      rcases hDecP with ⟨hAlign, hDecWord, _⟩
      have hstep := AtomSep.ReachesEff.step_pure_instr_eff_inv_cpu (onExit := onExit)
        (nextPc := nextPc) (rb := AtomSep.MachineRegs.ofState s) (rb' := rb')
        (Pcpu := fun c => AtomSep.instrSupportedBy c insn = true)
        hAlign hDecWord
        (AtomSep.EffStep.ct_zero (ct0 := tr) (ctD := [.pc pc]) (dq := .discarded) (dit := true)
          (Pdelta := fun d => d = [.pc pc])
          (fun _ h => by subst h; rfl) (fun _ h => by subst h; rfl) (fun _ h => by subst h; rfl))
        (by
          intro u hrun hpc hrb hdit _ hfpcr hcpu_u
          have hst := arm64_evalPure_to_state_eq hrun hpc hrb hfpcr heval (hdit_pres u) hcpu_u
          have hie := hct_nil rfl u hdit hcpu_u
          exact ⟨hst.1, hst.2.1, hst.2.2.1, by rw [hie], hst.2.2.2⟩)
        (h_not_svc := hNotSvc)
        (h_not_dit := arm64_notDitWrite_of_evalPureInstr? heval)
        (hdet := arm64_isDetPureInst_of_evalPureInstr? heval)
        (hnm := arm64_isMovprfxInst_of_evalPureInstr? heval)
        (hnot_ldxr := arm64_isExclLoadInst_of_evalPureInstr? heval)
      ipm goal apply by arm64_wpAtEffAt_of_reachesEffAt (R := arm64TpidrOwnOpt useTpidr s.tpidrEl0) hstep (by
        ipm enter as [[[_, hCt', _], hRegs'], hTp]
        ipm frame!
        ipm goal pure
        exact ctTrace?_append hTr (ctTrace?_pc pc))
      ipm frame!
  | some p =>
    rcases p with ⟨ea0, sz0⟩
    have hPres := arm64InsnPreservesExcl_of_evalPureInstr? heval (hNotClrex rfl)
    cases lm with
    | erased =>
      simp only [arm64ModeCtx, arm64DecodedAt, arm64StateOwnMonOpt,
        L0Machine.ditCtx, L0Machine.leakRes, arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr]
      ipm enter as [[hEff, hCt, hSysc, hMem], _, exists word, [pure hDecP, hCode], hCpu, [hRegs, hTpidr], _]
      rcases hDecP with ⟨hAlign, hDecWord, _⟩
      have hstep := AtomSep.ReachesEff.step_pure_instr_exclAt_eff_inv_cpu (onExit := onExit)
        (nextPc := nextPc) (ea := ea0) (sz := sz0)
        (rb := AtomSep.MachineRegs.ofState s) (rb' := rb')
        (Pcpu := fun c => AtomSep.instrSupportedBy c insn = true)
        hAlign hDecWord
        (AtomSep.EffStep.mem_zero (Pdelta := fun d => AsmCore.syscallTrace d = [] ∧ AsmCore.memAccessBytes d = 0)
          (fun _ h => h.1) (fun _ h => h.2))
        (by
          intro u hrun hpc hrb _ _ hfpcr hcpu_u
          have hst := arm64_evalPure_to_state_eq hrun hpc hrb hfpcr heval (hdit_pres u) hcpu_u
          have hsy0 := AtomSep.Effects.syscallTrace_instEffects_nil_of_isZeroMemNoSvc
            (s := u) (s' := execInstPure insn u) hzero
          exact ⟨hst.1, hst.2.1, hst.2.2.1,
            ⟨hsy0, by rw [AtomSep.Effects.memAccessBytes_cons, AtomSep.Effects.memAccessBytes_pc,
              Nat.zero_add, AtomSep.Effects.memAccessBytes_instEffects_zero_of_isZeroMemNoSvc hzero]⟩,
            hst.2.2.2⟩)
        hPres
        (h_not_dit := arm64_notDitWrite_of_evalPureInstr? heval)
        (hdet := arm64_isDetPureInst_of_evalPureInstr? heval)
        (hnm := arm64_isMovprfxInst_of_evalPureInstr? heval)
        (hexclMon := fun u _ hpc hrb _ hfpcr hcpu_u => by
          rw [AtomSep.evalPureInstr?_sound hpc hfpcr (hrb ▸ heval) hcpu_u]; rfl)
      ipm goal apply by arm64_wpAtEffAt_of_reachesEffAt (R := arm64TpidrOwnOpt useTpidr s.tpidrEl0) hstep (by
        ipm enter as [[_, hRegs'], hTp]
        ipm frame!)
      ipm frame!
    | traced =>
      simp only [arm64ModeCtx, arm64DecodedAt, arm64StateOwnMonOpt, arm64LeakInv,
        L0Machine.ditCtx, L0Machine.leakRes, arm64L0MachineOpt,
        arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr]
      ipm enter as [hEff, hDit, exists word, [pure hDecP, hCode], hCpu, [hRegs, hTpidr], [hCt, pure hTr]]
      rcases hDecP with ⟨hAlign, hDecWord, _⟩
      have hstep := AtomSep.ReachesEff.step_pure_instr_exclAt_eff_inv_cpu (onExit := onExit)
        (nextPc := nextPc) (ea := ea0) (sz := sz0)
        (rb := AtomSep.MachineRegs.ofState s) (rb' := rb')
        (Pcpu := fun c => AtomSep.instrSupportedBy c insn = true)
        hAlign hDecWord
        (AtomSep.EffStep.ct_zero (ct0 := tr) (ctD := [.pc pc]) (dq := .discarded) (dit := true)
          (Pdelta := fun d => d = [.pc pc])
          (fun _ h => by subst h; rfl) (fun _ h => by subst h; rfl) (fun _ h => by subst h; rfl))
        (by
          intro u hrun hpc hrb hdit _ hfpcr hcpu_u
          have hst := arm64_evalPure_to_state_eq hrun hpc hrb hfpcr heval (hdit_pres u) hcpu_u
          have hie := hct_nil rfl u hdit hcpu_u
          exact ⟨hst.1, hst.2.1, hst.2.2.1, by rw [hie], hst.2.2.2⟩)
        hPres
        (h_not_dit := arm64_notDitWrite_of_evalPureInstr? heval)
        (hdet := arm64_isDetPureInst_of_evalPureInstr? heval)
        (hnm := arm64_isMovprfxInst_of_evalPureInstr? heval)
        (hexclMon := fun u _ hpc hrb _ hfpcr hcpu_u => by
          rw [AtomSep.evalPureInstr?_sound hpc hfpcr (hrb ▸ heval) hcpu_u]; rfl)
      ipm goal apply by arm64_wpAtEffAt_of_reachesEffAt (R := arm64TpidrOwnOpt useTpidr s.tpidrEl0) hstep (by
        ipm enter as [[[_, hCt', _], hRegs'], hTp]
        ipm frame!
        ipm goal pure
        exact ctTrace?_append hTr (ctTrace?_pc pc))
      ipm frame!

/-- Monitor-aware `.erased` + `.traced` single-step WP for `UDIV` / `SDIV`. -/
theorem arm64_step_div_wp_mon_opt
    (useTpidr : Bool) (lm : LeakModel) (mon : Option (BitVec 64 × Nat))
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc nextPc : BitVec 64} {w : RegWidth} {op : DataProc2Op} {rd rn rm : Reg}
    {s : _root_.Arm64.State} {rb' : AtomSep.MachineRegs}
    {tr : List (AsmCore.Effect RegWidth)}
    (hdiv : op = .UDIV ∨ op = .SDIV)
    (heval : AtomSep.evalPureInstr? pc (.dataProc2 w op rd rn rm) (AtomSep.MachineRegs.ofState s) =
      some (nextPc, rb')) :
    let ev := AsmCore.Effect.divOp w (op == .SDIV)
      ((AtomSep.MachineRegs.ofState s).readReg w rn)
      ((AtomSep.MachineRegs.ofState s).readReg w rm)
    (arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗
      arm64DecodedAt pc (.dataProc2 w op rd rn rm) ∗
      arm64StateOwnMonOpt useTpidr mon s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc
        (arm64StateOwnMonOpt useTpidr mon (arm64ApplyRegs rb' s) ∗
          (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ [.pc pc, ev])) := by
  intro ev
  cases mon with
  | none => exact arm64_step_div_wp_opt useTpidr lm hdiv heval
  | some p =>
    rcases p with ⟨ea0, sz0⟩
    cases lm with
    | erased =>
      exact arm64_step_pure_erased_wp_mon_opt useTpidr (some (ea0, sz0)) heval rfl
        (AtomSep.Effects.execInstPure_dit_of_isPureAluBranch rfl) (fun _ _ h => by cases h)
    | traced =>
      have hPres := arm64InsnPreservesExcl_of_evalPureInstr? heval (fun _ h => by cases h)
      simp only [arm64ModeCtx, arm64DecodedAt, arm64StateOwnMonOpt, arm64LeakInv,
        arm64L0MachineOpt_ditCtx_traced, arm64L0MachineOpt_leakRes_traced,
        arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr]
      ipm enter as [hEff, hDit, exists word, [pure hDecP, hCode], [hRegs, hTpidr], [hCt, pure hTr]]
      rcases hDecP with ⟨hAlign, hDecWord, _⟩
      have hstep : AtomSep.Effects.ReachesEffAt onExit pc
          (AtomSep.codeAt pc (AsmCore.leBytes32 word) ∗
            (AtomSep.effectsIgnored ∗ AtomSep.ctTraceOwn tr ∗ AtomSep.ditOwn .discarded true) ∗
            AtomSep.regsOwnExclAt (AtomSep.MachineRegs.ofState s) ea0 sz0)
          nextPc
          ((AtomSep.effectsIgnored ∗ AtomSep.ctTraceOwn (tr ++ [.pc pc, ev]) ∗ AtomSep.ditOwn .discarded true) ∗
            AtomSep.regsOwnExclAt rb' ea0 sz0) := by
        refine AtomSep.ReachesEff.step_pure_instr_exclAt_eff_inv hAlign hDecWord
          (AtomSep.EffStep.ct_zero (Pdelta := fun d => d = [.pc pc, ev])
            (fun _ h => by subst h; rfl) (fun _ h => by subst h; rfl) (fun _ h => by subst h; rfl))
          ?_ hPres
          (arm64_isDetPureInst_of_evalPureInstr? heval) (arm64_isMovprfxInst_of_evalPureInstr? heval)
          (fun u _ hpc hrb _ hfpcr => by rw [AtomSep.evalPureInstr?_sound hpc hfpcr (hrb ▸ heval)]; rfl)
        intro u hrun hpc hrb hdit _ hfpcr
        have hst := arm64_evalPure_to_state_eq hrun hpc hrb hfpcr heval
          (AtomSep.Effects.execInstPure_dit_of_isPureAluBranch (inst := .dataProc2 w op rd rn rm) rfl u) rfl
        have hread : ∀ r, u.readReg w r = (AtomSep.MachineRegs.ofState s).readReg w r := by
          intro r; rw [← hrb]; exact (AtomSep.MachineRegs.readReg_ofState u w r).symm
        have hie : instEffects u (execInstPure (.dataProc2 w op rd rn rm) u) (.dataProc2 w op rd rn rm) = [ev] := by
          rw [AtomSep.Effects.instEffects_dit_divOp hdit hdiv, hread rn, hread rm]
        exact ⟨hst.1, hst.2.1, hst.2.2.1, by rw [hie], hst.2.2.2⟩
      ipm goal apply by arm64_wpAtEffAt_of_reachesEffAt (R := arm64TpidrOwnOpt useTpidr s.tpidrEl0) hstep (by
        ipm enter as [[[_, hCt', _], hRegs'], hTp]
        ipm frame!
        ipm goal pure
        have hEv : AsmCore.ctTrace? [.pc pc, ev] = some [.pc pc, ev] := rfl
        exact ctTrace?_append hTr hEv)
      ipm frame!

/-- Monitor-aware `.erased` + `.traced` single-step WP for conditional branches (`B.<cond>`,
    `CBZ`/`CBNZ`, `TBZ`/`TBNZ`), preserving `mon`. -/
theorem arm64_step_condBr_wp_mon_opt
    (useTpidr : Bool) (lm : LeakModel) (mon : Option (BitVec 64 × Nat))
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc nextPc : BitVec 64} {insn : Instr} {s : _root_.Arm64.State}
    {rb' : AtomSep.MachineRegs} {taken : Bool}
    {tr : List (AsmCore.Effect RegWidth)}
    (heval : AtomSep.evalPureInstr? pc insn (AtomSep.MachineRegs.ofState s) = some (nextPc, rb'))
    (htaken : AtomSep.Effects.condBrTaken? insn (AtomSep.MachineRegs.ofState s) = some taken) :
    (arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64DecodedAt pc insn ∗
      arm64StateOwnMonOpt useTpidr mon s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc
        (arm64StateOwnMonOpt useTpidr mon (arm64ApplyRegs rb' s) ∗
          (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ [.pc pc, .branch taken])) := by
  cases mon with
  | none => exact arm64_step_condBr_wp_opt useTpidr lm heval htaken
  | some p =>
    rcases p with ⟨ea0, sz0⟩
    have hPres := arm64InsnPreservesExcl_of_condBrTaken? htaken
    cases lm with
    | erased =>
      exact arm64_step_pure_erased_wp_mon_opt useTpidr (some (ea0, sz0)) heval
        (AtomSep.Effects.isZeroMemNoSvc_of_condBrTaken? htaken)
        (AtomSep.Effects.execInstPure_dit_of_condBrTaken? htaken) (fun _ => hPres.2.2.2.2.1)
        (instrSupportedBy_of_condBrTaken? htaken)
    | traced =>
      simp only [arm64ModeCtx, arm64DecodedAt, arm64StateOwnMonOpt, arm64LeakInv,
        arm64L0MachineOpt_ditCtx_traced, arm64L0MachineOpt_leakRes_traced,
        arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr]
      ipm enter as [hEff, hDit, exists word, [pure hDecP, hCode], [hRegs, hTpidr], [hCt, pure hTr]]
      rcases hDecP with ⟨hAlign, hDecWord, _⟩
      have hstep : AtomSep.Effects.ReachesEffAt onExit pc
          (AtomSep.codeAt pc (AsmCore.leBytes32 word) ∗
            (AtomSep.effectsIgnored ∗ AtomSep.ctTraceOwn tr ∗ AtomSep.ditOwn .discarded true) ∗
            AtomSep.regsOwnExclAt (AtomSep.MachineRegs.ofState s) ea0 sz0)
          nextPc
          ((AtomSep.effectsIgnored ∗ AtomSep.ctTraceOwn (tr ++ [.pc pc, .branch taken]) ∗
              AtomSep.ditOwn .discarded true) ∗ AtomSep.regsOwnExclAt rb' ea0 sz0) := by
        refine AtomSep.ReachesEff.step_pure_instr_exclAt_eff_inv hAlign hDecWord
          (AtomSep.EffStep.ct_zero (Pdelta := fun d => d = [.pc pc, .branch taken])
            (fun _ h => by subst h; rfl) (fun _ h => by subst h; rfl) (fun _ h => by subst h; rfl))
          ?_ hPres
          (arm64_isDetPureInst_of_evalPureInstr? heval) (arm64_isMovprfxInst_of_evalPureInstr? heval)
          (fun u _ hpc hrb _ hfpcr => by
            rw [AtomSep.evalPureInstr?_sound hpc hfpcr (hrb ▸ heval)
              (AtomSep.instrSupportedBy_of_baseline (instrSupportedBy_of_condBrTaken? htaken) u.cpu)]; rfl)
        intro u hrun hpc hrb hdit _ hfpcr
        have hst := arm64_evalPure_to_state_eq hrun hpc hrb hfpcr heval
          (AtomSep.Effects.execInstPure_dit_of_condBrTaken? htaken u)
          (AtomSep.instrSupportedBy_of_baseline (instrSupportedBy_of_condBrTaken? htaken) u.cpu)
        have hie := AtomSep.Effects.instEffects_dit_of_condBrTaken? (s' := execInstPure insn u) hrb hdit htaken
        exact ⟨hst.1, hst.2.1, hst.2.2.1, by rw [hie], hst.2.2.2⟩
      have hEv : AsmCore.ctTrace? ([.pc pc, .branch taken] : List (AsmCore.Effect RegWidth)) =
          some [.pc pc, .branch taken] := rfl
      have hPost :
          (((AtomSep.effectsIgnored ∗ AtomSep.ctTraceOwn (tr ++ [.pc pc, .branch taken]) ∗
              AtomSep.ditOwn .discarded true) ∗ AtomSep.regsOwnExclAt rb' ea0 sz0) ∗
            arm64TpidrOwnOpt useTpidr s.tpidrEl0) ⊢
          ((AtomSep.regsOwnExclAt rb' ea0 sz0 ∗ arm64TpidrOwnOpt useTpidr s.tpidrEl0) ∗
            (AtomSep.ctTraceOwn (tr ++ [.pc pc, .branch taken]) ∗
              ⌜AsmCore.ctTrace? (tr ++ [.pc pc, .branch taken]) =
                some (tr ++ [.pc pc, .branch taken])⌝)) := by
        ipm enter as [[[_, hCt', _], hRegs'], hTp]
        ipm frame!
        ipm goal pure
        exact ctTrace?_append hTr hEv
      ipm goal apply by arm64_wpAtEffAt_of_reachesEffAt (R := arm64TpidrOwnOpt useTpidr s.tpidrEl0) hstep hPost
      ipm frame!

/-- Monitor-aware `.erased` + `.traced` single-step WP for `MRS Xt, TPIDR_EL0` (`0x5e82#15`). -/
theorem arm64_step_mrs_tpidr_wp_mon
    (lm : LeakModel) (mon : Option (BitVec 64 × Nat))
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc : BitVec 64} {rt : Reg} {s : _root_.Arm64.State}
    {tr : List (AsmCore.Effect RegWidth)} :
    let rb' := (AtomSep.MachineRegs.ofState s).writeReg64 rt s.tpidrEl0
    let dynEff := AsmCore.Effect.nonDit [s.tpidrEl0]
    (arm64ModeCtx lm ∗ arm64L0Machine.ditCtx lm ∗
      arm64DecodedAt pc (.sysReg true 0x5e82#15 rt) ∗
      arm64StateOwnMon mon s ∗ arm64L0Machine.leakRes lm tr) ⊢
      arm64L0Machine.wpAtEffAt onExit pc (pc + 4#64)
        (arm64StateOwnMon mon (arm64ApplyRegs rb' s) ∗
          arm64L0Machine.leakRes lm (tr ++ [.pc pc, dynEff])) := by
  intro rb' dynEff
  cases mon with
  | none => exact arm64_step_mrs_tpidr_wp lm
  | some p =>
    rcases p with ⟨ea0, sz0⟩
    cases lm with
    | erased =>
      simp only [arm64ModeCtx, arm64DecodedAt, arm64StateOwnMon,
        L0Machine.ditCtx, L0Machine.leakRes,
        arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr]
      ipm enter as [[hEff, hCt, hSysc, hMem], _, exists word, [pure hDecP, hCode], [hRegs, hTpidr], _]
      rcases hDecP with ⟨hAlign, hDecWord, _⟩
      have heff : AtomSep.EffStep (fun d => d = [.pc pc, dynEff]) (fun _ => True) id
          (AtomSep.effectsIgnored ∗ AtomSep.ctTraceIgnored ∗ AtomSep.emp ∗ AtomSep.emp ∗ AtomSep.emp)
          (AtomSep.effectsIgnored ∗ AtomSep.ctTraceIgnored ∗ AtomSep.emp ∗ AtomSep.emp ∗ AtomSep.emp) :=
        AtomSep.EffStep.ofChannels
          .ignored .ignored
          (.unchanged fun d hd => by rw [hd]; rfl)
          .any
          (.zero fun d hd => by rw [hd]; rfl)
      have hstep : AtomSep.Effects.ReachesEffAt onExit pc _ (pc + 4#64) _ :=
        AtomSep.ReachesEff.step_mrs_tpidr_exclAt_eff (onExit := onExit)
          (ea := ea0) (sz := sz0)
          (rb := AtomSep.MachineRegs.ofState s) (dqTp := .discarded) (tp := s.tpidrEl0)
          hAlign hDecWord heff (fun _ _ => rfl)
      ipm goal apply by arm64_wpAtEffAt_of_reachesEffAt (useTpidr := true) (R := AtomSep.emp) hstep (by
        ipm enter as [[_, [hRegs', hTp']], _]
        ipm frame!)
      ipm frame!
    | traced =>
      simp only [arm64ModeCtx, arm64DecodedAt, arm64StateOwnMon, arm64LeakInv,
        L0Machine.ditCtx, L0Machine.leakRes, arm64L0Machine,
        arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr]
      ipm enter as [hEff, hDit, exists word, [pure hDecP, hCode], [hRegs, hTpidr], [hCt, pure hTr]]
      rcases hDecP with ⟨hAlign, hDecWord, _⟩
      have heff : AtomSep.EffStep (fun d => d = [.pc pc, dynEff]) (fun b => b = true) id
          (AtomSep.effectsIgnored ∗ AtomSep.ctTraceOwn tr ∗ AtomSep.ditOwn .discarded true)
          (AtomSep.effectsIgnored ∗ AtomSep.ctTraceOwn (tr ++ [.pc pc, dynEff]) ∗ AtomSep.ditOwn .discarded true) :=
        AtomSep.EffStep.ct_zero
          (fun _ h => by subst h; rfl) (fun _ h => by subst h; rfl) (fun _ h => by subst h; rfl)
      have hstep : AtomSep.Effects.ReachesEffAt onExit pc _ (pc + 4#64) _ :=
        AtomSep.ReachesEff.step_mrs_tpidr_exclAt_eff (onExit := onExit)
          (ea := ea0) (sz := sz0)
          (rb := AtomSep.MachineRegs.ofState s) (dqTp := .discarded) (tp := s.tpidrEl0)
          hAlign hDecWord heff (fun _ _ => rfl)
      ipm goal apply by arm64_wpAtEffAt_of_reachesEffAt (useTpidr := true) (R := AtomSep.emp) hstep (by
        ipm enter as [[[_, hCt', _], [hRegs', hTp']], _]
        ipm frame!
        ipm goal pure
        have hEv : AsmCore.ctTrace? [.pc pc, dynEff] = some [.pc pc, dynEff] := rfl
        exact ctTrace?_append hTr hEv)
      ipm frame!

/-- Monitor-aware `.erased` + `.traced` single-step WP for any `FEAT_DIT`-covered scalar, pair,
    or SIMD memory load (`LDR*`, `LDP`). -/
theorem arm64_step_mem_read_wp_mon_opt
    (useTpidr : Bool) (lm : LeakModel) (mon : Option (BitVec 64 × Nat))
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc nextPc ea : BitVec 64} {insn : Instr} {s : _root_.Arm64.State}
    {rb' : AtomSep.MachineRegs} {dq : AtomSep.Dfrac} {width : Nat}
    {bs : List (BitVec 8)} {tr effs : List (AsmCore.Effect RegWidth)}
    (hsp : AtomSep.checkMemSPAligned insn (AtomSep.MachineRegs.ofState s) = true)
    (had : AtomSep.evalMemReadAddr? pc insn (AtomSep.MachineRegs.ofState s) = some (ea, width))
    (hlen : bs.length = width)
    (hfin : AtomSep.evalMemReadFinish? pc insn (AtomSep.MachineRegs.ofState s) bs = some (nextPc, rb'))
    (heff : AtomSep.Effects.evalMemReadEff? pc insn (AtomSep.MachineRegs.ofState s) = some effs)
    (hditCov : _root_.Arm64.isDitCovered insn = true)
    (hEffCt : AsmCore.ctTrace? effs = some effs) :
    (arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64DecodedAt pc insn ∗
      (match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits width) ∗
      arm64StateOwnMonOpt useTpidr mon s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗ AtomSep.ptsTo ea dq bs) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc
        (arm64StateOwnMonOpt useTpidr mon (arm64ApplyRegs rb' s) ∗
          (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ (.pc pc :: effs)) ∗
          AtomSep.ptsTo ea dq bs) := by
  cases mon with
  | none => exact arm64_step_mem_read_wp_opt useTpidr lm hsp had hlen hfin heff hditCov hEffCt
  | some p =>
    rcases p with ⟨ea0, sz0⟩
    have hPres := arm64InsnPreservesExcl_of_evalMemReadEff? heff
    cases lm with
    | erased =>
      simp only [arm64ModeCtx, arm64DecodedAt, arm64StateOwnMonOpt,
        arm64L0MachineOpt_ditCtx_erased, arm64L0MachineOpt_leakRes_erased,
        arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr]
      ipm enter as [[hEff, hCt, hSysc, hMem], _, exists word, [pure hDecP, hCode], _, [hRegs, hTpidr], _, hPts]
      rcases hDecP with ⟨hAlign, hDecWord, _⟩
      have hstep : AtomSep.Effects.ReachesEffAt onExit pc
          (AtomSep.codeAt pc (AsmCore.leBytes32 word) ∗
            (AtomSep.effectsIgnored ∗ AtomSep.ctTraceIgnored ∗ AtomSep.memCredits width) ∗
            (AtomSep.regsOwnExclAt (AtomSep.MachineRegs.ofState s) ea0 sz0 ∗ AtomSep.ptsTo ea dq bs))
          nextPc
          ((AtomSep.effectsIgnored ∗ AtomSep.ctTraceIgnored ∗ AtomSep.memSpent width) ∗
            (AtomSep.regsOwnExclAt rb' ea0 sz0 ∗ AtomSep.ptsTo ea dq bs)) := by
        refine AtomSep.ReachesEff.step_mem_read_exclAt_eff_va hAlign hDecWord
          (AtomSep.EffStep.mem_spend (Pdelta := fun d => AsmCore.syscallTrace d = [] ∧ AsmCore.memAccessBytes d = width)
            (fun _ h => h.1) (fun _ h => h.2)) ?_ hPres
          (arm64_isDetPureInst_of_evalMemReadEff? heff) (arm64_isMovprfxInst_of_evalMemReadEff? heff)
          (fun u _ hpc hrb hva _ hcan _ hread8 => by
            rw [AtomSep.evalMemRead_evalInst_eq hpc hrb hva hsp had hlen hfin hcan hread8
              (AtomSep.instrSupportedBy_of_baseline (instrSupportedBy_of_evalMemReadEff? heff) u.cpu)]
            cases insn with | ldxr _ _ _ _ => exact absurd rfl (hPres.1 _ _ _ _) | _ => rfl)
        intro u hrun hpc hrb _ hva _hfpcr hcan _ hread8
        have hst := AtomSep.evalMemRead_evalInst_eq hpc hrb hva hsp had hlen hfin hcan hread8
          (AtomSep.instrSupportedBy_of_baseline (instrSupportedBy_of_evalMemReadEff? heff) u.cpu)
        have hcan' : u.mem.canRead ea width = true := hlen ▸ hcan
        obtain ⟨hbase, hm, hsy, _, _⟩ := arm64_evalMemReadEff?_sound hpc hrb hva hsp had heff hcan'
        have hm_ie : AsmCore.memAccessBytes (instEffects u (execInstPure insn u) insn) = width := by
          unfold instEffects
          cases (u.dit && isDitCovered insn)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases nonDitDataVals u (execInstPure insn u) insn (instEffectsBase u (execInstPure insn u) insn) with
            | nil => rw [hbase, hm]
            | cons v vs => rw [AtomSep.Effects.memAccessBytes_append, hbase, hm]; simp [AsmCore.memAccessBytes]
          · simp only [↓reduceIte, hbase, hm]
        have hsy_ie : AsmCore.syscallTrace (instEffects u (execInstPure insn u) insn) = [] := by
          unfold instEffects
          cases (u.dit && isDitCovered insn)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases nonDitDataVals u (execInstPure insn u) insn (instEffectsBase u (execInstPure insn u) insn) with
            | nil => rw [hbase, hsy]
            | cons v vs => rw [AtomSep.Effects.syscallTrace_append, hbase, hsy]; rfl
          · simp only [↓reduceIte, hbase, hsy]
        dsimp only
        refine ⟨by rw [hst]; exact hrun, by rw [hst]; rfl,
          by rw [hst]; exact AtomSep.MachineRegs.ofState_applyToState _ _,
          ⟨hsy_ie, by rw [AtomSep.Effects.memAccessBytes_cons, AtomSep.Effects.memAccessBytes_pc, Nat.zero_add, hm_ie]⟩,
          by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl,
          by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl,
          by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl,
          by rw [hst]; rfl, by rw [hst]; rfl⟩
      ipm have hMC consuming hMem by AtomSep.memCreditsUnbounded_mint width
      ipm goal apply by arm64_wpAtEffAt_of_reachesEffAt (R := arm64TpidrOwnOpt useTpidr s.tpidrEl0) hstep (by
        ipm enter as [[_, [hRegs', hPts']], hTp]
        ipm frame!)
      ipm frame!
    | traced =>
      simp only [arm64ModeCtx, arm64DecodedAt, arm64StateOwnMonOpt, arm64LeakInv,
        arm64L0MachineOpt_ditCtx_traced, arm64L0MachineOpt_leakRes_traced,
        arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr]
      ipm enter as [hEff, hDit, exists word, [pure hDecP, hCode], hCred, [hRegs, hTpidr], [hCt, pure hTr], hPts]
      rcases hDecP with ⟨hAlign, hDecWord, _⟩
      have hstep : AtomSep.Effects.ReachesEffAt onExit pc
          (AtomSep.codeAt pc (AsmCore.leBytes32 word) ∗
            (AtomSep.effectsIgnored ∗ AtomSep.ctTraceOwn tr ∗ AtomSep.ditOwn .discarded true ∗ AtomSep.memCredits width) ∗
            (AtomSep.regsOwnExclAt (AtomSep.MachineRegs.ofState s) ea0 sz0 ∗ AtomSep.ptsTo ea dq bs))
          nextPc
          ((AtomSep.effectsIgnored ∗ AtomSep.ctTraceOwn (tr ++ (.pc pc :: effs)) ∗
              AtomSep.ditOwn .discarded true ∗ AtomSep.memSpent width) ∗
            (AtomSep.regsOwnExclAt rb' ea0 sz0 ∗ AtomSep.ptsTo ea dq bs)) := by
        refine AtomSep.ReachesEff.step_mem_read_exclAt_eff_va hAlign hDecWord
          (AtomSep.EffStep.ct_spend (Pdelta := fun d =>
              d = .pc pc :: effs ∧ AsmCore.ctTrace? effs = some effs ∧
              AsmCore.syscallTrace effs = [] ∧ AsmCore.memAccessBytes effs = width)
            (fun _ ⟨hd, hct, _, _⟩ => by rw [hd, AtomSep.Effects.ctTrace?_cons, hct]; rfl)
            (fun _ ⟨hd, _, hsy, _⟩ => by rw [hd]; exact hsy)
            (fun _ ⟨hd, _, _, hm⟩ => by rw [hd, AtomSep.Effects.memAccessBytes_cons, AtomSep.Effects.memAccessBytes_pc, Nat.zero_add, hm]))
          ?_ hPres
          (arm64_isDetPureInst_of_evalMemReadEff? heff) (arm64_isMovprfxInst_of_evalMemReadEff? heff)
          (fun u _ hpc hrb hva _ hcan _ hread8 => by
            rw [AtomSep.evalMemRead_evalInst_eq hpc hrb hva hsp had hlen hfin hcan hread8
              (AtomSep.instrSupportedBy_of_baseline (instrSupportedBy_of_evalMemReadEff? heff) u.cpu)]
            cases insn with | ldxr _ _ _ _ => exact absurd rfl (hPres.1 _ _ _ _) | _ => rfl)
        intro u hrun hpc hrb hdit hva _hfpcr hcan _ hread8
        have hst := AtomSep.evalMemRead_evalInst_eq hpc hrb hva hsp had hlen hfin hcan hread8
          (AtomSep.instrSupportedBy_of_baseline (instrSupportedBy_of_evalMemReadEff? heff) u.cpu)
        have hcan' : u.mem.canRead ea width = true := hlen ▸ hcan
        obtain ⟨hbase, hm, hsy, hct, _⟩ := arm64_evalMemReadEff?_sound hpc hrb hva hsp had heff hcan'
        have hie : instEffects u (execInstPure insn u) insn = effs := by
          unfold instEffects; rw [hbase, hdit, hditCov]; rfl
        dsimp only
        refine ⟨by rw [hst]; exact hrun, by rw [hst]; rfl,
          by rw [hst]; exact AtomSep.MachineRegs.ofState_applyToState _ _,
          ⟨by rw [hie], hct, hsy, hm⟩,
          by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl,
          by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl,
          by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl,
          by rw [hst]; rfl, by rw [hst]; rfl⟩
      ipm goal apply by arm64_wpAtEffAt_of_reachesEffAt (R := arm64TpidrOwnOpt useTpidr s.tpidrEl0) hstep (by
        ipm enter as [[[_, hCt', _, _], [hRegs', hPts']], hTp]
        ipm frame!
        ipm goal pure
        have hCons : AsmCore.ctTrace? (.pc pc :: effs) = some (.pc pc :: effs) := by
          rw [AtomSep.Effects.ctTrace?_cons, hEffCt]; rfl
        exact ctTrace?_append hTr hCons)
      ipm frame!

/-- Weaken `arm64StateOwnMonOpt useTpidr mon s` to `arm64StateOwnOpt useTpidr s` in the
    precondition of `wpAtEffAt` (used by memory writes and `CLREX` which clear the monitor). -/
theorem arm64StateOwnMonOpt_forget_wpAtEffAt (useTpidr : Bool)
    (mon : Option (BitVec 64 × Nat)) (s : _root_.Arm64.State)
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc nextPc : BitVec 64} {R Q : AtomSep.SepProp}
    (h : (arm64StateOwnOpt useTpidr s ∗ R) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc Q) :
    (arm64StateOwnMonOpt useTpidr mon s ∗ R) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc Q := by
  dsimp only [L0Machine.wpAtEffAt, L0Machine.wpAtEff, arm64L0MachineOpt, arm64V4Arch] at h ⊢
  refine AtomSep.sepImp_intro (AtomSep.Entails.trans (by sep_perm)
    (arm64StateOwnMonOpt_forget_execAtEff useTpidr mon s onExit pc _ ?_))
  exact AtomSep.Entails.trans (by sep_perm) (AtomSep.sepImp_elim h)

/-- Monitor-aware `.erased` + `.traced` single-step WP for any scalar, pair, or SIMD memory store
    (`STR*`, `STP`) over `wpWritable`, clearing any armed exclusive monitor (`mon → none`). -/
theorem arm64_step_mem_write_wp_mon_opt
    (useTpidr : Bool) (lm : LeakModel) (mon : Option (BitVec 64 × Nat))
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc nextPc ea : BitVec 64} {insn : Instr} {s : _root_.Arm64.State}
    {rb' : AtomSep.MachineRegs} {newBs : List (BitVec 8)}
    {tr effs : List (AsmCore.Effect RegWidth)}
    (hsp : AtomSep.checkMemSPAligned insn (AtomSep.MachineRegs.ofState s) = true)
    (heval : AtomSep.evalMemWrite? pc insn (AtomSep.MachineRegs.ofState s) =
      some (ea, newBs, nextPc, rb'))
    (heff : AtomSep.Effects.evalMemWriteEff? insn (AtomSep.MachineRegs.ofState s) = some effs)
    (hEffCt : AsmCore.ctTrace? effs = some effs) :
    (arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64DecodedAt pc insn ∗
      (match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits newBs.length) ∗
      arm64StateOwnMonOpt useTpidr mon s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
      wpWritable arm64V4Arch.logic ea newBs.length) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc
        (arm64StateOwnOpt useTpidr (arm64ApplyRegs rb' s) ∗
          (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ (.pc pc :: effs)) ∗
          AtomSep.ptsTo ea .full newBs) := by
  cases lm with
  | erased =>
    have hBase := arm64_step_mem_write_wp_opt useTpidr .erased (onExit := onExit) (tr := tr) hsp heval heff hEffCt
    exact AtomSep.Entails.trans (by sep_perm)
      (arm64StateOwnMonOpt_forget_wpAtEffAt useTpidr mon s (onExit := onExit)
        (pc := pc) (nextPc := nextPc) (AtomSep.Entails.trans (by sep_perm) hBase))
  | traced =>
    have hBase := arm64_step_mem_write_wp_opt useTpidr .traced (onExit := onExit) (tr := tr) hsp heval heff hEffCt
    exact AtomSep.Entails.trans (by sep_perm)
      (arm64StateOwnMonOpt_forget_wpAtEffAt useTpidr mon s (onExit := onExit)
        (pc := pc) (nextPc := nextPc) (AtomSep.Entails.trans (by sep_perm) hBase))

/-- Monitor-aware `.erased` + `.traced` single-step WP for `CLREX` (`Instr.barrier crm 2#3`),
    clearing the local exclusive monitor (`mon → none`). -/
theorem arm64_step_clrex_wp_mon_opt
    (useTpidr : Bool) (lm : LeakModel) (mon : Option (BitVec 64 × Nat))
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc : BitVec 64} {crm : BitVec 4} {s : _root_.Arm64.State}
    {tr : List (AsmCore.Effect RegWidth)} :
    (arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗
      arm64DecodedAt pc (.barrier crm 2#3) ∗
      arm64StateOwnMonOpt useTpidr mon s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc (pc + 4#64)
        (arm64StateOwnOpt useTpidr s ∗
          (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ [.pc pc])) := by
  cases lm with
  | erased =>
    simp only [arm64ModeCtx, arm64DecodedAt, arm64StateOwnMonOpt, arm64StateOwnOpt,
      arm64L0MachineOpt_ditCtx_erased, arm64L0MachineOpt_leakRes_erased]
    cases mon with
    | none =>
      ipm enter as [[hEff, hCt, hSysc, hMem], _, exists word, [pure hDecP, hCode], [hRegs, hTpidr], _]
      rcases hDecP with ⟨hAlign, hDecWord, _⟩
      have hstep : AtomSep.Effects.ReachesEffAt onExit pc
          (AtomSep.codeAt pc (AsmCore.leBytes32 word) ∗
            (AtomSep.effectsIgnored ∗ AtomSep.ctTraceIgnored) ∗
            AtomSep.regsOwn (AtomSep.MachineRegs.ofState s))
          (pc + 4#64)
          ((AtomSep.effectsIgnored ∗ AtomSep.ctTraceIgnored) ∗
            AtomSep.regsOwn (AtomSep.MachineRegs.ofState s)) :=
        AtomSep.ReachesEff.step_clrex_eff (onExit := onExit) (rb := AtomSep.MachineRegs.ofState s)
          hAlign hDecWord
          (AtomSep.EffStep.mem_zero (Pdelta := fun d => d = [.pc pc])
            (fun _ h => by subst h; rfl) (fun _ h => by subst h; rfl)) rfl
      have hPost :
          (((AtomSep.effectsIgnored ∗ AtomSep.ctTraceIgnored) ∗
              AtomSep.regsOwn (AtomSep.MachineRegs.ofState s)) ∗
            arm64TpidrOwnOpt useTpidr s.tpidrEl0) ⊢
          ((AtomSep.regsOwn (AtomSep.MachineRegs.ofState s) ∗ arm64TpidrOwnOpt useTpidr s.tpidrEl0) ∗
            AtomSep.emp) := by
        ipm enter as [[_, hRegs'], hTp]
        ipm frame!
      ipm goal apply by arm64_wpAtEffAt_of_reachesEffAt (R := arm64TpidrOwnOpt useTpidr s.tpidrEl0) hstep hPost
      ipm frame!
    | some p =>
      rcases p with ⟨ea0, sz0⟩
      ipm enter as [[hEff, hCt, hSysc, hMem], _, exists word, [pure hDecP, hCode], [hRegs, hTpidr], _]
      rcases hDecP with ⟨hAlign, hDecWord, _⟩
      have hstep : AtomSep.Effects.ReachesEffAt onExit pc
          (AtomSep.codeAt pc (AsmCore.leBytes32 word) ∗
            (AtomSep.effectsIgnored ∗ AtomSep.ctTraceIgnored) ∗
            AtomSep.regsOwnExclAt (AtomSep.MachineRegs.ofState s) ea0 sz0)
          (pc + 4#64)
          ((AtomSep.effectsIgnored ∗ AtomSep.ctTraceIgnored) ∗
            AtomSep.regsOwn (AtomSep.MachineRegs.ofState s)) :=
        AtomSep.ReachesEff.step_clrex_exclAt_eff (onExit := onExit) (rb := AtomSep.MachineRegs.ofState s)
          hAlign hDecWord
          (AtomSep.EffStep.mem_zero (Pdelta := fun d => d = [.pc pc])
            (fun _ h => by subst h; rfl) (fun _ h => by subst h; rfl)) rfl
      have hPost :
          (((AtomSep.effectsIgnored ∗ AtomSep.ctTraceIgnored) ∗
              AtomSep.regsOwn (AtomSep.MachineRegs.ofState s)) ∗
            arm64TpidrOwnOpt useTpidr s.tpidrEl0) ⊢
          ((AtomSep.regsOwn (AtomSep.MachineRegs.ofState s) ∗ arm64TpidrOwnOpt useTpidr s.tpidrEl0) ∗
            AtomSep.emp) := by
        ipm enter as [[_, hRegs'], hTp]
        ipm frame!
      ipm goal apply by arm64_wpAtEffAt_of_reachesEffAt (R := arm64TpidrOwnOpt useTpidr s.tpidrEl0) hstep hPost
      ipm frame!
  | traced =>
    simp only [arm64ModeCtx, arm64DecodedAt, arm64StateOwnMonOpt, arm64StateOwnOpt, arm64LeakInv,
      arm64L0MachineOpt_ditCtx_traced, arm64L0MachineOpt_leakRes_traced]
    cases mon with
    | none =>
      ipm enter as [hEff, hDit, exists word, [pure hDecP, hCode], [hRegs, hTpidr], [hCt, pure hTr]]
      rcases hDecP with ⟨hAlign, hDecWord, _⟩
      have hstep : AtomSep.Effects.ReachesEffAt onExit pc
          (AtomSep.codeAt pc (AsmCore.leBytes32 word) ∗
            (AtomSep.effectsIgnored ∗ AtomSep.ctTraceOwn tr ∗ AtomSep.ditOwn .discarded true) ∗
            AtomSep.regsOwn (AtomSep.MachineRegs.ofState s))
          (pc + 4#64)
          ((AtomSep.effectsIgnored ∗ AtomSep.ctTraceOwn (tr ++ [.pc pc]) ∗ AtomSep.ditOwn .discarded true) ∗
            AtomSep.regsOwn (AtomSep.MachineRegs.ofState s)) :=
        AtomSep.ReachesEff.step_clrex_eff (onExit := onExit) (rb := AtomSep.MachineRegs.ofState s)
          hAlign hDecWord
          (AtomSep.EffStep.ct_zero (dq := .discarded) (ct0 := tr) (Pdelta := fun d => d = [.pc pc])
            (fun _ h => by subst h; rfl) (fun _ h => by subst h; rfl) (fun _ h => by subst h; rfl)) rfl
      have hPost :
          (((AtomSep.effectsIgnored ∗ AtomSep.ctTraceOwn (tr ++ [.pc pc]) ∗ AtomSep.ditOwn .discarded true) ∗
              AtomSep.regsOwn (AtomSep.MachineRegs.ofState s)) ∗
            arm64TpidrOwnOpt useTpidr s.tpidrEl0) ⊢
          ((AtomSep.regsOwn (AtomSep.MachineRegs.ofState s) ∗ arm64TpidrOwnOpt useTpidr s.tpidrEl0) ∗
            (AtomSep.ctTraceOwn (tr ++ [.pc pc]) ∗
              ⌜AsmCore.ctTrace? (tr ++ [.pc pc]) = some (tr ++ [.pc pc])⌝)) := by
        ipm enter as [[[_, hCt', _], hRegs'], hTp]
        ipm frame!
        ipm goal pure
        exact ctTrace?_append hTr (ctTrace?_pc pc)
      ipm goal apply by arm64_wpAtEffAt_of_reachesEffAt (R := arm64TpidrOwnOpt useTpidr s.tpidrEl0) hstep hPost
      ipm frame!
    | some p =>
      rcases p with ⟨ea0, sz0⟩
      ipm enter as [hEff, hDit, exists word, [pure hDecP, hCode], [hRegs, hTpidr], [hCt, pure hTr]]
      rcases hDecP with ⟨hAlign, hDecWord, _⟩
      have hstep : AtomSep.Effects.ReachesEffAt onExit pc
          (AtomSep.codeAt pc (AsmCore.leBytes32 word) ∗
            (AtomSep.effectsIgnored ∗ AtomSep.ctTraceOwn tr ∗ AtomSep.ditOwn .discarded true) ∗
            AtomSep.regsOwnExclAt (AtomSep.MachineRegs.ofState s) ea0 sz0)
          (pc + 4#64)
          ((AtomSep.effectsIgnored ∗ AtomSep.ctTraceOwn (tr ++ [.pc pc]) ∗ AtomSep.ditOwn .discarded true) ∗
            AtomSep.regsOwn (AtomSep.MachineRegs.ofState s)) :=
        AtomSep.ReachesEff.step_clrex_exclAt_eff (onExit := onExit) (rb := AtomSep.MachineRegs.ofState s)
          hAlign hDecWord
          (AtomSep.EffStep.ct_zero (dq := .discarded) (ct0 := tr) (Pdelta := fun d => d = [.pc pc])
            (fun _ h => by subst h; rfl) (fun _ h => by subst h; rfl) (fun _ h => by subst h; rfl)) rfl
      have hPost :
          (((AtomSep.effectsIgnored ∗ AtomSep.ctTraceOwn (tr ++ [.pc pc]) ∗ AtomSep.ditOwn .discarded true) ∗
              AtomSep.regsOwn (AtomSep.MachineRegs.ofState s)) ∗
            arm64TpidrOwnOpt useTpidr s.tpidrEl0) ⊢
          ((AtomSep.regsOwn (AtomSep.MachineRegs.ofState s) ∗ arm64TpidrOwnOpt useTpidr s.tpidrEl0) ∗
            (AtomSep.ctTraceOwn (tr ++ [.pc pc]) ∗
              ⌜AsmCore.ctTrace? (tr ++ [.pc pc]) = some (tr ++ [.pc pc])⌝)) := by
        ipm enter as [[[_, hCt', _], hRegs'], hTp]
        ipm frame!
        ipm goal pure
        exact ctTrace?_append hTr (ctTrace?_pc pc)
      ipm goal apply by arm64_wpAtEffAt_of_reachesEffAt (R := arm64TpidrOwnOpt useTpidr s.tpidrEl0) hstep hPost
      ipm frame!

/-- Absorb a basic update (`|==>`) in the postcondition of `wpAtEffAt`. -/
theorem arm64_wpAtEffAt_bupd_post (useTpidr : Bool)
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc nextPc : BitVec 64} {Q : AtomSep.SepProp} :
    (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc (AtomSep.bupd Q) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc Q :=
  (arm64L0MachineOpt useTpidr).wpAtEffAt_bupd_post

/-- Unified `.erased` + `.traced` single-step WP for exiting whitelisted Linux syscalls (`SYS_exit`,
    `SYS_exit_group`) via `arm64V4Arch.wpSyscall`, threading `arm64L0Machine.leakRes lm tr` and
    valid for any `onExit` and any postcondition. -/
theorem arm64_step_svc_exiting_wp
    (lm : LeakModel) {cfg : Arm64CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc : BitVec 64} {nr : BitVec 64} {sc : SyscallId} {args : List Val}
    {s : _root_.Arm64.State} {tr : List (AsmCore.Effect RegWidth)}
    {k : Val → AtomSep.SepProp} {Q : BitVec 64 → AtomSep.SepProp}
    (hWl : arm64SyscallContract.whitelist nr = some sc)
    (hExit : sc.isExiting = true)
    (hTls : s.tpidrEl0 = cfg.tlsBase)
    (hMatch : arm64SyscallRegsMatch nr args (AtomSep.MachineRegs.ofState s)) :
    (arm64DecodedAt pc (.system false 0#16) ∗
      arm64StateOwn s ∗ arm64L0Machine.leakRes lm tr ∗
      arm64V4Arch.wpSyscall lm cfg onExit nr args k) ⊢
      arm64L0Machine.wpAtEff onExit pc Q := by
  have hLeakEq : arm64L0Machine.leakRes lm tr = arm64SyscallLeakRes lm tr := by
    cases lm <;> rfl
  dsimp only [arm64DecodedAt, arm64StateOwn]
  rw [hTls, hLeakEq]
  ipm enter as [exists word, [pure hDecP, hCode], [hRegs, hTpidr], hLeak, hSys]
  rcases hDecP with ⟨hAlign, _, hSvcWord⟩
  have hWordEq : word = AtomSep.svc0InstrWord := hSvcWord rfl
  subst hWordEq
  have hExec := arm64V4Arch_wpSyscall_elim_execAtEff (lm := lm) (cfg := cfg)
    (onExit := onExit) (k := k) (dq := .discarded) (tr := tr) hWl hExit hAlign hMatch
  ipm goal apply by arm64L0Machine.wpAtEff_of_exec
  ipm goal apply by hExec
  dsimp only [arm64SyscallSite]
  ipm frame!

/-- Unified `.erased` + `.traced` single-step WP for any whitelisted Linux syscall under an
    arbitrary process-exit predicate `onExit`, preserving `tpidrOwn`, threading
    `arm64L0Machine.leakRes lm tr` to `arm64L0Machine.leakRes lm tr'`, and binding the
    64-bit `x0` return value. -/
theorem arm64_step_svc_any_wp
    (lm : LeakModel) {cfg : Arm64CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc : BitVec 64} {nr : BitVec 64} {args : List Val}
    {s : _root_.Arm64.State} {tr : List (AsmCore.Effect RegWidth)}
    {k : Val → AtomSep.SepProp}
    (hTls : s.tpidrEl0 = cfg.tlsBase)
    (hMatch : arm64SyscallRegsMatch nr args (AtomSep.MachineRegs.ofState s)) :
    (arm64DecodedAt pc (.system false 0#16) ∗
      arm64StateOwn s ∗ arm64L0Machine.leakRes lm tr ∗
      arm64V4Arch.wpSyscall lm cfg onExit nr args k) ⊢
      arm64L0Machine.wpAtEffAt onExit pc (pc + 4#64)
        (∃ₛ r : BitVec 64, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
          arm64StateOwn (arm64ApplyRegs { AtomSep.MachineRegs.ofState s with x0 := r } s) ∗
          arm64L0Machine.leakRes lm tr' ∗
          k (.int .w64 r)) := by
  cases hWl : arm64SyscallContract.whitelist nr with
  | none =>
    have hDis := arm64V4Arch_wpSyscall_disallowed lm cfg onExit nr args k hWl
    ipm enter as [_, _, _, hSys]
    ipm have pure hFalse consuming hSys by hDis
    exact False.elim hFalse
  | some sc =>
    cases hExit : sc.isExiting with
    | true =>
      ipm enter as [hDec, hSt, hLeak, hSys]
      ipm goal apply by arm64_step_svc_exiting_wp lm (tr := tr) (k := k) hWl hExit hTls hMatch
      ipm frame!
    | false =>
      have hLeakEq : ∀ t : List (AsmCore.Effect RegWidth),
          arm64L0Machine.leakRes lm t = arm64SyscallLeakRes lm t := fun t => by
        cases lm <;> rfl
      dsimp only [arm64DecodedAt, arm64StateOwn]
      rw [hTls, hLeakEq tr]
      ipm enter as [exists word, [pure hDecP, hCode], [hRegs, hTpidr], hLeak, hSys]
      rcases hDecP with ⟨hAlign, _, hSvcWord⟩
      have hWordEq : word = AtomSep.svc0InstrWord := hSvcWord rfl
      subst hWordEq
      have hWp := arm64V4Arch_wpSyscall_elim_wpAtEff (lm := lm) (cfg := cfg)
        (onExit := onExit) (k := k) (dq := .discarded) (tr := tr) hWl hExit hAlign hMatch
      have hM :
          AtomSep.Effects.WpAtEff onExit pc (fun pc' =>
            ⌜pc' = pc + 4#64⌝ ∗ arm64DitInv lm ∗ AtomSep.tpidrOwn .discarded cfg.tlsBase ∗
            ∃ₛ r : BitVec 64, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
              arm64SyscallLeakRes lm tr' ∗
              AtomSep.regsOwn { AtomSep.MachineRegs.ofState s with x0 := r } ∗
              k (.int .w64 r)) ⊢
          arm64L0Machine.wpAtEffAt onExit pc (pc + 4#64)
            (∃ₛ r : BitVec 64, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
              arm64StateOwn (arm64ApplyRegs { AtomSep.MachineRegs.ofState s with x0 := r } s) ∗
              arm64L0Machine.leakRes lm tr' ∗ k (.int .w64 r)) := by
        dsimp only [L0Machine.wpAtEffAt, arm64StateOwn]
        change _ ⊢ AtomSep.Effects.WpAtEff onExit pc _
        exact AtomSep.Effects.wpAtEff_mono (onExit := onExit) (pc := pc) (fun pc' => by
          ipm enter as [pure hpc, _, hTp', exists r, exists tr', [hL', hRegs', hK]]
          ipm goal split
          · ipm goal pure; exact hpc
          · ipm goal exists r
            ipm goal exists tr'
            simp only [arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr, hTls, hLeakEq tr']
            ipm frame!)
      ipm goal apply by hM
      ipm goal apply by hWp
      dsimp only [arm64SyscallSite]
      ipm frame!

/-- Unified `.erased` + `.traced` single-step WP for any whitelisted Linux syscall under
    arbitrary `onExit`, preserving `tpidrOwn`, threading `arm64L0Machine.leakRes lm tr` to
    `arm64L0Machine.leakRes lm tr'`, and binding the 64-bit `x0` return value. -/
theorem arm64_step_svc_noExit_wp
    (lm : LeakModel) {cfg : Arm64CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc : BitVec 64} {nr : BitVec 64} {args : List Val}
    {s : _root_.Arm64.State} {tr : List (AsmCore.Effect RegWidth)}
    {k : Val → AtomSep.SepProp}
    (hTls : s.tpidrEl0 = cfg.tlsBase)
    (hMatch : arm64SyscallRegsMatch nr args (AtomSep.MachineRegs.ofState s)) :
    (arm64DecodedAt pc (.system false 0#16) ∗
      arm64StateOwn s ∗ arm64L0Machine.leakRes lm tr ∗
      arm64V4Arch.wpSyscall lm cfg onExit nr args k) ⊢
      arm64L0Machine.wpAtEffAt onExit pc (pc + 4#64)
        (∃ₛ r : BitVec 64, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
          arm64StateOwn (arm64ApplyRegs { AtomSep.MachineRegs.ofState s with x0 := r } s) ∗
          arm64L0Machine.leakRes lm tr' ∗
          k (.int .w64 r)) :=
  arm64_step_svc_any_wp lm hTls hMatch

/-- Unified `.erased` + `.traced` single-step WP for exiting whitelisted Linux syscalls (`SYS_exit`,
    `SYS_exit_group`) via `arm64V4ArchNoTpidr.wpSyscall` over `arm64StateOwnOpt false s`
    (zero `tpidrOwn` obligations). -/
theorem arm64_step_svc_exiting_noTpidr_wp
    (lm : LeakModel) {cfg : Arm64CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc : BitVec 64} {nr : BitVec 64} {sc : SyscallId} {args : List Val}
    {s : _root_.Arm64.State} {tr : List (AsmCore.Effect RegWidth)}
    {k : Val → AtomSep.SepProp} {Q : BitVec 64 → AtomSep.SepProp}
    (hWl : arm64SyscallContract.whitelist nr = some sc)
    (hExit : sc.isExiting = true)
    (hMatch : arm64SyscallRegsMatch nr args (AtomSep.MachineRegs.ofState s)) :
    (arm64DecodedAt pc (.system false 0#16) ∗
      arm64StateOwnOpt false s ∗ (arm64L0MachineOpt false).leakRes lm tr ∗
      arm64V4ArchNoTpidr.wpSyscall lm cfg onExit nr args k) ⊢
      (arm64L0MachineOpt false).wpAtEff onExit pc Q := by
  have hLeakEq : (arm64L0MachineOpt false).leakRes lm tr = arm64SyscallLeakRes lm tr := by
    cases lm <;> rfl
  dsimp only [arm64DecodedAt, arm64StateOwnOpt, arm64TpidrOwnOpt]
  simp only [Bool.false_eq_true, ↓reduceIte, AtomSep.sepConj_emp]
  rw [hLeakEq]
  ipm enter as [exists word, [pure hDecP, hCode], hRegs, hLeak, hSys]
  rcases hDecP with ⟨hAlign, _, hSvcWord⟩
  have hWordEq : word = AtomSep.svc0InstrWord := hSvcWord trivial
  subst hWordEq
  have hExec := arm64V4ArchNoTpidr_wpSyscall_elim_execAtEff (lm := lm) (cfg := cfg)
    (onExit := onExit) (k := k) (tr := tr) hWl hExit hAlign hMatch
  ipm goal apply by (arm64L0MachineOpt false).wpAtEff_of_exec
  ipm goal apply by hExec
  dsimp only [arm64SyscallSiteNoTpidr]
  ipm frame!

/-- Unified `.erased` + `.traced` single-step WP for any whitelisted Linux syscall via
    `arm64V4ArchNoTpidr.wpSyscall` over `arm64StateOwnOpt false s` (zero `tpidrOwn` obligations),
    threading `(arm64L0MachineOpt false).leakRes lm tr` to `leakRes lm tr'` and binding the 64-bit
    `x0` return value. -/
theorem arm64_step_svc_any_noTpidr_wp
    (lm : LeakModel) {cfg : Arm64CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc : BitVec 64} {nr : BitVec 64} {args : List Val}
    {s : _root_.Arm64.State} {tr : List (AsmCore.Effect RegWidth)}
    {k : Val → AtomSep.SepProp}
    (hMatch : arm64SyscallRegsMatch nr args (AtomSep.MachineRegs.ofState s)) :
    (arm64DecodedAt pc (.system false 0#16) ∗
      arm64StateOwnOpt false s ∗ (arm64L0MachineOpt false).leakRes lm tr ∗
      arm64V4ArchNoTpidr.wpSyscall lm cfg onExit nr args k) ⊢
      (arm64L0MachineOpt false).wpAtEffAt onExit pc (pc + 4#64)
        (∃ₛ r : BitVec 64, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
          arm64StateOwnOpt false (arm64ApplyRegs { AtomSep.MachineRegs.ofState s with x0 := r } s) ∗
          (arm64L0MachineOpt false).leakRes lm tr' ∗
          k (.int .w64 r)) := by
  cases hWl : arm64SyscallContract.whitelist nr with
  | none =>
    have hDis := arm64V4ArchNoTpidr_wpSyscall_disallowed lm cfg onExit nr args k hWl
    ipm enter as [_, _, _, hSys]
    ipm have pure hFalse consuming hSys by hDis
    exact False.elim hFalse
  | some sc =>
    cases hExit : sc.isExiting with
    | true =>
      ipm enter as [hDec, hSt, hLeak, hSys]
      ipm goal apply by arm64_step_svc_exiting_noTpidr_wp lm (cfg := cfg) (tr := tr) (k := k) hWl hExit hMatch
      ipm frame!
    | false =>
      have hLeakEq : ∀ t : List (AsmCore.Effect RegWidth),
          (arm64L0MachineOpt false).leakRes lm t = arm64SyscallLeakRes lm t := fun t => by
        cases lm <;> rfl
      dsimp only [arm64DecodedAt, arm64StateOwnOpt, arm64TpidrOwnOpt]
      simp only [Bool.false_eq_true, ↓reduceIte, AtomSep.sepConj_emp]
      rw [hLeakEq tr]
      ipm enter as [exists word, [pure hDecP, hCode], hRegs, hLeak, hSys]
      rcases hDecP with ⟨hAlign, _, hSvcWord⟩
      have hWordEq : word = AtomSep.svc0InstrWord := hSvcWord trivial
      subst hWordEq
      have hWp := arm64V4ArchNoTpidr_wpSyscall_elim_wpAtEff (lm := lm) (cfg := cfg)
        (onExit := onExit) (k := k) (tr := tr) hWl hExit hAlign hMatch
      have hM :
          AtomSep.Effects.WpAtEff onExit pc (fun pc' =>
            ⌜pc' = pc + 4#64⌝ ∗ arm64DitInv lm ∗
            ∃ₛ r : BitVec 64, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
              arm64SyscallLeakRes lm tr' ∗
              AtomSep.regsOwn { AtomSep.MachineRegs.ofState s with x0 := r } ∗
              k (.int .w64 r)) ⊢
          (arm64L0MachineOpt false).wpAtEffAt onExit pc (pc + 4#64)
            (∃ₛ r : BitVec 64, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
              AtomSep.regsOwn (AtomSep.MachineRegs.ofState
                (arm64ApplyRegs { AtomSep.MachineRegs.ofState s with x0 := r } s)) ∗
              (arm64L0MachineOpt false).leakRes lm tr' ∗ k (.int .w64 r)) := by
        dsimp only [L0Machine.wpAtEffAt]
        change _ ⊢ AtomSep.Effects.WpAtEff onExit pc _
        exact AtomSep.Effects.wpAtEff_mono (onExit := onExit) (pc := pc) (fun pc' => by
          ipm enter as [pure hpc, _, exists r, exists tr', [hL', hRegs', hK]]
          ipm goal split
          · ipm goal pure; exact hpc
          · ipm goal exists r
            ipm goal exists tr'
            simp only [arm64ApplyRegs_ofState, hLeakEq tr']
            ipm frame!)
      ipm goal apply by hM
      ipm goal apply by hWp
      dsimp only [arm64SyscallSiteNoTpidr]
      ipm frame!

/-! ## 5. `arm64IslandMachineBridge` & Concrete Zero-Assumption Island Soundness -/

theorem arm64Island_classify_outTys (insn : Instr) (r : RawId)
    (inLocs outLocs : List Arm64Loc) (eff : RawEffect) (timing : RawTiming) (retTys : List Ty)
    (hCls : arm64IslandSpec.classify insn = some (r, inLocs, outLocs))
    (hTbl : arm64IslandSpec.table r = some (eff, timing, retTys)) :
    outLocs.map Arm64Loc.ty = retTys := by
  rw [arm64IslandSpec_classify] at hCls
  rw [arm64IslandSpec_table] at hTbl
  exact arm64RawClassify_outTys insn r inLocs outLocs eff timing retTys hCls hTbl

theorem arm64Island_rawRel_tys (cfg : Arm64CallCfg) (r : RawId) (ins outs : List Val)
    (eff : RawEffect) (timing : RawTiming) (retTys : List Ty)
    (hTbl : arm64IslandSpec.table r = some (eff, timing, retTys))
    (hRel : arm64IslandSpec.rawRel cfg r ins outs) :
    outs.map Val.ty = retTys := by
  rw [arm64IslandSpec_table] at hTbl
  rw [arm64IslandSpec_rawRel] at hRel
  exact arm64RawRel_tys cfg r ins outs eff timing retTys hTbl hRel

theorem arm64Island_eligible_preserves_sp (s : _root_.Arm64.State)
    (outLocs : List Arm64Loc) (outs : List Val)
    (hElig : arm64IslandSpec.eligibleLocs outLocs = true) :
    (arm64L0Machine.writeLocs s (outLocs.zip outs)).sp = s.sp := by
  simp only [arm64IslandSpec_eligibleLocs, Arm64Loc.eligibleIslandLocs, List.all_eq_true] at hElig
  induction outLocs generalizing s outs with
  | nil => rfl
  | cons l rest ih =>
    cases outs with
    | nil => rfl
    | cons v vs =>
      simp only [List.zip_cons_cons, L0Machine.writeLocs]
      have hl : Arm64Loc.isEligibleIslandLoc l = true := hElig l (List.mem_cons_self ..)
      have hsp : (Arm64Loc.writeLoc s l v).sp = s.sp := by
        cases l <;> simp [Arm64Loc.isEligibleIslandLoc, Arm64Loc.writeLoc,
          _root_.Arm64.CpuState.writeVReg128] at hl ⊢
      have hih := ih (Arm64Loc.writeLoc s l v) vs (fun x hx => hElig x (List.mem_cons_of_mem l hx))
      rw [← hsp]
      exact hih

theorem arm64Island_eligible_preserves_tls (s : _root_.Arm64.State)
    (outLocs : List Arm64Loc) (outs : List Val) :
    (arm64L0Machine.writeLocs s (outLocs.zip outs)).tpidrEl0 = s.tpidrEl0 :=
  Arm64Loc.writeLocs_preserves_tpidrEl0 s (outLocs.zip outs)

/-- Parameterized `IslandMachineBridge` for `arm64L0MachineOpt useTpidr` and `arm64IslandSpec`. -/
@[expose] def arm64IslandMachineBridgeOpt (useTpidr : Bool)
    (step_wp :
      ∀ (lm : LeakModel) (ctx : AtomSep.SepProp) (cfg : Arm64CallCfg)
        (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
        (pc nextPc : BitVec 64) (insn : Instr) (r : RawId) (inLocs outLocs : List Arm64Loc)
        (eff : RawEffect) (timing : RawTiming) (retTys : List Ty)
        (s : _root_.Arm64.State) (tr : List (AsmCore.Effect RegWidth)),
        arm64IslandSpec.classify insn = some (r, inLocs, outLocs) →
        arm64IslandSpec.table r = some (eff, timing, retTys) →
        (lm = .traced → timing ≠ .varTime) →
        (l1Ctx (arm64L0MachineOpt useTpidr) lm ctx ∗
          (arm64L0MachineOpt useTpidr).stateOwn s ∗ ctTraceMode (arm64L0MachineOpt useTpidr) lm tr) ⊢
        (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc
          (∃ₛ s' : _root_.Arm64.State, ∃ₛ effs : List (AsmCore.Effect RegWidth),
            ⌜arm64IslandSpec.step cfg insn s s' effs ∧
              (timing = .ditSafe → effs = [.pc pc]) ∧
              (timing = .leakInputs →
                effs = .pc pc :: (arm64L0MachineOpt useTpidr).translateLeak
                  (.rawInputs r (inLocs.map ((arm64L0MachineOpt useTpidr).readLoc s))))⌝ ∗
            (arm64L0MachineOpt useTpidr).stateOwn s' ∗
              ctTraceMode (arm64L0MachineOpt useTpidr) lm (tr ++ effs))) :
    IslandMachineBridge (arm64L0MachineOpt useTpidr) arm64IslandSpec where
  rawTable_eq := by rw [arm64V4Arch_rawTable, arm64IslandSpec_table]
  rawRel_eq := by rw [arm64V4Arch_rawRel, arm64IslandSpec_rawRel]
  readLoc_eq := arm64IslandSpec_readLoc
  writeLocs_eq := by
    rw [arm64IslandSpec_writeLocs]
    funext s
    funext updates
    induction updates generalizing s with
    | nil => rfl
    | cons p rest ih => exact ih _
  classify_outTys := arm64Island_classify_outTys
  rawRel_tys := arm64Island_rawRel_tys
  eligible_preserves_sp := arm64Island_eligible_preserves_sp
  eligible_preserves_tls := fun s outLocs outs _ => arm64Island_eligible_preserves_tls s outLocs outs
  stepCond := fun _ _ _ _ _ _ _ => True
  step_wp := fun lm ctx cfg onExit pc nextPc insn r inLocs outLocs eff timing retTys s tr
      hCls hTbl hNotVar _ =>
    step_wp lm ctx cfg onExit pc nextPc insn r inLocs outLocs eff timing retTys s tr
      hCls hTbl hNotVar

/-- Instantiate `ProofLib.V4.L1.IslandMachineBridge` for `arm64L0Machine` and `arm64IslandSpec`,
    discharging all 8 structural, typing, and SP/TLS-preservation obligations once and for all. -/
@[expose] def arm64IslandMachineBridge := arm64IslandMachineBridgeOpt true

private theorem arm64_step_pure_ctTrace_wp
    (useTpidr : Bool) (lm : LeakModel)
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc nextPc : BitVec 64} {insn : Instr} {s : _root_.Arm64.State}
    {rb' : AtomSep.MachineRegs} {tr : List (AsmCore.Effect RegWidth)}
    (heval : AtomSep.evalPureInstr? pc insn (AtomSep.MachineRegs.ofState s) = some (nextPc, rb'))
    (hzero : AtomSep.Effects.isZeroMemNoSvc insn = true)
    (hdit_pres : ∀ st : _root_.Arm64.State, (execInstPure insn st).dit = st.dit)
    (hct_nil : lm = .traced → ∀ u : _root_.Arm64.State,
      u.dit = true → AtomSep.instrSupportedBy u.cpu insn = true →
      instEffects u (execInstPure insn u) insn = [])
    (hcpu : AtomSep.instrSupportedBy .baseline insn = true) :
    (arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64DecodedAt pc insn ∗
      arm64StateOwnOpt useTpidr s ∗ ctTraceMode (arm64L0MachineOpt useTpidr) lm tr) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc
        (arm64StateOwnOpt useTpidr (arm64ApplyRegs rb' s) ∗
          ctTraceMode (arm64L0MachineOpt useTpidr) lm (tr ++ [.pc pc])) := by
  have hNotSvc : insn ≠ .system false 0#16 := fun h => by subst h; cases heval
  cases lm with
  | erased =>
    exact arm64_step_pure_erased_wp_opt useTpidr (onExit := onExit) (tr := tr) heval hzero hdit_pres hcpu
  | traced =>
    change (AtomSep.effectsIgnored ∗ AtomSep.ditOwn .discarded true ∗ arm64DecodedAt pc insn ∗
      arm64StateOwnOpt useTpidr s ∗ AtomSep.ctTraceOwn tr) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc
        (arm64StateOwnOpt useTpidr (arm64ApplyRegs rb' s) ∗ AtomSep.ctTraceOwn (tr ++ [.pc pc]))
    simp only [arm64DecodedAt, arm64StateOwnOpt,
      arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr]
    ipm enter as [hEff, hDit, exists word, [pure hDecP, hCode], [hRegs, hTpidr], hCt]
    rcases hDecP with ⟨hAlign, hDecWord, _⟩
    have hstep := AtomSep.ReachesEff.step_pure_instr_eff_inv (onExit := onExit)
      (nextPc := nextPc) (rb := AtomSep.MachineRegs.ofState s) (rb' := rb')
      hAlign hDecWord
      (AtomSep.EffStep.ct_zero (ct0 := tr) (ctD := [.pc pc]) (dq := .discarded) (dit := true)
        (Pdelta := fun d => d = [.pc pc])
        (fun _ h => by subst h; rfl) (fun _ h => by subst h; rfl) (fun _ h => by subst h; rfl))
      (by
        intro u hrun hpc hrb hdit _ hfpcr
        have hcpu_u := AtomSep.instrSupportedBy_of_baseline hcpu u.cpu
        have hst := arm64_evalPure_to_state_eq hrun hpc hrb hfpcr heval (hdit_pres u) hcpu_u
        have hie := hct_nil rfl u hdit hcpu_u
        exact ⟨hst.1, hst.2.1, hst.2.2.1, by rw [hie], hst.2.2.2⟩)
      (h_not_svc := hNotSvc)
      (hdet := arm64_isDetPureInst_of_evalPureInstr? heval)
      (hnm := arm64_isMovprfxInst_of_evalPureInstr? heval)
    ipm goal apply by arm64_wpAtEffAt_of_reachesEffAt (R := arm64TpidrOwnOpt useTpidr s.tpidrEl0) hstep (by
      ipm enter as [[[_, hCt', _], hRegs'], hTp]
      ipm frame!)
    ipm frame!

private theorem arm64_step_pure_ctTrace_wp_cpu
    (useTpidr : Bool) (lm : LeakModel)
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc nextPc : BitVec 64} {insn : Instr} {s : _root_.Arm64.State}
    {rb' : AtomSep.MachineRegs} {tr : List (AsmCore.Effect RegWidth)}
    (heval : AtomSep.evalPureInstr? pc insn (AtomSep.MachineRegs.ofState s) = some (nextPc, rb'))
    (hzero : AtomSep.Effects.isZeroMemNoSvc insn = true)
    (hdit_pres : ∀ st : _root_.Arm64.State, (execInstPure insn st).dit = st.dit)
    (hct_nil : lm = .traced → ∀ u : _root_.Arm64.State,
      u.dit = true → AtomSep.instrSupportedBy u.cpu insn = true →
      instEffects u (execInstPure insn u) insn = []) :
    (arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64DecodedAt pc insn ∗
      AtomSep.cpuProp (fun c => AtomSep.instrSupportedBy c insn = true) ∗
      arm64StateOwnOpt useTpidr s ∗ ctTraceMode (arm64L0MachineOpt useTpidr) lm tr) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc
        (arm64StateOwnOpt useTpidr (arm64ApplyRegs rb' s) ∗
          ctTraceMode (arm64L0MachineOpt useTpidr) lm (tr ++ [.pc pc])) := by
  have hNotSvc : insn ≠ .system false 0#16 := fun h => by subst h; cases heval
  cases lm with
  | erased =>
    exact arm64_step_pure_wp_mon_cpu_opt useTpidr .erased none (onExit := onExit) (tr := tr)
      heval hzero hdit_pres (fun h => by cases h) (fun h => by cases h)
  | traced =>
    change (AtomSep.effectsIgnored ∗ AtomSep.ditOwn .discarded true ∗ arm64DecodedAt pc insn ∗
      AtomSep.cpuProp (fun c => AtomSep.instrSupportedBy c insn = true) ∗
      arm64StateOwnOpt useTpidr s ∗ AtomSep.ctTraceOwn tr) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc
        (arm64StateOwnOpt useTpidr (arm64ApplyRegs rb' s) ∗ AtomSep.ctTraceOwn (tr ++ [.pc pc]))
    simp only [arm64DecodedAt, arm64StateOwnOpt,
      arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr]
    ipm enter as [hEff, hDit, exists word, [pure hDecP, hCode], hCpu, [hRegs, hTpidr], hCt]
    rcases hDecP with ⟨hAlign, hDecWord, _⟩
    have hstep := AtomSep.ReachesEff.step_pure_instr_eff_inv_cpu (onExit := onExit)
      (nextPc := nextPc) (rb := AtomSep.MachineRegs.ofState s) (rb' := rb')
      (Pcpu := fun c => AtomSep.instrSupportedBy c insn = true)
      hAlign hDecWord
      (AtomSep.EffStep.ct_zero (ct0 := tr) (ctD := [.pc pc]) (dq := .discarded) (dit := true)
        (Pdelta := fun d => d = [.pc pc])
        (fun _ h => by subst h; rfl) (fun _ h => by subst h; rfl) (fun _ h => by subst h; rfl))
      (by
        intro u hrun hpc hrb hdit _ hfpcr hcpu_u
        have hst := arm64_evalPure_to_state_eq hrun hpc hrb hfpcr heval (hdit_pres u) hcpu_u
        have hie := hct_nil rfl u hdit hcpu_u
        exact ⟨hst.1, hst.2.1, hst.2.2.1, by rw [hie], hst.2.2.2⟩)
      (h_not_svc := hNotSvc)
      (h_not_dit := arm64_notDitWrite_of_evalPureInstr? heval)
      (hdet := arm64_isDetPureInst_of_evalPureInstr? heval)
      (hnm := arm64_isMovprfxInst_of_evalPureInstr? heval)
      (hnot_ldxr := arm64_isExclLoadInst_of_evalPureInstr? heval)
    ipm goal apply by arm64_wpAtEffAt_of_reachesEffAt (R := arm64TpidrOwnOpt useTpidr s.tpidrEl0) hstep (by
      ipm enter as [[[_, hCt', _], hRegs'], hTp]
      ipm frame!)
    ipm frame!

private theorem arm64DitSafe_evalPure_props {pc : BitVec 64} {insn : Instr}
    {r : RawId} {inLocs outLocs : List Arm64Loc} (rb : AtomSep.MachineRegs)
    (hCls : arm64RawClassify insn = some (r, inLocs, outLocs))
    (hDit : rawTiming? arm64RawTable r = some .ditSafe)
    (hFpsr : arm64RawPreservesFpsr r = true) :
    (∃ rb', AtomSep.evalPureInstr? pc insn rb = some (pc + 4#64, rb')) ∧
    (∀ st : _root_.Arm64.State, (execInstPure insn st).dit = st.dit) ∧
    (∀ st : _root_.Arm64.State, (execInstPure insn st).fpsr = st.fpsr) ∧
    AtomSep.Effects.isZeroMemNoSvc insn = true ∧
    (∀ (s s' : _root_.Arm64.State), AtomSep.instrSupportedBy s.cpu insn = true →
      instEffectsBase s s' insn = []) ∧
    isDitCovered insn = true := by
  rcases arm64RawClassify_cases hCls with hLeg | ⟨_, hSimd⟩
  · cases insn with
    | aes op rd rn =>
        cases op <;> simp only [arm64RawClassifyLegacy, Option.some.injEq, Prod.mk.injEq] at hLeg <;>
          exact ⟨⟨_, by dsimp only [AtomSep.evalPureInstr?, AtomSep.evalAesPure?]⟩,
            fun st => by dsimp only [execInstPure]; cases st.cpu.aes <;> rfl,
            fun st => by dsimp only [execInstPure]; cases st.cpu.aes <;> rfl,
            rfl,
            fun s _ hcpu => by
              simp only [AtomSep.instrSupportedBy] at hcpu
              simp [instEffectsBase, hcpu],
            rfl⟩
    | simdPmull q is64 rm rn rd =>
        simp only [arm64RawClassifyLegacy] at hLeg
        split at hLeg
        · rename_i hq
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hq
          rcases hq with ⟨rfl, rfl⟩
          exact ⟨⟨_, by dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdPmullPure?]⟩,
            fun st => by dsimp only [execInstPure]; cases st.cpu.pmullEnabled <;> rfl,
            fun st => by dsimp only [execInstPure]; cases st.cpu.pmullEnabled <;> rfl,
            rfl,
            fun s _ hcpu => by
              simp only [AtomSep.instrSupportedBy, Bool.not_true, Bool.false_or] at hcpu
              simp [instEffectsBase, hcpu],
            rfl⟩
        · cases hLeg
    | cryptoSha3Reg opcode rm rn rd =>
        simp only [arm64RawClassifyLegacy] at hLeg
        split at hLeg
        · rename_i hop
          have hop' : opcode = 4#3 := by simpa using hop
          subst hop'
          exact ⟨⟨_, by dsimp only [AtomSep.evalPureInstr?, AtomSep.evalCryptoSha3RegPure?,
              evalCryptoSha3Reg, AtomSep.liftSimdResult?]; rfl⟩,
            fun st => by
              dsimp only [execInstPure, evalCryptoSha3Reg, applySimdResult]
              cases st.cpu.sha1 <;> cases st.cpu.sha256 <;> rfl,
            fun st => by
              dsimp only [execInstPure, evalCryptoSha3Reg, applySimdResult]
              cases st.cpu.sha1 <;> cases st.cpu.sha256 <;> rfl,
            rfl,
            fun s _ hcpu => by
              have h256 : s.cpu.sha256 = true := hcpu
              simp [instEffectsBase, h256],
            rfl⟩
        · cases hLeg
    | simdTwoRegMisc q u size opcode rn rd =>
        simp only [arm64RawClassifyLegacy] at hLeg
        split at hLeg
        · rename_i hc
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
          rcases hc with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
          exact ⟨⟨_, by dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdTwoRegMiscPure?,
              evalSimdTwoRegMiscExt, evalSimdTwoRegMiscExtSatFlags, AtomSep.liftSimdSatResult?]; rfl⟩,
            fun _ => by dsimp only [execInstPure, evalSimdTwoRegMiscExt,
              evalSimdTwoRegMiscExtSatFlags, applySimdSatResult]; rfl,
            fun _ => by dsimp only [execInstPure, evalSimdTwoRegMiscExt,
              evalSimdTwoRegMiscExtSatFlags, applySimdSatResult]; rfl,
            rfl, fun _ _ _ => rfl, rfl⟩
        · cases hLeg
    | fpDataProc2 ftype rm opcode rn rd =>
        simp only [arm64RawClassifyLegacy] at hLeg
        split at hLeg
        · simp only [Option.some.injEq, Prod.mk.injEq] at hLeg
          rcases hLeg with ⟨rfl, _, _⟩
          simp [rawTiming?_fdivF64] at hDit
        · cases hLeg
    | fpDataProc1 ftype opcode rn rd =>
        simp only [arm64RawClassifyLegacy] at hLeg
        split at hLeg
        · simp only [Option.some.injEq, Prod.mk.injEq] at hLeg
          rcases hLeg with ⟨rfl, _, _⟩
          simp [rawTiming?_fsqrtF64] at hDit
        · cases hLeg
    | dataProc3 w op rd rn rm ra =>
        cases w <;> cases op <;> cases rd <;> cases rn <;> cases rm <;>
          simp only [arm64RawClassifyLegacy] at hLeg <;> try cases hLeg
        all_goals
          split at hLeg
          · split at hLeg
            · split at hLeg
              · exact ⟨⟨_, by dsimp only [AtomSep.evalPureInstr?, AtomSep.evalDataProc3Pure]⟩,
                  fun _ => rfl, fun _ => rfl, rfl, fun _ _ _ => rfl, rfl⟩
              · cases hLeg
            · cases hLeg
          · cases hLeg
    | simdThreeSame q u size rm opcode rn rd =>
        simp only [arm64RawClassifyLegacy] at hLeg
        split at hLeg
        · simp only [Option.some.injEq, Prod.mk.injEq] at hLeg
          rcases hLeg with ⟨rfl, _, _⟩
          simp [rawTiming?_simdSqadd16B] at hDit
        · cases hLeg
    | _ => cases hLeg
  · have hGe := arm64RawSimdClassify_disjoint_legacy hSimd
    rcases arm64RawSimd_table_ok insn r inLocs outLocs hSimd with ⟨eff, timing, retTys, hTblSimd, _⟩
    have hTblFull : arm64RawTable r = some (eff, timing, retTys) := by
      rw [arm64RawTable_of_ge_0x100 hGe]; exact hTblSimd
    have hTimEq : timing = .ditSafe := by
      simp [rawTiming?, hTblFull] at hDit
      exact hDit
    subst hTimEq
    rcases arm64RawSimd_evalPure_props (pc := pc) rb hSimd hTblSimd with
      ⟨hEval, hDitPres, hZero, hCt, hCov⟩
    have hFpsrSimd : arm64RawSimdPreservesFpsr r = true := by
      simpa [arm64RawPreservesFpsr, Nat.not_lt.mpr hGe] using hFpsr
    exact ⟨hEval, hDitPres, fun st => arm64RawSimd_ditSafe_preserves_fpsr st hSimd hTblSimd hFpsrSimd,
      hZero, hCt rfl, hCov.trans rfl⟩

/-- Parameterized zero-assumption concrete `IslandMachineBridge` for all `.ditSafe` classified
    AArch64 islands over `arm64L0MachineOpt useTpidr`. -/
@[expose] def arm64IslandMachineBridgeDitSafeOpt (useTpidr : Bool) :
    IslandMachineBridge (arm64L0MachineOpt useTpidr) arm64IslandSpec where
  rawTable_eq := by rw [arm64V4Arch_rawTable, arm64IslandSpec_table]
  rawRel_eq := by rw [arm64V4Arch_rawRel, arm64IslandSpec_rawRel]
  readLoc_eq := arm64IslandSpec_readLoc
  writeLocs_eq := by
    rw [arm64IslandSpec_writeLocs]
    funext s
    funext updates
    induction updates generalizing s with
    | nil => rfl
    | cons p rest ih => exact ih _
  classify_outTys := arm64Island_classify_outTys
  rawRel_tys := arm64Island_rawRel_tys
  eligible_preserves_sp := arm64Island_eligible_preserves_sp
  eligible_preserves_tls := fun s outLocs outs _ => arm64Island_eligible_preserves_tls s outLocs outs
  stepCond := fun lm ctx cfg pc nextPc insn s =>
    (ctx ⊢ (arm64ModeCtx lm ∗ arm64DecodedAt pc insn)) ∧
    (AtomSep.instrSupportedBy .baseline insn = false →
      ctx ⊢ AtomSep.cpuProp (fun c => AtomSep.instrSupportedBy c insn = true)) ∧
    nextPc = pc + 4#64 ∧
    cfg.ditEnabled = true ∧
    s.status = .Running ∧
    s.fpcr = 0#32 ∧
    s.pc = pc ∧
    s.dit = true ∧
    AtomSep.instrSupportedBy s.cpu insn = true ∧
    ∃ r inLocs outLocs,
      arm64IslandSpec.classify insn = some (r, inLocs, outLocs) ∧
      rawTiming? arm64RawTable r = some .ditSafe ∧
      arm64RawPreservesFpsr r = true
  step_wp := by
    intro lm ctx cfg onExit pc nextPc insn r inLocs outLocs eff timing retTys
      (s : _root_.Arm64.State) (tr : List (AsmCore.Effect RegWidth))
      hCls hTbl _hNotVar hCond
    rcases hCond with ⟨hCtx, hCpuCtx, rfl, hCfgDit, hRun, hFpcr, hPc, hDit, hCpuS,
      r0, in0, out0, hCls0, hDitTiming0, hFpsr0⟩
    rw [hCls] at hCls0
    have hReq : r = r0 := (Prod.mk.inj (Option.some.inj hCls0)).1
    subst hReq
    have hClsRaw : arm64RawClassify insn = some (r, inLocs, outLocs) := by
      rw [arm64IslandSpec_classify] at hCls
      exact hCls
    have hTblRaw : arm64RawTable r = some (eff, timing, retTys) := by
      rw [arm64IslandSpec_table] at hTbl
      exact hTbl
    have hTiming : timing = .ditSafe := by
      have h : rawTiming? arm64RawTable r = some timing := by
        simp [rawTiming?, hTblRaw]
      rw [h] at hDitTiming0
      exact Option.some.inj hDitTiming0
    rcases arm64DitSafe_evalPure_props (pc := pc) (AtomSep.MachineRegs.ofState s) hClsRaw hDitTiming0 hFpsr0 with
      ⟨⟨rb', heval⟩, hDitPres, hFpsrPres, hZero, hBaseNil, hDitCov⟩
    let s' : _root_.Arm64.State := { execInstPure insn s with pc := s.pc, fpsr := s.fpsr }
    let effs : List (AsmCore.Effect RegWidth) := .pc s.pc :: instEffects s (execInstPure insn s) insn
    have hRawStep : arm64RawStep cfg insn s s' effs :=
      arm64RawStep_mk cfg insn s hRun hFpcr hDit hCfgDit hCpuS
    have hEffsEq : effs = [.pc pc] := by
      rw [arm64RawStep_ditSafe_effs hClsRaw hDitTiming0 hRawStep, hPc]
    have hStepSpec : arm64IslandSpec.step cfg insn s s' [.pc pc] := by
      rw [arm64IslandSpec_step, ← hEffsEq]
      exact hRawStep
    have hExecEq := AtomSep.evalPureInstr?_sound (s := s) hPc hFpcr heval hCpuS
    have hFpsr : (execInstPure insn s).fpsr = s.fpsr := hFpsrPres s
    have hRegsEq : AtomSep.MachineRegs.ofState s' = rb' := by
      have hOfSetFpsr : AtomSep.MachineRegs.ofState s' =
          AtomSep.MachineRegs.ofState (execInstPure insn s) := by
        simp only [s', AtomSep.MachineRegs.ofState, hFpsr]
      rw [hOfSetFpsr, hExecEq]
      exact AtomSep.MachineRegs.ofState_applyToState rb' s
    have hTpidrEq : s'.tpidrEl0 = s.tpidrEl0 := by
      dsimp only [s']
      rw [hExecEq]
      rfl
    have hStateOwn : arm64StateOwnOpt useTpidr (arm64ApplyRegs rb' s) = arm64StateOwnOpt useTpidr s' := by
      dsimp only [arm64StateOwnOpt]
      rw [arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr, hRegsEq, hTpidrEq]
    have hCtNil : lm = .traced → ∀ u : _root_.Arm64.State,
        u.dit = true → AtomSep.instrSupportedBy u.cpu insn = true →
        instEffects u (execInstPure insn u) insn = [] := by
      intro _ u hDitU hCpuU
      unfold instEffects
      rw [hDitU, hDitCov]
      exact hBaseNil u (execInstPure insn u) hCpuU
    have hPostEnt :
        (arm64StateOwnOpt useTpidr (arm64ApplyRegs rb' s) ∗
          ctTraceMode (arm64L0MachineOpt useTpidr) lm (tr ++ [.pc pc])) ⊢
        (∃ₛ s'' : _root_.Arm64.State, ∃ₛ effs' : List (AsmCore.Effect RegWidth),
          ⌜arm64IslandSpec.step cfg insn s s'' effs' ∧
            (timing = .ditSafe → effs' = [.pc pc]) ∧
            (timing = .leakInputs →
              effs' = .pc pc :: (arm64L0MachineOpt useTpidr).translateLeak
                (.rawInputs r (inLocs.map ((arm64L0MachineOpt useTpidr).readLoc s))))⌝ ∗
          arm64StateOwnOpt useTpidr s'' ∗ ctTraceMode (arm64L0MachineOpt useTpidr) lm (tr ++ effs')) := by
      rw [hStateOwn]
      refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ s')
      refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ [.pc pc])
      exact AtomSep.pure_sepConj_intro_left
        ⟨hStepSpec, fun _ => rfl, fun h => by rw [hTiming] at h; cases h⟩
        (AtomSep.Entails.refl _)
    cases hBase : AtomSep.instrSupportedBy .baseline insn with
    | true =>
      have hPureStep := arm64_step_pure_ctTrace_wp useTpidr lm (onExit := onExit) (tr := tr)
        heval hZero hDitPres hCtNil hBase
      refine AtomSep.Entails.trans ?_
        (L0Machine.wpAtEffAt_conseq (arm64L0MachineOpt useTpidr) (AtomSep.Entails.refl _) hPureStep hPostEnt)
      change (AtomSep.pers ctx ∗ (arm64L0MachineOpt useTpidr).ditCtx lm) ∗
            (arm64StateOwnOpt useTpidr s ∗ ctTraceMode (arm64L0MachineOpt useTpidr) lm tr) ⊢
          arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64DecodedAt pc insn ∗
            arm64StateOwnOpt useTpidr s ∗ ctTraceMode (arm64L0MachineOpt useTpidr) lm tr
      ipm enter as [[hPersCtx, hDitCtx], [hSt, hCt]]
      ipm have [hMode, hDec] consuming hPersCtx by
        AtomSep.Entails.trans (AtomSep.pers_elim ctx) hCtx
      ipm frame!
    | false =>
      have hPureStep := arm64_step_pure_ctTrace_wp_cpu useTpidr lm (onExit := onExit) (tr := tr)
        heval hZero hDitPres hCtNil
      refine AtomSep.Entails.trans ?_
        (L0Machine.wpAtEffAt_conseq (arm64L0MachineOpt useTpidr) (AtomSep.Entails.refl _) hPureStep hPostEnt)
      change (AtomSep.pers ctx ∗ (arm64L0MachineOpt useTpidr).ditCtx lm) ∗
            (arm64StateOwnOpt useTpidr s ∗ ctTraceMode (arm64L0MachineOpt useTpidr) lm tr) ⊢
          arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64DecodedAt pc insn ∗
            AtomSep.cpuProp (fun c => AtomSep.instrSupportedBy c insn = true) ∗
            arm64StateOwnOpt useTpidr s ∗ ctTraceMode (arm64L0MachineOpt useTpidr) lm tr
      refine AtomSep.Entails.trans
        (AtomSep.sepConj_mono
          (AtomSep.sepConj_mono
            (AtomSep.Entails.trans (by rw [← AtomSep.pers_dup_box ctx]; exact AtomSep.Entails.refl _)
              (AtomSep.sepConj_mono
                (AtomSep.Entails.trans (AtomSep.pers_elim ctx) hCtx)
                (AtomSep.Entails.trans (AtomSep.pers_elim ctx) (hCpuCtx hBase))))
            (AtomSep.Entails.refl _))
          (AtomSep.Entails.refl _))
        (by sep_perm)

/-- Zero-assumption concrete `IslandMachineBridge` for all `.ditSafe` classified AArch64 islands,
    discharging `step_wp` directly on `AtomSep.Effects.WpAtEff` via `IslandMachineBridge.stepCond`,
    `arm64_step_pure_wp`, `arm64RawStep_mk`, `arm64RawStep_ditSafe_effs`, and
    `arm64RawStep_ditSafe_preserves_fpsr`. -/
@[expose] def arm64IslandMachineBridgeDitSafe :
    IslandMachineBridge arm64L0Machine arm64IslandSpec :=
  arm64IslandMachineBridgeDitSafeOpt true

/-! ## 6. Shared Block-Stepping State & Rule Judgment (`Arm64StepState`, `Arm64InsnSimOk`) -/

/-- Symbolic architectural tracking state threaded across an AArch64 basic block by `Arm64Rules`. -/
structure Arm64StepState where
  locMap : LocMap Arm64Loc
  spOffset : Int
  savedMap : PreservedMap Arm64Loc
  retState : SavedLocState
  spills : List SpillSlotDesc := []
  deriving Repr, Inhabited

/-- Parameterized single-instruction simulation judgment over `arm64L0MachineOpt useTpidr`. -/
@[expose] def Arm64InsnSimOkOpt (useTpidr : Bool) (lm : LeakModel) (ctx : AtomSep.SepProp)
    (cc : CallConv Arm64Loc) (pc nextPc : BitVec 64) (insn : Instr)
    (st st' : Arm64StepState) (ops : List Op) : Prop :=
  ∀ (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (fs : FrameState Arm64Loc)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (env : List Val) (tr : List (AsmCore.Effect RegWidth)) (s : _root_.Arm64.State)
    (k : List Val → AtomSep.SepProp),
    (l1Ctx (arm64L0MachineOpt useTpidr) lm ctx ∗
      arm64ModeCtx lm ∗ arm64DecodedAt pc insn ∗
      L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st.spOffset }
        st.locMap st.savedMap st.retState env tr s ∗
      wpOps arm64V4Arch lm envCtx cfg fs.ab onExit ops env k) ⊢
    (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc
      (∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
        L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st'.spOffset }
          st'.locMap st'.savedMap st'.retState env' tr' s' ∗
        k env')

/-- Unified single-instruction simulation judgment shared by all `Arm64Rules*` semantic
    sub-modules, compatible with `ProofLib.V4.L1.BlockSimOk` verbatim.
    Definitionally equal to `Arm64InsnSimOkOpt true`. -/
@[expose] def Arm64InsnSimOk (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (pc nextPc : BitVec 64) (insn : Instr) (st st' : Arm64StepState) (ops : List Op) : Prop :=
  ∀ (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (fs : FrameState Arm64Loc)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (env : List Val) (tr : List (AsmCore.Effect RegWidth)) (s : _root_.Arm64.State)
    (k : List Val → AtomSep.SepProp),
    (l1Ctx arm64L0Machine lm ctx ∗
      arm64ModeCtx lm ∗ arm64DecodedAt pc insn ∗
      L1StepRel arm64L0Machine lm cfg cc { fs with spOffset := st.spOffset }
        st.locMap st.savedMap st.retState env tr s ∗
      wpOps arm64V4Arch lm envCtx cfg fs.ab onExit ops env k) ⊢
    arm64L0Machine.wpAtEffAt onExit pc nextPc
      (∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
        L1StepRel arm64L0Machine lm cfg cc { fs with spOffset := st'.spOffset }
          st'.locMap st'.savedMap st'.retState env' tr' s' ∗
        k env')

/-- Parameterized monitor-tracked single-instruction simulation judgment over
    `arm64L0MachineOpt useTpidr`, threading the local exclusive monitor state
    `mon : Option (BitVec 64 × Nat)` through `L1StepRelMon` and `wpOpsM`. -/
@[expose] def Arm64InsnSimOkMonOpt (useTpidr : Bool) (lm : LeakModel) (ctx : AtomSep.SepProp)
    (cc : CallConv Arm64Loc) (pc nextPc : BitVec 64) (insn : Instr)
    (st st' : Arm64StepState) (ops : List Op) : Prop :=
  ∀ (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (fs : FrameState Arm64Loc)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (mon : Option (BitVec 64 × Nat)) (env : List Val) (tr : List (AsmCore.Effect RegWidth))
    (s : _root_.Arm64.State)
    (k : Option (BitVec 64 × Nat) → List Val → AtomSep.SepProp),
    (l1Ctx (arm64L0MachineOpt useTpidr) lm ctx ∗
      arm64ModeCtx lm ∗ arm64DecodedAt pc insn ∗
      L1StepRelMon (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st.spOffset }
        st.locMap st.savedMap st.retState mon env tr s ∗
      wpOpsM arm64V4Arch lm envCtx cfg fs.ab onExit mon ops env k) ⊢
    (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc
      (∃ₛ s' : _root_.Arm64.State, ∃ₛ mon' : Option (BitVec 64 × Nat), ∃ₛ env' : List Val,
        ∃ₛ tr' : List (AsmCore.Effect RegWidth),
        L1StepRelMon (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st'.spOffset }
          st'.locMap st'.savedMap st'.retState mon' env' tr' s' ∗
        k mon' env')

/-- Monitor-tracked single-instruction simulation judgment over `arm64L0Machine`.
    Definitionally equal to `Arm64InsnSimOkMonOpt true`. -/
@[expose] def Arm64InsnSimOkMon (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (pc nextPc : BitVec 64) (insn : Instr) (st st' : Arm64StepState) (ops : List Op) : Prop :=
  ∀ (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (fs : FrameState Arm64Loc)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (mon : Option (BitVec 64 × Nat)) (env : List Val) (tr : List (AsmCore.Effect RegWidth))
    (s : _root_.Arm64.State)
    (k : Option (BitVec 64 × Nat) → List Val → AtomSep.SepProp),
    (l1Ctx arm64L0Machine lm ctx ∗
      arm64ModeCtx lm ∗ arm64DecodedAt pc insn ∗
      L1StepRelMon arm64L0Machine lm cfg cc { fs with spOffset := st.spOffset }
        st.locMap st.savedMap st.retState mon env tr s ∗
      wpOpsM arm64V4Arch lm envCtx cfg fs.ab onExit mon ops env k) ⊢
    arm64L0Machine.wpAtEffAt onExit pc nextPc
      (∃ₛ s' : _root_.Arm64.State, ∃ₛ mon' : Option (BitVec 64 × Nat), ∃ₛ env' : List Val,
        ∃ₛ tr' : List (AsmCore.Effect RegWidth),
        L1StepRelMon arm64L0Machine lm cfg cc { fs with spOffset := st'.spOffset }
          st'.locMap st'.savedMap st'.retState mon' env' tr' s' ∗
        k mon' env')

/-- True iff `op` neither reads nor modifies the exclusive monitor state in `wpOpM`. -/
@[expose] def opPreservesMon : Op → Bool
  | .store .. | .storeAtm .. | .rmwAtm .. | .casAtm ..
  | .loadExcl .. | .storeExcl .. | .call .. | .callInd .. | .syscall .. => false
  | _ => true

/-- When every op in `ops` preserves the monitor state, `wpOpsM ... mon ops env k` reduces
    definitionally to `wpOps ... ops env (k mon)`. -/
theorem wpOpsM_eq_wpOps_of_preservesMon {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (mon : Option (BitVec 64 × Nat)) (ops : List Op) (env : List Val)
    (k : Option (BitVec 64 × Nat) → List Val → Prop_)
    (hPres : ∀ op ∈ ops, opPreservesMon op = true) :
    wpOpsM A lm envCtx cfg ab onExit mon ops env k =
      wpOps A lm envCtx cfg ab onExit ops env (k mon) := by
  induction ops generalizing env with
  | nil => rfl
  | cons op rest ih =>
    have hOp : opPreservesMon op = true := hPres op (List.mem_cons_self ..)
    have hRest : ∀ o ∈ rest, opPreservesMon o = true :=
      fun o ho => hPres o (List.mem_cons_of_mem _ ho)
    cases op with
    | store _ _ _ | storeAtm _ _ _ _ | rmwAtm _ _ _ _ _ | casAtm _ _ _ _ _ _
    | loadExcl _ _ _ | storeExcl _ _ _ _ | call _ _ _ | callInd _ _ _ | syscall _ _ =>
      simp [opPreservesMon] at hOp
    | pure _ _ | undef _ | assert _ | load _ _ | loadAtm _ _ _ | isaRaw _ _ =>
      simp only [wpOpsM, wpOpM, wpOps]
      congr 1
      funext env'
      exact ih env' hRest

/-- Fixed-monitor single-instruction simulation judgment over `arm64L0MachineOpt useTpidr`:
    at `mon = none`, definitionally equal to `Arm64InsnSimOkOpt`. -/
@[expose] def Arm64InsnSimOkAtMonOpt (useTpidr : Bool) (lm : LeakModel)
    (mon : Option (BitVec 64 × Nat))
    (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc) (pc nextPc : BitVec 64) (insn : Instr)
    (st st' : Arm64StepState) (ops : List Op) : Prop :=
  ∀ (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (fs : FrameState Arm64Loc)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (env : List Val) (tr : List (AsmCore.Effect RegWidth)) (s : _root_.Arm64.State)
    (k : List Val → AtomSep.SepProp),
    (l1Ctx (arm64L0MachineOpt useTpidr) lm ctx ∗
      arm64ModeCtx lm ∗ arm64DecodedAt pc insn ∗
      L1StepRelMon (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st.spOffset }
        st.locMap st.savedMap st.retState mon env tr s ∗
      wpOps arm64V4Arch lm envCtx cfg fs.ab onExit ops env k) ⊢
    (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc
      (∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
        L1StepRelMon (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st'.spOffset }
          st'.locMap st'.savedMap st'.retState mon env' tr' s' ∗
        k env')

/-- Lift any monitor-preserving `Arm64InsnSimOkAtMonOpt` proof (for every `mon`)
    into `Arm64InsnSimOkMonOpt`. -/
theorem arm64InsnSimOkMonOpt_of_atMonOpt {useTpidr : Bool} {lm : LeakModel}
    {ctx : AtomSep.SepProp} {cc : CallConv Arm64Loc} {pc nextPc : BitVec 64} {insn : Instr}
    {st st' : Arm64StepState} {ops : List Op}
    (hPres : ∀ op ∈ ops, opPreservesMon op = true)
    (hAt : ∀ mon : Option (BitVec 64 × Nat),
      Arm64InsnSimOkAtMonOpt useTpidr lm mon ctx cc pc nextPc insn st st' ops) :
    Arm64InsnSimOkMonOpt useTpidr lm ctx cc pc nextPc insn st st' ops := by
  intro envCtx cfg fs onExit mon env tr s k
  rw [wpOpsM_eq_wpOps_of_preservesMon arm64V4Arch lm envCtx cfg fs.ab onExit mon ops env k hPres]
  refine (arm64L0MachineOpt useTpidr).wpAtEffAt_conseq (AtomSep.Entails.refl _)
    (hAt mon envCtx cfg fs onExit env tr s (k mon)) ?_
  ipm enter as [exists s', exists env', exists tr', [hStep, hk]]
  ipm goal exists s', mon, env', tr'
  ipm frame!

/-- Parameterized soundness predicate on `Arm64EnvCtx` over `arm64L0MachineOpt useTpidr`. -/
@[expose] def Arm64EnvCtxSoundOpt (useTpidr : Bool) (lm : LeakModel) (ctx : AtomSep.SepProp)
    (cfg : Arm64CallCfg) (ccTable : CallConvTable Arm64Loc) (envCtx : Arm64EnvCtx) : Prop :=
  (∀ (sym : SymId) (ccId : CallConvId) (cc : CallConv Arm64Loc)
      (spec : V4CallSpec AtomSep.SepProp)
      (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
      (fs : FrameState Arm64Loc) (argVals : List Val)
      (tr0 : List (AsmCore.Effect RegWidth)) (s0 : _root_.Arm64.State),
    ccTable.lookup ccId = some cc →
    envCtx.calls sym ccId spec →
    (l1Ctx (arm64L0MachineOpt useTpidr) lm ctx ∗
      L1EntryRel (arm64L0MachineOpt useTpidr) lm cfg cc fs argVals tr0 s0 ∗
      spec.pre argVals) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEff onExit (envCtx.symAddr sym)
        (L1RetRel (arm64L0MachineOpt useTpidr) lm cfg cc fs (spec.post argVals))) ∧
  (∀ (targetPc : BitVec 64) (ccId : CallConvId) (cc : CallConv Arm64Loc)
      (spec : V4CallSpec AtomSep.SepProp)
      (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
      (fs : FrameState Arm64Loc) (argVals : List Val)
      (tr0 : List (AsmCore.Effect RegWidth)) (s0 : _root_.Arm64.State),
    ccTable.lookup ccId = some cc →
    envCtx.callsInd targetPc ccId spec →
    (l1Ctx (arm64L0MachineOpt useTpidr) lm ctx ∗
      L1EntryRel (arm64L0MachineOpt useTpidr) lm cfg cc fs argVals tr0 s0 ∗
      spec.pre argVals) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEff onExit targetPc
        (L1RetRel (arm64L0MachineOpt useTpidr) lm cfg cc fs (spec.post argVals)))

/-- Soundness predicate on `Arm64EnvCtx` for inter-procedural calls (`BL`/`BLR`/tail-call):
    every call specification registered in `envCtx` satisfies the concrete machine `WpAtEff`
    contract from `L1EntryRel` to `L1RetRel`. Definitionally equal to `Arm64EnvCtxSoundOpt true`. -/
@[expose] def Arm64EnvCtxSound (lm : LeakModel) (ctx : AtomSep.SepProp) (cfg : Arm64CallCfg)
    (ccTable : CallConvTable Arm64Loc) (envCtx : Arm64EnvCtx) : Prop :=
  (∀ (sym : SymId) (ccId : CallConvId) (cc : CallConv Arm64Loc)
      (spec : V4CallSpec AtomSep.SepProp)
      (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
      (fs : FrameState Arm64Loc) (argVals : List Val)
      (tr0 : List (AsmCore.Effect RegWidth)) (s0 : _root_.Arm64.State),
    ccTable.lookup ccId = some cc →
    envCtx.calls sym ccId spec →
    (l1Ctx arm64L0Machine lm ctx ∗
      L1EntryRel arm64L0Machine lm cfg cc fs argVals tr0 s0 ∗
      spec.pre argVals) ⊢
      arm64L0Machine.wpAtEff onExit (envCtx.symAddr sym)
        (L1RetRel arm64L0Machine lm cfg cc fs (spec.post argVals))) ∧
  (∀ (targetPc : BitVec 64) (ccId : CallConvId) (cc : CallConv Arm64Loc)
      (spec : V4CallSpec AtomSep.SepProp)
      (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
      (fs : FrameState Arm64Loc) (argVals : List Val)
      (tr0 : List (AsmCore.Effect RegWidth)) (s0 : _root_.Arm64.State),
    ccTable.lookup ccId = some cc →
    envCtx.callsInd targetPc ccId spec →
    (l1Ctx arm64L0Machine lm ctx ∗
      L1EntryRel arm64L0Machine lm cfg cc fs argVals tr0 s0 ∗
      spec.pre argVals) ⊢
      arm64L0Machine.wpAtEff onExit targetPc
        (L1RetRel arm64L0Machine lm cfg cc fs (spec.post argVals)))

/-! ## 7. Shared Width/Register Helpers, Condition-Code Evaluator, & `STXR` Hook -/

/-- Convert an AArch64 `RegWidth` to a V4 scalar width `W`. -/
@[expose] def arm64RegWidthToW : RegWidth → W
  | .W32 => .w32
  | .W64 => .w64

/-- Convert an AArch64 `MemWidth` to a V4 memory width `MemW`. -/
@[expose] def arm64MemWidthToMemW : MemWidth → MemW
  | .B8 => .w8
  | .H16 => .w16
  | .W32 => .w32
  | .X64 => .w64

/-- Map a non-zero GPR `Reg.gpr idx` (`idx < 31`) to `some (.x ⟨idx.toNat, _⟩)`; returns `none`
    for `XZR` (`31` or `.xzr`) and `SP`. -/
@[expose] def arm64GprLoc? : Reg → Option Arm64Loc
  | .gpr idx => if h : idx.toNat < 31 then some (.x ⟨idx.toNat, h⟩) else none
  | .sp | .xzr => none

/-- Map a GPR or `SP` to `some Arm64Loc`; returns `none` for `XZR`. -/
@[expose] def arm64RegOrSpLoc? : Reg → Option Arm64Loc
  | .gpr idx => if h : idx.toNat < 31 then some (.x ⟨idx.toNat, h⟩) else none
  | .sp => some .sp
  | .xzr => none

/-- Canonical L1 pure op sequence evaluating `ConditionHolds cond s.pstate` from exploded
    `(flagN, flagZ, flagC, flagV)` in `locMap`, returning `(ops, condVar)` where `condVar` is
    indexed in the post-`ops` environment (shifted by `ops.length`). Shared by `Arm64RulesFlags`
    (`CSEL`/`CCMP`) and `Arm64RulesCtrl` (`B.cond`). -/
@[expose] def arm64CondOps (cond : AsmCore.CondCode) (locMap : LocMap Arm64Loc) :
    Option (List Op × VarId) :=
  letI : DecidableEq Arm64Loc := arm64LocDecEq
  match cond with
  | .EQ => do
      let z ← LocMap.lookup locMap .flagZ
      some ([], z)
  | .NE => do
      let z ← LocMap.lookup locMap .flagZ
      some ([.pure .boolNot [z]], 0)
  | .CS => do
      let c ← LocMap.lookup locMap .flagC
      some ([], c)
  | .CC => do
      let c ← LocMap.lookup locMap .flagC
      some ([.pure .boolNot [c]], 0)
  | .MI => do
      let n ← LocMap.lookup locMap .flagN
      some ([], n)
  | .PL => do
      let n ← LocMap.lookup locMap .flagN
      some ([.pure .boolNot [n]], 0)
  | .VS => do
      let v ← LocMap.lookup locMap .flagV
      some ([], v)
  | .VC => do
      let v ← LocMap.lookup locMap .flagV
      some ([.pure .boolNot [v]], 0)
  | .HI => do
      let c ← LocMap.lookup locMap .flagC
      let z ← LocMap.lookup locMap .flagZ
      some ([.pure .boolNot [z], .pure .boolAnd [c + 1, 0]], 0)
  | .LS => do
      let c ← LocMap.lookup locMap .flagC
      let z ← LocMap.lookup locMap .flagZ
      some ([.pure .boolNot [z], .pure .boolAnd [c + 1, 0], .pure .boolNot [0]], 0)
  | .GE => do
      let n ← LocMap.lookup locMap .flagN
      let v ← LocMap.lookup locMap .flagV
      some ([.pure .boolXor [n, v], .pure .boolNot [0]], 0)
  | .LT => do
      let n ← LocMap.lookup locMap .flagN
      let v ← LocMap.lookup locMap .flagV
      some ([.pure .boolXor [n, v]], 0)
  | .GT => do
      let n ← LocMap.lookup locMap .flagN
      let z ← LocMap.lookup locMap .flagZ
      let v ← LocMap.lookup locMap .flagV
      some ([.pure .boolNot [z], .pure .boolXor [n + 1, v + 1], .pure .boolNot [0],
        .pure .boolAnd [2, 0]], 0)
  | .LE => do
      let n ← LocMap.lookup locMap .flagN
      let z ← LocMap.lookup locMap .flagZ
      let v ← LocMap.lookup locMap .flagV
      some ([.pure .boolNot [z], .pure .boolXor [n + 1, v + 1], .pure .boolNot [0],
        .pure .boolAnd [2, 0], .pure .boolNot [0]], 0)
  | .AL | .NV =>
      some ([.pure (.constBool true) []], 0)

private theorem arm64CondOps_wp_finish {pushed env : List Val} {ops : List Op} {condVar : VarId}
    {b : Bool} {k : List Val → AtomSep.SepProp}
    (hlen : pushed.length = ops.length)
    (hget : envGet (pushed ++ env) condVar = .bool b) :
    k (pushed ++ env) ⊢
      ∃ₛ pushed' : List Val,
        ⌜pushed'.length = ops.length ∧ envGet (pushed' ++ env) condVar = .bool b⌝ ∗
        k (pushed' ++ env) := by
  ipm enter as hK
  ipm goal exists pushed
  ipm goal split
  · ipm goal pure; exact ⟨hlen, hget⟩
  · ipm goal exact hK

private theorem arm64_envGet_cons_zero (v : Val) (env : List Val) :
    envGet (v :: env) 0 = v := rfl

private theorem arm64_envGet_cons_succ (v : Val) (env : List Val) (i : Nat) :
    envGet (v :: env) (i + 1) = envGet env i := rfl

/-- Soundness of `arm64CondOps`: executing the returned pure ops under `wpOps` shifts `env` by
    `ops.length` and produces `Val.bool (ConditionHolds cond s.pstate)` at `condVar`. -/
theorem arm64CondOps_wp
    (lm : LeakModel) (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (cond : AsmCore.CondCode) (locMap : LocMap Arm64Loc) (ops : List Op) (condVar : VarId)
    (env : List Val) (s : _root_.Arm64.State) (k : List Val → AtomSep.SepProp)
    (hMatch : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc locMap env s)
    (hOps : arm64CondOps cond locMap = some (ops, condVar)) :
    wpOps arm64V4Arch lm envCtx cfg ab onExit ops env k ⊢
      ∃ₛ pushed : List Val,
        ⌜pushed.length = ops.length ∧
          envGet (pushed ++ env) condVar = .bool (AsmCore.ConditionHolds cond s.pstate)⌝ ∗
        k (pushed ++ env) := by
  letI : DecidableEq Arm64Loc := arm64LocDecEq
  have hL : ∀ l v, @LocMap.lookup Arm64Loc arm64LocDecEq locMap l = some v →
      Arm64Loc.readLoc s l = envGet env v := hMatch
  cases cond with
  | EQ =>
    simp only [arm64CondOps, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq] at hOps
    rcases hOps with ⟨z, hz, rfl, rfl⟩
    exact arm64CondOps_wp_finish (pushed := []) rfl
      (by simpa [Arm64Loc.readLoc, AsmCore.ConditionHolds] using (hL .flagZ z hz).symm)
  | NE =>
    simp only [arm64CondOps, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq] at hOps
    rcases hOps with ⟨z, hz, rfl, rfl⟩
    have hzv : envGet env z = .bool s.pstate.z := by simpa [Arm64Loc.readLoc] using (hL .flagZ z hz).symm
    simp only [wpOps, wpOp, evalCorePureOp, envGetList, List.map, hzv, argAt, Val.asBool]
    exact arm64CondOps_wp_finish (pushed := [.bool (!s.pstate.z)]) rfl rfl
  | CS =>
    simp only [arm64CondOps, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq] at hOps
    rcases hOps with ⟨c, hc, rfl, rfl⟩
    exact arm64CondOps_wp_finish (pushed := []) rfl
      (by simpa [Arm64Loc.readLoc, AsmCore.ConditionHolds] using (hL .flagC c hc).symm)
  | CC =>
    simp only [arm64CondOps, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq] at hOps
    rcases hOps with ⟨c, hc, rfl, rfl⟩
    have hcv : envGet env c = .bool s.pstate.c := by simpa [Arm64Loc.readLoc] using (hL .flagC c hc).symm
    simp only [wpOps, wpOp, evalCorePureOp, envGetList, List.map, hcv, argAt, Val.asBool]
    exact arm64CondOps_wp_finish (pushed := [.bool (!s.pstate.c)]) rfl rfl
  | MI =>
    simp only [arm64CondOps, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq] at hOps
    rcases hOps with ⟨n, hn, rfl, rfl⟩
    exact arm64CondOps_wp_finish (pushed := []) rfl
      (by simpa [Arm64Loc.readLoc, AsmCore.ConditionHolds] using (hL .flagN n hn).symm)
  | PL =>
    simp only [arm64CondOps, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq] at hOps
    rcases hOps with ⟨n, hn, rfl, rfl⟩
    have hnv : envGet env n = .bool s.pstate.n := by simpa [Arm64Loc.readLoc] using (hL .flagN n hn).symm
    simp only [wpOps, wpOp, evalCorePureOp, envGetList, List.map, hnv, argAt, Val.asBool]
    exact arm64CondOps_wp_finish (pushed := [.bool (!s.pstate.n)]) rfl rfl
  | VS =>
    simp only [arm64CondOps, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq] at hOps
    rcases hOps with ⟨v, hv, rfl, rfl⟩
    exact arm64CondOps_wp_finish (pushed := []) rfl
      (by simpa [Arm64Loc.readLoc, AsmCore.ConditionHolds] using (hL .flagV v hv).symm)
  | VC =>
    simp only [arm64CondOps, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq] at hOps
    rcases hOps with ⟨v, hv, rfl, rfl⟩
    have hvv : envGet env v = .bool s.pstate.v := by simpa [Arm64Loc.readLoc] using (hL .flagV v hv).symm
    simp only [wpOps, wpOp, evalCorePureOp, envGetList, List.map, hvv, argAt, Val.asBool]
    exact arm64CondOps_wp_finish (pushed := [.bool (!s.pstate.v)]) rfl rfl
  | HI =>
    simp only [arm64CondOps, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq] at hOps
    rcases hOps with ⟨c, hc, z, hz, rfl, rfl⟩
    have hcv : envGet env c = .bool s.pstate.c := by simpa [Arm64Loc.readLoc] using (hL .flagC c hc).symm
    have hzv : envGet env z = .bool s.pstate.z := by simpa [Arm64Loc.readLoc] using (hL .flagZ z hz).symm
    simp only [wpOps, wpOp, evalCorePureOp, envGetList, List.map,
      arm64_envGet_cons_zero, arm64_envGet_cons_succ, hcv, hzv, argAt, Val.asBool]
    exact arm64CondOps_wp_finish
      (pushed := [.bool (s.pstate.c && !s.pstate.z), .bool (!s.pstate.z)]) rfl rfl
  | LS =>
    simp only [arm64CondOps, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq] at hOps
    rcases hOps with ⟨c, hc, z, hz, rfl, rfl⟩
    have hcv : envGet env c = .bool s.pstate.c := by simpa [Arm64Loc.readLoc] using (hL .flagC c hc).symm
    have hzv : envGet env z = .bool s.pstate.z := by simpa [Arm64Loc.readLoc] using (hL .flagZ z hz).symm
    simp only [wpOps, wpOp, evalCorePureOp, envGetList, List.map,
      arm64_envGet_cons_zero, arm64_envGet_cons_succ, hcv, hzv, argAt, Val.asBool]
    exact arm64CondOps_wp_finish
      (pushed := [.bool (!(s.pstate.c && !s.pstate.z)), .bool (s.pstate.c && !s.pstate.z),
        .bool (!s.pstate.z)]) rfl rfl
  | GE =>
    simp only [arm64CondOps, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq] at hOps
    rcases hOps with ⟨n, hn, v, hv, rfl, rfl⟩
    have hnv : envGet env n = .bool s.pstate.n := by simpa [Arm64Loc.readLoc] using (hL .flagN n hn).symm
    have hvv : envGet env v = .bool s.pstate.v := by simpa [Arm64Loc.readLoc] using (hL .flagV v hv).symm
    simp only [wpOps, wpOp, evalCorePureOp, envGetList, List.map,
      arm64_envGet_cons_zero, hnv, hvv, argAt, Val.asBool]
    exact arm64CondOps_wp_finish
      (pushed := [.bool (!(s.pstate.n != s.pstate.v)), .bool (s.pstate.n != s.pstate.v)]) rfl
      (by simp only [List.cons_append, arm64_envGet_cons_zero, AsmCore.ConditionHolds]
          cases s.pstate.n <;> cases s.pstate.v <;> rfl)
  | LT =>
    simp only [arm64CondOps, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq] at hOps
    rcases hOps with ⟨n, hn, v, hv, rfl, rfl⟩
    have hnv : envGet env n = .bool s.pstate.n := by simpa [Arm64Loc.readLoc] using (hL .flagN n hn).symm
    have hvv : envGet env v = .bool s.pstate.v := by simpa [Arm64Loc.readLoc] using (hL .flagV v hv).symm
    simp only [wpOps, wpOp, evalCorePureOp, envGetList, List.map, hnv, hvv, argAt, Val.asBool]
    exact arm64CondOps_wp_finish (pushed := [.bool (s.pstate.n != s.pstate.v)]) rfl
      (by simp only [List.cons_append, arm64_envGet_cons_zero, AsmCore.ConditionHolds])
  | GT =>
    simp only [arm64CondOps, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq] at hOps
    rcases hOps with ⟨n, hn, z, hz, v, hv, rfl, rfl⟩
    have hnv : envGet env n = .bool s.pstate.n := by simpa [Arm64Loc.readLoc] using (hL .flagN n hn).symm
    have hzv : envGet env z = .bool s.pstate.z := by simpa [Arm64Loc.readLoc] using (hL .flagZ z hz).symm
    have hvv : envGet env v = .bool s.pstate.v := by simpa [Arm64Loc.readLoc] using (hL .flagV v hv).symm
    simp only [wpOps, wpOp, evalCorePureOp, envGetList, List.map,
      arm64_envGet_cons_zero, arm64_envGet_cons_succ, hnv, hzv, hvv, argAt, Val.asBool]
    exact arm64CondOps_wp_finish
      (pushed := [.bool (!s.pstate.z && !(s.pstate.n != s.pstate.v)),
        .bool (!(s.pstate.n != s.pstate.v)), .bool (s.pstate.n != s.pstate.v),
        .bool (!s.pstate.z)]) rfl
      (by simp only [List.cons_append, arm64_envGet_cons_zero, AsmCore.ConditionHolds]
          cases s.pstate.z <;> cases s.pstate.n <;> cases s.pstate.v <;> rfl)
  | LE =>
    simp only [arm64CondOps, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq] at hOps
    rcases hOps with ⟨n, hn, z, hz, v, hv, rfl, rfl⟩
    have hnv : envGet env n = .bool s.pstate.n := by simpa [Arm64Loc.readLoc] using (hL .flagN n hn).symm
    have hzv : envGet env z = .bool s.pstate.z := by simpa [Arm64Loc.readLoc] using (hL .flagZ z hz).symm
    have hvv : envGet env v = .bool s.pstate.v := by simpa [Arm64Loc.readLoc] using (hL .flagV v hv).symm
    simp only [wpOps, wpOp, evalCorePureOp, envGetList, List.map,
      arm64_envGet_cons_zero, arm64_envGet_cons_succ, hnv, hzv, hvv, argAt, Val.asBool]
    exact arm64CondOps_wp_finish
      (pushed := [.bool (!(!s.pstate.z && !(s.pstate.n != s.pstate.v))),
        .bool (!s.pstate.z && !(s.pstate.n != s.pstate.v)),
        .bool (!(s.pstate.n != s.pstate.v)), .bool (s.pstate.n != s.pstate.v),
        .bool (!s.pstate.z)]) rfl
      (by simp only [List.cons_append, arm64_envGet_cons_zero, AsmCore.ConditionHolds]
          cases s.pstate.z <;> cases s.pstate.n <;> cases s.pstate.v <;> rfl)
  | AL | NV =>
    simp only [arm64CondOps, Option.some.injEq, Prod.mk.injEq] at hOps
    rcases hOps with ⟨rfl, rfl⟩
    simp only [wpOps, wpOp, evalCorePureOp]
    exact arm64CondOps_wp_finish (pushed := [.bool true]) rfl rfl

/-- Effect-aware single-step hook interface for `STXR*` / `STLXR*` → `Op.storeExcl` under
    `AtomSep.Effects.WpAtEff`, ready to instantiate once `ReachesEff.step_stxr_eff` lands in
    `ProofLib.Logic.Core`. -/
structure Arm64StxrEffHook (lm : LeakModel) where
  step_stxr_wp :
    ∀ {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
      {pc ea : BitVec 64} {sz : MemWidth} {rel : Bool} {rs rn rt : Reg}
      {s : _root_.Arm64.State} {newBs : List (BitVec 8)}
      {tr : List (AsmCore.Effect RegWidth)},
      AtomSep.checkAtomicAligned (.stxr sz rel rs rn rt) (AtomSep.MachineRegs.ofState s) = true →
      ea = (AtomSep.MachineRegs.ofState s).readReg64 rn →
      newBs = Val.encodeLE (arm64MemWidthToMemW sz) (.int .w64 ((AtomSep.MachineRegs.ofState s).readReg64 rt)) →
      (arm64ModeCtx lm ∗ arm64L0Machine.ditCtx lm ∗
        arm64DecodedAt pc (.stxr sz rel rs rn rt) ∗
        (match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits sz.bytes) ∗
        arm64StateOwn s ∗ arm64L0Machine.leakRes lm tr ∗
        wpWritable arm64V4Arch.logic ea sz.bytes) ⊢
      arm64L0Machine.wpAtEffAt onExit pc (pc + 4#64)
        (∃ₛ ok : Bool, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
          let statusVal : BitVec 64 := if ok then 0#64 else 1#64
          arm64StateOwn (arm64ApplyRegs ((AtomSep.MachineRegs.ofState s).writeReg .W32 rs statusVal) s) ∗
          arm64L0Machine.leakRes lm tr' ∗
          (if ok then AtomSep.ptsTo ea .full newBs else wpWritable arm64V4Arch.logic ea sz.bytes))

/-! ## 8. Kernel-Reducible Equality Helpers for V4 IR (`decide +kernel`) -/

@[expose] def arm64WEq : W → W → Bool
  | .w8, .w8 => true | .w16, .w16 => true | .w32, .w32 => true | .w64, .w64 => true | _, _ => false

@[expose] def arm64MemWEq : MemW → MemW → Bool
  | .w8, .w8 => true | .w16, .w16 => true | .w32, .w32 => true
  | .w64, .w64 => true | .w128, .w128 => true | _, _ => false

@[expose] def arm64TyEq : Ty → Ty → Bool
  | .int a, .int b => arm64WEq a b
  | .v128, .v128 => true
  | .bool, .bool => true
  | _, _ => false

@[expose] def arm64BinOpEq : BinOp → BinOp → Bool
  | .add, .add => true | .sub, .sub => true | .mul, .mul => true
  | .mulhU, .mulhU => true | .mulhS, .mulhS => true | .udiv, .udiv => true
  | .sdiv, .sdiv => true | .urem, .urem => true | .srem, .srem => true
  | .and, .and => true | .or, .or => true | .xor, .xor => true
  | .shl, .shl => true | .lshr, .lshr => true | .ashr, .ashr => true
  | .rol, .rol => true | .ror, .ror => true | _, _ => false

@[expose] def arm64UnOpEq : UnOp → UnOp → Bool
  | .neg, .neg => true | .not, .not => true | .clz, .clz => true
  | .ctz, .ctz => true | .popcnt, .popcnt => true | .bswap, .bswap => true
  | .rbit, .rbit => true | _, _ => false

@[expose] def arm64CmpPredEq : CmpPred → CmpPred → Bool
  | .eq, .eq => true | .ne, .ne => true | .ult, .ult => true
  | .ule, .ule => true | .ugt, .ugt => true | .uge, .uge => true
  | .slt, .slt => true | .sle, .sle => true | .sgt, .sgt => true
  | .sge, .sge => true | _, _ => false

@[expose] def arm64OvfPredEq : OvfPred → OvfPred → Bool
  | .addU, .addU => true | .addS, .addS => true | .subU, .subU => true
  | .subS, .subS => true | .mulU, .mulU => true | .mulS, .mulS => true
  | .negS, .negS => true | _, _ => false

@[expose] def arm64AtomOrdEq : AtomOrd → AtomOrd → Bool
  | .relaxed, .relaxed => true | .acquire, .acquire => true | .release, .release => true
  | .acqRel, .acqRel => true | .seqCst, .seqCst => true | _, _ => false

@[expose] def arm64RmwOpEq : RmwOp → RmwOp → Bool
  | .xchg, .xchg => true | .add, .add => true | .sub, .sub => true
  | .and, .and => true | .or, .or => true | .xor, .xor => true
  | .umax, .umax => true | .umin, .umin => true | .smax, .smax => true
  | .smin, .smin => true | _, _ => false

@[expose] def arm64BoolEqFast : Bool → Bool → Bool
  | true, true | false, false => true
  | _, _ => false

@[expose] def arm64IntEqFast : Int → Int → Bool
  | .ofNat a, .ofNat b => Nat.beq a b
  | .negSucc a, .negSucc b => Nat.beq a b
  | _, _ => false

@[expose] def arm64BvEqFast {n : Nat} (a b : BitVec n) : Bool :=
  Nat.beq a.toFin.val b.toFin.val

@[expose] def arm64NatListEq : List Nat → List Nat → Bool
  | [], [] => true
  | x :: xs, y :: ys => Nat.beq x y && arm64NatListEq xs ys
  | _, _ => false

@[expose] def arm64CorePureOpEq (a b : CorePureOp) : Bool :=
  match a with
  | .const w1 v1 => match b with
      | .const w2 v2 => match w1, w2 with
          | .w8, .w8 => arm64BvEqFast v1 v2 | .w16, .w16 => arm64BvEqFast v1 v2
          | .w32, .w32 => arm64BvEqFast v1 v2 | .w64, .w64 => arm64BvEqFast v1 v2 | _, _ => false
      | _ => false
  | .const128 v1 => match b with | .const128 v2 => arm64BvEqFast v1 v2 | _ => false
  | .constBool b1 => match b with | .constBool b2 => arm64BoolEqFast b1 b2 | _ => false
  | .symAddr s1 a1 => match b with | .symAddr s2 a2 => Nat.beq s1 s2 && arm64IntEqFast a1 a2 | _ => false
  | .allocaAddr s1 o1 => match b with | .allocaAddr s2 o2 => Nat.beq s1 s2 && arm64IntEqFast o1 o2 | _ => false
  | .tlsBase => match b with | .tlsBase => true | _ => false
  | .bin o1 w1 => match b with | .bin o2 w2 => arm64BinOpEq o1 o2 && arm64WEq w1 w2 | _ => false
  | .un o1 w1 => match b with | .un o2 w2 => arm64UnOpEq o1 o2 && arm64WEq w1 w2 | _ => false
  | .adc w1 => match b with | .adc w2 => arm64WEq w1 w2 | _ => false
  | .adcCarry w1 => match b with | .adcCarry w2 => arm64WEq w1 w2 | _ => false
  | .adcOvf w1 => match b with | .adcOvf w2 => arm64WEq w1 w2 | _ => false
  | .sbb w1 => match b with | .sbb w2 => arm64WEq w1 w2 | _ => false
  | .sbbBorrow w1 => match b with | .sbbBorrow w2 => arm64WEq w1 w2 | _ => false
  | .sbbOvf w1 => match b with | .sbbOvf w2 => arm64WEq w1 w2 | _ => false
  | .cmp p1 w1 => match b with | .cmp p2 w2 => arm64CmpPredEq p1 p2 && arm64WEq w1 w2 | _ => false
  | .ovf p1 w1 => match b with | .ovf p2 w2 => arm64OvfPredEq p1 p2 && arm64WEq w1 w2 | _ => false
  | .zext s1 d1 => match b with | .zext s2 d2 => arm64WEq s1 s2 && arm64WEq d1 d2 | _ => false
  | .sext s1 d1 => match b with | .sext s2 d2 => arm64WEq s1 s2 && arm64WEq d1 d2 | _ => false
  | .trunc s1 d1 => match b with | .trunc s2 d2 => arm64WEq s1 s2 && arm64WEq d1 d2 | _ => false
  | .insertBits w1 l1 n1 => match b with
      | .insertBits w2 l2 n2 => arm64WEq w1 w2 && Nat.beq l1 l2 && Nat.beq n1 n2 | _ => false
  | .insertLane128 l1 n1 => match b with
      | .insertLane128 l2 n2 => Nat.beq l1 l2 && Nat.beq n1 n2 | _ => false
  | .parity8 => match b with | .parity8 => true | _ => false
  | .select t1 => match b with | .select t2 => arm64TyEq t1 t2 | _ => false
  | .boolNot => match b with | .boolNot => true | _ => false
  | .boolAnd => match b with | .boolAnd => true | _ => false
  | .boolOr => match b with | .boolOr => true | _ => false
  | .boolXor => match b with | .boolXor => true | _ => false

@[expose] def arm64OpEq : Op → Op → Bool
  | .pure p1 a1, .pure p2 a2 => arm64CorePureOpEq p1 p2 && arm64NatListEq a1 a2
  | .undef t1, .undef t2 => arm64TyEq t1 t2
  | .assert c1, .assert c2 => Nat.beq c1 c2
  | .load w1 a1, .load w2 a2 => arm64MemWEq w1 w2 && Nat.beq a1 a2
  | .store w1 a1 v1, .store w2 a2 v2 => arm64MemWEq w1 w2 && Nat.beq a1 a2 && Nat.beq v1 v2
  | .loadAtm w1 o1 a1, .loadAtm w2 o2 a2 =>
      arm64MemWEq w1 w2 && arm64AtomOrdEq o1 o2 && Nat.beq a1 a2
  | .storeAtm w1 o1 a1 v1, .storeAtm w2 o2 a2 v2 =>
      arm64MemWEq w1 w2 && arm64AtomOrdEq o1 o2 && Nat.beq a1 a2 && Nat.beq v1 v2
  | .rmwAtm r1 w1 o1 a1 v1, .rmwAtm r2 w2 o2 a2 v2 =>
      arm64RmwOpEq r1 r2 && arm64MemWEq w1 w2 && arm64AtomOrdEq o1 o2 && Nat.beq a1 a2 && Nat.beq v1 v2
  | .casAtm w1 s1 f1 a1 e1 d1, .casAtm w2 s2 f2 a2 e2 d2 =>
      arm64MemWEq w1 w2 && arm64AtomOrdEq s1 s2 && arm64AtomOrdEq f1 f2 &&
      Nat.beq a1 a2 && Nat.beq e1 e2 && Nat.beq d1 d2
  | .loadExcl w1 o1 a1, .loadExcl w2 o2 a2 =>
      arm64MemWEq w1 w2 && arm64AtomOrdEq o1 o2 && Nat.beq a1 a2
  | .storeExcl w1 o1 a1 v1, .storeExcl w2 o2 a2 v2 =>
      arm64MemWEq w1 w2 && arm64AtomOrdEq o1 o2 && Nat.beq a1 a2 && Nat.beq v1 v2
  | .call s1 c1 a1, .call s2 c2 a2 => Nat.beq s1 s2 && Nat.beq c1 c2 && arm64NatListEq a1 a2
  | .callInd t1 c1 a1, .callInd t2 c2 a2 => Nat.beq t1 t2 && Nat.beq c1 c2 && arm64NatListEq a1 a2
  | .syscall n1 a1, .syscall n2 a2 => Nat.beq n1 n2 && arm64NatListEq a1 a2
  | .isaRaw i1 a1, .isaRaw i2 a2 => (i1 == i2) && arm64NatListEq a1 a2
  | _, _ => false

@[expose] def arm64OpsEq : List Op → List Op → Bool
  | [], [] => true
  | x :: xs, y :: ys => arm64OpEq x y && arm64OpsEq xs ys
  | _, _ => false

@[simp] theorem arm64WEq_iff (a b : W) : arm64WEq a b = true ↔ a = b := by
  cases a <;> cases b <;> decide

@[simp] theorem arm64MemWEq_iff (a b : MemW) : arm64MemWEq a b = true ↔ a = b := by
  cases a <;> cases b <;> decide

private theorem arm64TyEq_iff (a b : Ty) : arm64TyEq a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [arm64TyEq, arm64WEq_iff]

private theorem arm64BinOpEq_iff (a b : BinOp) : arm64BinOpEq a b = true ↔ a = b := by
  cases a <;> cases b <;> decide

private theorem arm64UnOpEq_iff (a b : UnOp) : arm64UnOpEq a b = true ↔ a = b := by
  cases a <;> cases b <;> decide

private theorem arm64CmpPredEq_iff (a b : CmpPred) : arm64CmpPredEq a b = true ↔ a = b := by
  cases a <;> cases b <;> decide

private theorem arm64OvfPredEq_iff (a b : OvfPred) : arm64OvfPredEq a b = true ↔ a = b := by
  cases a <;> cases b <;> decide

private theorem arm64AtomOrdEq_iff (a b : AtomOrd) : arm64AtomOrdEq a b = true ↔ a = b := by
  cases a <;> cases b <;> decide

private theorem arm64RmwOpEq_iff (a b : RmwOp) : arm64RmwOpEq a b = true ↔ a = b := by
  cases a <;> cases b <;> decide

private theorem arm64BoolEqFast_iff (a b : Bool) : arm64BoolEqFast a b = true ↔ a = b := by
  cases a <;> cases b <;> decide

private theorem arm64IntEqFast_iff (a b : Int) : arm64IntEqFast a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [arm64IntEqFast, Nat.beq_eq] <;> omega

private theorem arm64BvEqFast_iff {n : Nat} (a b : BitVec n) :
    arm64BvEqFast a b = true ↔ a = b := by
  simp only [arm64BvEqFast, Nat.beq_eq]
  exact ⟨fun h => BitVec.eq_of_toFin_eq (Fin.ext h), fun h => h ▸ rfl⟩

private theorem arm64NatListEq_iff : ∀ (xs ys : List Nat), arm64NatListEq xs ys = true ↔ xs = ys
  | [], [] => by simp [arm64NatListEq]
  | x :: xs, y :: ys => by simp [arm64NatListEq, Nat.beq_eq, arm64NatListEq_iff xs ys]
  | [], _ :: _ => by simp [arm64NatListEq]
  | _ :: _, [] => by simp [arm64NatListEq]

private theorem arm64CorePureOpEq_refl (a : CorePureOp) : arm64CorePureOpEq a a = true := by
  cases a with
  | const w v => cases w <;> simp [arm64CorePureOpEq, arm64BvEqFast_iff]
  | _ =>
      simp [arm64CorePureOpEq, arm64WEq_iff, arm64BinOpEq_iff, arm64UnOpEq_iff,
        arm64CmpPredEq_iff, arm64OvfPredEq_iff, arm64TyEq_iff,
        arm64BvEqFast_iff, arm64BoolEqFast_iff, arm64IntEqFast_iff]

private theorem arm64CorePureOpEq_eq {a b : CorePureOp} (h : arm64CorePureOpEq a b = true) :
    a = b := by
  cases a with
  | const w1 v1 =>
      cases b with
      | const w2 v2 =>
          cases w1 <;> cases w2 <;> simp [arm64CorePureOpEq, arm64BvEqFast_iff] at h <;> subst h <;> rfl
      | _ => simp [arm64CorePureOpEq] at h
  | _ =>
      cases b <;>
        simp [arm64CorePureOpEq, arm64WEq_iff, arm64BinOpEq_iff, arm64UnOpEq_iff,
          arm64CmpPredEq_iff, arm64OvfPredEq_iff, arm64TyEq_iff,
          arm64BvEqFast_iff, arm64BoolEqFast_iff, arm64IntEqFast_iff, Nat.beq_eq, and_assoc] at h ⊢ <;>
        exact h

private theorem arm64CorePureOpEq_iff (a b : CorePureOp) :
    arm64CorePureOpEq a b = true ↔ a = b :=
  ⟨arm64CorePureOpEq_eq, fun h => h ▸ arm64CorePureOpEq_refl a⟩

@[simp] theorem arm64OpEq_iff (a b : Op) : arm64OpEq a b = true ↔ a = b := by
  cases a <;> cases b <;>
    simp [arm64OpEq, arm64CorePureOpEq_iff, arm64NatListEq_iff, arm64TyEq_iff,
      arm64MemWEq_iff, arm64AtomOrdEq_iff, arm64RmwOpEq_iff, Nat.beq_eq, and_assoc]

@[simp] theorem arm64OpsEq_iff : ∀ (xs ys : List Op), arm64OpsEq xs ys = true ↔ xs = ys
  | [], [] => by simp [arm64OpsEq]
  | x :: xs, y :: ys => by simp [arm64OpsEq, arm64OpEq_iff, arm64OpsEq_iff xs ys]
  | [], _ :: _ => by simp [arm64OpsEq]
  | _ :: _, [] => by simp [arm64OpsEq]

/-- Eliminate `uninitBupd arm64V4Arch.logic` against `arm64L0MachineOpt.wpAtEffAt` (sound since
    `WpAtEff` satisfies both `ElimBupd` and `materialize_uninit`). -/
theorem arm64L0MachineOpt_wpAtEffAt_uninitBupd_elim {useTpidr : Bool}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc nextPc : BitVec 64} {P Q R : AtomSep.SepProp}
    (h : (P ∗ R) ⊢ (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc Q) :
    (P ∗ uninitBupd arm64V4Arch.logic R) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc Q := by
  refine AtomSep.Entails.trans (uninitBupd_frame_l arm64V4Arch.logic P R) ?_
  refine uninitBupd_elim arm64V4Arch.logic h ?_ ?_
  · unfold L0Machine.wpAtEffAt; rw [arm64L0MachineOpt_wpAtEff_eq]
    exact (AtomSep.Effects.instElimBupdWpAtEff onExit pc _).1
  · intro addr len P' hP'
    unfold L0Machine.wpAtEffAt; rw [arm64L0MachineOpt_wpAtEff_eq]
    exact AtomSep.Effects.WpAtEff.materialize_uninit addr len fun bs hLen => by
      have h' := hP' bs hLen
      unfold L0Machine.wpAtEffAt at h'
      rw [arm64L0MachineOpt_wpAtEff_eq] at h'
      exact h'

/-- Eliminate `uninitBupd arm64V4Arch.logic` against `WpAtEffMem`. -/
theorem arm64_wpAtEffMem_uninitBupd_elim
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc : BitVec 64} {Pmem : Memory → Prop}
    {P R : AtomSep.SepProp} {Q : BitVec 64 → AtomSep.SepProp}
    (h : (P ∗ R) ⊢ AtomSep.Effects.WpAtEffMem onExit pc Pmem Q) :
    (P ∗ uninitBupd arm64V4Arch.logic R) ⊢ AtomSep.Effects.WpAtEffMem onExit pc Pmem Q := by
  refine AtomSep.Entails.trans (uninitBupd_frame_l arm64V4Arch.logic P R) ?_
  exact uninitBupd_elim arm64V4Arch.logic h AtomSep.Effects.WpAtEffMem.bupd
    fun addr len P' hP' => AtomSep.Effects.WpAtEffMem.materialize_uninit addr len hP'

/-- Eliminate an erased `wpOp arm64V4Arch lm ... (.load w addrVar) env k` directly into
    `WpAtEffMem`, observing `MemReadOk m ea bs` and discharging the `ptsTo` wand immediately
    (supporting multi-load instructions like `LDP`/`LD2`/`LD3`/`LD4` across arbitrary `uninitBupd`
    updates between loads). -/
theorem arm64_wpAtEffMem_elim_wpOp_load (lm : LeakModel) [hErased : IsErasedLeakModel lm]
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc : BitVec 64} {Pmem : Memory → Prop}
    {P : AtomSep.SepProp} {Q : BitVec 64 → AtomSep.SepProp}
    (w : MemW) (addrVar : VarId) (ea : BitVec 64) (env : List Val)
    (k : List Val → AtomSep.SepProp) (hEa : envGet env addrVar = .int .w64 ea)
    (hCont : ∀ bs : List (BitVec 8), bs.length = w.bytes →
      (P ∗ arm64V4Arch.emitLeak lm (.memRead ea w) ∗ k (Val.decodeLE w bs :: env)) ⊢
        AtomSep.Effects.WpAtEffMem onExit pc (fun m => Pmem m ∧ AtomSep.ExecAtEffMem.MemReadOk m ea bs) Q) :
    (P ∗ wpOp arm64V4Arch lm envCtx cfg ab onExit (.load w addrVar) env k) ⊢
      AtomSep.Effects.WpAtEffMem onExit pc Pmem Q := by
  rw [hErased.eq_erased]
  simp only [wpOp, hEa, Val.as64]
  refine AtomSep.Entails.trans (by sep_perm :
    (P ∗ (arm64V4Arch.emitLeak .erased (.memRead ea w) ∗ _)) ⊢
    ((P ∗ arm64V4Arch.emitLeak .erased (.memRead ea w)) ∗ _)) ?_
  refine arm64_wpAtEffMem_uninitBupd_elim ?_
  change ((P ∗ arm64V4Arch.emitLeak .erased (.memRead ea w)) ∗
    ((∃ₛ dq : AtomSep.Dfrac, ∃ₛ bs : List (BitVec 8),
        ⌜bs.length = w.bytes⌝ ∗ AtomSep.ptsTo ea dq bs ∗
        (AtomSep.ptsTo ea dq bs -∗ k (Val.decodeLE w bs :: env))) ∨ₛ
     (AtomSep.ptsToUninit ea w.bytes ∗
        ∀ₛ bs : List (BitVec 8), ⌜bs.length = w.bytes⌝ -∗
          AtomSep.ptsTo ea .full bs -∗ k (Val.decodeLE w bs :: env)))) ⊢ _
  rw [AtomSep.sepOr_sepConj_right]
  refine AtomSep.sepOr_elim ?_ ?_
  · simp only [AtomSep.sepExists_sepConj_right]
    refine AtomSep.sepExists_elim fun dq => AtomSep.sepExists_elim fun bs => ?_
    refine AtomSep.Entails.trans (by sep_perm :
      ((P ∗ arm64V4Arch.emitLeak .erased (.memRead ea w)) ∗
        (⌜bs.length = w.bytes⌝ ∗ AtomSep.ptsTo ea dq bs ∗
          (AtomSep.ptsTo ea dq bs -∗ k (Val.decodeLE w bs :: env)))) ⊢
      (⌜bs.length = w.bytes⌝ ∗
        (AtomSep.ptsTo ea dq bs ∗
          ((P ∗ arm64V4Arch.emitLeak .erased (.memRead ea w)) ∗
            (AtomSep.ptsTo ea dq bs -∗ k (Val.decodeLE w bs :: env)))))) ?_
    refine AtomSep.pure_sepConj_elim_left fun hLen => ?_
    refine AtomSep.Entails.trans (AtomSep.sepConj_mono_right _ ?_)
      AtomSep.Effects.WpAtEffMem.observe_ptsTo
    refine AtomSep.sepImp_intro ?_
    refine AtomSep.Entails.trans (by sep_perm :
      (((P ∗ arm64V4Arch.emitLeak .erased (.memRead ea w)) ∗
        (AtomSep.ptsTo ea dq bs -∗ k (Val.decodeLE w bs :: env))) ∗ AtomSep.ptsTo ea dq bs) ⊢
      ((P ∗ arm64V4Arch.emitLeak .erased (.memRead ea w)) ∗
        ((AtomSep.ptsTo ea dq bs -∗ k (Val.decodeLE w bs :: env)) ∗ AtomSep.ptsTo ea dq bs))) ?_
    refine AtomSep.Entails.trans
      (AtomSep.sepConj_mono_right _ (AtomSep.sepImp_mp _ _)) ?_
    have hC := hCont bs hLen
    rw [hErased.eq_erased] at hC
    exact AtomSep.Entails.trans (by sep_perm) hC
  · refine AtomSep.Entails.trans (by sep_perm :
      ((P ∗ arm64V4Arch.emitLeak .erased (.memRead ea w)) ∗
        (AtomSep.ptsToUninit ea w.bytes ∗
          ∀ₛ bs : List (BitVec 8), ⌜bs.length = w.bytes⌝ -∗
            AtomSep.ptsTo ea .full bs -∗ k (Val.decodeLE w bs :: env))) ⊢
      (AtomSep.ptsToUninit ea w.bytes ∗
        ((P ∗ arm64V4Arch.emitLeak .erased (.memRead ea w)) ∗
          ∀ₛ bs : List (BitVec 8), ⌜bs.length = w.bytes⌝ -∗
            AtomSep.ptsTo ea .full bs -∗ k (Val.decodeLE w bs :: env)))) ?_
    refine AtomSep.Effects.WpAtEffMem.materialize_uninit ea w.bytes fun bs hLen => ?_
    refine AtomSep.Entails.trans (AtomSep.sepConj_mono_right _ ?_)
      AtomSep.Effects.WpAtEffMem.observe_ptsTo
    refine AtomSep.sepImp_intro ?_
    have hSpec :
        (∀ₛ bs' : List (BitVec 8), ⌜bs'.length = w.bytes⌝ -∗
          AtomSep.ptsTo ea .full bs' -∗ k (Val.decodeLE w bs' :: env)) ⊢
        (AtomSep.ptsTo ea .full bs -∗ k (Val.decodeLE w bs :: env)) := by
      refine AtomSep.Entails.trans (AtomSep.sepForall_elim _ bs) ?_
      refine AtomSep.Entails.trans (AtomSep.pure_sepConj_intro_right hLen (AtomSep.Entails.refl _)) ?_
      exact AtomSep.sepImp_mp _ _
    refine AtomSep.Entails.trans (by sep_perm :
      (((P ∗ arm64V4Arch.emitLeak .erased (.memRead ea w)) ∗
        ∀ₛ bs' : List (BitVec 8), ⌜bs'.length = w.bytes⌝ -∗
          AtomSep.ptsTo ea .full bs' -∗ k (Val.decodeLE w bs' :: env)) ∗ AtomSep.ptsTo ea .full bs) ⊢
      ((P ∗ arm64V4Arch.emitLeak .erased (.memRead ea w)) ∗
        ((∀ₛ bs' : List (BitVec 8), ⌜bs'.length = w.bytes⌝ -∗
          AtomSep.ptsTo ea .full bs' -∗ k (Val.decodeLE w bs' :: env)) ∗ AtomSep.ptsTo ea .full bs))) ?_
    refine AtomSep.Entails.trans
      (AtomSep.sepConj_mono_right _ (AtomSep.Entails.trans (AtomSep.sepConj_mono_left _ hSpec) (AtomSep.sepImp_mp _ _))) ?_
    have hC := hCont bs hLen
    rw [hErased.eq_erased] at hC
    exact AtomSep.Entails.trans (by sep_perm) hC

end

end ProofLib.Arm64.V4
