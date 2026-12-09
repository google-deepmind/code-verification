/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import BugInjection.Proofs.Spec.CliExec.FastState
public import BugInjection.Proofs.Spec.CliExec.PlacedExecCore
public import BugInjection.Proofs.Spec.CliExec.Reloc.Types

/-!
# Structural Equality & OS-State Preservation (`Reloc.StateEq`)

Provides:
- Structural equality checker `relocStateEq` on `RelocState` with soundness theorem `relocStateEq_eq`,
  used to detect branch reconvergence after `cbz` forks.
- Fast memory-free equality `relocStateEqNoMem` + `SameHeavyState` / `ExtSameHeavyState` for
  O(1) read-only reconvergence checks.
- Universal OS-state preservation `execInstPure_os_eq` across every non-syscall instruction.
-/

namespace BugInjection.Proofs.Spec.CliExec.Reloc.StateEq

public section

set_option autoImplicit false

open Arm64 (
  CpuState ExecStatus Instr Memory PState Reg State Width execAddSubCarry execAddSubExt
  execAddSubImm execAddSubShift execBitfield execCondCompare execCondSelect execDataProc1
  execDataProc2 execDataProc3 execInstPure execLogicalImm execLogicalShift execMoveWide
)
open Symbolic.BugInjection.Proofs.CliExec.FastFs (assocLookup)
open Symbolic.BugInjection.Proofs.CliExec.FastState (FastState)
open BugInjection.Proofs.Spec.CliExec.Reloc.Types (
  RelocAgrees RelocState getMemByteTag
)

/-! ## Structural Equality on `RelocState` -/

/-- True iff `inst` cannot mutate memory, provenance memory tags, mmap regions, filesystem, `brk`,
`physMemAvail`, or the I/O trace under `relocEvalInst`. Guards bounded `cbz` reconvergence
(`tryJoinLoop`, `tryJoinLoopAbortSig`) so equality checks never traverse `FastMem` / `MemTags`
radix trees in the Lean kernel. -/
@[expose] def isReadOnlyRelocInst : Instr → Bool
  | .system _ _
  | .str _ _ _
  | .stp _ _ _ _
  | .strSimd _ _ _
  | .stpSimd _ _ _ _
  | .ldarStlr _ false _ _
  | .stxr _ _ _ _ _
  | .cas _ _ _ _ _ _
  | .atomicRmw _ _ _ _ _ _ _
  | .dcZva _
  | .simdLdSt1Single _ _ _ _ _ _ _ _ _
  | .simdLdSt1Multi _ _ _ _ _ _ _ _
  | .simdLdStMulti _ _ _ _ _ _ _ _
  | .simdLd1r _ _ _ _ _ _ => false
  | _ => true

/-- Fast structural equality checker on `RelocState` omitting heavy memory/tag/OS-log fields
(`fs.mem`, `rm.memTags`, `rm.regions`, `rm.nextCanonBase`, `fs.fs`, `fs.brkStart`, `fs.brk`,
`fs.physMemAvail`, `fs.trace`), sound when both states satisfy `SameHeavyState`. -/
@[expose] def relocStateEqNoMem (a b : RelocState) : Bool :=
  decide (a.fs.pc = b.fs.pc) &&
  decide (a.fs.sp = b.fs.sp) &&
  decide (a.fs.pstate = b.fs.pstate) &&
  decide (a.fs.regs.gprs = b.fs.regs.gprs) &&
  decide (a.fs.regs.vregs = b.fs.regs.vregs) &&
  decide (a.rm.gprTags = b.rm.gprTags) &&
  decide (a.rm.vregTags = b.rm.vregTags) &&
  decide (a.fs.tpidrEl0 = b.fs.tpidrEl0) &&
  decide (a.fs.fpsr = b.fs.fpsr) &&
  decide (a.fs.exclFails = b.fs.exclFails) &&
  decide (a.fs.status = b.fs.status) &&
  decide (a.fs.sigAltStack = b.fs.sigAltStack)

/-- Structural equality on all heavy memory/tag/OS-log fields omitted by `relocStateEqNoMem`. -/
abbrev SameHeavyState (a b : RelocState) : Prop :=
  a.fs.mem = b.fs.mem ∧
  a.rm.memTags = b.rm.memTags ∧
  a.rm.regions = b.rm.regions ∧
  a.rm.nextCanonBase = b.rm.nextCanonBase ∧
  a.fs.fs = b.fs.fs ∧
  a.fs.brkStart = b.fs.brkStart ∧
  a.fs.brk = b.fs.brk ∧
  a.fs.physMemAvail = b.fs.physMemAvail ∧
  a.fs.trace = b.fs.trace

theorem sameHeavyState_refl (a : RelocState) : SameHeavyState a a :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem sameHeavyState_symm {a b : RelocState} (h : SameHeavyState a b) : SameHeavyState b a :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.1.symm, h.2.2.2.2.1.symm,
   h.2.2.2.2.2.1.symm, h.2.2.2.2.2.2.1.symm, h.2.2.2.2.2.2.2.1.symm, h.2.2.2.2.2.2.2.2.symm⟩

theorem sameHeavyState_trans {a b c : RelocState}
    (h1 : SameHeavyState a b) (h2 : SameHeavyState b c) : SameHeavyState a c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1, h1.2.2.2.1.trans h2.2.2.2.1,
   h1.2.2.2.2.1.trans h2.2.2.2.2.1, h1.2.2.2.2.2.1.trans h2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.2.2.trans h2.2.2.2.2.2.2.2.2⟩

/-- Extensional equality on all heavy memory/tag/OS-log fields omitted by `relocStateEqNoMem`. -/
abbrev ExtSameHeavyState (a b : RelocState) : Prop :=
  (∀ addr, a.fs.mem.cellAt addr = b.fs.mem.cellAt addr) ∧
  (∀ addr, getMemByteTag a.rm.memTags addr = getMemByteTag b.rm.memTags addr) ∧
  a.rm.regions = b.rm.regions ∧
  a.rm.nextCanonBase = b.rm.nextCanonBase ∧
  (∀ q, q.isEmpty = false → (assocLookup q a.fs.fs.entries).join = (assocLookup q b.fs.fs.entries).join) ∧
  a.fs.fs.stdin = b.fs.fs.stdin ∧
  (∀ fd, (assocLookup fd a.fs.fs.fds).join = (assocLookup fd b.fs.fs.fds).join) ∧
  a.fs.brkStart = b.fs.brkStart ∧
  a.fs.brk = b.fs.brk ∧
  a.fs.physMemAvail = b.fs.physMemAvail ∧
  a.fs.trace = b.fs.trace

theorem extSameHeavyState_refl (a : RelocState) : ExtSameHeavyState a a :=
  ⟨fun _ => rfl, fun _ => rfl, rfl, rfl, fun _ _ => rfl, rfl, fun _ => rfl, rfl, rfl, rfl, rfl⟩

theorem extSameHeavyState_symm {a b : RelocState} (h : ExtSameHeavyState a b) :
    ExtSameHeavyState b a :=
  ⟨fun addr => (h.1 addr).symm, fun addr => (h.2.1 addr).symm, h.2.2.1.symm, h.2.2.2.1.symm,
   fun q hq => (h.2.2.2.2.1 q hq).symm, h.2.2.2.2.2.1.symm, fun fd => (h.2.2.2.2.2.2.1 fd).symm,
   h.2.2.2.2.2.2.2.1.symm, h.2.2.2.2.2.2.2.2.1.symm, h.2.2.2.2.2.2.2.2.2.1.symm,
   h.2.2.2.2.2.2.2.2.2.2.symm⟩

theorem extSameHeavyState_trans {a b c : RelocState}
    (h1 : ExtSameHeavyState a b) (h2 : ExtSameHeavyState b c) : ExtSameHeavyState a c :=
  ⟨fun addr => (h1.1 addr).trans (h2.1 addr),
   fun addr => (h1.2.1 addr).trans (h2.2.1 addr),
   h1.2.2.1.trans h2.2.2.1,
   h1.2.2.2.1.trans h2.2.2.2.1,
   fun q hq => (h1.2.2.2.2.1 q hq).trans (h2.2.2.2.2.1 q hq),
   h1.2.2.2.2.2.1.trans h2.2.2.2.2.2.1,
   fun fd => (h1.2.2.2.2.2.2.1 fd).trans (h2.2.2.2.2.2.2.1 fd),
   h1.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.2.2.2.2.trans h2.2.2.2.2.2.2.2.2.2.2⟩

theorem extSameHeavyState_of_sameHeavy {a b : RelocState} (h : SameHeavyState a b) :
    ExtSameHeavyState a b :=
  ⟨fun addr => congrArg (fun m => m.cellAt addr) h.1,
   fun addr => congrArg (fun mt => getMemByteTag mt addr) h.2.1,
   h.2.2.1, h.2.2.2.1,
   fun q _ => congrArg (fun f => (assocLookup q f.entries).join) h.2.2.2.2.1,
   congrArg (·.stdin) h.2.2.2.2.1,
   fun fd => congrArg (fun f => (assocLookup fd f.fds).join) h.2.2.2.2.1,
   h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩

/-- Transfer `RelocAgrees` across two states satisfying `ExtSameHeavyState` and
`relocStateEqNoMem a b = true`. -/
theorem relocAgrees_of_extSameHeavy_eqNoMem {a b : RelocState} {env : Nat → BitVec 64} {s : State}
    (hh : ExtSameHeavyState a b) (heq : relocStateEqNoMem a b = true)
    (hag : RelocAgrees a env s) : RelocAgrees b env s := by
  rcases a with ⟨⟨⟨g1, v1⟩, sp1, pc1, ps1, m1, tp1, fp1, bs1, bk1, ph1, fs1, ex1, tr1, st1, sg1⟩,
    ⟨gt1, vt1, mt1, rg1, nb1⟩⟩
  rcases b with ⟨⟨⟨g2, v2⟩, sp2, pc2, ps2, m2, tp2, fp2, bs2, bk2, ph2, fs2, ex2, tr2, st2, sg2⟩,
    ⟨gt2, vt2, mt2, rg2, nb2⟩⟩
  rcases hh with ⟨hcell, hmt, hrg, hnb, hent, hstdin, hfd, hbs, hbk, hph, htr⟩
  simp only [relocStateEqNoMem, Bool.and_eq_true, decide_eq_true_eq] at heq
  rcases heq with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hpc, hsp⟩, hps⟩, hgpr⟩, hvreg⟩, hgt⟩, hvt⟩, htp⟩, hfp⟩, hex⟩, hst⟩, hsg⟩
  dsimp only at hcell hmt hrg hnb hent hstdin hfd hbs hbk hph htr hpc hsp hps hgpr hvreg hgt hvt htp hfp hex hst hsg
  subst hrg hnb hbs hbk hph htr hpc hsp hps hgpr hvreg hgt hvt htp hfp hex hst hsg
  refine {
    regionsValid := hag.regionsValid
    envValid := {
      bounds := hag.envValid.bounds
      live_disjoint := hag.envValid.live_disjoint
      disjoint_base := fun r hr hlive off hoff hlt => by
        rw [← hcell]
        exact hag.envValid.disjoint_base r hr hlive off hoff hlt
    }
    canonValid := {
      live_mapped_rw := fun r hr hlive off hoff => by
        rw [← hcell]
        exact hag.canonValid.live_mapped_rw r hr hlive off hoff
      upper_only_live := fun addr hge hne => by
        rw [← hcell] at hne
        exact hag.canonValid.upper_only_live addr hge hne
    }
    memAgrees := {
      live_region := fun r hr hlive off hoff => by
        rw [← hcell, ← hmt]
        exact hag.memAgrees.live_region r hr hlive off hoff
      non_region_base := fun addr hnr hlt => by
        rw [← hcell, ← hmt]
        exact hag.memAgrees.non_region_base addr hnr hlt
      non_region_upper := hag.memAgrees.non_region_upper
    }
    gprAgrees := hag.gprAgrees
    vregAgrees := hag.vregAgrees
    sp := hag.sp
    pc := hag.pc
    pstate := hag.pstate
    tpidrEl0 := hag.tpidrEl0
    fpsr := hag.fpsr
    brkStart := hag.brkStart
    brk := hag.brk
    physMemAvail := hag.physMemAvail
    fs := ⟨fun q hq => (hent q hq).symm.trans (hag.fs.1 q hq),
           hstdin.symm.trans hag.fs.2.1,
           fun fd => (hfd fd).symm.trans (hag.fs.2.2 fd)⟩
    exclFails := hag.exclFails
    trace := hag.trace
    status := hag.status
    sigAltStack := hag.sigAltStack
  }

/-- Soundness of `relocStateEqNoMem` under `SameHeavyState`. -/
theorem relocStateEqNoMem_eq {a b : RelocState}
    (hh : SameHeavyState a b) (h : relocStateEqNoMem a b = true) : a = b := by
  rcases a with ⟨⟨⟨g1, v1⟩, sp1, pc1, ps1, m1, tp1, fp1, bs1, bk1, ph1, fs1, ex1, tr1, st1, sg1⟩,
    ⟨gt1, vt1, mt1, rg1, nb1⟩⟩
  rcases b with ⟨⟨⟨g2, v2⟩, sp2, pc2, ps2, m2, tp2, fp2, bs2, bk2, ph2, fs2, ex2, tr2, st2, sg2⟩,
    ⟨gt2, vt2, mt2, rg2, nb2⟩⟩
  rcases hh with ⟨hm, hmt, hrg, hnb, hfs, hbs, hbk, hph, htr⟩
  simp only [relocStateEqNoMem, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩
  dsimp only at hm hmt hrg hnb hfs hbs hbk hph htr h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  subst hm hmt hrg hnb hfs hbs hbk hph htr h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  rfl

/-- Structural equality checker on `RelocState` (checks PC/SP/flags/GPRs/VRegs first for fast
rejection during bounded `cbz` reconvergence). -/
@[expose] def relocStateEq (a b : RelocState) : Bool :=
  decide (a.fs.pc = b.fs.pc) &&
  decide (a.fs.sp = b.fs.sp) &&
  decide (a.fs.pstate = b.fs.pstate) &&
  decide (a.fs.regs.gprs = b.fs.regs.gprs) &&
  decide (a.fs.regs.vregs = b.fs.regs.vregs) &&
  decide (a.rm.gprTags = b.rm.gprTags) &&
  decide (a.rm.vregTags = b.rm.vregTags) &&
  decide (a.fs.mem = b.fs.mem) &&
  decide (a.rm.memTags = b.rm.memTags) &&
  decide (a.rm.regions = b.rm.regions) &&
  decide (a.rm.nextCanonBase = b.rm.nextCanonBase) &&
  decide (a.fs.tpidrEl0 = b.fs.tpidrEl0) &&
  decide (a.fs.fpsr = b.fs.fpsr) &&
  decide (a.fs.brkStart = b.fs.brkStart) &&
  decide (a.fs.brk = b.fs.brk) &&
  decide (a.fs.physMemAvail = b.fs.physMemAvail) &&
  decide (a.fs.fs.entries = b.fs.fs.entries) &&
  decide (a.fs.fs.stdin = b.fs.fs.stdin) &&
  decide (a.fs.fs.fds = b.fs.fs.fds) &&
  decide (a.fs.exclFails = b.fs.exclFails) &&
  decide (a.fs.trace = b.fs.trace) &&
  decide (a.fs.status = b.fs.status) &&
  decide (a.fs.sigAltStack = b.fs.sigAltStack)

/-- Soundness of `relocStateEq`: `relocStateEq a b = true` implies propositional equality `a = b`. -/
theorem relocStateEq_eq {a b : RelocState} (h : relocStateEq a b = true) : a = b := by
  rcases a with ⟨⟨⟨g1, v1⟩, sp1, pc1, ps1, m1, tp1, fp1, bs1, bk1, ph1, ⟨e1, si1, fd1⟩, ex1, tr1, st1, sg1⟩,
    ⟨gt1, vt1, mt1, rg1, nb1⟩⟩
  rcases b with ⟨⟨⟨g2, v2⟩, sp2, pc2, ps2, m2, tp2, fp2, bs2, bk2, ph2, ⟨e2, si2, fd2⟩, ex2, tr2, st2, sg2⟩,
    ⟨gt2, vt2, mt2, rg2, nb2⟩⟩
  simp only [relocStateEq, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩,
    h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, h23⟩
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23
  rfl

/-! ## Universal OS-State Preservation Across `Arm64.execInstPure` -/

private theorem os_writeReg64 (s : State) (r : Reg) (v : BitVec 64) : (s.writeReg64 r v).os = s.os := by cases r <;> rfl
private theorem os_writeReg32 (s : State) (r : Reg) (v : BitVec 32) : (s.writeReg32 r v).os = s.os := by cases r <;> rfl
private theorem os_writeReg (s : State) (w : Width) (r : Reg) (v : BitVec 64) : (s.writeReg w r v).os = s.os := by cases w <;> simp [CpuState.writeReg, os_writeReg64]
private theorem os_writeVReg128 (s : State) (i : BitVec 5) (v : BitVec 128) : (s.writeVReg128 i v).os = s.os := rfl
private theorem os_writeVReg64 (s : State) (i : BitVec 5) (v : BitVec 64) : (s.writeVReg64 i v).os = s.os := rfl
private theorem os_writeVReg32 (s : State) (i : BitVec 5) (v : BitVec 32) : (s.writeVReg32 i v).os = s.os := rfl
private theorem os_setPC (s : State) (pc : BitVec 64) : (s.setPC pc).os = s.os := rfl
private theorem os_advancePC (s : State) : s.advancePC.os = s.os := rfl
private theorem os_setPState (s : State) (ps : PState) : (s.setPState ps).os = s.os := rfl
private theorem os_setMem (s : State) (m : Memory) : (s.setMem m).os = s.os := rfl
private theorem os_setFpsr (s : State) (f : BitVec 32) : (s.setFpsr f).os = s.os := rfl
private theorem os_orFpsr (s : State) (f : BitVec 32) : (s.orFpsr f).os = s.os := rfl
private theorem os_setDit (s : State) (d : Bool) : (s.setDit d).os = s.os := rfl
private theorem os_setStatus (s : State) (st : ExecStatus) : (s.setStatus st).os = s.os := rfl
private theorem os_stepExclOracle (s : State) : s.stepExclOracle.os = s.os := rfl
private theorem os_applySimdResult (s : State) (rd : BitVec 5) (r : Except String (BitVec 128)) :
    (Arm64.applySimdResult s rd r).os = s.os := by cases r <;> rfl
private theorem os_applySimdSatResult (s : State) (rd : BitVec 5) (r : Except String (BitVec 128))
    (sat : Option (BitVec 32)) : (Arm64.applySimdSatResult s rd r sat).os = s.os := by
  cases r with
  | error _ => rfl
  | ok _ => cases sat <;> rfl
private theorem os_simdLoadRegs (sz : Arm64.SimdMemSize) (m : Memory) :
    ∀ (n : Nat) (vt : BitVec 5) (ea : BitVec 64) (s : State),
      (Arm64.simdLoadRegs sz m n vt ea s).os = s.os
  | 0, _, _, _ => rfl
  | n + 1, vt, ea, s => by
    unfold Arm64.simdLoadRegs
    rw [os_simdLoadRegs sz m n (vt + 1#5) (ea + BitVec.ofNat 64 sz.bytes)]
    cases sz <;> rfl
private theorem os_ite_eq {c : Prop} [Decidable c] (a b : State) :
    (if c then a else b).os = if c then a.os else b.os := by
  split <;> rfl

/-- Every non-syscall `Arm64.execInstPure` step leaves the Linux `os` substate (including
`sigMask`, `sigPending`, and `sigActions`) completely unchanged. -/
theorem execInstPure_os_eq (inst : Instr) (s : State) :
    (execInstPure inst s).os = s.os := by
  cases inst with
  | addSubImm _ _ _ _ _ _ | addSubShift _ _ _ _ _ _ _ | addSubExt _ _ _ _ _ _ _
  | addSubCarry _ _ _ _ _ | logicalImm _ _ _ _ _ | logicalShift _ _ _ _ _ _ _
  | moveWide _ _ _ _ _ | bitfield _ _ _ _ _ _ | condSelect _ _ _ _ _ _
  | condCompareReg _ _ _ _ _ _ | condCompareImm _ _ _ _ _ _
  | dataProc1 _ _ _ _ | dataProc2 _ _ _ _ _ | dataProc3 _ _ _ _ _ _ =>
    simp only [execInstPure, execAddSubImm, execAddSubShift, execAddSubExt, execAddSubCarry,
      execLogicalImm, execLogicalShift, execMoveWide, execBitfield, execCondSelect,
      execCondCompare, execDataProc1, execDataProc2, execDataProc3, os_ite_eq,
      os_advancePC, os_writeReg, os_setPState]
    all_goals repeat (first | rfl | split)
  | aes op _ _ => cases op <;> rfl
  | _ =>
    simp only [execInstPure, os_ite_eq, os_advancePC, os_setPC, os_writeReg64, os_writeReg32,
      os_writeReg, os_writeVReg128, os_writeVReg64, os_writeVReg32, os_setPState, os_setMem,
      os_setFpsr, os_orFpsr, os_setDit, os_setStatus, os_stepExclOracle, os_applySimdResult,
      os_applySimdSatResult, os_simdLoadRegs, ite_self]
    all_goals repeat (first | rfl | split | simp only [os_applySimdSatResult])

end

end BugInjection.Proofs.Spec.CliExec.Reloc.StateEq
