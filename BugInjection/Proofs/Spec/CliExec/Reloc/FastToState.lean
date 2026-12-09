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
import BugInjection.Proofs.Spec.CliExec.FastEvalAlu
import BugInjection.Proofs.Spec.CliExec.FastEvalScalar
import BugInjection.Proofs.Spec.CliExec.FastEvalSimd
import BugInjection.Proofs.Spec.CliExec.FastEvalCryptoSimd
import BugInjection.Proofs.Spec.CliExec.FastEval
import BugInjection.Proofs.Spec.CliExec.SyscallSoundnessPlaced

/-!
# Canonical `FastState.toState` Lifting & Pure-Concrete Instruction Soundness (`Reloc.FastToState`)

Constructs the canonical `Arm64.State` witnessing any `FastState` (`FastState.toState`,
`FastState.toState_agrees`), characterizes when all inputs read by a pure (non-memory, non-syscall)
instruction have `.concrete` provenance tags (`instInputsConcrete`) together with the destination
tag update (`clearInstDestTags`), and proves `relocEvalPureConcrete_sound`.
-/

namespace BugInjection.Proofs.Spec.CliExec.Reloc.FastToState

public section

set_option autoImplicit false

open Arm64 (
  AesOp BitfieldOp CpuState ExecStatus FsState Instr LinuxOsState Mem Memory
  MoveWideOp PState Program Reg RegFile State VRegFile
  applySimdResult applySimdSatResult execInstPure
)
open Symbolic.BugInjection.Proofs.CliExec.FastFs (assocLookup)
open Symbolic.BugInjection.Proofs.CliExec.FastState (FastState)
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecCore (fastEvalInstPlaced)
open BugInjection.Proofs.Spec.CliExec.Reloc.Types (
  RelocAgrees RelocMeta RelocState RegTag VRegTag
  getGprTag getVRegTag regTag_agrees_concrete_iff setGprTag setGprTag_getGprTag_ne
  setGprTag_getGprTag_same setVRegTag setVRegTag_getVRegTag_ne setVRegTag_getVRegTag_same
  vregTag_agrees_concrete_iff
)

/-! ## Canonical `Arm64.State` Realization of `FastState` -/

/-- Canonical `Arm64.State` realizing a closure-free `FastState`. -/
@[expose] def FastState.toState (fs : FastState) : State where
  regs      := { regs := fun i => fs.regs.readGpr i }
  vregs     := { regs := fun i => fs.regs.readVReg i }
  sp        := fs.sp
  pc        := fs.pc
  pstate    := fs.pstate
  mem       := { cells := fun a => fs.mem.cellAt a }
  tpidrEl0  := fs.tpidrEl0
  fpsr      := fs.fpsr
  dit       := false
  exclFails := fs.exclFails
  status    := fs.status
  os        := {
    brkStart     := fs.brkStart
    brk          := fs.brk
    fs           := {
      entries := fun q => (assocLookup q fs.fs.entries).join
      stdin   := fs.fs.stdin
      fds     := fun fd => (assocLookup fd fs.fs.fds).join
    }
    trace        := fs.trace
    sigAltStack  := fs.sigAltStack
    physMemAvail := fs.physMemAvail
  }

/-- Every `FastState` agrees extensionally with `FastState.toState fs`. -/
theorem FastState.toState_agrees (fs : FastState) : fs.Agrees (FastState.toState fs) :=
  { regs := ⟨fun _ => rfl, fun _ => rfl⟩, sp := rfl, pc := rfl, pstate := rfl,
    mem := fun _ => rfl, tpidrEl0 := rfl, fpsr := rfl, brkStart := rfl, brk := rfl,
    physMemAvail := rfl, fs := ⟨fun _ _ => rfl, rfl, fun _ => rfl⟩,
    exclFails := rfl, trace := rfl, status := rfl, sigAltStack := rfl }

/-! ## Concrete-Input Predicate and Destination-Tag Clearing for Pure Instructions -/

/-- True iff `inst` is a non-memory, non-syscall instruction supported by `fastEvalInstPlaced`
whose architectural input registers all carry `.concrete` provenance tags in `rm`. -/
@[expose] def instInputsConcrete (inst : Instr) (rm : RelocMeta) : Bool :=
  let gpr (r : Reg) : Bool := getGprTag rm r == .concrete
  let vreg (i : BitVec 5) : Bool := getVRegTag rm i == .concrete
  match inst with
  | .adr _ _ _ => true
  | .addSubImm _ _ _ rn _ _ => gpr rn
  | .logicalImm _ _ _ rn _ => gpr rn
  | .moveWide _ op rd _ _ => op != .MOVK || gpr rd
  | .bitfield _ op rd rn _ _ => gpr rn && (op != .BFM || gpr rd)
  | .extr _ _ rn rmReg _ => gpr rn && gpr rmReg
  | .logicalShift _ _ _ rn rmReg _ _ => gpr rn && gpr rmReg
  | .addSubShift _ _ _ rn rmReg _ _ => gpr rn && gpr rmReg
  | .addSubExt _ _ _ rn rmReg _ _ => gpr rn && gpr rmReg
  | .addSubCarry _ _ _ rn rmReg => gpr rn && gpr rmReg
  | .condCompareReg _ _ rn rmReg _ _ => gpr rn && gpr rmReg
  | .condCompareImm _ _ rn _ _ _ => gpr rn
  | .condSelect _ _ _ rn rmReg _ => gpr rn && gpr rmReg
  | .dataProc1 _ _ _ rn => gpr rn
  | .dataProc2 _ _ _ rn rmReg => gpr rn && gpr rmReg
  | .dataProc3 _ _ _ rn rmReg ra => gpr rn && gpr rmReg && gpr ra
  | .b _ => true
  | .bl _ => true
  | .bCond _ _ => true
  | .cbz _ _ rt _ => gpr rt
  | .tbz _ _ rt _ _ => gpr rt
  | .br rn => gpr rn
  | .blr rn => gpr rn
  | .ret rn => gpr rn
  | .nop => true
  | .hint _ => true
  | .prfm _ _ => true
  | .prfmLit _ _ => true
  | .barrier _ _ => true
  | .sysReg isRead _ rt => isRead || gpr rt
  | .aes op vd vn =>
    match op with
    | .AESE | .AESD => vreg vd && vreg vn
    | .AESMC | .AESIMC => vreg vn
  | .cryptoSha2Reg opcode rn rd => vreg rn && (opcode == 0#5 || vreg rd)
  | .cryptoSha3Reg _ rmReg rn rd => vreg rd && vreg rn && vreg rmReg
  | .cryptoSha512Reg2 rn rd => vreg rd && vreg rn
  | .cryptoSha512Reg3 opcode rmReg rn rd => vreg rn && vreg rmReg && (opcode == 3#2 || vreg rd)
  | .cryptoSha3FourReg _ rmReg ra rn _ => vreg rn && vreg rmReg && vreg ra
  | .cryptoXar rmReg _ rn _ => vreg rn && vreg rmReg
  | .fmovGprVec sf ftype rmode opcode rn rd =>
    if opcode == 0b111#3 then
      gpr (Reg.fromZRBits rn) && (!(sf && ftype == 0b10#2 && rmode == 0b01#2) || vreg rd)
    else if opcode == 0b010#3 || opcode == 0b011#3 then gpr (Reg.fromZRBits rn)
    else vreg rn
  | .fpCompare _ rmReg _ rn opcode2 => vreg rn && (opcode2.getLsbD 3 || vreg rmReg)
  | .simdImmShift q op immh _ opc rn rd =>
    if immh == 0#4 then
      let cmode := opc.extractLsb' 1 4
      let readsRd := (cmode &&& 0b1001#4) == 0b0001#4 || (cmode &&& 0b1101#4) == 0b1001#4
      !readsRd || vreg rd
    else
      let readsRd :=
        (op && (opc == 0b01000#5 || opc == 0b01010#5)) ||
        opc == 0b00010#5 || opc == 0b00110#5 ||
        (q && (opc == 0b10000#5 || opc == 0b10001#5 || opc == 0b10010#5 || opc == 0b10011#5))
      vreg rn && (!readsRd || vreg rd)
  | .simdInsDup q op _ imm4 rn rd =>
    if !op && imm4 == 0b0001#4 then gpr (Reg.fromZRBits rn)
    else if q && !op && imm4 == 0b0011#4 then gpr (Reg.fromZRBits rn) && vreg rd
    else if q && op then vreg rn && vreg rd
    else vreg rn
  | .simdThreeSame _ u size rmReg opcode rn rd =>
    let readsRd :=
      (opcode == 0b00011#5 && u && size != 0b00#2) ||
      opcode == 0b01111#5 || opcode == 0b10010#5
    vreg rn && vreg rmReg && (!readsRd || vreg rd)
  | .simdTwoRegMisc q _ _ opcode rn rd =>
    let readsRd :=
      opcode == 0b00110#5 || opcode == 0b00011#5 ||
      (q && (opcode == 0b10010#5 || opcode == 0b10100#5))
    vreg rn && (!readsRd || vreg rd)
  | .simdAcrossLanes _ _ _ _ rn _ => vreg rn
  | .simdPmull _ _ rmReg rn _ => vreg rn && vreg rmReg
  | .simdExt _ rmReg _ rn _ => vreg rn && vreg rmReg
  | .simdTbl _ rmReg len isTbx rn rd =>
    vreg rn &&
    (len.toNat < 1 || vreg (rn + 1#5)) && (len.toNat < 2 || vreg (rn + 2#5)) &&
    (len.toNat < 3 || vreg (rn + 3#5)) && vreg rmReg && (!isTbx || vreg rd)
  | .simdPermute _ _ rmReg _ rn _ => vreg rn && vreg rmReg
  | .simdThreeDiff q _ _ rmReg opcode rn rd =>
    let readsRd :=
      (q && (opcode == 4#4 || opcode == 6#4)) || opcode == 5#4 || opcode == 8#4 || opcode == 10#4
    vreg rn && vreg rmReg && (!readsRd || vreg rd)
  | .simdAddpScalar rn _ => vreg rn
  | .simdDupScalar _ rn _ => vreg rn
  | .simdShlScalar _ rn _ => vreg rn
  | _ => false

/-- Clear the provenance tag of the register(s) written by a non-memory, non-syscall instruction. -/
@[expose] def clearInstDestTags (inst : Instr) (rm : RelocMeta) : RelocMeta :=
  match inst with
  | .adr _ rd _ => setGprTag rm rd .concrete
  | .addSubImm _ _ rd _ _ _ => setGprTag rm rd .concrete
  | .logicalImm _ _ rd _ _ => setGprTag rm rd .concrete
  | .moveWide _ _ rd _ _ => setGprTag rm rd .concrete
  | .bitfield _ _ rd _ _ _ => setGprTag rm rd .concrete
  | .extr _ rd _ _ _ => setGprTag rm rd .concrete
  | .logicalShift _ _ rd _ _ _ _ => setGprTag rm rd .concrete
  | .addSubShift _ _ rd _ _ _ _ => setGprTag rm rd .concrete
  | .addSubExt _ _ rd _ _ _ _ => setGprTag rm rd .concrete
  | .addSubCarry _ _ rd _ _ => setGprTag rm rd .concrete
  | .condSelect _ _ rd _ _ _ => setGprTag rm rd .concrete
  | .dataProc1 _ _ rd _ => setGprTag rm rd .concrete
  | .dataProc2 _ _ rd _ _ => setGprTag rm rd .concrete
  | .dataProc3 _ _ rd _ _ _ => setGprTag rm rd .concrete
  | .bl _ => setGprTag rm Reg.lr .concrete
  | .blr _ => setGprTag rm Reg.lr .concrete
  | .sysReg isRead _ rt => if isRead then setGprTag rm rt .concrete else rm
  | .aes _ vd _ => setVRegTag rm vd .concrete
  | .cryptoSha2Reg _ _ rd => setVRegTag rm rd .concrete
  | .cryptoSha3Reg _ _ _ rd => setVRegTag rm rd .concrete
  | .cryptoSha512Reg2 _ rd => setVRegTag rm rd .concrete
  | .cryptoSha512Reg3 _ _ _ rd => setVRegTag rm rd .concrete
  | .cryptoSha3FourReg _ _ _ _ rd => setVRegTag rm rd .concrete
  | .cryptoXar _ _ _ rd => setVRegTag rm rd .concrete
  | .simdImmShift _ _ _ _ _ _ rd => setVRegTag rm rd .concrete
  | .simdThreeSame _ _ _ _ _ _ rd => setVRegTag rm rd .concrete
  | .simdTwoRegMisc _ _ _ _ _ rd => setVRegTag rm rd .concrete
  | .simdAcrossLanes _ _ _ _ _ rd => setVRegTag rm rd .concrete
  | .simdPmull _ _ _ _ rd => setVRegTag rm rd .concrete
  | .simdExt _ _ _ _ rd => setVRegTag rm rd .concrete
  | .simdTbl _ _ _ _ _ rd => setVRegTag rm rd .concrete
  | .simdPermute _ _ _ _ _ rd => setVRegTag rm rd .concrete
  | .simdThreeDiff _ _ _ _ _ _ rd => setVRegTag rm rd .concrete
  | .simdAddpScalar _ rd => setVRegTag rm rd .concrete
  | .simdDupScalar _ _ rd => setVRegTag rm rd .concrete
  | .simdShlScalar _ _ rd => setVRegTag rm rd .concrete
  | .fmovGprVec _ _ _ opcode _ rd =>
    if opcode == 0b111#3 || opcode == 0b010#3 || opcode == 0b011#3 then
      setVRegTag rm rd .concrete
    else setGprTag rm (Reg.fromZRBits rd) .concrete
  | .simdInsDup _ op _ imm4 _ rd =>
    if !op && (imm4 == 0b0111#4 || imm4 == 0b0101#4) then
      setGprTag rm (Reg.fromZRBits rd) .concrete
    else setVRegTag rm rd .concrete
  | _ => rm

/-! ## Private Pure-Step Synchronization & Congruence Lemmas -/

local macro "peel_ite " he:ident ", " c:term " => " t:tactic : tactic =>
  `(tactic| (by_cases h : ($c) = true; (focus simp only [h, ↓reduceIte]; $t); simp only [h, Bool.false_eq_true, ↓reduceIte] at $he:ident ⊢))

local macro "peel_none " he:ident ", " c:term : tactic =>
  `(tactic| (by_cases h : ($c) = true; (focus simp only [h, ↓reduceIte] at $he:ident; nomatch $he:ident); simp only [h, Bool.false_eq_true, ↓reduceIte] at $he:ident ⊢))

local macro "peel_congr " c:term : tactic =>
  `(tactic| (by_cases h : ($c) = true; (focus simp only [h, ↓reduceIte]); simp only [h, Bool.false_eq_true, ↓reduceIte]))

private theorem of_not_or {a b : Bool} (h : (!a || b) = true) (ha : a = true) : b = true := by
  subst ha; simpa using h

private theorem of_or_false {a b : Bool} (h : (a || b) = true) (ha : a = false) : b = true := by
  subst ha; simpa using h

private theorem setGprTag_meta_eq (rm : RelocMeta) (r : Reg) (t : RegTag) :
    (setGprTag rm r t).vregTags = rm.vregTags ∧ (setGprTag rm r t).regions = rm.regions ∧
    (setGprTag rm r t).nextCanonBase = rm.nextCanonBase ∧ (setGprTag rm r t).memTags = rm.memTags := by
  cases r with
  | gpr idx =>
    unfold setGprTag; dsimp only
    by_cases h31 : (idx == 31#5) = true
    · simp [h31]
    · simp only [h31, Bool.false_eq_true, ↓reduceIte]; split <;> simp
  | sp | xzr => exact ⟨rfl, rfl, rfl, rfl⟩

private theorem setVRegTag_meta_eq (rm : RelocMeta) (idx : BitVec 5) (t : VRegTag) :
    (setVRegTag rm idx t).gprTags = rm.gprTags ∧ (setVRegTag rm idx t).regions = rm.regions ∧
    (setVRegTag rm idx t).nextCanonBase = rm.nextCanonBase ∧ (setVRegTag rm idx t).memTags = rm.memTags := by
  unfold setVRegTag; split <;> simp

private structure PureRel (rmOrig rm : RelocMeta) (env : Nat → BitVec 64)
    (s0Orig sOrig s0 s : State) : Prop where
  gpr      : ∀ idx : BitVec 5, idx ≠ 31#5 →
               RegTag.Agrees env (s0.regs.read idx) (s.readReg64 (.gpr idx)) (getGprTag rm (.gpr idx))
  vreg     : ∀ idx : BitVec 5,
               VRegTag.Agrees env (s0.vregs.read idx) (s.readVReg128 idx) (getVRegTag rm idx)
  sp       : s0.sp = s.sp
  pc       : s0.pc = s.pc
  pstate   : s0.pstate = s.pstate
  tpidr    : s0.tpidrEl0 = s.tpidrEl0
  fpsr     : s0.fpsr = s.fpsr
  excl     : s0.exclFails = s.exclFails
  status   : s0.status = s.status
  mem0     : s0.mem = s0Orig.mem
  os0      : s0.os = s0Orig.os
  mem      : s.mem = sOrig.mem
  os       : s.os = sOrig.os
  regions  : rm.regions = rmOrig.regions
  nextBase : rm.nextCanonBase = rmOrig.nextCanonBase
  memTags  : rm.memTags = rmOrig.memTags

private theorem PureRel.of_relocAgrees {st : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) :
    PureRel st.rm st.rm env (FastState.toState st.fs) s (FastState.toState st.fs) s :=
  ⟨hag.gprAgrees, hag.vregAgrees, hag.sp, hag.pc, hag.pstate, hag.tpidrEl0, hag.fpsr,
   hag.exclFails, hag.status, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem PureRel.to_relocAgrees {st : RelocState} {fs' : FastState} {rm' : RelocMeta}
    {env : Nat → BitVec 64} {s s0' s' : State}
    (hag : RelocAgrees st env s) (hag0 : fs'.Agrees s0')
    (hrel : PureRel st.rm rm' env (FastState.toState st.fs) s s0' s') :
    RelocAgrees { fs := fs', rm := rm' } env s' ∧ s.mem.KeepsFrozen s'.mem := by
  have hcell : ∀ a : BitVec 64, fs'.mem.cellAt a = st.fs.mem.cellAt a := fun a => by
    have h1 := hag0.mem a; rw [hrel.mem0] at h1; exact h1
  have hfs' : fs'.fs.Agrees s'.fs := by
    have h0 := hag0.fs; dsimp only [CpuState.fs] at h0 ⊢
    rw [congrArg LinuxOsState.fs hrel.os0] at h0; rw [congrArg LinuxOsState.fs hrel.os]
    exact ⟨fun q hq => (h0.1 q hq).trans (hag.fs.1 q hq), h0.2.1.trans hag.fs.2.1,
           fun fd => (h0.2.2 fd).trans (hag.fs.2.2 fd)⟩
  have hos {α} (f : LinuxOsState → α) {v : α}
      (h1 : v = f s0'.os) (h2 : f (FastState.toState st.fs).os = f s.os) : v = f s'.os := by
    rw [hrel.os0] at h1; rw [hrel.os]; exact h1.trans h2
  refine ⟨{
    regionsValid := by dsimp only; rw [hrel.regions, hrel.nextBase]; exact hag.regionsValid
    envValid := ⟨by dsimp only; rw [hrel.regions]; exact hag.envValid.bounds,
      by dsimp only; rw [hrel.regions]; exact hag.envValid.live_disjoint,
      by dsimp only; rw [hrel.regions]; intro r hr hl off ho hlt; rw [hcell]
         exact hag.envValid.disjoint_base r hr hl off ho hlt⟩
    canonValid := ⟨by dsimp only; rw [hrel.regions]; intro r hr hl off ho; rw [hcell]
                      exact hag.canonValid.live_mapped_rw r hr hl off ho,
      by dsimp only; rw [hrel.regions]; intro a hge hne; rw [hcell] at hne
         exact hag.canonValid.upper_only_live a hge hne⟩
    memAgrees := ⟨by dsimp only; rw [hrel.regions, hrel.memTags, hrel.mem]
                     intro r hr hl off ho; rw [hcell]
                     exact hag.memAgrees.live_region r hr hl off ho,
      by dsimp only; rw [hrel.regions, hrel.memTags, hrel.mem]
         intro a hnot hlt; rw [hcell]; exact hag.memAgrees.non_region_base a hnot hlt,
      by dsimp only; rw [hrel.regions, hrel.mem]; exact hag.memAgrees.non_region_upper⟩
    gprAgrees    := fun idx hne => by dsimp only; rw [hag0.regs.1 idx]; exact hrel.gpr idx hne
    vregAgrees   := fun idx => by dsimp only; rw [hag0.regs.2 idx]; exact hrel.vreg idx
    sp           := hag0.sp.trans hrel.sp
    pc           := hag0.pc.trans hrel.pc
    pstate       := hag0.pstate.trans hrel.pstate
    tpidrEl0     := hag0.tpidrEl0.trans hrel.tpidr
    fpsr         := hag0.fpsr.trans hrel.fpsr
    brkStart     := hos LinuxOsState.brkStart hag0.brkStart hag.brkStart
    brk          := hos LinuxOsState.brk hag0.brk hag.brk
    physMemAvail := hos LinuxOsState.physMemAvail hag0.physMemAvail hag.physMemAvail
    fs           := hfs'
    exclFails    := hag0.exclFails.trans hrel.excl
    trace        := hos LinuxOsState.trace hag0.trace hag.trace
    status       := hag0.status.trans hrel.status
    sigAltStack  := hos LinuxOsState.sigAltStack hag0.sigAltStack hag.sigAltStack
  }, by rw [hrel.mem]; exact fun _ _ => ⟨rfl, rfl, rfl⟩⟩

section PureRelOps
variable {rmO rm : RelocMeta} {env : Nat → BitVec 64} {s0O sO s0 s : State}

private theorem PureRel.readReg64_eq (h : PureRel rmO rm env s0O sO s0 s) {r : Reg}
    (hc : (getGprTag rm r == .concrete) = true) : s0.readReg64 r = s.readReg64 r := by
  cases r with
  | gpr idx =>
    simp only [CpuState.readReg64]
    by_cases h31 : idx == 31#5
    · simp [h31]
    · have hag := h.gpr idx (fun heq => h31 (beq_iff_eq.mpr heq))
      rw [eq_of_beq hc, regTag_agrees_concrete_iff] at hag
      simp only [CpuState.readReg64, h31, Bool.false_eq_true, ↓reduceIte] at hag ⊢; exact hag.symm
  | sp => exact h.sp
  | xzr => rfl

private theorem PureRel.readReg32_eq (h : PureRel rmO rm env s0O sO s0 s) {r : Reg}
    (hc : (getGprTag rm r == .concrete) = true) : s0.readReg32 r = s.readReg32 r := by
  simp only [CpuState.readReg32, h.readReg64_eq hc]
private theorem PureRel.readReg_eq (h : PureRel rmO rm env s0O sO s0 s) (w : Arm64.Width) {r : Reg}
    (hc : (getGprTag rm r == .concrete) = true) : s0.readReg w r = s.readReg w r := by
  cases w <;> simp [CpuState.readReg, h.readReg32_eq hc, h.readReg64_eq hc]
private theorem PureRel.readVReg128_eq (h : PureRel rmO rm env s0O sO s0 s) {idx : BitVec 5}
    (hc : (getVRegTag rm idx == .concrete) = true) : s0.readVReg128 idx = s.readVReg128 idx := by
  have hag := h.vreg idx; rw [eq_of_beq hc, vregTag_agrees_concrete_iff] at hag; exact hag.symm
private theorem PureRel.readVReg64_eq (h : PureRel rmO rm env s0O sO s0 s) {idx : BitVec 5}
    (hc : (getVRegTag rm idx == .concrete) = true) : s0.readVReg64 idx = s.readVReg64 idx := by
  simp only [CpuState.readVReg64, h.readVReg128_eq hc]
private theorem PureRel.readVReg32_eq (h : PureRel rmO rm env s0O sO s0 s) {idx : BitVec 5}
    (hc : (getVRegTag rm idx == .concrete) = true) : s0.readVReg32 idx = s.readVReg32 idx := by
  simp only [CpuState.readVReg32, h.readVReg128_eq hc]

private theorem PureRel.setPC (h : PureRel rmO rm env s0O sO s0 s) (v : BitVec 64) :
    PureRel rmO rm env s0O sO (s0.setPC v) (s.setPC v) :=
  ⟨h.gpr, h.vreg, h.sp, rfl, h.pstate, h.tpidr, h.fpsr, h.excl, h.status, h.mem0, h.os0, h.mem, h.os, h.regions, h.nextBase, h.memTags⟩
private theorem PureRel.advancePC (h : PureRel rmO rm env s0O sO s0 s) :
    PureRel rmO rm env s0O sO s0.advancePC s.advancePC := by
  simpa only [CpuState.advancePC, CpuState.setPC, h.pc] using h.setPC (s.pc + 4#64)
private theorem PureRel.setPState (h : PureRel rmO rm env s0O sO s0 s) (ps : PState) :
    PureRel rmO rm env s0O sO (s0.setPState ps) (s.setPState ps) :=
  ⟨h.gpr, h.vreg, h.sp, h.pc, rfl, h.tpidr, h.fpsr, h.excl, h.status, h.mem0, h.os0, h.mem, h.os, h.regions, h.nextBase, h.memTags⟩
private theorem PureRel.setOptPState (h : PureRel rmO rm env s0O sO s0 s) (optPs : Option PState) :
    PureRel rmO rm env s0O sO (match optPs with | some ps => s0.setPState ps | none => s0)
      (match optPs with | some ps => s.setPState ps | none => s) := by
  cases optPs with | none => exact h | some ps => exact h.setPState ps
private theorem PureRel.setFpsr (h : PureRel rmO rm env s0O sO s0 s) (f : BitVec 32) :
    PureRel rmO rm env s0O sO (s0.setFpsr f) (s.setFpsr f) :=
  ⟨h.gpr, h.vreg, h.sp, h.pc, h.pstate, h.tpidr, rfl, h.excl, h.status, h.mem0, h.os0, h.mem, h.os, h.regions, h.nextBase, h.memTags⟩
private theorem PureRel.orFpsr (h : PureRel rmO rm env s0O sO s0 s) (f : BitVec 32) :
    PureRel rmO rm env s0O sO (s0.orFpsr f) (s.orFpsr f) := by
  simpa only [CpuState.orFpsr, CpuState.setFpsr, h.fpsr] using h.setFpsr (s.fpsr ||| f)
private theorem PureRel.setTpidrEl0 (h : PureRel rmO rm env s0O sO s0 s) (v : BitVec 64) :
    PureRel rmO rm env s0O sO { s0 with tpidrEl0 := v } { s with tpidrEl0 := v } :=
  ⟨h.gpr, h.vreg, h.sp, h.pc, h.pstate, rfl, h.fpsr, h.excl, h.status, h.mem0, h.os0, h.mem, h.os, h.regions, h.nextBase, h.memTags⟩
private theorem PureRel.setStatus (h : PureRel rmO rm env s0O sO s0 s) (st' : ExecStatus) :
    PureRel rmO rm env s0O sO (s0.setStatus st') (s.setStatus st') :=
  ⟨h.gpr, h.vreg, h.sp, h.pc, h.pstate, h.tpidr, h.fpsr, h.excl, rfl, h.mem0, h.os0, h.mem, h.os, h.regions, h.nextBase, h.memTags⟩

private theorem PureRel.writeReg64 (h : PureRel rmO rm env s0O sO s0 s) (r : Reg) (v : BitVec 64) :
    PureRel rmO (setGprTag rm r .concrete) env s0O sO (s0.writeReg64 r v) (s.writeReg64 r v) := by
  have hm := setGprTag_meta_eq rm r .concrete
  refine ⟨fun idx hne => ?_, fun idx => ?_, ?_, h.pc, h.pstate, h.tpidr, h.fpsr, h.excl, h.status,
          h.mem0, h.os0, h.mem, h.os, hm.2.1.trans h.regions, hm.2.2.1.trans h.nextBase,
          hm.2.2.2.trans h.memTags⟩
  · have h31 : (idx == 31#5) = false := beq_false_of_ne hne
    cases r with
    | gpr ridx =>
      by_cases heq : idx = ridx
      · subst heq
        simp only [setGprTag_getGprTag_same, h31, Bool.false_eq_true, ↓reduceIte,
          regTag_agrees_concrete_iff, CpuState.writeReg64, CpuState.readReg64, RegFile.read, RegFile.write]
      · rw [setGprTag_getGprTag_ne rm (fun h' => heq (Reg.gpr.inj h').symm)]
        by_cases hr31 : (ridx == 31#5) = true
        · simpa only [CpuState.writeReg64, CpuState.readReg64, hr31, h31, ↓reduceIte,
            Bool.false_eq_true] using h.gpr idx hne
        · simpa only [CpuState.writeReg64, CpuState.readReg64, hr31, h31, ↓reduceIte,
            Bool.false_eq_true, RegFile.read, RegFile.write, heq] using h.gpr idx hne
    | sp | xzr => simpa only [setGprTag, CpuState.writeReg64, CpuState.readReg64] using h.gpr idx hne
  · simp only [getVRegTag, hm.1, CpuState.writeReg64, CpuState.readVReg128]; exact h.vreg idx
  · cases r <;> simp only [CpuState.writeReg64, h.sp]

private theorem PureRel.writeReg32 (h : PureRel rmO rm env s0O sO s0 s) (r : Reg) (v : BitVec 32) :
    PureRel rmO (setGprTag rm r .concrete) env s0O sO (s0.writeReg32 r v) (s.writeReg32 r v) :=
  h.writeReg64 r (v.zeroExtend 64)

private theorem PureRel.writeReg (h : PureRel rmO rm env s0O sO s0 s) (w : Arm64.Width) (r : Reg)
    (v : BitVec 64) : PureRel rmO (setGprTag rm r .concrete) env s0O sO (s0.writeReg w r v) (s.writeReg w r v) :=
  h.writeReg64 r _

private theorem PureRel.writeVReg128 (h : PureRel rmO rm env s0O sO s0 s) (idx : BitVec 5) (v : BitVec 128) :
    PureRel rmO (setVRegTag rm idx .concrete) env s0O sO (s0.writeVReg128 idx v) (s.writeVReg128 idx v) := by
  have hm := setVRegTag_meta_eq rm idx .concrete
  refine ⟨fun i hne => ?_, fun i => ?_, h.sp, h.pc, h.pstate, h.tpidr, h.fpsr, h.excl, h.status,
          h.mem0, h.os0, h.mem, h.os, hm.2.1.trans h.regions, hm.2.2.1.trans h.nextBase,
          hm.2.2.2.trans h.memTags⟩
  · simp only [getGprTag, hm.1, CpuState.writeVReg128, CpuState.readReg64]; exact h.gpr i hne
  · by_cases heq : i = idx
    · subst heq
      simp only [setVRegTag_getVRegTag_same, vregTag_agrees_concrete_iff,
        CpuState.writeVReg128, CpuState.readVReg128, VRegFile.read, VRegFile.write, ↓reduceIte]
    · rw [setVRegTag_getVRegTag_ne rm (Ne.symm heq)]
      simpa only [CpuState.writeVReg128, CpuState.readVReg128, VRegFile.read, VRegFile.write,
        heq, ↓reduceIte] using h.vreg i

private theorem PureRel.writeVReg128_eq (h : PureRel rmO rm env s0O sO s0 s) (idx : BitVec 5)
    {v0 v : BitVec 128} (hv : v0 = v) :
    PureRel rmO (setVRegTag rm idx .concrete) env s0O sO (s0.writeVReg128 idx v0) (s.writeVReg128 idx v) :=
  hv ▸ h.writeVReg128 idx v0

private theorem PureRel.writeVReg64 (h : PureRel rmO rm env s0O sO s0 s) (idx : BitVec 5) (v : BitVec 64) :
    PureRel rmO (setVRegTag rm idx .concrete) env s0O sO (s0.writeVReg64 idx v) (s.writeVReg64 idx v) :=
  h.writeVReg128 idx (v.zeroExtend 128)

private theorem PureRel.writeVReg32 (h : PureRel rmO rm env s0O sO s0 s) (idx : BitVec 5) (v : BitVec 32) :
    PureRel rmO (setVRegTag rm idx .concrete) env s0O sO (s0.writeVReg32 idx v) (s.writeVReg32 idx v) :=
  h.writeVReg128 idx (v.zeroExtend 128)

private theorem PureRel.applySimdResult_ok (h : PureRel rmO rm env s0O sO s0 s) (rd : BitVec 5)
    {r : Except String (BitVec 128)} {fs' fs : FastState}
    (heval : Symbolic.BugInjection.Proofs.CliExec.FastEval.fastApplySimdResult fs rd r = some fs') :
    PureRel rmO (setVRegTag rm rd .concrete) env s0O sO (applySimdResult s0 rd r) (applySimdResult s rd r) := by
  cases r with | error _ => nomatch heval | ok res => exact (h.writeVReg128 rd res).advancePC

private theorem PureRel.applySimdSatResult_ok (h : PureRel rmO rm env s0O sO s0 s) (rd : BitVec 5)
    {r : Except String (BitVec 128)} {satFlags : Option (BitVec 32)} {fs' fs : FastState}
    (heval : Symbolic.BugInjection.Proofs.CliExec.FastEval.fastApplySimdSatResult fs rd r satFlags = some fs') :
    PureRel rmO (setVRegTag rm rd .concrete) env s0O sO
      (applySimdSatResult s0 rd r satFlags) (applySimdSatResult s rd r satFlags) := by
  cases r with
  | error _ => nomatch heval
  | ok res =>
    cases satFlags with
    | none => exact (h.writeVReg128 rd res).advancePC
    | some fl => exact ((h.writeVReg128 rd res).orFpsr fl).advancePC

end PureRelOps

/-! ## Value-Independence Lemmas When Destination Is Not Read -/

private theorem evalBitfield_congr_dst (w : Arm64.Width) {op : BitfieldOp}
    (hne : op ≠ .BFM) (d1 d2 src : BitVec 64) (immr imms : Nat) :
    Arm64.evalBitfield w op d1 src immr imms = Arm64.evalBitfield w op d2 src immr imms := by
  cases op with | BFM => exact absurd rfl hne | SBFM | UBFM => unfold Arm64.evalBitfield; rfl

private theorem evalSimdModImmExt_congr_vd (q op : Bool) (immb : BitVec 3) (opc rn : BitVec 5)
    (vd1 vd2 : BitVec 128)
    (hno : let cmode := opc.extractLsb' 1 4
           ((cmode &&& 0b1001#4) == 0b0001#4 || (cmode &&& 0b1101#4) == 0b1001#4) = false) :
    Arm64.evalSimdModImmExt q op immb opc rn vd1 =
      Arm64.evalSimdModImmExt q op immb opc rn vd2 := by
  dsimp only at hno; unfold Arm64.evalSimdModImmExt; dsimp only
  split
  · rfl
  · split
    · rfl
    · rw [hno]; simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]

private theorem zipSimdLanes_congr_rhs (q : Bool) (esize : Nat) (vn vm1 vm2 : BitVec 128)
    (f : BitVec 128 → BitVec 128) :
    Arm64.zipSimdLanes q esize vn vm1 (fun a _ => f a) =
      Arm64.zipSimdLanes q esize vn vm2 (fun a _ => f a) := by unfold Arm64.zipSimdLanes; rfl

private theorem narrowSimdLanes_false_congr_vd (esize : Nat) (vd1 vd2 vn : BitVec 128)
    (f : BitVec 128 → BitVec 128) :
    Arm64.narrowSimdLanes false esize vd1 vn f = Arm64.narrowSimdLanes false esize vd2 vn f := by
  unfold Arm64.narrowSimdLanes; rfl

private theorem evalSimdImmShiftNonZeroExt_congr_vd (q op : Bool) (immh : BitVec 4)
    (immb : BitVec 3) (opc : BitVec 5) (vd1 vd2 vn : BitVec 128)
    (hno : (opc == 0b00010#5 || opc == 0b00110#5 ||
      (q && (opc == 0b10000#5 || opc == 0b10001#5 || opc == 0b10010#5 || opc == 0b10011#5))) = false) :
    Arm64.evalSimdImmShiftNonZeroExt q op immh immb opc vd1 vn =
      Arm64.evalSimdImmShiftNonZeroExt q op immh immb opc vd2 vn := by
  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff] at hno
  rcases hno with ⟨⟨h02, h06⟩, hqnar⟩
  unfold Arm64.evalSimdImmShiftNonZeroExt
  by_cases h1 : ((opc == 0b00000#5 || opc == 0b00010#5 || opc == 0b00100#5 || opc == 0b00110#5) &&
      !(immh.getLsbD 3 && !q)) = true
  · simp only [h1, ↓reduceIte]; simp only [h02, h06, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    exact congrArg Except.ok (zipSimdLanes_congr_rhs q _ vn vd1 vd2 _)
  simp only [h1, Bool.false_eq_true, ↓reduceIte]
  peel_congr (op && opc == 0b01100#5 && !(immh.getLsbD 3 && !q))
  peel_congr (opc == 0b01110#5 && !(immh.getLsbD 3 && !q))
  by_cases h4 : ((opc == 0b10000#5 || opc == 0b10001#5) && !immh.getLsbD 3) = true
  · have hq : q = false := by rcases hqnar with hq | ⟨⟨⟨ha, hb⟩, _⟩, _⟩; exact hq; simp [ha, hb] at h4
    subst hq; simp only [h4, ↓reduceIte]; exact congrArg Except.ok (narrowSimdLanes_false_congr_vd _ vd1 vd2 vn _)
  simp only [h4, Bool.false_eq_true, ↓reduceIte]
  by_cases h5 : ((opc == 0b10010#5 || opc == 0b10011#5) && !immh.getLsbD 3) = true
  · have hq : q = false := by rcases hqnar with hq | ⟨⟨_, hc⟩, hd⟩; exact hq; simp [hc, hd] at h5
    subst hq; simp only [h5, ↓reduceIte]; exact congrArg Except.ok (narrowSimdLanes_false_congr_vd _ vd1 vd2 vn _)
  simp only [h5, Bool.false_eq_true, ↓reduceIte]

private theorem evalSimdThreeSameExt_congr_vd (q u : Bool) (size : BitVec 2) (opcode : BitVec 5)
    (vd1 vd2 vn vm : BitVec 128)
    (hno : ((opcode == 0b00011#5 && u && size != 0b00#2) ||
            opcode == 0b01111#5 || opcode == 0b10010#5) = false) :
    Arm64.evalSimdThreeSameExt q u size opcode vd1 vn vm =
      Arm64.evalSimdThreeSameExt q u size opcode vd2 vn vm := by
  simp only [Bool.or_eq_false_iff] at hno; rcases hno with ⟨⟨hbsl, haba⟩, hmla⟩
  have h1 : (opcode == 0b00011#5 && u && (size == 0b10#2 || size == 0b11#2)) = false := by
    cases h2 : size == 0b10#2 <;> cases h3 : size == 0b11#2 <;> simp only [Bool.or_self,
      Bool.or_true, Bool.or_false, Bool.and_false, Bool.and_true]
    · have := eq_of_beq h3; subst this; simpa using hbsl
    · have := eq_of_beq h2; subst this; simpa using hbsl
    · have := eq_of_beq h2; subst this; simpa using hbsl
  unfold Arm64.evalSimdThreeSameExt
  simp only [h1, haba, hmla, Bool.false_eq_true, ↓reduceIte, Bool.or_false, Bool.false_and]

private theorem evalSimdTwoRegMiscExt_congr_vd (q u : Bool) (size : BitVec 2) (opcode : BitVec 5)
    (vd1 vd2 vn : BitVec 128)
    (hno : (opcode == 0b00110#5 || opcode == 0b00011#5 ||
            (q && (opcode == 0b10010#5 || opcode == 0b10100#5))) = false) :
    Arm64.evalSimdTwoRegMiscExt q u size opcode vd1 vn =
      Arm64.evalSimdTwoRegMiscExt q u size opcode vd2 vn := by
  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff] at hno
  rcases hno with ⟨⟨h06, h03⟩, hqnar⟩
  unfold Arm64.evalSimdTwoRegMiscExt
  simp only [h06, h03, Bool.or_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  peel_congr (!u && opcode == 0b00001#5 && size == 0b00#2)
  peel_congr (opcode == 0b00010#5 && size != 0b11#2)
  peel_congr (opcode == 0b00100#5 && size != 0b11#2)
  peel_congr (u && opcode == 0b00101#5 && size == 0b01#2)
  peel_congr (opcode == 0b00111#5 && !(size == 0b11#2 && !q))
  peel_congr (opcode == 0b01011#5 && !(size == 0b11#2 && !q))
  peel_congr (opcode == 0b01111#5 && size.getLsbD 1 && !(size == 0b11#2 && !q))
  by_cases h8 : (opcode == 0b10010#5 && size != 0b11#2) = true
  · have hq : q = false := by rcases hqnar with hq | ⟨ha, _⟩; exact hq; simp [ha] at h8
    subst hq; simp only [h8, ↓reduceIte]; exact congrArg Except.ok (narrowSimdLanes_false_congr_vd _ vd1 vd2 vn _)
  simp only [h8, Bool.false_eq_true, ↓reduceIte]
  peel_congr (u && opcode == 0b10011#5 && size != 0b11#2)
  by_cases h10 : (opcode == 0b10100#5 && size != 0b11#2) = true
  · have hq : q = false := by rcases hqnar with hq | ⟨_, hb⟩; exact hq; simp [hb] at h10
    subst hq; simp only [h10, ↓reduceIte]; exact congrArg Except.ok (narrowSimdLanes_false_congr_vd _ vd1 vd2 vn _)
  simp only [h10, Bool.false_eq_true, ↓reduceIte]

private theorem evalSimdTwoRegMiscExtSatFlags_congr_vd (q u : Bool) (size : BitVec 2)
    (opcode : BitVec 5) (vd1 vd2 vn : BitVec 128) (h03 : (opcode == 0b00011#5) = false) :
    Arm64.evalSimdTwoRegMiscExtSatFlags q u size opcode vd1 vn =
      Arm64.evalSimdTwoRegMiscExtSatFlags q u size opcode vd2 vn := by
  unfold Arm64.evalSimdTwoRegMiscExtSatFlags
  simp only [h03, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

private theorem evalSimdThreeDiff_congr_vd (q u : Bool) (size : BitVec 2) (opcode : BitVec 4)
    (vd1 vd2 vn vm : BitVec 128)
    (hno : ((q && (opcode == 4#4 || opcode == 6#4)) ||
            opcode == 5#4 || opcode == 8#4 || opcode == 10#4) = false) :
    Arm64.evalSimdThreeDiff q u size opcode vd1 vn vm =
      Arm64.evalSimdThreeDiff q u size opcode vd2 vn vm := by
  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff] at hno
  rcases hno with ⟨⟨⟨hq46, h5⟩, h8⟩, h10⟩
  unfold Arm64.evalSimdThreeDiff; dsimp only
  split
  · rename_i h46
    have hq : q = false := by
      rcases hq46 with hq | ⟨h4, h6⟩
      · exact hq
      · simp [h4, h6] at h46
    subst hq; rfl
  · rcases opcode with ⟨⟨n, hn⟩⟩
    match n, hn, h5, h8, h10 with
    | 0, _, _, _, _ | 1, _, _, _, _ | 2, _, _, _, _ | 3, _, _, _, _ | 4, _, _, _, _
    | 6, _, _, _, _ | 7, _, _, _, _ | 9, _, _, _, _ | 11, _, _, _, _ | 12, _, _, _, _
    | 13, _, _, _, _ | 14, _, _, _, _ | 15, _, _, _, _ => rfl
    | 5, _, h5, _, _ => simp at h5
    | 8, _, _, h8, _ => simp at h8
    | 10, _, _, _, h10 => simp at h10
    | _ + 16, hn, _, _, _ => omega

/-! ## Private Per-Instruction Pure-Step Helpers (Heavy Multi-Branch Opcodes) -/

private theorem pureRel_sysReg {rm env s0 s fs fs'}
    (h0 : PureRel rm rm env s0 s s0 s) (hs0 : fs.Agrees s0)
    {isRead : Bool} {sysreg : BitVec 15} {rt : Reg}
    (hconc : (isRead || (getGprTag rm rt == .concrete)) = true)
    (heval : Symbolic.BugInjection.Proofs.CliExec.FastEvalScalar.fastExecSysReg isRead sysreg rt fs = some fs') :
    PureRel rm (if isRead then setGprTag rm rt .concrete else rm) env s0 s
      (execInstPure (.sysReg isRead sysreg rt) s0) (execInstPure (.sysReg isRead sysreg rt) s) := by
  unfold Symbolic.BugInjection.Proofs.CliExec.FastEvalScalar.fastExecSysReg at heval
  simp only [execInstPure]
  cases isRead
  · have hrt : (getGprTag rm rt == .concrete) = true := by simpa using hconc
    have hread_fs : fs.readReg64 rt = s.readReg64 rt :=
      (FastState.readReg64_eq hs0 rt).trans (h0.readReg64_eq hrt)
    simp only [Bool.false_eq_true, ↓reduceIte, h0.readReg64_eq hrt, hread_fs] at heval ⊢
    peel_ite heval, (sysreg == 0x5e82#15) => exact (h0.setTpidrEl0 _).advancePC
    peel_ite heval, (sysreg == 0x5a10#15) => exact (h0.setPState _).advancePC
    by_cases h3 : (sysreg == 0x5a20#15) = true
    · simp only [h3, ↓reduceIte] at heval ⊢
      peel_ite heval, (s.readReg64 rt == 0#64) => exact h0.advancePC
      nomatch heval
    · simp only [h3, Bool.false_eq_true, ↓reduceIte] at heval ⊢
      peel_ite heval, (sysreg == 0x5a21#15) => exact (h0.setFpsr _).advancePC
      peel_none heval, (sysreg == 0x5807#15)
      nomatch heval
  · simp only [↓reduceIte, h0.tpidr, h0.pstate, h0.fpsr] at heval ⊢
    peel_ite heval, (sysreg == 0x5e82#15) => exact (h0.writeReg64 rt _).advancePC
    peel_ite heval, (sysreg == 0x5a10#15) => exact (h0.writeReg64 rt _).advancePC
    peel_ite heval, (sysreg == 0x5a20#15) => exact (h0.writeReg64 rt _).advancePC
    peel_ite heval, (sysreg == 0x5a21#15) => exact (h0.writeReg64 rt _).advancePC
    peel_ite heval, (sysreg == 0x5807#15) => exact (h0.writeReg64 rt _).advancePC
    nomatch heval

private theorem pureRel_fmovGprVec {rm env s0 s fs fs'} (h0 : PureRel rm rm env s0 s s0 s)
    {sf : Bool} {ftype rmode : BitVec 2} {opcode : BitVec 3} {rn rd : BitVec 5}
    (hconc : (if opcode == 0b111#3 then
        (getGprTag rm (Reg.fromZRBits rn) == .concrete) &&
          (!(sf && ftype == 0b10#2 && rmode == 0b01#2) || (getVRegTag rm rd == .concrete))
      else if opcode == 0b010#3 || opcode == 0b011#3 then getGprTag rm (Reg.fromZRBits rn) == .concrete
      else getVRegTag rm rn == .concrete) = true)
    (heval : Symbolic.BugInjection.Proofs.CliExec.FastEval.fastExecFmovGprVec sf ftype rmode opcode rn rd fs = some fs') :
    PureRel rm (if opcode == 0b111#3 || opcode == 0b010#3 || opcode == 0b011#3 then
        setVRegTag rm rd .concrete else setGprTag rm (Reg.fromZRBits rd) .concrete) env s0 s
      (execInstPure (.fmovGprVec sf ftype rmode opcode rn rd) s0)
      (execInstPure (.fmovGprVec sf ftype rmode opcode rn rd) s) := by
  unfold Symbolic.BugInjection.Proofs.CliExec.FastEval.fastExecFmovGprVec at heval
  simp only [execInstPure]
  by_cases h110 : (opcode == 0b110#3) = true
  · have hop := eq_of_beq h110; subst hop
    simp only [h110, ↓reduceIte] at heval ⊢
    have hrn : (getVRegTag rm rn == .concrete) = true := by simpa using hconc
    simp only [show (0b110#3 == 0b111#3 || 0b110#3 == 0b010#3 || 0b110#3 == 0b011#3) = false by decide,
      Bool.false_eq_true, ↓reduceIte, h0.readVReg32_eq hrn, h0.readVReg64_eq hrn, h0.readVReg128_eq hrn]
    peel_ite heval, (!sf && ftype == 0b00#2 && rmode == 0b00#2) => exact (h0.writeReg32 _ _).advancePC
    peel_ite heval, (sf && ftype == 0b01#2 && rmode == 0b00#2) => exact (h0.writeReg64 _ _).advancePC
    peel_ite heval, (sf && ftype == 0b10#2 && rmode == 0b01#2) => exact (h0.writeReg64 _ _).advancePC
    nomatch heval
  simp only [h110, Bool.false_eq_true, ↓reduceIte] at heval ⊢
  by_cases h111 : (opcode == 0b111#3) = true
  · simp only [h111, ↓reduceIte, Bool.true_or] at hconc heval ⊢; simp only [Bool.and_eq_true] at hconc
    simp only [h0.readReg32_eq hconc.1, h0.readReg64_eq hconc.1]
    peel_ite heval, (!sf && ftype == 0b00#2 && rmode == 0b00#2) => exact (h0.writeVReg32 rd _).advancePC
    peel_ite heval, (sf && ftype == 0b01#2 && rmode == 0b00#2) => exact (h0.writeVReg64 rd _).advancePC
    by_cases hc : (sf && ftype == 0b10#2 && rmode == 0b01#2) = true
    · simp only [hc, ↓reduceIte, h0.readVReg128_eq (of_not_or hconc.2 hc)]; exact (h0.writeVReg128 rd _).advancePC
    simp only [hc, Bool.false_eq_true, ↓reduceIte] at heval; nomatch heval
  simp only [h111, Bool.false_eq_true, ↓reduceIte, Bool.false_or] at hconc heval ⊢
  by_cases h00 : (opcode == 0b000#3 || opcode == 0b001#3) = true
  · have h010 : (opcode == 0b010#3 || opcode == 0b011#3) = false := by
      rcases Bool.or_eq_true _ _ |>.mp h00 with h' | h' <;> (have := eq_of_beq h'; subst this; rfl)
    simp only [h010, Bool.false_eq_true, ↓reduceIte] at hconc
    have h010' := Bool.or_eq_false_iff.mp h010
    simp only [h00, h010'.1, h010'.2, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      h0.readVReg32_eq hconc, h0.readVReg64_eq hconc] at heval ⊢
    peel_ite heval, (!sf && ftype == 0b00#2) => exact ((h0.writeReg32 _ _).orFpsr _).advancePC
    peel_ite heval, (sf && ftype == 0b00#2) => exact ((h0.writeReg64 _ _).orFpsr _).advancePC
    peel_ite heval, (!sf && ftype == 0b01#2) => exact ((h0.writeReg32 _ _).orFpsr _).advancePC
    peel_ite heval, (sf && ftype == 0b01#2) => exact ((h0.writeReg64 _ _).orFpsr _).advancePC
    nomatch heval
  simp only [h00, Bool.false_eq_true, ↓reduceIte] at heval ⊢
  by_cases h10 : (rmode == 0b00#2 && (opcode == 0b100#3 || opcode == 0b101#3)) = true
  · have h010 : (opcode == 0b010#3 || opcode == 0b011#3) = false := by
      rcases Bool.or_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp h10).2 with h' | h' <;>
        (have := eq_of_beq h'; subst this; rfl)
    simp only [h010, Bool.false_eq_true, ↓reduceIte] at hconc
    have h010' := Bool.or_eq_false_iff.mp h010
    simp only [h10, h010'.1, h010'.2, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      h0.readVReg32_eq hconc, h0.readVReg64_eq hconc] at heval ⊢
    peel_ite heval, (!sf && ftype == 0b00#2) => exact ((h0.writeReg32 _ _).orFpsr _).advancePC
    peel_ite heval, (sf && ftype == 0b00#2) => exact ((h0.writeReg64 _ _).orFpsr _).advancePC
    peel_ite heval, (!sf && ftype == 0b01#2) => exact ((h0.writeReg32 _ _).orFpsr _).advancePC
    peel_ite heval, (sf && ftype == 0b01#2) => exact ((h0.writeReg64 _ _).orFpsr _).advancePC
    nomatch heval
  simp only [h10, Bool.false_eq_true, ↓reduceIte] at heval ⊢
  by_cases h01 : (rmode == 0b00#2 && (opcode == 0b010#3 || opcode == 0b011#3)) = true
  · have h010 := (Bool.and_eq_true _ _ |>.mp h01).2
    simp only [h010, ↓reduceIte] at hconc; simp only [h01, ↓reduceIte] at heval ⊢
    simp only [h010, ↓reduceIte, h0.readReg32_eq hconc, h0.readReg64_eq hconc]
    peel_ite heval, (!sf && ftype == 0b00#2) => exact ((h0.writeVReg32 rd _).orFpsr _).advancePC
    peel_ite heval, (sf && ftype == 0b00#2) => exact ((h0.writeVReg32 rd _).orFpsr _).advancePC
    peel_ite heval, (!sf && ftype == 0b01#2) => exact ((h0.writeVReg64 rd _).orFpsr _).advancePC
    peel_ite heval, (sf && ftype == 0b01#2) => exact ((h0.writeVReg64 rd _).orFpsr _).advancePC
    nomatch heval
  simp only [h01, Bool.false_eq_true, ↓reduceIte] at heval; nomatch heval

private theorem pureRel_simdImmShift {rm env s0 s fs fs'}
    (h0 : PureRel rm rm env s0 s s0 s) (hs0 : fs.Agrees s0)
    {q op : Bool} {immh : BitVec 4} {immb : BitVec 3} {opc rn rd : BitVec 5}
    (hconc : (if immh == 0#4 then
        let cmode := opc.extractLsb' 1 4
        !((cmode &&& 0b1001#4) == 0b0001#4 || (cmode &&& 0b1101#4) == 0b1001#4) ||
          (getVRegTag rm rd == .concrete)
      else
        (getVRegTag rm rn == .concrete) &&
          (!((op && (opc == 0b01000#5 || opc == 0b01010#5)) ||
             opc == 0b00010#5 || opc == 0b00110#5 ||
             (q && (opc == 0b10000#5 || opc == 0b10001#5 || opc == 0b10010#5 || opc == 0b10011#5))) ||
           (getVRegTag rm rd == .concrete))) = true)
    (heval : Symbolic.BugInjection.Proofs.CliExec.FastEval.fastExecSimdImmShift q op immh immb opc rn rd fs = some fs') :
    PureRel rm (setVRegTag rm rd .concrete) env s0 s
      (execInstPure (.simdImmShift q op immh immb opc rn rd) s0)
      (execInstPure (.simdImmShift q op immh immb opc rn rd) s) := by
  unfold Symbolic.BugInjection.Proofs.CliExec.FastEval.fastExecSimdImmShift at heval
  simp only [Symbolic.BugInjection.Proofs.CliExec.FastEval.fastEvalSimdImmShiftNonZeroExt_eq,
    FastState.readVReg128_eq hs0] at heval
  simp only [execInstPure]
  by_cases h0h : (immh == 0#4) = true
  · simp only [h0h, ↓reduceIte] at hconc heval ⊢
    have hmod : Arm64.evalSimdModImmExt q op immb opc rn (s0.readVReg128 rd) =
        Arm64.evalSimdModImmExt q op immb opc rn (s.readVReg128 rd) := by
      cases hrr : ((opc.extractLsb' 1 4 &&& 0b1001#4) == 0b0001#4 ||
          (opc.extractLsb' 1 4 &&& 0b1101#4) == 0b1001#4)
      · exact evalSimdModImmExt_congr_vd q op immb opc rn _ _ hrr
      · rw [h0.readVReg128_eq (of_not_or hconc hrr)]
    by_cases hopc0 : opc.getLsbD 0 = true
    · simp only [hopc0, ↓reduceIte] at heval ⊢; rw [hmod] at heval ⊢
      exact h0.applySimdResult_ok rd heval
    · simp only [hopc0, Bool.false_eq_true, ↓reduceIte] at heval ⊢
      set cmode := opc.extractLsb' 1 4
      peel_ite heval, (!op && cmode == 0b1110#4) => exact (h0.writeVReg128 rd _).advancePC
      peel_ite heval, (op && cmode == 0b1110#4) => exact (h0.writeVReg128 rd _).advancePC
      peel_ite heval, (!op && (cmode &&& 0b1001#4) == 0b0000#4) => exact (h0.writeVReg128 rd _).advancePC
      peel_ite heval, (!op && (cmode &&& 0b1101#4) == 0b1000#4) => exact (h0.writeVReg128 rd _).advancePC
      rw [hmod] at heval ⊢; exact h0.applySimdResult_ok rd heval
  · simp only [h0h, Bool.false_eq_true, ↓reduceIte] at hconc heval ⊢
    simp only [Bool.and_eq_true] at hconc
    simp only [h0.readVReg128_eq hconc.1] at heval ⊢
    peel_ite heval, (!op && opc == 0b01010#5 && !(immh.getLsbD 3 && !q)) => exact (h0.writeVReg128 rd _).advancePC
    peel_ite heval, (op && opc == 0b10100#5 && !immh.getLsbD 3) => exact (h0.writeVReg128 rd _).advancePC
    peel_ite heval, (op && opc == 0b00000#5 && !(immh.getLsbD 3 && !q)) => exact (h0.writeVReg128 rd _).advancePC
    by_cases hd : (op && (opc == 0b01000#5 || opc == 0b01010#5) && !(immh.getLsbD 3 && !q)) = true
    · have hsli := (Bool.and_eq_true _ _ |>.mp hd).1
      have hrr : ((op && (opc == 0b01000#5 || opc == 0b01010#5)) ||
          opc == 0b00010#5 || opc == 0b00110#5 ||
          (q && (opc == 0b10000#5 || opc == 0b10001#5 || opc == 0b10010#5 || opc == 0b10011#5))) = true := by
        simp [hsli]
      simp only [hd, ↓reduceIte, h0.readVReg128_eq (of_not_or hconc.2 hrr)]
      exact (h0.writeVReg128 rd _).advancePC
    · simp only [hd, Bool.false_eq_true, ↓reduceIte] at heval ⊢
      have hext : Arm64.evalSimdImmShiftNonZeroExt q op immh immb opc (s0.readVReg128 rd)
          (s.readVReg128 rn) =
          Arm64.evalSimdImmShiftNonZeroExt q op immh immb opc (s.readVReg128 rd)
          (s.readVReg128 rn) := by
        cases hrr : (opc == 0b00010#5 || opc == 0b00110#5 ||
            (q && (opc == 0b10000#5 || opc == 0b10001#5 || opc == 0b10010#5 || opc == 0b10011#5)))
        · exact evalSimdImmShiftNonZeroExt_congr_vd q op immh immb opc _ _ _ hrr
        · have hrr' : ((op && (opc == 0b01000#5 || opc == 0b01010#5)) ||
              opc == 0b00010#5 || opc == 0b00110#5 ||
              (q && (opc == 0b10000#5 || opc == 0b10001#5 || opc == 0b10010#5 || opc == 0b10011#5))) = true := by
            simp only [Bool.or_eq_true] at hrr ⊢
            rcases hrr with (h' | h') | h'
            · exact Or.inl (Or.inl (Or.inr h'))
            · exact Or.inl (Or.inr h')
            · exact Or.inr h'
          rw [h0.readVReg128_eq (of_not_or hconc.2 hrr')]
      rw [hext] at heval ⊢; exact h0.applySimdSatResult_ok rd heval

private theorem pureRel_simdInsDup {rm env s0 s fs fs'} (h0 : PureRel rm rm env s0 s s0 s)
    {q op : Bool} {imm5 : BitVec 5} {imm4 : BitVec 4} {rn rd : BitVec 5}
    (hconc : (if !op && imm4 == 0b0001#4 then getGprTag rm (Reg.fromZRBits rn) == .concrete
      else if q && !op && imm4 == 0b0011#4 then
        (getGprTag rm (Reg.fromZRBits rn) == .concrete) && (getVRegTag rm rd == .concrete)
      else if q && op then (getVRegTag rm rn == .concrete) && (getVRegTag rm rd == .concrete)
      else getVRegTag rm rn == .concrete) = true)
    (heval : Symbolic.BugInjection.Proofs.CliExec.FastEval.fastExecSimdInsDup q op imm5 imm4 rn rd fs = some fs') :
    PureRel rm (if !op && (imm4 == 0b0111#4 || imm4 == 0b0101#4) then
        setGprTag rm (Reg.fromZRBits rd) .concrete else setVRegTag rm rd .concrete) env s0 s
      (execInstPure (.simdInsDup q op imm5 imm4 rn rd) s0)
      (execInstPure (.simdInsDup q op imm5 imm4 rn rd) s) := by
  unfold Symbolic.BugInjection.Proofs.CliExec.FastEval.fastExecSimdInsDup at heval
  simp only [execInstPure]
  peel_none heval, ((imm5.extractLsb' 0 4) == 0#4)
  set esize : Nat := if (imm5.extractLsb' 0 1) == 1#1 then 8
    else if (imm5.extractLsb' 0 2) == 2#2 then 16 else if (imm5.extractLsb' 0 3) == 4#3 then 32 else 64
  by_cases ha : ((!op && imm4 == 0b0001#4) && !(esize == 64 && !q)) = true
  · have h1 := (Bool.and_eq_true _ _ |>.mp ha).1
    have hop : op = false := by simpa using (Bool.and_eq_true _ _ |>.mp h1).1
    have hi4 := eq_of_beq (Bool.and_eq_true _ _ |>.mp h1).2; subst hop hi4
    have hrn : (getGprTag rm (Reg.fromZRBits rn) == .concrete) = true := by simpa using hconc
    simp only [ha, ↓reduceIte, show (!false && (0b0001#4 == 0b0111#4 || 0b0001#4 == 0b0101#4)) = false by decide,
      Bool.false_eq_true, h0.readReg64_eq hrn]; exact (h0.writeVReg128 rd _).advancePC
  simp only [ha, Bool.false_eq_true, ↓reduceIte] at heval ⊢
  by_cases hb : ((!op && imm4 == 0b0000#4) && !(esize == 64 && !q)) = true
  · have h1 := (Bool.and_eq_true _ _ |>.mp hb).1
    have hop : op = false := by simpa using (Bool.and_eq_true _ _ |>.mp h1).1
    have hi4 := eq_of_beq (Bool.and_eq_true _ _ |>.mp h1).2; subst hop hi4
    have hrn : (getVRegTag rm rn == .concrete) = true := by simpa using hconc
    simp only [hb, ↓reduceIte, show (!false && (0b0000#4 == 0b0111#4 || 0b0000#4 == 0b0101#4)) = false by decide,
      Bool.false_eq_true, h0.readVReg128_eq hrn]; exact (h0.writeVReg128 rd _).advancePC
  simp only [hb, Bool.false_eq_true, ↓reduceIte] at heval ⊢
  by_cases hc : ((q && !op) && imm4 == 0b0011#4) = true
  · have hq := (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hc).1).1
    have hop : op = false := by simpa using (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hc).1).2
    have hi4 := eq_of_beq (Bool.and_eq_true _ _ |>.mp hc).2; subst hq hop hi4
    have hp : (getGprTag rm (Reg.fromZRBits rn) == .concrete) = true ∧ (getVRegTag rm rd == .concrete) = true := by
      simpa using hconc
    simp only [hc, ↓reduceIte, show (!false && (0b0011#4 == 0b0111#4 || 0b0011#4 == 0b0101#4)) = false by decide,
      Bool.false_eq_true, h0.readReg64_eq hp.1, h0.readVReg128_eq hp.2]; exact (h0.writeVReg128 rd _).advancePC
  simp only [hc, Bool.false_eq_true, ↓reduceIte] at heval ⊢
  by_cases hd : ((!op && imm4 == 0b0111#4) && ((q && esize == 64) || (!q && decide (esize < 64)))) = true
  · have h1 := (Bool.and_eq_true _ _ |>.mp hd).1
    have hop : op = false := by simpa using (Bool.and_eq_true _ _ |>.mp h1).1
    have hi4 := eq_of_beq (Bool.and_eq_true _ _ |>.mp h1).2; subst hop hi4
    have hrn : (getVRegTag rm rn == .concrete) = true := by simpa using hconc
    simp only [hd, ↓reduceIte, show (!false && (0b0111#4 == 0b0111#4 || 0b0111#4 == 0b0101#4)) = true by decide,
      h0.readVReg128_eq hrn]; exact (h0.writeReg _ _ _).advancePC
  simp only [hd, Bool.false_eq_true, ↓reduceIte] at heval ⊢
  by_cases he : ((!op && imm4 == 0b0101#4) && ((q && decide (esize < 64)) || (!q && decide (esize < 32)))) = true
  · have h1 := (Bool.and_eq_true _ _ |>.mp he).1
    have hop : op = false := by simpa using (Bool.and_eq_true _ _ |>.mp h1).1
    have hi4 := eq_of_beq (Bool.and_eq_true _ _ |>.mp h1).2; subst hop hi4
    have hrn : (getVRegTag rm rn == .concrete) = true := by simpa using hconc
    simp only [he, ↓reduceIte, show (!false && (0b0101#4 == 0b0111#4 || 0b0101#4 == 0b0101#4)) = true by decide,
      h0.readVReg128_eq hrn]; exact (h0.writeReg _ _ _).advancePC
  simp only [he, Bool.false_eq_true, ↓reduceIte] at heval ⊢
  by_cases hf : (q && op) = true
  · have hq := (Bool.and_eq_true _ _ |>.mp hf).1; have hop := (Bool.and_eq_true _ _ |>.mp hf).2; subst hq hop
    have hp : (getVRegTag rm rn == .concrete) = true ∧ (getVRegTag rm rd == .concrete) = true := by simpa using hconc
    simp only [hf, ↓reduceIte, Bool.not_true, Bool.false_and, Bool.false_eq_true,
      h0.readVReg128_eq hp.1, h0.readVReg128_eq hp.2]; exact (h0.writeVReg128 rd _).advancePC
  simp only [hf, Bool.false_eq_true, ↓reduceIte] at heval; nomatch heval

private theorem pureRel_simdThreeSame {rm env s0 s fs fs'}
    (h0 : PureRel rm rm env s0 s s0 s) (hs0 : fs.Agrees s0)
    {q u : Bool} {size : BitVec 2} {rmReg opcode rn rd : BitVec 5}
    (hrn : (getVRegTag rm rn == .concrete) = true)
    (hrm : (getVRegTag rm rmReg == .concrete) = true)
    (hrdOpt : (!((opcode == 0b00011#5 && u && size != 0b00#2) ||
                 opcode == 0b01111#5 || opcode == 0b10010#5) ||
               (getVRegTag rm rd == .concrete)) = true)
    (heval : Symbolic.BugInjection.Proofs.CliExec.FastEval.fastExecSimdThreeSame q u size rmReg opcode rn rd fs = some fs') :
    PureRel rm (setVRegTag rm rd .concrete) env s0 s
      (execInstPure (.simdThreeSame q u size rmReg opcode rn rd) s0)
      (execInstPure (.simdThreeSame q u size rmReg opcode rn rd) s) := by
  unfold Symbolic.BugInjection.Proofs.CliExec.FastEval.fastExecSimdThreeSame at heval
  simp only [Symbolic.BugInjection.Proofs.CliExec.FastEval.fastEvalSimdThreeSameExt_eq,
    FastState.readVReg128_eq hs0] at heval
  simp only [execInstPure, h0.readVReg128_eq hrn, h0.readVReg128_eq hrm] at heval ⊢
  have hext : Arm64.evalSimdThreeSameExt q u size opcode (s0.readVReg128 rd)
      (s.readVReg128 rn) (s.readVReg128 rmReg) =
      Arm64.evalSimdThreeSameExt q u size opcode (s.readVReg128 rd)
      (s.readVReg128 rn) (s.readVReg128 rmReg) := by
    cases hrr : ((opcode == 0b00011#5 && u && size != 0b00#2) ||
        opcode == 0b01111#5 || opcode == 0b10010#5)
    · exact evalSimdThreeSameExt_congr_vd q u size opcode _ _ _ _ hrr
    · rw [h0.readVReg128_eq (of_not_or hrdOpt hrr)]
  by_cases h1 : (opcode == 0b00011#5) = true
  · simp only [h1, ↓reduceIte] at heval ⊢
    cases u
    · match size with | 0b00#2 | 0b01#2 | 0b10#2 | 0b11#2 => exact (h0.writeVReg128 rd _).advancePC
    · match size with
      | 0b00#2 => exact (h0.writeVReg128 rd _).advancePC
      | 0b01#2 =>
        have hrr : ((opcode == 0b00011#5 && true && 0b01#2 != 0b00#2) ||
            opcode == 0b01111#5 || opcode == 0b10010#5) = true := by simp [h1]
        simp only [h0.readVReg128_eq (of_not_or hrdOpt hrr)]; exact (h0.writeVReg128 rd _).advancePC
      | 0b10#2 | 0b11#2 => rw [hext] at heval ⊢; exact h0.applySimdSatResult_ok rd heval
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at heval ⊢
    by_cases h2 : (size == 0b11#2 && !q) = true
    · simp only [h2, ↓reduceIte] at heval ⊢; rw [hext] at heval ⊢; exact h0.applySimdSatResult_ok rd heval
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at heval ⊢
      peel_ite heval, (opcode == 0b10000#5) => exact (h0.writeVReg128 rd _).advancePC
      peel_ite heval, (opcode == 0b10001#5) => exact (h0.writeVReg128 rd _).advancePC
      peel_ite heval, (opcode == 0b00111#5) => exact (h0.writeVReg128 rd _).advancePC
      peel_ite heval, (opcode == 0b00110#5) => exact (h0.writeVReg128 rd _).advancePC
      peel_ite heval, (opcode == 0b01000#5) => exact (h0.writeVReg128 rd _).advancePC
      peel_ite heval, (!u && opcode == 0b10111#5) => exact (h0.writeVReg128 rd _).advancePC
      rw [hext] at heval ⊢; exact h0.applySimdSatResult_ok rd heval

private theorem pureRel_simdTwoRegMisc {rm env s0 s fs fs'}
    (h0 : PureRel rm rm env s0 s s0 s) (hs0 : fs.Agrees s0)
    {q u : Bool} {size : BitVec 2} {opcode rn rd : BitVec 5}
    (hrn : (getVRegTag rm rn == .concrete) = true)
    (hrdOpt : (!(opcode == 0b00110#5 || opcode == 0b00011#5 ||
                 (q && (opcode == 0b10010#5 || opcode == 0b10100#5))) ||
               (getVRegTag rm rd == .concrete)) = true)
    (heval : Symbolic.BugInjection.Proofs.CliExec.FastEval.fastExecSimdTwoRegMisc q u size opcode rn rd fs = some fs') :
    PureRel rm (setVRegTag rm rd .concrete) env s0 s
      (execInstPure (.simdTwoRegMisc q u size opcode rn rd) s0)
      (execInstPure (.simdTwoRegMisc q u size opcode rn rd) s) := by
  unfold Symbolic.BugInjection.Proofs.CliExec.FastEval.fastExecSimdTwoRegMisc at heval
  simp only [Symbolic.BugInjection.Proofs.CliExec.FastEval.fastEvalSimdTwoRegMiscExt_eq,
    FastState.readVReg128_eq hs0] at heval
  simp only [execInstPure, h0.readVReg128_eq hrn] at heval ⊢
  peel_ite heval, (!u && opcode == 0b00000#5 && size != 0b11#2) => exact (h0.writeVReg128 rd _).advancePC
  peel_ite heval, (u && opcode == 0b00000#5 && decide (size.toNat < 2)) => exact (h0.writeVReg128 rd _).advancePC
  peel_ite heval, (!u && opcode == 0b01000#5 && !(size == 0b11#2 && !q)) => exact (h0.writeVReg128 rd _).advancePC
  peel_ite heval, (u && opcode == 0b01000#5 && !(size == 0b11#2 && !q)) => exact (h0.writeVReg128 rd _).advancePC
  peel_ite heval, (!u && opcode == 0b01001#5 && !(size == 0b11#2 && !q)) => exact (h0.writeVReg128 rd _).advancePC
  peel_ite heval, (u && opcode == 0b01001#5 && !(size == 0b11#2 && !q)) => exact (h0.writeVReg128 rd _).advancePC
  peel_ite heval, (!u && opcode == 0b01010#5 && !(size == 0b11#2 && !q)) => exact (h0.writeVReg128 rd _).advancePC
  peel_ite heval, (u && opcode == 0b00101#5 && size == 0b00#2) => exact (h0.writeVReg128 rd _).advancePC
  peel_ite heval, (!u && opcode == 0b00101#5 && size == 0b00#2) => exact (h0.writeVReg128 rd _).advancePC
  have hext : Arm64.evalSimdTwoRegMiscExt q u size opcode (s0.readVReg128 rd) (s.readVReg128 rn) =
      Arm64.evalSimdTwoRegMiscExt q u size opcode (s.readVReg128 rd) (s.readVReg128 rn) ∧
      Arm64.evalSimdTwoRegMiscExtSatFlags q u size opcode (s0.readVReg128 rd) (s.readVReg128 rn) =
      Arm64.evalSimdTwoRegMiscExtSatFlags q u size opcode (s.readVReg128 rd) (s.readVReg128 rn) := by
    cases hrr : (opcode == 0b00110#5 || opcode == 0b00011#5 ||
        (q && (opcode == 0b10010#5 || opcode == 0b10100#5)))
    · have h03 : (opcode == 0b00011#5) = false :=
        (Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp hrr).1).2
      exact ⟨evalSimdTwoRegMiscExt_congr_vd q u size opcode _ _ _ hrr,
             evalSimdTwoRegMiscExtSatFlags_congr_vd q u size opcode _ _ _ h03⟩
    · rw [h0.readVReg128_eq (of_not_or hrdOpt hrr)]; exact ⟨rfl, rfl⟩
  rw [hext.1, hext.2] at heval ⊢; exact h0.applySimdSatResult_ok rd heval

private theorem pureRel_simdTbl {rm env s0 s} (h0 : PureRel rm rm env s0 s s0 s)
    {q isTbx : Bool} {rmReg rn rd : BitVec 5} {len : BitVec 2}
    (hrn0 : (getVRegTag rm rn == .concrete) = true)
    (hrn1 : (decide (len.toNat < 1) || (getVRegTag rm (rn + 1#5) == .concrete)) = true)
    (hrn2 : (decide (len.toNat < 2) || (getVRegTag rm (rn + 2#5) == .concrete)) = true)
    (hrn3 : (decide (len.toNat < 3) || (getVRegTag rm (rn + 3#5) == .concrete)) = true)
    (hrm : (getVRegTag rm rmReg == .concrete) = true)
    (htbx : (!isTbx || (getVRegTag rm rd == .concrete)) = true) :
    PureRel rm (setVRegTag rm rd .concrete) env s0 s
      (execInstPure (.simdTbl q rmReg len isTbx rn rd) s0)
      (execInstPure (.simdTbl q rmReg len isTbx rn rd) s) := by
  simp only [execInstPure, h0.readVReg128_eq hrm]
  have htbl : ∀ i : Nat, i < 16 * (len.toNat + 1) →
      s0.readVReg128 (rn + BitVec.ofNat 5 (i / 16)) = s.readVReg128 (rn + BitVec.ofNat 5 (i / 16)) := by
    intro i hi
    have hdiv : i / 16 ≤ len.toNat := by omega
    have hlen : len.toNat < 4 := len.isLt
    have hq : i / 16 = 0 ∨ i / 16 = 1 ∨ i / 16 = 2 ∨ i / 16 = 3 := by omega
    rcases hq with hq | hq | hq | hq
    · rw [hq]; simpa using h0.readVReg128_eq hrn0
    · rw [hq]; exact h0.readVReg128_eq (of_or_false hrn1 (decide_eq_false (by omega)))
    · rw [hq]; exact h0.readVReg128_eq (of_or_false hrn2 (decide_eq_false (by omega)))
    · rw [hq]; exact h0.readVReg128_eq (of_or_false hrn3 (decide_eq_false (by omega)))
  refine (h0.writeVReg128_eq rd ?_).advancePC
  congr 1; congr 1; congr 1; funext i acc
  split
  · rename_i hlt; rw [htbl _ hlt]
  · cases isTbx
    · rfl
    · rw [h0.readVReg128_eq (of_not_or htbx rfl)]

/-! ## Master Pure-Concrete Execution Soundness Theorem -/

/-- Executing any non-memory, non-syscall instruction whose input registers are all `.concrete`
under `fastEvalInstPlaced` preserves `RelocAgrees` (clearing destination tag(s) via
`clearInstDestTags`) and `Mem.KeepsFrozen`. -/
theorem relocEvalPureConcrete_sound
    {inst : Instr} {st : RelocState} {fs' : FastState}
    {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s)
    (hconc : instInputsConcrete inst st.rm = true)
    (heval : fastEvalInstPlaced inst st.fs = some fs') :
    inst ≠ .system false 0#16 ∧
    RelocAgrees { fs := fs', rm := clearInstDestTags inst st.rm } env (execInstPure inst s) ∧
    s.mem.KeepsFrozen (execInstPure inst s).mem := by
  have hnot : inst ≠ .system false 0#16 := fun hsys => by subst hsys; nomatch hconc
  let s0 : State := FastState.toState st.fs
  have hs0 : st.fs.Agrees s0 := FastState.toState_agrees st.fs
  let prog : Program := { (default : Program) with svc := Arm64.Syscall.standard }
  obtain ⟨s0', hstep0, hag0, _⟩ :=
    Symbolic.BugInjection.Proofs.CliExec.SyscallSoundnessPlaced.fastEvalInstPlaced_sound
      (prog := prog) rfl hs0 heval
  have hs0'_eq : s0' = execInstPure inst s0 := by
    simpa [Symbolic.BugInjection.Proofs.CliExec.FastEvalScalar.InstStepDet, hnot] using hstep0
  subst hs0'_eq
  have h0 : PureRel st.rm st.rm env s0 s s0 s := PureRel.of_relocAgrees hag
  refine ⟨hnot, PureRel.to_relocAgrees hag hag0 ?_⟩
  cases inst with
  | adr _ rd _ =>
    dsimp only [clearInstDestTags]; simp only [execInstPure, h0.pc]; exact (h0.writeReg64 rd _).advancePC
  | addSubImm w _ rd _ _ _ =>
    dsimp only [instInputsConcrete] at hconc; dsimp only [clearInstDestTags]
    simp only [execInstPure, Arm64.execAddSubImm, h0.readReg_eq w hconc]; exact ((h0.writeReg w rd _).setOptPState _).advancePC
  | logicalImm w _ rd _ _ =>
    dsimp only [instInputsConcrete] at hconc; dsimp only [clearInstDestTags]
    simp only [execInstPure, Arm64.execLogicalImm, h0.readReg_eq w hconc, h0.pstate]; exact ((h0.writeReg w rd _).setOptPState _).advancePC
  | moveWide w op rd _ _ =>
    dsimp only [instInputsConcrete] at hconc; dsimp only [clearInstDestTags]; simp only [execInstPure, Arm64.execMoveWide]
    cases op with
    | MOVZ | MOVN => exact (h0.writeReg w rd _).advancePC
    | MOVK => simp only [h0.readReg_eq w (of_or_false hconc (by decide))]; exact (h0.writeReg w rd _).advancePC
  | bitfield w op rd _ _ _ =>
    dsimp only [instInputsConcrete] at hconc; dsimp only [clearInstDestTags]; simp only [Bool.and_eq_true] at hconc
    simp only [execInstPure, Arm64.execBitfield, h0.readReg_eq w hconc.1]
    cases op with
    | BFM => simp only [h0.readReg_eq w (of_or_false hconc.2 (by decide))]; exact (h0.writeReg w rd _).advancePC
    | SBFM | UBFM => rw [evalBitfield_congr_dst w (by nofun) (s0.readReg w rd) (s.readReg w rd)]; exact (h0.writeReg w rd _).advancePC
  | extr w rd _ _ _ =>
    dsimp only [instInputsConcrete] at hconc; dsimp only [clearInstDestTags]; simp only [Bool.and_eq_true] at hconc
    simp only [execInstPure, h0.readReg32_eq hconc.1, h0.readReg32_eq hconc.2, h0.readReg64_eq hconc.1, h0.readReg64_eq hconc.2]
    exact (h0.writeReg w rd _).advancePC
  | logicalShift w _ rd _ _ _ _ =>
    dsimp only [instInputsConcrete] at hconc; dsimp only [clearInstDestTags]; simp only [Bool.and_eq_true] at hconc
    simp only [execInstPure, Arm64.execLogicalShift, h0.readReg_eq w hconc.1, h0.readReg_eq w hconc.2, h0.pstate]
    exact ((h0.writeReg w rd _).setOptPState _).advancePC
  | addSubShift w _ rd _ _ _ _ =>
    dsimp only [instInputsConcrete] at hconc; dsimp only [clearInstDestTags]; simp only [Bool.and_eq_true] at hconc
    simp only [execInstPure, Arm64.execAddSubShift, h0.readReg_eq w hconc.1, h0.readReg_eq w hconc.2]
    exact ((h0.writeReg w rd _).setOptPState _).advancePC
  | addSubExt w _ rd _ _ _ _ =>
    dsimp only [instInputsConcrete] at hconc; dsimp only [clearInstDestTags]; simp only [Bool.and_eq_true] at hconc
    simp only [execInstPure, Arm64.execAddSubExt, h0.readReg_eq w hconc.1, h0.readReg64_eq hconc.2]
    exact ((h0.writeReg w rd _).setOptPState _).advancePC
  | addSubCarry w _ rd _ _ =>
    dsimp only [instInputsConcrete] at hconc; dsimp only [clearInstDestTags]; simp only [Bool.and_eq_true] at hconc
    simp only [execInstPure, Arm64.execAddSubCarry, h0.readReg_eq w hconc.1, h0.readReg_eq w hconc.2, h0.pstate]
    exact ((h0.writeReg w rd _).setOptPState _).advancePC
  | condCompareReg w _ _ _ _ _ =>
    dsimp only [instInputsConcrete] at hconc; dsimp only [clearInstDestTags]; simp only [Bool.and_eq_true] at hconc
    simp only [execInstPure, Arm64.execCondCompare, h0.readReg_eq w hconc.1, h0.readReg_eq w hconc.2, h0.pstate]
    split <;> first | exact (h0.setOptPState _).advancePC | exact (h0.setPState _).advancePC
  | condCompareImm w _ _ _ _ _ =>
    dsimp only [instInputsConcrete] at hconc; dsimp only [clearInstDestTags]
    simp only [execInstPure, Arm64.execCondCompare, h0.readReg_eq w hconc, h0.pstate]
    split <;> first | exact (h0.setOptPState _).advancePC | exact (h0.setPState _).advancePC
  | condSelect w _ rd _ _ _ =>
    dsimp only [instInputsConcrete] at hconc; dsimp only [clearInstDestTags]; simp only [Bool.and_eq_true] at hconc
    simp only [execInstPure, Arm64.execCondSelect, h0.readReg_eq w hconc.1, h0.readReg_eq w hconc.2, h0.pstate]
    exact (h0.writeReg w rd _).advancePC
  | dataProc1 w _ rd _ =>
    dsimp only [instInputsConcrete] at hconc; dsimp only [clearInstDestTags]
    simp only [execInstPure, Arm64.execDataProc1, h0.readReg_eq w hconc]; exact (h0.writeReg w rd _).advancePC
  | dataProc2 w _ rd _ _ =>
    dsimp only [instInputsConcrete] at hconc; dsimp only [clearInstDestTags]; simp only [Bool.and_eq_true] at hconc
    simp only [execInstPure, Arm64.execDataProc2, h0.readReg_eq w hconc.1, h0.readReg_eq w hconc.2]
    exact (h0.writeReg w rd _).advancePC
  | dataProc3 w _ rd _ _ _ =>
    dsimp only [instInputsConcrete] at hconc; dsimp only [clearInstDestTags]; simp only [Bool.and_eq_true] at hconc
    simp only [execInstPure, Arm64.execDataProc3, h0.readReg32_eq hconc.1.1, h0.readReg32_eq hconc.1.2,
      h0.readReg32_eq hconc.2, h0.readReg64_eq hconc.1.1, h0.readReg64_eq hconc.1.2, h0.readReg64_eq hconc.2]
    exact (h0.writeReg w rd _).advancePC
  | b _ => dsimp only [clearInstDestTags]; simp only [execInstPure, h0.pc]; exact h0.setPC _
  | bl _ => dsimp only [clearInstDestTags]; simp only [execInstPure, h0.pc]; exact (h0.writeReg64 Reg.lr _).setPC _
  | bCond _ _ =>
    dsimp only [clearInstDestTags]; simp only [execInstPure, h0.pstate, h0.pc]
    split <;> first | exact h0.setPC _ | exact h0.advancePC
  | cbz w isNonZero _ _ =>
    dsimp only [instInputsConcrete] at hconc; dsimp only [clearInstDestTags]
    simp only [execInstPure, h0.readReg_eq w hconc, h0.pc]
    cases isNonZero <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split <;> first | exact h0.setPC _ | exact h0.advancePC
  | tbz _ _ _ _ _ =>
    dsimp only [instInputsConcrete] at hconc; dsimp only [clearInstDestTags]
    simp only [execInstPure, h0.readReg64_eq hconc, h0.pc]; split <;> first | exact h0.setPC _ | exact h0.advancePC
  | br _ | ret _ => dsimp only [instInputsConcrete] at hconc; dsimp only [clearInstDestTags]; simp only [execInstPure, h0.readReg64_eq hconc]; exact h0.setPC _
  | blr _ => dsimp only [instInputsConcrete] at hconc; dsimp only [clearInstDestTags]; simp only [execInstPure, h0.readReg64_eq hconc, h0.pc]; exact (h0.writeReg64 Reg.lr _).setPC _
  | nop | hint _ | prfm _ _ | prfmLit _ _ | barrier _ _ => dsimp only [clearInstDestTags]; simp only [execInstPure]; exact h0.advancePC
  | sysReg _ _ _ => exact pureRel_sysReg h0 hs0 hconc heval
  | aes op vd _ =>
    dsimp only [instInputsConcrete] at hconc; dsimp only [clearInstDestTags]; simp only [execInstPure]
    cases op with
    | AESE | AESD => simp only [Bool.and_eq_true] at hconc; simp only [h0.readVReg128_eq hconc.1, h0.readVReg128_eq hconc.2]; exact (h0.writeVReg128 vd _).advancePC
    | AESMC | AESIMC => simp only [h0.readVReg128_eq hconc]; exact (h0.writeVReg128_eq vd rfl).advancePC
  | cryptoSha2Reg _ rn rd =>
    dsimp only [instInputsConcrete] at hconc; dsimp only [clearInstDestTags]; simp only [Bool.and_eq_true, Bool.or_eq_true] at hconc
    simp only [fastEvalInstPlaced, Symbolic.BugInjection.Proofs.CliExec.FastEval.fastEvalInst,
      Symbolic.BugInjection.Proofs.CliExec.FastEval.fastExecCryptoSha2Reg, FastState.readVReg128_eq hs0] at heval
    simp only [execInstPure, h0.readVReg128_eq hconc.1] at heval ⊢
    rcases hconc.2 with h0op | hrd
    · have hop := eq_of_beq h0op; subst hop
      rw [show Arm64.evalCryptoSha2Reg 0#5 (s0.readVReg128 rd) (s.readVReg128 rn) =
          Arm64.evalCryptoSha2Reg 0#5 (s.readVReg128 rd) (s.readVReg128 rn) from rfl] at heval ⊢
      exact h0.applySimdResult_ok rd heval
    · rw [h0.readVReg128_eq hrd] at heval ⊢; exact h0.applySimdResult_ok rd heval
  | cryptoSha3Reg _ _ _ rd =>
    dsimp only [instInputsConcrete] at hconc; dsimp only [clearInstDestTags]; simp only [Bool.and_eq_true] at hconc
    simp only [fastEvalInstPlaced, Symbolic.BugInjection.Proofs.CliExec.FastEval.fastEvalInst,
      Symbolic.BugInjection.Proofs.CliExec.FastEval.fastExecCryptoSha3Reg, FastState.readVReg128_eq hs0] at heval
    simp only [execInstPure, h0.readVReg128_eq hconc.1.1, h0.readVReg128_eq hconc.1.2, h0.readVReg128_eq hconc.2] at heval ⊢
    exact h0.applySimdResult_ok rd heval
  | cryptoSha512Reg2 _ rd =>
    dsimp only [instInputsConcrete] at hconc; dsimp only [clearInstDestTags]; simp only [Bool.and_eq_true] at hconc
    simp only [execInstPure, h0.readVReg128_eq hconc.1, h0.readVReg128_eq hconc.2]; exact (h0.writeVReg128 rd _).advancePC
  | cryptoSha512Reg3 _ _ _ rd =>
    dsimp only [instInputsConcrete] at hconc; dsimp only [clearInstDestTags]; simp only [Bool.and_eq_true, Bool.or_eq_true] at hconc
    simp only [execInstPure, h0.readVReg128_eq hconc.1.1, h0.readVReg128_eq hconc.1.2]
    rcases hconc.2 with h3op | hrd
    · have hop := eq_of_beq h3op; subst hop; exact (h0.writeVReg128_eq rd (by simp [Arm64.evalCryptoSha512Reg3])).advancePC
    · rw [h0.readVReg128_eq hrd]; exact (h0.writeVReg128 rd _).advancePC
  | cryptoSha3FourReg _ _ _ _ rd =>
    dsimp only [instInputsConcrete] at hconc; dsimp only [clearInstDestTags]; simp only [Bool.and_eq_true] at hconc
    simp only [execInstPure, h0.readVReg128_eq hconc.1.1, h0.readVReg128_eq hconc.1.2, h0.readVReg128_eq hconc.2]
    exact (h0.writeVReg128 rd _).advancePC
  | cryptoXar _ _ _ rd | simdPmull _ _ _ _ rd =>
    dsimp only [instInputsConcrete] at hconc; dsimp only [clearInstDestTags]; simp only [Bool.and_eq_true] at hconc
    simp only [execInstPure, h0.readVReg128_eq hconc.1, h0.readVReg128_eq hconc.2]; exact (h0.writeVReg128 rd _).advancePC
  | fmovGprVec _ _ _ _ _ _ => exact pureRel_fmovGprVec h0 hconc heval
  | fpCompare _ _ _ _ _ =>
    dsimp only [instInputsConcrete] at hconc; dsimp only [clearInstDestTags]; simp only [Bool.and_eq_true, Bool.or_eq_true] at hconc
    simp only [execInstPure, h0.readVReg32_eq hconc.1, h0.readVReg64_eq hconc.1]
    split
    · rcases hconc.2 with hz | hrm
      · simp only [hz, ↓reduceIte]
        split <;> first | exact ((h0.setPState _).orFpsr _).advancePC | (split <;> first | exact ((h0.setPState _).orFpsr _).advancePC | exact h0.setStatus _)
      · simp only [h0.readVReg32_eq hrm, h0.readVReg64_eq hrm]
        split <;> first | exact ((h0.setPState _).orFpsr _).advancePC | (split <;> first | exact ((h0.setPState _).orFpsr _).advancePC | exact h0.setStatus _)
    · exact h0.setStatus _
  | simdImmShift _ _ _ _ _ _ _ => exact pureRel_simdImmShift h0 hs0 hconc heval
  | simdInsDup _ _ _ _ _ _ => exact pureRel_simdInsDup h0 hconc heval
  | simdThreeSame _ _ _ _ _ _ _ =>
    dsimp only [instInputsConcrete] at hconc; simp only [Bool.and_eq_true] at hconc
    exact pureRel_simdThreeSame h0 hs0 hconc.1.1 hconc.1.2 hconc.2 heval
  | simdTwoRegMisc _ _ _ _ _ _ =>
    dsimp only [instInputsConcrete] at hconc; simp only [Bool.and_eq_true] at hconc
    exact pureRel_simdTwoRegMisc h0 hs0 hconc.1 hconc.2 heval
  | simdAcrossLanes q u size opcode _ rd =>
    dsimp only [instInputsConcrete] at hconc; dsimp only [clearInstDestTags]
    simp only [fastEvalInstPlaced, Symbolic.BugInjection.Proofs.CliExec.FastEval.fastEvalInst,
      Symbolic.BugInjection.Proofs.CliExec.FastEval.fastExecSimdAcrossLanes] at heval
    simp only [execInstPure, h0.readVReg128_eq hconc]
    peel_ite heval, (u && opcode == 0b01010#5 && !(size == 0b10#2 && !q) && size != 0b11#2) => exact (h0.writeVReg128 rd _).advancePC
    peel_none heval, (opcode == 0b01100#5 || opcode == 0b11100#5 || opcode == 0b01111#5 || opcode == 0b11111#5)
    peel_none heval, ((size == 0b10#2 && !q) || size == 0b11#2)
    peel_ite heval, (opcode == 0b00011#5 || (!u && opcode == 0b11011#5)) => exact (h0.writeVReg128 rd _).advancePC
    peel_ite heval, (opcode == 0b01010#5 || opcode == 0b11010#5) => exact (h0.writeVReg128 rd _).advancePC
    nomatch heval
  | simdExt q _ imm4 _ rd =>
    dsimp only [instInputsConcrete] at hconc; dsimp only [clearInstDestTags]; simp only [Bool.and_eq_true] at hconc
    simp only [fastEvalInstPlaced, Symbolic.BugInjection.Proofs.CliExec.FastEval.fastEvalInst,
      Symbolic.BugInjection.Proofs.CliExec.FastEval.fastExecSimdExt] at heval
    simp only [execInstPure, h0.readVReg128_eq hconc.1, h0.readVReg128_eq hconc.2]
    peel_none heval, (!q && imm4.getLsbD 3)
    cases q <;> first | exact (h0.writeVReg64 rd _).advancePC | exact (h0.writeVReg128 rd _).advancePC
  | simdTbl _ _ _ _ _ _ =>
    dsimp only [instInputsConcrete] at hconc; simp only [Bool.and_eq_true] at hconc
    rcases hconc with ⟨⟨⟨⟨⟨hrn0, hrn1⟩, hrn2⟩, hrn3⟩, hrm⟩, htbx⟩
    exact pureRel_simdTbl h0 hrn0 hrn1 hrn2 hrn3 hrm htbx
  | simdPermute q size _ opcode _ rd =>
    dsimp only [instInputsConcrete] at hconc; dsimp only [clearInstDestTags]; simp only [Bool.and_eq_true] at hconc
    simp only [fastEvalInstPlaced, Symbolic.BugInjection.Proofs.CliExec.FastEval.fastEvalInst,
      Symbolic.BugInjection.Proofs.CliExec.FastEval.fastExecSimdPermute] at heval
    simp only [execInstPure, h0.readVReg128_eq hconc.1, h0.readVReg128_eq hconc.2]
    peel_ite heval, ((opcode == 0b001#3 || opcode == 0b101#3 || opcode == 0b011#3 || opcode == 0b111#3) && !(size == 0b11#2 && !q)) => exact (h0.writeVReg128 rd _).advancePC
    peel_ite heval, ((opcode == 0b010#3 || opcode == 0b110#3) && !(size == 0b11#2 && !q)) => exact (h0.writeVReg128 rd _).advancePC
    nomatch heval
  | simdThreeDiff q u size _ opcode _ rd =>
    dsimp only [instInputsConcrete] at hconc; dsimp only [clearInstDestTags]; simp only [Bool.and_eq_true] at hconc
    simp only [fastEvalInstPlaced, Symbolic.BugInjection.Proofs.CliExec.FastEval.fastEvalInst,
      Symbolic.BugInjection.Proofs.CliExec.FastEval.fastExecSimdThreeDiff] at heval
    simp only [execInstPure, h0.readVReg128_eq hconc.1.1, h0.readVReg128_eq hconc.1.2]
    by_cases hv : Arm64.validSimdThreeDiff size opcode = true
    · simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      refine (h0.writeVReg128_eq rd ?_).advancePC
      cases hrr : ((q && (opcode == 4#4 || opcode == 6#4)) || opcode == 5#4 || opcode == 8#4 || opcode == 10#4)
      · exact evalSimdThreeDiff_congr_vd q u size opcode _ _ _ _ hrr
      · rw [h0.readVReg128_eq (of_not_or hconc.2 hrr)]
    simp only [hv, Bool.not_false, ↓reduceIte] at heval; nomatch heval
  | simdAddpScalar _ rd => dsimp only [instInputsConcrete] at hconc; dsimp only [clearInstDestTags]; simp only [execInstPure, h0.readVReg128_eq hconc]; exact (h0.writeVReg64 rd _).advancePC
  | simdDupScalar imm5 _ rd =>
    dsimp only [instInputsConcrete] at hconc; dsimp only [clearInstDestTags]
    simp only [fastEvalInstPlaced, Symbolic.BugInjection.Proofs.CliExec.FastEval.fastEvalInst,
      Symbolic.BugInjection.Proofs.CliExec.FastEval.fastExecSimdDupScalar] at heval
    simp only [execInstPure, h0.readVReg128_eq hconc]
    peel_none heval, (imm5.extractLsb' 0 4 == 0#4)
    exact (h0.writeVReg128 rd _).advancePC
  | simdShlScalar _ _ rd => dsimp only [instInputsConcrete] at hconc; dsimp only [clearInstDestTags]; simp only [execInstPure, h0.readVReg64_eq hconc]; exact (h0.writeVReg64 rd _).advancePC
  | _ => nomatch hconc

end

end BugInjection.Proofs.Spec.CliExec.Reloc.FastToState
