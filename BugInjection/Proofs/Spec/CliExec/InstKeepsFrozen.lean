/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import Mathlib.Tactic.Set
public import BugInjection.Proofs.Spec.CliExec.RadixMemAux
public import BugInjection.Proofs.Spec.CliExec.RadixMem
public import BugInjection.Proofs.Spec.CliExec.FastState
public import BugInjection.Proofs.Spec.CliExec.FastEvalAlu
public import BugInjection.Proofs.Spec.CliExec.FastEvalScalar
public import BugInjection.Proofs.Spec.CliExec.FastEvalSimd
public import BugInjection.Proofs.Spec.CliExec.FastEval
public import BugInjection.Proofs.Spec.CliExec.FastSyscalls
public import BugInjection.Proofs.Spec.CliExec.PlacedExecCore
public import BugInjection.Proofs.Spec.CliExec.SyscallFsSound

/-!
# `Memory.KeepsFrozen` Preservation for Non-Syscall Instructions (`InstKeepsFrozen`)

Proves `cells_eq_of_keepsFrozen`, `keepsFrozen_of_fastMem_eq`, `fastExecStxr_keepsFrozen`, and
`fastEvalInst_keepsFrozen`, showing that every non-syscall instruction evaluated by
`FastEval.fastEvalInst` or `PlacedExecCore.fastExecStxr` preserves frozen bytes (`Memory.KeepsFrozen`).
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.CliExec.InstKeepsFrozen

open Arm64 Arm64.Mem
open Symbolic.BugInjection.Proofs.CliExec.RadixMem
open Symbolic.BugInjection.Proofs.CliExec.FastState
open Symbolic.BugInjection.Proofs.CliExec.FastSyscalls
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecCore
open Symbolic.BugInjection.Proofs.CliExec.SyscallFsSound

theorem cells_eq_of_keepsFrozen {m1 m2 : Memory} {a : BitVec 64}
    (hkf : m1.KeepsFrozen m2) (hf : m1.Frozen a) :
    m2.cells a = m1.cells a := by
  obtain ⟨hr, hp, hv⟩ := hkf a hf
  unfold Mem.Frozen at hf
  cases hc1 : m1.cells a with
  | none => simp [Mem.perm, hc1] at hf
  | some cb1 =>
    rcases cb1 with ⟨op1, b1⟩
    cases op1 with
    | none => simp [Mem.perm, hc1] at hf
    | some pv1 =>
      rcases pv1 with ⟨p1, v1⟩
      cases hc2 : m2.cells a with
      | none => simp [Mem.perm, hc1, hc2] at hp
      | some cb2 =>
        rcases cb2 with ⟨op2, b2⟩
        cases op2 with
        | none => simp [Mem.perm, hc1, hc2] at hp
        | some pv2 =>
          rcases pv2 with ⟨p2, v2⟩
          simp only [Mem.read8, hc1, hc2] at hr
          simp only [Mem.perm, hc1, hc2, Option.some.injEq] at hp
          simp only [Mem.vmMeta, hc1, hc2, Option.some.injEq] at hv
          subst hr hp hv
          rfl

theorem keepsFrozen_of_fastMem_eq {fs fs' : FastState} {s s' : State}
    (hag : fs.Agrees s) (hag' : fs'.Agrees s') (hmem : fs'.mem = fs.mem) :
    s.mem.KeepsFrozen s'.mem := by
  apply keepsFrozen_of_cells_eq
  intro a _
  exact (hag'.mem a).symm.trans ((congrArg (·.cellAt a) hmem).trans (hag.mem a))

theorem keepsFrozen_of_fastMem_agrees {s s' : State} {m' : Memory}
    {fm' : FastMem} (hag' : fm'.Agrees m') (hag_s' : fm'.Agrees s'.mem)
    (hkf : s.mem.KeepsFrozen m') :
    s.mem.KeepsFrozen s'.mem := by
  apply keepsFrozen_of_cells_eq
  intro a hf
  exact (hag_s' a).symm.trans ((hag' a).trans (cells_eq_of_keepsFrozen hkf hf))

@[simp] private theorem writeReg64_mem (fs : FastState) (r : Reg) (v : BitVec 64) :
    (fs.writeReg64 r v).mem = fs.mem := by
  rcases fs with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  cases r with
  | gpr idx => simp only [FastState.writeReg64]; split <;> rfl
  | sp => simp only [FastState.writeReg64]; split <;> rfl
  | xzr => rfl

@[simp] private theorem writeReg32_mem (fs : FastState) (r : Reg) (v : BitVec 32) :
    (fs.writeReg32 r v).mem = fs.mem := writeReg64_mem fs r _

@[simp] private theorem writeReg_mem (fs : FastState) (w : Width) (r : Reg) (v : BitVec 64) :
    (fs.writeReg w r v).mem = fs.mem := writeReg64_mem fs r _

@[simp] private theorem writeVReg128_mem (fs : FastState) (idx : BitVec 5) (v : BitVec 128) :
    (fs.writeVReg128 idx v).mem = fs.mem := by
  rcases fs with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩; rfl

@[simp] private theorem writeVReg64_mem (fs : FastState) (idx : BitVec 5) (v : BitVec 64) :
    (fs.writeVReg64 idx v).mem = fs.mem := writeVReg128_mem fs idx _

@[simp] private theorem writeVReg32_mem (fs : FastState) (idx : BitVec 5) (v : BitVec 32) :
    (fs.writeVReg32 idx v).mem = fs.mem := writeVReg128_mem fs idx _

@[simp] private theorem setPC_mem (fs : FastState) (pc : BitVec 64) :
    (fs.setPC pc).mem = fs.mem := by
  rcases fs with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  simp only [FastState.setPC]; split <;> rfl

@[simp] private theorem advancePC_mem (fs : FastState) :
    fs.advancePC.mem = fs.mem := setPC_mem fs _

@[simp] private theorem setPState_mem (fs : FastState) (ps : PState) :
    (fs.setPState ps).mem = fs.mem := by
  rcases fs with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rcases ps with ⟨_, _, _, _⟩; rfl

@[simp] private theorem applyOptPState_mem (fs : FastState) (ops : Option PState) :
    (FastEvalScalar.applyOptPState fs ops).mem = fs.mem := by
  cases ops <;> simp [FastEvalScalar.applyOptPState]

@[simp] private theorem applyWriteback_mem (fs : FastState) (wb : Option (Reg × BitVec 64)) :
    (FastEvalScalar.applyWriteback fs wb).mem = fs.mem := by
  rcases wb with _ | ⟨_, _⟩ <;> simp [FastEvalScalar.applyWriteback]

@[simp] private theorem setFpsr_mem (fs : FastState) (f : BitVec 32) :
    (fs.setFpsr f).mem = fs.mem := by
  simp [FastState.setFpsr, RadixMemAux.withForcedBV_eq, FastState.withFields_eq]

@[simp] private theorem orFpsr_mem (fs : FastState) (f : BitVec 32) :
    (fs.orFpsr f).mem = fs.mem := setFpsr_mem fs _

@[simp] private theorem setStatus_mem (fs : FastState) (st : ExecStatus) :
    (fs.setStatus st).mem = fs.mem := by
  simp [FastState.setStatus, RadixMemAux.withForcedExecStatus_eq, FastState.withFields_eq]

@[simp] private theorem setTpidrEl0_mem (fs : FastState) (v : BitVec 64) :
    (FastEvalScalar.setTpidrEl0 fs v).mem = fs.mem := by
  simp [FastEvalScalar.setTpidrEl0, RadixMemAux.withForcedBV_eq, FastState.withFields_eq]

@[simp] private theorem setMem_mem (fs : FastState) (fm : FastMem) :
    (fs.setMem fm).mem = fm := by
  rcases fs with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rcases fm with ⟨_, _, _⟩; rfl

@[simp] private theorem fastExecAddSubImm_mem (w : Width) (op : AddSubOp) (rd rn : Reg)
    (imm12 : BitVec 12) (shift12 : Bool) (fs : FastState) :
    (FastEvalScalar.fastExecAddSubImm w op rd rn imm12 shift12 fs).mem = fs.mem := by
  simp [FastEvalScalar.fastExecAddSubImm]

@[simp] private theorem fastExecAddSubShift_mem (w : Width) (op : AddSubOp) (rd rn rm : Reg)
    (sh : ShiftType) (amt : Nat) (fs : FastState) :
    (FastEvalScalar.fastExecAddSubShift w op rd rn rm sh amt fs).mem = fs.mem := by
  simp [FastEvalScalar.fastExecAddSubShift]

@[simp] private theorem fastExecAddSubExt_mem (w : Width) (op : AddSubOp) (rd rn rm : Reg)
    (ext : ExtendType) (amt : Nat) (fs : FastState) :
    (FastEvalScalar.fastExecAddSubExt w op rd rn rm ext amt fs).mem = fs.mem := by
  simp [FastEvalScalar.fastExecAddSubExt]

@[simp] private theorem fastExecLogicalImm_mem (w : Width) (op : LogicalOp) (rd rn : Reg)
    (mask : BitVec 64) (fs : FastState) :
    (FastEvalScalar.fastExecLogicalImm w op rd rn mask fs).mem = fs.mem := by
  simp [FastEvalScalar.fastExecLogicalImm]

@[simp] private theorem fastExecLogicalShift_mem (w : Width) (op : LogicalOp) (rd rn rm : Reg)
    (sh : ShiftType) (amt : Nat) (fs : FastState) :
    (FastEvalScalar.fastExecLogicalShift w op rd rn rm sh amt fs).mem = fs.mem := by
  simp [FastEvalScalar.fastExecLogicalShift]

@[simp] private theorem fastExecMoveWide_mem (w : Width) (op : MoveWideOp) (rd : Reg)
    (imm16 : BitVec 16) (hw : Nat) (fs : FastState) :
    (FastEvalScalar.fastExecMoveWide w op rd imm16 hw fs).mem = fs.mem := by
  simp [FastEvalScalar.fastExecMoveWide]

@[simp] private theorem fastExecBitfield_mem (w : Width) (op : BitfieldOp) (rd rn : Reg)
    (immr imms : Nat) (fs : FastState) :
    (FastEvalScalar.fastExecBitfield w op rd rn immr imms fs).mem = fs.mem := by
  simp [FastEvalScalar.fastExecBitfield]

@[simp] private theorem fastExecExtr_mem (w : Width) (rd rn rm : Reg) (lsb : Nat)
    (fs : FastState) :
    (FastEvalScalar.fastExecExtr w rd rn rm lsb fs).mem = fs.mem := by
  simp [FastEvalScalar.fastExecExtr]

@[simp] private theorem fastExecCondSelect_mem (w : Width) (op : CondSelectOp) (rd rn rm : Reg)
    (cond : CondCode) (fs : FastState) :
    (FastEvalScalar.fastExecCondSelect w op rd rn rm cond fs).mem = fs.mem := by
  simp [FastEvalScalar.fastExecCondSelect]

@[simp] private theorem fastExecCondCompare_mem (w : Width) (isSub isImm : Bool) (rn : Reg)
    (immVal : BitVec 64) (rm : Reg) (nzcv : BitVec 4) (cond : CondCode) (fs : FastState) :
    (FastEvalScalar.fastExecCondCompare w isSub isImm rn immVal rm nzcv cond fs).mem = fs.mem := by
  unfold FastEvalScalar.fastExecCondCompare; split <;> simp

@[simp] private theorem fastExecDataProc1_mem (w : Width) (op : DataProc1Op) (rd rn : Reg)
    (fs : FastState) :
    (FastEvalScalar.fastExecDataProc1 w op rd rn fs).mem = fs.mem := by
  simp [FastEvalScalar.fastExecDataProc1]

@[simp] private theorem fastExecDataProc2_mem (w : Width) (op : DataProc2Op) (rd rn rm : Reg)
    (fs : FastState) :
    (FastEvalScalar.fastExecDataProc2 w op rd rn rm fs).mem = fs.mem := by
  simp [FastEvalScalar.fastExecDataProc2]

@[simp] private theorem fastExecDataProc3_mem (w : Width) (op : DataProc3Op) (rd rn rm ra : Reg)
    (fs : FastState) :
    (FastEvalScalar.fastExecDataProc3 w op rd rn rm ra fs).mem = fs.mem := by
  simp [FastEvalScalar.fastExecDataProc3]

theorem fastExecStxr_keepsFrozen {sz : MemWidth} {rs rn rt : Reg}
    {fs fs' : FastState} {s s' : State}
    (hag : fs.Agrees s) (hag' : fs'.Agrees s')
    (heval : fastExecStxr sz rs rn rt fs = some fs') :
    s.mem.KeepsFrozen s'.mem := by
  unfold fastExecStxr at heval
  dsimp only at heval
  split at heval; · contradiction
  split at heval; · contradiction
  split at heval; · contradiction
  rename_i hncw
  have hcw : s.mem.canWrite (s.readReg64 rn) sz.bytes = true := by
    rw [FastState.readReg64_eq hag rn, FastMem.canWrite_eq hag.mem] at hncw
    cases hb : s.mem.canWrite (s.readReg64 rn) sz.bytes
    · exfalso; exact hncw (by simp [hb])
    · rfl
  have hex_mem : (fastStepExclOracle fs).mem = fs.mem := by simp [fastStepExclOracle]
  split at heval
  · injection heval with heval; subst heval
    apply keepsFrozen_of_fastMem_eq hag hag'
    simp [hex_mem]
  · injection heval with heval; subst heval
    have hfm_eq :
        (((fastStepExclOracle fs).setMem (fs.mem.writeSized sz (fs.readReg64 rn)
          (fs.readReg64 rt))).writeReg .W32 rs 0#64).advancePC.mem =
        fs.mem.writeSized sz (s.readReg64 rn) (fs.readReg64 rt) := by
      simp [FastState.readReg64_eq hag rn]
    have hag_ws := FastMem.writeSized_agrees hag.mem sz (s.readReg64 rn) (fs.readReg64 rt)
    exact keepsFrozen_of_fastMem_agrees hag_ws (hfm_eq ▸ hag'.mem)
      (keepsFrozen_writeSized hcw)

private def OptMemEq (fm : FastMem) : Option FastState → Prop
  | none => True
  | some fs' => fs'.mem = fm

private theorem keepsFrozen_of_optMemEq {fs fs' : FastState} {s s' : State} {e : Option FastState}
    (hag : fs.Agrees s) (hag' : fs'.Agrees s') (heval : e = some fs') (hm : OptMemEq fs.mem e) :
    s.mem.KeepsFrozen s'.mem := by
  rw [heval] at hm
  exact keepsFrozen_of_fastMem_eq hag hag' hm

private theorem optMemEq_none {fm : FastMem} : OptMemEq fm none := trivial

private theorem optMemEq_some {fm : FastMem} {x : FastState} (h : x.mem = fm) :
    OptMemEq fm (some x) := h

private theorem optMemEq_ite {fm : FastMem} {c : Prop} [Decidable c] {a b : Option FastState}
    (ha : OptMemEq fm a) (hb : OptMemEq fm b) : OptMemEq fm (if c then a else b) := by
  split <;> assumption

private theorem optMemEq_fastApplySimdResult (fs : FastState) (rd : BitVec 5)
    (r : Except String (BitVec 128)) :
    OptMemEq fs.mem (FastEval.fastApplySimdResult fs rd r) := by
  cases r <;> simp [FastEval.fastApplySimdResult, OptMemEq]

private theorem optMemEq_fastApplySimdSatResult (fs : FastState) (rd : BitVec 5)
    (r : Except String (BitVec 128)) (satFlags : Option (BitVec 32)) :
    OptMemEq fs.mem (FastEval.fastApplySimdSatResult fs rd r satFlags) := by
  cases r <;> cases satFlags <;> simp [FastEval.fastApplySimdSatResult, OptMemEq]

@[simp] private theorem fastSimdLoadRegs_mem (sz : SimdMemSize) (fm : FastMem) :
    ∀ (k : Nat) (vt : BitVec 5) (ea : BitVec 64) (fs : FastState),
      (FastEval.fastSimdLoadRegs sz fm k vt ea fs).mem = fs.mem
  | 0, _, _, _ => rfl
  | k + 1, vt, ea, fs => by
    simp only [FastEval.fastSimdLoadRegs, fastSimdLoadRegs_mem sz fm k, writeVReg128_mem]

private theorem keepsFrozen_simdStoreRegs (sz : SimdMemSize) (rd : BitVec 5 → BitVec 128) :
    ∀ (k : Nat) (vt : BitVec 5) (ea : BitVec 64) {m : Memory},
      m.canWrite ea (k * sz.bytes) = true →
      m.KeepsFrozen (simdStoreRegs sz rd k vt ea m)
  | 0, _, _, m, _ => keepsFrozen_refl m
  | k + 1, vt, ea, m, hcw => by
    have hmul : (k + 1) * sz.bytes = sz.bytes + k * sz.bytes := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [hmul] at hcw
    obtain ⟨hcw0, hcw_rest⟩ := canWrite_split hcw
    have hkf0 := keepsFrozen_writeSimdSized (val := rd vt) hcw0
    have hcw_rest' : (m.writeSimdSized sz ea (rd vt)).canWrite
        (ea + BitVec.ofNat 64 sz.bytes) (k * sz.bytes) = true := by
      rw [canWrite_congr_perm (perm_writeSimdSized_eq m sz ea (rd vt))]
      exact hcw_rest
    exact keepsFrozen_trans hkf0
      (keepsFrozen_simdStoreRegs sz rd k (vt + 1#5) (ea + BitVec.ofNat 64 sz.bytes) hcw_rest')

macro "close_state_mem" : tactic =>
  `(tactic| repeat (first
      | rfl
      | rw [advancePC_mem]
      | rw [setPC_mem]
      | rw [orFpsr_mem]
      | rw [setFpsr_mem]
      | rw [setPState_mem]
      | rw [setStatus_mem]
      | rw [setTpidrEl0_mem]
      | rw [applyWriteback_mem]
      | rw [applyOptPState_mem]
      | rw [writeReg64_mem]
      | rw [writeReg32_mem]
      | rw [writeReg_mem]
      | rw [writeVReg128_mem]
      | rw [writeVReg64_mem]
      | rw [writeVReg32_mem]
      | rw [fastSimdLoadRegs_mem]
      | rw [fastExecAddSubImm_mem]
      | rw [fastExecAddSubShift_mem]
      | rw [fastExecAddSubExt_mem]
      | rw [fastExecLogicalImm_mem]
      | rw [fastExecLogicalShift_mem]
      | rw [fastExecMoveWide_mem]
      | rw [fastExecBitfield_mem]
      | rw [fastExecExtr_mem]
      | rw [fastExecCondSelect_mem]
      | rw [fastExecCondCompare_mem]
      | rw [fastExecDataProc1_mem]
      | rw [fastExecDataProc2_mem]
      | rw [fastExecDataProc3_mem]))

macro "prove_optMemEq" : tactic =>
  `(tactic| repeat (first
      | exact optMemEq_none
      | exact optMemEq_fastApplySimdResult _ _ _
      | exact optMemEq_fastApplySimdSatResult _ _ _ _
      | (apply optMemEq_some; close_state_mem)
      | apply optMemEq_ite
      | split))

private theorem keepsFrozen_stpSimd_leaf (sz : SimdMemSize) (stepBytes : BitVec 64)
    {vt1 vt2 : BitVec 5} {addr : AddrMode} {fs fs' : FastState} {s s' : State}
    (hag : fs.Agrees s) (hag' : fs'.Agrees s')
    (heval : (if !(fs.mem.canWrite (FastEvalScalar.fastEvalAddrMode fs addr).1 sz.bytes &&
        fs.mem.canWrite ((FastEvalScalar.fastEvalAddrMode fs addr).1 + stepBytes) sz.bytes) then none
      else some (FastEvalScalar.applyWriteback (fs.setMem
        ((fs.mem.writeSimdSized sz (FastEvalScalar.fastEvalAddrMode fs addr).1 (fs.readVReg128 vt1)).writeSimdSized
          sz ((FastEvalScalar.fastEvalAddrMode fs addr).1 + stepBytes) (fs.readVReg128 vt2)))
        (FastEvalScalar.fastEvalAddrMode fs addr).2).advancePC) = some fs') :
    s.mem.KeepsFrozen s'.mem := by
  set ea := (FastEvalScalar.fastEvalAddrMode fs addr).1
  split at heval; · contradiction
  rename_i hncw
  injection heval with heval; subst heval
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at hncw
  rw [FastMem.canWrite_eq hag.mem, FastMem.canWrite_eq hag.mem] at hncw
  have hcw2' : (s.mem.writeSimdSized sz ea (fs.readVReg128 vt1)).canWrite (ea + stepBytes) sz.bytes = true := by
    rw [canWrite_congr_perm (perm_writeSimdSized_eq s.mem sz ea (fs.readVReg128 vt1))]; exact hncw.2
  have hag2 := FastMem.writeSimdSized_agrees
    (FastMem.writeSimdSized_agrees hag.mem sz ea (fs.readVReg128 vt1)) sz (ea + stepBytes) (fs.readVReg128 vt2)
  have hfm : (FastEvalScalar.applyWriteback
      (fs.setMem ((fs.mem.writeSimdSized sz ea (fs.readVReg128 vt1)).writeSimdSized
        sz (ea + stepBytes) (fs.readVReg128 vt2)))
      (FastEvalScalar.fastEvalAddrMode fs addr).2).advancePC.mem =
      (fs.mem.writeSimdSized sz ea (fs.readVReg128 vt1)).writeSimdSized
        sz (ea + stepBytes) (fs.readVReg128 vt2) := by simp
  exact keepsFrozen_of_fastMem_agrees hag2 (hfm ▸ hag'.mem)
    (keepsFrozen_trans (keepsFrozen_writeSimdSized hncw.1) (keepsFrozen_writeSimdSized hcw2'))

private theorem fastExecCas_keepsFrozen {prog : Program}
    {sz : MemWidth} {acq rel : Bool} {rs rn rt : Reg}
    {fs fs' : FastState} {s : State}
    (hag : fs.Agrees s)
    (hag' : fs'.Agrees (prog.evalInst (.cas sz acq rel rs rn rt) s))
    (heval : FastEval.fastExecCas sz rs rn rt fs = some fs') :
    s.mem.KeepsFrozen (prog.evalInst (.cas sz acq rel rs rn rt) s).mem := by
  unfold FastEval.fastExecCas at heval
  dsimp only at heval
  by_cases hsp : (!FastEvalScalar.fastCheckRegSPAligned fs rn) = true
  · simp only [hsp, ↓reduceIte] at heval; cases heval
  simp only [hsp, Bool.false_eq_true, ↓reduceIte] at heval
  by_cases hal : (!sz.isAligned (fs.readReg64 rn)) = true
  · simp only [hal, ↓reduceIte] at heval; cases heval
  simp only [hal, Bool.false_eq_true, ↓reduceIte] at heval
  by_cases hnp : (!(fs.mem.canRead (fs.readReg64 rn) sz.bytes &&
      fs.mem.canWrite (fs.readReg64 rn) sz.bytes)) = true
  · simp only [hnp, ↓reduceIte] at heval; cases heval
  simp only [hnp, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at heval
  subst heval
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at hnp
  rw [FastMem.canWrite_eq hag.mem] at hnp
  have hmem := hag'.mem
  simp only [advancePC_mem, writeReg_mem] at hmem
  have hcond : ∀ (c : Bool),
      (if c then fs.setMem (fs.mem.writeSized sz (fs.readReg64 rn) (fs.readReg64 rt)) else fs).mem.Agrees
        (prog.evalInst (.cas sz acq rel rs rn rt) s).mem →
      s.mem.KeepsFrozen (prog.evalInst (.cas sz acq rel rs rn rt) s).mem := by
    intro c hc; cases c
    · exact keepsFrozen_of_fastMem_agrees hag.mem hc (keepsFrozen_refl s.mem)
    · exact keepsFrozen_of_fastMem_agrees (FastMem.writeSized_agrees hag.mem sz _ _)
        hc (keepsFrozen_writeSized hnp.2)
  exact hcond _ hmem

private theorem fastExecAtomicRmw_keepsFrozen {prog : Program}
    {op : AtomicOp} {sz : MemWidth} {acq rel : Bool} {rs rn rt : Reg}
    {fs fs' : FastState} {s : State}
    (hag : fs.Agrees s)
    (hag' : fs'.Agrees (prog.evalInst (.atomicRmw op sz acq rel rs rn rt) s))
    (heval : FastEval.fastExecAtomicRmw op sz rs rn rt fs = some fs') :
    s.mem.KeepsFrozen (prog.evalInst (.atomicRmw op sz acq rel rs rn rt) s).mem := by
  unfold FastEval.fastExecAtomicRmw at heval
  dsimp only at heval
  by_cases hsp : (!FastEvalScalar.fastCheckRegSPAligned fs rn) = true
  · simp only [hsp, ↓reduceIte] at heval; cases heval
  simp only [hsp, Bool.false_eq_true, ↓reduceIte] at heval
  by_cases hal : (!sz.isAligned (fs.readReg64 rn)) = true
  · simp only [hal, ↓reduceIte] at heval; cases heval
  simp only [hal, Bool.false_eq_true, ↓reduceIte] at heval
  by_cases hnp : (!(fs.mem.canRead (fs.readReg64 rn) sz.bytes &&
      fs.mem.canWrite (fs.readReg64 rn) sz.bytes)) = true
  · simp only [hnp, ↓reduceIte] at heval; cases heval
  simp only [hnp, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at heval
  subst heval
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at hnp
  rw [FastMem.canWrite_eq hag.mem] at hnp
  have hmem := hag'.mem
  simp only [advancePC_mem, writeReg_mem, setMem_mem] at hmem
  exact keepsFrozen_of_fastMem_agrees (FastMem.writeSized_agrees hag.mem sz _ _)
    hmem (keepsFrozen_writeSized hnp.2)

private theorem fastExecSimdLdSt1Single_keepsFrozen {prog : Program}
    {isLoad q postIdx : Bool} {rm : BitVec 5} {opcode : BitVec 3} {sBit : Bool}
    {size : BitVec 2} {rn : Reg} {vt : BitVec 5}
    {fs fs' : FastState} {s : State}
    (hag : fs.Agrees s)
    (hag' : fs'.Agrees (prog.evalInst (.simdLdSt1Single isLoad q postIdx rm opcode sBit size rn vt) s))
    (heval : FastEval.fastExecSimdLdSt1Single isLoad q postIdx rm opcode sBit size rn vt fs = some fs') :
    s.mem.KeepsFrozen (prog.evalInst (.simdLdSt1Single isLoad q postIdx rm opcode sBit size rn vt) s).mem := by
  unfold FastEval.fastExecSimdLdSt1Single at heval
  dsimp only at heval
  by_cases hv : (!validSimdLdSt1Single opcode sBit size) = true
  · simp only [hv, ↓reduceIte] at heval; cases heval
  simp only [hv, Bool.false_eq_true, ↓reduceIte] at heval
  by_cases hsp : (!FastEvalScalar.fastCheckRegSPAligned fs rn) = true
  · simp only [hsp, ↓reduceIte] at heval; cases heval
  simp only [hsp, Bool.false_eq_true, ↓reduceIte] at heval
  set msz : MemWidth :=
    if opcode.extractLsb' 1 2 == 0#2 then .B8
    else if opcode.extractLsb' 1 2 == 1#2 then .H16
    else if size.extractLsb' 0 1 == 0#1 then .W32
    else .X64
  cases isLoad
  · simp only [Bool.false_eq_true, ↓reduceIte] at heval
    by_cases hncw : (!fs.mem.canWrite (fs.readReg64 rn) msz.bytes) = true
    · simp only [hncw, ↓reduceIte] at heval; cases heval
    simp only [hncw, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at heval
    subst heval
    have hcw : s.mem.canWrite (fs.readReg64 rn) msz.bytes = true := by
      rw [FastMem.canWrite_eq hag.mem] at hncw
      cases hb : s.mem.canWrite (fs.readReg64 rn) msz.bytes
      · exact absurd (by simp [hb]) hncw
      · rfl
    have hfm : (if postIdx then
        ((fs.setMem (fs.mem.writeSized msz (fs.readReg64 rn)
          ((getSimdLane (fs.readVReg128 vt) (msz.bytes * 8)
            (simdLdSt1SingleLaneIdx q opcode sBit size)).truncate 64))).writeReg64 rn
          (fs.readReg64 rn +
            if rm == 31#5 then BitVec.ofNat 64 msz.bytes
            else fs.readReg64 (Reg.fromZRBits rm))).advancePC
      else
        (fs.setMem (fs.mem.writeSized msz (fs.readReg64 rn)
          ((getSimdLane (fs.readVReg128 vt) (msz.bytes * 8)
            (simdLdSt1SingleLaneIdx q opcode sBit size)).truncate 64))).advancePC).mem =
        fs.mem.writeSized msz (fs.readReg64 rn)
          ((getSimdLane (fs.readVReg128 vt) (msz.bytes * 8)
            (simdLdSt1SingleLaneIdx q opcode sBit size)).truncate 64) := by
      cases postIdx <;> simp
    exact keepsFrozen_of_fastMem_agrees (FastMem.writeSized_agrees hag.mem msz _ _)
      (hfm ▸ hag'.mem) (keepsFrozen_writeSized hcw)
  · simp only [↓reduceIte] at heval
    by_cases hncr : (!fs.mem.canRead (fs.readReg64 rn) msz.bytes) = true
    · simp only [hncr, ↓reduceIte] at heval; cases heval
    simp only [hncr, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at heval
    subst heval
    apply keepsFrozen_of_fastMem_eq hag hag'
    cases postIdx <;> simp

private theorem fastExecSimdLdSt1Multi_keepsFrozen {prog : Program}
    {isLoad q : Bool} {size : BitVec 2} {nregs : Nat} {rn : Reg}
    {postIdx : Bool} {rm vt : BitVec 5}
    {fs fs' : FastState} {s : State}
    (hag : fs.Agrees s)
    (hag' : fs'.Agrees (prog.evalInst (.simdLdSt1Multi isLoad q size nregs rn postIdx rm vt) s))
    (heval : FastEval.fastExecSimdLdSt1Multi isLoad q nregs rn postIdx rm vt fs = some fs') :
    s.mem.KeepsFrozen (prog.evalInst (.simdLdSt1Multi isLoad q size nregs rn postIdx rm vt) s).mem := by
  unfold FastEval.fastExecSimdLdSt1Multi at heval
  dsimp only at heval
  by_cases hsp : (!FastEvalScalar.fastCheckRegSPAligned fs rn) = true
  · simp only [hsp, ↓reduceIte] at heval; cases heval
  simp only [hsp, Bool.false_eq_true, ↓reduceIte] at heval
  cases isLoad
  · simp only [Bool.false_eq_true, ↓reduceIte] at heval
    by_cases hncw : (!fs.mem.canWrite (fs.readReg64 rn) (nregs * (SimdMemSize.ofQ q).bytes)) = true
    · simp only [hncw, ↓reduceIte] at heval; cases heval
    simp only [hncw, Bool.false_eq_true, ↓reduceIte] at heval
    have hcw : s.mem.canWrite (fs.readReg64 rn) (nregs * (SimdMemSize.ofQ q).bytes) = true := by
      rw [FastMem.canWrite_eq hag.mem] at hncw
      cases hb : s.mem.canWrite (fs.readReg64 rn) (nregs * (SimdMemSize.ofQ q).bytes)
      · exact absurd (by simp [hb]) hncw
      · rfl
    have hag_st := FastEval.fastSimdStoreRegs_agrees (SimdMemSize.ofQ q)
      (rdF := fs.readVReg128) (rdS := fs.readVReg128)
      (fun _ => rfl) nregs vt (fs.readReg64 rn) hag.mem
    have hkf := keepsFrozen_simdStoreRegs (SimdMemSize.ofQ q) fs.readVReg128
      nregs vt (fs.readReg64 rn) hcw
    cases postIdx <;> simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at heval <;> subst heval
    · have hmem := hag'.mem
      simp only [advancePC_mem, setMem_mem] at hmem
      exact keepsFrozen_of_fastMem_agrees hag_st hmem hkf
    · have hmem := hag'.mem
      simp only [advancePC_mem, writeReg64_mem, setMem_mem] at hmem
      exact keepsFrozen_of_fastMem_agrees hag_st hmem hkf
  · simp only [↓reduceIte] at heval
    by_cases hncr : (!fs.mem.canRead (fs.readReg64 rn) (nregs * (SimdMemSize.ofQ q).bytes)) = true
    · simp only [hncr, ↓reduceIte] at heval; cases heval
    simp only [hncr, Bool.false_eq_true, ↓reduceIte] at heval
    cases postIdx <;> simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at heval <;> subst heval
    · apply keepsFrozen_of_fastMem_eq hag hag'
      simp [fastSimdLoadRegs_mem]
    · apply keepsFrozen_of_fastMem_eq hag hag'
      simp [fastSimdLoadRegs_mem]

private theorem fastExecSimdLdStMulti_keepsFrozen {prog : Program}
    {isLoad q : Bool} {size : BitVec 2} {selem : Nat} {rn : Reg}
    {postIdx : Bool} {rm vt : BitVec 5}
    {fs fs' : FastState} {s : State}
    (hag : fs.Agrees s)
    (hag' : fs'.Agrees (prog.evalInst (.simdLdStMulti isLoad q size selem rn postIdx rm vt) s))
    (heval : FastEval.fastExecSimdLdStMulti isLoad q size selem rn postIdx rm vt fs = some fs') :
    s.mem.KeepsFrozen (prog.evalInst (.simdLdStMulti isLoad q size selem rn postIdx rm vt) s).mem := by
  unfold FastEval.fastExecSimdLdStMulti at heval
  dsimp only at heval
  by_cases hbad : ((size == 3#2 && !q) || !(selem == 2 || selem == 3 || selem == 4)) = true
  · simp only [hbad, ↓reduceIte] at heval; cases heval
  simp only [hbad, Bool.false_eq_true, ↓reduceIte] at heval
  by_cases hsp : (!FastEvalScalar.fastCheckRegSPAligned fs rn) = true
  · simp only [hsp, ↓reduceIte] at heval; cases heval
  simp only [hsp, Bool.false_eq_true, ↓reduceIte] at heval
  cases isLoad
  · simp only [Bool.false_eq_true, ↓reduceIte] at heval
    by_cases hncw : (!fs.mem.canWrite (fs.readReg64 rn) (selem * (SimdMemSize.ofQ q).bytes)) = true
    · simp only [hncw, ↓reduceIte] at heval; cases heval
    simp only [hncw, Bool.false_eq_true, ↓reduceIte] at heval
    have hcw : s.mem.canWrite (fs.readReg64 rn) (selem * (SimdMemSize.ofQ q).bytes) = true := by
      rw [FastMem.canWrite_eq hag.mem] at hncw
      cases hb : s.mem.canWrite (fs.readReg64 rn) (selem * (SimdMemSize.ofQ q).bytes)
      · exact absurd (by simp [hb]) hncw
      · rfl
    have hag_st := FastEval.fastSimdStoreRegs_agrees (SimdMemSize.ofQ q)
      (rdF := simdInterleaveChunk q size selem vt fs.readVReg128)
      (rdS := simdInterleaveChunk q size selem vt fs.readVReg128)
      (fun _ => rfl) selem vt (fs.readReg64 rn) hag.mem
    have hkf := keepsFrozen_simdStoreRegs (SimdMemSize.ofQ q)
      (simdInterleaveChunk q size selem vt fs.readVReg128)
      selem vt (fs.readReg64 rn) hcw
    cases postIdx <;> simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at heval <;> subst heval
    · have hmem := hag'.mem
      simp only [advancePC_mem, setMem_mem] at hmem
      exact keepsFrozen_of_fastMem_agrees hag_st hmem hkf
    · have hmem := hag'.mem
      simp only [advancePC_mem, writeReg64_mem, setMem_mem] at hmem
      exact keepsFrozen_of_fastMem_agrees hag_st hmem hkf
  · simp only [↓reduceIte] at heval
    by_cases hncr : (!fs.mem.canRead (fs.readReg64 rn) (selem * (SimdMemSize.ofQ q).bytes)) = true
    · simp only [hncr, ↓reduceIte] at heval; cases heval
    simp only [hncr, Bool.false_eq_true, ↓reduceIte] at heval
    cases postIdx <;> simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at heval <;> subst heval
    · apply keepsFrozen_of_fastMem_eq hag hag'
      by_cases h4 : selem ≥ 4 <;> by_cases h3 : selem ≥ 3 <;> simp [h4, h3]
    · apply keepsFrozen_of_fastMem_eq hag hag'
      by_cases h4 : selem ≥ 4 <;> by_cases h3 : selem ≥ 3 <;> simp [h4, h3]

theorem fastEvalInst_keepsFrozen {prog : Program}
    {inst : Instr} {fs fs' : FastState} {s : State}
    (hag : fs.Agrees s)
    (hag' : fs'.Agrees (prog.evalInst inst s))
    (heval : FastEval.fastEvalInst inst fs = some fs') :
    s.mem.KeepsFrozen (prog.evalInst inst s).mem := by
  unfold FastEval.fastEvalInst at heval
  cases inst with
  | addSubCarry _ _ _ _ _ =>
    refine keepsFrozen_of_optMemEq hag hag' heval ?_
    unfold FastEval.fastExecAddSubCarry; prove_optMemEq
  | cas _ _ _ _ _ _ =>
    exact fastExecCas_keepsFrozen hag hag' heval
  | atomicRmw _ _ _ _ _ _ _ =>
    exact fastExecAtomicRmw_keepsFrozen hag hag' heval
  | ldapr _ _ _ =>
    refine keepsFrozen_of_optMemEq hag hag' heval ?_
    unfold FastEval.fastExecLdapr; prove_optMemEq
  | ldrLit _ _ _ _ =>
    refine keepsFrozen_of_optMemEq hag hag' heval ?_
    unfold FastEval.fastExecLdrLit; prove_optMemEq
  | ldrSimdLit _ _ _ =>
    refine keepsFrozen_of_optMemEq hag hag' heval ?_
    unfold FastEval.fastExecLdrSimdLit; prove_optMemEq
  | hint _ =>
    refine keepsFrozen_of_optMemEq hag hag' heval ?_
    prove_optMemEq
  | prfm _ _ =>
    refine keepsFrozen_of_optMemEq hag hag' heval ?_
    prove_optMemEq
  | prfmLit _ _ =>
    refine keepsFrozen_of_optMemEq hag hag' heval ?_
    prove_optMemEq
  | aes _ _ _ =>
    refine keepsFrozen_of_optMemEq hag hag' heval ?_
    unfold FastEval.fastExecAes; prove_optMemEq
  | cryptoSha2Reg _ _ _ =>
    refine keepsFrozen_of_optMemEq hag hag' heval ?_
    unfold FastEval.fastExecCryptoSha2Reg; prove_optMemEq
  | cryptoSha3Reg _ _ _ _ =>
    refine keepsFrozen_of_optMemEq hag hag' heval ?_
    unfold FastEval.fastExecCryptoSha3Reg; prove_optMemEq
  | cryptoSha512Reg2 _ _ =>
    refine keepsFrozen_of_optMemEq hag hag' heval ?_
    unfold FastEval.fastExecCryptoSha512Reg2; prove_optMemEq
  | cryptoSha512Reg3 _ _ _ _ =>
    refine keepsFrozen_of_optMemEq hag hag' heval ?_
    unfold FastEval.fastExecCryptoSha512Reg3; prove_optMemEq
  | cryptoSha3FourReg _ _ _ _ _ =>
    refine keepsFrozen_of_optMemEq hag hag' heval ?_
    unfold FastEval.fastExecCryptoSha3FourReg; prove_optMemEq
  | cryptoXar _ _ _ _ =>
    refine keepsFrozen_of_optMemEq hag hag' heval ?_
    unfold FastEval.fastExecCryptoXar; prove_optMemEq
  | fmovGprVec _ _ _ _ _ _ =>
    refine keepsFrozen_of_optMemEq hag hag' heval ?_
    unfold FastEval.fastExecFmovGprVec; prove_optMemEq
  | fpCompare _ _ _ _ _ =>
    refine keepsFrozen_of_optMemEq hag hag' heval ?_
    unfold FastEval.fastExecFpCompare; prove_optMemEq
  | simdImmShift _ _ _ _ _ _ _ =>
    refine keepsFrozen_of_optMemEq hag hag' heval ?_
    unfold FastEval.fastExecSimdImmShift; prove_optMemEq
  | simdInsDup _ _ _ _ _ _ =>
    refine keepsFrozen_of_optMemEq hag hag' heval ?_
    unfold FastEval.fastExecSimdInsDup; prove_optMemEq
  | simdThreeSame _ _ _ _ _ _ _ =>
    refine keepsFrozen_of_optMemEq hag hag' heval ?_
    unfold FastEval.fastExecSimdThreeSame; prove_optMemEq
  | simdTwoRegMisc _ _ _ _ _ _ =>
    refine keepsFrozen_of_optMemEq hag hag' heval ?_
    unfold FastEval.fastExecSimdTwoRegMisc; prove_optMemEq
  | simdAcrossLanes _ _ _ _ _ _ =>
    refine keepsFrozen_of_optMemEq hag hag' heval ?_
    unfold FastEval.fastExecSimdAcrossLanes; prove_optMemEq
  | simdPmull _ _ _ _ _ =>
    refine keepsFrozen_of_optMemEq hag hag' heval ?_
    unfold FastEval.fastExecSimdPmull; prove_optMemEq
  | simdExt _ _ _ _ _ =>
    refine keepsFrozen_of_optMemEq hag hag' heval ?_
    unfold FastEval.fastExecSimdExt; prove_optMemEq
  | simdTbl _ _ _ _ _ _ =>
    refine keepsFrozen_of_optMemEq hag hag' heval ?_
    unfold FastEval.fastExecSimdTbl; prove_optMemEq
  | simdPermute _ _ _ _ _ _ =>
    refine keepsFrozen_of_optMemEq hag hag' heval ?_
    unfold FastEval.fastExecSimdPermute; prove_optMemEq
  | simdThreeDiff _ _ _ _ _ _ _ =>
    refine keepsFrozen_of_optMemEq hag hag' heval ?_
    unfold FastEval.fastExecSimdThreeDiff; prove_optMemEq
  | simdAddpScalar _ _ =>
    refine keepsFrozen_of_optMemEq hag hag' heval ?_
    unfold FastEval.fastExecSimdAddpScalar; prove_optMemEq
  | simdDupScalar _ _ _ =>
    refine keepsFrozen_of_optMemEq hag hag' heval ?_
    unfold FastEval.fastExecSimdDupScalar; prove_optMemEq
  | simdShlScalar _ _ _ =>
    refine keepsFrozen_of_optMemEq hag hag' heval ?_
    unfold FastEval.fastExecSimdShlScalar; prove_optMemEq
  | simdLdSt1Single _ _ _ _ _ _ _ _ _ =>
    exact fastExecSimdLdSt1Single_keepsFrozen hag hag' heval
  | simdLdSt1Multi _ _ _ _ _ _ _ _ =>
    exact fastExecSimdLdSt1Multi_keepsFrozen hag hag' heval
  | simdLdStMulti _ _ _ _ _ _ _ _ =>
    exact fastExecSimdLdStMulti_keepsFrozen hag hag' heval
  | simdLd1r _ _ _ _ _ _ =>
    refine keepsFrozen_of_optMemEq hag hag' heval ?_
    unfold FastEval.fastExecSimdLd1r; prove_optMemEq
  | str sz rt addr =>
    dsimp only [FastEvalScalar.fastEvalScalar, FastEvalScalar.fastExecStr] at heval
    split at heval; · contradiction
    split at heval; · contradiction
    rename_i hncw
    injection heval with heval; subst heval
    set ea := (FastEvalScalar.fastEvalAddrMode fs addr).1
    have hcw : s.mem.canWrite ea sz.bytes = true := by
      rw [FastMem.canWrite_eq hag.mem] at hncw
      cases hb : s.mem.canWrite ea sz.bytes
      · exact absurd (by simp [hb]) hncw
      · rfl
    have hfm : (FastEvalScalar.applyWriteback (fs.setMem (fs.mem.writeSized sz ea (fs.readReg64 rt)))
        (FastEvalScalar.fastEvalAddrMode fs addr).2).advancePC.mem =
        fs.mem.writeSized sz ea (fs.readReg64 rt) := by simp
    exact keepsFrozen_of_fastMem_agrees (FastMem.writeSized_agrees hag.mem sz ea _)
      (hfm ▸ hag'.mem) (keepsFrozen_writeSized hcw)
  | stp w rt1 rt2 addr =>
    dsimp only [FastEvalScalar.fastEvalScalar, FastEvalScalar.fastExecStp] at heval
    split at heval; · contradiction
    set ea := (FastEvalScalar.fastEvalAddrMode fs addr).1
    cases w <;> dsimp only at heval
    · split at heval; · contradiction
      rename_i hncw
      injection heval with heval; subst heval
      simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at hncw
      rw [FastMem.canWrite_eq hag.mem, FastMem.canWrite_eq hag.mem] at hncw
      have hcw2' : (s.mem.writeSized .W32 ea (fs.readReg64 rt1)).canWrite (ea + 4#64) MemWidth.W32.bytes = true := by
        rw [canWrite_congr_perm (perm_writeSized_eq s.mem .W32 ea (fs.readReg64 rt1))]; exact hncw.2
      have hag2 := FastMem.writeSized_agrees
        (FastMem.writeSized_agrees hag.mem .W32 ea (fs.readReg64 rt1)) .W32 (ea + 4#64) (fs.readReg64 rt2)
      have hfm : (FastEvalScalar.applyWriteback
          (fs.setMem ((fs.mem.writeSized .W32 ea (fs.readReg64 rt1)).writeSized .W32 (ea + 4#64) (fs.readReg64 rt2)))
          (FastEvalScalar.fastEvalAddrMode fs addr).2).advancePC.mem =
          (fs.mem.writeSized .W32 ea (fs.readReg64 rt1)).writeSized .W32 (ea + 4#64) (fs.readReg64 rt2) := by simp
      exact keepsFrozen_of_fastMem_agrees hag2 (hfm ▸ hag'.mem)
        (keepsFrozen_trans (keepsFrozen_writeSized hncw.1) (keepsFrozen_writeSized hcw2'))
    · split at heval; · contradiction
      rename_i hncw
      injection heval with heval; subst heval
      simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at hncw
      rw [FastMem.canWrite_eq hag.mem, FastMem.canWrite_eq hag.mem] at hncw
      have hcw2' : (s.mem.writeSized .X64 ea (fs.readReg64 rt1)).canWrite (ea + 8#64) MemWidth.X64.bytes = true := by
        rw [canWrite_congr_perm (perm_writeSized_eq s.mem .X64 ea (fs.readReg64 rt1))]; exact hncw.2
      have hag2 := FastMem.writeSized_agrees
        (FastMem.writeSized_agrees hag.mem .X64 ea (fs.readReg64 rt1)) .X64 (ea + 8#64) (fs.readReg64 rt2)
      have hfm : (FastEvalScalar.applyWriteback
          (fs.setMem ((fs.mem.writeSized .X64 ea (fs.readReg64 rt1)).writeSized .X64 (ea + 8#64) (fs.readReg64 rt2)))
          (FastEvalScalar.fastEvalAddrMode fs addr).2).advancePC.mem =
          (fs.mem.writeSized .X64 ea (fs.readReg64 rt1)).writeSized .X64 (ea + 8#64) (fs.readReg64 rt2) := by simp
      exact keepsFrozen_of_fastMem_agrees hag2 (hfm ▸ hag'.mem)
        (keepsFrozen_trans (keepsFrozen_writeSized hncw.1) (keepsFrozen_writeSized hcw2'))
  | ldarStlr sz isLoad rn rt =>
    dsimp only [FastEvalScalar.fastEvalScalar, FastEvalScalar.fastExecLdarStlr] at heval
    split at heval; · contradiction
    split at heval; · contradiction
    cases isLoad <;> simp only [Bool.false_eq_true, ↓reduceIte] at heval
    · split at heval; · contradiction
      rename_i hncw
      injection heval with heval; subst heval
      have hcw : s.mem.canWrite (fs.readReg64 rn) sz.bytes = true := by
        rw [FastMem.canWrite_eq hag.mem] at hncw
        cases hb : s.mem.canWrite (fs.readReg64 rn) sz.bytes
        · exact absurd (by simp [hb]) hncw
        · rfl
      have hfm : (fs.setMem (fs.mem.writeSized sz (fs.readReg64 rn) (fs.readReg64 rt))).advancePC.mem =
          fs.mem.writeSized sz (fs.readReg64 rn) (fs.readReg64 rt) := by simp
      exact keepsFrozen_of_fastMem_agrees (FastMem.writeSized_agrees hag.mem sz _ _)
        (hfm ▸ hag'.mem) (keepsFrozen_writeSized hcw)
    · refine keepsFrozen_of_optMemEq hag hag' heval ?_
      prove_optMemEq
  | strSimd sz vt addr =>
    dsimp only [FastEvalScalar.fastEvalScalar, FastEvalScalar.fastExecStrSimd] at heval
    split at heval; · contradiction
    split at heval; · contradiction
    rename_i hncw
    injection heval with heval; subst heval
    set ea := (FastEvalScalar.fastEvalAddrMode fs addr).1
    have hcw : s.mem.canWrite ea sz.bytes = true := by
      rw [FastMem.canWrite_eq hag.mem] at hncw
      cases hb : s.mem.canWrite ea sz.bytes
      · exact absurd (by simp [hb]) hncw
      · rfl
    have hfm : (FastEvalScalar.applyWriteback
        (fs.setMem (fs.mem.writeSimdSized sz ea (fs.readVReg128 vt)))
        (FastEvalScalar.fastEvalAddrMode fs addr).2).advancePC.mem =
        fs.mem.writeSimdSized sz ea (fs.readVReg128 vt) := by simp
    exact keepsFrozen_of_fastMem_agrees (FastMem.writeSimdSized_agrees hag.mem sz ea _)
      (hfm ▸ hag'.mem) (keepsFrozen_writeSimdSized hcw)
  | stpSimd sz vt1 vt2 addr =>
    dsimp only [FastEvalScalar.fastEvalScalar, FastEvalScalar.fastExecStpSimd] at heval
    split at heval; · contradiction
    cases sz <;> dsimp only at heval <;> exact keepsFrozen_stpSimd_leaf _ _ hag hag' heval
  | dcZva rn =>
    dsimp only [FastEvalScalar.fastEvalScalar, FastEvalScalar.fastExecDcZva] at heval
    split at heval; · contradiction
    set base := fs.readReg64 rn &&& ~~~63#64
    split at heval; · contradiction
    rename_i hncw
    injection heval with heval; subst heval
    have hcw64 : s.mem.canWrite base 64 = true := by
      rw [FastMem.canWrite_eq hag.mem] at hncw
      cases hb : s.mem.canWrite base 64
      · exact absurd (by simp [hb]) hncw
      · rfl
    obtain ⟨hcw01, hcw23⟩ := canWrite_split (n1 := 32) (n2 := 32) hcw64
    obtain ⟨hcw0, hcw1⟩ := canWrite_split (n1 := 16) (n2 := 16) hcw01
    obtain ⟨hcw2, hcw3⟩ := canWrite_split (n1 := 16) (n2 := 16) hcw23
    have ha3 : base + 32#64 + 16#64 = base + 48#64 := by rw [BitVec.add_assoc]; rfl
    rw [ha3] at hcw3
    set s1 := s.mem.writeSimdSized .Q128 base 0#128
    set s2 := s1.writeSimdSized .Q128 (base + 16#64) 0#128
    set s3 := s2.writeSimdSized .Q128 (base + 32#64) 0#128
    set s4 := s3.writeSimdSized .Q128 (base + 48#64) 0#128
    have hp1 : ∀ a, s1.perm a = s.mem.perm a := perm_writeSimdSized_eq s.mem .Q128 base 0#128
    have hp2 : ∀ a, s2.perm a = s.mem.perm a := fun a =>
      (perm_writeSimdSized_eq s1 .Q128 _ 0#128 a).trans (hp1 a)
    have hp3 : ∀ a, s3.perm a = s.mem.perm a := fun a =>
      (perm_writeSimdSized_eq s2 .Q128 _ 0#128 a).trans (hp2 a)
    have k1 := keepsFrozen_writeSimdSized (sz := .Q128) (val := 0#128) hcw0
    have k2 := keepsFrozen_writeSimdSized (m := s1) (sz := .Q128) (val := 0#128)
      (by rw [canWrite_congr_perm hp1]; exact hcw1)
    have k3 := keepsFrozen_writeSimdSized (m := s2) (sz := .Q128) (val := 0#128)
      (by rw [canWrite_congr_perm hp2]; exact hcw2)
    have k4 := keepsFrozen_writeSimdSized (m := s3) (sz := .Q128) (val := 0#128)
      (by rw [canWrite_congr_perm hp3]; exact hcw3)
    have hag_m4 := FastMem.writeSimdSized_agrees
      (FastMem.writeSimdSized_agrees
        (FastMem.writeSimdSized_agrees
          (FastMem.writeSimdSized_agrees hag.mem .Q128 base 0#128)
          .Q128 (base + 16#64) 0#128)
        .Q128 (base + 32#64) 0#128)
      .Q128 (base + 48#64) 0#128
    have hfm : (fs.setMem ((((fs.mem.writeSimdSized .Q128 base 0#128).writeSimdSized
        .Q128 (base + 16#64) 0#128).writeSimdSized
        .Q128 (base + 32#64) 0#128).writeSimdSized
        .Q128 (base + 48#64) 0#128)).advancePC.mem =
        ((((fs.mem.writeSimdSized .Q128 base 0#128).writeSimdSized
          .Q128 (base + 16#64) 0#128).writeSimdSized
          .Q128 (base + 32#64) 0#128).writeSimdSized
          .Q128 (base + 48#64) 0#128) := by simp
    exact keepsFrozen_of_fastMem_agrees hag_m4 (hfm ▸ hag'.mem)
      (keepsFrozen_trans k1 (keepsFrozen_trans k2 (keepsFrozen_trans k3 k4)))
  | ldr _ _ _ _ _ =>
    refine keepsFrozen_of_optMemEq hag hag' heval ?_
    dsimp only [FastEvalScalar.fastEvalScalar]; unfold FastEvalScalar.fastExecLdr; prove_optMemEq
  | ldp _ _ _ _ _ =>
    refine keepsFrozen_of_optMemEq hag hag' heval ?_
    dsimp only [FastEvalScalar.fastEvalScalar]; unfold FastEvalScalar.fastExecLdp; prove_optMemEq
  | ldpSimd _ _ _ _ =>
    refine keepsFrozen_of_optMemEq hag hag' heval ?_
    dsimp only [FastEvalScalar.fastEvalScalar]; unfold FastEvalScalar.fastExecLdpSimd; prove_optMemEq
  | ldrSimd _ _ _ =>
    refine keepsFrozen_of_optMemEq hag hag' heval ?_
    dsimp only [FastEvalScalar.fastEvalScalar]; unfold FastEvalScalar.fastExecLdrSimd; prove_optMemEq
  | sysReg _ _ _ =>
    refine keepsFrozen_of_optMemEq hag hag' heval ?_
    dsimp only [FastEvalScalar.fastEvalScalar]; unfold FastEvalScalar.fastExecSysReg; prove_optMemEq
  | system _ _ =>
    refine keepsFrozen_of_optMemEq hag hag' heval ?_
    dsimp only [FastEvalScalar.fastEvalScalar]; unfold FastEvalScalar.fastExecSystem; prove_optMemEq
  | _ =>
    refine keepsFrozen_of_optMemEq hag hag' heval ?_
    dsimp only [FastEvalScalar.fastEvalScalar]; prove_optMemEq

end Symbolic.BugInjection.Proofs.CliExec.InstKeepsFrozen
