/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.Concurrent.Wp
public import ProofLib.X86.Concurrent.ElfBridge
public import ProofLib.X86.ABI.SysV
public import ProofLib.X86.Logic.Core
import ProofLib.X86.Core.Decode
import ProofLib.X86.Core.Model
import ProofLib.Core.LinuxMemHelpers
import Iris.BI.DerivedLaws
import Iris.BI.DerivedLawsLater

/-!
# Pure Sequential-to-Concurrent Lifting (`ProofLib.X86.Concurrent.SeqLift`)

- **Layer / Role**: Untrusted x86-64 concurrency library (`ProofLib.X86:Proof`, 0 TCB,
  zero `Arm64` imports).
- **Purpose**: Lifts single-threaded sequential x86-64 proofs of pure non-syscall routines
  (functions operating only on caller-owned thread-local memory and read-only code/data without
  invoking `SYSCALL`, `LOCK`, or shared invariants) directly into `X86.Concurrent.wpStop` for
  arbitrary thread `tid`, mask `E`, extra ghost state `Extra`, and Iris frame `F`:
  1. **Direct `wpStop` pure-sequential step rules** (all frame-polymorphic and delivering `£ 1`
     at arbitrary mask `E`): `AlwaysPureStepPreserved`, `codeBytes_fetch_agree`,
     `ptsToUninit_canWrite_agree`, `ptsToUninit_write_update`, `mtStep_exec_iff`,
     `wpStop_step_pure`, `wpStop_step_pure_det`, `wpStop_step_mem_read`,
     `wpStop_step_mem_write_ptsTo`, `wpStop_step_mem_write_uninit`,
     `wpStop_step_mem_read_write_ptsTo`, `wpStop_step_fs_read`, `wpStop_step_call_rel_uninit`,
     `wpStop_step_call_rel`, and `wpStop_step_ret`.
  2. **Thread/mask/frame-agnostic `SeqReaches` & `SeqFnSpecAt`**: compositional CPS Hoare
     judgment over `wpStop` (`SeqReaches.{refl,trans,conseq,frame,frame_left,pure_left,
     exists_left,bupd_left,to_wpStop,to_wpStop_frame,step_*}`) plus System V AMD64
     `SeqFnSpec` / `SeqFnSpecAt` and 1-line `CALL rel32` lifting
     (`SeqFnSpecAt.call_rel_uninit`, `SeqFnSpecAt.call_rel`).
  3. **Operational local-frame lifting**: `MtRwFrame` (exclusive mutable thread-local memory),
     `MtRoFrame` (read-only code + fractional/discarded data), `PureSeqStepLocal`, inductive
     demonic `PureSeqRun`, `wpStop_of_pureSeqRun`, `wpStop_of_seq_steps`,
     `PureSeqRun.of_stepReaches`, `wpStop_of_pure_reaches` (from
     `X86.StepReaches Program.noSyscalls`), and `wpStop_of_reachesEff` (from single-threaded
     `X86.ReachesEff Program.noSyscalls` via `X86.ReachesEff.ground_adequacy_stepReachesTrace`).
-/

set_option autoImplicit false

public section

local stepindex Nat

namespace X86.Concurrent

open _root_.X86 _root_.X86.Process AsmCore AtomSep X86.World X86.ObjLink
open Iris Iris.OFE Iris.ORA Iris.UORA Iris.BI Iris.View

/-! ## 0. Internal Iris & Machine-State Helpers -/

private theorem uPred_eq_of_equiv {Extra : ExtraGF} {P Q : X86MtIPropFor Extra}
    (h : P ⊣⊢ Q) : P = Q := by
  cases P; cases Q
  congr 1
  funext n x
  exact propext ⟨h.mp n x, h.mpr n x⟩

local instance {Extra : ExtraGF} :
    Std.Associative (BIBase.sep (PROP := X86MtIPropFor Extra)) where
  assoc _ _ _ := uPred_eq_of_equiv Iris.BI.sep_assoc

local instance {Extra : ExtraGF} :
    Std.Commutative (BIBase.sep (PROP := X86MtIPropFor Extra)) where
  comm _ _ := uPred_eq_of_equiv Iris.BI.sep_comm

private theorem entails_of_eq {Extra : ExtraGF} {P Q : X86MtIPropFor Extra} (h : P = Q) :
    P ⊢ Q := by
  subst h; exact .rfl

private theorem sep_pure_elim_l {Extra : ExtraGF} {φ : Prop} {P Q : X86MtIPropFor Extra}
    (h : φ → P ⊢ Q) : iprop(⌜φ⌝ ∗ P) ⊢ Q :=
  Iris.BI.wand_elim (Iris.BI.pure_elim' fun hφ => Iris.BI.wand_intro (Iris.BI.sep_elim_right.trans (h hφ)))

private theorem sep_pure_intro_l {Extra : ExtraGF} {φ : Prop} {P Q : X86MtIPropFor Extra}
    (hφ : φ) (h : P ⊢ Q) : P ⊢ iprop(⌜φ⌝ ∗ Q) :=
  Iris.BI.emp_sep.mpr.trans (Iris.BI.sep_mono (Iris.BI.pure_intro hφ) h)

private theorem sep_dup_extract_pure {Extra : ExtraGF} {P Q : X86MtIPropFor Extra} {φ : Prop}
    (h : P ⊢ ⌜φ⌝) (hcont : φ → P ⊢ Q) : P ⊢ Q :=
  fun n x hp => hcont (h n x hp) n x hp

private theorem sep_exists_elim_l {Extra : ExtraGF} {α : Sort _}
    {P : α → X86MtIPropFor Extra} {R Q : X86MtIPropFor Extra}
    (h : ∀ x, iprop(P x ∗ R) ⊢ Q) : iprop((∃ x, P x) ∗ R) ⊢ Q :=
  Iris.BI.wand_elim (Iris.BI.exists_elim fun x => Iris.BI.wand_intro (h x))

private theorem fupd_mask_drop_restore {Extra : ExtraGF} {E : CoPset}
    {P Q : X86MtIPropFor Extra}
    (h : iprop(P ∗ fupd ∅ E iprop(emp)) ⊢ Q) :
    P ⊢ fupd E ∅ Q :=
  (Iris.BI.sep_emp.mpr.trans
    (Iris.BI.sep_mono .rfl
      (fupd_mask_subseteq (E1 := E) (E2 := ∅) (fun _ hc => False.elim (CoPset.mem_empty hc))))).trans
    (fupd_frame_l.trans (fupd_mono h))

private theorem bupd_and_restore_to_fupd {Extra : ExtraGF} {E : CoPset} {R : X86MtIPropFor Extra} :
    iprop((|==> R) ∗ fupd ∅ E iprop(emp)) ⊢ fupd ∅ E R :=
  (Iris.BI.sep_mono (bupd_fupd (E := ∅)) .rfl).trans
    (fupd_frame_r.trans ((fupd_mono fupd_frame_l).trans (fupd_trans.trans (fupd_mono Iris.BI.sep_emp.mp))))

private theorem applyThreadSingle_eq_setThread_mem {g : GhostMtState} {tid os : Tid} {ts : ThreadState}
    (hl : g.lthreads tid = some (os, ts))
    (sRaw : X86.State)
    (hrun : sRaw.status = .Running)
    (hcpu : sRaw.cpu = g.shared.cpu)
    (hos : sRaw.os = (g.toThreadSingle ts).os) :
    g.applyThreadSingle tid ts sRaw =
      (g.withShared { g.shared with mem := sRaw.mem }).setThread tid
        { regs          := sRaw.regs
          xmms          := sRaw.xmms
          vecHi         := sRaw.vecHi
          kmasks        := sRaw.kmasks
          rip           := sRaw.rip
          rflags        := sRaw.rflags
          mxcsr         := sRaw.mxcsr
          fsBase        := sRaw.fsBase
          gsBase        := sRaw.gsBase
          status        := .Running
          sigAltStack   := ts.sigAltStack
          sigMask       := ts.sigMask
          sigPending    := ts.sigPending
          clearChildTid := ts.clearChildTid
          futexWait     := none } := by
  have hos_brkStart : sRaw.os.brkStart = g.shared.brkStart := by rw [hos]; rfl
  have hos_brk : sRaw.os.brk = g.shared.brk := by rw [hos]; rfl
  have hos_fs : sRaw.os.fs = g.shared.fs := by rw [hos]; rfl
  have hos_trace : sRaw.os.trace = g.shared.trace := by rw [hos]; rfl
  have hos_sa : sRaw.os.sigActions = g.shared.sigActions := by rw [hos]; rfl
  have hos_pma : sRaw.os.physMemAvail = g.shared.physMemAvail := by rw [hos]; rfl
  have hos_rlim : sRaw.os.rlimits = g.shared.rlimits := by rw [hos]; rfl
  have hos_tvm : sRaw.os.totalVm = g.shared.totalVm := by rw [hos]; rfl
  have hos_dvm : sRaw.os.dataVm = g.shared.dataVm := by rw [hos]; rfl
  have hos_dsb : sRaw.os.dataSegBytes = g.shared.dataSegBytes := by rw [hos]; rfl
  have hos_isb : sRaw.os.isStackByte = g.shared.isStackByte := by rw [hos]; rfl
  have hos_isf : sRaw.os.initStackFloor = g.shared.initStackFloor := by rw [hos]; rfl
  have hos_sas : sRaw.os.sigAltStack = ts.sigAltStack := by rw [hos]; rfl
  have hos_sm : sRaw.os.sigMask = ts.sigMask := by rw [hos]; rfl
  have hos_sp : sRaw.os.sigPending = ts.sigPending := by rw [hos]; rfl
  apply GhostMtState.ext
  · rw [GhostMtState.applyThreadSingle_ms_of_some hl,
      GhostMtState.setThread_ms_of_some (show (g.withShared { g.shared with mem := sRaw.mem }).lthreads tid = some (os, ts) from hl)]
    unfold MtState.applyThreadSingle AsmCore.Process.SharedLinuxState.updateFromLinuxOs MtState.setThread GhostMtState.withShared
    simp only [GhostMtState.shared] at hcpu hos_brkStart hos_brk hos_fs hos_trace hos_sa hos_pma hos_rlim hos_tvm hos_dvm hos_dsb hos_isb hos_isf ⊢
    simp only [hrun, hcpu, hos_brkStart, hos_brk, hos_fs, hos_trace, hos_sa, hos_pma, hos_rlim,
      hos_tvm, hos_dvm, hos_dsb, hos_isb, hos_isf, hos_sas, hos_sm, hos_sp]
  · funext t
    rw [GhostMtState.applyThreadSingle_lthreads_of_some hl,
      GhostMtState.setThread_lthreads_of_some (show (g.withShared { g.shared with mem := sRaw.mem }).lthreads tid = some (os, ts) from hl)]
    simp only [GhostMtState.withShared, hrun, hos_sas, hos_sm, hos_sp]
  · rw [GhostMtState.applyThreadSingle_nextLtid, GhostMtState.setThread_nextLtid]; rfl

private theorem evalResult_agrees_refl {OsExt VmExt : Type} (res : EvalResult OsExt VmExt) :
    res.Agrees res.state :=
  ⟨RegFile.agreeExceptMask_refl _ _ _, rfl, rfl, rfl, rfl,
    ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem evalBitScan_undefGprHi32_of_zf {isRev : Bool} {dst : Reg64} {src : RmOperand}
    {len : Nat} {s : X86.State}
    (hrun : (evalBitScan isRev .D32 dst src len s).state.status = .Running) :
    (evalBitScan isRev .D32 dst src len s).undefGprHi32 =
      if (evalBitScan isRev .D32 dst src len s).state.rflags.zf then gprMaskBit dst else 0#16 := by
  unfold evalBitScan at hrun ⊢
  cases h : readRmOperand s .D32 src len with
  | error _ => simp [h, EvalResult.fault, CpuState.fault] at hrun
  | ok v =>
    dsimp only
    by_cases hf : (if isRev then highestSetBitAux v OpSize.D32.bits else lowestSetBitAux v OpSize.D32.bits OpSize.D32.bits) = none
    · simp [hf, CpuState.setRip, CpuState.setRFlags, show (OpSize.D32 == OpSize.D32) = true from rfl]
    · obtain ⟨idx, hf'⟩ := Option.ne_none_iff_exists'.mp hf
      simp [hf', CpuState.setRip, CpuState.setRFlags]

private theorem evalBitScan_undefFlags_cf {isRev : Bool} {dst : Reg64} {src : RmOperand}
    {len : Nat} {s : X86.State}
    (hrun : (evalBitScan isRev .D32 dst src len s).state.status = .Running) :
    (evalBitScan isRev .D32 dst src len s).undefFlags.cf = true := by
  unfold evalBitScan at hrun ⊢
  cases h : readRmOperand s .D32 src len with
  | error _ => simp [h, EvalResult.fault, CpuState.fault] at hrun
  | ok v =>
    dsimp only
    split <;> rfl

private theorem evalBitCount_undefGprHi32 {isLead : Bool} {dst : Reg64} {src : RmOperand}
    {len : Nat} {s : X86.State} :
    (evalBitCount isLead .D32 dst src len s).undefGprHi32 = 0#16 := by
  unfold evalBitCount
  cases readRmOperand s .D32 src len <;> rfl

private theorem evalBitCount_undefFlags_cf {isLead : Bool} {dst : Reg64} {src : RmOperand}
    {len : Nat} {s : X86.State} :
    (evalBitCount isLead .D32 dst src len s).undefFlags.cf = false := by
  unfold evalBitCount
  cases readRmOperand s .D32 src len <;> rfl

private theorem evalCmpxchg_undefGprHi32_of_zf {r : Reg64} {src : RmOperand}
    {len : Nat} {s : X86.State}
    (hrun : (evalCmpxchg .D32 (.reg r) src len s).state.status = .Running) :
    (evalCmpxchg .D32 (.reg r) src len s).undefGprHi32 =
      if (evalCmpxchg .D32 (.reg r) src len s).state.rflags.zf then 0#16 else gprMaskBit r := by
  unfold evalCmpxchg at hrun ⊢
  cases h1 : readRmOperand s .D32 (.reg r) len with
  | error _ => simp [h1, EvalResult.fault, CpuState.fault] at hrun
  | ok d =>
    cases h2 : readRmOperand s .D32 src len with
    | error _ => simp [h1, h2, EvalResult.fault, CpuState.fault] at hrun
    | ok v =>
      simp only [h1, h2] at hrun ⊢
      cases hz : (computeSub .D32 (s.readRegSize .D32 .rax) d false s.rflags.df).2.zf with
      | true =>
        simp only [hz, ↓reduceIte] at hrun ⊢
        cases hw : writeRmOperand s .D32 (.reg r) v len with
        | error _ => simp [hw, EvalResult.fault, CpuState.fault] at hrun
        | ok sw => simp [EvalResult.pure, CpuState.setRip, CpuState.setRFlags, hz]
      | false =>
        simp only [hz, Bool.false_eq_true, ↓reduceIte, Bool.not_true] at hrun ⊢
        simp [CpuState.setRip, CpuState.setRFlags, hz]

private theorem execInstPure_undefGprHi32_eq_of_zf
    (inst : Instr) (len : Nat) (s1 s2 : X86.State)
    (hrun1 : (execInstPure inst len s1).state.status = .Running)
    (hrun2 : (execInstPure inst len s2).state.status = .Running)
    (huf : (execInstPure inst len s1).undefFlags = (execInstPure inst len s2).undefFlags)
    (hzf : (execInstPure inst len s1).state.rflags.zf = (execInstPure inst len s2).state.rflags.zf) :
    (execInstPure inst len s1).undefGprHi32 = (execInstPure inst len s2).undefGprHi32 := by
  by_cases hhi : inst.mayUndefGprHi32 = false
  · rw [X86.Model.execInstPure_undefGprHi32_zero hhi, X86.Model.execInstPure_undefGprHi32_zero hhi]
  · cases inst with
    | bsf sz dst src =>
      cases sz with
      | D32 =>
        dsimp only [execInstPure, execInstWithSvc] at hrun1 hrun2 hzf ⊢
        rw [evalBitScan_undefGprHi32_of_zf hrun1, evalBitScan_undefGprHi32_of_zf hrun2, hzf]
      | _ => simp [Instr.mayUndefGprHi32] at hhi
    | bsr sz dst src =>
      cases sz with
      | D32 =>
        dsimp only [execInstPure, execInstWithSvc] at hrun1 hrun2 hzf ⊢
        rw [evalBitScan_undefGprHi32_of_zf hrun1, evalBitScan_undefGprHi32_of_zf hrun2, hzf]
      | _ => simp [Instr.mayUndefGprHi32] at hhi
    | tzcnt sz dst src =>
      cases sz with
      | D32 =>
        dsimp only [execInstPure, execInstWithSvc] at hrun1 hrun2 huf hzf ⊢
        cases hc1 : s1.cpu.bmi1 <;> cases hc2 : s2.cpu.bmi1 <;>
          simp only [hc1, hc2, Bool.false_eq_true, ↓reduceIte] at hrun1 hrun2 huf hzf ⊢
        · rw [evalBitScan_undefGprHi32_of_zf hrun1, evalBitScan_undefGprHi32_of_zf hrun2, hzf]
        · have h1 := evalBitScan_undefFlags_cf hrun1
          have h2 : (evalBitCount false .D32 dst src len s2).undefFlags.cf = false := evalBitCount_undefFlags_cf
          have := congrArg RFlagsMask.cf huf; rw [h1, h2] at this; cases this
        · have h1 : (evalBitCount false .D32 dst src len s1).undefFlags.cf = false := evalBitCount_undefFlags_cf
          have h2 := evalBitScan_undefFlags_cf hrun2
          have := congrArg RFlagsMask.cf huf; rw [h1, h2] at this; cases this
        · rw [evalBitCount_undefGprHi32, evalBitCount_undefGprHi32]
      | _ => simp [Instr.mayUndefGprHi32] at hhi
    | lzcnt sz dst src =>
      cases sz with
      | D32 =>
        dsimp only [execInstPure, execInstWithSvc] at hrun1 hrun2 huf hzf ⊢
        cases hc1 : s1.cpu.lzcnt <;> cases hc2 : s2.cpu.lzcnt <;>
          simp only [hc1, hc2, Bool.false_eq_true, ↓reduceIte] at hrun1 hrun2 huf hzf ⊢
        · rw [evalBitScan_undefGprHi32_of_zf hrun1, evalBitScan_undefGprHi32_of_zf hrun2, hzf]
        · have h1 := evalBitScan_undefFlags_cf hrun1
          have h2 : (evalBitCount true .D32 dst src len s2).undefFlags.cf = false := evalBitCount_undefFlags_cf
          have := congrArg RFlagsMask.cf huf; rw [h1, h2] at this; cases this
        · have h1 : (evalBitCount true .D32 dst src len s1).undefFlags.cf = false := evalBitCount_undefFlags_cf
          have h2 := evalBitScan_undefFlags_cf hrun2
          have := congrArg RFlagsMask.cf huf; rw [h1, h2] at this; cases this
        · rw [evalBitCount_undefGprHi32, evalBitCount_undefGprHi32]
      | _ => simp [Instr.mayUndefGprHi32] at hhi
    | cmpxchg sz dst src =>
      cases sz with
      | D32 =>
        cases dst with
        | reg r =>
          dsimp only [execInstPure, execInstWithSvc] at hrun1 hrun2 hzf ⊢
          rw [evalCmpxchg_undefGprHi32_of_zf hrun1, evalCmpxchg_undefGprHi32_of_zf hrun2, hzf]
        | _ => simp [Instr.mayUndefGprHi32] at hhi
      | _ => simp [Instr.mayUndefGprHi32] at hhi
    | _ => simp [Instr.mayUndefGprHi32] at hhi

private theorem regs_eq_of_agree_zero {rb1 rb2 : X86Regs}
    (hrg : RegFile.agreeExcept 0#16 rb2.regs rb1.regs)
    (hrf : RFlags.agreeExcept RFlagsMask.none rb2.rflags rb1.rflags)
    (hxm : rb1.xmms = rb2.xmms) (hmx : rb1.mxcsr = rb2.mxcsr)
    (hvh : rb1.vecHi = rb2.vecHi) :
    rb1 = rb2 := by
  have hregs_eq : rb1.regs = rb2.regs := by
    have hget : ∀ r : Reg64, rb1.regs.get r = rb2.regs.get r := fun r => (hrg r (by simp)).symm
    cases r1 : rb1.regs; cases r2 : rb2.regs
    simp only [r1, r2, RegFile.get] at hget
    have h0 := hget .rax; have h1 := hget .rcx; have h2 := hget .rdx; have h3 := hget .rbx
    have h4 := hget .rsp; have h5 := hget .rbp; have h6 := hget .rsi; have h7 := hget .rdi
    have h8 := hget .r8;  have h9 := hget .r9;  have h10 := hget .r10; have h11 := hget .r11
    have h12 := hget .r12; have h13 := hget .r13; have h14 := hget .r14; have h15 := hget .r15
    dsimp only at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
    subst h0; subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; subst h7
    subst h8; subst h9; subst h10; subst h11; subst h12; subst h13; subst h14; subst h15; rfl
  have hrf_eq : rb1.rflags = rb2.rflags := by
    rcases hrf with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    have c1 := h1 rfl; have c2 := h2 rfl; have c3 := h3 rfl
    have c4 := h4 rfl; have c5 := h5 rfl; have c6 := h6 rfl
    cases r1 : rb1.rflags; cases r2 : rb2.rflags
    simp only [r1, r2] at c1 c2 c3 c4 c5 c6 h7
    subst c1; subst c2; subst c3; subst c4; subst c5; subst c6; subst h7; rfl
  cases rb1; cases rb2
  simp only at hregs_eq hxm hrf_eq hmx hvh
  subst hregs_eq; subst hxm; subst hrf_eq; subst hmx; subst hvh; rfl

private theorem readBytes_length_local (m : X86.Memory) (addr : BitVec 64) (n : Nat) :
    (m.readBytes addr n).length = n := by
  induction n generalizing addr with
  | zero => rfl
  | succ k ih =>
    simp only [Mem.readBytes, List.length_cons, ih]

private theorem readBytes_getElem_local (m : X86.Memory) (addr : BitVec 64) (n : Nat)
    (i : Nat) (hi : i < (m.readBytes addr n).length) :
    (m.readBytes addr n)[i]'hi = m.read8 (addr + BitVec.ofNat 64 i) := by
  induction n generalizing addr i with
  | zero => simp [Mem.readBytes] at hi
  | succ k ih =>
    cases i with
    | zero =>
      simp only [Mem.readBytes, List.getElem_cons_zero, BitVec.add_zero]
    | succ j =>
      simp only [Mem.readBytes, List.getElem_cons_succ]
      rw [ih (addr + 1#64) j (by simpa [Mem.readBytes] using hi)]
      congr 1
      bv_omega

private theorem read64_of_readBytes_local {m : X86.Memory} {addr v : BitVec 64}
    (h : m.readBytes addr 8 = AsmCore.leBytes64 v) :
    m.read64 addr = v := by
  have hb : ∀ i : Nat, i < 8 → m.read8 (addr + BitVec.ofNat 64 i) = v.extractLsb' (8 * i) 8 := by
    intro i hi
    have hi_len : i < (m.readBytes addr 8).length := by rw [readBytes_length_local]; exact hi
    have hget : (m.readBytes addr 8)[i]'hi_len =
        (AsmCore.leBytes64 v)[i]'(by simp [AsmCore.leBytes64]; exact hi) := by
      simp only [h]
    rw [readBytes_getElem_local] at hget
    rw [hget]
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · omega
  unfold Mem.read64
  dsimp only
  have h0 := hb 0 (by decide)
  have h1 := hb 1 (by decide)
  have h2 := hb 2 (by decide)
  have h3 := hb 3 (by decide)
  have h4 := hb 4 (by decide)
  have h5 := hb 5 (by decide)
  have h6 := hb 6 (by decide)
  have h7 := hb 7 (by decide)
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  repeat (any_goals split)
  all_goals
    rw [decide_eq_true (by omega), Bool.true_and]
    exact congrArg v.getLsbD (by omega)

private theorem opt_none_op {α : Type _} [ORA α] (x : Option α) :
    (none : Option α) • x = x := by
  cases x <;> rfl

private theorem opt_op_none {α : Type _} [ORA α] (x : Option α) :
    x • (none : Option α) = x := by
  cases x <;> rfl

/-! ## 1. Pure-Step Side Conditions, Fetch Agreement, & Primitive `wpStop` Step Rules -/

/-- Side condition stating that a trace/state invariant `always` is preserved across any
    non-blocking, non-spawning single-thread step `ms.applyThreadSingle os ts sRaw`. -/
@[expose] def AlwaysPureStepPreserved (prog : X86.Program) (_tid : Tid)
    (always : MtState → List X86.Effect → Prop) : Prop :=
  ∀ os ms tr ts sRaw,
    always ms tr →
    ms.shared.groupExit = none →
    ms.threads os = some ts →
    ts.status = .Running →
    ts.futexWait = none →
    MtStep prog ms os (ms.applyThreadSingle os ts sRaw) →
    always (ms.applyThreadSingle os ts sRaw)
      (tr ++ mtStepEffects prog ms os (ms.applyThreadSingle os ts sRaw))

/-- Trivial `always := fun _ _ => True` is preserved across all pure steps. -/
theorem alwaysPureStepPreserved_true (prog : X86.Program) (tid : Tid) :
    AlwaysPureStepPreserved prog tid (fun _ _ => True) :=
  fun _ _ _ _ _ _ _ _ _ _ _ => trivial

/-- Fetch agreement: owning `codeBytes pc bs` for a valid `1..15`-byte instruction `bs`
    determines `prog.fetchMem g.shared.mem pc = some (inst, bs.length)` for any pure-memory
    program (`prog.code = []`, e.g. `Program.pureMem` or `Program.noSyscalls`). -/
theorem codeBytes_fetch_agree {Extra : ExtraGF} {prog : X86.Program}
    (g : GhostMtState) (pc : BitVec 64) (bs : List (BitVec 8)) (inst : Instr)
    (_hcode : prog.code = []) (hext : prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length)) :
    iprop(ownMtStateAuth (Extra := Extra) g ∗ codeBytes pc bs) ⊢
      ⌜prog.fetchMem g.shared.mem pc = some (inst, bs.length)⌝ := by
  rw [codeBytes_eq]
  refine (ownMtStateAuth_frag_agree g _).trans (Iris.BI.pure_mono fun hrel => ?_)
  have hbytes : ∀ (i : Nat) (hi : i < bs.length),
      g.shared.mem.perm (pc + BitVec.ofNat 64 i) = some AsmCore.Perm.rx ∧
      g.shared.mem.isLazyFree (pc + BitVec.ofNat 64 i) = false ∧
      g.shared.mem.read8 (pc + BitVec.ofNat 64 i) = bs[i]'hi := by
    have hlen64 : bs.length ≤ 2 ^ 64 := by omega
    intro i hi
    have hsub : ((pc + BitVec.ofNat 64 i) - pc).toNat = i := by
      rw [show (pc + BitVec.ofNat 64 i) - pc = BitVec.ofNat 64 i by bv_omega,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hlt : ((pc + BitVec.ofNat 64 i) - pc).toNat < bs.length := by rw [hsub]; exact hi
    have hget : bs[((pc + BitVec.ofNat 64 i) - pc).toNat]'hlt = bs[i]'hi := by simp only [hsub]
    have hc : (fragOfLinux (LinuxMemFrag.fragCodeAt pc bs)).linux.codeMem (pc + BitVec.ofNat 64 i) =
        some (Iris.toAgree ⟨bs[i]'hi⟩) := by
      simp only [fragOfLinux, LinuxMemFrag.fragCodeAt, hlen64, ↓reduceIte, hlt, ↓reduceDIte, hget]
    obtain ⟨b, hag, hperm, hnlf, hr8⟩ := hrel.2.2.2.2.2.1 _ _ hc
    have hbeq : b = bs[i]'hi := by
      have h := Iris.Agree.toAgree_inj hag
      exact (congrArg AtomSep.DiscreteVal.val h).symm
    exact ⟨hperm, hnlf, hr8.trans hbeq⟩
  have hfetch := X86.fetchInst_of_rx_bytes hpos hle15 hdec hbytes
  unfold CpuProgram.fetchMem
  simp only [hext, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hfetch]

/-- `ptsToUninit addr len` implies `g.shared.mem.canWrite addr len = true`. -/
theorem ptsToUninit_canWrite_agree {Extra : ExtraGF} (g : GhostMtState)
    (addr : BitVec 64) (len : Nat) :
    iprop(ownMtStateAuth (Extra := Extra) g ∗ ptsToUninit addr len) ⊢
      ⌜g.shared.mem.canWrite addr len = true⌝ := by
  rw [ptsToUninit_eq]
  refine (ownMtStateAuth_frag_agree g _).trans (Iris.BI.pure_mono fun hrel => ?_)
  exact (AtomSep.linuxMemRel_ptsToUninit_canWrite hrel.2.2.2.2).2

/-- Frame-preserving write update initializing `ptsToUninit addr bsNew.length` with `bsNew`,
    producing `ptsToBytes addr (.own 1) bsNew`. -/
theorem ptsToUninit_write_update {Extra : ExtraGF} (g : GhostMtState)
    (addr : BitVec 64) (bsNew : List (BitVec 8)) :
    iprop(ownMtStateAuth (Extra := Extra) g ∗ ptsToUninit addr bsNew.length) ⊢
      |==> iprop(ownMtStateAuth (g.withShared { g.shared with mem := g.shared.mem.writeBytes addr bsNew }) ∗
        ptsToBytes addr (.own 1) bsNew) := by
  rw [ptsToUninit_eq, ptsToBytes_eq]
  refine ownMtStateAuth_frag_update fun frame hrel => ?_
  have hva' : X86UserVaMapped (g.shared.mem.writeBytes addr bsNew) :=
    AtomSep.LinuxMem.writeBytes_userVaMapped hrel.1 addr bsNew
  have hlm' := AtomSep.linuxMemRel_upd_uninit_writeBytes hrel.2.2.2.2
  refine ⟨hva', hrel.2.1, hrel.2.2.1, hrel.2.2.2.1, hlm'⟩

/-- Deterministic inversion of `MtStep` for a non-`SYSCALL`, non-nondet-HW fetched instruction. -/
theorem mtStep_exec_iff {prog : X86.Program} {ms ms' : MtState} {tid : Tid}
    {ts : ThreadState} {inst : Instr} {len : Nat}
    (h_proc : ms.shared.groupExit = none)
    (h_tid : ms.threads tid = some ts)
    (h_run : ts.status = .Running)
    (h_awake : ts.futexWait = none)
    (h_fetch : prog.fetchMem ms.shared.mem ts.rip = some (inst, len))
    (h_not_svc : inst ≠ .syscall)
    (h_det : inst.isNondetHw = false) :
    MtStep prog ms tid ms' ↔
      ∃ sRaw, (execInstPure inst len (ms.toThreadSingle ts)).Agrees sRaw ∧
        ms' = ms.applyThreadSingle tid ts sRaw := by
  constructor
  · intro hstep
    cases hstep with
    | exec _ htid' _ _ hfetch' _ _ hagree =>
      rw [h_tid] at htid'; injection htid' with hts_eq; subst hts_eq
      rw [h_fetch] at hfetch'; injection hfetch' with hp; injection hp with hi hl
      subst hi; subst hl
      exact ⟨_, hagree, rfl⟩
    | exec_nondet _ htid' _ _ hfetch' hnondet _ =>
      rw [h_tid] at htid'; injection htid' with hts_eq; subst hts_eq
      rw [h_fetch] at hfetch'; injection hfetch' with hp; injection hp with hi _
      subst hi; rw [h_det] at hnondet; cases hnondet
    | exec_svc _ htid' _ _ hfetch' _ =>
      rw [h_tid] at htid'; injection htid' with hts_eq; subst hts_eq
      rw [h_fetch] at hfetch'; injection hfetch' with hp; injection hp with hi _
      exact absurd hi h_not_svc
    | halt_unmapped _ htid' _ _ hfetch' _ =>
      rw [h_tid] at htid'; injection htid' with hts_eq; subst hts_eq
      rw [h_fetch] at hfetch'; cases hfetch'
    | futex_spurious_wake _ htid' _ hwait =>
      rw [h_tid] at htid'; injection htid' with hts_eq; subst hts_eq
      rw [h_awake] at hwait; cases hwait
    | futex_deadlock_stutter _ htid' _ hwait _ =>
      rw [h_tid] at htid'; injection htid' with hts_eq; subst hts_eq
      rw [h_awake] at hwait; cases hwait
  · rintro ⟨sRaw, hagree, rfl⟩
    exact MtStep.exec h_proc h_tid h_run h_awake h_fetch h_not_svc (Or.inl h_det) hagree

/-- Core frame-polymorphic helper discharging `wpStop_step_run_lc` for any single non-`SYSCALL`,
    non-nondet-HW instruction whose `execInstPure` updates `mem` via a frame-preserving `bupd`
    on `P_mem`. -/
private theorem wpStop_step_exec_core {Extra : ExtraGF}
    {prog : X86.Program} {stop always : MtState → List X86.Effect → Prop}
    {cpuPre : CpuProfile → Prop}
    {tid : Tid} {E : CoPset} {pc nextPc : BitVec 64}
    {bs : List (BitVec 8)} {inst : Instr}
    {rb rb' : X86Regs} {ug : BitVec 16} {uf : RFlagsMask}
    {P_mem F : X86MtIPropFor Extra} {Q_mem : X86.Memory → X86MtIPropFor Extra}
    (hcode : prog.code = []) (hext : prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (hnsvc : inst ≠ .syscall) (hdet : inst.isNondetHw = false)
    (halw_step : AlwaysPureStepPreserved prog tid always)
    (hexec : ∀ (g : GhostMtState) (ts : ThreadState),
      MtStateWf cpuPre g →
      g.threads tid = some ts →
      ts.status = .Running → ts.rip = pc → ts.futexWait = none →
      x86RegsOfThread ts = rb →
      iprop(ownMtStateAuth (Extra := Extra) g ∗ P_mem) ⊢
        let s := g.toThreadSingle ts
        let res := execInstPure inst bs.length s
        iprop(⌜res.state.status = .Running ∧
         res.state.rip = nextPc ∧
         X86Regs.ofState res.state = rb' ∧
         res.undefGpr = ug ∧
         res.undefFlags = uf ∧
         res.state.vecHi = VecHiFile.empty ∧
         res.state.kmasks = KMaskRegFile.empty ∧
         res.state.fsBase = ts.fsBase ∧
         res.state.gsBase = ts.gsBase ∧
         res.state.os = s.os ∧
         res.state.cpu = g.shared.cpu ∧
         X86UserVaMapped res.state.mem⌝ ∗
        (|==> iprop(ownMtStateAuth (g.withShared { g.shared with mem := res.state.mem }) ∗
          Q_mem res.state.mem))))
    (hcont : ∀ rb1 : X86Regs,
      RegFile.agreeExcept ug rb'.regs rb1.regs →
      RFlags.agreeExcept uf rb'.rflags rb1.rflags →
      rb1.xmms = rb'.xmms →
      rb1.mxcsr = rb'.mxcsr →
      rb1.vecHi = rb'.vecHi →
      ∀ m' : X86.Memory,
        iprop((£ 1 : X86MtIPropFor Extra) ∗ codeBytes pc bs ∗ regsOwnAt tid rb1 ∗ Q_mem m' ∗ F) ⊢
          wpStop prog stop tid E nextPc always cpuPre)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl) :
    iprop(codeBytes (Extra := Extra) pc bs ∗ regsOwnAt tid rb ∗ P_mem ∗ F) ⊢
      wpStop prog stop tid E pc always cpuPre := by
  refine wpStop_step_run_lc fun g tr os ts hwf halw hge hl hrun hrip hfw => ?_
  have hts : g.threads tid = some ts := GhostMtState.threads_eq_some_of_lthreads hl
  have hms_ts : g.ms.threads os = some ts := ((mtStateWf_coupled hwf).2.1 tid os ts hl hrun).2.2
  have hfetch_ent :
      iprop(ownMtStateAuth (Extra := Extra) g ∗ codeBytes pc bs ∗ regsOwnAt tid rb ∗ P_mem ∗ F) ⊢
        ⌜prog.fetchMem g.shared.mem ts.rip = some (inst, bs.length)⌝ := by
    rw [hrip]
    refine (Iris.BI.sep_mono .rfl Iris.BI.sep_elim_left).trans ?_
    exact codeBytes_fetch_agree g pc bs inst hcode hext hpos hle15 hdec
  have hreg_ent :
      iprop(ownMtStateAuth (Extra := Extra) g ∗ codeBytes pc bs ∗ regsOwnAt tid rb ∗ P_mem ∗ F) ⊢
        ⌜x86RegsOfThread ts = rb⌝ := by
    have hpull :
        iprop(ownMtStateAuth (Extra := Extra) g ∗ codeBytes pc bs ∗ regsOwnAt tid rb ∗ P_mem ∗ F) ⊢
          iprop(ownMtStateAuth g ∗ regsOwnAt tid rb) :=
      Iris.BI.sep_mono .rfl (Iris.BI.sep_elim_right.trans Iris.BI.sep_elim_left)
    refine hpull.trans ((regsOwnAt_agree g tid rb).trans (Iris.BI.pure_mono fun ⟨ts0, hts0, hrb0, _, _⟩ => ?_))
    rw [hts] at hts0; injection hts0 with heq; subst heq; exact hrb0
  refine sep_dup_extract_pure hfetch_ent fun hfetch => ?_
  refine sep_dup_extract_pure hreg_ent fun hrb => ?_
  refine fupd_mask_drop_restore ?_
  have hcan : ∃ ms', MtStep prog g.ms os ms' :=
    ⟨g.ms.applyThreadSingle os ts (execInstPure inst bs.length (g.ms.toThreadSingle ts)).state,
      MtStep.exec hge hms_ts hrun hfw hfetch hnsvc (Or.inl hdet) (evalResult_agrees_refl _)⟩
  refine sep_pure_intro_l hcan ?_
  refine Iris.BI.forall_intro fun ms' => Iris.BI.wand_intro ?_
  refine Iris.BI.sep_comm.mp.trans (sep_pure_elim_l fun hstep => ?_)
  obtain ⟨sRaw, hagree, rfl⟩ := (mtStep_exec_iff hge hms_ts hrun hfw hfetch hnsvc hdet).mp hstep
  refine Iris.BI.later_intro.trans (Iris.BI.later_mono ?_)
  refine Iris.BI.wand_intro ?_
  have hex := hexec g ts hwf hts hrun hrip hfw hrb
  let res := execInstPure inst bs.length (g.toThreadSingle ts)
  have hre1 :
      iprop(((ownMtStateAuth (Extra := Extra) g ∗ codeBytes pc bs ∗ regsOwnAt tid rb ∗ P_mem ∗ F) ∗
              fupd ∅ E iprop(emp)) ∗ (£ 1 : X86MtIPropFor Extra)) ⊢
        iprop((ownMtStateAuth g ∗ P_mem) ∗
              (codeBytes pc bs ∗ regsOwnAt tid rb ∗ F ∗ (£ 1 : X86MtIPropFor Extra) ∗ fupd ∅ E iprop(emp))) :=
    entails_of_eq (by ac_rfl)
  refine hre1.trans ((Iris.BI.sep_mono hex .rfl).trans ?_)
  refine Iris.BI.sep_assoc.mp.trans
    (sep_pure_elim_l fun ⟨hrun', hrip', hrb', hug', huf', hvec', hkm', hfs', hgs', hos', hcpu', hva'⟩ => ?_)
  obtain ⟨hag_regs, hag_xmms, hag_vec, hag_km, hag_rip, hag_rf, hag_mxcsr, hag_fs, hag_gs,
    hag_mem, hag_st, hag_cpu, hag_os⟩ := hagree
  have hsRaw_run : sRaw.status = .Running := hag_st.trans hrun'
  have hsRaw_rip : sRaw.rip = nextPc := hag_rip.trans hrip'
  have hsRaw_mem : sRaw.mem = res.state.mem := hag_mem
  have hsRaw_vec : sRaw.vecHi = VecHiFile.empty := hag_vec.trans hvec'
  have hsRaw_km : sRaw.kmasks = KMaskRegFile.empty := hag_km.trans hkm'
  have hsRaw_fs : sRaw.fsBase = ts.fsBase := hag_fs.trans hfs'
  have hsRaw_gs : sRaw.gsBase = ts.gsBase := hag_gs.trans hgs'
  have hsRaw_os : sRaw.os = (g.toThreadSingle ts).os := hag_os.trans hos'
  have hsRaw_cpu : sRaw.cpu = g.shared.cpu := hag_cpu.trans hcpu'
  have hsRaw_va : X86UserVaMapped sRaw.mem := hsRaw_mem ▸ hva'
  let gMem : GhostMtState := g.withShared { g.shared with mem := res.state.mem }
  let g' : GhostMtState := g.applyThreadSingle tid ts sRaw
  let ts' : ThreadState := {
    regs          := sRaw.regs
    xmms          := sRaw.xmms
    vecHi         := sRaw.vecHi
    kmasks        := sRaw.kmasks
    rip           := sRaw.rip
    rflags        := sRaw.rflags
    mxcsr         := sRaw.mxcsr
    fsBase        := sRaw.fsBase
    gsBase        := sRaw.gsBase
    status        := .Running
    sigAltStack   := ts.sigAltStack
    sigMask       := ts.sigMask
    sigPending    := ts.sigPending
    clearChildTid := ts.clearChildTid
    futexWait     := none
  }
  have hg'_ms : g'.ms = g.ms.applyThreadSingle os ts sRaw := GhostMtState.applyThreadSingle_ms_of_some hl
  have hg'_eq : g' = gMem.setThread tid ts' := by
    have h := applyThreadSingle_eq_setThread_mem hl sRaw hsRaw_run hsRaw_cpu hsRaw_os
    simpa only [g', gMem, ts', hsRaw_mem] using h
  have hts_sig := hwf.2.2.2.2.2.2.2.1.2 tid ts hts
  have hupd_reg :
      iprop(ownMtStateAuth (Extra := Extra) gMem ∗ regsOwnAt tid rb) ⊢
        |==> iprop(ownMtStateAuth g' ∗
                   regsOwnAt tid (X86Regs.ofState sRaw)) := by
    rw [hg'_eq]
    exact regsOwnAt_update gMem tid ts ts' rb (X86Regs.ofState sRaw)
      hts rfl hsRaw_vec hsRaw_km hsRaw_fs hsRaw_gs rfl rfl rfl hts_sig
  have hwf' : MtStateWf cpuPre g' := by
    refine mtStateWf_applyThreadSingle hwf hts hrun (by rw [hsRaw_cpu]; exact hwf.1)
      (fun _ => ⟨hsRaw_vec, hsRaw_km⟩) hsRaw_va
      (by rw [hsRaw_os]; exact hwf.2.2.2.2.2.2.2.1.1)
      (by rw [hsRaw_os]; exact hts_sig)
  have halw' : always g'.ms
      (tr ++ mtStepEffects prog g.ms os (g.ms.applyThreadSingle os ts sRaw)) := by
    rw [hg'_ms]; exact halw_step os g.ms tr ts sRaw halw hge hms_ts hrun hfw hstep
  have hmeta :
      g'.ms = g.ms.applyThreadSingle os ts sRaw ∧
      g'.shared.groupExit = none ∧
      g'.nextTid = g.nextTid ∧
      g'.threads tid = some ts' ∧
      ts'.status = .Running ∧
      ts'.futexWait = none ∧
      (∀ t, 1 ≤ t → t ≤ g.nextTid - 1 → t ≠ tid →
        g'.threads t = g.threads t) ∧
      MtStateWf cpuPre g' ∧
      always g'.ms
        (tr ++ mtStepEffects prog g.ms os (g.ms.applyThreadSingle os ts sRaw)) := by
    refine ⟨hg'_ms, ?_, GhostMtState.applyThreadSingle_nextTid g tid ts sRaw, ?_, rfl, rfl, fun t _ _ hne => ?_, hwf', halw'⟩
    · rw [hg'_eq, GhostMtState.setThread_shared]; exact hge
    · rw [hg'_eq, GhostMtState.setThread_threads_of_some (show gMem.lthreads tid = some (os, ts) from hl)]; simp
    · rw [hg'_eq, GhostMtState.setThread_threads_ne _ _ hne]; rfl
  have hhi0 : res.undefGprHi32 = 0#16 :=
    X86.Model.execInstPure_undefGprHi32_zero hnoHi32
  have hag_regs' : RegFile.agreeExcept ug rb'.regs (X86Regs.ofState sRaw).regs := by
    rw [← hug', ← hrb']
    exact RegFile.agreeExcept_of_agreeExceptMask_zero (hhi0 ▸ hag_regs)
  have hag_rf' : RFlags.agreeExcept uf rb'.rflags (X86Regs.ofState sRaw).rflags := by
    rw [← huf', ← hrb']; exact hag_rf
  have hag_xmms' : (X86Regs.ofState sRaw).xmms = rb'.xmms := by
    rw [← hrb']; exact hag_xmms
  have hag_mxcsr' : (X86Regs.ofState sRaw).mxcsr = rb'.mxcsr := by
    rw [← hrb']; exact hag_mxcsr
  have hag_vecHi' : (X86Regs.ofState sRaw).vecHi = rb'.vecHi := by
    rw [← hrb']; exact hag_vec
  have hwp' := hcont (X86Regs.ofState sRaw) hag_regs' hag_rf' hag_xmms' hag_mxcsr' hag_vecHi' res.state.mem
  have hrip_ts' : ts'.rip = nextPc := hsRaw_rip
  have hbupd_step :
      iprop((|==> iprop(ownMtStateAuth (Extra := Extra) gMem ∗ Q_mem res.state.mem)) ∗
            (codeBytes pc bs ∗ regsOwnAt tid rb ∗ F ∗ (£ 1 : X86MtIPropFor Extra))) ⊢
        |==> iprop(ownMtStateAuth g' ∗
                   wpStop prog stop tid E ts'.rip always cpuPre) := by
    refine Iris.BIUpdate.frame_right.trans ((Iris.BIUpdate.mono ?_).trans Iris.BIUpdate.trans)
    have hre2 :
        iprop((ownMtStateAuth (Extra := Extra) gMem ∗ Q_mem res.state.mem) ∗
              (codeBytes pc bs ∗ regsOwnAt tid rb ∗ F ∗ (£ 1 : X86MtIPropFor Extra))) ⊢
          iprop((ownMtStateAuth gMem ∗ regsOwnAt tid rb) ∗
                ((£ 1 : X86MtIPropFor Extra) ∗ codeBytes pc bs ∗ Q_mem res.state.mem ∗ F)) :=
      entails_of_eq (by ac_rfl)
    refine hre2.trans ((Iris.BI.sep_mono hupd_reg .rfl).trans ?_)
    refine Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono ?_)
    have hre3 :
        iprop((ownMtStateAuth (Extra := Extra) g' ∗
               regsOwnAt tid (X86Regs.ofState sRaw)) ∗
              ((£ 1 : X86MtIPropFor Extra) ∗ codeBytes pc bs ∗ Q_mem res.state.mem ∗ F)) ⊢
          iprop(ownMtStateAuth g' ∗
                ((£ 1 : X86MtIPropFor Extra) ∗ codeBytes pc bs ∗
                  regsOwnAt tid (X86Regs.ofState sRaw) ∗ Q_mem res.state.mem ∗ F)) :=
      entails_of_eq (by ac_rfl)
    rw [hrip_ts']
    exact hre3.trans (Iris.BI.sep_mono .rfl hwp')
  have hbupd_pack :
      iprop((|==> iprop(ownMtStateAuth (Extra := Extra) gMem ∗ Q_mem res.state.mem)) ∗
            (codeBytes pc bs ∗ regsOwnAt tid rb ∗ F ∗ (£ 1 : X86MtIPropFor Extra) ∗ fupd ∅ E iprop(emp))) ⊢
        fupd ∅ E iprop(ownMtStateAuth g' ∗
                       wpStop prog stop tid E ts'.rip always cpuPre) := by
    have hre4 :
        iprop((|==> iprop(ownMtStateAuth (Extra := Extra) gMem ∗ Q_mem res.state.mem)) ∗
              (codeBytes pc bs ∗ regsOwnAt tid rb ∗ F ∗ (£ 1 : X86MtIPropFor Extra) ∗ fupd ∅ E iprop(emp))) ⊢
          iprop(((|==> iprop(ownMtStateAuth gMem ∗ Q_mem res.state.mem)) ∗
                 (codeBytes pc bs ∗ regsOwnAt tid rb ∗ F ∗ (£ 1 : X86MtIPropFor Extra))) ∗
                fupd ∅ E iprop(emp)) :=
      entails_of_eq (by ac_rfl)
    exact hre4.trans ((Iris.BI.sep_mono hbupd_step .rfl).trans bupd_and_restore_to_fupd)
  refine hbupd_pack.trans (fupd_mono ?_)
  exact ((sep_pure_intro_l hmeta .rfl).trans
    (Iris.BI.exists_intro (Ψ := fun ts' => iprop(
      ⌜g'.ms = g.ms.applyThreadSingle os ts sRaw ∧
       g'.shared.groupExit = none ∧
       g'.nextTid = g.nextTid ∧
       g'.threads tid = some ts' ∧
       ts'.status = .Running ∧
       ts'.futexWait = none ∧
       (∀ t, 1 ≤ t → t ≤ g.nextTid - 1 → t ≠ tid →
         g'.threads t = g.threads t) ∧
       MtStateWf cpuPre g' ∧
       always g'.ms
         (tr ++ mtStepEffects prog g.ms os (g.ms.applyThreadSingle os ts sRaw))⌝ ∗
      ownMtStateAuth g' ∗
      wpStop prog stop tid E ts'.rip always cpuPre)) ts')).trans
    (Iris.BI.exists_intro (Ψ := fun g1 => iprop(∃ ts' : ThreadState,
      ⌜g1.ms = g.ms.applyThreadSingle os ts sRaw ∧
       g1.shared.groupExit = none ∧
       g1.nextTid = g.nextTid ∧
       g1.threads tid = some ts' ∧
       ts'.status = .Running ∧
       ts'.futexWait = none ∧
       (∀ t, 1 ≤ t → t ≤ g.nextTid - 1 → t ≠ tid →
         g1.threads t = g.threads t) ∧
       MtStateWf cpuPre g1 ∧
       always g1.ms
         (tr ++ mtStepEffects prog g.ms os (g.ms.applyThreadSingle os ts sRaw))⌝ ∗
      ownMtStateAuth g1 ∗
      wpStop prog stop tid E ts'.rip always cpuPre)) g')

/-- Direct frame-polymorphic `wpStop` step rule for a pure register/flag/XMM/control-flow
    instruction (no memory writes, no `SYSCALL`, no hardware nondeterminism), delivering `£ 1`
    at arbitrary mask `E`. -/
theorem wpStop_step_pure {Extra : ExtraGF}
    {prog : X86.Program} {stop always : MtState → List X86.Effect → Prop}
    {cpuPre : CpuProfile → Prop}
    {tid : Tid} {E : CoPset} {pc nextPc : BitVec 64}
    {bs : List (BitVec 8)} {inst : Instr}
    {rb rb' : X86Regs} {ug : BitVec 16} {uf : RFlagsMask}
    {F : X86MtIPropFor Extra}
    (hcode : prog.code = []) (hext : prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (hnsvc : inst ≠ .syscall) (hdet : inst.isNondetHw = false)
    (halw_step : AlwaysPureStepPreserved prog tid always)
    (heval : ∀ s : X86.State,
      s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
      s.vecHi = VecHiFile.empty → s.kmasks = KMaskRegFile.empty → cpuPre s.cpu →
      let res := execInstPure inst bs.length s
      res.state.status = .Running ∧
      res.state.rip = nextPc ∧
      X86Regs.ofState res.state = rb' ∧
      res.undefGpr = ug ∧
      res.undefFlags = uf ∧
      res.state.mem = s.mem ∧
      res.state.vecHi = VecHiFile.empty ∧
      res.state.kmasks = KMaskRegFile.empty ∧
      res.state.fsBase = s.fsBase ∧
      res.state.gsBase = s.gsBase ∧
      res.state.os = s.os ∧
      res.state.cpu = s.cpu)
    (hcont : ∀ rb1 : X86Regs,
      RegFile.agreeExcept ug rb'.regs rb1.regs →
      RFlags.agreeExcept uf rb'.rflags rb1.rflags →
      rb1.xmms = rb'.xmms →
      rb1.mxcsr = rb'.mxcsr →
      rb1.vecHi = rb'.vecHi →
      iprop((£ 1 : X86MtIPropFor Extra) ∗ codeBytes pc bs ∗ regsOwnAt tid rb1 ∗ F) ⊢
        wpStop prog stop tid E nextPc always cpuPre)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl) :
    iprop(codeBytes (Extra := Extra) pc bs ∗ regsOwnAt tid rb ∗ F) ⊢
      wpStop prog stop tid E pc always cpuPre := by
  have hpre :
      iprop(codeBytes (Extra := Extra) pc bs ∗ regsOwnAt tid rb ∗ F) ⊢
        iprop(codeBytes pc bs ∗ regsOwnAt tid rb ∗ emp ∗ F) :=
    Iris.BI.sep_emp.mpr.trans (entails_of_eq (by ac_rfl))
  refine hpre.trans (wpStop_step_exec_core (P_mem := iprop(emp)) (Q_mem := fun _ => iprop(emp)) (F := F)
    hcode hext hpos hle15 hdec hnsvc hdet halw_step (fun ms ts hwf hts hrun hrip _ hrb => ?_)
    (fun rb1 hrg hrf hxm hmx hvh _ =>
      (entails_of_eq (by ac_rfl) : _ ⊢ iprop(((£ 1 : X86MtIPropFor Extra) ∗ codeBytes pc bs ∗ regsOwnAt tid rb1 ∗ F) ∗ emp)).trans
        (Iris.BI.sep_emp.mp.trans (hcont rb1 hrg hrf hxm hmx hvh))) hnoHi32)
  have ⟨hvec, hkm⟩ := hwf.2.2.2.2.2.1 tid ts hts hrun
  obtain ⟨hst', hrip', hrb', hug', huf', hmem', hvec', hkm', hfs', hgs', hos', hcpu'⟩ :=
    heval (ms.toThreadSingle ts) hrun hrip hrb hvec hkm hwf.1
  have hmem_ms : (execInstPure inst bs.length (ms.toThreadSingle ts)).state.mem = ms.shared.mem := hmem'
  refine sep_pure_intro_l
    ⟨hst', hrip', hrb', hug', huf', hvec', hkm', hfs', hgs', hos', hcpu', hmem_ms ▸ hwf.2.2.2.2.2.2.1⟩ ?_
  rw [hmem_ms, show ms.withShared { ms.shared with mem := ms.shared.mem } = ms by cases ms; rfl]
  exact Iris.BIUpdate.intro

/-- Deterministic specialization of `wpStop_step_pure` (`undefGpr = 0`, `undefFlags = none`). -/
theorem wpStop_step_pure_det {Extra : ExtraGF}
    {prog : X86.Program} {stop always : MtState → List X86.Effect → Prop}
    {cpuPre : CpuProfile → Prop}
    {tid : Tid} {E : CoPset} {pc nextPc : BitVec 64}
    {bs : List (BitVec 8)} {inst : Instr} {rb rb' : X86Regs}
    {F : X86MtIPropFor Extra}
    (hcode : prog.code = []) (hext : prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (hnsvc : inst ≠ .syscall) (hdet : inst.isNondetHw = false)
    (halw_step : AlwaysPureStepPreserved prog tid always)
    (heval : ∀ s : X86.State,
      s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
      s.vecHi = VecHiFile.empty → s.kmasks = KMaskRegFile.empty → cpuPre s.cpu →
      let res := execInstPure inst bs.length s
      res.state.status = .Running ∧
      res.state.rip = nextPc ∧
      X86Regs.ofState res.state = rb' ∧
      res.undefGpr = 0#16 ∧
      res.undefFlags = RFlagsMask.none ∧
      res.state.mem = s.mem ∧
      res.state.vecHi = VecHiFile.empty ∧
      res.state.kmasks = KMaskRegFile.empty ∧
      res.state.fsBase = s.fsBase ∧
      res.state.gsBase = s.gsBase ∧
      res.state.os = s.os ∧
      res.state.cpu = s.cpu)
    (hcont : iprop((£ 1 : X86MtIPropFor Extra) ∗ codeBytes pc bs ∗ regsOwnAt tid rb' ∗ F) ⊢
      wpStop prog stop tid E nextPc always cpuPre)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl) :
    iprop(codeBytes (Extra := Extra) pc bs ∗ regsOwnAt tid rb ∗ F) ⊢
      wpStop prog stop tid E pc always cpuPre :=
  wpStop_step_pure hcode hext hpos hle15 hdec hnsvc hdet halw_step heval (fun rb1 hrg hrf hxm hmx hvh => by
    rw [regs_eq_of_agree_zero hrg hrf hxm hmx hvh]; exact hcont) hnoHi32

/-- Direct frame-polymorphic `wpStop` step rule for an instruction reading
    `ptsToBytes addr dq memBs` (for any `dq : DFrac`, including fractional `.own q` and
    `.discard`) without modifying memory. -/
theorem wpStop_step_mem_read {Extra : ExtraGF}
    {prog : X86.Program} {stop always : MtState → List X86.Effect → Prop}
    {cpuPre : CpuProfile → Prop}
    {tid : Tid} {E : CoPset} {pc nextPc addr : BitVec 64}
    {bs memBs : List (BitVec 8)} {dq : DFrac} {inst : Instr}
    {rb rb' : X86Regs} {ug : BitVec 16} {uf : RFlagsMask}
    {F : X86MtIPropFor Extra}
    (hcode : prog.code = []) (hext : prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (hnsvc : inst ≠ .syscall) (hdet : inst.isNondetHw = false)
    (halw_step : AlwaysPureStepPreserved prog tid always)
    (heval : ∀ s : X86.State,
      s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
      s.vecHi = VecHiFile.empty → s.kmasks = KMaskRegFile.empty → cpuPre s.cpu →
      s.mem.canRead addr memBs.length = true →
      s.mem.readBytes addr memBs.length = memBs →
      let res := execInstPure inst bs.length s
      res.state.status = .Running ∧
      res.state.rip = nextPc ∧
      X86Regs.ofState res.state = rb' ∧
      res.undefGpr = ug ∧
      res.undefFlags = uf ∧
      res.state.mem = s.mem ∧
      res.state.vecHi = VecHiFile.empty ∧
      res.state.kmasks = KMaskRegFile.empty ∧
      res.state.fsBase = s.fsBase ∧
      res.state.gsBase = s.gsBase ∧
      res.state.os = s.os ∧
      res.state.cpu = s.cpu)
    (hcont : ∀ rb1 : X86Regs,
      RegFile.agreeExcept ug rb'.regs rb1.regs →
      RFlags.agreeExcept uf rb'.rflags rb1.rflags →
      rb1.xmms = rb'.xmms →
      rb1.mxcsr = rb'.mxcsr →
      rb1.vecHi = rb'.vecHi →
      iprop((£ 1 : X86MtIPropFor Extra) ∗ codeBytes pc bs ∗ regsOwnAt tid rb1 ∗
            ptsToBytes addr dq memBs ∗ F) ⊢
        wpStop prog stop tid E nextPc always cpuPre)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl) :
    iprop(codeBytes (Extra := Extra) pc bs ∗ regsOwnAt tid rb ∗ ptsToBytes addr dq memBs ∗ F) ⊢
      wpStop prog stop tid E pc always cpuPre := by
  refine wpStop_step_exec_core
    (P_mem := ptsToBytes addr dq memBs) (Q_mem := fun _ => ptsToBytes addr dq memBs) (F := F)
    hcode hext hpos hle15 hdec hnsvc hdet halw_step (fun ms ts hwf hts hrun hrip _ hrb => ?_)
    (fun rb1 hrg hrf hxm hmx hvh _ => hcont rb1 hrg hrf hxm hmx hvh) hnoHi32
  refine sep_dup_extract_pure (ptsToBytes_read_agree ms addr dq memBs) fun ⟨hcr, hrb_mem⟩ => ?_
  have ⟨hvec, hkm⟩ := hwf.2.2.2.2.2.1 tid ts hts hrun
  obtain ⟨hst', hrip', hrb', hug', huf', hmem', hvec', hkm', hfs', hgs', hos', hcpu'⟩ :=
    heval (ms.toThreadSingle ts) hrun hrip hrb hvec hkm hwf.1 hcr hrb_mem
  have hmem_ms : (execInstPure inst bs.length (ms.toThreadSingle ts)).state.mem = ms.shared.mem := hmem'
  refine sep_pure_intro_l
    ⟨hst', hrip', hrb', hug', huf', hvec', hkm', hfs', hgs', hos', hcpu', hmem_ms ▸ hwf.2.2.2.2.2.2.1⟩ ?_
  rw [hmem_ms, show ms.withShared { ms.shared with mem := ms.shared.mem } = ms by cases ms; rfl]
  exact Iris.BIUpdate.intro

/-- Direct frame-polymorphic `wpStop` step rule for an instruction writing `bsNew`
    (`bsOld.length = bsNew.length`) to exclusive `ptsToBytes addr (.own 1) bsOld`. -/
theorem wpStop_step_mem_write_ptsTo {Extra : ExtraGF}
    {prog : X86.Program} {stop always : MtState → List X86.Effect → Prop}
    {cpuPre : CpuProfile → Prop}
    {tid : Tid} {E : CoPset} {pc nextPc addr : BitVec 64}
    {bs bsOld bsNew : List (BitVec 8)} {inst : Instr}
    {rb rb' : X86Regs} {ug : BitVec 16} {uf : RFlagsMask}
    {F : X86MtIPropFor Extra}
    (hcode : prog.code = []) (hext : prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (hnsvc : inst ≠ .syscall) (hdet : inst.isNondetHw = false)
    (hlenEq : bsOld.length = bsNew.length)
    (halw_step : AlwaysPureStepPreserved prog tid always)
    (heval : ∀ s : X86.State,
      s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
      s.vecHi = VecHiFile.empty → s.kmasks = KMaskRegFile.empty → cpuPre s.cpu →
      s.mem.canRead addr bsOld.length = true →
      s.mem.canWrite addr bsOld.length = true →
      s.mem.readBytes addr bsOld.length = bsOld →
      let res := execInstPure inst bs.length s
      res.state.status = .Running ∧
      res.state.rip = nextPc ∧
      X86Regs.ofState res.state = rb' ∧
      res.undefGpr = ug ∧
      res.undefFlags = uf ∧
      res.state.mem = s.mem.writeBytes addr bsNew ∧
      res.state.vecHi = VecHiFile.empty ∧
      res.state.kmasks = KMaskRegFile.empty ∧
      res.state.fsBase = s.fsBase ∧
      res.state.gsBase = s.gsBase ∧
      res.state.os = s.os ∧
      res.state.cpu = s.cpu)
    (hcont : ∀ rb1 : X86Regs,
      RegFile.agreeExcept ug rb'.regs rb1.regs →
      RFlags.agreeExcept uf rb'.rflags rb1.rflags →
      rb1.xmms = rb'.xmms →
      rb1.mxcsr = rb'.mxcsr →
      rb1.vecHi = rb'.vecHi →
      iprop((£ 1 : X86MtIPropFor Extra) ∗ codeBytes pc bs ∗ regsOwnAt tid rb1 ∗
            ptsToBytes addr (.own 1) bsNew ∗ F) ⊢
        wpStop prog stop tid E nextPc always cpuPre)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl) :
    iprop(codeBytes (Extra := Extra) pc bs ∗ regsOwnAt tid rb ∗ ptsToBytes addr (.own 1) bsOld ∗ F) ⊢
      wpStop prog stop tid E pc always cpuPre := by
  refine wpStop_step_exec_core
    (P_mem := ptsToBytes addr (.own 1) bsOld) (Q_mem := fun _ => ptsToBytes addr (.own 1) bsNew) (F := F)
    hcode hext hpos hle15 hdec hnsvc hdet halw_step (fun ms ts hwf hts hrun hrip _ hrb => ?_)
    (fun rb1 hrg hrf hxm hmx hvh _ => hcont rb1 hrg hrf hxm hmx hvh) hnoHi32
  have hcw_ent :
      iprop(ownMtStateAuth (Extra := Extra) ms ∗ ptsToBytes addr (.own 1) bsOld) ⊢
        ⌜ms.shared.mem.canRead addr bsOld.length = true ∧
         ms.shared.mem.canWrite addr bsOld.length = true ∧
         ms.shared.mem.readBytes addr bsOld.length = bsOld⌝ := by
    rw [ptsToBytes_eq]
    refine (ownMtStateAuth_frag_agree ms _).trans (Iris.BI.pure_mono fun hrel =>
      ⟨AtomSep.linuxMemRel_ptsTo_canRead hrel.2.2.2.2,
       (AtomSep.linuxMemRel_ptsTo_canWrite_full hrel.2.2.2.2).2,
       AtomSep.linuxMemRel_ptsTo_readBytes hrel.2.2.2.2⟩)
  refine sep_dup_extract_pure hcw_ent fun ⟨hcr, hcw, hrb_mem⟩ => ?_
  have ⟨hvec, hkm⟩ := hwf.2.2.2.2.2.1 tid ts hts hrun
  obtain ⟨hst', hrip', hrb', hug', huf', hmem', hvec', hkm', hfs', hgs', hos', hcpu'⟩ :=
    heval (ms.toThreadSingle ts) hrun hrip hrb hvec hkm hwf.1 hcr hcw hrb_mem
  have hmem_ms : (execInstPure inst bs.length (ms.toThreadSingle ts)).state.mem =
      ms.shared.mem.writeBytes addr bsNew := hmem'
  have hva' : X86UserVaMapped (execInstPure inst bs.length (ms.toThreadSingle ts)).state.mem := by
    rw [hmem_ms]; exact AtomSep.LinuxMem.writeBytes_userVaMapped hwf.2.2.2.2.2.2.1 addr bsNew
  refine sep_pure_intro_l ⟨hst', hrip', hrb', hug', huf', hvec', hkm', hfs', hgs', hos', hcpu', hva'⟩ ?_
  rw [hmem_ms]
  exact ptsToBytes_write_update ms addr hlenEq

/-- Direct frame-polymorphic `wpStop` step rule for an instruction initializing
    `ptsToUninit addr bsNew.length` with `bsNew`, producing `ptsToBytes addr (.own 1) bsNew`. -/
theorem wpStop_step_mem_write_uninit {Extra : ExtraGF}
    {prog : X86.Program} {stop always : MtState → List X86.Effect → Prop}
    {cpuPre : CpuProfile → Prop}
    {tid : Tid} {E : CoPset} {pc nextPc addr : BitVec 64}
    {bs bsNew : List (BitVec 8)} {inst : Instr}
    {rb rb' : X86Regs} {ug : BitVec 16} {uf : RFlagsMask}
    {F : X86MtIPropFor Extra}
    (hcode : prog.code = []) (hext : prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (hnsvc : inst ≠ .syscall) (hdet : inst.isNondetHw = false)
    (halw_step : AlwaysPureStepPreserved prog tid always)
    (heval : ∀ s : X86.State,
      s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
      s.vecHi = VecHiFile.empty → s.kmasks = KMaskRegFile.empty → cpuPre s.cpu →
      s.mem.canWrite addr bsNew.length = true →
      let res := execInstPure inst bs.length s
      res.state.status = .Running ∧
      res.state.rip = nextPc ∧
      X86Regs.ofState res.state = rb' ∧
      res.undefGpr = ug ∧
      res.undefFlags = uf ∧
      res.state.mem = s.mem.writeBytes addr bsNew ∧
      res.state.vecHi = VecHiFile.empty ∧
      res.state.kmasks = KMaskRegFile.empty ∧
      res.state.fsBase = s.fsBase ∧
      res.state.gsBase = s.gsBase ∧
      res.state.os = s.os ∧
      res.state.cpu = s.cpu)
    (hcont : ∀ rb1 : X86Regs,
      RegFile.agreeExcept ug rb'.regs rb1.regs →
      RFlags.agreeExcept uf rb'.rflags rb1.rflags →
      rb1.xmms = rb'.xmms →
      rb1.mxcsr = rb'.mxcsr →
      rb1.vecHi = rb'.vecHi →
      iprop((£ 1 : X86MtIPropFor Extra) ∗ codeBytes pc bs ∗ regsOwnAt tid rb1 ∗
            ptsToBytes addr (.own 1) bsNew ∗ F) ⊢
        wpStop prog stop tid E nextPc always cpuPre)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl) :
    iprop(codeBytes (Extra := Extra) pc bs ∗ regsOwnAt tid rb ∗ ptsToUninit addr bsNew.length ∗ F) ⊢
      wpStop prog stop tid E pc always cpuPre := by
  refine wpStop_step_exec_core
    (P_mem := ptsToUninit addr bsNew.length) (Q_mem := fun _ => ptsToBytes addr (.own 1) bsNew) (F := F)
    hcode hext hpos hle15 hdec hnsvc hdet halw_step (fun ms ts hwf hts hrun hrip _ hrb => ?_)
    (fun rb1 hrg hrf hxm hmx hvh _ => hcont rb1 hrg hrf hxm hmx hvh) hnoHi32
  refine sep_dup_extract_pure (ptsToUninit_canWrite_agree ms addr bsNew.length) fun hcw => ?_
  have ⟨hvec, hkm⟩ := hwf.2.2.2.2.2.1 tid ts hts hrun
  obtain ⟨hst', hrip', hrb', hug', huf', hmem', hvec', hkm', hfs', hgs', hos', hcpu'⟩ :=
    heval (ms.toThreadSingle ts) hrun hrip hrb hvec hkm hwf.1 hcw
  have hmem_ms : (execInstPure inst bs.length (ms.toThreadSingle ts)).state.mem =
      ms.shared.mem.writeBytes addr bsNew := hmem'
  have hva' : X86UserVaMapped (execInstPure inst bs.length (ms.toThreadSingle ts)).state.mem := by
    rw [hmem_ms]; exact AtomSep.LinuxMem.writeBytes_userVaMapped hwf.2.2.2.2.2.2.1 addr bsNew
  refine sep_pure_intro_l ⟨hst', hrip', hrb', hug', huf', hvec', hkm', hfs', hgs', hos', hcpu', hva'⟩ ?_
  rw [hmem_ms]
  exact ptsToUninit_write_update ms addr bsNew

/-- Direct frame-polymorphic `wpStop` step rule for an instruction reading
    `ptsToBytes rAddr dq rBs` while updating `ptsToBytes wAddr (.own 1) wBsOld` to `wBsNew`. -/
theorem wpStop_step_mem_read_write_ptsTo {Extra : ExtraGF}
    {prog : X86.Program} {stop always : MtState → List X86.Effect → Prop}
    {cpuPre : CpuProfile → Prop}
    {tid : Tid} {E : CoPset} {pc nextPc rAddr wAddr : BitVec 64}
    {bs rBs wBsOld wBsNew : List (BitVec 8)} {dq : DFrac} {inst : Instr}
    {rb rb' : X86Regs} {ug : BitVec 16} {uf : RFlagsMask}
    {F : X86MtIPropFor Extra}
    (hcode : prog.code = []) (hext : prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (hnsvc : inst ≠ .syscall) (hdet : inst.isNondetHw = false)
    (hlenEq : wBsOld.length = wBsNew.length)
    (halw_step : AlwaysPureStepPreserved prog tid always)
    (heval : ∀ s : X86.State,
      s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
      s.vecHi = VecHiFile.empty → s.kmasks = KMaskRegFile.empty → cpuPre s.cpu →
      s.mem.canRead rAddr rBs.length = true →
      s.mem.readBytes rAddr rBs.length = rBs →
      s.mem.canRead wAddr wBsOld.length = true →
      s.mem.canWrite wAddr wBsOld.length = true →
      s.mem.readBytes wAddr wBsOld.length = wBsOld →
      let res := execInstPure inst bs.length s
      res.state.status = .Running ∧
      res.state.rip = nextPc ∧
      X86Regs.ofState res.state = rb' ∧
      res.undefGpr = ug ∧
      res.undefFlags = uf ∧
      res.state.mem = s.mem.writeBytes wAddr wBsNew ∧
      res.state.vecHi = VecHiFile.empty ∧
      res.state.kmasks = KMaskRegFile.empty ∧
      res.state.fsBase = s.fsBase ∧
      res.state.gsBase = s.gsBase ∧
      res.state.os = s.os ∧
      res.state.cpu = s.cpu)
    (hcont : ∀ rb1 : X86Regs,
      RegFile.agreeExcept ug rb'.regs rb1.regs →
      RFlags.agreeExcept uf rb'.rflags rb1.rflags →
      rb1.xmms = rb'.xmms →
      rb1.mxcsr = rb'.mxcsr →
      rb1.vecHi = rb'.vecHi →
      iprop((£ 1 : X86MtIPropFor Extra) ∗ codeBytes pc bs ∗ regsOwnAt tid rb1 ∗
            ptsToBytes rAddr dq rBs ∗ ptsToBytes wAddr (.own 1) wBsNew ∗ F) ⊢
        wpStop prog stop tid E nextPc always cpuPre)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl) :
    iprop(codeBytes (Extra := Extra) pc bs ∗ regsOwnAt tid rb ∗
          ptsToBytes rAddr dq rBs ∗ ptsToBytes wAddr (.own 1) wBsOld ∗ F) ⊢
      wpStop prog stop tid E pc always cpuPre := by
  have hpre :
      iprop(codeBytes (Extra := Extra) pc bs ∗ regsOwnAt tid rb ∗
            ptsToBytes rAddr dq rBs ∗ ptsToBytes wAddr (.own 1) wBsOld ∗ F) ⊢
        iprop(codeBytes pc bs ∗ regsOwnAt tid rb ∗
              (ptsToBytes rAddr dq rBs ∗ ptsToBytes wAddr (.own 1) wBsOld) ∗ F) :=
    entails_of_eq (by ac_rfl)
  refine hpre.trans (wpStop_step_exec_core
    (P_mem := iprop(ptsToBytes rAddr dq rBs ∗ ptsToBytes wAddr (.own 1) wBsOld))
    (Q_mem := fun _ => iprop(ptsToBytes rAddr dq rBs ∗ ptsToBytes wAddr (.own 1) wBsNew))
    (F := F)
    hcode hext hpos hle15 hdec hnsvc hdet halw_step (fun ms ts hwf hts hrun hrip _ hrb => ?_)
    (fun rb1 hrg hrf hxm hmx hvh _ =>
      (entails_of_eq (by ac_rfl)).trans (hcont rb1 hrg hrf hxm hmx hvh)) hnoHi32)
  have hr_ent :
      iprop(ownMtStateAuth (Extra := Extra) ms ∗
            (ptsToBytes rAddr dq rBs ∗ ptsToBytes wAddr (.own 1) wBsOld)) ⊢
        ⌜ms.shared.mem.canRead rAddr rBs.length = true ∧
         ms.shared.mem.readBytes rAddr rBs.length = rBs⌝ :=
    (Iris.BI.sep_mono .rfl Iris.BI.sep_elim_left).trans (ptsToBytes_read_agree ms rAddr dq rBs)
  have hw_ent :
      iprop(ownMtStateAuth (Extra := Extra) ms ∗
            (ptsToBytes rAddr dq rBs ∗ ptsToBytes wAddr (.own 1) wBsOld)) ⊢
        ⌜ms.shared.mem.canRead wAddr wBsOld.length = true ∧
         ms.shared.mem.canWrite wAddr wBsOld.length = true ∧
         ms.shared.mem.readBytes wAddr wBsOld.length = wBsOld⌝ := by
    refine (Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right).trans ?_
    rw [ptsToBytes_eq]
    exact (ownMtStateAuth_frag_agree ms _).trans (Iris.BI.pure_mono fun hrel =>
      ⟨AtomSep.linuxMemRel_ptsTo_canRead hrel.2.2.2.2,
       (AtomSep.linuxMemRel_ptsTo_canWrite_full hrel.2.2.2.2).2,
       AtomSep.linuxMemRel_ptsTo_readBytes hrel.2.2.2.2⟩)
  refine sep_dup_extract_pure hr_ent fun ⟨hcr_r, hrb_r⟩ => ?_
  refine sep_dup_extract_pure hw_ent fun ⟨hcr_w, hcw_w, hrb_w⟩ => ?_
  have ⟨hvec, hkm⟩ := hwf.2.2.2.2.2.1 tid ts hts hrun
  obtain ⟨hst', hrip', hrb', hug', huf', hmem', hvec', hkm', hfs', hgs', hos', hcpu'⟩ :=
    heval (ms.toThreadSingle ts) hrun hrip hrb hvec hkm hwf.1 hcr_r hrb_r hcr_w hcw_w hrb_w
  have hmem_ms : (execInstPure inst bs.length (ms.toThreadSingle ts)).state.mem =
      ms.shared.mem.writeBytes wAddr wBsNew := hmem'
  have hva' : X86UserVaMapped (execInstPure inst bs.length (ms.toThreadSingle ts)).state.mem := by
    rw [hmem_ms]; exact AtomSep.LinuxMem.writeBytes_userVaMapped hwf.2.2.2.2.2.2.1 wAddr wBsNew
  refine sep_pure_intro_l ⟨hst', hrip', hrb', hug', huf', hvec', hkm', hfs', hgs', hos', hcpu', hva'⟩ ?_
  rw [hmem_ms]
  have hre :
      iprop(ownMtStateAuth (Extra := Extra) ms ∗
            (ptsToBytes rAddr dq rBs ∗ ptsToBytes wAddr (.own 1) wBsOld)) ⊢
        iprop((ownMtStateAuth ms ∗ ptsToBytes wAddr (.own 1) wBsOld) ∗ ptsToBytes rAddr dq rBs) :=
    entails_of_eq (by ac_rfl)
  exact hre.trans ((Iris.BI.sep_mono (ptsToBytes_write_update ms wAddr hlenEq) .rfl).trans
    (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono (entails_of_eq (by ac_rfl)))))

/-- Direct frame-polymorphic `wpStop` step rule for a pure instruction reading thread-local
    `fsBaseOwnAt tid dq fsVal`. -/
theorem wpStop_step_fs_read {Extra : ExtraGF}
    {prog : X86.Program} {stop always : MtState → List X86.Effect → Prop}
    {cpuPre : CpuProfile → Prop}
    {tid : Tid} {E : CoPset} {pc nextPc fsVal : BitVec 64} {dq : DFrac}
    {bs : List (BitVec 8)} {inst : Instr}
    {rb rb' : X86Regs} {ug : BitVec 16} {uf : RFlagsMask}
    {F : X86MtIPropFor Extra}
    (hcode : prog.code = []) (hext : prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (hnsvc : inst ≠ .syscall) (hdet : inst.isNondetHw = false)
    (halw_step : AlwaysPureStepPreserved prog tid always)
    (heval : ∀ s : X86.State,
      s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
      s.fsBase = fsVal →
      s.vecHi = VecHiFile.empty → s.kmasks = KMaskRegFile.empty → cpuPre s.cpu →
      let res := execInstPure inst bs.length s
      res.state.status = .Running ∧
      res.state.rip = nextPc ∧
      X86Regs.ofState res.state = rb' ∧
      res.undefGpr = ug ∧
      res.undefFlags = uf ∧
      res.state.mem = s.mem ∧
      res.state.vecHi = VecHiFile.empty ∧
      res.state.kmasks = KMaskRegFile.empty ∧
      res.state.fsBase = s.fsBase ∧
      res.state.gsBase = s.gsBase ∧
      res.state.os = s.os ∧
      res.state.cpu = s.cpu)
    (hcont : ∀ rb1 : X86Regs,
      RegFile.agreeExcept ug rb'.regs rb1.regs →
      RFlags.agreeExcept uf rb'.rflags rb1.rflags →
      rb1.xmms = rb'.xmms →
      rb1.mxcsr = rb'.mxcsr →
      rb1.vecHi = rb'.vecHi →
      iprop((£ 1 : X86MtIPropFor Extra) ∗ codeBytes pc bs ∗ regsOwnAt tid rb1 ∗
            fsBaseOwnAt tid dq fsVal ∗ F) ⊢
        wpStop prog stop tid E nextPc always cpuPre)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl) :
    iprop(codeBytes (Extra := Extra) pc bs ∗ regsOwnAt tid rb ∗ fsBaseOwnAt tid dq fsVal ∗ F) ⊢
      wpStop prog stop tid E pc always cpuPre := by
  refine wpStop_step_exec_core
    (P_mem := fsBaseOwnAt tid dq fsVal) (Q_mem := fun _ => fsBaseOwnAt tid dq fsVal) (F := F)
    hcode hext hpos hle15 hdec hnsvc hdet halw_step (fun ms ts hwf hts hrun hrip _ hrb => ?_)
    (fun rb1 hrg hrf hxm hmx hvh _ => hcont rb1 hrg hrf hxm hmx hvh) hnoHi32
  have hfs_ent :
      iprop(ownMtStateAuth (Extra := Extra) ms ∗ fsBaseOwnAt tid dq fsVal) ⊢
        ⌜ts.fsBase = fsVal⌝ :=
    (fsBaseOwnAt_agree ms tid dq fsVal).trans (Iris.BI.pure_mono fun ⟨ts0, hts0, hfs0⟩ => by
      rw [hts] at hts0; injection hts0 with heq; subst heq; exact hfs0)
  refine sep_dup_extract_pure hfs_ent fun hfs => ?_
  have ⟨hvec, hkm⟩ := hwf.2.2.2.2.2.1 tid ts hts hrun
  obtain ⟨hst', hrip', hrb', hug', huf', hmem', hvec', hkm', hfs', hgs', hos', hcpu'⟩ :=
    heval (ms.toThreadSingle ts) hrun hrip hrb hfs hvec hkm hwf.1
  have hmem_ms : (execInstPure inst bs.length (ms.toThreadSingle ts)).state.mem = ms.shared.mem := hmem'
  refine sep_pure_intro_l
    ⟨hst', hrip', hrb', hug', huf', hvec', hkm', hfs', hgs', hos', hcpu', hmem_ms ▸ hwf.2.2.2.2.2.2.1⟩ ?_
  rw [hmem_ms, show ms.withShared { ms.shared with mem := ms.shared.mem } = ms by cases ms; rfl]
  exact Iris.BIUpdate.intro

/-- Direct frame-polymorphic `wpStop` step rule for x86-64 `CALL rel32`, pushing
    `pc + bs.length` onto `ptsToUninit (rsp - 8) 8` and jumping to `pc + bs.length + disp`. -/
theorem wpStop_step_call_rel_uninit {Extra : ExtraGF}
    {prog : X86.Program} {stop always : MtState → List X86.Effect → Prop}
    {cpuPre : CpuProfile → Prop}
    {tid : Tid} {E : CoPset} {pc disp : BitVec 64} {bs : List (BitVec 8)} {rb : X86Regs}
    {F : X86MtIPropFor Extra}
    (hcode : prog.code = []) (hext : prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.callRel disp, bs.length))
    (halw_step : AlwaysPureStepPreserved prog tid always)
    (hcont :
      let nextRip := pc + BitVec.ofNat 64 bs.length
      let newRsp := rb.readReg64 .rsp - 8#64
      iprop((£ 1 : X86MtIPropFor Extra) ∗ codeBytes pc bs ∗
            regsOwnAt tid (rb.writeReg64 .rsp newRsp) ∗
            ptsTo64 newRsp (.own 1) nextRip ∗ F) ⊢
        wpStop prog stop tid E (nextRip + disp) always cpuPre) :
    iprop(codeBytes (Extra := Extra) pc bs ∗ regsOwnAt tid rb ∗
          ptsToUninit (rb.readReg64 .rsp - 8#64) 8 ∗ F) ⊢
      wpStop prog stop tid E pc always cpuPre := by
  let nextRip := pc + BitVec.ofNat 64 bs.length
  let newRsp := rb.readReg64 .rsp - 8#64
  have hlen8 : (AsmCore.leBytes64 nextRip).length = 8 := rfl
  rw [← hlen8]
  refine wpStop_step_mem_write_uninit
    (nextPc := nextRip + disp) (addr := newRsp) (bsNew := AsmCore.leBytes64 nextRip)
    (rb' := rb.writeReg64 .rsp newRsp) (ug := 0#16) (uf := RFlagsMask.none) (F := F)
    hcode hext hpos hle15 hdec (by intro h; cases h) rfl halw_step (fun s hrun hrip hrb hvec hkm _ hcw => ?_)
    fun rb1 hrg hrf hxm hmx hvh => ?_
  · have hrsp : s.readReg64 .rsp = rb.readReg64 .rsp := by rw [← hrb]; rfl
    have hcw8 : s.mem.canWrite newRsp 8 = true := by simpa [hlen8] using hcw
    have hw64 : s.mem.write64 newRsp nextRip = s.mem.writeBytes newRsp (AsmCore.leBytes64 nextRip) := by
      simp only [Mem.write64, Mem.writeBytes, AsmCore.leBytes64, BitVec.add_zero]
      rw [show newRsp + 1#64 + 1#64 = newRsp + 2#64 by bv_omega,
          show newRsp + 2#64 + 1#64 = newRsp + 3#64 by bv_omega,
          show newRsp + 3#64 + 1#64 = newRsp + 4#64 by bv_omega,
          show newRsp + 4#64 + 1#64 = newRsp + 5#64 by bv_omega,
          show newRsp + 5#64 + 1#64 = newRsp + 6#64 by bv_omega,
          show newRsp + 6#64 + 1#64 = newRsp + 7#64 by bv_omega]
    have hwop : writeOpSize s.mem .Q64 newRsp nextRip =
        some (s.mem.writeBytes newRsp (AsmCore.leBytes64 nextRip)) := by
      unfold writeOpSize
      simp only [OpSize.bytes, hcw8, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hw64]
    have hres : execInstPure (.callRel disp) bs.length s =
        EvalResult.pure (((s.setMem (s.mem.writeBytes newRsp (AsmCore.leBytes64 nextRip))).writeReg64
          .rsp newRsp).setRip (nextRip + disp)) := by
      dsimp only [execInstPure, execInstWithSvc]
      rw [hrsp, hrip, hwop]
    dsimp only; rw [hres]
    refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, hvec, hkm, rfl, rfl, rfl, rfl⟩
    rw [← hrb]; rfl
  · rw [regs_eq_of_agree_zero hrg hrf hxm hmx hvh]
    simpa only [ptsTo64_eq, ptsToBytes_eq] using hcont

/-- Direct frame-polymorphic `wpStop` step rule for x86-64 `CALL rel32`, overwriting an
    initialized 8-byte stack slot `ptsToBytes (rsp - 8) (.own 1) oldRet` with `nextRip`. -/
theorem wpStop_step_call_rel {Extra : ExtraGF}
    {prog : X86.Program} {stop always : MtState → List X86.Effect → Prop}
    {cpuPre : CpuProfile → Prop}
    {tid : Tid} {E : CoPset} {pc disp : BitVec 64} {bs oldRet : List (BitVec 8)} {rb : X86Regs}
    {F : X86MtIPropFor Extra}
    (hcode : prog.code = []) (hext : prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.callRel disp, bs.length))
    (holdLen : oldRet.length = 8)
    (halw_step : AlwaysPureStepPreserved prog tid always)
    (hcont :
      let nextRip := pc + BitVec.ofNat 64 bs.length
      let newRsp := rb.readReg64 .rsp - 8#64
      iprop((£ 1 : X86MtIPropFor Extra) ∗ codeBytes pc bs ∗
            regsOwnAt tid (rb.writeReg64 .rsp newRsp) ∗
            ptsTo64 newRsp (.own 1) nextRip ∗ F) ⊢
        wpStop prog stop tid E (nextRip + disp) always cpuPre) :
    iprop(codeBytes (Extra := Extra) pc bs ∗ regsOwnAt tid rb ∗
          ptsToBytes (rb.readReg64 .rsp - 8#64) (.own 1) oldRet ∗ F) ⊢
      wpStop prog stop tid E pc always cpuPre := by
  have hu := ptsToBytes_to_ptsToUninit (Extra := Extra) (rb.readReg64 .rsp - 8#64) oldRet
  rw [holdLen] at hu
  have hb :
      iprop(codeBytes (Extra := Extra) pc bs ∗ regsOwnAt tid rb ∗
            ptsToBytes (rb.readReg64 .rsp - 8#64) (.own 1) oldRet ∗ F) ⊢
        |==> iprop(codeBytes pc bs ∗ regsOwnAt tid rb ∗
                   ptsToUninit (rb.readReg64 .rsp - 8#64) 8 ∗ F) := by
    have hre1 :
        iprop(codeBytes (Extra := Extra) pc bs ∗ regsOwnAt tid rb ∗
              ptsToBytes (rb.readReg64 .rsp - 8#64) (.own 1) oldRet ∗ F) ⊢
          iprop(ptsToBytes (rb.readReg64 .rsp - 8#64) (.own 1) oldRet ∗
                (codeBytes pc bs ∗ regsOwnAt tid rb ∗ F)) :=
      entails_of_eq (by ac_rfl)
    exact hre1.trans ((Iris.BI.sep_mono hu .rfl).trans
      (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono (entails_of_eq (by ac_rfl)))))
  exact (hb.trans (Iris.BIUpdate.mono
    (wpStop_step_call_rel_uninit hcode hext hpos hle15 hdec halw_step hcont))).trans bupd_wpStop

/-- Direct frame-polymorphic `wpStop` step rule for 1-byte `RET` (`0xC3`), popping `retAddr`
    from `ptsTo64 rsp dq retAddr` (for any `dq : DFrac`) and jumping to `retAddr`. -/
theorem wpStop_step_ret {Extra : ExtraGF}
    {prog : X86.Program} {stop always : MtState → List X86.Effect → Prop}
    {cpuPre : CpuProfile → Prop}
    {tid : Tid} {E : CoPset} {pc retAddr : BitVec 64} {dq : DFrac} {rb : X86Regs}
    {F : X86MtIPropFor Extra}
    (hcode : prog.code = []) (hext : prog.externAt? pc = none)
    (halw_step : AlwaysPureStepPreserved prog tid always)
    (hcont :
      let rsp := rb.readReg64 .rsp
      iprop((£ 1 : X86MtIPropFor Extra) ∗ codeBytes pc [0xC3#8] ∗
            regsOwnAt tid (rb.writeReg64 .rsp (rsp + 8#64)) ∗
            ptsTo64 rsp dq retAddr ∗ F) ⊢
        wpStop prog stop tid E retAddr always cpuPre) :
    iprop(codeBytes (Extra := Extra) pc [0xC3#8] ∗ regsOwnAt tid rb ∗
          ptsTo64 (rb.readReg64 .rsp) dq retAddr ∗ F) ⊢
      wpStop prog stop tid E pc always cpuPre := by
  let rsp := rb.readReg64 .rsp
  have hdec : X86.decode [0xC3#8] = some (.ret 0#16, 1) := by decide
  have hlen8 : (AsmCore.leBytes64 retAddr).length = 8 := rfl
  have hpre :
      iprop(codeBytes (Extra := Extra) pc [0xC3#8] ∗ regsOwnAt tid rb ∗ ptsTo64 rsp dq retAddr ∗ F) =
        iprop(codeBytes pc [0xC3#8] ∗ regsOwnAt tid rb ∗
              ptsToBytes rsp dq (AsmCore.leBytes64 retAddr) ∗ F) := by
    simp only [ptsTo64_eq, ptsToBytes_eq]
  rw [hpre]
  refine wpStop_step_mem_read (nextPc := retAddr) (addr := rsp)
    (memBs := AsmCore.leBytes64 retAddr) (dq := dq)
    (rb' := rb.writeReg64 .rsp (rsp + 8#64)) (ug := 0#16) (uf := RFlagsMask.none) (F := F)
    hcode hext (by decide) (by decide) hdec (by intro h; cases h) rfl halw_step
    (fun s hrun _ hrb hvec hkm _ hcr hbytes => ?_)
    fun rb1 hrg hrf hxm hmx hvh => ?_
  · have hrsp : s.readReg64 .rsp = rsp := by
      show s.regs.get .rsp = rb.regs.get .rsp
      rw [← hrb]; rfl
    have hcr8 : s.mem.canRead rsp 8 = true := by simpa [hlen8] using hcr
    have hr64 : s.mem.read64 rsp = retAddr := read64_of_readBytes_local (by simpa [hlen8] using hbytes)
    have hres : execInstPure (.ret 0#16) [0xC3#8].length s =
        EvalResult.pure ((s.writeReg64 .rsp (rsp + 8#64)).setRip retAddr) := by
      dsimp only [execInstPure, execInstWithSvc, readOpSize]
      rw [hrsp, hcr8, hr64]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        show (0#16 : BitVec 16).zeroExtend 64 = 0#64 from rfl, BitVec.add_zero]
    dsimp only; rw [hres]
    refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, hvec, hkm, rfl, rfl, rfl, rfl⟩
    rw [← hrb]; rfl
  · rw [regs_eq_of_agree_zero hrg hrf hxm hmx hvh]
    simpa only [ptsTo64_eq, ptsToBytes_eq] using hcont

/-! ## 2. Thread-, Mask-, & Frame-Agnostic `SeqReaches` and `SeqFnSpecAt` -/

/-- Compositional CPS Hoare judgment for pure sequential x86-64 execution on thread `tid`:
    polymorphic over `stop`, `always` (satisfying `AlwaysPureStepPreserved`), `cpuPre`, mask `E`,
    and arbitrary Iris frame `R` (including invariants and other threads' resources). -/
@[expose] def SeqReaches {Extra : ExtraGF} (prog : X86.Program) (tid : Tid)
    (pc : BitVec 64) (P : X86MtIPropFor Extra) (Q : BitVec 64 → X86MtIPropFor Extra) : Prop :=
  ∀ (stop always : MtState → List X86.Effect → Prop) (cpuPre : CpuProfile → Prop)
    (E : CoPset) (R : X86MtIPropFor Extra),
    AlwaysPureStepPreserved prog tid always →
    (∀ pc', iprop(Q pc' ∗ R) ⊢ wpStop prog stop tid E pc' always cpuPre) →
    iprop(P ∗ R) ⊢ wpStop prog stop tid E pc always cpuPre

namespace SeqReaches

theorem refl {Extra : ExtraGF} {prog : X86.Program} {tid : Tid} {pc : BitVec 64}
    {P : X86MtIPropFor Extra} :
    SeqReaches prog tid pc P (fun pc' => iprop(⌜pc' = pc⌝ ∗ P)) := by
  intro _ _ _ _ _ _ hcont
  have hc := hcont pc; dsimp only at hc
  exact (sep_pure_intro_l (φ := pc = pc) rfl .rfl).trans ((entails_of_eq (by ac_rfl)).trans hc)

theorem trans {Extra : ExtraGF} {prog : X86.Program} {tid : Tid} {pc : BitVec 64}
    {P : X86MtIPropFor Extra} {Q1 Q2 : BitVec 64 → X86MtIPropFor Extra}
    (h1 : SeqReaches prog tid pc P Q1)
    (h2 : ∀ pc', SeqReaches prog tid pc' (Q1 pc') Q2) :
    SeqReaches prog tid pc P Q2 :=
  fun stop always cpuPre E R halw hcont =>
    h1 stop always cpuPre E R halw fun pc' => h2 pc' stop always cpuPre E R halw hcont

theorem conseq {Extra : ExtraGF} {prog : X86.Program} {tid : Tid} {pc : BitVec 64}
    {P1 P2 : X86MtIPropFor Extra} {Q1 Q2 : BitVec 64 → X86MtIPropFor Extra}
    (hpre : P2 ⊢ P1) (hpost : ∀ pc', Q1 pc' ⊢ Q2 pc')
    (h : SeqReaches prog tid pc P1 Q1) :
    SeqReaches prog tid pc P2 Q2 :=
  fun stop always cpuPre E R halw hcont =>
    (Iris.BI.sep_mono hpre .rfl).trans
      (h stop always cpuPre E R halw fun pc' =>
        (Iris.BI.sep_mono (hpost pc') .rfl).trans (hcont pc'))

theorem frame {Extra : ExtraGF} {prog : X86.Program} {tid : Tid} {pc : BitVec 64}
    {P : X86MtIPropFor Extra} {Q : BitVec 64 → X86MtIPropFor Extra} (F : X86MtIPropFor Extra)
    (h : SeqReaches prog tid pc P Q) :
    SeqReaches prog tid pc iprop(P ∗ F) (fun pc' => iprop(Q pc' ∗ F)) :=
  fun stop always cpuPre E R halw hcont =>
    (entails_of_eq (by ac_rfl) : iprop((P ∗ F) ∗ R) ⊢ iprop(P ∗ (F ∗ R))).trans
      (h stop always cpuPre E iprop(F ∗ R) halw fun pc' =>
        (entails_of_eq (by ac_rfl) : iprop(Q pc' ∗ (F ∗ R)) ⊢ iprop((Q pc' ∗ F) ∗ R)).trans
          (hcont pc'))

theorem frame_left {Extra : ExtraGF} {prog : X86.Program} {tid : Tid} {pc : BitVec 64}
    {P : X86MtIPropFor Extra} {Q : BitVec 64 → X86MtIPropFor Extra} (F : X86MtIPropFor Extra)
    (h : SeqReaches prog tid pc P Q) :
    SeqReaches prog tid pc iprop(F ∗ P) (fun pc' => iprop(F ∗ Q pc')) :=
  conseq (entails_of_eq (by ac_rfl)) (fun _ => entails_of_eq (by ac_rfl)) (frame F h)

theorem pure_left {Extra : ExtraGF} {prog : X86.Program} {tid : Tid} {pc : BitVec 64}
    {φ : Prop} {P : X86MtIPropFor Extra} {Q : BitVec 64 → X86MtIPropFor Extra}
    (h : φ → SeqReaches prog tid pc P Q) :
    SeqReaches prog tid pc iprop(⌜φ⌝ ∗ P) Q :=
  fun stop always cpuPre E R halw hcont =>
    (entails_of_eq (by ac_rfl) : iprop((⌜φ⌝ ∗ P) ∗ R) ⊢ iprop(⌜φ⌝ ∗ (P ∗ R))).trans
      (sep_pure_elim_l fun hφ => h hφ stop always cpuPre E R halw hcont)

theorem exists_left {Extra : ExtraGF} {α : Sort _} {prog : X86.Program} {tid : Tid} {pc : BitVec 64}
    {P : α → X86MtIPropFor Extra} {Q : BitVec 64 → X86MtIPropFor Extra}
    (h : ∀ x, SeqReaches prog tid pc (P x) Q) :
    SeqReaches prog tid pc iprop(∃ x, P x) Q :=
  fun stop always cpuPre E R halw hcont =>
    sep_exists_elim_l fun x => h x stop always cpuPre E R halw hcont

theorem bupd_left {Extra : ExtraGF} {prog : X86.Program} {tid : Tid} {pc : BitVec 64}
    {P : X86MtIPropFor Extra} {Q : BitVec 64 → X86MtIPropFor Extra}
    (h : SeqReaches prog tid pc P Q) :
    SeqReaches prog tid pc iprop(|==> P) Q :=
  fun stop always cpuPre E R halw hcont =>
    Iris.BIUpdate.frame_right.trans ((Iris.BIUpdate.mono (h stop always cpuPre E R halw hcont)).trans bupd_wpStop)

theorem to_wpStop {Extra : ExtraGF} {prog : X86.Program}
    {stop always : MtState → List X86.Effect → Prop} {cpuPre : CpuProfile → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64}
    {P : X86MtIPropFor Extra} {Q : BitVec 64 → X86MtIPropFor Extra}
    (halw : AlwaysPureStepPreserved prog tid always)
    (h : SeqReaches prog tid pc P Q)
    (hcont : ∀ pc', Q pc' ⊢ wpStop prog stop tid E pc' always cpuPre) :
    P ⊢ wpStop prog stop tid E pc always cpuPre :=
  Iris.BI.sep_emp.mpr.trans (h stop always cpuPre E iprop(emp) halw fun pc' =>
    Iris.BI.sep_emp.mp.trans (hcont pc'))

theorem to_wpStop_frame {Extra : ExtraGF} {prog : X86.Program}
    {stop always : MtState → List X86.Effect → Prop} {cpuPre : CpuProfile → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64}
    {P R : X86MtIPropFor Extra} {Q : BitVec 64 → X86MtIPropFor Extra}
    (halw : AlwaysPureStepPreserved prog tid always)
    (h : SeqReaches prog tid pc P Q)
    (hcont : ∀ pc', iprop(Q pc' ∗ R) ⊢ wpStop prog stop tid E pc' always cpuPre) :
    iprop(P ∗ R) ⊢ wpStop prog stop tid E pc always cpuPre :=
  h stop always cpuPre E R halw hcont

theorem step_pure_det {Extra : ExtraGF} {prog : X86.Program} {tid : Tid}
    {pc nextPc : BitVec 64} {bs : List (BitVec 8)} {inst : Instr} {rb rb' : X86Regs}
    (hcode : prog.code = []) (hext : prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (hnsvc : inst ≠ .syscall) (hdet : inst.isNondetHw = false)
    (heval : ∀ s : X86.State,
      s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
      s.vecHi = VecHiFile.empty → s.kmasks = KMaskRegFile.empty →
      let res := execInstPure inst bs.length s
      res.state.status = .Running ∧ res.state.rip = nextPc ∧
      X86Regs.ofState res.state = rb' ∧ res.undefGpr = 0#16 ∧
      res.undefFlags = RFlagsMask.none ∧ res.state.mem = s.mem ∧
      res.state.vecHi = VecHiFile.empty ∧ res.state.kmasks = KMaskRegFile.empty ∧
      res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧
      res.state.os = s.os ∧ res.state.cpu = s.cpu)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl) :
    SeqReaches (Extra := Extra) prog tid pc
      iprop(codeBytes pc bs ∗ regsOwnAt tid rb)
      (fun pc' => iprop(⌜pc' = nextPc⌝ ∗ codeBytes pc bs ∗ regsOwnAt tid rb')) := by
  intro stop always cpuPre E R halw hcont
  have hc := hcont nextPc; dsimp only at hc
  refine (entails_of_eq (by ac_rfl)).trans
    (wpStop_step_pure_det (F := R) hcode hext hpos hle15 hdec hnsvc hdet halw
      (fun s h1 h2 h3 h4 h5 _ => heval s h1 h2 h3 h4 h5)
      (Iris.BI.sep_elim_right.trans
        ((sep_pure_intro_l (φ := nextPc = nextPc) rfl .rfl).trans ((entails_of_eq (by ac_rfl)).trans hc)))
      hnoHi32)

theorem step_mem_read_det {Extra : ExtraGF} {prog : X86.Program} {tid : Tid}
    {pc nextPc addr : BitVec 64} {bs memBs : List (BitVec 8)} {dq : DFrac}
    {inst : Instr} {rb rb' : X86Regs}
    (hcode : prog.code = []) (hext : prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (hnsvc : inst ≠ .syscall) (hdet : inst.isNondetHw = false)
    (heval : ∀ s : X86.State,
      s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
      s.vecHi = VecHiFile.empty → s.kmasks = KMaskRegFile.empty →
      s.mem.canRead addr memBs.length = true →
      s.mem.readBytes addr memBs.length = memBs →
      let res := execInstPure inst bs.length s
      res.state.status = .Running ∧ res.state.rip = nextPc ∧
      X86Regs.ofState res.state = rb' ∧ res.undefGpr = 0#16 ∧
      res.undefFlags = RFlagsMask.none ∧ res.state.mem = s.mem ∧
      res.state.vecHi = VecHiFile.empty ∧ res.state.kmasks = KMaskRegFile.empty ∧
      res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧
      res.state.os = s.os ∧ res.state.cpu = s.cpu)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl) :
    SeqReaches (Extra := Extra) prog tid pc
      iprop(codeBytes pc bs ∗ regsOwnAt tid rb ∗ ptsToBytes addr dq memBs)
      (fun pc' => iprop(⌜pc' = nextPc⌝ ∗ codeBytes pc bs ∗ regsOwnAt tid rb' ∗
                        ptsToBytes addr dq memBs)) := by
  intro stop always cpuPre E R halw hcont
  have hc := hcont nextPc; dsimp only at hc
  refine (entails_of_eq (by ac_rfl)).trans
    (wpStop_step_mem_read (F := R) hcode hext hpos hle15 hdec hnsvc hdet halw
      (fun s h1 h2 h3 h4 h5 _ hcr hrb => heval s h1 h2 h3 h4 h5 hcr hrb)
      (fun rb1 hrg hrf hxm hmx hvh => by
        rw [regs_eq_of_agree_zero hrg hrf hxm hmx hvh]
        exact Iris.BI.sep_elim_right.trans
          ((sep_pure_intro_l (φ := nextPc = nextPc) rfl .rfl).trans ((entails_of_eq (by ac_rfl)).trans hc)))
      hnoHi32)

theorem step_mem_write_ptsTo_det {Extra : ExtraGF} {prog : X86.Program} {tid : Tid}
    {pc nextPc addr : BitVec 64} {bs bsOld bsNew : List (BitVec 8)}
    {inst : Instr} {rb rb' : X86Regs}
    (hcode : prog.code = []) (hext : prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (hnsvc : inst ≠ .syscall) (hdet : inst.isNondetHw = false)
    (hlenEq : bsOld.length = bsNew.length)
    (heval : ∀ s : X86.State,
      s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
      s.vecHi = VecHiFile.empty → s.kmasks = KMaskRegFile.empty →
      s.mem.canRead addr bsOld.length = true →
      s.mem.canWrite addr bsOld.length = true →
      s.mem.readBytes addr bsOld.length = bsOld →
      let res := execInstPure inst bs.length s
      res.state.status = .Running ∧ res.state.rip = nextPc ∧
      X86Regs.ofState res.state = rb' ∧ res.undefGpr = 0#16 ∧
      res.undefFlags = RFlagsMask.none ∧ res.state.mem = s.mem.writeBytes addr bsNew ∧
      res.state.vecHi = VecHiFile.empty ∧ res.state.kmasks = KMaskRegFile.empty ∧
      res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧
      res.state.os = s.os ∧ res.state.cpu = s.cpu)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl) :
    SeqReaches (Extra := Extra) prog tid pc
      iprop(codeBytes pc bs ∗ regsOwnAt tid rb ∗ ptsToBytes addr (.own 1) bsOld)
      (fun pc' => iprop(⌜pc' = nextPc⌝ ∗ codeBytes pc bs ∗ regsOwnAt tid rb' ∗
                        ptsToBytes addr (.own 1) bsNew)) := by
  intro stop always cpuPre E R halw hcont
  have hc := hcont nextPc; dsimp only at hc
  refine (entails_of_eq (by ac_rfl)).trans
    (wpStop_step_mem_write_ptsTo (F := R) hcode hext hpos hle15 hdec hnsvc hdet hlenEq halw
      (fun s h1 h2 h3 h4 h5 _ hcr hcw hrb => heval s h1 h2 h3 h4 h5 hcr hcw hrb)
      (fun rb1 hrg hrf hxm hmx hvh => by
        rw [regs_eq_of_agree_zero hrg hrf hxm hmx hvh]
        exact Iris.BI.sep_elim_right.trans
          ((sep_pure_intro_l (φ := nextPc = nextPc) rfl .rfl).trans ((entails_of_eq (by ac_rfl)).trans hc)))
      hnoHi32)

theorem step_call_rel_uninit {Extra : ExtraGF} {prog : X86.Program} {tid : Tid}
    {pc disp : BitVec 64} {bs : List (BitVec 8)} {rb : X86Regs}
    (hcode : prog.code = []) (hext : prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.callRel disp, bs.length)) :
    let nextRip := pc + BitVec.ofNat 64 bs.length
    let newRsp := rb.readReg64 .rsp - 8#64
    SeqReaches (Extra := Extra) prog tid pc
      iprop(codeBytes pc bs ∗ regsOwnAt tid rb ∗ ptsToUninit newRsp 8)
      (fun pc' => iprop(⌜pc' = nextRip + disp⌝ ∗ codeBytes pc bs ∗
                        regsOwnAt tid (rb.writeReg64 .rsp newRsp) ∗
                        ptsTo64 newRsp (.own 1) nextRip)) := by
  intro nextRip newRsp stop always cpuPre E R halw hcont
  have hc := hcont (nextRip + disp); dsimp only at hc
  refine (entails_of_eq (by ac_rfl)).trans
    (wpStop_step_call_rel_uninit (F := R) hcode hext hpos hle15 hdec halw
      (Iris.BI.sep_elim_right.trans
        ((sep_pure_intro_l (φ := nextRip + disp = nextRip + disp) rfl .rfl).trans
          ((entails_of_eq (by ac_rfl)).trans hc))))

theorem step_ret {Extra : ExtraGF} {prog : X86.Program} {tid : Tid}
    {pc retAddr : BitVec 64} {dq : DFrac} {rb : X86Regs}
    (hcode : prog.code = []) (hext : prog.externAt? pc = none) :
    let rsp := rb.readReg64 .rsp
    SeqReaches (Extra := Extra) prog tid pc
      iprop(codeBytes pc [0xC3#8] ∗ regsOwnAt tid rb ∗ ptsTo64 rsp dq retAddr)
      (fun pc' => iprop(⌜pc' = retAddr⌝ ∗ codeBytes pc [0xC3#8] ∗
                        regsOwnAt tid (rb.writeReg64 .rsp (rsp + 8#64)) ∗
                        ptsTo64 rsp dq retAddr)) := by
  intro rsp stop always cpuPre E R halw hcont
  have hc := hcont retAddr; dsimp only [rsp] at hc ⊢
  refine (entails_of_eq (by ac_rfl)).trans
    (wpStop_step_ret (F := R) hcode hext halw
      (Iris.BI.sep_elim_right.trans
        ((sep_pure_intro_l (φ := retAddr = retAddr) rfl .rfl).trans
          ((entails_of_eq (by ac_rfl)).trans hc))))

end SeqReaches

/-- System V AMD64 calling-convention contract for a pure sequential subroutine executing
    inside `X86.Concurrent.wpStop` on any thread `tid` and mask `E`. -/
structure SeqFnSpec (Extra : ExtraGF) where
  stackNeed : Nat
  pre       : X86Regs → X86MtIPropFor Extra
  post      : X86Regs → X86Regs → X86MtIPropFor Extra
  regPost   : X86Regs → X86Regs → Prop := fun rb rb' =>
    rb'.readReg64 .rsp = rb.readReg64 .rsp + 8#64 ∧
    rb'.readReg64 .rbx = rb.readReg64 .rbx ∧
    rb'.readReg64 .rbp = rb.readReg64 .rbp ∧
    rb'.readReg64 .r12 = rb.readReg64 .r12 ∧
    rb'.readReg64 .r13 = rb.readReg64 .r13 ∧
    rb'.readReg64 .r14 = rb.readReg64 .r14 ∧
    rb'.readReg64 .r15 = rb.readReg64 .r15 ∧
    rb'.rflags.df = false

/-- Address-indexed machine soundness of `spec : SeqFnSpec Extra` at `entryAddr` under code/data
    context `ctx` for every thread `tid`, entry register bank `rb` (with SysV entry alignment
    `rsp % 16 = 8`, `df = false`), return address `retAddr`, and stack capacity `cap ≥ stackNeed`. -/
@[expose] def SeqFnSpecAt {Extra : ExtraGF} (prog : X86.Program) (entryAddr : BitVec 64)
    (ctx : X86MtIPropFor Extra) (spec : SeqFnSpec Extra) : Prop :=
  ∀ (tid : Tid) (rb : X86Regs) (retAddr : BitVec 64) (cap : Nat),
    X86.rspAlignedEntry (rb.readReg64 .rsp) →
    rb.rflags.df = false →
    spec.stackNeed ≤ cap →
    SeqReaches prog tid entryAddr
      iprop(ctx ∗ regsOwnAt tid rb ∗ ptsTo64 (rb.readReg64 .rsp) (.own 1) retAddr ∗
            ptsToUninit (rb.readReg64 .rsp - BitVec.ofNat 64 cap) cap ∗
            spec.pre rb)
      (fun pc' =>
        iprop(⌜pc' = retAddr⌝ ∗ ∃ rb' : X86Regs,
          ⌜spec.regPost rb rb'⌝ ∗ ctx ∗ regsOwnAt tid rb' ∗
          ptsTo64 (rb.readReg64 .rsp) (.own 1) retAddr ∗
          ptsToUninit (rb.readReg64 .rsp - BitVec.ofNat 64 cap) cap ∗
          spec.post rb rb'))

/-- One-line `CALL rel32` rule invoking a verified `SeqFnSpecAt` from any `wpStop` at arbitrary
    thread `tid`, mask `E`, and Iris frame `F`, using an uninitialized 8-byte return slot at
    `rsp - 8` and `cap` bytes of scratch stack below `rsp - 8`. -/
theorem SeqFnSpecAt.call_rel_uninit {Extra : ExtraGF}
    {prog : X86.Program} {stop always : MtState → List X86.Effect → Prop}
    {cpuPre : CpuProfile → Prop}
    {tid : Tid} {E : CoPset} {pc disp entryAddr : BitVec 64}
    {bs : List (BitVec 8)} {rb : X86Regs} {cap : Nat}
    {ctx F : X86MtIPropFor Extra} {spec : SeqFnSpec Extra}
    (hcode : prog.code = []) (hext : prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.callRel disp, bs.length))
    (htgt : pc + BitVec.ofNat 64 bs.length + disp = entryAddr)
    (hsp16 : (rb.readReg64 .rsp).toNat % 16 = 0)
    (hdf : rb.rflags.df = false)
    (hcap : spec.stackNeed ≤ cap)
    (halw : AlwaysPureStepPreserved prog tid always)
    (hfn : SeqFnSpecAt prog entryAddr ctx spec)
    (hcont :
      let nextRip := pc + BitVec.ofNat 64 bs.length
      let newRsp := rb.readReg64 .rsp - 8#64
      let rbCall := rb.writeReg64 .rsp newRsp
      ∀ rb' : X86Regs,
        spec.regPost rbCall rb' →
        iprop(codeBytes (Extra := Extra) pc bs ∗ ctx ∗ regsOwnAt tid rb' ∗
              ptsTo64 newRsp (.own 1) nextRip ∗
              ptsToUninit (newRsp - BitVec.ofNat 64 cap) cap ∗
              spec.post rbCall rb' ∗ F) ⊢
          wpStop prog stop tid E nextRip always cpuPre) :
    let newRsp := rb.readReg64 .rsp - 8#64
    let rbCall := rb.writeReg64 .rsp newRsp
    iprop(codeBytes (Extra := Extra) pc bs ∗ ctx ∗ regsOwnAt tid rb ∗
          ptsToUninit newRsp 8 ∗
          ptsToUninit (newRsp - BitVec.ofNat 64 cap) cap ∗
          spec.pre rbCall ∗ F) ⊢
      wpStop prog stop tid E pc always cpuPre := by
  intro newRsp rbCall
  let nextRip := pc + BitVec.ofNat 64 bs.length
  have hspEntry : X86.rspAlignedEntry (rbCall.readReg64 .rsp) := by
    show (rb.readReg64 .rsp - 8#64).toNat % 16 = 8
    have h8 : (8#64 : BitVec 64).toNat = 8 := rfl
    have hlt := (rb.readReg64 .rsp).isLt
    rw [BitVec.toNat_sub, h8]
    omega
  have hdfCall : rbCall.rflags.df = false := hdf
  have hre0 :
      iprop(codeBytes (Extra := Extra) pc bs ∗ ctx ∗ regsOwnAt tid rb ∗
            ptsToUninit newRsp 8 ∗ ptsToUninit (newRsp - BitVec.ofNat 64 cap) cap ∗
            spec.pre rbCall ∗ F) ⊢
        iprop(codeBytes pc bs ∗ regsOwnAt tid rb ∗ ptsToUninit newRsp 8 ∗
              (ctx ∗ ptsToUninit (newRsp - BitVec.ofNat 64 cap) cap ∗ spec.pre rbCall ∗ F)) :=
    entails_of_eq (by ac_rfl)
  refine hre0.trans (wpStop_step_call_rel_uninit hcode hext hpos hle15 hdec halw ?_)
  dsimp only
  rw [htgt]
  have hreach := hfn tid rbCall nextRip cap hspEntry hdfCall hcap
  have hre1 :
      iprop((£ 1 : X86MtIPropFor Extra) ∗ codeBytes pc bs ∗ regsOwnAt tid rbCall ∗
            ptsTo64 newRsp (.own 1) nextRip ∗
            (ctx ∗ ptsToUninit (newRsp - BitVec.ofNat 64 cap) cap ∗ spec.pre rbCall ∗ F)) ⊢
        iprop((ctx ∗ regsOwnAt tid rbCall ∗ ptsTo64 (rbCall.readReg64 .rsp) (.own 1) nextRip ∗
               ptsToUninit (rbCall.readReg64 .rsp - BitVec.ofNat 64 cap) cap ∗ spec.pre rbCall) ∗
              (codeBytes pc bs ∗ F)) := by
    refine Iris.BI.sep_elim_right.trans ?_
    exact entails_of_eq (by ac_rfl)
  refine hre1.trans (hreach.to_wpStop_frame halw fun pc' => ?_)
  refine (entails_of_eq (by ac_rfl) : _ ⊢ iprop(⌜pc' = nextRip⌝ ∗
      ((∃ rb', ⌜spec.regPost rbCall rb'⌝ ∗ ctx ∗ regsOwnAt tid rb' ∗
         ptsTo64 (rbCall.readReg64 .rsp) (.own 1) nextRip ∗
         ptsToUninit (rbCall.readReg64 .rsp - BitVec.ofNat 64 cap) cap ∗
         spec.post rbCall rb') ∗ (codeBytes pc bs ∗ F)))).trans ?_
  refine sep_pure_elim_l fun hpc' => ?_
  subst hpc'
  refine sep_exists_elim_l fun rb' => ?_
  refine (entails_of_eq (by ac_rfl) : _ ⊢ iprop(⌜spec.regPost rbCall rb'⌝ ∗
      (codeBytes pc bs ∗ ctx ∗ regsOwnAt tid rb' ∗ ptsTo64 newRsp (.own 1) nextRip ∗
       ptsToUninit (newRsp - BitVec.ofNat 64 cap) cap ∗ spec.post rbCall rb' ∗ F))).trans ?_
  exact sep_pure_elim_l fun hrp => hcont rb' hrp

/-- One-line `CALL rel32` rule invoking a verified `SeqFnSpecAt` when the 8-byte return slot at
    `rsp - 8` is currently initialized (`ptsToBytes (rsp - 8) (.own 1) oldRet`). -/
theorem SeqFnSpecAt.call_rel {Extra : ExtraGF}
    {prog : X86.Program} {stop always : MtState → List X86.Effect → Prop}
    {cpuPre : CpuProfile → Prop}
    {tid : Tid} {E : CoPset} {pc disp entryAddr : BitVec 64}
    {bs oldRet : List (BitVec 8)} {rb : X86Regs} {cap : Nat}
    {ctx F : X86MtIPropFor Extra} {spec : SeqFnSpec Extra}
    (hcode : prog.code = []) (hext : prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.callRel disp, bs.length))
    (holdLen : oldRet.length = 8)
    (htgt : pc + BitVec.ofNat 64 bs.length + disp = entryAddr)
    (hsp16 : (rb.readReg64 .rsp).toNat % 16 = 0)
    (hdf : rb.rflags.df = false)
    (hcap : spec.stackNeed ≤ cap)
    (halw : AlwaysPureStepPreserved prog tid always)
    (hfn : SeqFnSpecAt prog entryAddr ctx spec)
    (hcont :
      let nextRip := pc + BitVec.ofNat 64 bs.length
      let newRsp := rb.readReg64 .rsp - 8#64
      let rbCall := rb.writeReg64 .rsp newRsp
      ∀ rb' : X86Regs,
        spec.regPost rbCall rb' →
        iprop(codeBytes (Extra := Extra) pc bs ∗ ctx ∗ regsOwnAt tid rb' ∗
              ptsTo64 newRsp (.own 1) nextRip ∗
              ptsToUninit (newRsp - BitVec.ofNat 64 cap) cap ∗
              spec.post rbCall rb' ∗ F) ⊢
          wpStop prog stop tid E nextRip always cpuPre) :
    let newRsp := rb.readReg64 .rsp - 8#64
    let rbCall := rb.writeReg64 .rsp newRsp
    iprop(codeBytes (Extra := Extra) pc bs ∗ ctx ∗ regsOwnAt tid rb ∗
          ptsToBytes newRsp (.own 1) oldRet ∗
          ptsToUninit (newRsp - BitVec.ofNat 64 cap) cap ∗
          spec.pre rbCall ∗ F) ⊢
      wpStop prog stop tid E pc always cpuPre := by
  intro newRsp rbCall
  have hu := ptsToBytes_to_ptsToUninit (Extra := Extra) newRsp oldRet
  rw [holdLen] at hu
  have hb :
      iprop(codeBytes (Extra := Extra) pc bs ∗ ctx ∗ regsOwnAt tid rb ∗
            ptsToBytes newRsp (.own 1) oldRet ∗
            ptsToUninit (newRsp - BitVec.ofNat 64 cap) cap ∗
            spec.pre rbCall ∗ F) ⊢
        |==> iprop(codeBytes pc bs ∗ ctx ∗ regsOwnAt tid rb ∗
                   ptsToUninit newRsp 8 ∗
                   ptsToUninit (newRsp - BitVec.ofNat 64 cap) cap ∗
                   spec.pre rbCall ∗ F) := by
    have hre1 :
        iprop(codeBytes (Extra := Extra) pc bs ∗ ctx ∗ regsOwnAt tid rb ∗
              ptsToBytes newRsp (.own 1) oldRet ∗
              ptsToUninit (newRsp - BitVec.ofNat 64 cap) cap ∗
              spec.pre rbCall ∗ F) ⊢
          iprop(ptsToBytes newRsp (.own 1) oldRet ∗
                (codeBytes pc bs ∗ ctx ∗ regsOwnAt tid rb ∗
                 ptsToUninit (newRsp - BitVec.ofNat 64 cap) cap ∗ spec.pre rbCall ∗ F)) :=
      entails_of_eq (by ac_rfl)
    exact hre1.trans ((Iris.BI.sep_mono hu .rfl).trans
      (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono (entails_of_eq (by ac_rfl)))))
  exact (hb.trans (Iris.BIUpdate.mono
    (hfn.call_rel_uninit hcode hext hpos hle15 hdec htgt hsp16 hdf hcap halw hcont))).trans bupd_wpStop

/-! ## 3. Operational Local-Frame Lifting (`MtRwFrame`, `MtRoFrame`, `PureSeqRun`, `ReachesEff`) -/

/-- Exclusive mutable thread-local memory frame (`rwDom`) owned by one thread across a pure
    sequential call (`empty`, `ptsToBytes addr (.own 1) bs`, `ptsToUninit addr n`, and disjoint
    `sep`). Tracks both the concurrent fragment update and the memory agreement invariant needed
    to couple a single-threaded reference state with the live multi-threaded heap. -/
structure MtRwFrame where
  rwDom         : BitVec 64 → Bool
  preFrag       : LinuxMemFrag
  postFrag      : X86.Memory → LinuxMemFrag
  matchMem      : X86.Memory → X86.Memory → Prop
  code_pre      : ∀ a, preFrag.codeMem a = none
  code_post     : ∀ m a, (postFrag m).codeMem a = none
  os_pre        : preFrag.os = {}
  os_post       : ∀ m, (postFrag m).os = {}
  data_pre_out  : ∀ a, rwDom a = false → preFrag.dataMem a = none
  data_post_out : ∀ m a, rwDom a = false → (postFrag m).dataMem a = none
  excl_pre      : ∀ m os frame,
    AtomSep.LinuxMemRel x86VaSlotConfig m os (preFrag • frame) →
    ∀ a, rwDom a = true → frame.dataMem a = none ∧ m.perm a = some Perm.rw ∧ m.isLazyFree a = false
  excl_post     : ∀ m0 m os frame,
    AtomSep.LinuxMemRel x86VaSlotConfig m os (postFrag m0 • frame) →
    ∀ a, rwDom a = true → frame.dataMem a = none ∧ m.perm a = some Perm.rw ∧ m.isLazyFree a = false
  post_cell_ok  : ∀ m a c, rwDom a = true →
    m.perm a = some Perm.rw → m.isLazyFree a = false →
    (postFrag m).dataMem a = some c →
    AtomSep.DataCellRel m a c
  match_of_post : ∀ m0 m os frame,
    AtomSep.LinuxMemRel x86VaSlotConfig m os (postFrag m0 • frame) →
    matchMem m0 m
  post_congr    : ∀ {m1 m2 : X86.Memory},
    (∀ a, rwDom a = true → m1.read8 a = m2.read8 a) → postFrag m1 = postFrag m2

namespace MtRwFrame

/-- Pre-state Iris assertion of `rw : MtRwFrame`. -/
@[expose] def preProp {Extra : ExtraGF} (rw : MtRwFrame) : X86MtIPropFor Extra :=
  ownMtFrag (fragOfLinux rw.preFrag)

/-- Post-state Iris assertion of `rw : MtRwFrame` reflecting final memory `m`. -/
@[expose] def postProp {Extra : ExtraGF} (rw : MtRwFrame) (m : X86.Memory) : X86MtIPropFor Extra :=
  ownMtFrag (fragOfLinux (rw.postFrag m))

/-- Empty mutable frame (`emp`). -/
@[expose] def empty : MtRwFrame where
  rwDom         := fun _ => false
  preFrag       := {}
  postFrag      := fun _ => {}
  matchMem      := fun _ _ => True
  code_pre      := fun _ => rfl
  code_post     := fun _ _ => rfl
  os_pre        := rfl
  os_post       := fun _ => rfl
  data_pre_out  := fun _ _ => rfl
  data_post_out := fun _ _ _ => rfl
  excl_pre      := fun _ _ _ _ _ h => by cases h
  excl_post     := fun _ _ _ _ _ _ h => by cases h
  post_cell_ok  := fun _ _ _ h _ _ _ => by cases h
  match_of_post := fun _ _ _ _ _ => trivial
  post_congr    := fun _ => rfl

@[simp] theorem preProp_empty {Extra : ExtraGF} :
    empty.preProp (Extra := Extra) = iprop(emp) := by
  unfold preProp empty
  change ownMtFrag (Extra := Extra) {} = iprop(emp)
  exact ownMtFrag_unit

@[simp] theorem postProp_empty {Extra : ExtraGF} (m : X86.Memory) :
    empty.postProp (Extra := Extra) m = iprop(emp) := by
  unfold postProp empty
  change ownMtFrag (Extra := Extra) {} = iprop(emp)
  exact ownMtFrag_unit

/-- Mutable initialized byte slice `ptsToBytes addr (.own 1) bs`. -/
def ptsToBytes (addr : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length ≤ 2 ^ 64) : MtRwFrame where
  rwDom         := addrRangeDom addr bs.length
  preFrag       := LinuxMemFrag.fragPtsTo addr (.own 1) bs
  postFrag      := fun m => LinuxMemFrag.fragPtsTo addr (.own 1) (m.readBytes addr bs.length)
  matchMem      := fun m0 m =>
    ∀ a, addrRangeDom addr bs.length a = true →
      m.perm a = some Perm.rw ∧ m.isLazyFree a = false ∧ m.read8 a = m0.read8 a
  code_pre      := fun _ => rfl
  code_post     := fun _ _ => rfl
  os_pre        := rfl
  os_post       := fun _ => rfl
  data_pre_out  := fun a ha => by
    have hlt : ¬ ((a - addr).toNat < bs.length) := by
      simpa [addrRangeDom, ElfInitWorldCore.addrRangeDomCore] using ha
    simp only [LinuxMemFrag.fragPtsTo, hlen, ↓reduceIte, hlt, ↓reduceDIte]
  data_post_out := fun m a ha => by
    have hlt : ¬ ((a - addr).toNat < bs.length) := by
      simpa [addrRangeDom, ElfInitWorldCore.addrRangeDomCore] using ha
    have hlen' : (m.readBytes addr bs.length).length = bs.length := readBytes_length_local ..
    simp only [LinuxMemFrag.fragPtsTo, hlen', hlen, ↓reduceIte, hlt, ↓reduceDIte]
  excl_pre      := fun m os frame hrel a ha => by
    have hlt : (a - addr).toNat < bs.length := by
      simpa [addrRangeDom, ElfInitWorldCore.addrRangeDomCore] using ha
    have hc : (LinuxMemFrag.fragPtsTo addr (.own 1) bs).dataMem a =
        some (.inr (.own 1, Iris.toAgree ⟨bs[(a - addr).toNat]'hlt⟩)) := by
      simp only [LinuxMemFrag.fragPtsTo, hlen, ↓reduceIte, hlt, ↓reduceDIte]
    have hfr_none : frame.dataMem a = none := by
      cases hfa : frame.dataMem a with
      | none => rfl
      | some cf =>
        have hcell := hrel.1 a _ (by
          change (LinuxMemFrag.fragPtsTo addr (.own 1) bs).dataMem a • frame.dataMem a = _
          rw [hc, hfa]; rfl)
        cases cf with
        | inl _ => cases hcell
        | invalid => cases hcell
        | inr p =>
          rcases p with ⟨dqf, _⟩
          obtain ⟨hdq, _⟩ := hcell
          cases dqf with
          | own qf =>
            have hle : (1 : Iris.Qp).val + qf.val ≤ 1 := hdq
            have hpos := qf.property
            have h1 : (1 : Iris.Qp).val = 1 := rfl
            grind
          | discard =>
            have hlt1 : (1 : Iris.Qp).val < 1 := hdq
            have h1 : (1 : Iris.Qp).val = 1 := rfl
            grind
          | ownDiscard qf =>
            have hlt1 : (1 : Iris.Qp).val + qf.val < 1 := hdq
            have hpos := qf.property
            have h1 : (1 : Iris.Qp).val = 1 := rfl
            grind
    have hcell := hrel.1 a (.inr (.own 1, Iris.toAgree ⟨bs[(a - addr).toNat]'hlt⟩)) (by
      change (LinuxMemFrag.fragPtsTo addr (.own 1) bs).dataMem a • frame.dataMem a = _
      rw [hc, hfr_none, opt_op_none])
    obtain ⟨_, _, _, hnlf, _, hperm⟩ := hcell
    exact ⟨hfr_none, hperm, hnlf⟩
  excl_post     := fun m0 m os frame hrel a ha => by
    have hlt : (a - addr).toNat < bs.length := by
      simpa [addrRangeDom, ElfInitWorldCore.addrRangeDomCore] using ha
    have hlen' : (m0.readBytes addr bs.length).length = bs.length := readBytes_length_local ..
    have hlt' : (a - addr).toNat < (m0.readBytes addr bs.length).length := hlen'.symm ▸ hlt
    have hlen64' : (m0.readBytes addr bs.length).length ≤ 2 ^ 64 := hlen'.symm ▸ hlen
    have hc : (LinuxMemFrag.fragPtsTo addr (.own 1) (m0.readBytes addr bs.length)).dataMem a =
        some (.inr (.own 1, Iris.toAgree ⟨(m0.readBytes addr bs.length)[(a - addr).toNat]'hlt'⟩)) := by
      simp only [LinuxMemFrag.fragPtsTo, hlen64', ↓reduceIte, hlt', ↓reduceDIte]
    have hfr_none : frame.dataMem a = none := by
      cases hfa : frame.dataMem a with
      | none => rfl
      | some cf =>
        have hcell := hrel.1 a _ (by
          change (LinuxMemFrag.fragPtsTo addr (.own 1) (m0.readBytes addr bs.length)).dataMem a •
            frame.dataMem a = _
          rw [hc, hfa]; rfl)
        cases cf with
        | inl _ => cases hcell
        | invalid => cases hcell
        | inr p =>
          rcases p with ⟨dqf, _⟩
          obtain ⟨hdq, _⟩ := hcell
          cases dqf with
          | own qf =>
            have hle : (1 : Iris.Qp).val + qf.val ≤ 1 := hdq
            have hpos := qf.property
            have h1 : (1 : Iris.Qp).val = 1 := rfl
            grind
          | discard =>
            have hlt1 : (1 : Iris.Qp).val < 1 := hdq
            have h1 : (1 : Iris.Qp).val = 1 := rfl
            grind
          | ownDiscard qf =>
            have hlt1 : (1 : Iris.Qp).val + qf.val < 1 := hdq
            have hpos := qf.property
            have h1 : (1 : Iris.Qp).val = 1 := rfl
            grind
    have hcell := hrel.1 a _ (by
      change (LinuxMemFrag.fragPtsTo addr (.own 1) (m0.readBytes addr bs.length)).dataMem a •
        frame.dataMem a = _
      rw [hc, hfr_none, opt_op_none])
    obtain ⟨_, _, _, hnlf, _, hperm⟩ := hcell
    exact ⟨hfr_none, hperm, hnlf⟩
  post_cell_ok  := fun m a c ha hperm hnlf hc => by
    have hlt : (a - addr).toNat < bs.length := by
      simpa [addrRangeDom, ElfInitWorldCore.addrRangeDomCore] using ha
    have hlen' : (m.readBytes addr bs.length).length = bs.length := readBytes_length_local ..
    have hlt' : (a - addr).toNat < (m.readBytes addr bs.length).length := hlen'.symm ▸ hlt
    have hlen64' : (m.readBytes addr bs.length).length ≤ 2 ^ 64 := hlen'.symm ▸ hlen
    simp only [LinuxMemFrag.fragPtsTo, hlen64', ↓reduceIte, hlt', ↓reduceDIte] at hc
    injection hc with hc_eq; subst hc_eq
    refine ⟨show (1 : Iris.Qp).val ≤ 1 by decide, m.read8 a, ?_, hnlf, rfl, hperm⟩
    rw [readBytes_getElem_local]
    have hadd : addr + BitVec.ofNat 64 (a - addr).toNat = a := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega
    rw [hadd]
  match_of_post := fun m0 m os frame hrel a ha => by
    have hlt : (a - addr).toNat < bs.length := by
      simpa [addrRangeDom, ElfInitWorldCore.addrRangeDomCore] using ha
    have hrelL := AtomSep.linuxMemRel_mono_left hrel
    have hlen' : (m0.readBytes addr bs.length).length = bs.length := readBytes_length_local ..
    have hlt' : (a - addr).toNat < (m0.readBytes addr bs.length).length := hlen'.symm ▸ hlt
    have hlen64' : (m0.readBytes addr bs.length).length ≤ 2 ^ 64 := hlen'.symm ▸ hlen
    have hcell := hrelL.1 a (.inr (.own 1, Iris.toAgree ⟨(m0.readBytes addr bs.length)[(a - addr).toNat]'hlt'⟩))
      (by simp only [LinuxMemFrag.fragPtsTo, hlen64', ↓reduceIte, hlt', ↓reduceDIte])
    obtain ⟨_, b, hag, hnlf, hr8, hperm⟩ := hcell
    have hbeq : b = m0.read8 a := by
      have h : (AtomSep.DiscreteVal.mk ((m0.readBytes addr bs.length)[(a - addr).toNat]'hlt')) =
          AtomSep.DiscreteVal.mk b := Iris.Agree.toAgree_inj hag
      have hv := (congrArg AtomSep.DiscreteVal.val h).symm
      rw [readBytes_getElem_local] at hv
      have hadd : addr + BitVec.ofNat 64 (a - addr).toNat = a := by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega
      rw [hadd] at hv; exact hv
    exact ⟨hperm, hnlf, hr8.trans hbeq⟩
  post_congr    := fun {m1 m2} hag => by
    have hrb : m1.readBytes addr bs.length = m2.readBytes addr bs.length := by
      apply List.ext_getElem (by simp [readBytes_length_local]) fun i hi _ => by
        rw [readBytes_getElem_local, readBytes_getElem_local]
        have hi' : i < bs.length := by simpa [readBytes_length_local] using hi
        apply hag (addr + BitVec.ofNat 64 i)
        unfold addrRangeDom ElfInitWorldCore.addrRangeDomCore
        have hsub : ((addr + BitVec.ofNat 64 i) - addr).toNat = i := by
          rw [show (addr + BitVec.ofNat 64 i) - addr = BitVec.ofNat 64 i by bv_omega,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        rw [hsub]; exact decide_eq_true hi'
    rw [hrb]

@[simp] theorem preProp_ptsToBytes {Extra : ExtraGF} (addr : BitVec 64)
    (bs : List (BitVec 8)) (hlen : bs.length ≤ 2 ^ 64) :
    (MtRwFrame.ptsToBytes addr bs hlen).preProp (Extra := Extra) =
      X86.Concurrent.ptsToBytes addr (.own 1) bs := by
  unfold preProp MtRwFrame.ptsToBytes; rw [ptsToBytes_eq]

@[simp] theorem postProp_ptsToBytes {Extra : ExtraGF} (addr : BitVec 64)
    (bs : List (BitVec 8)) (hlen : bs.length ≤ 2 ^ 64) (m : X86.Memory) :
    (MtRwFrame.ptsToBytes addr bs hlen).postProp (Extra := Extra) m =
      X86.Concurrent.ptsToBytes addr (.own 1) (m.readBytes addr bs.length) := by
  unfold postProp MtRwFrame.ptsToBytes; rw [ptsToBytes_eq]

/-- Mutable uninitialized scratch region `ptsToUninit addr n` (e.g. caller scratch stack). -/
def ptsToUninit (addr : BitVec 64) (n : Nat) (hlen : n ≤ 2 ^ 64) : MtRwFrame where
  rwDom         := addrRangeDom addr n
  preFrag       := LinuxMemFrag.fragPtsToUninit addr n
  postFrag      := fun _ => LinuxMemFrag.fragPtsToUninit addr n
  matchMem      := fun _ m =>
    ∀ a, addrRangeDom addr n a = true → m.perm a = some Perm.rw ∧ m.isLazyFree a = false
  code_pre      := fun _ => rfl
  code_post     := fun _ _ => rfl
  os_pre        := rfl
  os_post       := fun _ => rfl
  data_pre_out  := fun a ha => by
    have hlt : ¬ ((a - addr).toNat < n) := by
      simpa [addrRangeDom, ElfInitWorldCore.addrRangeDomCore] using ha
    simp only [LinuxMemFrag.fragPtsToUninit, hlen, ↓reduceIte, hlt]
  data_post_out := fun _ a ha => by
    have hlt : ¬ ((a - addr).toNat < n) := by
      simpa [addrRangeDom, ElfInitWorldCore.addrRangeDomCore] using ha
    simp only [LinuxMemFrag.fragPtsToUninit, hlen, ↓reduceIte, hlt]
  excl_pre      := fun m os frame hrel a ha => by
    have hlt : (a - addr).toNat < n := by
      simpa [addrRangeDom, ElfInitWorldCore.addrRangeDomCore] using ha
    have hc : (LinuxMemFrag.fragPtsToUninit addr n).dataMem a =
        some (.inl (.excl ⟨AtomSep.DataExclTag.uninit⟩)) := by
      simp only [LinuxMemFrag.fragPtsToUninit, hlen, ↓reduceIte, hlt]
    have hfr_none : frame.dataMem a = none := by
      cases hfa : frame.dataMem a with
      | none => rfl
      | some cf =>
        have hcell := hrel.1 a _ (by
          change (LinuxMemFrag.fragPtsToUninit addr n).dataMem a • frame.dataMem a = _
          rw [hc, hfa]; rfl)
        cases cf <;> cases hcell
    have hcell := hrel.1 a _ (by
      change (LinuxMemFrag.fragPtsToUninit addr n).dataMem a • frame.dataMem a = _
      rw [hc, hfr_none, opt_op_none])
    exact ⟨hfr_none, hcell.1, hcell.2⟩
  excl_post     := fun _ m os frame hrel a ha => by
    have hlt : (a - addr).toNat < n := by
      simpa [addrRangeDom, ElfInitWorldCore.addrRangeDomCore] using ha
    have hc : (LinuxMemFrag.fragPtsToUninit addr n).dataMem a =
        some (.inl (.excl ⟨AtomSep.DataExclTag.uninit⟩)) := by
      simp only [LinuxMemFrag.fragPtsToUninit, hlen, ↓reduceIte, hlt]
    have hfr_none : frame.dataMem a = none := by
      cases hfa : frame.dataMem a with
      | none => rfl
      | some cf =>
        have hcell := hrel.1 a _ (by
          change (LinuxMemFrag.fragPtsToUninit addr n).dataMem a • frame.dataMem a = _
          rw [hc, hfa]; rfl)
        cases cf <;> cases hcell
    have hcell := hrel.1 a _ (by
      change (LinuxMemFrag.fragPtsToUninit addr n).dataMem a • frame.dataMem a = _
      rw [hc, hfr_none, opt_op_none])
    exact ⟨hfr_none, hcell.1, hcell.2⟩
  post_cell_ok  := fun m a c ha hperm hnlf hc => by
    have hlt : (a - addr).toNat < n := by
      simpa [addrRangeDom, ElfInitWorldCore.addrRangeDomCore] using ha
    simp only [LinuxMemFrag.fragPtsToUninit, hlen, ↓reduceIte, hlt] at hc
    injection hc with hc_eq; subst hc_eq
    exact ⟨hperm, hnlf⟩
  match_of_post := fun _ m os frame hrel a ha => by
    have hlt : (a - addr).toNat < n := by
      simpa [addrRangeDom, ElfInitWorldCore.addrRangeDomCore] using ha
    have hrelL := AtomSep.linuxMemRel_mono_left hrel
    have hcell := hrelL.1 a (.inl (.excl ⟨AtomSep.DataExclTag.uninit⟩))
      (by simp only [LinuxMemFrag.fragPtsToUninit, hlen, ↓reduceIte, hlt])
    exact ⟨hcell.1, hcell.2⟩
  post_congr    := fun _ => rfl

@[simp] theorem preProp_ptsToUninit {Extra : ExtraGF} (addr : BitVec 64)
    (n : Nat) (hlen : n ≤ 2 ^ 64) :
    (MtRwFrame.ptsToUninit addr n hlen).preProp (Extra := Extra) =
      X86.Concurrent.ptsToUninit addr n := by
  unfold preProp MtRwFrame.ptsToUninit; rw [ptsToUninit_eq]

@[simp] theorem postProp_ptsToUninit {Extra : ExtraGF} (addr : BitVec 64)
    (n : Nat) (hlen : n ≤ 2 ^ 64) (m : X86.Memory) :
    (MtRwFrame.ptsToUninit addr n hlen).postProp (Extra := Extra) m =
      X86.Concurrent.ptsToUninit addr n := by
  unfold postProp MtRwFrame.ptsToUninit; rw [ptsToUninit_eq]

/-- Disjoint separating composition of two mutable frames. -/
def sep (rw1 rw2 : MtRwFrame)
    (hdisj : ∀ a, !(rw1.rwDom a && rw2.rwDom a) = true) : MtRwFrame where
  rwDom         := fun a => rw1.rwDom a || rw2.rwDom a
  preFrag       := rw1.preFrag • rw2.preFrag
  postFrag      := fun m => rw1.postFrag m • rw2.postFrag m
  matchMem      := fun m0 m => rw1.matchMem m0 m ∧ rw2.matchMem m0 m
  code_pre      := fun a => by
    change rw1.preFrag.codeMem a • rw2.preFrag.codeMem a = none
    rw [rw1.code_pre a, rw2.code_pre a]; rfl
  code_post     := fun m a => by
    change (rw1.postFrag m).codeMem a • (rw2.postFrag m).codeMem a = none
    rw [rw1.code_post m a, rw2.code_post m a]; rfl
  os_pre        := by
    change rw1.preFrag.os • rw2.preFrag.os = {}
    rw [rw1.os_pre, rw2.os_pre]; exact Iris.UORA.unit_left_id
  os_post       := fun m => by
    change (rw1.postFrag m).os • (rw2.postFrag m).os = {}
    rw [rw1.os_post m, rw2.os_post m]; exact Iris.UORA.unit_left_id
  data_pre_out  := fun a ha => by
    have ⟨h1, h2⟩ : rw1.rwDom a = false ∧ rw2.rwDom a = false := by
      cases h1 : rw1.rwDom a <;> cases h2 : rw2.rwDom a <;> simp_all
    change rw1.preFrag.dataMem a • rw2.preFrag.dataMem a = none
    rw [rw1.data_pre_out a h1, rw2.data_pre_out a h2]; rfl
  data_post_out := fun m a ha => by
    have ⟨h1, h2⟩ : rw1.rwDom a = false ∧ rw2.rwDom a = false := by
      cases h1 : rw1.rwDom a <;> cases h2 : rw2.rwDom a <;> simp_all
    change (rw1.postFrag m).dataMem a • (rw2.postFrag m).dataMem a = none
    rw [rw1.data_post_out m a h1, rw2.data_post_out m a h2]; rfl
  excl_pre      := fun m os frame hrel a ha => by
    cases h1 : rw1.rwDom a with
    | true =>
      have hrel1 : AtomSep.LinuxMemRel x86VaSlotConfig m os (rw1.preFrag • (rw2.preFrag • frame)) := by
        simpa [ORA.assoc] using hrel
      obtain ⟨hf, hp, hnlf⟩ := rw1.excl_pre m os (rw2.preFrag • frame) hrel1 a h1
      have h2 : rw2.rwDom a = false := by have hd := hdisj a; simp [h1] at hd; exact hd
      have hf' : frame.dataMem a = none := by
        change rw2.preFrag.dataMem a • frame.dataMem a = none at hf
        rw [rw2.data_pre_out a h2, opt_none_op] at hf; exact hf
      exact ⟨hf', hp, hnlf⟩
    | false =>
      have h2 : rw2.rwDom a = true := by simpa [h1] using ha
      have hrel2 : AtomSep.LinuxMemRel x86VaSlotConfig m os (rw2.preFrag • (rw1.preFrag • frame)) := by
        have hcomm : rw1.preFrag • rw2.preFrag = rw2.preFrag • rw1.preFrag := ORA.comm
        have heq : (rw1.preFrag • rw2.preFrag) • frame = rw2.preFrag • (rw1.preFrag • frame) := by
          rw [hcomm, ORA.assoc]
        rwa [← heq]
      obtain ⟨hf, hp, hnlf⟩ := rw2.excl_pre m os (rw1.preFrag • frame) hrel2 a h2
      have hf' : frame.dataMem a = none := by
        change rw1.preFrag.dataMem a • frame.dataMem a = none at hf
        rw [rw1.data_pre_out a h1, opt_none_op] at hf; exact hf
      exact ⟨hf', hp, hnlf⟩
  excl_post     := fun m0 m os frame hrel a ha => by
    cases h1 : rw1.rwDom a with
    | true =>
      have hrel1 : AtomSep.LinuxMemRel x86VaSlotConfig m os (rw1.postFrag m0 • (rw2.postFrag m0 • frame)) := by
        simpa [ORA.assoc] using hrel
      obtain ⟨hf, hp, hnlf⟩ := rw1.excl_post m0 m os (rw2.postFrag m0 • frame) hrel1 a h1
      have h2 : rw2.rwDom a = false := by have hd := hdisj a; simp [h1] at hd; exact hd
      have hf' : frame.dataMem a = none := by
        change (rw2.postFrag m0).dataMem a • frame.dataMem a = none at hf
        rw [rw2.data_post_out m0 a h2, opt_none_op] at hf; exact hf
      exact ⟨hf', hp, hnlf⟩
    | false =>
      have h2 : rw2.rwDom a = true := by simpa [h1] using ha
      have hrel2 : AtomSep.LinuxMemRel x86VaSlotConfig m os (rw2.postFrag m0 • (rw1.postFrag m0 • frame)) := by
        have hcomm : rw1.postFrag m0 • rw2.postFrag m0 = rw2.postFrag m0 • rw1.postFrag m0 := ORA.comm
        have heq : (rw1.postFrag m0 • rw2.postFrag m0) • frame =
            rw2.postFrag m0 • (rw1.postFrag m0 • frame) := by
          rw [hcomm, ORA.assoc]
        rwa [← heq]
      obtain ⟨hf, hp, hnlf⟩ := rw2.excl_post m0 m os (rw1.postFrag m0 • frame) hrel2 a h2
      have hf' : frame.dataMem a = none := by
        change (rw1.postFrag m0).dataMem a • frame.dataMem a = none at hf
        rw [rw1.data_post_out m0 a h1, opt_none_op] at hf; exact hf
      exact ⟨hf', hp, hnlf⟩
  post_cell_ok  := fun m a c ha hperm hnlf hc => by
    change (rw1.postFrag m).dataMem a • (rw2.postFrag m).dataMem a = some c at hc
    cases h1 : rw1.rwDom a with
    | true =>
      have h2 : rw2.rwDom a = false := by have hd := hdisj a; simp [h1] at hd; exact hd
      rw [rw2.data_post_out m a h2, opt_op_none] at hc
      exact rw1.post_cell_ok m a c h1 hperm hnlf hc
    | false =>
      have h2 : rw2.rwDom a = true := by simpa [h1] using ha
      rw [rw1.data_post_out m a h1, opt_none_op] at hc
      exact rw2.post_cell_ok m a c h2 hperm hnlf hc
  match_of_post := fun m0 m os frame hrel => by
    have hcomm : rw1.postFrag m0 • rw2.postFrag m0 = rw2.postFrag m0 • rw1.postFrag m0 := ORA.comm
    have heq2 : (rw1.postFrag m0 • rw2.postFrag m0) • frame =
        rw2.postFrag m0 • (rw1.postFrag m0 • frame) := by
      rw [hcomm, ORA.assoc]
    refine ⟨rw1.match_of_post m0 m os (rw2.postFrag m0 • frame) (by simpa [ORA.assoc] using hrel),
            rw2.match_of_post m0 m os (rw1.postFrag m0 • frame) (heq2 ▸ hrel)⟩
  post_congr    := fun hag => by
    congr 1
    · exact rw1.post_congr fun a ha => hag a (by simp [ha])
    · exact rw2.post_congr fun a ha => hag a (by simp [ha])

theorem preProp_sep {Extra : ExtraGF} (rw1 rw2 : MtRwFrame)
    (hdisj : ∀ a, !(rw1.rwDom a && rw2.rwDom a) = true) :
    (rw1.sep rw2 hdisj).preProp (Extra := Extra) =
      iprop(rw1.preProp ∗ rw2.preProp) := by
  unfold preProp sep
  rw [← ownMtFrag_op]; rfl

theorem postProp_sep {Extra : ExtraGF} (rw1 rw2 : MtRwFrame)
    (hdisj : ∀ a, !(rw1.rwDom a && rw2.rwDom a) = true) (m : X86.Memory) :
    (rw1.sep rw2 hdisj).postProp (Extra := Extra) m =
      iprop(rw1.postProp m ∗ rw2.postProp m) := by
  unfold postProp sep
  rw [← ownMtFrag_op]; rfl

/-- Frame-preserving heap update transitioning `rw.preProp` to `rw.postProp m'` across any
    memory modification `m -> m'` confined to `rw.rwDom` (preserving `perm`, `isAnon`, and
    `isLazyFree = false`). -/
theorem update_pre_to_post {Extra : ExtraGF} (rw : MtRwFrame) (g : GhostMtState) (m' : X86.Memory)
    (hperm : ∀ a, m'.perm a = g.shared.mem.perm a)
    (hanon : ∀ a, m'.isAnon a = g.shared.mem.isAnon a)
    (hout : ∀ a, rw.rwDom a = false → m'.cells a = g.shared.mem.cells a)
    (hnlf : ∀ a, rw.rwDom a = true → g.shared.mem.isLazyFree a = false → m'.isLazyFree a = false) :
    iprop(ownMtStateAuth (Extra := Extra) g ∗ rw.preProp) ⊢
      |==> iprop(ownMtStateAuth (g.withShared { g.shared with mem := m' }) ∗ rw.postProp m') := by
  unfold preProp postProp
  refine ownMtStateAuth_frag_update fun frame hrel => ?_
  have hva' : X86UserVaMapped m' := fun a hm => hrel.1 a (by rw [← hperm a]; exact hm)
  have hcode_eq : (rw.postFrag m' • frame.linux).codeMem = (rw.preFrag • frame.linux).codeMem := by
    funext a
    change (rw.postFrag m').codeMem a • frame.linux.codeMem a =
      rw.preFrag.codeMem a • frame.linux.codeMem a
    rw [rw.code_post m' a, rw.code_pre a]
  have hos_eq : (rw.postFrag m' • frame.linux).os = (rw.preFrag • frame.linux).os := by
    change (rw.postFrag m').os • frame.linux.os = rw.preFrag.os • frame.linux.os
    rw [rw.os_post m', rw.os_pre]
  have hsh' : SharedLinuxOnly ((fragOfLinux (rw.postFrag m') • frame).linux) := by
    have h := hrel.2.2.2.1
    unfold SharedLinuxOnly at h ⊢
    change (rw.postFrag m' • frame.linux).os.sigAltStack = none ∧
      (rw.postFrag m' • frame.linux).os.sigMask = none ∧
      (rw.postFrag m' • frame.linux).os.sigPending = none
    rw [hos_eq]; exact h
  have hfr : KeepsFrozen g.shared.mem m' := fun a hf => by
    apply hout a
    cases hdom : rw.rwDom a with
    | false => rfl
    | true =>
      exfalso
      have hp := (rw.excl_pre g.shared.mem g.toLinuxOsState frame.linux hrel.2.2.2.2 a hdom).2.1
      rw [hp] at hf; cases hf
  have hlm_pre := hrel.2.2.2.2
  have hlm' : AtomSep.LinuxMemRel x86VaSlotConfig m' g.toLinuxOsState (rw.postFrag m' • frame.linux) := by
    refine AtomSep.linuxMemRel_of_mem_same_perm hperm hanon hfr hcode_eq hos_eq (fun a c hc => ?_) hlm_pre
    change (rw.postFrag m').dataMem a • frame.linux.dataMem a = some c at hc
    cases hdom : rw.rwDom a with
    | true =>
      obtain ⟨hfn, hp, hnlf0⟩ := rw.excl_pre g.shared.mem g.toLinuxOsState frame.linux hlm_pre a hdom
      rw [hfn, opt_op_none] at hc
      exact rw.post_cell_ok m' a c hdom ((hperm a).trans hp) (hnlf a hdom hnlf0) hc
    | false =>
      rw [rw.data_post_out m' a hdom, opt_none_op] at hc
      have hc_pre := hlm_pre.1 a c (by
        change rw.preFrag.dataMem a • frame.linux.dataMem a = some c
        rw [rw.data_pre_out a hdom, opt_none_op]; exact hc)
      exact AtomSep.LinuxMem.dataCellRel_congr_cells (hout a hdom) hc_pre
  refine ⟨hva', hrel.2.1, hrel.2.2.1, hsh', hlm'⟩

/-- Step-to-step frame-preserving update transitioning `rw.postProp m0` to `rw.postProp m'`
    across any memory modification `m -> m'` confined to `rw.rwDom`. -/
theorem update_post_to_post {Extra : ExtraGF} (rw : MtRwFrame) (g : GhostMtState) (m0 m' : X86.Memory)
    (hperm : ∀ a, m'.perm a = g.shared.mem.perm a)
    (hanon : ∀ a, m'.isAnon a = g.shared.mem.isAnon a)
    (hout : ∀ a, rw.rwDom a = false → m'.cells a = g.shared.mem.cells a)
    (hnlf : ∀ a, rw.rwDom a = true → g.shared.mem.isLazyFree a = false → m'.isLazyFree a = false) :
    iprop(ownMtStateAuth (Extra := Extra) g ∗ rw.postProp m0) ⊢
      |==> iprop(ownMtStateAuth (g.withShared { g.shared with mem := m' }) ∗ rw.postProp m') := by
  unfold postProp
  refine ownMtStateAuth_frag_update fun frame hrel => ?_
  have hva' : X86UserVaMapped m' := fun a hm => hrel.1 a (by rw [← hperm a]; exact hm)
  have hcode_eq : (rw.postFrag m' • frame.linux).codeMem = (rw.postFrag m0 • frame.linux).codeMem := by
    funext a
    change (rw.postFrag m').codeMem a • frame.linux.codeMem a =
      (rw.postFrag m0).codeMem a • frame.linux.codeMem a
    rw [rw.code_post m' a, rw.code_post m0 a]
  have hos_eq : (rw.postFrag m' • frame.linux).os = (rw.postFrag m0 • frame.linux).os := by
    change (rw.postFrag m').os • frame.linux.os = (rw.postFrag m0).os • frame.linux.os
    rw [rw.os_post m', rw.os_post m0]
  have hsh' : SharedLinuxOnly ((fragOfLinux (rw.postFrag m') • frame).linux) := by
    have h := hrel.2.2.2.1
    unfold SharedLinuxOnly at h ⊢
    change (rw.postFrag m' • frame.linux).os.sigAltStack = none ∧
      (rw.postFrag m' • frame.linux).os.sigMask = none ∧
      (rw.postFrag m' • frame.linux).os.sigPending = none
    rw [hos_eq]; exact h
  have hfr : KeepsFrozen g.shared.mem m' := fun a hf => by
    apply hout a
    cases hdom : rw.rwDom a with
    | false => rfl
    | true =>
      exfalso
      have hp := (rw.excl_post m0 g.shared.mem g.toLinuxOsState frame.linux hrel.2.2.2.2 a hdom).2.1
      rw [hp] at hf; cases hf
  have hlm_pre := hrel.2.2.2.2
  have hlm' : AtomSep.LinuxMemRel x86VaSlotConfig m' g.toLinuxOsState (rw.postFrag m' • frame.linux) := by
    refine AtomSep.linuxMemRel_of_mem_same_perm hperm hanon hfr hcode_eq hos_eq (fun a c hc => ?_) hlm_pre
    change (rw.postFrag m').dataMem a • frame.linux.dataMem a = some c at hc
    cases hdom : rw.rwDom a with
    | true =>
      obtain ⟨hfn, hp, hnlf0⟩ := rw.excl_post m0 g.shared.mem g.toLinuxOsState frame.linux hlm_pre a hdom
      rw [hfn, opt_op_none] at hc
      exact rw.post_cell_ok m' a c hdom ((hperm a).trans hp) (hnlf a hdom hnlf0) hc
    | false =>
      rw [rw.data_post_out m' a hdom, opt_none_op] at hc
      have hc_pre := hlm_pre.1 a c (by
        change (rw.postFrag m0).dataMem a • frame.linux.dataMem a = some c
        rw [rw.data_post_out m0 a hdom, opt_none_op]; exact hc)
      exact AtomSep.LinuxMem.dataCellRel_congr_cells (hout a hdom) hc_pre
  refine ⟨hva', hrel.2.1, hrel.2.2.1, hsh', hlm'⟩

end MtRwFrame

/-- Read-only thread-local frame (`roDom`) carrying persistent `codeBytes` and fractional or
    discarded `ptsToBytes` (returned verbatim after the sequential call). -/
structure MtRoFrame where
  roDom        : BitVec 64 → Bool
  frag         : LinuxMemFrag
  matchMem     : X86.Memory → Prop
  os_empty     : frag.os = {}
  match_of_rel : ∀ m os,
    AtomSep.LinuxMemRel x86VaSlotConfig m os frag → matchMem m

namespace MtRoFrame

/-- Iris assertion of `ro : MtRoFrame`. -/
@[expose] def prop {Extra : ExtraGF} (ro : MtRoFrame) : X86MtIPropFor Extra :=
  ownMtFrag (fragOfLinux ro.frag)

/-- Empty read-only frame (`emp`). -/
@[expose] def empty : MtRoFrame where
  roDom        := fun _ => false
  frag         := {}
  matchMem     := fun _ => True
  os_empty     := rfl
  match_of_rel := fun _ _ _ => trivial

@[simp] theorem prop_empty {Extra : ExtraGF} :
    empty.prop (Extra := Extra) = iprop(emp) := by
  unfold prop empty
  change ownMtFrag (Extra := Extra) {} = iprop(emp)
  exact ownMtFrag_unit

/-- Persistent executable code slice `codeBytes addr bs`. -/
def codeBytes (addr : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length ≤ 2 ^ 64) : MtRoFrame where
  roDom        := addrRangeDom addr bs.length
  frag         := LinuxMemFrag.fragCodeAt addr bs
  matchMem     := fun m =>
    ∀ (i : Nat) (hi : i < bs.length),
      m.perm (addr + BitVec.ofNat 64 i) = some Perm.rx ∧
      m.isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
      m.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi
  os_empty     := rfl
  match_of_rel := fun m _ hrel i hi => by
    have hsub : ((addr + BitVec.ofNat 64 i) - addr).toNat = i := by
      rw [show (addr + BitVec.ofNat 64 i) - addr = BitVec.ofNat 64 i by bv_omega,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hlt : ((addr + BitVec.ofNat 64 i) - addr).toNat < bs.length := by rw [hsub]; exact hi
    have hget : bs[((addr + BitVec.ofNat 64 i) - addr).toNat]'hlt = bs[i]'hi := by
      simp only [hsub]
    have hc : (LinuxMemFrag.fragCodeAt addr bs).codeMem (addr + BitVec.ofNat 64 i) =
        some (Iris.toAgree ⟨bs[i]'hi⟩) := by
      simp only [LinuxMemFrag.fragCodeAt, hlen, ↓reduceIte, hlt, ↓reduceDIte, hget]
    obtain ⟨b, hag, hperm, hnlf, hr8⟩ := hrel.2.1 _ _ hc
    have hbeq : b = bs[i]'hi := by
      have h : (AtomSep.DiscreteVal.mk (bs[i]'hi)) = AtomSep.DiscreteVal.mk b :=
        Iris.Agree.toAgree_inj hag
      exact (congrArg AtomSep.DiscreteVal.val h).symm
    exact ⟨hperm, hnlf, hr8.trans hbeq⟩

@[simp] theorem prop_codeBytes {Extra : ExtraGF} (addr : BitVec 64)
    (bs : List (BitVec 8)) (hlen : bs.length ≤ 2 ^ 64) :
    (MtRoFrame.codeBytes addr bs hlen).prop (Extra := Extra) =
      X86.Concurrent.codeBytes addr bs := by
  unfold prop MtRoFrame.codeBytes; rw [codeBytes_eq]

/-- Read-only data slice `ptsToBytes addr dq bs` at arbitrary `dq : DFrac`
    (e.g. `.own (Qp.half 1)` or `.discard`). -/
def ptsToBytes (addr : BitVec 64) (dq : DFrac) (bs : List (BitVec 8)) : MtRoFrame where
  roDom        := addrRangeDom addr bs.length
  frag         := LinuxMemFrag.fragPtsTo addr dq bs
  matchMem     := fun m =>
    m.canRead addr bs.length = true ∧ m.readBytes addr bs.length = bs
  os_empty     := rfl
  match_of_rel := fun _ _ hrel =>
    ⟨AtomSep.linuxMemRel_ptsTo_canRead hrel, AtomSep.linuxMemRel_ptsTo_readBytes hrel⟩

@[simp] theorem prop_ptsToBytes {Extra : ExtraGF} (addr : BitVec 64)
    (dq : DFrac) (bs : List (BitVec 8)) :
    (MtRoFrame.ptsToBytes addr dq bs).prop (Extra := Extra) =
      X86.Concurrent.ptsToBytes addr dq bs := by
  unfold prop MtRoFrame.ptsToBytes; rw [ptsToBytes_eq]

/-- Separating composition of two read-only frames. -/
def sep (ro1 ro2 : MtRoFrame) : MtRoFrame where
  roDom        := fun a => ro1.roDom a || ro2.roDom a
  frag         := ro1.frag • ro2.frag
  matchMem     := fun m => ro1.matchMem m ∧ ro2.matchMem m
  os_empty     := by
    change ro1.frag.os • ro2.frag.os = {}
    rw [ro1.os_empty, ro2.os_empty]; exact Iris.UORA.unit_left_id
  match_of_rel := fun m os hrel =>
    ⟨ro1.match_of_rel m os (AtomSep.linuxMemRel_mono_left hrel),
     ro2.match_of_rel m os (AtomSep.linuxMemRel_mono_right hrel)⟩

theorem prop_sep {Extra : ExtraGF} (ro1 ro2 : MtRoFrame) :
    (ro1.sep ro2).prop (Extra := Extra) = iprop(ro1.prop ∗ ro2.prop) := by
  unfold prop sep
  rw [← ownMtFrag_op]; rfl

end MtRoFrame

/-- Locality certificate for one pure sequential x86-64 instruction `(inst, len)` executed from
    reference single-threaded state `s` over `(rw, ro)` under `cpuPre`:
    1. `inst` is neither `SYSCALL` nor a hardware-nondeterministic instruction;
    2. for every live concurrent memory `mFull` matching `rw.matchMem s.mem mFull` and
       `ro.matchMem mFull` (with `X86UserVaMapped mFull`), OS state `osFull`, and CPU profile
       `cpuFull` satisfying `cpuPre cpuFull`, `fetchInst mFull s.rip` yields the exact same
       `(inst, len)` and `execInstPure inst len sFull` agrees with `execInstPure inst len s` on
       registers, flags, XMMs, `rip`, `status`, `undefGpr`, `undefFlags`, and `rw.rwDom` bytes,
       leaves every cell outside `rw.rwDom` untouched, and preserves `perm`, `isAnon`,
       `isLazyFree = false`, `vecHi = empty`, `kmasks = empty`, `fsBase`, `gsBase`, `osFull`,
       and `cpuFull`. -/
@[expose] def PureSeqStepLocal (cpuPre : CpuProfile → Prop) (rw : MtRwFrame) (ro : MtRoFrame)
    (s : X86.State) (inst : Instr) (len : Nat) : Prop :=
  inst ≠ .syscall ∧
  inst.isNondetHw = false ∧
  (execInstPure inst len s).state.status = .Running ∧
  (execInstPure inst len s).state.vecHi = VecHiFile.empty ∧
  (execInstPure inst len s).state.kmasks = KMaskRegFile.empty ∧
  (execInstPure inst len s).state.fsBase = s.fsBase ∧
  (execInstPure inst len s).state.gsBase = s.gsBase ∧
  (execInstPure inst len s).state.os = s.os ∧
  (execInstPure inst len s).state.cpu = s.cpu ∧
  ∀ (mFull : X86.Memory) (osFull : LinuxOsState) (cpuFull : CpuProfile),
    cpuPre cpuFull →
    X86UserVaMapped mFull →
    rw.matchMem s.mem mFull →
    ro.matchMem mFull →
    let sFull : X86.State :=
      { s with mem := mFull, os := osFull, cpu := cpuFull,
               vecHi := VecHiFile.empty, kmasks := KMaskRegFile.empty }
    let resLoc := execInstPure inst len s
    let resFull := execInstPure inst len sFull
    X86.fetchInst mFull s.rip = some (inst, len) ∧
    resFull.undefGpr = resLoc.undefGpr ∧
    resFull.undefFlags = resLoc.undefFlags ∧
    resFull.state.status = .Running ∧
    resFull.state.rip = resLoc.state.rip ∧
    X86Regs.ofState resFull.state = X86Regs.ofState resLoc.state ∧
    resFull.state.vecHi = VecHiFile.empty ∧
    resFull.state.kmasks = KMaskRegFile.empty ∧
    resFull.state.fsBase = s.fsBase ∧
    resFull.state.gsBase = s.gsBase ∧
    resFull.state.os = osFull ∧
    resFull.state.cpu = cpuFull ∧
    (∀ a, resFull.state.mem.perm a = mFull.perm a) ∧
    (∀ a, resFull.state.mem.isAnon a = mFull.isAnon a) ∧
    (∀ a, rw.rwDom a = false → resFull.state.mem.cells a = mFull.cells a) ∧
    (∀ a, rw.rwDom a = true → mFull.isLazyFree a = false → resFull.state.mem.isLazyFree a = false) ∧
    (∀ a, rw.rwDom a = true → resFull.state.mem.read8 a = resLoc.state.mem.read8 a)

/-- Inductive demonic pure-sequential execution over thread-local `(rw, ro)`:
    either `post s` holds immediately, or `s` fetches a pure local non-syscall instruction
    `(inst, len)` satisfying `PureSeqStepLocal cpuPre rw ro s inst len` and every agreeing
    successor `s'` satisfies `PureSeqRun cpuPre rw ro post s'`. -/
inductive PureSeqRun (cpuPre : CpuProfile → Prop) (rw : MtRwFrame) (ro : MtRoFrame)
    (post : X86.State → Prop) : X86.State → Prop where
  | here {s : X86.State} (hpost : post s) :
      PureSeqRun cpuPre rw ro post s
  | step {s : X86.State} {inst : Instr} {len : Nat}
      (hrun : s.status = .Running)
      (hfetch : X86.fetchInst s.mem s.rip = some (inst, len))
      (hloc : PureSeqStepLocal cpuPre rw ro s inst len)
      (hnext : ∀ s', (execInstPure inst len s).Agrees s' → PureSeqRun cpuPre rw ro post s') :
      PureSeqRun cpuPre rw ro post s

private theorem wpStop_of_pureSeqRun_post {Extra : ExtraGF}
    {prog : X86.Program} {stop always : MtState → List X86.Effect → Prop}
    {cpuPre : CpuProfile → Prop}
    {tid : Tid} {E : CoPset}
    {rw : MtRwFrame} {ro : MtRoFrame} {dqFs : DFrac}
    {F : X86MtIPropFor Extra} {post : X86.State → Prop}
    (_hcode : prog.code = [])
    (hext : ∀ pc, prog.externAt? pc = none)
    (halw_step : AlwaysPureStepPreserved prog tid always)
    {s : X86.State}
    (hrun : PureSeqRun cpuPre rw ro post s)
    (hcont : ∀ sf : X86.State,
      post sf →
      sf.fsBase = s.fsBase →
      sf.gsBase = s.gsBase →
      iprop(regsOwnAt (Extra := Extra) tid (X86Regs.ofState sf) ∗
            fsBaseOwnAt tid dqFs s.fsBase ∗
            gsBaseOwnAt tid s.gsBase ∗
            rw.postProp sf.mem ∗
            ro.prop ∗
            F) ⊢
        wpStop prog stop tid E sf.rip always cpuPre) :
    iprop(regsOwnAt (Extra := Extra) tid (X86Regs.ofState s) ∗
          fsBaseOwnAt tid dqFs s.fsBase ∗
          gsBaseOwnAt tid s.gsBase ∗
          rw.postProp s.mem ∗
          ro.prop ∗
          F) ⊢
      wpStop prog stop tid E s.rip always cpuPre := by
  induction hrun with
  | @here s hpost =>
    exact hcont s hpost rfl rfl
  | @step s inst len hrun_s _ hloc hnext ih =>
    obtain ⟨hnsvc, hdet, hst_loc, hvec_loc, hkm_loc, hfs_loc, hgs_loc, _, _, hmem_loc⟩ := hloc
    refine wpStop_step_run_lc fun g tr os ts hwf halw hge hl hrun_ts hrip_ts hfw_ts => ?_
    have hts : g.threads tid = some ts := GhostMtState.threads_eq_some_of_lthreads hl
    have hms_ts : g.ms.threads os = some ts := ((mtStateWf_coupled hwf).2.1 tid os ts hl hrun_ts).2.2
    have hreg_ent :
        iprop(ownMtStateAuth (Extra := Extra) g ∗
              regsOwnAt tid (X86Regs.ofState s) ∗ fsBaseOwnAt tid dqFs s.fsBase ∗
              gsBaseOwnAt tid s.gsBase ∗ rw.postProp s.mem ∗ ro.prop ∗ F) ⊢
          ⌜x86RegsOfThread ts = X86Regs.ofState s ∧ ts.fsBase = s.fsBase ∧ ts.gsBase = s.gsBase ∧
           rw.matchMem s.mem g.shared.mem ∧ ro.matchMem g.shared.mem⌝ := by
      have h1 :
          iprop(ownMtStateAuth (Extra := Extra) g ∗
                regsOwnAt tid (X86Regs.ofState s) ∗ fsBaseOwnAt tid dqFs s.fsBase ∗
                gsBaseOwnAt tid s.gsBase ∗ rw.postProp s.mem ∗ ro.prop ∗ F) ⊢
            ⌜x86RegsOfThread ts = X86Regs.ofState s⌝ := by
        refine (Iris.BI.sep_mono .rfl Iris.BI.sep_elim_left).trans ?_
        refine (regsOwnAt_agree g tid (X86Regs.ofState s)).trans (Iris.BI.pure_mono fun ⟨ts0, hts0, hrb0, _, _⟩ => ?_)
        rw [hts] at hts0; injection hts0 with heq; subst heq; exact hrb0
      have h2 :
          iprop(ownMtStateAuth (Extra := Extra) g ∗
                regsOwnAt tid (X86Regs.ofState s) ∗ fsBaseOwnAt tid dqFs s.fsBase ∗
                gsBaseOwnAt tid s.gsBase ∗ rw.postProp s.mem ∗ ro.prop ∗ F) ⊢
            ⌜ts.fsBase = s.fsBase⌝ := by
        refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_elim_right.trans Iris.BI.sep_elim_left)).trans ?_
        refine (fsBaseOwnAt_agree g tid dqFs s.fsBase).trans (Iris.BI.pure_mono fun ⟨ts0, hts0, hfs0⟩ => ?_)
        rw [hts] at hts0; injection hts0 with heq; subst heq; exact hfs0
      have h3 :
          iprop(ownMtStateAuth (Extra := Extra) g ∗
                regsOwnAt tid (X86Regs.ofState s) ∗ fsBaseOwnAt tid dqFs s.fsBase ∗
                gsBaseOwnAt tid s.gsBase ∗ rw.postProp s.mem ∗ ro.prop ∗ F) ⊢
            ⌜ts.gsBase = s.gsBase⌝ := by
        refine (Iris.BI.sep_mono .rfl
          (Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_right.trans Iris.BI.sep_elim_left))).trans ?_
        refine (gsBaseOwnAt_agree g tid s.gsBase).trans (Iris.BI.pure_mono fun ⟨ts0, hts0, hgs0⟩ => ?_)
        rw [hts] at hts0; injection hts0 with heq; subst heq; exact hgs0
      have h4 :
          iprop(ownMtStateAuth (Extra := Extra) g ∗
                regsOwnAt tid (X86Regs.ofState s) ∗ fsBaseOwnAt tid dqFs s.fsBase ∗
                gsBaseOwnAt tid s.gsBase ∗ rw.postProp s.mem ∗ ro.prop ∗ F) ⊢
            ⌜rw.matchMem s.mem g.shared.mem⌝ := by
        refine (Iris.BI.sep_mono .rfl
          (Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_right.trans
            (Iris.BI.sep_elim_right.trans Iris.BI.sep_elim_left)))).trans ?_
        unfold MtRwFrame.postProp
        refine (ownMtStateAuth_frag_agree g _).trans (Iris.BI.pure_mono fun hrel => ?_)
        exact rw.match_of_post s.mem g.shared.mem g.toLinuxOsState {}
          (by
            have hu : rw.postFrag s.mem • ({} : LinuxMemFrag) = rw.postFrag s.mem :=
              ORA.comm.trans Iris.UORA.unit_left_id
            rw [hu]; exact hrel.2.2.2.2)
      have h5 :
          iprop(ownMtStateAuth (Extra := Extra) g ∗
                regsOwnAt tid (X86Regs.ofState s) ∗ fsBaseOwnAt tid dqFs s.fsBase ∗
                gsBaseOwnAt tid s.gsBase ∗ rw.postProp s.mem ∗ ro.prop ∗ F) ⊢
            ⌜ro.matchMem g.shared.mem⌝ := by
        refine (Iris.BI.sep_mono .rfl
          (Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_right.trans
            (Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_right.trans Iris.BI.sep_elim_left))))).trans ?_
        unfold MtRoFrame.prop
        refine (ownMtStateAuth_frag_agree g _).trans (Iris.BI.pure_mono fun hrel => ?_)
        exact ro.match_of_rel g.shared.mem g.toLinuxOsState hrel.2.2.2.2
      exact fun n x hp =>
        ⟨h1 n x hp, h2 n x hp, h3 n x hp, h4 n x hp, h5 n x hp⟩
    refine sep_dup_extract_pure hreg_ent fun ⟨hrb_ts, hfs_ts, hgs_ts, hrw_m, hro_m⟩ => ?_
    have ⟨hvec_ts, hkm_ts⟩ := hwf.2.2.2.2.2.1 tid ts hts hrun_ts
    have hsFull_eq : g.ms.toThreadSingle ts =
        { s with mem := g.shared.mem, os := (g.toThreadSingle ts).os, cpu := g.shared.cpu,
                 vecHi := VecHiFile.empty, kmasks := KMaskRegFile.empty } := by
      have hregs_eq : ts.regs = s.regs := congrArg X86Regs.regs hrb_ts
      have hxmms_eq : ts.xmms = s.xmms := congrArg X86Regs.xmms hrb_ts
      have hrf_eq : ts.rflags = s.rflags := congrArg X86Regs.rflags hrb_ts
      have hmx_eq : ts.mxcsr = s.mxcsr := congrArg X86Regs.mxcsr hrb_ts
      cases s
      dsimp only [GhostMtState.toThreadSingle, GhostMtState.shared, MtState.toThreadSingle] at hregs_eq hxmms_eq hrf_eq hmx_eq hrip_ts hrun_ts hrun_s hfs_ts hgs_ts hvec_ts hkm_ts ⊢
      rw [hregs_eq, hxmms_eq, hrf_eq, hmx_eq, hrip_ts, hrun_ts, ← hrun_s, hfs_ts, hgs_ts, hvec_ts, hkm_ts]
    obtain ⟨hfetch_m, hug_eq, huf_eq, hst_f, hrip_f, hrb_f, hvec_f, hkm_f, hfs_f, hgs_f,
      hos_f, hcpu_f, hperm_f, hanon_f, hout_f, hnlf_f, hread_f⟩ :=
      hmem_loc g.shared.mem (g.toThreadSingle ts).os g.shared.cpu hwf.1 hwf.2.2.2.2.2.2.1 hrw_m hro_m
    have hfetch_prog : prog.fetchMem g.shared.mem ts.rip = some (inst, len) := by
      unfold CpuProgram.fetchMem
      rw [hrip_ts]
      simp only [hext s.rip, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hfetch_m]
    refine fupd_mask_drop_restore ?_
    have hcan : ∃ ms', MtStep prog g.ms os ms' :=
      ⟨g.ms.applyThreadSingle os ts (execInstPure inst len (g.ms.toThreadSingle ts)).state,
        MtStep.exec hge hms_ts hrun_ts hfw_ts hfetch_prog hnsvc (Or.inl hdet) (evalResult_agrees_refl _)⟩
    refine sep_pure_intro_l hcan ?_
    refine Iris.BI.forall_intro fun ms' => Iris.BI.wand_intro ?_
    refine Iris.BI.sep_comm.mp.trans (sep_pure_elim_l fun hstep => ?_)
    obtain ⟨sRaw, hagree_raw, rfl⟩ := (mtStep_exec_iff hge hms_ts hrun_ts hfw_ts hfetch_prog hnsvc hdet).mp hstep
    refine Iris.BI.later_intro.trans (Iris.BI.later_mono ?_)
    refine Iris.BI.wand_intro ?_
    rw [hsFull_eq] at hagree_raw
    let resLoc := execInstPure inst len s
    let resFull := execInstPure inst len
      { s with mem := g.shared.mem, os := (g.toThreadSingle ts).os, cpu := g.shared.cpu,
               vecHi := VecHiFile.empty, kmasks := KMaskRegFile.empty }
    obtain ⟨hag_regs, hag_xmms, hag_vec, hag_km, hag_rip, hag_rf, hag_mxcsr, hag_fs, hag_gs,
      hag_mem, hag_st, hag_cpu, hag_os⟩ := hagree_raw
    -- Construct the matching local successor `sLoc' : X86.State` satisfying `resLoc.Agrees sLoc'`.
    let sLoc' : X86.State := {
      resLoc.state with
      regs   := sRaw.regs
      rflags := sRaw.rflags
    }
    have hagree_loc : resLoc.Agrees sLoc' := by
      refine ⟨?_, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · have hr : resFull.state.regs = resLoc.state.regs := congrArg X86Regs.regs hrb_f
        have hhi_eq : resFull.undefGprHi32 = resLoc.undefGprHi32 :=
          execInstPure_undefGprHi32_eq_of_zf inst len _ _ hst_f hst_loc huf_eq
            (congrArg (fun r => r.rflags.zf) hrb_f)
        rw [← hug_eq, ← hhi_eq, ← hr]; exact hag_regs
      · have hrf : resFull.state.rflags = resLoc.state.rflags := congrArg X86Regs.rflags hrb_f
        rw [← huf_eq, ← hrf]; exact hag_rf
    have hsRaw_run : sRaw.status = .Running := hag_st.trans hst_f
    have hsRaw_rip : sRaw.rip = sLoc'.rip := hag_rip.trans hrip_f
    have hsRaw_mem : sRaw.mem = resFull.state.mem := hag_mem
    have hsRaw_vec : sRaw.vecHi = VecHiFile.empty := hag_vec.trans hvec_f
    have hsRaw_km : sRaw.kmasks = KMaskRegFile.empty := hag_km.trans hkm_f
    have hsRaw_fs : sRaw.fsBase = ts.fsBase := hag_fs.trans (hfs_f.trans hfs_ts.symm)
    have hsRaw_gs : sRaw.gsBase = ts.gsBase := hag_gs.trans (hgs_f.trans hgs_ts.symm)
    have hsRaw_os : sRaw.os = (g.toThreadSingle ts).os := hag_os.trans hos_f
    have hsRaw_cpu : sRaw.cpu = g.shared.cpu := hag_cpu.trans hcpu_f
    have hsRaw_va : X86UserVaMapped sRaw.mem := fun a hm =>
      hwf.2.2.2.2.2.2.1 a (by rw [← hperm_f a, ← hsRaw_mem]; exact hm)
    have hsRaw_rb : X86Regs.ofState sRaw = X86Regs.ofState sLoc' := by
      have hxm_eq : sRaw.xmms = resLoc.state.xmms := hag_xmms.trans (congrArg X86Regs.xmms hrb_f)
      have hmx_eq : sRaw.mxcsr = resLoc.state.mxcsr := hag_mxcsr.trans (congrArg X86Regs.mxcsr hrb_f)
      have hvh_eq : sRaw.vecHi = resLoc.state.vecHi := hag_vec.trans (congrArg X86Regs.vecHi hrb_f)
      simp only [X86Regs.ofState, sLoc', hxm_eq, hmx_eq, hvh_eq]
    have hpost_congr : rw.postProp (Extra := Extra) resFull.state.mem = rw.postProp sLoc'.mem := by
      unfold MtRwFrame.postProp
      rw [rw.post_congr hread_f]
    let gMem : GhostMtState := g.withShared { g.shared with mem := resFull.state.mem }
    let g' : GhostMtState := g.applyThreadSingle tid ts sRaw
    let ts' : ThreadState := {
      regs          := sRaw.regs
      xmms          := sRaw.xmms
      vecHi         := sRaw.vecHi
      kmasks        := sRaw.kmasks
      rip           := sRaw.rip
      rflags        := sRaw.rflags
      mxcsr         := sRaw.mxcsr
      fsBase        := sRaw.fsBase
      gsBase        := sRaw.gsBase
      status        := .Running
      sigAltStack   := ts.sigAltStack
      sigMask       := ts.sigMask
      sigPending    := ts.sigPending
      clearChildTid := ts.clearChildTid
      futexWait     := none
    }
    have hg'_ms : g'.ms = g.ms.applyThreadSingle os ts sRaw := GhostMtState.applyThreadSingle_ms_of_some hl
    have hg'_eq : g' = gMem.setThread tid ts' := by
      have h := applyThreadSingle_eq_setThread_mem hl sRaw hsRaw_run hsRaw_cpu hsRaw_os
      simpa only [g', gMem, ts', hsRaw_mem] using h
    have hts_sig := hwf.2.2.2.2.2.2.2.1.2 tid ts hts
    have hupd_mem := rw.update_post_to_post (Extra := Extra) g s.mem resFull.state.mem
      hperm_f hanon_f hout_f hnlf_f
    rw [hpost_congr] at hupd_mem
    have hupd_reg :
        iprop(ownMtStateAuth (Extra := Extra) gMem ∗ regsOwnAt tid (X86Regs.ofState s)) ⊢
          |==> iprop(ownMtStateAuth g' ∗
                     regsOwnAt tid (X86Regs.ofState sLoc')) := by
      rw [hg'_eq, ← hsRaw_rb]
      exact regsOwnAt_update gMem tid ts ts' (X86Regs.ofState s) (X86Regs.ofState sRaw)
        hts rfl hsRaw_vec hsRaw_km hsRaw_fs hsRaw_gs rfl rfl rfl hts_sig
    have hwf' : MtStateWf cpuPre g' :=
      mtStateWf_applyThreadSingle hwf hts hrun_ts (by rw [hsRaw_cpu]; exact hwf.1)
        (fun _ => ⟨hsRaw_vec, hsRaw_km⟩) hsRaw_va
        (by rw [hsRaw_os]; exact hwf.2.2.2.2.2.2.2.1.1)
        (by rw [hsRaw_os]; exact hts_sig)
    have halw' : always g'.ms
        (tr ++ mtStepEffects prog g.ms os (g.ms.applyThreadSingle os ts sRaw)) := by
      rw [hg'_ms]; exact halw_step os g.ms tr ts sRaw halw hge hms_ts hrun_ts hfw_ts hstep
    have hmeta :
        g'.ms = g.ms.applyThreadSingle os ts sRaw ∧
        g'.shared.groupExit = none ∧
        g'.nextTid = g.nextTid ∧
        g'.threads tid = some ts' ∧
        ts'.status = .Running ∧
        ts'.futexWait = none ∧
        (∀ t, 1 ≤ t → t ≤ g.nextTid - 1 → t ≠ tid →
          g'.threads t = g.threads t) ∧
        MtStateWf cpuPre g' ∧
        always g'.ms
          (tr ++ mtStepEffects prog g.ms os (g.ms.applyThreadSingle os ts sRaw)) := by
      refine ⟨hg'_ms, ?_, GhostMtState.applyThreadSingle_nextTid g tid ts sRaw, ?_, rfl, rfl, fun t _ _ hne => ?_, hwf', halw'⟩
      · rw [hg'_eq, GhostMtState.setThread_shared]; exact hge
      · rw [hg'_eq, GhostMtState.setThread_threads_of_some (show gMem.lthreads tid = some (os, ts) from hl)]; simp
      · rw [hg'_eq, GhostMtState.setThread_threads_ne _ _ hne]; rfl
    have hwp_ih :
        iprop(regsOwnAt (Extra := Extra) tid (X86Regs.ofState sLoc') ∗
              fsBaseOwnAt tid dqFs s.fsBase ∗ gsBaseOwnAt tid s.gsBase ∗
              rw.postProp sLoc'.mem ∗ ro.prop ∗ F) ⊢
          wpStop prog stop tid E ts'.rip always cpuPre := by
      have hfs_sLoc : sLoc'.fsBase = s.fsBase := hfs_loc
      have hgs_sLoc : sLoc'.gsBase = s.gsBase := hgs_loc
      have hrip_ts' : ts'.rip = sLoc'.rip := hsRaw_rip
      rw [hrip_ts', ← hfs_sLoc, ← hgs_sLoc]
      exact ih sLoc' hagree_loc fun sf hpf hfsf hgsf =>
        by rw [hfs_sLoc, hgs_sLoc]; exact hcont sf hpf (hfsf.trans hfs_sLoc) (hgsf.trans hgs_sLoc)
    have hbupd_all :
        iprop(((ownMtStateAuth (Extra := Extra) g ∗
                regsOwnAt tid (X86Regs.ofState s) ∗ fsBaseOwnAt tid dqFs s.fsBase ∗
                gsBaseOwnAt tid s.gsBase ∗ rw.postProp s.mem ∗ ro.prop ∗ F) ∗
               fupd ∅ E iprop(emp)) ∗ (£ 1 : X86MtIPropFor Extra)) ⊢
          fupd ∅ E iprop(ownMtStateAuth g' ∗
                         wpStop prog stop tid E ts'.rip always cpuPre) := by
      have hre1 :
          iprop(((ownMtStateAuth (Extra := Extra) g ∗
                  regsOwnAt tid (X86Regs.ofState s) ∗ fsBaseOwnAt tid dqFs s.fsBase ∗
                  gsBaseOwnAt tid s.gsBase ∗ rw.postProp s.mem ∗ ro.prop ∗ F) ∗
                 fupd ∅ E iprop(emp)) ∗ (£ 1 : X86MtIPropFor Extra)) ⊢
            iprop(((ownMtStateAuth g ∗ rw.postProp s.mem) ∗
                   (regsOwnAt tid (X86Regs.ofState s) ∗ fsBaseOwnAt tid dqFs s.fsBase ∗
                    gsBaseOwnAt tid s.gsBase ∗ ro.prop ∗ F)) ∗
                  fupd ∅ E iprop(emp)) :=
        Iris.BI.sep_elim_left.trans (entails_of_eq (by ac_rfl))
      refine hre1.trans ((Iris.BI.sep_mono ?_ .rfl).trans bupd_and_restore_to_fupd)
      refine (Iris.BI.sep_mono hupd_mem .rfl).trans
        (Iris.BIUpdate.frame_right.trans ((Iris.BIUpdate.mono ?_).trans Iris.BIUpdate.trans))
      have hre2 :
          iprop((ownMtStateAuth (Extra := Extra) gMem ∗ rw.postProp sLoc'.mem) ∗
                (regsOwnAt tid (X86Regs.ofState s) ∗ fsBaseOwnAt tid dqFs s.fsBase ∗
                 gsBaseOwnAt tid s.gsBase ∗ ro.prop ∗ F)) ⊢
            iprop((ownMtStateAuth gMem ∗ regsOwnAt tid (X86Regs.ofState s)) ∗
                  (fsBaseOwnAt tid dqFs s.fsBase ∗ gsBaseOwnAt tid s.gsBase ∗
                   rw.postProp sLoc'.mem ∗ ro.prop ∗ F)) :=
        entails_of_eq (by ac_rfl)
      refine hre2.trans ((Iris.BI.sep_mono hupd_reg .rfl).trans
        (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono ?_)))
      have hre3 :
          iprop((ownMtStateAuth (Extra := Extra) g' ∗
                 regsOwnAt tid (X86Regs.ofState sLoc')) ∗
                (fsBaseOwnAt tid dqFs s.fsBase ∗ gsBaseOwnAt tid s.gsBase ∗
                 rw.postProp sLoc'.mem ∗ ro.prop ∗ F)) ⊢
            iprop(ownMtStateAuth g' ∗
                  (regsOwnAt tid (X86Regs.ofState sLoc') ∗
                   fsBaseOwnAt tid dqFs s.fsBase ∗ gsBaseOwnAt tid s.gsBase ∗
                   rw.postProp sLoc'.mem ∗ ro.prop ∗ F)) :=
        entails_of_eq (by ac_rfl)
      exact hre3.trans (Iris.BI.sep_mono .rfl hwp_ih)
    refine hbupd_all.trans (fupd_mono ?_)
    exact ((sep_pure_intro_l hmeta .rfl).trans
      (Iris.BI.exists_intro (Ψ := fun ts' => iprop(
        ⌜g'.ms = g.ms.applyThreadSingle os ts sRaw ∧
         g'.shared.groupExit = none ∧
         g'.nextTid = g.nextTid ∧
         g'.threads tid = some ts' ∧
         ts'.status = .Running ∧
         ts'.futexWait = none ∧
         (∀ t, 1 ≤ t → t ≤ g.nextTid - 1 → t ≠ tid →
           g'.threads t = g.threads t) ∧
         MtStateWf cpuPre g' ∧
         always g'.ms
           (tr ++ mtStepEffects prog g.ms os (g.ms.applyThreadSingle os ts sRaw))⌝ ∗
        ownMtStateAuth g' ∗
        wpStop prog stop tid E ts'.rip always cpuPre)) ts')).trans
      (Iris.BI.exists_intro (Ψ := fun g1 => iprop(∃ ts' : ThreadState,
        ⌜g1.ms = g.ms.applyThreadSingle os ts sRaw ∧
         g1.shared.groupExit = none ∧
         g1.nextTid = g.nextTid ∧
         g1.threads tid = some ts' ∧
         ts'.status = .Running ∧
         ts'.futexWait = none ∧
         (∀ t, 1 ≤ t → t ≤ g.nextTid - 1 → t ≠ tid →
           g1.threads t = g.threads t) ∧
         MtStateWf cpuPre g1 ∧
         always g1.ms
           (tr ++ mtStepEffects prog g.ms os (g.ms.applyThreadSingle os ts sRaw))⌝ ∗
        ownMtStateAuth g1 ∗
        wpStop prog stop tid E ts'.rip always cpuPre)) g')

/-- Lift a single-threaded `PureSeqRun cpuPre rw ro post s0` directly into
    `wpStop prog stop tid E s0.rip always cpuPre` for ANY thread `tid`, ANY mask `E`, ANY extra
    ghost state `Extra`, ANY pure-memory program `prog` (`prog.code = []`, e.g. `Program.pureMem`),
    and ANY Iris frame `F`, starting from `rw.preProp` (converting to `rw.postProp s0.mem` when
    `rw.preFrag = rw.postFrag s0.mem`). -/
theorem wpStop_of_pureSeqRun {Extra : ExtraGF}
    {prog : X86.Program} {stop always : MtState → List X86.Effect → Prop}
    {cpuPre : CpuProfile → Prop}
    {tid : Tid} {E : CoPset}
    {rw : MtRwFrame} {ro : MtRoFrame} {dqFs : DFrac}
    {F : X86MtIPropFor Extra} {post : X86.State → Prop}
    {s0 : X86.State}
    (hcode : prog.code = [])
    (hext : ∀ pc, prog.externAt? pc = none)
    (halw_step : AlwaysPureStepPreserved prog tid always)
    (hpre_eq : rw.preFrag = rw.postFrag s0.mem)
    (hrun : PureSeqRun cpuPre rw ro post s0)
    (hcont : ∀ sf : X86.State,
      post sf →
      sf.fsBase = s0.fsBase →
      sf.gsBase = s0.gsBase →
      iprop(regsOwnAt (Extra := Extra) tid (X86Regs.ofState sf) ∗
            fsBaseOwnAt tid dqFs s0.fsBase ∗
            gsBaseOwnAt tid s0.gsBase ∗
            rw.postProp sf.mem ∗
            ro.prop ∗
            F) ⊢
        wpStop prog stop tid E sf.rip always cpuPre) :
    iprop(regsOwnAt (Extra := Extra) tid (X86Regs.ofState s0) ∗
          fsBaseOwnAt tid dqFs s0.fsBase ∗
          gsBaseOwnAt tid s0.gsBase ∗
          rw.preProp ∗
          ro.prop ∗
          F) ⊢
      wpStop prog stop tid E s0.rip always cpuPre := by
  have hrw_eq : rw.preProp (Extra := Extra) = rw.postProp s0.mem := by
    unfold MtRwFrame.preProp MtRwFrame.postProp; rw [hpre_eq]
  rw [hrw_eq]
  exact wpStop_of_pureSeqRun_post hcode hext halw_step hrun hcont

/-- Alias for `wpStop_of_pureSeqRun` specialized to `Program.pureMem` and
    `always := fun _ _ => True`. -/
theorem wpStop_of_seq_steps {Extra : ExtraGF}
    {stop : MtState → List X86.Effect → Prop} {cpuPre : CpuProfile → Prop}
    {tid : Tid} {E : CoPset}
    {rw : MtRwFrame} {ro : MtRoFrame} {dqFs : DFrac}
    {F : X86MtIPropFor Extra} {post : X86.State → Prop}
    {s0 : X86.State}
    (hpre_eq : rw.preFrag = rw.postFrag s0.mem)
    (hrun : PureSeqRun cpuPre rw ro post s0)
    (hcont : ∀ sf : X86.State,
      post sf →
      sf.fsBase = s0.fsBase →
      sf.gsBase = s0.gsBase →
      iprop(regsOwnAt (Extra := Extra) tid (X86Regs.ofState sf) ∗
            fsBaseOwnAt tid dqFs s0.fsBase ∗
            gsBaseOwnAt tid s0.gsBase ∗
            rw.postProp sf.mem ∗
            ro.prop ∗
            F) ⊢
        wpStop Program.pureMem stop tid E sf.rip (fun _ _ => True) cpuPre) :
    iprop(regsOwnAt (Extra := Extra) tid (X86Regs.ofState s0) ∗
          fsBaseOwnAt tid dqFs s0.fsBase ∗
          gsBaseOwnAt tid s0.gsBase ∗
          rw.preProp ∗
          ro.prop ∗
          F) ⊢
      wpStop Program.pureMem stop tid E s0.rip (fun _ _ => True) cpuPre :=
  wpStop_of_pureSeqRun rfl (fun _ => rfl) (alwaysPureStepPreserved_true Program.pureMem tid) hpre_eq hrun hcont

/-- Convert any single-threaded `X86.StepReaches Program.noSyscalls post s0` whose every
    non-terminal running state fetches a pure local instruction into `PureSeqRun`. -/
theorem PureSeqRun.of_stepReaches {cpuPre : CpuProfile → Prop}
    {rw : MtRwFrame} {ro : MtRoFrame} {post : X86.State → Prop} {s0 : X86.State}
    (hreach : X86.StepReaches Program.noSyscalls post s0)
    (hloc_all : ∀ s, s.status = .Running → ¬ post s →
      ∃ inst len, X86.fetchInst s.mem s.rip = some (inst, len) ∧
        PureSeqStepLocal cpuPre rw ro s inst len) :
    PureSeqRun cpuPre rw ro post s0 := by
  induction hreach with
  | @here s hpost => exact .here hpost
  | @step s hrun _ _ ih =>
    by_cases hp : post s
    · exact .here hp
    · obtain ⟨inst, len, hfetch, hloc⟩ := hloc_all s hrun hp
      refine .step hrun hfetch hloc fun s' hagree => ?_
      have hfetch_p : Program.noSyscalls.fetchMem s.mem s.rip = some (inst, len) := by
        unfold CpuProgram.fetchMem
        simpa [Program.noSyscalls, Program.pureWithSvc, CpuProgram.ofSvc,
          CpuProgram.externAt?, CpuProgram.hookAtOff?] using hfetch
      exact ih s' (X86.Step.exec hrun hfetch_p hloc.1 (Or.inl hloc.2.1) hagree)

/-- Lift a single-threaded `X86.StepReaches Program.noSyscalls post s0` directly into
    `wpStop prog stop tid E s0.rip always cpuPre` for any `tid`, `E`, `Extra`, and Iris frame `F`. -/
theorem wpStop_of_pure_reaches {Extra : ExtraGF}
    {prog : X86.Program} {stop always : MtState → List X86.Effect → Prop}
    {cpuPre : CpuProfile → Prop}
    {tid : Tid} {E : CoPset}
    {rw : MtRwFrame} {ro : MtRoFrame} {dqFs : DFrac}
    {F : X86MtIPropFor Extra} {post : X86.State → Prop}
    {s0 : X86.State}
    (hcode : prog.code = [])
    (hext : ∀ pc, prog.externAt? pc = none)
    (halw_step : AlwaysPureStepPreserved prog tid always)
    (hpre_eq : rw.preFrag = rw.postFrag s0.mem)
    (hreach : X86.StepReaches Program.noSyscalls post s0)
    (hloc_all : ∀ s, s.status = .Running → ¬ post s →
      ∃ inst len, X86.fetchInst s.mem s.rip = some (inst, len) ∧
        PureSeqStepLocal cpuPre rw ro s inst len)
    (hcont : ∀ sf : X86.State,
      post sf →
      sf.fsBase = s0.fsBase →
      sf.gsBase = s0.gsBase →
      iprop(regsOwnAt (Extra := Extra) tid (X86Regs.ofState sf) ∗
            fsBaseOwnAt tid dqFs s0.fsBase ∗
            gsBaseOwnAt tid s0.gsBase ∗
            rw.postProp sf.mem ∗
            ro.prop ∗
            F) ⊢
        wpStop prog stop tid E sf.rip always cpuPre) :
    iprop(regsOwnAt (Extra := Extra) tid (X86Regs.ofState s0) ∗
          fsBaseOwnAt tid dqFs s0.fsBase ∗
          gsBaseOwnAt tid s0.gsBase ∗
          rw.preProp ∗
          ro.prop ∗
          F) ⊢
      wpStop prog stop tid E s0.rip always cpuPre :=
  wpStop_of_pureSeqRun hcode hext halw_step hpre_eq
    (PureSeqRun.of_stepReaches hreach hloc_all) hcont

private theorem stepReaches_of_stepReachesTrace {prog : X86.Program}
    {done : X86.State → List X86.Effect → Prop} {q : X86.State → Prop}
    {s : X86.State} {tr : List X86.Effect}
    (h : X86.StepReachesTrace prog done s tr)
    (himp : ∀ sf tr', done sf tr' → q sf) :
    X86.StepReaches prog q s := by
  induction h with
  | @here sf tr' hdone => exact .here (himp sf tr' hdone)
  | @step s _ hrun hprog _ ih => exact .step hrun hprog ih

/-- Lift a single-threaded `X86.ReachesEff Program.noSyscalls` proof directly into
    `wpStop prog stop tid E entry always cpuPre` for any thread `tid`, mask `E`, extra ghost state
    `Extra`, and Iris frame `F`, via `X86.ReachesEff.ground_adequacy_stepReachesTrace`. -/
theorem wpStop_of_reachesEff {Extra : ExtraGF}
    {prog : X86.Program} {stop always : MtState → List X86.Effect → Prop}
    {cpuPre : CpuProfile → Prop}
    {tid : Tid} {E : CoPset}
    {rw : MtRwFrame} {ro : MtRoFrame} {dqFs : DFrac}
    {F : X86MtIPropFor Extra}
    {s0 : X86.State} {entryPc : BitVec 64}
    {h_pre h_frame : AtomSep.GroundHeap} {frozenDom : BitVec 64 → Bool}
    {ctx P_pre : X86.SepProp}
    {P_reg : BitVec 64 → X86Regs → Prop}
    {R_post : BitVec 64 → X86Regs → X86.SepProp}
    {ctPost : BitVec 64 → X86Regs → List X86.Effect}
    [hns : ∀ pc' rb', X86.SepNoStop (R_post pc' rb')]
    (hcode : prog.code = [])
    (hext : ∀ pc, prog.externAt? pc = none)
    (halw_step : AlwaysPureStepPreserved prog tid always)
    (hpre_eq : rw.preFrag = rw.postFrag s0.mem)
    (hrun : s0.status = .Running)
    (hpc : s0.rip = entryPc)
    (hva : ∀ a : BitVec 64, (s0.mem.perm a).mapped = true → a.toNat < X86_USER_VA_LIMIT.toNat)
    (hsig : (s0.os.sigPending &&& ~~~s0.os.sigMask) = 0#64 ∧
            (s0.os.sigPending &&& ~~~AsmCore.SIGABRT_MASK) = 0#64 ∧ s0.os.rlimits = {})
    (hd : h_pre.Disjoint h_frame)
    (hm : (h_pre.union h_frame).Matches s0.mem)
    (hfrozen : ∀ a, frozenDom a = true →
      (s0.mem.perm a = some AsmCore.Perm.rx ∨ s0.mem.perm a = some AsmCore.Perm.ro) ∧
      s0.mem.isLazyFree a = false)
    (hctx : X86.Entails (X86.memPool s0.mem frozenDom) (X86.bupd ctx))
    (hpre : X86.GroundHoldsAt s0 h_pre P_pre)
    (hreach :
      X86.ReachesEff Program.noSyscalls (fun _ _ => False) entryPc
        (X86.sepConj ctx (X86.sepConj (X86.regsOwn (X86Regs.ofState s0))
          (X86.sepConj P_pre (X86.sepConj X86.ctUnboundedCtx (X86.ctTraceOwn [])))))
        (fun pc' => X86.sepExists fun rb' =>
          X86.sepConj (X86.pure (P_reg pc' rb'))
            (X86.sepConj (X86.regsOwn rb')
              (X86.sepConj (R_post pc' rb') (X86.ctTraceOwn (ctPost pc' rb'))))))
    (hloc_all : ∀ s, s.status = .Running →
      ¬ (∃ h_post : AtomSep.GroundHeap,
          s.status = .Running ∧
          P_reg s.rip (X86Regs.ofState s) ∧
          h_post.Disjoint h_frame ∧
          (h_post.union h_frame).Matches s.mem ∧
          X86.GroundHoldsAt s h_post (R_post s.rip (X86Regs.ofState s))) →
      ∃ inst len, X86.fetchInst s.mem s.rip = some (inst, len) ∧
        PureSeqStepLocal cpuPre rw ro s inst len)
    (hcont : ∀ sf : X86.State,
      sf.status = .Running →
      P_reg sf.rip (X86Regs.ofState sf) →
      (∃ h_post : AtomSep.GroundHeap,
        h_post.Disjoint h_frame ∧
        (h_post.union h_frame).Matches sf.mem ∧
        X86.GroundHoldsAt sf h_post (R_post sf.rip (X86Regs.ofState sf))) →
      sf.fsBase = s0.fsBase →
      sf.gsBase = s0.gsBase →
      iprop(regsOwnAt (Extra := Extra) tid (X86Regs.ofState sf) ∗
            fsBaseOwnAt tid dqFs s0.fsBase ∗
            gsBaseOwnAt tid s0.gsBase ∗
            rw.postProp sf.mem ∗
            ro.prop ∗
            F) ⊢
        wpStop prog stop tid E sf.rip always cpuPre) :
    iprop(regsOwnAt (Extra := Extra) tid (X86Regs.ofState s0) ∗
          fsBaseOwnAt tid dqFs s0.fsBase ∗
          gsBaseOwnAt tid s0.gsBase ∗
          rw.preProp ∗
          ro.prop ∗
          F) ⊢
      wpStop prog stop tid E entryPc always cpuPre := by
  have htrace := X86.ReachesEff.ground_adequacy_stepReachesTrace
    hrun hpc hva hsig hd hm hfrozen hctx hpre hreach
  have hsr : X86.StepReaches Program.noSyscalls
      (fun sf => ∃ h_post : AtomSep.GroundHeap,
        sf.status = .Running ∧
        P_reg sf.rip (X86Regs.ofState sf) ∧
        h_post.Disjoint h_frame ∧
        (h_post.union h_frame).Matches sf.mem ∧
        X86.GroundHoldsAt sf h_post (R_post sf.rip (X86Regs.ofState sf))) s0 :=
    stepReaches_of_stepReachesTrace htrace fun _ _ ⟨h_post, h1, h2, h3, h4, h5, _⟩ =>
      ⟨h_post, h1, h2, h3, h4, h5⟩
  rw [← hpc]
  exact wpStop_of_pure_reaches hcode hext halw_step hpre_eq hsr hloc_all fun sf hpost hfs hgs => by
    rcases hpost with ⟨h_post, h1, h2, h3, h4, h5⟩
    exact hcont sf h1 h2 ⟨h_post, h3, h4, h5⟩ hfs hgs

/-! ## 4. Private End-to-End Smoke Test (`CALL rel32` + `RET` with Frame & Invariant) -/

private theorem smoke_call_ret_with_invariant {Extra : ExtraGF}
    {stop : MtState → List X86.Effect → Prop} {cpuPre : CpuProfile → Prop}
    {tid : Tid} {E : CoPset} {N : Namespace}
    {I R_frame : X86MtIPropFor Extra}
    {rb : X86Regs} {dst src : BitVec 64} {rwBs roBs : List (BitVec 8)}
    (hsp16 : (rb.readReg64 .rsp).toNat % 16 = 0)
    (hdf : rb.rflags.df = false)
    (hafter : ∀ rb' : X86Regs,
      rb'.readReg64 .rsp = rb.readReg64 .rsp →
      iprop(inv (Extra := Extra) N I ∗ R_frame ∗
            codeBytes 0x1000#64 [0xE8#8, 0xFB#8, 0x0F#8, 0x00#8, 0x00#8] ∗
            codeBytes 0x2000#64 [0xC3#8] ∗
            regsOwnAt tid rb' ∗
            ptsTo64 (rb.readReg64 .rsp - 8#64) (.own 1) 0x1005#64 ∗
            ptsToUninit (rb.readReg64 .rsp - 8#64 - 16#64) 16 ∗
            ptsToBytes dst (.own 1) rwBs ∗
            ptsToBytes src (.own (Qp.half 1)) roBs) ⊢
        wpStop Program.pureMem stop tid E 0x1005#64 (fun _ _ => True) cpuPre) :
    iprop(inv (Extra := Extra) N I ∗ R_frame ∗
          codeBytes 0x1000#64 [0xE8#8, 0xFB#8, 0x0F#8, 0x00#8, 0x00#8] ∗
          codeBytes 0x2000#64 [0xC3#8] ∗
          regsOwnAt tid rb ∗
          ptsToUninit (rb.readReg64 .rsp - 8#64) 8 ∗
          ptsToUninit (rb.readReg64 .rsp - 8#64 - 16#64) 16 ∗
          ptsToBytes dst (.own 1) rwBs ∗
          ptsToBytes src (.own (Qp.half 1)) roBs) ⊢
      wpStop Program.pureMem stop tid E 0x1000#64 (fun _ _ => True) cpuPre := by
  let callBs : List (BitVec 8) := [0xE8#8, 0xFB#8, 0x0F#8, 0x00#8, 0x00#8]
  have hdec : X86.decode callBs = some (.callRel 0x0FFB#64, 5) := by decide
  let spec : SeqFnSpec Extra := {
    stackNeed := 0
    pre := fun _ => iprop(ptsToBytes dst (.own 1) rwBs ∗ ptsToBytes src (.own (Qp.half 1)) roBs)
    post := fun _ _ => iprop(ptsToBytes dst (.own 1) rwBs ∗ ptsToBytes src (.own (Qp.half 1)) roBs)
    regPost := fun rb0 rb1 => rb1.readReg64 .rsp = rb0.readReg64 .rsp + 8#64
  }
  have hfn : SeqFnSpecAt Program.pureMem 0x2000#64 (codeBytes 0x2000#64 [0xC3#8]) spec := by
    intro tid' rb0 retAddr cap _ _ _
    have hstep := SeqReaches.step_ret (Extra := Extra) (prog := Program.pureMem)
      (tid := tid') (pc := 0x2000#64) (retAddr := retAddr) (dq := .own 1) (rb := rb0) rfl rfl
    have hfr := SeqReaches.frame
      iprop(ptsToUninit (rb0.readReg64 .rsp - BitVec.ofNat 64 cap) cap ∗ spec.pre rb0) hstep
    refine SeqReaches.conseq (entails_of_eq (by dsimp only [spec]; ac_rfl)) (fun pc' => ?_) hfr
    let rbRet := rb0.writeReg64 .rsp (rb0.readReg64 .rsp + 8#64)
    refine (entails_of_eq (by dsimp only [spec, rbRet]; ac_rfl) : _ ⊢ iprop(⌜pc' = retAddr⌝ ∗
        (codeBytes 0x2000#64 [0xC3#8] ∗ regsOwnAt tid' rbRet ∗
         ptsTo64 (rb0.readReg64 .rsp) (.own 1) retAddr ∗
         ptsToUninit (rb0.readReg64 .rsp - BitVec.ofNat 64 cap) cap ∗
         spec.post rb0 rbRet))).trans ?_
    refine Iris.BI.sep_mono .rfl ?_
    have hrp : spec.regPost rb0 rbRet := rfl
    exact (sep_pure_intro_l hrp .rfl).trans
      (Iris.BI.exists_intro (Ψ := fun rb' => iprop(
        ⌜spec.regPost rb0 rb'⌝ ∗ codeBytes 0x2000#64 [0xC3#8] ∗
        regsOwnAt tid' rb' ∗ ptsTo64 (rb0.readReg64 .rsp) (.own 1) retAddr ∗
        ptsToUninit (rb0.readReg64 .rsp - BitVec.ofNat 64 cap) cap ∗
        spec.post rb0 rb')) rbRet)
  have hcall := hfn.call_rel_uninit
    (stop := stop) (always := fun _ _ => True) (cpuPre := cpuPre) (tid := tid) (E := E)
    (pc := 0x1000#64) (disp := 0x0FFB#64) (bs := callBs) (rb := rb) (cap := 16)
    (F := iprop(inv (Extra := Extra) N I ∗ R_frame))
    rfl rfl (by decide) (by decide) hdec (by decide) hsp16 hdf (Nat.zero_le 16)
    (alwaysPureStepPreserved_true Program.pureMem tid)
    (fun rb' hrsp => by
      have hrsp_eq : rb'.readReg64 .rsp = rb.readReg64 .rsp := by
        have h1 : rb'.readReg64 .rsp = (rb.readReg64 .rsp - 8#64) + 8#64 := hrsp
        rw [h1]; bv_omega
      dsimp only [spec, callBs] at *
      rw [show (0x1000#64 : BitVec 64) + BitVec.ofNat 64 ([0xE8#8, 0xFB#8, 0x0F#8, 0x00#8, 0x00#8] : List (BitVec 8)).length = 0x1005#64 from rfl]
      exact (entails_of_eq (by ac_rfl)).trans (hafter rb' hrsp_eq))
  dsimp only [spec, callBs] at hcall
  exact (entails_of_eq (by ac_rfl)).trans hcall

end X86.Concurrent


