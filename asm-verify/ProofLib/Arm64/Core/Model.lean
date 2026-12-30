/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Core.World
public import ProofLib.Arm64.Core.VaSlots
public import ProofLib.Core.ModelCore
public import ProofLib.Arm64.Process.MtCompat
public import Iris.BI.DerivedLaws
import ProofLib.Core.LinuxMemHelpers

/-!
# Operational Execution Anchor, Step Soundness, & Adequacy (`ProofLib.Core.Model`)

- **Layer / Role**: Internal engine model (`ProofLib:Proof`, imported **privately** by
  `ProofLib.Logic.Core` and forbidden everywhere else by `tcb-map`).
- **Purpose**: Specializes the ISA-neutral execution model (`ProofLib.Core.ModelCore`) to
  AArch64 (`singleArm64Machine`, `arm64LinuxCpuView`, `arm64ModelArch`) and proves the AArch64-specific
  operational step rules:
  1. `Program.pureMem` stepping laws (`step_pureMem_non_svc_eq`, `step_pureMem_svc_iff`,
     `step_pureMem_exists_of_running`) and `arm64MachineOpLaws` / `arm64ModelArch`.
  2. Backward-compatible specializations of `SafeRun`, `SafeRunOr`, `SafeRunTrace`, `ExecAtRaw`,
     `ReachesRaw`, byte-level `Memory` lemmas, initial memory pool, adequacy, excused-stop,
     divergence, and partial-loop rules delegating to `ProofLib.Core.ModelCore`.
  3. AArch64 instruction and `SVC #0` invariant preservation (`UserVaMapped`, `SigStateInv`) and
     primitive step soundness rules for `execInstPure`, `TPIDR_EL0`, and Linux AArch64 syscalls.
-/

@[expose] public section

local stepindex Nat

namespace AtomSep

open Arm64 Arm64.Process

/-! ## Pure `bupd` Elimination in `UPred WorldUR` -/

/-- Soundness of the basic update modality on pure propositions in `UPred WorldUR`. -/
theorem bupd_pure_elim {φ : Prop} :
    (|==> (⌜φ⌝ : Iris.UPred WorldUR)) ⊢ ⌜φ⌝ :=
  bupd_pure_elim_core

theorem pure_sep_intro_l {φ : Prop} {P Q : Iris.UPred WorldUR} (hφ : φ) (h : P ⊢ Q) :
    P ⊢ iprop(⌜φ⌝ ∗ Q) :=
  pure_sep_intro_l_core hφ h

theorem pure_sep_elim_l {φ : Prop} {Q R : Iris.UPred WorldUR} (h : φ → (Q ⊢ R)) :
    iprop(⌜φ⌝ ∗ Q) ⊢ R :=
  pure_sep_elim_l_core h

theorem assert_pure_l {φ : Prop} {P : Iris.UPred WorldUR} (h : P ⊢ ⌜φ⌝) :
    P ⊢ iprop(⌜φ⌝ ∗ P) :=
  assert_pure_l_core h

private theorem sep_elim_l {P Q : Iris.UPred WorldUR} : iprop(P ∗ Q) ⊢ P :=
  sep_elim_l_core

private theorem sep_elim_r {P Q : Iris.UPred WorldUR} : iprop(P ∗ Q) ⊢ Q :=
  sep_elim_r_core

/-! ## Stepping Properties of `Program.pureMem` & Inductive Demonic Safety (`SafeRun`) -/

theorem step_status_running {prog : Program} {s s' : State} (h : Step prog s s') :
    s.status = .Running := by
  cases h <;> assumption

theorem execInstCore_eq_det {inst : Instr} {s : State} (hdet : inst.isDetPure = true) :
    execInstCore inst s = .det (execInstPure inst s) := by
  cases inst with
  | sve op =>
    cases op <;> first | rfl | (simp [Arm64.Instr.isDetPure] at hdet)
  | sysReg isRead sysreg rt =>
    cases isRead
    · by_cases hsr : sysreg = 0x5a20#15
      · subst hsr; simp [Arm64.Instr.isDetPure] at hdet
      · simp [execInstCore]
    · rfl
  | _ => rfl

theorem execInst_eq_det {inst : Instr} {s : State}
    (hmov : s.sve.pendingMovprfx = none) (hdet : inst.isDetPure = true) :
    execInst inst s = .det (execInstPure inst s) := by
  unfold execInst
  rw [hmov]
  exact execInstCore_eq_det hdet

theorem execInstCore_total (inst : Instr) (s : State) :
    ∃ s', (execInstCore inst s).Rel s' := by
  cases inst with
  | sve op =>
    cases op with
    | wrffr pn =>
      dsimp only [execInstCore]
      by_cases hsve : (!s.cpu.sve) = true
      · simp only [hsve, ↓reduceIte, ExecResult.Rel]; exact ⟨_, rfl⟩
      · simp only [hsve, Bool.false_eq_true, ↓reduceIte]
        by_cases hm : Sve.isMonotonicPred (s.readPReg pn) = true
        · simp only [hm, ↓reduceIte, ExecResult.Rel]; exact ⟨_, rfl⟩
        · simp only [hm, Bool.false_eq_true, ↓reduceIte, ExecResult.Rel]; exact ⟨_, s.sve.ffr, rfl⟩
    | _ => exact ⟨_, rfl⟩
  | sysReg _ _ _ => exact ⟨_, rfl⟩
  | _ => exact ⟨_, rfl⟩

theorem execInst_total (inst : Instr) (s : State) :
    ∃ s', (execInst inst s).Rel s' := by
  unfold execInst
  cases s.sve.pendingMovprfx with
  | none => exact execInstCore_total inst s
  | some mp =>
    dsimp only []
    by_cases hv : Sve.isValidMovprfxTarget mp inst = true
    · simp only [hv, ↓reduceIte]; exact execInstCore_total inst _
    · simp only [hv, Bool.false_eq_true, ↓reduceIte, ExecResult.Rel]; exact ⟨_, rfl⟩

/-- Every deterministic non-`SVC #0` instruction step under `Program.pureMem` (when no
    `MOVPRFX` prefix is pending) equals `execInstPure inst s`. -/
theorem step_pureMem_non_svc_eq {s s' : State} {inst : Instr}
    (hfetch : Program.pureMem.fetchState s = some inst)
    (h_not_svc : inst ≠ .system false 0#16)
    (hmov : s.sve.pendingMovprfx = none)
    (hstep : Step Program.pureMem s s')
    (hdet : inst.isDetPure = true := by rfl) :
    s' = execInstPure inst s := by
  cases hstep with
  | exec _ hf _ hrel =>
    rw [hfetch] at hf
    injection hf with heq
    subst heq
    rw [execInst_eq_det hmov hdet] at hrel
    exact hrel
  | exec_svc _ hf _ _ =>
    rw [hfetch] at hf
    injection hf with heq
    exact absurd heq h_not_svc
  | exec_svc_movprfx _ hf _ =>
    rw [hfetch] at hf
    injection hf with heq
    exact absurd heq h_not_svc
  | halt_unmapped _ hf =>
    rw [hfetch] at hf
    cases hf

/-- At a running state fetching `SVC #0` with no pending `MOVPRFX`, `Step Program.pureMem s s'`
    holds iff `evalSvcRel Syscall.standard s s'`. -/
theorem step_pureMem_svc_iff {s s' : State}
    (hrun : s.status = .Running)
    (hfetch : Program.pureMem.fetchState s = some (.system false 0#16))
    (hmov : s.sve.pendingMovprfx = none) :
    Step Program.pureMem s s' ↔ evalSvcRel Syscall.standard s s' := by
  constructor
  · intro hstep
    cases hstep with
    | exec _ hf h_not_svc _ =>
      rw [hfetch] at hf
      injection hf with heq
      exact absurd heq.symm h_not_svc
    | exec_svc _ _ _ hsvc => exact hsvc
    | exec_svc_movprfx _ _ hsome =>
      rw [hmov] at hsome; cases hsome
    | halt_unmapped _ hf =>
      rw [hfetch] at hf
      cases hf
  · intro hsvc
    exact Step.exec_svc hrun hfetch hmov hsvc

private theorem syscallRel_ofFn_total (f : State → State) (s : State) :
    ∃ sRaw, SvcRel.ofFn f s sRaw :=
  ⟨f s, rfl⟩

private theorem ite_exists {c : Prop} [inst : Decidable c] {P Q : State → Prop}
    (hp : ∃ s', P s') (hq : ∃ s', Q s') : ∃ s', if c then P s' else Q s' := by
  cases inst
  · exact hq
  · exact hp

private theorem execMmapRel_total (s : State) : ∃ sRaw, execMmapRel s sRaw := by
  unfold execMmapRel AsmCore.execMmapRel
  dsimp only [arm64Abi, arm64Args]
  rw [show (BitVec.ofNat 64 USER_VA_LIMIT).toNat = USER_VA_LIMIT from rfl]
  apply ite_exists; · exact ⟨_, rfl⟩
  apply ite_exists; · exact ⟨_, rfl⟩
  apply ite_exists; · exact ⟨_, rfl⟩
  apply ite_exists
  · repeat (first | apply ite_exists | exact ⟨_, rfl⟩ | exact ⟨_, Or.inl rfl⟩)
  · apply ite_exists
    · repeat (first | apply ite_exists | exact ⟨_, rfl⟩)
    · by_cases h : ∃ base, ValidMmapAddr s.mem base (Arm64.pageAlignUp (s.readReg64 Reg.x1).toNat)
      · obtain ⟨base, hbase⟩ := h
        exact ⟨_, Or.inl ⟨base, hbase, rfl⟩⟩
      · exact ⟨_, Or.inr ⟨h, rfl⟩⟩

private theorem execMremapRel_total (s : State) : ∃ sRaw, execMremapRel s sRaw := by
  unfold execMremapRel AsmCore.execMremapRel
  dsimp only [arm64Abi, arm64Args]
  apply ite_exists; · exact ⟨_, rfl⟩
  apply ite_exists; · exact ⟨_, rfl⟩
  apply ite_exists; · exact ⟨_, rfl⟩
  exact ⟨_, Or.inl rfl⟩

private theorem execGetrandomRel_total (s : State) : ∃ sRaw, execGetrandomRel s sRaw := by
  unfold execGetrandomRel AsmCore.execGetrandomRel
  dsimp only [arm64Abi, arm64Args]
  apply ite_exists; · exact ⟨_, rfl⟩
  apply ite_exists; · exact ⟨_, rfl⟩
  apply ite_exists
  · exact ite_exists ⟨_, rfl⟩ ⟨_, rfl⟩
  · apply ite_exists
    · exact ite_exists ⟨_, rfl⟩ ⟨_, rfl⟩
    · exact ⟨_, List.replicate (s.readReg64 Reg.x1).toNat 0#8, List.length_replicate, rfl⟩

private theorem execClockGettimeRel_total (s : State) : ∃ sRaw, execClockGettimeRel s sRaw := by
  unfold execClockGettimeRel AsmCore.execClockGettimeRel
  dsimp only [arm64Abi, arm64Args]
  apply ite_exists; · exact ⟨_, rfl⟩
  apply ite_exists; · exact ⟨_, rfl⟩
  apply ite_exists; · exact ite_exists ⟨_, rfl⟩ ⟨_, rfl⟩
  exact ⟨_, ⟨0, 0⟩, rfl⟩

private theorem execSchedGetaffinityRel_total (s : State) :
    ∃ sRaw, execSchedGetaffinityRel s sRaw := by
  unfold execSchedGetaffinityRel AsmCore.execSchedGetaffinityRel
  dsimp only [arm64Abi, arm64Args]
  apply ite_exists; · exact ⟨_, rfl⟩
  by_cases hlt : ((s.readReg64 Reg.x1).truncate 32 * 8#32).toNat < 1
  · exact ⟨_, 1, Nat.le_refl 1, by omega, by simp only [hlt, ↓reduceIte]; rfl⟩
  · exact ⟨_, 1, Nat.le_refl 1, by omega, by simp only [hlt, ↓reduceIte]; exact Or.inl rfl⟩

private theorem ite_exists_ctx {c : Prop} [inst : Decidable c] {P Q : State → Prop}
    (hp : c → ∃ s', P s') (hq : ¬c → ∃ s', Q s') : ∃ s', if c then P s' else Q s' := by
  cases inst with
  | isTrue hc => exact hp hc
  | isFalse hc => exact hq hc

private theorem execReadRel_total (s : State) : ∃ sRaw, execReadRel s sRaw := by
  unfold execReadRel AsmCore.execReadRel AsmCore.execDevUrandomReadRel
  dsimp only [arm64Abi, arm64Args]
  cases s.os.fs.lookupFd ((s.readReg64 Reg.x0).truncate 32) with
  | errno _ => exact ⟨_, rfl⟩
  | trap _ => exact ⟨_, rfl⟩
  | ok p =>
    rcases p with ⟨_, desc⟩
    dsimp only []
    repeat (first
      | apply ite_exists
      | exact ⟨_, rfl⟩
      | exact ⟨_, List.replicate _ 0#8, List.length_replicate, rfl⟩)

private theorem execPread64Rel_total (s : State) : ∃ sRaw, execPread64Rel s sRaw := by
  unfold execPread64Rel AsmCore.execPread64Rel
  dsimp only [arm64Abi, arm64Args]
  apply ite_exists; · exact ⟨_, rfl⟩
  cases s.os.fs.lookupFd ((s.readReg64 Reg.x0).truncate 32) with
  | errno _ => exact ⟨_, rfl⟩
  | trap _ => exact ⟨_, rfl⟩
  | ok p =>
    rcases p with ⟨fd, desc⟩
    dsimp only []
    apply ite_exists; · exact ⟨_, rfl⟩
    apply ite_exists; · exact ⟨_, rfl⟩
    apply ite_exists
    · cases s.os.fs.stdioKindOf fd desc <;>
        first | exact ⟨_, rfl⟩ | exact ite_exists ⟨_, rfl⟩ ⟨_, rfl⟩
    repeat (first
      | apply ite_exists
      | exact ⟨_, rfl⟩
      | exact ⟨_, List.replicate _ 0#8, List.length_replicate, rfl⟩
      | split)

private theorem execReadlinkatRel_total (s : State) : ∃ sRaw, execReadlinkatRel s sRaw := by
  unfold execReadlinkatRel AsmCore.execReadlinkatRel
  dsimp only [arm64Abi, arm64Args]
  apply ite_exists; · exact ⟨_, rfl⟩
  cases readCString s.mem (s.readReg64 Reg.x1) with
  | errno _ => exact ⟨_, rfl⟩
  | trap _ => exact ⟨_, rfl⟩
  | ok _ =>
    dsimp only []
    cases resolveAtPath s.os.fs ((s.readReg64 Reg.x0).truncate 32) _ false false false false false true with
    | errno _ => exact ⟨_, rfl⟩
    | trap _ => exact ⟨_, rfl⟩
    | ok res =>
      rcases res with ⟨_, _, target?⟩
      cases target? with
      | none => exact ⟨_, rfl⟩
      | some targetIno =>
        dsimp only []
        cases s.os.fs.tree.inodes targetIno with
        | none => exact ⟨_, rfl⟩
        | some inode =>
          dsimp only []
          cases inode.content with
          | symlink _ => repeat (first | apply ite_exists | exact ⟨_, rfl⟩)
          | opaqueSymlink _ =>
            apply ite_exists
            · exact ite_exists ⟨_, rfl⟩ ⟨_, rfl⟩
            · exact ⟨_, List.replicate _ 1#8, List.length_replicate,
                fun h => absurd (List.eq_of_mem_replicate h) (by decide), rfl⟩
          | _ => exact ⟨_, rfl⟩

private theorem validPollRevents_exists_of_allRelOk (fs : FsState) (mem : Memory)
    (ufds : BitVec 64) :
    ∀ (nfds : Nat),
      ((List.range nfds).all fun i =>
        let entry := ufds + BitVec.ofNat 64 (i * 8)
        let fd := mem.read32 entry
        let events := mem.read16 (entry + 4#64)
        if fd.slt 0#32 then true
        else
          match fs.fds (fd.zeroExtend 64) with
          | none => !decide (fd.toNat < 3) || fs.isStdioClosed fd.toNat
          | some desc =>
            match desc.kind with
            | .oPath => true
            | .socket sock =>
              sock.isPollable &&
                (events &&& ~~~(POLLIN ||| POLLOUT ||| POLLERR ||| POLLHUP)) == 0#16
            | _ => false) = true →
      ∃ revs : List (BitVec 16), revs.length = nfds ∧ ValidPollRevents fs ufds mem revs := by
  intro nfds
  induction nfds generalizing ufds with
  | zero => intro _; exact ⟨[], rfl, trivial⟩
  | succ n ih =>
    intro hall
    have h0 := List.all_eq_true.mp hall 0 (List.mem_range.mpr (Nat.zero_lt_succ n))
    have hrest : ((List.range n).all fun i =>
        let entry := (ufds + 8#64) + BitVec.ofNat 64 (i * 8)
        let fd := mem.read32 entry
        let events := mem.read16 (entry + 4#64)
        if fd.slt 0#32 then true
        else
          match fs.fds (fd.zeroExtend 64) with
          | none => !decide (fd.toNat < 3) || fs.isStdioClosed fd.toNat
          | some desc =>
            match desc.kind with
            | .oPath => true
            | .socket sock =>
              sock.isPollable &&
                (events &&& ~~~(POLLIN ||| POLLOUT ||| POLLERR ||| POLLHUP)) == 0#16
            | _ => false) = true := by
      apply List.all_eq_true.mpr
      intro i hi
      have hi' := List.all_eq_true.mp hall (i + 1)
        (List.mem_range.mpr (Nat.succ_lt_succ (List.mem_range.mp hi)))
      have haddr : (ufds + 8#64) + BitVec.ofNat 64 (i * 8) = ufds + BitVec.ofNat 64 ((i + 1) * 8) := by
        change (ufds + BitVec.ofNat 64 8) + BitVec.ofNat 64 (i * 8) = _
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        congr 2; omega
      rw [haddr]
      exact hi'
    obtain ⟨revs, hlen, hval⟩ := ih (ufds + 8#64) hrest
    have haddr0 : ufds + BitVec.ofNat 64 (0 * 8) = ufds := by simp
    rw [haddr0] at h0
    dsimp only at h0
    by_cases hneg : (mem.read32 ufds).slt 0#32 = true
    · exact ⟨0#16 :: revs, by simp [hlen], by simp [ValidPollRevents, hneg, hval]⟩
    · simp only [hneg, Bool.false_eq_true, ↓reduceIte] at h0
      cases hfd : fs.fds ((mem.read32 ufds).zeroExtend 64) with
      | none =>
        rw [hfd] at h0
        have hok : (!decide ((mem.read32 ufds).toNat < 3) || fs.isStdioClosed (mem.read32 ufds).toNat) = true := h0
        have hcl : ((mem.read32 ufds).toNat < 3 → fs.isStdioClosed (mem.read32 ufds).toNat = true) := by
          intro hlt
          rw [decide_eq_true hlt] at hok
          simpa using hok
        refine ⟨POLLNVAL :: revs, by simp [hlen], ?_, hval⟩
        simp only [hneg, Bool.false_eq_true, ↓reduceIte, hfd]
        exact ⟨hcl, trivial⟩
      | some desc =>
        rw [hfd] at h0
        dsimp only [] at h0
        cases hk : desc.kind with
        | oPath =>
          exact ⟨POLLNVAL :: revs, by simp [hlen], by simp [ValidPollRevents, hneg, hfd, hk, hval]⟩
        | socket sock =>
          rw [hk] at h0
          dsimp only [] at h0
          have hpoll : sock.isPollable = true := (Bool.and_eq_true _ _).mp h0 |>.1
          exact ⟨0#16 :: revs, by simp [hlen], by
            simp only [ValidPollRevents, hneg, Bool.false_eq_true, ↓reduceIte, hfd, hk, hpoll,
              BitVec.zero_and, true_and, hval]⟩
        | _ => rw [hk] at h0; dsimp only [] at h0; cases h0

private theorem execPpollRel_total (s : State) : ∃ sRaw, execPpollRel s sRaw := by
  unfold execPpollRel AsmCore.execPpollRel
  dsimp only [arm64Abi, arm64Args]
  have hfinishTsp : ∀ (tvSec tvNsec : BitVec 64) (isZeroTimeout : Bool)
      (m1 : Memory) (ret : BitVec 64),
      (!tvSec.slt 0#64) = true → (!tvNsec.slt 0#64) = true → tvNsec.toNat < NSEC_PER_SEC →
      ∃ sRaw,
        let tsp := s.readReg64 Reg.x2
        if tsp == 0#64 || isZeroTimeout then
          sRaw = applySyscallResult s (AsmCore.SyscallResult.retVal m1 s.os ret)
        else if !s.mem.canWrite tsp 16 then
          if !s.mem.canWrite tsp 1 then
            sRaw = applySyscallResult s (AsmCore.SyscallResult.retVal m1 s.os ret)
          else
            sRaw = applySyscallResult s (AsmCore.SyscallResult.trap s.mem s.os "unmodeled ppoll partial tsp writeback fault")
        else
          ∃ remSec remNsec : BitVec 64,
            !remSec.slt 0#64 ∧ !remNsec.slt 0#64 ∧ remNsec.toNat < NSEC_PER_SEC ∧
            (remSec.slt tvSec ∨ (remSec = tvSec ∧ !tvNsec.slt remNsec)) ∧
            sRaw = applySyscallResult s (AsmCore.SyscallResult.retVal
              (m1.writeBytes tsp (leBytes64 remSec ++ leBytes64 remNsec)) s.os ret) := by
    intro tvSec tvNsec isZeroTimeout m1 ret hsec hnsec hlt
    dsimp only []
    apply ite_exists; · exact ⟨_, rfl⟩
    apply ite_exists; · exact ite_exists ⟨_, rfl⟩ ⟨_, rfl⟩
    exact ⟨_, tvSec, tvNsec, hsec, hnsec, hlt, Or.inr ⟨rfl, by simp [BitVec.slt]⟩, rfl⟩
  have hcheck : ∀ (tvSec tvNsec : BitVec 64) (isZeroTimeout : Bool),
      (!tvSec.slt 0#64) = true → (!tvNsec.slt 0#64) = true → tvNsec.toNat < NSEC_PER_SEC →
      ∃ sRaw,
        let ufds := s.readReg64 Reg.x0
        let nfds := ((s.readReg64 Reg.x1).truncate 32).toNat
        let tsp := s.readReg64 Reg.x2
        let sigmask := s.readReg64 Reg.x3
        let sigsetsize := s.readReg64 Reg.x4
        let vaLim := (BitVec.ofNat 64 USER_VA_LIMIT).toNat
        let finishTsp (tvSec tvNsec : BitVec 64) (isZeroTimeout : Bool)
            (m1 : Memory) (ret : BitVec 64) : Prop :=
          if tsp == 0#64 || isZeroTimeout then
            sRaw = applySyscallResult s (AsmCore.SyscallResult.retVal m1 s.os ret)
          else if !s.mem.canWrite tsp 16 then
            if !s.mem.canWrite tsp 1 then
              sRaw = applySyscallResult s (AsmCore.SyscallResult.retVal m1 s.os ret)
            else
              sRaw = applySyscallResult s (AsmCore.SyscallResult.trap s.mem s.os "unmodeled ppoll partial tsp writeback fault")
          else
            ∃ remSec remNsec : BitVec 64,
              !remSec.slt 0#64 ∧ !remNsec.slt 0#64 ∧ remNsec.toNat < NSEC_PER_SEC ∧
              (remSec.slt tvSec ∨ (remSec = tvSec ∧ !tvNsec.slt remNsec)) ∧
              sRaw = applySyscallResult s (AsmCore.SyscallResult.retVal
                (m1.writeBytes tsp (leBytes64 remSec ++ leBytes64 remNsec)) s.os ret)
        if sigmask != 0#64 && sigsetsize != 8#64 then
          sRaw = applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os (-EINVAL))
        else if sigmask != 0#64 then
          if !decide (sigmask.toNat + 8 ≤ 2 ^ 64) || !s.mem.allPerm (·.r) sigmask 8 then
            sRaw = applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os EFAULT_RET)
          else
            sRaw = applySyscallResult s (AsmCore.SyscallResult.trap s.mem s.os "unmodeled ppoll (non-null sigmask)")
        else if nfds > FsState.maxOpenFds then
          finishTsp tvSec tvNsec isZeroTimeout s.mem (-EINVAL)
        else if nfds == 0 then
          if !decide (ufds.toNat ≤ vaLim) then
            finishTsp tvSec tvNsec isZeroTimeout s.mem EFAULT_RET
          else if isZeroTimeout then
            sRaw = applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os 0#64)
          else if tsp == 0#64 then
            sRaw = applySyscallResult s (AsmCore.SyscallResult.trap s.mem s.os "unmodeled ppoll (null timeout)")
          else
            finishTsp tvSec tvNsec false s.mem 0#64 ∨
            finishTsp tvSec tvNsec false s.mem (-EINTR)
        else if !decide (ufds.toNat + nfds * 8 ≤ 2 ^ 64) || !s.mem.allPerm (·.r) ufds (nfds * 8) then
          finishTsp tvSec tvNsec isZeroTimeout s.mem EFAULT_RET
        else if !s.mem.canRead ufds (nfds * 8) then
          sRaw = applySyscallResult s (AsmCore.SyscallResult.trap s.mem s.os "ppoll ufds in lazy-free memory")
        else
          let runRel : Prop :=
            let allRelOk := (List.range nfds).all fun i =>
              let entry := ufds + BitVec.ofNat 64 (i * 8)
              let fd := s.mem.read32 entry
              let events := s.mem.read16 (entry + 4#64)
              if fd.slt 0#32 then true
              else
                match s.os.fs.fds (fd.zeroExtend 64) with
                | none => !decide (fd.toNat < 3) || s.os.fs.isStdioClosed fd.toNat
                | some desc =>
                  match desc.kind with
                  | .oPath => true
                  | .socket sock =>
                    sock.isPollable &&
                      (events &&& ~~~(POLLIN ||| POLLOUT ||| POLLERR ||| POLLHUP)) == 0#16
                  | _ => false
            let hasPollableSock := (List.range nfds).any fun i =>
              let fd := s.mem.read32 (ufds + BitVec.ofNat 64 (i * 8))
              if fd.slt 0#32 then false
              else
                match s.os.fs.fds (fd.zeroExtend 64) with
                | some desc =>
                  match desc.kind with
                  | .socket sock => sock.isPollable
                  | _ => false
                | none => false
            if allRelOk && hasPollableSock then
              if !allPpollReventsWritable s.mem ufds nfds then
                if !anyPpollReventsWritable s.mem ufds nfds then
                  finishTsp tvSec tvNsec isZeroTimeout s.mem EFAULT_RET
                else
                  sRaw = applySyscallResult s (AsmCore.SyscallResult.trap s.mem s.os "unmodeled ppoll partial revents fault")
              else if isZeroTimeout then
                ∃ revs : List (BitVec 16),
                  revs.length = nfds ∧
                  ValidPollRevents s.os.fs ufds s.mem revs ∧
                  sRaw = applySyscallResult s (AsmCore.SyscallResult.retVal (writePollRevents s.mem ufds revs) s.os
                    (BitVec.ofNat 64 (revs.countP (· != 0#16))))
              else if tsp == 0#64 then
                sRaw = applySyscallResult s (AsmCore.SyscallResult.retVal
                  (writePollRevents s.mem ufds (List.replicate nfds 0#16)) s.os (-EINTR)) ∨
                ∃ revs : List (BitVec 16),
                  revs.length = nfds ∧
                  ValidPollRevents s.os.fs ufds s.mem revs ∧
                  revs.countP (· != 0#16) > 0 ∧
                  sRaw = applySyscallResult s (AsmCore.SyscallResult.retVal (writePollRevents s.mem ufds revs) s.os
                    (BitVec.ofNat 64 (revs.countP (· != 0#16))))
              else
                finishTsp tvSec tvNsec false
                  (writePollRevents s.mem ufds (List.replicate nfds 0#16)) (-EINTR) ∨
                ∃ revs : List (BitVec 16),
                  revs.length = nfds ∧
                  ValidPollRevents s.os.fs ufds s.mem revs ∧
                  finishTsp tvSec tvNsec false (writePollRevents s.mem ufds revs)
                    (BitVec.ofNat 64 (revs.countP (· != 0#16)))
            else if tsp == 0#64 then
              sRaw = applySyscallResult s (AsmCore.SyscallResult.trap s.mem s.os "unmodeled ppoll (null timeout)")
            else if !isZeroTimeout then
              sRaw = applySyscallResult s (AsmCore.SyscallResult.trap s.mem s.os "unmodeled ppoll (non-zero timeout)")
            else
              sRaw = applySyscallResult s (AsmCore.SyscallResult.trap s.mem s.os "unmodeled ppoll")
          if isZeroTimeout then
            match evalPpollEntries s.os.fs s.mem ufds nfds 0 0 with
            | some (m', count) =>
              if !allPpollReventsWritable s.mem ufds nfds then
                if !anyPpollReventsWritable s.mem ufds nfds then
                  sRaw = applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os EFAULT_RET)
                else
                  sRaw = applySyscallResult s (AsmCore.SyscallResult.trap s.mem s.os "unmodeled ppoll partial revents fault")
              else
                sRaw = applySyscallResult s (AsmCore.SyscallResult.retVal m' s.os (BitVec.ofNat 64 count))
            | none => runRel
          else
            runRel := by
    intro tvSec tvNsec isZeroTimeout hsec hnsec hlt
    dsimp only []
    apply ite_exists; · exact ⟨_, rfl⟩
    apply ite_exists; · exact ite_exists ⟨_, rfl⟩ ⟨_, rfl⟩
    apply ite_exists; · exact hfinishTsp tvSec tvNsec isZeroTimeout s.mem (-EINVAL) hsec hnsec hlt
    apply ite_exists
    · apply ite_exists; · exact hfinishTsp tvSec tvNsec isZeroTimeout s.mem EFAULT_RET hsec hnsec hlt
      apply ite_exists; · exact ⟨_, rfl⟩
      apply ite_exists; · exact ⟨_, rfl⟩
      obtain ⟨sRaw, hsRaw⟩ := hfinishTsp tvSec tvNsec false s.mem 0#64 hsec hnsec hlt
      exact ⟨sRaw, Or.inl hsRaw⟩
    apply ite_exists; · exact hfinishTsp tvSec tvNsec isZeroTimeout s.mem EFAULT_RET hsec hnsec hlt
    apply ite_exists; · exact ⟨_, rfl⟩
    have hrunRel : ∃ sRaw,
        let ufds := s.readReg64 Reg.x0
        let nfds := ((s.readReg64 Reg.x1).truncate 32).toNat
        let tsp := s.readReg64 Reg.x2
        let finishTsp (tvSec tvNsec : BitVec 64) (isZeroTimeout : Bool)
            (m1 : Memory) (ret : BitVec 64) : Prop :=
          if tsp == 0#64 || isZeroTimeout then
            sRaw = applySyscallResult s (AsmCore.SyscallResult.retVal m1 s.os ret)
          else if !s.mem.canWrite tsp 16 then
            if !s.mem.canWrite tsp 1 then
              sRaw = applySyscallResult s (AsmCore.SyscallResult.retVal m1 s.os ret)
            else
              sRaw = applySyscallResult s (AsmCore.SyscallResult.trap s.mem s.os "unmodeled ppoll partial tsp writeback fault")
          else
            ∃ remSec remNsec : BitVec 64,
              !remSec.slt 0#64 ∧ !remNsec.slt 0#64 ∧ remNsec.toNat < NSEC_PER_SEC ∧
              (remSec.slt tvSec ∨ (remSec = tvSec ∧ !tvNsec.slt remNsec)) ∧
              sRaw = applySyscallResult s (AsmCore.SyscallResult.retVal
                (m1.writeBytes tsp (leBytes64 remSec ++ leBytes64 remNsec)) s.os ret)
        let allRelOk := (List.range nfds).all fun i =>
          let entry := ufds + BitVec.ofNat 64 (i * 8)
          let fd := s.mem.read32 entry
          let events := s.mem.read16 (entry + 4#64)
          if fd.slt 0#32 then true
          else
            match s.os.fs.fds (fd.zeroExtend 64) with
            | none => !decide (fd.toNat < 3) || s.os.fs.isStdioClosed fd.toNat
            | some desc =>
              match desc.kind with
              | .oPath => true
              | .socket sock =>
                sock.isPollable &&
                  (events &&& ~~~(POLLIN ||| POLLOUT ||| POLLERR ||| POLLHUP)) == 0#16
              | _ => false
        let hasPollableSock := (List.range nfds).any fun i =>
          let fd := s.mem.read32 (ufds + BitVec.ofNat 64 (i * 8))
          if fd.slt 0#32 then false
          else
            match s.os.fs.fds (fd.zeroExtend 64) with
            | some desc =>
              match desc.kind with
              | .socket sock => sock.isPollable
              | _ => false
            | none => false
        if allRelOk && hasPollableSock then
          if !allPpollReventsWritable s.mem ufds nfds then
            if !anyPpollReventsWritable s.mem ufds nfds then
              finishTsp tvSec tvNsec isZeroTimeout s.mem EFAULT_RET
            else
              sRaw = applySyscallResult s (AsmCore.SyscallResult.trap s.mem s.os "unmodeled ppoll partial revents fault")
          else if isZeroTimeout then
            ∃ revs : List (BitVec 16),
              revs.length = nfds ∧
              ValidPollRevents s.os.fs ufds s.mem revs ∧
              sRaw = applySyscallResult s (AsmCore.SyscallResult.retVal (writePollRevents s.mem ufds revs) s.os
                (BitVec.ofNat 64 (revs.countP (· != 0#16))))
          else if tsp == 0#64 then
            sRaw = applySyscallResult s (AsmCore.SyscallResult.retVal
              (writePollRevents s.mem ufds (List.replicate nfds 0#16)) s.os (-EINTR)) ∨
            ∃ revs : List (BitVec 16),
              revs.length = nfds ∧
              ValidPollRevents s.os.fs ufds s.mem revs ∧
              revs.countP (· != 0#16) > 0 ∧
              sRaw = applySyscallResult s (AsmCore.SyscallResult.retVal (writePollRevents s.mem ufds revs) s.os
                (BitVec.ofNat 64 (revs.countP (· != 0#16))))
          else
            finishTsp tvSec tvNsec false
              (writePollRevents s.mem ufds (List.replicate nfds 0#16)) (-EINTR) ∨
            ∃ revs : List (BitVec 16),
              revs.length = nfds ∧
              ValidPollRevents s.os.fs ufds s.mem revs ∧
              finishTsp tvSec tvNsec false (writePollRevents s.mem ufds revs)
                (BitVec.ofNat 64 (revs.countP (· != 0#16)))
        else if tsp == 0#64 then
          sRaw = applySyscallResult s (AsmCore.SyscallResult.trap s.mem s.os "unmodeled ppoll (null timeout)")
        else if !isZeroTimeout then
          sRaw = applySyscallResult s (AsmCore.SyscallResult.trap s.mem s.os "unmodeled ppoll (non-zero timeout)")
        else
          sRaw = applySyscallResult s (AsmCore.SyscallResult.trap s.mem s.os "unmodeled ppoll") := by
      dsimp only []
      refine ite_exists_ctx (fun hcond => ?_) (fun _ => by repeat (first | apply ite_exists | exact ⟨_, rfl⟩))
      apply ite_exists
      · exact ite_exists (hfinishTsp tvSec tvNsec isZeroTimeout s.mem EFAULT_RET hsec hnsec hlt) ⟨_, rfl⟩
      apply ite_exists
      · have hall := (Bool.and_eq_true _ _).mp hcond |>.1
        obtain ⟨revs, hlen, hval⟩ := validPollRevents_exists_of_allRelOk s.os.fs s.mem _ _ hall
        exact ⟨_, revs, hlen, hval, rfl⟩
      · apply ite_exists; · exact ⟨_, Or.inl rfl⟩
        obtain ⟨sRaw, hsRaw⟩ := hfinishTsp tvSec tvNsec false
          (writePollRevents s.mem (s.readReg64 Reg.x0)
            (List.replicate ((s.readReg64 Reg.x1).truncate 32).toNat 0#16))
          (-EINTR) hsec hnsec hlt
        exact ⟨sRaw, Or.inl hsRaw⟩
    apply ite_exists
    · cases evalPpollEntries s.os.fs s.mem (s.readReg64 Reg.x0) ((s.readReg64 Reg.x1).truncate 32).toNat 0 0 with
      | some _ => repeat (first | apply ite_exists | exact ⟨_, rfl⟩)
      | none => exact hrunRel
    · exact hrunRel
  apply ite_exists
  · exact hcheck 0#64 0#64 false (by decide) (by decide) (by decide)
  · cases readTimespec s.mem (s.readReg64 Reg.x2) with
    | errno _ => exact ⟨_, rfl⟩
    | trap _ => exact ⟨_, rfl⟩
    | ok p =>
      rcases p with ⟨tvSec, tvNsec⟩
      refine ite_exists_ctx (fun _ => ⟨_, rfl⟩) fun hnot => ?_
      have hsec : (!tvSec.slt 0#64) = true := by
        cases h : tvSec.slt 0#64
        · rfl
        · exact absurd (by simp [h]) hnot
      have hnsec : (!tvNsec.slt 0#64) = true := by
        cases h : tvNsec.slt 0#64
        · rfl
        · exact absurd (by simp [h]) hnot
      have hlt : tvNsec.toNat < NSEC_PER_SEC :=
        Classical.byContradiction fun hge => hnot (by simp [hge])
      exact hcheck tvSec tvNsec (tvSec == 0#64 && tvNsec == 0#64) hsec hnsec hlt

private theorem execConnectRel_total (s : State) : ∃ sRaw, execConnectRel s sRaw := by
  unfold execConnectRel AsmCore.execConnectRel
  dsimp only [arm64Abi, arm64Args]
  cases s.os.fs.lookupFd ((s.readReg64 Reg.x0).truncate 32) with
  | errno _ => exact ⟨_, rfl⟩
  | trap _ => exact ⟨_, rfl⟩
  | ok p =>
    rcases p with ⟨_, desc⟩
    dsimp only []
    apply ite_exists; · exact ⟨_, rfl⟩
    apply ite_exists; · exact ⟨_, rfl⟩
    apply ite_exists; · exact ⟨_, rfl⟩
    cases desc.kind with
    | socket sock =>
      cases sock with
      | unix _ => exact ⟨_, rfl⟩
      | inet st sockState =>
        dsimp only []
        apply ite_exists; · exact ⟨_, rfl⟩
        apply ite_exists; · exact ⟨_, rfl⟩
        cases st <;> cases sockState <;> try exact ⟨_, rfl⟩
        all_goals (
          apply ite_exists; · exact ⟨_, rfl⟩
          cases decodeSockaddrIn? (s.mem.readBytes (s.readReg64 Reg.x1) 16) with
          | none => exact ⟨_, rfl⟩
          | some _ => exact ⟨_, Or.inl rfl⟩)
    | _ => exact ⟨_, rfl⟩

private theorem execSendtoRel_total (s : State) : ∃ sRaw, execSendtoRel s sRaw := by
  unfold execSendtoRel AsmCore.execSendtoRel
  dsimp only [arm64Abi, arm64Args]
  have hdoSend : ∀ (st : SocketType), ∃ sRaw,
      let buf := s.readReg64 Reg.x1
      let len' := min (s.readReg64 Reg.x2).toNat MAX_RW_COUNT
      let flags := (s.readReg64 Reg.x3).truncate 32
      let epipeRes : _root_.AsmCore.SyscallResult :=
        if (flags &&& MSG_NOSIGNAL) != 0#32 then
          _root_.AsmCore.SyscallResult.retVal s.mem s.os (-EPIPE)
        else
          let blocked := (s.os.sigMask &&& (1#64 <<< 12)) != 0#64
          let act := s.os.getSigAction 13#32
          if !blocked && act.handler == 1#64 then
            _root_.AsmCore.SyscallResult.retVal s.mem s.os (-EPIPE)
          else if !blocked && act.handler == 0#64 then
            _root_.AsmCore.SyscallResult.halt s.mem s.os (.Signaled 13#7)
          else
            _root_.AsmCore.SyscallResult.trap s.mem s.os "unmodeled blocked or caught SIGPIPE"
      let sendErr : Prop :=
        ∃ e : BitVec 64, (IsSocketErrno e ∨ e = ENOTCONN ∨ e = EMSGSIZE) ∧
          sRaw = applySyscallResult s (if st == .stream && e == EPIPE then epipeRes else _root_.AsmCore.SyscallResult.retVal s.mem s.os (-e))
      if len' > 0 && !s.mem.allPerm (·.r) buf len' then
        if !s.mem.allPerm (·.r) buf 1 || st != .stream then
          sRaw = applySyscallResult s (_root_.AsmCore.SyscallResult.retVal s.mem s.os EFAULT_RET) ∨ sendErr
        else
          sRaw = applySyscallResult s (_root_.AsmCore.SyscallResult.trap s.mem s.os "unmodeled sendto partial-fault short send")
      else if len' > 0 && !s.mem.canRead buf len' then
        sRaw = applySyscallResult s (_root_.AsmCore.SyscallResult.trap s.mem s.os "sendto buf in lazy-free memory")
      else
        ((if st == .stream then
            ∃ n : Nat, (if len' == 0 then n = 0 else 1 ≤ n ∧ n ≤ len') ∧
              sRaw = applySyscallResult s (_root_.AsmCore.SyscallResult.retVal s.mem s.os (BitVec.ofNat 64 n))
          else
            sRaw = applySyscallResult s (_root_.AsmCore.SyscallResult.retVal s.mem s.os (BitVec.ofNat 64 len'))) ∨
         sendErr) := by
    intro st
    dsimp only []
    apply ite_exists; · exact ite_exists ⟨_, Or.inl rfl⟩ ⟨_, rfl⟩
    apply ite_exists; · exact ⟨_, rfl⟩
    cases st with
    | stream =>
      by_cases h0 : (min (s.readReg64 Reg.x2).toNat MAX_RW_COUNT == 0) = true
      · exact ⟨_, Or.inl ⟨0, by simp [h0], rfl⟩⟩
      · have hpos : 1 ≤ min (s.readReg64 Reg.x2).toNat MAX_RW_COUNT := by
          have hne : min (s.readReg64 Reg.x2).toNat MAX_RW_COUNT ≠ 0 := by
            intro heq; exact h0 (by simp [heq])
          omega
        exact ⟨_, Or.inl ⟨1, by simp [h0, hpos], rfl⟩⟩
    | _ => exact ⟨_, Or.inl rfl⟩
  apply ite_exists; · exact ⟨_, rfl⟩
  cases s.os.fs.lookupFd ((s.readReg64 Reg.x0).truncate 32) with
  | errno _ => exact ⟨_, rfl⟩
  | trap _ => exact ⟨_, rfl⟩
  | ok p =>
    rcases p with ⟨_, desc⟩
    dsimp only []
    cases desc.kind with
    | socket sock =>
      dsimp only []
      apply ite_exists; · exact ⟨_, rfl⟩
      apply ite_exists; · exact ⟨_, rfl⟩
      apply ite_exists; · exact ⟨_, rfl⟩
      apply ite_exists; · exact ⟨_, rfl⟩
      cases sock with
      | unix st => exact ite_exists ⟨_, rfl⟩ (hdoSend st)
      | inet st sockState =>
        cases st <;> cases sockState <;> try exact ⟨_, rfl⟩
        · exact hdoSend .stream
        all_goals (
          apply ite_exists; · exact ⟨_, rfl⟩
          apply ite_exists
          · apply ite_exists; · exact ⟨_, rfl⟩
            cases decodeSockaddrInOrUnspec? (s.mem.readBytes (s.readReg64 Reg.x4) 16) with
            | none => exact ⟨_, rfl⟩
            | some _ =>
              apply ite_exists; · exact ⟨_, rfl⟩
              apply ite_exists; · exact ⟨_, ENOTCONN, Or.inr rfl, rfl⟩
              exact hdoSend .dgram
          · first | exact ite_exists ⟨_, ENOTCONN, Or.inr rfl, rfl⟩ (hdoSend .dgram) | exact ⟨_, rfl⟩)
    | _ => exact ⟨_, rfl⟩

private theorem execRecvfromRel_total (s : State) : ∃ sRaw, execRecvfromRel s sRaw := by
  unfold execRecvfromRel AsmCore.execRecvfromRel
  dsimp only [arm64Abi, arm64Args]
  have hdoRecv : ∀ (st : SocketType) (peer? : Option SockaddrIn), ∃ sRaw,
      let buf := s.readReg64 Reg.x1
      let len' := min (s.readReg64 Reg.x2).toNat MAX_RW_COUNT
      let flags := (s.readReg64 Reg.x3).truncate 32
      let srcAddr := s.readReg64 Reg.x4
      let addrlenPtr := s.readReg64 Reg.x5
      let vaLim := (BitVec.ofNat 64 USER_VA_LIMIT).toNat
      let hasTrunc := (flags &&& MSG_TRUNC) != 0#32
      let recvErr : Prop :=
        ∃ e : BitVec 64,
          (IsSocketErrno e ∨ e = ENOTCONN ∨ (peer?.isNone ∧ st = .stream ∧ e = EINVAL)) ∧
          sRaw = applySyscallResult s (_root_.AsmCore.SyscallResult.retVal s.mem s.os (-e))
      let checkSrcAddr (bufWritable : Bool) : Prop :=
        if srcAddr == 0#64 then
          if bufWritable then
            (∃ origLen : Nat, ∃ outBytes : List (BitVec 8),
              (if hasTrunc && (st == .dgram || st == .seqpacket) then
                origLen ≤ INT_MAX ∧ outBytes.length = min len' origLen
               else
                origLen ≤ len' ∧ outBytes.length = origLen) ∧
              sRaw = applySyscallResult s (_root_.AsmCore.SyscallResult.retVal (s.mem.writeBytes buf outBytes) s.os (BitVec.ofNat 64 origLen))) ∨
            recvErr
          else
            sRaw = applySyscallResult s (_root_.AsmCore.SyscallResult.retVal s.mem s.os EFAULT_RET) ∨
            recvErr ∨
            sRaw = applySyscallResult s (_root_.AsmCore.SyscallResult.retVal s.mem s.os 0#64)
        else
          match peer? with
          | none =>
            sRaw = applySyscallResult s (_root_.AsmCore.SyscallResult.trap s.mem s.os "unmodeled recvfrom srcAddr on AF_UNIX socket")
          | some peer =>
            let failSrc (mBase : Memory) (errRet : BitVec 64) : Prop :=
              if bufWritable then
                (∃ outBytes : List (BitVec 8), outBytes.length ≤ len' ∧
                  sRaw = applySyscallResult s (_root_.AsmCore.SyscallResult.retVal (mBase.writeBytes buf outBytes) s.os errRet)) ∨
                recvErr
              else
                sRaw = applySyscallResult s (_root_.AsmCore.SyscallResult.retVal mBase s.os EFAULT_RET) ∨
                sRaw = applySyscallResult s (_root_.AsmCore.SyscallResult.retVal mBase s.os errRet) ∨
                recvErr
            if !decide (addrlenPtr.toNat + 4 ≤ vaLim) || !s.mem.allPerm (·.r) addrlenPtr 4 then
              failSrc s.mem EFAULT_RET
            else if !s.mem.canRead addrlenPtr 4 then
              sRaw = applySyscallResult s (_root_.AsmCore.SyscallResult.trap s.mem s.os "recvfrom addrlen in lazy-free memory")
            else
              let userLen := s.mem.read32 addrlenPtr
              if userLen.slt 0#32 then
                failSrc s.mem (-EINVAL)
              else
                let klen : Nat := if st == .dgram then 16 else 0
                let copyLen := min userLen.toNat klen
                if !s.mem.canWrite addrlenPtr 4 then
                  if !s.mem.canWrite addrlenPtr 1 then
                    failSrc s.mem EFAULT_RET
                  else
                    sRaw = applySyscallResult s (_root_.AsmCore.SyscallResult.trap s.mem s.os "unmodeled recvfrom partial-fault addrlen")
                else
                  let mLen := s.mem.writeBytes addrlenPtr (leBytes32 (BitVec.ofNat 32 klen))
                  if copyLen > 0 && (!decide (srcAddr.toNat + copyLen ≤ vaLim) ||
                      !s.mem.canWrite srcAddr copyLen) then
                    if !decide (srcAddr.toNat + copyLen ≤ vaLim) || !s.mem.canWrite srcAddr 1 then
                      failSrc mLen EFAULT_RET
                    else
                      sRaw = applySyscallResult s (_root_.AsmCore.SyscallResult.trap s.mem s.os "unmodeled recvfrom partial-fault srcAddr")
                  else
                    let sinBytes := encodeSockaddrIn peer
                    let applySrc (m : Memory) : Memory :=
                      let m1 := m.writeBytes addrlenPtr (leBytes32 (BitVec.ofNat 32 klen))
                      if copyLen > 0 then m1.writeBytes srcAddr (sinBytes.take copyLen) else m1
                    if bufWritable then
                      (∃ origLen : Nat, ∃ outBytes : List (BitVec 8),
                        (if hasTrunc && (st == .dgram || st == .seqpacket) then
                          origLen ≤ INT_MAX ∧ outBytes.length = min len' origLen
                         else
                          origLen ≤ len' ∧ outBytes.length = origLen) ∧
                        sRaw = applySyscallResult s (_root_.AsmCore.SyscallResult.retVal
                          (applySrc (s.mem.writeBytes buf outBytes)) s.os (BitVec.ofNat 64 origLen))) ∨
                      recvErr
                    else
                      sRaw = applySyscallResult s (_root_.AsmCore.SyscallResult.retVal s.mem s.os EFAULT_RET) ∨
                      recvErr ∨
                      sRaw = applySyscallResult s (_root_.AsmCore.SyscallResult.retVal (applySrc s.mem) s.os 0#64)
      if len' > 0 && !s.mem.canWrite buf len' then
        if !s.mem.canWrite buf 1 then
          checkSrcAddr false
        else
          sRaw = applySyscallResult s (_root_.AsmCore.SyscallResult.trap s.mem s.os "unmodeled recvfrom partial-fault buf")
      else
        checkSrcAddr true := by
    intro st peer?
    dsimp only []
    have hcheckSrc : ∀ (bufWritable : Bool), ∃ sRaw,
        let buf := s.readReg64 Reg.x1
        let len' := min (s.readReg64 Reg.x2).toNat MAX_RW_COUNT
        let flags := (s.readReg64 Reg.x3).truncate 32
        let srcAddr := s.readReg64 Reg.x4
        let addrlenPtr := s.readReg64 Reg.x5
        let vaLim := (BitVec.ofNat 64 USER_VA_LIMIT).toNat
        let hasTrunc := (flags &&& MSG_TRUNC) != 0#32
        let recvErr : Prop :=
          ∃ e : BitVec 64,
            (IsSocketErrno e ∨ e = ENOTCONN ∨ (peer?.isNone ∧ st = .stream ∧ e = EINVAL)) ∧
            sRaw = applySyscallResult s (_root_.AsmCore.SyscallResult.retVal s.mem s.os (-e))
        if srcAddr == 0#64 then
          if bufWritable then
            (∃ origLen : Nat, ∃ outBytes : List (BitVec 8),
              (if hasTrunc && (st == .dgram || st == .seqpacket) then
                origLen ≤ INT_MAX ∧ outBytes.length = min len' origLen
               else
                origLen ≤ len' ∧ outBytes.length = origLen) ∧
              sRaw = applySyscallResult s (_root_.AsmCore.SyscallResult.retVal (s.mem.writeBytes buf outBytes) s.os (BitVec.ofNat 64 origLen))) ∨
            recvErr
          else
            sRaw = applySyscallResult s (_root_.AsmCore.SyscallResult.retVal s.mem s.os EFAULT_RET) ∨
            recvErr ∨
            sRaw = applySyscallResult s (_root_.AsmCore.SyscallResult.retVal s.mem s.os 0#64)
        else
          match peer? with
          | none =>
            sRaw = applySyscallResult s (_root_.AsmCore.SyscallResult.trap s.mem s.os "unmodeled recvfrom srcAddr on AF_UNIX socket")
          | some peer =>
            let failSrc (mBase : Memory) (errRet : BitVec 64) : Prop :=
              if bufWritable then
                (∃ outBytes : List (BitVec 8), outBytes.length ≤ len' ∧
                  sRaw = applySyscallResult s (_root_.AsmCore.SyscallResult.retVal (mBase.writeBytes buf outBytes) s.os errRet)) ∨
                recvErr
              else
                sRaw = applySyscallResult s (_root_.AsmCore.SyscallResult.retVal mBase s.os EFAULT_RET) ∨
                sRaw = applySyscallResult s (_root_.AsmCore.SyscallResult.retVal mBase s.os errRet) ∨
                recvErr
            if !decide (addrlenPtr.toNat + 4 ≤ vaLim) || !s.mem.allPerm (·.r) addrlenPtr 4 then
              failSrc s.mem EFAULT_RET
            else if !s.mem.canRead addrlenPtr 4 then
              sRaw = applySyscallResult s (_root_.AsmCore.SyscallResult.trap s.mem s.os "recvfrom addrlen in lazy-free memory")
            else
              let userLen := s.mem.read32 addrlenPtr
              if userLen.slt 0#32 then
                failSrc s.mem (-EINVAL)
              else
                let klen : Nat := if st == .dgram then 16 else 0
                let copyLen := min userLen.toNat klen
                if !s.mem.canWrite addrlenPtr 4 then
                  if !s.mem.canWrite addrlenPtr 1 then
                    failSrc s.mem EFAULT_RET
                  else
                    sRaw = applySyscallResult s (_root_.AsmCore.SyscallResult.trap s.mem s.os "unmodeled recvfrom partial-fault addrlen")
                else
                  let mLen := s.mem.writeBytes addrlenPtr (leBytes32 (BitVec.ofNat 32 klen))
                  if copyLen > 0 && (!decide (srcAddr.toNat + copyLen ≤ vaLim) ||
                      !s.mem.canWrite srcAddr copyLen) then
                    if !decide (srcAddr.toNat + copyLen ≤ vaLim) || !s.mem.canWrite srcAddr 1 then
                      failSrc mLen EFAULT_RET
                    else
                      sRaw = applySyscallResult s (_root_.AsmCore.SyscallResult.trap s.mem s.os "unmodeled recvfrom partial-fault srcAddr")
                  else
                    let sinBytes := encodeSockaddrIn peer
                    let applySrc (m : Memory) : Memory :=
                      let m1 := m.writeBytes addrlenPtr (leBytes32 (BitVec.ofNat 32 klen))
                      if copyLen > 0 then m1.writeBytes srcAddr (sinBytes.take copyLen) else m1
                    if bufWritable then
                      (∃ origLen : Nat, ∃ outBytes : List (BitVec 8),
                        (if hasTrunc && (st == .dgram || st == .seqpacket) then
                          origLen ≤ INT_MAX ∧ outBytes.length = min len' origLen
                         else
                          origLen ≤ len' ∧ outBytes.length = origLen) ∧
                        sRaw = applySyscallResult s (_root_.AsmCore.SyscallResult.retVal
                          (applySrc (s.mem.writeBytes buf outBytes)) s.os (BitVec.ofNat 64 origLen))) ∨
                      recvErr
                    else
                      sRaw = applySyscallResult s (_root_.AsmCore.SyscallResult.retVal s.mem s.os EFAULT_RET) ∨
                      recvErr ∨
                      sRaw = applySyscallResult s (_root_.AsmCore.SyscallResult.retVal (applySrc s.mem) s.os 0#64) := by
      intro bufWritable
      dsimp only []
      apply ite_exists
      · exact ite_exists ⟨_, Or.inl ⟨0, [], by split <;> simp, rfl⟩⟩ ⟨_, Or.inl rfl⟩
      · cases peer? with
        | none => exact ⟨_, rfl⟩
        | some _ =>
          apply ite_exists; · exact ite_exists ⟨_, Or.inl ⟨[], Nat.zero_le _, rfl⟩⟩ ⟨_, Or.inl rfl⟩
          apply ite_exists; · exact ⟨_, rfl⟩
          apply ite_exists; · exact ite_exists ⟨_, Or.inl ⟨[], Nat.zero_le _, rfl⟩⟩ ⟨_, Or.inl rfl⟩
          apply ite_exists
          · exact ite_exists (ite_exists ⟨_, Or.inl ⟨[], Nat.zero_le _, rfl⟩⟩ ⟨_, Or.inl rfl⟩) ⟨_, rfl⟩
          · apply ite_exists
            · exact ite_exists (ite_exists ⟨_, Or.inl ⟨[], Nat.zero_le _, rfl⟩⟩ ⟨_, Or.inl rfl⟩) ⟨_, rfl⟩
            · exact ite_exists ⟨_, Or.inl ⟨0, [], by split <;> simp, rfl⟩⟩ ⟨_, Or.inl rfl⟩
    exact ite_exists (ite_exists (hcheckSrc false) ⟨_, rfl⟩) (hcheckSrc true)
  apply ite_exists; · exact ⟨_, rfl⟩
  cases s.os.fs.lookupFd ((s.readReg64 Reg.x0).truncate 32) with
  | errno _ => exact ⟨_, rfl⟩
  | trap _ => exact ⟨_, rfl⟩
  | ok p =>
    rcases p with ⟨_, desc⟩
    dsimp only []
    cases desc.kind with
    | socket sock =>
      dsimp only []
      apply ite_exists; · exact ⟨_, rfl⟩
      cases sock with
      | unix st => exact ite_exists ⟨_, rfl⟩ (hdoRecv st none)
      | inet st sockState =>
        cases st <;> cases sockState <;> try exact ⟨_, rfl⟩
        · exact ite_exists ⟨_, rfl⟩ (ite_exists ⟨_, rfl⟩ ⟨_, rfl⟩)
        · exact ite_exists ⟨_, rfl⟩ (hdoRecv .stream (some _))
        · exact ite_exists ⟨_, rfl⟩ (ite_exists ⟨_, Or.inr rfl⟩ (ite_exists ⟨_, rfl⟩ ⟨_, rfl⟩))
        · exact hdoRecv .dgram (some _)
    | _ => exact ⟨_, rfl⟩

private theorem execGetsockoptRel_total (s : State) : ∃ sRaw, execGetsockoptRel s sRaw := by
  unfold execGetsockoptRel AsmCore.execGetsockoptRel
  dsimp only [arm64Abi, arm64Args]
  cases s.os.fs.lookupFd ((s.readReg64 Reg.x0).truncate 32) with
  | errno _ => exact ⟨_, rfl⟩
  | trap _ => exact ⟨_, rfl⟩
  | ok p =>
    rcases p with ⟨_, desc⟩
    dsimp only []
    cases desc.kind with
    | socket sock =>
      cases sock with
      | unix _ =>
        dsimp only []
        apply ite_exists; · exact ⟨_, rfl⟩
        apply ite_exists; · exact ⟨_, rfl⟩
        apply ite_exists; · exact ⟨_, rfl⟩
        apply ite_exists; · exact ⟨_, rfl⟩
        apply ite_exists; · exact ite_exists ⟨_, rfl⟩ ⟨_, rfl⟩
        exact ⟨_, 0#32, Or.inl rfl, rfl⟩
      | inet _ sockState =>
        cases sockState with
        | connecting _ => exact ⟨_, rfl⟩
        | _ =>
          dsimp only []
          apply ite_exists; · exact ⟨_, rfl⟩
          apply ite_exists; · exact ⟨_, rfl⟩
          apply ite_exists; · exact ⟨_, rfl⟩
          apply ite_exists; · exact ⟨_, rfl⟩
          apply ite_exists; · exact ite_exists ⟨_, rfl⟩ ⟨_, rfl⟩
          exact ⟨_, 0#32, Or.inl rfl, rfl⟩
    | _ => exact ⟨_, rfl⟩

private theorem execShutdownRel_total (s : State) : ∃ sRaw, execShutdownRel s sRaw := by
  unfold execShutdownRel AsmCore.execShutdownRel
  dsimp only [arm64Abi, arm64Args]
  cases s.os.fs.lookupFd ((s.readReg64 Reg.x0).truncate 32) with
  | errno _ => exact ⟨_, rfl⟩
  | trap _ => exact ⟨_, rfl⟩
  | ok p =>
    rcases p with ⟨_, desc⟩
    dsimp only []
    cases desc.kind with
    | socket sock =>
      dsimp only []
      apply ite_exists; · exact ⟨_, rfl⟩
      cases sock with
      | unix _ => exact ⟨_, rfl⟩
      | inet st sockState =>
        cases st <;> cases sockState with
        | connected _ => exact ⟨_, Or.inl rfl⟩
        | _ => exact ⟨_, rfl⟩
    | _ => exact ⟨_, rfl⟩

private theorem execGetdents64Rel_total (s : State) : ∃ sRaw, execGetdents64Rel s sRaw := by
  unfold execGetdents64Rel AsmCore.execGetdents64Rel
  dsimp only [arm64Abi, arm64Args]
  cases s.os.fs.lookupFd ((s.readReg64 Reg.x0).truncate 32) with
  | errno _ => exact ⟨_, rfl⟩
  | trap _ => exact ⟨_, rfl⟩
  | ok p =>
    rcases p with ⟨fd, desc⟩
    dsimp only []
    cases desc.kind with
    | localDir =>
      cases hpath : s.os.fs.tree.pathOf desc.ino with
      | none => exact ⟨_, rfl⟩
      | some dirPath =>
        cases desc.dirSnapshot with
        | some ds =>
          cases ds with
          | invalidated => exact ⟨_, rfl⟩
          | active entries pos =>
            apply ite_exists; · exact ⟨_, rfl⟩
            apply ite_exists; · exact ⟨_, rfl⟩
            apply ite_exists; · exact ⟨_, rfl⟩
            apply ite_exists; · exact ite_exists ⟨_, rfl⟩ ⟨_, rfl⟩
            exact ⟨_, rfl⟩
        | none =>
          apply ite_exists; · exact ⟨_, rfl⟩
          let entries : List LinuxDirent64 :=
            (dirEntriesSpec s.os.fs desc.ino dirPath).map fun (ino, dt, name) =>
              { ino := ino, off := 0#64, dType := dt, name := name }
          have hperm : (entries.map fun de => (de.ino, de.dType, de.name)).Perm
              (dirEntriesSpec s.os.fs desc.ino dirPath) := by
            have hmap : (entries.map fun de => (de.ino, de.dType, de.name)) =
                dirEntriesSpec s.os.fs desc.ino dirPath := by
              simp only [entries, List.map_map]
              exact List.map_id'' (fun ⟨_, _, _⟩ => rfl) _
            exact hmap ▸ List.Perm.refl _
          have pack : ∀ {α β : Type} {P : β → Prop} {Q : β → α → Prop} (b : β),
              P b → (∃ a, Q b a) → ∃ a, ∃ b', P b' ∧ Q b' a :=
            fun b hp ⟨a, hq⟩ => ⟨a, b, hp, hq⟩
          apply pack entries hperm
          apply ite_exists; · exact ⟨_, rfl⟩
          apply ite_exists; · exact ⟨_, rfl⟩
          apply ite_exists; · exact ite_exists ⟨_, rfl⟩ ⟨_, rfl⟩
          exact ⟨_, rfl⟩
    | _ => exact ⟨_, rfl⟩

private theorem syscall_dispatch_table_total :
    ∀ (table : List (BitVec 64 × Syscall.SyscallRel)),
      (∀ p ∈ table, ∀ s, ∃ sRaw, p.2 s sRaw) →
      ∀ s, ∃ sRaw,
        match table.find? (·.1 == s.readReg64 Reg.x8) with
        | some (_, h) => h s sRaw
        | none => sRaw = s.setStatus (.Exception "unmodeled syscall (svc)")
  | [], _, s => ⟨_, rfl⟩
  | (nr, h) :: rest, hall, s => by
    unfold List.find?
    cases nr == s.readReg64 Reg.x8
    · exact syscall_dispatch_table_total rest (fun p hp => hall p (List.mem_cons_of_mem _ hp)) s
    · exact hall (nr, h) (List.Mem.head _) s

private theorem syscall_dispatch_total (table : List (BitVec 64 × Syscall.SyscallRel))
    (hall : ∀ p ∈ table, ∀ s, ∃ sRaw, p.2 s sRaw) (s : State) :
    ∃ sRaw, Syscall.dispatch table s sRaw :=
  syscall_dispatch_table_total table hall s

private theorem execEpollPwaitRel_total (s : State) : ∃ sRaw, execEpollPwaitRel s sRaw := by
  unfold execEpollPwaitRel AsmCore.execEpollPwaitRel AsmCore.ValidEpollDelivery
  dsimp only [arm64Abi, arm64Args]
  apply ite_exists; · exact ⟨_, rfl⟩
  apply ite_exists; · exact ite_exists ⟨_, rfl⟩ ⟨_, rfl⟩
  cases s.os.fs.lookupFd ((s.readReg64 Reg.x0).truncate 32) with
  | errno _ | trap _ => exact ⟨_, rfl⟩
  | ok p =>
    rcases p with ⟨_, epDesc⟩
    dsimp only []
    cases epDesc.kind with
    | oPath => exact ⟨_, rfl⟩
    | custom _ =>
      apply ite_exists; · exact ⟨_, rfl⟩
      apply ite_exists; · exact ⟨_, rfl⟩
      exact ⟨_, rfl⟩
    | epoll ep =>
      dsimp only []
      apply ite_exists; · exact ⟨_, rfl⟩
      apply ite_exists; · exact ⟨_, rfl⟩
      apply ite_exists; · exact ⟨_, rfl⟩
      apply ite_exists
      · apply ite_exists
        · have hdel : ∀ (evs : List EpollEvent), ∃ sRaw,
              ValidEpollDelivery arm64Abi s.mem s.os (s.readReg64 Reg.x1) evs
                (fun r => sRaw = applySyscallResult s r) := by
            intro evs; unfold ValidEpollDelivery
            apply ite_exists; · exact ⟨_, rfl⟩
            apply ite_exists; · exact ⟨_, rfl⟩
            exact ite_exists ⟨_, rfl⟩ ⟨_, rfl⟩
          obtain ⟨sRaw, hraw⟩ := hdel ((epollReadyEventfdEvents s.os.fs ep).take ((s.readReg64 Reg.x2).truncate 32).toNat)
          exact ⟨sRaw, epollReadyEventfdEvents s.os.fs ep, List.Perm.refl _, hraw⟩
        · exact ⟨_, [], Nat.zero_le _, ⟨[], List.nodup_nil, (fun _ h => by cases h), trivial⟩, rfl⟩
      · apply ite_exists
        · exact ⟨_, Or.inl rfl⟩
        · exact ⟨_, Or.inl rfl⟩
    | _ =>
      apply ite_exists; · exact ⟨_, rfl⟩
      apply ite_exists; · exact ⟨_, rfl⟩
      exact ⟨_, rfl⟩

private theorem execMadviseRel_total (s : State) : ∃ sRaw, liftRel AsmCore.execMadviseRel s sRaw := by
  unfold liftRel AsmCore.execMadviseRel
  dsimp only [arm64Abi, arm64Args]
  repeat (first | apply ite_exists | exact ⟨_, rfl⟩ | exact ⟨_, Or.inl rfl⟩)

private theorem execPrctlRel_total (s : State) : ∃ sRaw, liftRel AsmCore.execPrctlRel s sRaw := by
  unfold liftRel AsmCore.execPrctlRel
  dsimp only [arm64Abi, arm64Args]
  repeat (first | apply ite_exists | split | exact ⟨_, rfl⟩ | exact ⟨_, Or.inl rfl⟩ | exact ⟨_, Or.inr rfl⟩)

private theorem mem_liftTable_total {t : List (BitVec 64 × AsmCore.SyscallHandlerRel)}
    (ht : ∀ p ∈ t, ∀ s, ∃ sRaw, liftRel p.2 s sRaw) :
    ∀ p ∈ liftTable t, ∀ s, ∃ sRaw, p.2 s sRaw := by
  intro p hp
  simp only [liftTable, List.mem_map] at hp
  rcases hp with ⟨q, hq, rfl⟩
  exact ht q hq

private theorem mem_overrideEntry_total {nr : BitVec 64} {h : Syscall.SyscallRel}
    {t : List (BitVec 64 × Syscall.SyscallRel)}
    (hh : ∀ s, ∃ sRaw, h s sRaw) (ht : ∀ p ∈ t, ∀ s, ∃ sRaw, p.2 s sRaw) :
    ∀ p ∈ AsmCore.Syscall.overrideEntry nr h t, ∀ s, ∃ sRaw, p.2 s sRaw := by
  induction t with
  | nil => exact fun _ hp => nomatch hp
  | cons hd tl ih =>
    intro p hp
    cases hp with
    | head =>
      dsimp only []
      split
      · exact hh
      · exact ht hd (List.Mem.head tl)
    | tail _ hmem =>
      exact ih (fun q hq => ht q (List.Mem.tail hd hq)) p hmem

/-- Every state has at least one `Syscall.standard` post-state. -/
theorem syscall_standard_total (s : State) : ∃ sRaw, Syscall.standard s sRaw := by
  refine syscall_dispatch_total Syscall.standardTable (fun p hp => ?_) s
  simp only [Syscall.standardTable, List.mem_append] at hp
  rcases hp with (((((((((hp | hp) | hp) | hp) | hp) | hp) | hp) | hp) | hp) | hp)
  · refine mem_liftTable_total (fun q hq => ?_) p hp
    simp only [AsmCore.Syscall.stdioTable, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact execReadRel_total
    · exact syscallRel_ofFn_total _
    · exact syscallRel_ofFn_total _
    · exact syscallRel_ofFn_total _
    · exact syscallRel_ofFn_total _
    · exact syscallRel_ofFn_total _
  · refine mem_liftTable_total (fun q hq => ?_) p hp
    simp only [AsmCore.Syscall.fileIoOnlyTable, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact syscallRel_ofFn_total _
    · exact syscallRel_ofFn_total _
    · exact syscallRel_ofFn_total _
    · exact syscallRel_ofFn_total _
    · exact syscallRel_ofFn_total _
    · exact syscallRel_ofFn_total _
    · exact syscallRel_ofFn_total _
    · exact syscallRel_ofFn_total _
    · exact syscallRel_ofFn_total _
    · exact execPread64Rel_total
    · exact syscallRel_ofFn_total _
    · exact syscallRel_ofFn_total _
    · exact syscallRel_ofFn_total _
    · exact syscallRel_ofFn_total _
    · exact syscallRel_ofFn_total _
    · exact syscallRel_ofFn_total _
    · exact syscallRel_ofFn_total _
    · exact syscallRel_ofFn_total _
    · exact syscallRel_ofFn_total _
    · exact syscallRel_ofFn_total _
    · exact execGetdents64Rel_total
    · exact execReadlinkatRel_total
    · exact syscallRel_ofFn_total _
    · exact syscallRel_ofFn_total _
    · exact syscallRel_ofFn_total _
    · exact syscallRel_ofFn_total _
  · refine mem_liftTable_total (fun q hq => ?_) p hp
    simp only [AsmCore.Syscall.pollTable, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl; exact execPpollRel_total
  · refine mem_liftTable_total (fun q hq => ?_) p hp
    simp only [AsmCore.Syscall.eventpollTable, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact syscallRel_ofFn_total _
    · exact syscallRel_ofFn_total _
    · exact syscallRel_ofFn_total _
    · exact execEpollPwaitRel_total
  · refine mem_overrideEntry_total (syscallRel_ofFn_total _)
      (mem_liftTable_total (fun q hq => ?_)) p hp
    simp only [AsmCore.Syscall.allocTable, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact syscallRel_ofFn_total _
    · exact syscallRel_ofFn_total _
    · exact execMremapRel_total
    · exact execMmapRel_total
    · exact syscallRel_ofFn_total _
    · exact execMadviseRel_total
  · refine mem_liftTable_total (fun q hq => ?_) p hp
    simp only [AsmCore.Syscall.signalsTable, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> exact syscallRel_ofFn_total _
  · refine mem_liftTable_total (fun q hq => ?_) p hp
    simp only [AsmCore.Syscall.timeTable, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl; exact execClockGettimeRel_total
  · refine mem_liftTable_total (fun q hq => ?_) p hp
    simp only [AsmCore.Syscall.randomTable, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl; exact execGetrandomRel_total
  · refine mem_liftTable_total (fun q hq => ?_) p hp
    simp only [AsmCore.Syscall.miscTable, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact syscallRel_ofFn_total _
    · exact syscallRel_ofFn_total _
    · exact execSchedGetaffinityRel_total
    · exact syscallRel_ofFn_total _
    · exact execPrctlRel_total
    · exact syscallRel_ofFn_total _
    · exact syscallRel_ofFn_total _
  · refine mem_liftTable_total (fun q hq => ?_) p hp
    simp only [AsmCore.Syscall.netTable, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact syscallRel_ofFn_total _
    · exact execConnectRel_total
    · exact execSendtoRel_total
    · exact execRecvfromRel_total
    · exact syscallRel_ofFn_total _
    · exact execGetsockoptRel_total
    · exact execShutdownRel_total

/-- Every `.Running` state can take at least one `Step Program.pureMem` transition. -/
theorem step_pureMem_exists_of_running {s : State} (hrun : s.status = .Running) :
    ∃ s', Step Program.pureMem s s' := by
  cases hfetch : Program.pureMem.fetchState s with
  | none =>
    exact ⟨_, Step.halt_unmapped hrun hfetch⟩
  | some inst =>
    by_cases hsvc : inst = .system false 0#16
    · subst hsvc
      cases hmov : s.sve.pendingMovprfx with
      | none =>
        obtain ⟨sRaw, hsRaw⟩ := syscall_standard_total s
        exact ⟨{ wrapSvcState s sRaw with sve := s.sve },
          Step.exec_svc hrun hfetch hmov ⟨sRaw, s.sve, hsRaw, rfl, hmov, rfl⟩⟩
      | some mp =>
        exact ⟨_, Step.exec_svc_movprfx hrun hfetch (by simp [hmov])⟩
    · obtain ⟨s', hrel⟩ := execInst_total inst s
      exact ⟨s', Step.exec hrun hfetch hsvc hrel⟩


/-- `k`-step transition relation for `prog` (`StepsNCore singleArm64Machine`). -/
abbrev StepsN (prog : Program) : Nat → State → State → Prop :=
  StepsNCore singleArm64Machine prog

namespace StepsN
abbrev zero {prog : Program} (s : State) : StepsN prog 0 s s :=
  @StepsNCore.zero singleArm64Machine prog s
abbrev succ {prog : Program} {k : Nat} {s1 s2 s3 : State}
    (h1 : Step prog s1 s2) (h2 : StepsN prog k s2 s3) : StepsN prog (k + 1) s1 s3 :=
  @StepsNCore.succ singleArm64Machine prog k s1 s2 s3 h1 h2
end StepsN

/-- Extract a concrete step count `k` from `Steps prog s1 s2`. -/
theorem steps_to_stepsN {prog : Program} {s1 s2 : State} (h : Steps prog s1 s2) :
    ∃ k : Nat, StepsN prog k s1 s2 := by
  induction h with
  | refl s => exact ⟨0, StepsN.zero s⟩
  | step h1 _ ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, StepsN.succ h1 hk⟩

/-- AArch64 small-step / multi-step operational laws instantiating `MachineOpLaws singleArm64Machine`. -/
def arm64MachineOpLaws : MachineOpLaws singleArm64Machine where
  stepEffects := Arm64.stepEffects
  step_status_running := step_status_running
  steps_refl := fun s => .refl s
  steps_step := fun h1 h2 => .step h1 h2
  steps_to_stepsN := steps_to_stepsN
  stepsTrace_refl := fun s => .refl s
  stepsTrace_step := fun h1 h2 => .step h1 h2
  stepsTrace_ind := @fun _ P hrefl hstep _ _ _ h =>
    Arm64.StepsTrace.rec (motive := fun a b tr _ => P a b tr)
      hrefl (fun h1 h2 ih => hstep _ _ _ _ h1 h2 ih) h
  stepReachesTrace_here := fun h => .here h
  stepReachesTrace_step := fun hr hp hn => .step hr hp hn
  stepReachesTrace_ind := @fun _ _ P hhere hstep _ _ h =>
    Arm64.StepReachesTrace.rec (motive := fun s tr _ => P s tr)
      (fun hd => hhere _ _ hd) (fun hr hp hn ih => hstep _ _ hr hp hn ih) h

/-- AArch64 instantiation of `LinuxModelArch` connecting `singleArm64Machine` and `arm64LinuxCpuView`. -/
def arm64ModelArch : LinuxModelArch singleArm64Machine MachineRegs RegWidth where
  view := arm64LinuxCpuView
  statePc := fun s => s.pc
  stateDit := fun s => s.dit
  exclMonReady := arm64ExclMonReady Program.pureMem
  exclMonNext := arm64ExclMonNext Program.pureMem
  opLaws := arm64MachineOpLaws
  step_exists_of_running := step_pureMem_exists_of_running

/-- Inductive demonic total-correctness witness over `Step Program.pureMem`. -/
abbrev SafeRun (onExit : ProcessOutcome → Prop) : State → Prop :=
  SafeRunCore (fun s : State => s.status) (fun s : State => s.os) (Step Program.pureMem) onExit

namespace SafeRun

abbrev exited {onExit : ProcessOutcome → Prop} {s : State} {code : BitVec 64}
    (hst : s.status = .Exited code) (hout : onExit (ProcessOutcome.ofState code s)) :
    SafeRun onExit s := SafeRunCore.exited hst hout

abbrev signaled {onExit : ProcessOutcome → Prop} {s : State} {sig : BitVec 7}
    (hst : s.status = .Signaled sig) (hout : onExit (ProcessOutcome.ofSignal sig s)) :
    SafeRun onExit s := SafeRunCore.signaled hst hout

abbrev step {onExit : ProcessOutcome → Prop} {s : State}
    (hrun : s.status = .Running) (hprog : ∃ s', Step Program.pureMem s s')
    (hnext : ∀ s', Step Program.pureMem s s' → SafeRun onExit s') :
    SafeRun onExit s := SafeRunCore.step hrun hprog hnext

theorem mono {onExit1 onExit2 : ProcessOutcome → Prop}
    (himp : ∀ out, onExit1 out → onExit2 out) {s : State}
    (h : SafeRun onExit1 s) : SafeRun onExit2 s :=
  SafeRunCore.mono himp h

theorem steps_inv {onExit : ProcessOutcome → Prop} {s0 s' : State} {tr : List Effect}
    (h : SafeRun onExit s0) (hsteps : StepsTrace Program.pureMem s0 s' tr) :
    SafeRun onExit s' :=
  SafeRunCore.steps_inv arm64MachineOpLaws h hsteps

theorem to_processPartialRunsTo {onExit : ProcessOutcome → Prop} {s0 : State}
    (h : SafeRun onExit s0) :
    SingleProcessPartialRunsTo Program.pureMem s0 onExit (fun _ => False) :=
  SafeRunCore.to_processPartialRunsTo arm64MachineOpLaws h

theorem to_processRunsTo {onExit : ProcessOutcome → Prop} {s0 : State}
    (h : SafeRun onExit s0) :
    SingleProcessRunsTo Program.pureMem s0 onExit (fun _ => False) :=
  SafeRunCore.to_processRunsTo arm64MachineOpLaws h

end SafeRun

/-- Inductive demonic OOM-tolerant safety witness over `Step Program.pureMem`. -/
abbrev SafeRunOom (onExit : ProcessOutcome → Prop) : State → Prop :=
  SafeRunOomCore (fun s : State => s.status) (fun s : State => s.os) (Step Program.pureMem) onExit

/-- Inductive demonic safety witness for `Program.pureMem` up to termination or excused stop. -/
abbrev SafeRunOr (onExit : ProcessOutcome → Prop) (onStop : State → Prop) : State → Prop :=
  SafeRunOrCore (fun s : State => s.status) (fun s : State => s.os) (Step Program.pureMem) onExit onStop

namespace SafeRunOr

abbrev exited {onExit : ProcessOutcome → Prop} {onStop : State → Prop} {s : State} {code : BitVec 64}
    (hst : s.status = .Exited code) (hout : onExit (ProcessOutcome.ofState code s)) :
    SafeRunOr onExit onStop s := SafeRunOrCore.exited hst hout

abbrev signaled {onExit : ProcessOutcome → Prop} {onStop : State → Prop} {s : State} {sig : BitVec 7}
    (hst : s.status = .Signaled sig) (hout : onExit (ProcessOutcome.ofSignal sig s)) :
    SafeRunOr onExit onStop s := SafeRunOrCore.signaled hst hout

abbrev stop {onExit : ProcessOutcome → Prop} {onStop : State → Prop} {s : State}
    (hrun : s.status = .Running) (hstop : onStop s) :
    SafeRunOr onExit onStop s := SafeRunOrCore.stop hrun hstop

abbrev step {onExit : ProcessOutcome → Prop} {onStop : State → Prop} {s : State}
    (hrun : s.status = .Running) (hprog : ∃ s', Step Program.pureMem s s')
    (hnext : ∀ s', Step Program.pureMem s s' → SafeRunOr onExit onStop s') :
    SafeRunOr onExit onStop s := SafeRunOrCore.step hrun hprog hnext

theorem mono {onExit1 onExit2 : ProcessOutcome → Prop} {onStop1 onStop2 : State → Prop}
    (hexit : ∀ out, onExit1 out → onExit2 out)
    (hstop : ∀ s, onStop1 s → onStop2 s)
    {s : State} (h : SafeRunOr onExit1 onStop1 s) :
    SafeRunOr onExit2 onStop2 s :=
  SafeRunOrCore.mono hexit hstop h

theorem mono_exit {onExit1 onExit2 : ProcessOutcome → Prop} {onStop : State → Prop}
    (himp : ∀ out, onExit1 out → onExit2 out) {s : State}
    (h : SafeRunOr onExit1 onStop s) : SafeRunOr onExit2 onStop s :=
  SafeRunOrCore.mono_exit himp h

theorem of_safeRun {onExit : ProcessOutcome → Prop} {onStop : State → Prop} {s : State}
    (h : SafeRun onExit s) : SafeRunOr onExit onStop s :=
  SafeRunOrCore.of_safeRun h

theorem to_safeRun_or_stop {onExit : ProcessOutcome → Prop} {onStop : State → Prop} {s0 : State}
    (h : SafeRunOr onExit onStop s0) :
    SafeRun onExit s0 ∨ (∃ u, Steps Program.pureMem s0 u ∧ u.status = .Running ∧ onStop u) :=
  SafeRunOrCore.to_safeRun_or_stop arm64MachineOpLaws h

theorem iff_safeRun {onExit : ProcessOutcome → Prop} {s : State} :
    SafeRunOr onExit (fun _ => False) s ↔ SafeRun onExit s :=
  SafeRunOrCore.iff_safeRun arm64MachineOpLaws

theorem to_processRunsTo_or_stop {onExit : ProcessOutcome → Prop} {onStop : State → Prop}
    {s0 : State} (h : SafeRunOr onExit onStop s0) :
    SingleProcessRunsTo Program.pureMem s0 onExit (fun _ => False) ∨
      (∃ u, Steps Program.pureMem s0 u ∧ u.status = .Running ∧ onStop u) :=
  SafeRunOrCore.to_processRunsTo_or_stop arm64MachineOpLaws h

theorem to_processPartialRunsTo {onExit : ProcessOutcome → Prop} {onStop : State → Prop}
    {oom : State → Prop} {s0 : State}
    (h : SafeRunOr onExit onStop s0)
    (hstop_part : ∀ u, u.status = .Running → onStop u →
      SingleProcessPartialRunsTo Program.pureMem u onExit oom) :
    SingleProcessPartialRunsTo Program.pureMem s0 onExit oom :=
  SafeRunOrCore.to_processPartialRunsTo arm64MachineOpLaws h hstop_part

end SafeRunOr

theorem stepsTrace_to_steps {prog : Program} {s1 s2 : State} {tr : List Effect}
    (h : StepsTrace prog s1 s2 tr) : Steps prog s1 s2 :=
  stepsTrace_to_steps_core arm64MachineOpLaws h

theorem not_processRunsTo_of_steps_diverges {s0 u : State}
    {onExit : ProcessOutcome → Prop} {oom : State → Prop}
    {tracePost : ProcessOutcome → List Effect → Prop}
    (hsteps : Steps Program.pureMem s0 u)
    (hdiv : ∀ sf, Steps Program.pureMem u sf → sf.status = .Running) :
    ¬ SingleProcessRunsTo Program.pureMem s0 onExit oom tracePost :=
  not_processRunsTo_of_steps_diverges_core arm64MachineOpLaws hsteps hdiv

/-- Trace-indexed demonic safety witness for `ExecAtRaw`. -/
abbrev SafeRunTrace (onExit : ProcessOutcome → Prop) (onStop : StopPred) :
    List State → State → Prop :=
  SafeRunTraceCore (fun s : State => s.status) (fun s : State => s.os) (Step Program.pureMem) onExit onStop

/-- Exclusive-monitor-tracked demonic total-correctness witness over `Step Program.pureMem`. -/
abbrev SafeRunMon (onExit : ProcessOutcome → Prop) : Bool → State → Prop :=
  SafeRunMonCore (fun s : State => s.status) (fun s : State => s.os)
    (Step Program.pureMem) (arm64ExclMonReady Program.pureMem) (arm64ExclMonNext Program.pureMem)
    onExit

/-- Exclusive-monitor-tracked OOM-or-stop demonic safety witness over `Step Program.pureMem`. -/
abbrev SafeRunOomOrMon (onExit : ProcessOutcome → Prop) (onOomStop : State → Prop) :
    Bool → State → Prop :=
  SafeRunOomOrMonCore (fun s : State => s.status) (fun s : State => s.os)
    (Step Program.pureMem) (arm64ExclMonReady Program.pureMem) (arm64ExclMonNext Program.pureMem)
    onExit (fun _ => onOomStop)

/-- Exclusive-monitor-tracked trace-indexed demonic safety witness for `ExecAtRaw`. -/
abbrev SafeRunTraceMon (onExit : ProcessOutcome → Prop) (onStop : StopPred) :
    Bool → List State → State → Prop :=
  SafeRunTraceMonCore (fun s : State => s.status) (fun s : State => s.os)
    (Step Program.pureMem) (arm64ExclMonReady Program.pureMem) (arm64ExclMonNext Program.pureMem)
    onExit (fun _ => onStop)

/-- Exclusive-monitor-tracked trace-indexed OOM-tolerant demonic safety witness for
    `ExecAtOomPartialRawCore`. -/
abbrev SafeRunTraceOomMon (onExit : ProcessOutcome → Prop) (onStop : StopPredMonCore State) :
    Bool → List State → State → Prop :=
  SafeRunTraceOomMonCore (fun s : State => s.status) (fun s : State => s.os)
    (Step Program.pureMem) (arm64ExclMonReady Program.pureMem) (arm64ExclMonNext Program.pureMem)
    onExit onStop

private theorem single_status_running_of_mtStep_pureMem {ms ms' : MtState} {s : State} {tid : Tid}
    (his : IsSingleThreadOf ms s) (hstep : MtStep Program.pureMem ms tid ms') :
    s.status = .Running := by
  rcases his with ⟨ts, hmain, honly, _, hproj, _, _⟩
  cases hstep with
  | exec _ htid hrun _ _ _ | exec_svc _ htid hrun _ _ _ | exec_svc_movprfx _ htid hrun _ _ _
  | halt_unmapped _ htid hrun _ _ _
  | deliver_sig _ _ htid hrun _ _ _ _
  | exec_rt_sigreturn_trampoline _ _ htid hrun _ _ _ _
  | futex_signal_wake _ _ htid hrun _ _ _
  | futex_spurious_wake _ htid hrun _ _ | futex_deadlock_stutter _ htid hrun _ _ _ =>
    have heq : tid = mainTid :=
      Classical.byContradiction fun hne => by rw [honly tid hne] at htid; cases htid
    subst heq
    rw [hmain] at htid; cases htid; rw [← hproj]; exact hrun

theorem singleSigInv_of_sigStateInv {s : State} (hsig : SigStateInv s) : SingleSigInv s :=
  ⟨hsig.1, hsig.2.1⟩

theorem SafeRunTraceMon.to_safeRunMon_or_stop
    {onExit : ProcessOutcome → Prop} {onStop : State → Prop} {mon : Bool}
    {tr0 : List State} {s0 : State}
    (h : SafeRunTraceMon onExit (fun _ st => onStop st) mon tr0 s0) :
    SafeRunMon onExit mon s0 ∨
      (∃ u, Steps Program.pureMem s0 u ∧ u.status = .Running ∧ onStop u) := by
  induction h with
  | exited hst hout => exact .inl (.exited hst hout)
  | signaled hst hout => exact .inl (.signaled hst hout)
  | stop hrun hstop => exact .inr ⟨_, .refl _, hrun, hstop⟩
  | @step monCur trCur s hrun hready hprog _ ih =>
    by_cases hreach : ∃ s', Step Program.pureMem s s' ∧
        ∃ u, Steps Program.pureMem s' u ∧ u.status = .Running ∧ onStop u
    · obtain ⟨s', hstep, u, hsteps, hurun, hustop⟩ := hreach
      exact .inr ⟨u, .step hstep hsteps, hurun, hustop⟩
    · refine .inl (.step hrun hready hprog fun s' hstep => ?_)
      rcases ih s' hstep with hsafe | hstop
      · exact hsafe
      · exact False.elim (hreach ⟨s', hstep, hstop⟩)

/-- Unconditional multi-threaded lifting of monitored strict safety (`SafeRunTraceMon`) to
    `ProcessRunsTo Program.pureMem (MtState.ofSingle s0) onExit oom` with zero `ExclMonReady`
    side-condition. -/
theorem SafeRunTraceMon.to_mt_processRunsTo_pureMem
    {onExit : ProcessOutcome → Prop} {oom : MtState → Prop} {tr0 : List State} {s0 : State}
    (h : SafeRunTraceMon onExit (fun _ _ => False) false tr0 s0)
    (hsig0 : SingleSigInv s0 := by exact ⟨by decide, by decide⟩) :
    ProcessRunsTo Program.pureMem (MtState.ofSingle s0) onExit oom := by
  have hmon : ∀ (mon : Bool) (trS : List State) (s : State) (effTr : List Effect),
      SafeRunTraceMon onExit (fun _ _ => False) mon trS s →
      MonStepReachesTrace Program.pureMem
        (fun _ sf _ => ∃ out, SingleProcessTerminatedOutcome sf out ∧ onExit out)
        mon s effTr := by
    intro mon trS s effTr hs
    induction hs generalizing effTr with
    | exited hst hout => exact .here ⟨_, Or.inl ⟨_, hst, rfl⟩, hout⟩
    | signaled hst hout => exact .here ⟨_, Or.inr ⟨_, hst, rfl⟩, hout⟩
    | stop _ hstop => exact False.elim hstop
    | step hrun hready hprog _ ih =>
      exact .step hrun hready hprog fun s' hs' => ih s' hs' _
  exact mon_to_mt_stepReachesTrace_pureMem (hmon false tr0 s0 [] h)
    (fun _ s _ msg hex ⟨_, hterm, _⟩ => by
      rcases hterm with ⟨_, hst, _⟩ | ⟨_, hst, _⟩ <;> (change s.status = _ at hst; rw [hex] at hst; nomatch hst))
    (fun _ s ms _ his ⟨out, hterm, hout⟩ =>
      Or.inl ⟨out, (terminatedOutcome_of_isSingle his.1).mpr hterm, hout, trivial⟩)
    hsig0

/-- Unconditional multi-threaded lifting of monitored OOM-tolerant safety (`SafeRunOomOrMon`) to
    `ProcessRunsTo Program.pureMem (MtState.ofSingle s0) onExit (fun _ => True)` with zero
    `ExclMonReady` side-condition. -/
theorem SafeRunOomOrMon.to_mt_processRunsTo_oom_pureMem
    {onExit : ProcessOutcome → Prop} {s0 : State}
    (h : SafeRunOomOrMon onExit (fun _ => False) false s0)
    (hsig0 : SingleSigInv s0 := by exact ⟨by decide, by decide⟩) :
    ProcessRunsTo Program.pureMem (MtState.ofSingle s0) onExit (fun _ => True) := by
  have hmon : ∀ (mon : Bool) (s : State) (effTr : List Effect),
      SafeRunOomOrMon onExit (fun _ => False) mon s →
      MonStepReachesTrace Program.pureMem
        (fun _ sf _ => (∃ out, SingleProcessTerminatedOutcome sf out ∧ onExit out) ∨
          sf.status = .OutOfMemory)
        mon s effTr := by
    intro mon s effTr hs
    induction hs generalizing effTr with
    | exited hst hout => exact .here (Or.inl ⟨_, Or.inl ⟨_, hst, rfl⟩, hout⟩)
    | signaled hst hout => exact .here (Or.inl ⟨_, Or.inr ⟨_, hst, rfl⟩, hout⟩)
    | oom hst => exact .here (Or.inr hst)
    | stop _ hstop => exact False.elim hstop
    | step hrun hready hprog _ ih =>
      exact .step hrun hready hprog fun s' hs' => ih s' hs' _
  exact mon_to_mt_stepReachesTrace_pureMem (hmon false s0 [] h)
    (fun _ s _ msg hex hd => by
      rcases hd with ⟨_, hterm, _⟩ | hoom
      · rcases hterm with ⟨_, hst, _⟩ | ⟨_, hst, _⟩ <;> (change s.status = _ at hst; rw [hex] at hst; nomatch hst)
      · rw [hex] at hoom; nomatch hoom)
    (fun _ s ms _ his hd => by
      rcases hd with ⟨out, hterm, hout⟩ | hoom
      · exact Or.inl ⟨out, (terminatedOutcome_of_isSingle his.1).mpr hterm, hout, trivial⟩
      · exact Or.inr ⟨(procStatus_of_isSingle his.1).trans hoom, trivial⟩)
    hsig0

/-- Unconditional multi-threaded lifting of monitored safety with excused stop (`SafeRunTraceMon`)
    to either `ProcessRunsTo Program.pureMem (MtState.ofSingle s0) onExit oom` or a reachable
    running `onStop` state. -/
theorem SafeRunTraceMon.to_mt_processRunsTo_or_stop_pureMem
    {onExit : ProcessOutcome → Prop} {onStop : State → Prop} {oom : MtState → Prop}
    {tr0 : List State} {s0 : State}
    (h : SafeRunTraceMon onExit (fun _ st => onStop st) false tr0 s0)
    (hsig0 : SingleSigInv s0 := by exact ⟨by decide, by decide⟩) :
    ProcessRunsTo Program.pureMem (MtState.ofSingle s0) onExit oom ∨
      (∃ u, Steps Program.pureMem s0 u ∧ u.status = .Running ∧ onStop u) := by
  rcases h.to_safeRunMon_or_stop with hsafe | hstop
  · exact .inl (SafeRunTraceMon.to_mt_processRunsTo_pureMem
      (SafeRunMonCore.to_safeRunTraceMon (onStop := fun _ _ _ => False) (tr := [s0]) hsafe) hsig0)
  · exact .inr hstop

private theorem SafeRunTraceMon.to_safeRunMon_or_stop_mt
    {onExit : ProcessOutcome → Prop} {onStop : State → Prop} {mon0 : Bool}
    {tr0 : List State} {s0 : State} {ms0 : MtState}
    (his0 : IsSingleThreadMonOf ms0 s0 mon0)
    (hsig0 : SingleSigInv s0)
    (h : SafeRunTraceMon onExit (fun _ st => onStop st) mon0 tr0 s0) :
    SafeRunMon onExit mon0 s0 ∨
      (∃ u mu mon, MtSteps Program.pureMem ms0 mu ∧ IsSingleThreadMonOf mu u mon ∧
        u.status = .Running ∧ onStop u) := by
  induction h generalizing ms0 with
  | exited hst hout => exact .inl (.exited hst hout)
  | signaled hst hout => exact .inl (.signaled hst hout)
  | stop hrun hstop => exact .inr ⟨_, ms0, _, .refl ms0, his0, hrun, hstop⟩
  | @step monCur trCur s hrun hready hprog hnext ih =>
    have hno_trap : ∀ s' msg, s'.status = .Exception msg → ¬ Step Program.pureMem s s' := by
      intro s' msg hst' htrap
      cases hnext s' htrap with
      | exited hst _ | signaled hst _ | stop hst _ | step hst _ _ _ => rw [hst'] at hst; cases hst
    by_cases hreach : ∃ s', Step Program.pureMem s s' ∧
        ∃ ms', MtStep Program.pureMem ms0 mainTid ms' ∧
          IsSingleThreadMonOf ms' s' (arm64ExclMonNext Program.pureMem s s' monCur) ∧
          ∃ u mu mon, MtSteps Program.pureMem ms' mu ∧ IsSingleThreadMonOf mu u mon ∧
            u.status = .Running ∧ onStop u
    · obtain ⟨_, _, ms', hmt, _, u, mu, mon, hsteps, hisu, hurun, hustop⟩ := hreach
      exact .inr ⟨u, mu, mon, .step ⟨mainTid, hmt⟩ hsteps, hisu, hurun, hustop⟩
    · refine .inl (.step hrun hready hprog fun s' hstep => ?_)
      obtain ⟨ms', hmt, his'⟩ := single_to_mt_step_mon_pureMem his0 hready hno_trap hstep hsig0
      rcases ih s' hstep his' (step_pureMem_singleSigInv hstep hsig0) with hsafe | hstop
      · exact hsafe
      · exact False.elim (hreach ⟨s', hstep, ms', hmt, his', hstop⟩)

/-- Unconditional multi-threaded lifting of monitored safety with excused stop (`SafeRunTraceMon`)
    to either `ProcessRunsTo Program.pureMem (MtState.ofSingle s0) onExit oom` or a reachable
    multi-threaded running `onStop` state retaining `MtSteps` and `IsSingleThreadMonOf`. -/
theorem SafeRunTraceMon.to_mt_processRunsTo_or_stop_mt_pureMem
    {onExit : ProcessOutcome → Prop} {onStop : State → Prop} {oom : MtState → Prop}
    {tr0 : List State} {s0 : State}
    (h : SafeRunTraceMon onExit (fun _ st => onStop st) false tr0 s0)
    (hsig0 : SingleSigInv s0 := by exact ⟨by decide, by decide⟩) :
    ProcessRunsTo Program.pureMem (MtState.ofSingle s0) onExit oom ∨
      (∃ u mu mon, MtSteps Program.pureMem (MtState.ofSingle s0) mu ∧
        IsSingleThreadMonOf mu u mon ∧ u.status = .Running ∧ onStop u) := by
  rcases h.to_safeRunMon_or_stop_mt (isSingleThreadMonOf_ofSingle s0) hsig0 with hsafe | hstop
  · exact .inl (SafeRunTraceMon.to_mt_processRunsTo_pureMem
      (SafeRunMonCore.to_safeRunTraceMon (onStop := fun _ _ _ => False) (tr := [s0]) hsafe) hsig0)
  · exact .inr hstop

/-- Exclusive-monitor-tracked partial correctness for `Program.pureMem` from `(mon, s)`. -/
abbrev SafeRunMonPartial (onExit : ProcessOutcome → Prop) (mon : Bool) (s : State) : Prop :=
  SafeRunMonPartialCore arm64ModelArch onExit mon s

/-- Unconditional multi-threaded partial-correctness lifting of `SafeRunMonPartial` for
    `Program.pureMem` with zero `ExclMonReady` side-condition. -/
theorem SafeRunMonPartial.to_mt_processPartialRunsTo_pureMem
    {onExit : ProcessOutcome → Prop} {oom : MtState → Prop}
    {mon : Bool} {u : State} {mu : MtState}
    (his : IsSingleThreadMonOf mu u mon)
    (h : SafeRunMonPartial onExit mon u)
    (hsigu : SingleSigInv u := by exact ⟨by decide, by decide⟩) :
    ProcessPartialRunsTo Program.pureMem mu onExit oom := by
  have hlen : ∀ {ms0 msf : MtState} {tr : List Effect},
      MtStepsTrace Program.pureMem ms0 msf tr →
      ∃ K : Nat, ∀ {mon0 : Bool} {trS : List State} {s : State} {H : Nat},
        IsSingleThreadMonOf ms0 s mon0 →
        SingleSigInv s →
        SafeRunTraceMon onExit (fun tr' _ => H ≤ tr'.length) mon0 trS s →
        trS.length + K < H →
        True ∧
          ((∃ out, ProcessTerminatedOutcome msf out ∧ onExit out ∧ True) ∨
           (msf.procStatus = .OutOfMemory ∧ oom msf) ∨
           (msf.procStatus = .Running ∧ ∃ ms', MtStepU Program.pureMem msf ms')) := by
    intro ms0 msf tr hsteps
    induction hsteps with
    | refl ms0 =>
      refine ⟨0, fun {mon0 trS s H} his0 hsig0 hsafe hlt => ?_⟩
      cases hsafe with
      | exited hst hout =>
        exact ⟨trivial, Or.inl ⟨_, (terminatedOutcome_of_isSingle his0.1).mpr (Or.inl ⟨_, hst, rfl⟩), hout, trivial⟩⟩
      | signaled hst hout =>
        exact ⟨trivial, Or.inl ⟨_, (terminatedOutcome_of_isSingle his0.1).mpr (Or.inr ⟨_, hst, rfl⟩), hout, trivial⟩⟩
      | stop _ hle => omega
      | step hrun hready hprog hnext =>
        have hno_trap : ∀ s' msg, s'.status = .Exception msg → ¬ Step Program.pureMem s s' := by
          intro s' msg hst' htrap
          cases hnext s' htrap with
          | exited hst _ | signaled hst _ | stop hst _ | step hst _ _ _ => rw [hst'] at hst; cases hst
        obtain ⟨s', hs'⟩ := hprog
        obtain ⟨ms', hmt, _⟩ := single_to_mt_step_mon_pureMem his0 hready hno_trap hs' hsig0
        exact ⟨trivial, Or.inr (Or.inr ⟨(procStatus_of_isSingle his0.1).trans hrun, ⟨ms', mainTid, hmt⟩⟩)⟩
    | step h1 _ ih =>
      obtain ⟨K, ihK⟩ := ih
      refine ⟨K + 1, fun {mon0 trS s H} his0 hsig0 hsafe hlt => ?_⟩
      cases hsafe with
      | exited hst _ =>
        have hr := single_status_running_of_mtStep_pureMem his0.1 h1
        rw [hst] at hr; cases hr
      | signaled hst _ =>
        have hr := single_status_running_of_mtStep_pureMem his0.1 h1
        rw [hst] at hr; cases hr
      | stop _ hle => omega
      | step _ hready _ hnext =>
        have hno_trap : ∀ s' msg, s'.status = .Exception msg → ¬ Step Program.pureMem s s' := by
          intro s' msg hst' htrap
          cases hnext s' htrap with
          | exited hst _ | signaled hst _ | stop hst _ | step hst _ _ _ => rw [hst'] at hst; cases hst
        obtain ⟨_, s1, hs1, his1⟩ := mt_to_single_step_mon_pureMem his0 hready hno_trap h1 hsig0
        exact ihK his1 (step_pureMem_singleSigInv hs1 hsig0) (hnext s1 hs1)
          (by simp only [List.length_append, List.length_singleton]; omega)
  intro msf tr hsteps
  obtain ⟨K, hK⟩ := hlen hsteps
  exact hK his hsigu (h (K + 2)) (by show 1 + K < K + 2; omega)

/-- Unconditional multi-threaded divergence lifting of `SafeRunMonPartial (fun _ => False)` via
    `mon_to_mt_stepsTrace_inv_pureMem` with zero `ExclMonReady` side-condition. -/
theorem SafeRunMonPartial.to_mt_diverges_pureMem
    {mon : Bool} {u : State} {mu : MtState}
    (his : IsSingleThreadMonOf mu u mon)
    (h : SafeRunMonPartial (fun _ => False) mon u)
    (hsigu : SingleSigInv u := by exact ⟨by decide, by decide⟩) :
    ∀ msf, MtSteps Program.pureMem mu msf → msf.procStatus = .Running := by
  intro msf hsteps
  have htr_gen : ∀ {a b : MtState}, MtSteps Program.pureMem a b →
      ∃ tr, MtStepsTrace Program.pureMem a b tr := by
    intro a b hs
    induction hs with
    | refl _ => exact ⟨[], .refl _⟩
    | step h1 _ ih =>
      rcases h1 with ⟨_, hmt⟩
      obtain ⟨tr, htr⟩ := ih
      exact ⟨_, .step hmt htr⟩
  obtain ⟨tr, htr⟩ := htr_gen hsteps
  let Inv : Bool → State → List Effect → Prop := fun m s _ =>
    ∀ K : Nat, ∃ trS : List State,
      SafeRunTraceMon (fun _ => False) (fun tr' _ => trS.length + K ≤ tr'.length) m trS s
  have hinv_props : ∀ {m s},
      (∀ K : Nat, ∃ trS : List State,
        SafeRunTraceMon (fun _ => False) (fun tr' _ => trS.length + K ≤ tr'.length) m trS s) →
      s.status = .Running ∧ arm64ExclMonReady Program.pureMem s m ∧
      (∀ s' msg, s'.status = .Exception msg → ¬ Step Program.pureMem s s') := by
    intro m s hinv
    obtain ⟨trS, hs⟩ := hinv 1
    cases hs with
    | exited _ hf | signaled _ hf => exact False.elim hf
    | stop _ hle => omega
    | step hrun hready _ hnext =>
      refine ⟨hrun, hready, fun s' msg hst' htrap => ?_⟩
      cases hnext s' htrap with
      | exited hst _ | signaled hst _ | stop hst _ | step hst _ _ _ => rw [hst'] at hst; cases hst
  have hinv0 : Inv mon u [] := fun K => ⟨[u], h (1 + K)⟩
  obtain ⟨sf, _, hisf, _, hinvf⟩ := mon_to_mt_stepsTrace_inv_pureMem his hinv0
    (fun _ _ _ _ hinv => (hinv_props hinv).2.1)
    (fun _ _ s' _ msg hinv hst' => (hinv_props hinv).2.2 s' msg hst')
    (fun _ s s' _ hinv hstep K => by
      obtain ⟨trS, hs⟩ := hinv (K + 1)
      cases hs with
      | exited _ hf | signaled _ hf => exact False.elim hf
      | stop _ hle => omega
      | step _ _ _ hnext =>
        exact ⟨trS ++ [s'], (hnext s' hstep).mono_stop fun _ _ _ hle => by
          simp only [List.length_append, List.length_singleton]; omega⟩)
    htr hsigu
  exact (procStatus_of_isSingle hisf.1).trans (hinv_props hinvf).1

/-- Unconditional multi-threaded step-productive divergence lifting of
    `SafeRunMonPartial (fun _ => False)` with zero `ExclMonReady` side-condition. -/
theorem SafeRunMonPartial.to_mt_diverges_step_pureMem
    {mon : Bool} {u : State} {mu : MtState}
    (his : IsSingleThreadMonOf mu u mon)
    (h : SafeRunMonPartial (fun _ => False) mon u)
    (hsigu : SingleSigInv u := by exact ⟨by decide, by decide⟩) :
    ∀ msf, MtSteps Program.pureMem mu msf →
      msf.procStatus = .Running ∧ ∃ ms', MtStepU Program.pureMem msf ms' := by
  intro msf hsteps
  have htr_gen : ∀ {a b : MtState}, MtSteps Program.pureMem a b →
      ∃ tr, MtStepsTrace Program.pureMem a b tr := by
    intro a b hs
    induction hs with
    | refl _ => exact ⟨[], .refl _⟩
    | step h1 _ ih =>
      rcases h1 with ⟨_, hmt⟩
      obtain ⟨tr, htr⟩ := ih
      exact ⟨_, .step hmt htr⟩
  obtain ⟨tr, htr⟩ := htr_gen hsteps
  rcases (h.to_mt_processPartialRunsTo_pureMem (oom := fun _ => False) his hsigu msf tr htr).2 with
    ⟨_, _, hf, _⟩ | ⟨_, hf⟩ | hrun
  · exact False.elim hf
  · exact False.elim hf
  · exact hrun

theorem SafeRunMonPartial.to_singleProcessPartialRunsTo
    {onExit : ProcessOutcome → Prop} {mon : Bool} {u : State}
    (h : SafeRunMonPartial onExit mon u) :
    SingleProcessPartialRunsTo Program.pureMem u onExit (fun _ => False) :=
  h.to_processPartialRunsTo arm64ModelArch

/-- Exclusive-monitor-tracked OOM-tolerant partial correctness for `Program.pureMem` from
    `(mon, tr, s)` relative to `onStop`. -/
abbrev SafeRunOomMonPartial (onExit : ProcessOutcome → Prop) (onStop : StopPredMonCore State)
    (mon : Bool) (tr : List State) (s : State) : Prop :=
  PartialOomRunMonCore (fun u : State => u.status) (fun u : State => u.os)
    (Step Program.pureMem) (arm64ExclMonReady Program.pureMem) (arm64ExclMonNext Program.pureMem)
    onExit onStop mon tr s

/-- Signal-invariant-aware multi-threaded partial-correctness lifting of monitor-aware safety
    (`SafeRunTraceMonCore ... (fun m _ st => onStop m st)`), exposing `SingleSigInv u` to
    `hstop_part`. -/
theorem SafeRunTraceMon.to_mt_processPartialRunsTo_mon_pureMem_sig
    {onExit : ProcessOutcome → Prop} {onStop : Bool → State → Prop} {oom : MtState → Prop}
    {tr0 : List State} {s0 : State}
    (h : SafeRunTraceMonCore (fun s : State => s.status) (fun s : State => s.os)
      (Step Program.pureMem) (arm64ExclMonReady Program.pureMem) (arm64ExclMonNext Program.pureMem)
      onExit (fun m _ st => onStop m st) false tr0 s0)
    (hstop_part : ∀ (u : State) (mu : MtState) (mon : Bool),
      IsSingleThreadMonOf mu u mon → SingleSigInv u → u.status = .Running → onStop mon u →
      ProcessPartialRunsTo Program.pureMem mu onExit oom)
    (hsig0 : SingleSigInv s0 := by exact ⟨by decide, by decide⟩) :
    ProcessPartialRunsTo Program.pureMem (MtState.ofSingle s0) onExit oom := by
  have hgen : ∀ {ms0 msf : MtState} {tr : List Effect},
      MtStepsTrace Program.pureMem ms0 msf tr →
      ∀ {mon0 : Bool} {trS : List State} {s : State},
        IsSingleThreadMonOf ms0 s mon0 →
        SingleSigInv s →
        SafeRunTraceMonCore (fun s : State => s.status) (fun s : State => s.os)
          (Step Program.pureMem) (arm64ExclMonReady Program.pureMem) (arm64ExclMonNext Program.pureMem)
          onExit (fun m _ st => onStop m st) mon0 trS s →
        True ∧
          ((∃ out, ProcessTerminatedOutcome msf out ∧ onExit out ∧ True) ∨
           (msf.procStatus = .OutOfMemory ∧ oom msf) ∨
           (msf.procStatus = .Running ∧ ∃ ms', MtStepU Program.pureMem msf ms')) := by
    intro ms0 msf tr hsteps
    induction hsteps with
    | refl ms0 =>
      intro mon0 trS s his0 hsig_s hsafe
      cases hsafe with
      | exited hst hout =>
        exact ⟨trivial, Or.inl ⟨_, (terminatedOutcome_of_isSingle his0.1).mpr (Or.inl ⟨_, hst, rfl⟩), hout, trivial⟩⟩
      | signaled hst hout =>
        exact ⟨trivial, Or.inl ⟨_, (terminatedOutcome_of_isSingle his0.1).mpr (Or.inr ⟨_, hst, rfl⟩), hout, trivial⟩⟩
      | stop hrun hstop =>
        exact hstop_part s ms0 mon0 his0 hsig_s hrun hstop ms0 [] (.refl ms0)
      | step hrun hready hprog hnext =>
        have hno_trap : ∀ s' msg, s'.status = .Exception msg → ¬ Step Program.pureMem s s' := by
          intro s' msg hex htrap
          cases hnext s' htrap with
          | exited hst _ | signaled hst _ | stop hst _ | step hst _ _ _ => rw [hex] at hst; cases hst
        obtain ⟨s', hs'⟩ := hprog
        obtain ⟨ms', hmt, _⟩ := single_to_mt_step_mon_pureMem his0 hready hno_trap hs' hsig_s
        exact ⟨trivial, Or.inr (Or.inr ⟨(procStatus_of_isSingle his0.1).trans hrun, ⟨ms', mainTid, hmt⟩⟩)⟩
    | step h1 h2 ih =>
      intro mon0 trS s his0 hsig_s hsafe
      cases hsafe with
      | exited hst _ =>
        have hr := single_status_running_of_mtStep_pureMem his0.1 h1
        rw [hst] at hr; cases hr
      | signaled hst _ =>
        have hr := single_status_running_of_mtStep_pureMem his0.1 h1
        rw [hst] at hr; cases hr
      | stop hrun hstop =>
        exact hstop_part s _ mon0 his0 hsig_s hrun hstop _ _ (.step h1 h2)
      | step _ hready _ hnext =>
        have hno_trap : ∀ s' msg, s'.status = .Exception msg → ¬ Step Program.pureMem s s' := by
          intro s' msg hex htrap
          cases hnext s' htrap with
          | exited hst _ | signaled hst _ | stop hst _ | step hst _ _ _ => rw [hex] at hst; cases hst
        obtain ⟨_, s1, hs1, his1⟩ := mt_to_single_step_mon_pureMem his0 hready hno_trap h1 hsig_s
        exact ih his1 (step_pureMem_singleSigInv hs1 hsig_s) (hnext s1 hs1)
  intro msf tr hsteps
  exact hgen hsteps (isSingleThreadMonOf_ofSingle s0) hsig0 h

/-- Unconditional multi-threaded partial-correctness lifting of monitor-aware safety
    (`SafeRunTraceMonCore ... (fun m _ st => onStop m st)`) to
    `ProcessPartialRunsTo Program.pureMem (MtState.ofSingle s0) onExit oom` with zero
    `ExclMonReady` side-condition. -/
theorem SafeRunTraceMon.to_mt_processPartialRunsTo_mon_pureMem
    {onExit : ProcessOutcome → Prop} {onStop : Bool → State → Prop} {oom : MtState → Prop}
    {tr0 : List State} {s0 : State}
    (h : SafeRunTraceMonCore (fun s : State => s.status) (fun s : State => s.os)
      (Step Program.pureMem) (arm64ExclMonReady Program.pureMem) (arm64ExclMonNext Program.pureMem)
      onExit (fun m _ st => onStop m st) false tr0 s0)
    (hstop_part : ∀ (u : State) (mu : MtState) (mon : Bool),
      IsSingleThreadMonOf mu u mon → u.status = .Running → onStop mon u →
      ProcessPartialRunsTo Program.pureMem mu onExit oom)
    (hsig0 : SingleSigInv s0 := by exact ⟨by decide, by decide⟩) :
    ProcessPartialRunsTo Program.pureMem (MtState.ofSingle s0) onExit oom :=
  SafeRunTraceMon.to_mt_processPartialRunsTo_mon_pureMem_sig h
    (fun u mu mon his _ hrun hstop => hstop_part u mu mon his hrun hstop) hsig0

/-- Signal-invariant-aware multi-threaded partial-correctness lifting of monitored safety
    (`SafeRunTraceMon`), exposing `SingleSigInv u` to `hstop_part`. -/
theorem SafeRunTraceMon.to_mt_processPartialRunsTo_pureMem_sig
    {onExit : ProcessOutcome → Prop} {onStop : State → Prop} {oom : MtState → Prop}
    {tr0 : List State} {s0 : State}
    (h : SafeRunTraceMon onExit (fun _ st => onStop st) false tr0 s0)
    (hstop_part : ∀ (u : State) (mu : MtState) (mon : Bool),
      IsSingleThreadMonOf mu u mon → SingleSigInv u → u.status = .Running → onStop u →
      ProcessPartialRunsTo Program.pureMem mu onExit oom)
    (hsig0 : SingleSigInv s0 := by exact ⟨by decide, by decide⟩) :
    ProcessPartialRunsTo Program.pureMem (MtState.ofSingle s0) onExit oom :=
  SafeRunTraceMon.to_mt_processPartialRunsTo_mon_pureMem_sig (onStop := fun _ st => onStop st)
    h hstop_part hsig0

/-- Unconditional multi-threaded partial-correctness lifting of monitored safety (`SafeRunTraceMon`)
    to `ProcessPartialRunsTo Program.pureMem (MtState.ofSingle s0) onExit oom` with zero
    `ExclMonReady` side-condition. -/
theorem SafeRunTraceMon.to_mt_processPartialRunsTo_pureMem
    {onExit : ProcessOutcome → Prop} {onStop : State → Prop} {oom : MtState → Prop}
    {tr0 : List State} {s0 : State}
    (h : SafeRunTraceMon onExit (fun _ st => onStop st) false tr0 s0)
    (hstop_part : ∀ (u : State) (mu : MtState) (mon : Bool),
      IsSingleThreadMonOf mu u mon → u.status = .Running → onStop u →
      ProcessPartialRunsTo Program.pureMem mu onExit oom)
    (hsig0 : SingleSigInv s0 := by exact ⟨by decide, by decide⟩) :
    ProcessPartialRunsTo Program.pureMem (MtState.ofSingle s0) onExit oom :=
  SafeRunTraceMon.to_mt_processPartialRunsTo_mon_pureMem (onStop := fun _ st => onStop st)
    h hstop_part hsig0

/-- Lift a single-threaded `PartialOomRunCore` witness to unified multi-threaded
    `ProcessPartialRunsTo Program.pureMem mu onExit (fun _ => True)` across `ExclMonReady`. -/
theorem partialOomRunCore_to_mt_processPartialRunsTo
    {onExit : ProcessOutcome → Prop} {u : State} {mu : MtState} {mon : Bool}
    (his : IsSingleThreadMonOf mu u mon)
    (hpart : PartialOomRunCore (fun v : State => v.status) (fun v : State => v.os)
      (Step Program.pureMem) onExit u)
    (hmon : ∀ s ms, Steps Program.pureMem u s → IsSingleThreadOf ms s → ExclMonReady ms s)
    (hsigu : SingleSigInv u := by exact ⟨by decide, by decide⟩) :
    ProcessPartialRunsTo Program.pureMem mu onExit (fun _ => True) := by
  have hsingle : SingleProcessPartialRunsTo Program.pureMem u onExit (fun _ => True) :=
    hpart.to_processPartialRunsTo arm64MachineOpLaws
  intro ms' tr hmt_steps
  obtain ⟨s', his', hs'_steps⟩ :=
    mt_to_single_stepsTrace_of_isSingle his.1 hmt_steps hmon
      (no_trap_of_singleProcessPartialRunsTo hsingle) hsigu
  refine ⟨trivial, ?_⟩
  rcases (hsingle s' tr hs'_steps).2 with ⟨out, hterm, hpost, htr⟩ | ⟨hoom, _⟩ | ⟨hrun, hprog⟩
  · exact Or.inl ⟨out, (terminatedOutcome_of_isSingle his').mpr hterm, hpost, htr⟩
  · exact Or.inr (Or.inl ⟨(procStatus_of_isSingle his').trans hoom, trivial⟩)
  · exact Or.inr (Or.inr ⟨(procStatus_of_isSingle his').trans hrun,
      mtStepU_progress_of_single his' hprog⟩)

/-- Signal-invariant-aware multi-threaded OOM-tolerant partial-correctness lifting of monitored
    `SafeRunTraceOomMon` under `oomRelaxStopMonCore`, exposing `SingleSigInv u` to `hstop_part`. -/
theorem SafeRunTraceOomMon.to_mt_processPartialRunsTo_oom_mon_pureMem_sig
    {onExit : ProcessOutcome → Prop} {onStop : Bool → State → Prop}
    {tr0 : List State} {s0 : State}
    (h : SafeRunTraceOomMon onExit
      (oomRelaxStopMonCore (fun u : State => u.status) (fun u : State => u.os)
        (Step Program.pureMem) (arm64ExclMonReady Program.pureMem) (arm64ExclMonNext Program.pureMem)
        onExit (fun m _ st => onStop m st))
      false tr0 s0)
    (hstop_part : ∀ (u : State) (mu : MtState) (mon : Bool),
      IsSingleThreadMonOf mu u mon → SingleSigInv u → u.status = .Running → onStop mon u →
      ProcessPartialRunsTo Program.pureMem mu onExit (fun _ => True))
    (hsig0 : SingleSigInv s0 := by exact ⟨by decide, by decide⟩) :
    ProcessPartialRunsTo Program.pureMem (MtState.ofSingle s0) onExit (fun _ => True) := by
  have hlen : ∀ {ms0 msf : MtState} {tr : List Effect},
      MtStepsTrace Program.pureMem ms0 msf tr →
      ∃ K : Nat, ∀ {mon0 : Bool} {trS : List State} {s : State} {H : Nat},
        IsSingleThreadMonOf ms0 s mon0 →
        SingleSigInv s →
        SafeRunTraceOomMon onExit
          (addHorizonMonCore (fun m _ st => onStop m st) (some H)) mon0 trS s →
        trS.length + K < H →
        True ∧
          ((∃ out, ProcessTerminatedOutcome msf out ∧ onExit out ∧ True) ∨
           (msf.procStatus = .OutOfMemory ∧ True) ∨
           (msf.procStatus = .Running ∧ ∃ ms', MtStepU Program.pureMem msf ms')) := by
    intro ms0 msf tr hsteps
    induction hsteps with
    | refl ms0 =>
      refine ⟨0, fun {mon0 trS s H} his0 hsig_s hsafe hlt => ?_⟩
      cases hsafe with
      | exited hst hout =>
        exact ⟨trivial, Or.inl ⟨_, (terminatedOutcome_of_isSingle his0.1).mpr (Or.inl ⟨_, hst, rfl⟩), hout, trivial⟩⟩
      | signaled hst hout =>
        exact ⟨trivial, Or.inl ⟨_, (terminatedOutcome_of_isSingle his0.1).mpr (Or.inr ⟨_, hst, rfl⟩), hout, trivial⟩⟩
      | oom hst =>
        exact ⟨trivial, Or.inr (Or.inl ⟨(procStatus_of_isSingle his0.1).trans hst, trivial⟩)⟩
      | stop hrun hstop =>
        rcases hstop with hon | ⟨H', hHeq, hHle⟩
        · exact hstop_part s ms0 mon0 his0 hsig_s hrun hon ms0 [] (.refl ms0)
        · injection hHeq with hH'; subst hH'; omega
      | step hrun hready hprog hnext =>
        have hno_trap : ∀ s' msg, s'.status = .Exception msg → ¬ Step Program.pureMem s s' := by
          intro s' msg hex htrap
          cases hnext s' htrap with
          | exited hst _ | signaled hst _ | oom hst | stop hst _ | step hst _ _ _ => rw [hex] at hst; cases hst
        obtain ⟨s', hs'⟩ := hprog
        obtain ⟨ms', hmt, _⟩ := single_to_mt_step_mon_pureMem his0 hready hno_trap hs' hsig_s
        exact ⟨trivial, Or.inr (Or.inr ⟨(procStatus_of_isSingle his0.1).trans hrun, ⟨ms', mainTid, hmt⟩⟩)⟩
    | step h1 h2 ih =>
      obtain ⟨K, ihK⟩ := ih
      refine ⟨K + 1, fun {mon0 trS s H} his0 hsig_s hsafe hlt => ?_⟩
      cases hsafe with
      | exited hst _ =>
        have hr := single_status_running_of_mtStep_pureMem his0.1 h1
        rw [hst] at hr; cases hr
      | signaled hst _ =>
        have hr := single_status_running_of_mtStep_pureMem his0.1 h1
        rw [hst] at hr; cases hr
      | oom hst =>
        have hr := single_status_running_of_mtStep_pureMem his0.1 h1
        rw [hst] at hr; cases hr
      | stop hrun hstop =>
        rcases hstop with hon | ⟨H', hHeq, hHle⟩
        · exact hstop_part s _ mon0 his0 hsig_s hrun hon _ _ (.step h1 h2)
        · injection hHeq with hH'; subst hH'; omega
      | step _ hready _ hnext =>
        have hno_trap : ∀ s' msg, s'.status = .Exception msg → ¬ Step Program.pureMem s s' := by
          intro s' msg hex htrap
          cases hnext s' htrap with
          | exited hst _ | signaled hst _ | oom hst | stop hst _ | step hst _ _ _ => rw [hex] at hst; cases hst
        obtain ⟨_, s1, hs1, his1⟩ := mt_to_single_step_mon_pureMem his0 hready hno_trap h1 hsig_s
        exact ihK his1 (step_pureMem_singleSigInv hs1 hsig_s) (hnext s1 hs1)
          (by simp only [List.length_append, List.length_singleton]; omega)
  intro msf tr hsteps
  obtain ⟨K, hK⟩ := hlen hsteps
  let H := tr0.length + K + 1
  have hsafeH : SafeRunTraceOomMon onExit
      (addHorizonMonCore (fun m _ st => onStop m st) (some H)) false tr0 s0 :=
    (h.mono_stop (onStop2 := addHorizonMonCore
      (oomRelaxStopMonCore (fun u : State => u.status) (fun u : State => u.os)
        (Step Program.pureMem) (arm64ExclMonReady Program.pureMem) (arm64ExclMonNext Program.pureMem)
        onExit (fun m _ st => onStop m st)) (some H)) fun _ _ _ hs => Or.inl hs).elim_oomRelax
  exact hK (isSingleThreadMonOf_ofSingle s0) hsig0 hsafeH (by dsimp only [H]; omega)

/-- Unconditional multi-threaded OOM-tolerant partial-correctness lifting of monitored
    `SafeRunTraceOomMon` under `oomRelaxStopMonCore` (with monitor-aware `onStop : Bool → State → Prop`)
    to `ProcessPartialRunsTo Program.pureMem (MtState.ofSingle s0) onExit (fun _ => True)` with zero
    `ExclMonReady` side-condition. -/
theorem SafeRunTraceOomMon.to_mt_processPartialRunsTo_oom_mon_pureMem
    {onExit : ProcessOutcome → Prop} {onStop : Bool → State → Prop}
    {tr0 : List State} {s0 : State}
    (h : SafeRunTraceOomMon onExit
      (oomRelaxStopMonCore (fun u : State => u.status) (fun u : State => u.os)
        (Step Program.pureMem) (arm64ExclMonReady Program.pureMem) (arm64ExclMonNext Program.pureMem)
        onExit (fun m _ st => onStop m st))
      false tr0 s0)
    (hstop_part : ∀ (u : State) (mu : MtState) (mon : Bool),
      IsSingleThreadMonOf mu u mon → u.status = .Running → onStop mon u →
      ProcessPartialRunsTo Program.pureMem mu onExit (fun _ => True))
    (hsig0 : SingleSigInv s0 := by exact ⟨by decide, by decide⟩) :
    ProcessPartialRunsTo Program.pureMem (MtState.ofSingle s0) onExit (fun _ => True) :=
  SafeRunTraceOomMon.to_mt_processPartialRunsTo_oom_mon_pureMem_sig h
    (fun u mu mon his _ hrun hstop => hstop_part u mu mon his hrun hstop) hsig0

/-- Signal-invariant-aware multi-threaded OOM-tolerant partial-correctness lifting of monitored
    `SafeRunTraceOomMon` under `oomRelaxStopMonCore`, exposing `SingleSigInv u` to `hstop_part`. -/
theorem SafeRunTraceOomMon.to_mt_processPartialRunsTo_oom_pureMem_sig
    {onExit : ProcessOutcome → Prop} {onStop : State → Prop}
    {tr0 : List State} {s0 : State}
    (h : SafeRunTraceOomMon onExit
      (oomRelaxStopMonCore (fun u : State => u.status) (fun u : State => u.os)
        (Step Program.pureMem) (arm64ExclMonReady Program.pureMem) (arm64ExclMonNext Program.pureMem)
        onExit (fun _ _ st => onStop st))
      false tr0 s0)
    (hstop_part : ∀ (u : State) (mu : MtState) (mon : Bool),
      IsSingleThreadMonOf mu u mon → SingleSigInv u → u.status = .Running → onStop u →
      ProcessPartialRunsTo Program.pureMem mu onExit (fun _ => True))
    (hsig0 : SingleSigInv s0 := by exact ⟨by decide, by decide⟩) :
    ProcessPartialRunsTo Program.pureMem (MtState.ofSingle s0) onExit (fun _ => True) :=
  SafeRunTraceOomMon.to_mt_processPartialRunsTo_oom_mon_pureMem_sig (onStop := fun _ st => onStop st)
    h hstop_part hsig0

/-- Unconditional multi-threaded OOM-tolerant partial-correctness lifting of monitored
    `SafeRunTraceOomMon` under `oomRelaxStopMonCore` to
    `ProcessPartialRunsTo Program.pureMem (MtState.ofSingle s0) onExit (fun _ => True)` with zero
    `ExclMonReady` side-condition. -/
theorem SafeRunTraceOomMon.to_mt_processPartialRunsTo_oom_pureMem
    {onExit : ProcessOutcome → Prop} {onStop : State → Prop}
    {tr0 : List State} {s0 : State}
    (h : SafeRunTraceOomMon onExit
      (oomRelaxStopMonCore (fun u : State => u.status) (fun u : State => u.os)
        (Step Program.pureMem) (arm64ExclMonReady Program.pureMem) (arm64ExclMonNext Program.pureMem)
        onExit (fun _ _ st => onStop st))
      false tr0 s0)
    (hstop_part : ∀ (u : State) (mu : MtState) (mon : Bool),
      IsSingleThreadMonOf mu u mon → u.status = .Running → onStop u →
      ProcessPartialRunsTo Program.pureMem mu onExit (fun _ => True))
    (hsig0 : SingleSigInv s0 := by exact ⟨by decide, by decide⟩) :
    ProcessPartialRunsTo Program.pureMem (MtState.ofSingle s0) onExit (fun _ => True) :=
  SafeRunTraceOomMon.to_mt_processPartialRunsTo_oom_mon_pureMem (onStop := fun _ st => onStop st)
    h hstop_part hsig0

theorem SafeRun.to_safeRunTrace {onExit : ProcessOutcome → Prop} {onStop : StopPred}
    {tr : List State} {s : State} (h : SafeRun onExit s) :
    SafeRunTrace onExit onStop tr s :=
  SafeRunCore.to_safeRunTrace h

theorem SafeRunTrace.exited {onExit : ProcessOutcome → Prop} {onStop : StopPred}
    {tr : List State} {s : State} {code : BitVec 64}
    (hst : s.status = .Exited code) (hout : onExit (ProcessOutcome.ofState code s)) :
    SafeRunTrace onExit onStop tr s :=
  SafeRunTraceCore.exited hst hout

theorem SafeRunTrace.signaled {onExit : ProcessOutcome → Prop} {onStop : StopPred}
    {tr : List State} {s : State} {sig : BitVec 7}
    (hst : s.status = .Signaled sig) (hout : onExit (ProcessOutcome.ofSignal sig s)) :
    SafeRunTrace onExit onStop tr s :=
  SafeRunTraceCore.signaled hst hout

theorem SafeRunTrace.stop {onExit : ProcessOutcome → Prop} {onStop : StopPred}
    {tr : List State} {s : State} (hrun : s.status = .Running) (hstop : onStop tr s) :
    SafeRunTrace onExit onStop tr s :=
  SafeRunTraceCore.stop hrun hstop

theorem SafeRunTrace.step {onExit : ProcessOutcome → Prop} {onStop : StopPred}
    {tr : List State} {s : State}
    (hrun : s.status = .Running) (hprog : ∃ s', Step Program.pureMem s s')
    (hnext : ∀ s', Step Program.pureMem s s' → SafeRunTrace onExit onStop (tr ++ [s']) s') :
    SafeRunTrace onExit onStop tr s :=
  SafeRunTraceCore.step hrun hprog hnext

theorem SafeRunTrace.mono_exit {onExit1 onExit2 : ProcessOutcome → Prop} {onStop : StopPred}
    (himp : ∀ out, onExit1 out → onExit2 out) {tr : List State} {s : State}
    (h : SafeRunTrace onExit1 onStop tr s) :
    SafeRunTrace onExit2 onStop tr s :=
  SafeRunTraceCore.mono_exit himp h

theorem SafeRunTrace.mono_stop {onExit : ProcessOutcome → Prop} {onStop1 onStop2 : StopPred}
    (himp : ∀ tr s, onStop1 tr s → onStop2 tr s) {tr : List State} {s : State}
    (h : SafeRunTrace onExit onStop1 tr s) :
    SafeRunTrace onExit onStop2 tr s :=
  SafeRunTraceCore.mono_stop himp h

theorem stepsN_to_stepsTrace {prog : Program} {k : Nat} {s1 s2 : State}
    (h : StepsN prog k s1 s2) : ∃ tr : List Effect, StepsTrace prog s1 s2 tr :=
  stepsN_to_stepsTrace_core arm64MachineOpLaws h

/-- Combine a stop predicate `onStop` with an optional trace-length cutoff `horizon`. -/
abbrev addHorizon (onStop : StopPred) (horizon : Option Nat) : StopPred :=
  addHorizonCore onStop horizon

theorem safeRunTrace_stepsN_partial {onExit : ProcessOutcome → Prop} {onStop : State → Prop}
    {tr : List State} {u sf : State} {M k : Nat}
    (hsafe : SafeRunTrace onExit (addHorizon (fun _ st => onStop st) (some M)) tr u)
    (hstop_elim : ∀ st, st.status = .Running → onStop st →
      SingleProcessPartialRunsTo Program.pureMem st onExit (fun _ => False))
    (hsteps : StepsN Program.pureMem k u sf)
    (hlen : tr.length + k < M) :
    (∃ out, SingleProcessTerminatedOutcome sf out ∧ onExit out ∧ True) ∨
    (sf.status = .OutOfMemory ∧ False) ∨
    (sf.status = .Running ∧ ∃ sf', Step Program.pureMem sf sf') :=
  safeRunTraceCore_stepsN_partial arm64MachineOpLaws hsafe hstop_elim hsteps hlen

theorem SafeRunTrace.to_safeRunOr {onExit : ProcessOutcome → Prop} {onStop : State → Prop}
    {tr : List State} {s : State}
    (h : SafeRunTrace onExit (fun _ st => onStop st) tr s) :
    SafeRunOr onExit onStop s :=
  SafeRunTraceCore.to_safeRunOr h

theorem safeRunTrace_stepsN_running {tr : List State} {u sf : State} {M k : Nat}
    (hsafe : SafeRunTrace (fun _ => False) (fun tr' _ => M ≤ tr'.length) tr u)
    (hsteps : StepsN Program.pureMem k u sf)
    (hlen : tr.length + k ≤ M) :
    sf.status = .Running :=
  safeRunTraceCore_stepsN_running hsafe hsteps hlen

theorem safeRunTrace_stepsN_running_step {tr : List State} {u sf : State} {M k : Nat}
    (hsafe : SafeRunTrace (fun _ => False) (fun tr' _ => M ≤ tr'.length) tr u)
    (hsteps : StepsN Program.pureMem k u sf)
    (hlen : tr.length + k < M) :
    sf.status = .Running ∧ ∃ sf', Step Program.pureMem sf sf' :=
  safeRunTraceCore_stepsN_running_step hsafe hsteps hlen

/-! ## Execution Anchor `ExecAtRaw` & Modality Absorption -/

abbrev StateInterpTraceH (onStop : StopPred) (horizon : Option Nat) (tr : List State) (s : State) :
    Iris.UPred WorldUR :=
  StateInterpTraceHCore arm64LinuxCpuView RegWidth onStop horizon tr s

abbrev StateInterpTrace (onStop : StopPred) (tr : List State) (s : State) : Iris.UPred WorldUR :=
  StateInterpTraceCore arm64LinuxCpuView RegWidth onStop tr s

/-- Continuation-passing execution anchor at `pc` in `UPred WorldUR`. -/
abbrev ExecAtRaw (onExit : ProcessOutcome → Prop) (pc : BitVec 64) : Iris.UPred WorldUR :=
  ExecAtRawCore arm64ModelArch onExit pc

theorem bupd_execAtRaw {onExit : ProcessOutcome → Prop} {pc : BitVec 64} :
    (|==> ExecAtRaw onExit pc) ⊢ ExecAtRaw onExit pc :=
  bupd_execAtRawCore arm64ModelArch

theorem execAtRaw_mono {onExit1 onExit2 : ProcessOutcome → Prop}
    (himp : ∀ out, onExit1 out → onExit2 out) (pc : BitVec 64) :
    ExecAtRaw onExit1 pc ⊢ ExecAtRaw onExit2 pc :=
  execAtRawCore_mono arm64ModelArch himp pc

/-! ## Byte-Level `Memory` Lemmas & `MachineRelProp` Correspondence -/

theorem add_one_add_ofNat64 (addr : BitVec 64) (j : Nat) :
    (addr + 1#64) + BitVec.ofNat 64 j = addr + BitVec.ofNat 64 (j + 1) :=
  add_one_add_ofNat64_core addr j

theorem concat_leBytes32 (w : BitVec 32) :
    ((w.extractLsb' 24 8 ++ w.extractLsb' 16 8) ++ w.extractLsb' 8 8) ++ w.extractLsb' 0 8 = w :=
  concat_leBytes32_core w

/-- Executable instruction fetch from `fragCodeAt pc (leBytes32 word)`. -/
theorem fetchMem_of_fragCodeAt_word {s : State} {pc : BitVec 64} {word : BitVec 32}
    {inst : Instr} {bf : MachineFrag}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hrel : MachineRelProp s (fragCodeAt pc (leBytes32 word) • bf)) :
    Program.pureMem.fetchMem s.mem pc = some inst := by
  obtain ⟨hexec, hr32⟩ := canExec_and_read32_of_fragCodeAt_word_core arm64LinuxCpuView hrel
  change s.mem.canExec pc 4 = true at hexec
  change s.mem.read32 pc = word at hr32
  simp [CpuProgram.fetchMem, halign, hexec, hr32, hdec]

private theorem icache_synced_of_rank_ge_five {st : ICacheState} (h : 5 ≤ st.rank) :
    st = .synced := by
  cases st <;> simp [ICacheState.rank] at h ⊢

theorem allIcacheSynced_4_of_rank_ge_five {s : State} {pc : BitVec 64}
    (h : ∀ i : Nat, i < 4 → 5 ≤ (s.icache (pc + BitVec.ofNat 64 i)).rank) :
    s.allIcacheSynced pc 4 = true := by
  have h0 : s.icache pc = .synced :=
    icache_synced_of_rank_ge_five (by simpa using h 0 (by omega))
  have h1 : s.icache (pc + 1#64) = .synced :=
    icache_synced_of_rank_ge_five (by simpa using h 1 (by omega))
  have h2 : s.icache (pc + 1#64 + 1#64) = .synced := by
    have ha : pc + 1#64 + 1#64 = pc + BitVec.ofNat 64 2 := by bv_omega
    rw [ha]; exact icache_synced_of_rank_ge_five (h 2 (by omega))
  have h3 : s.icache (pc + 1#64 + 1#64 + 1#64) = .synced := by
    have ha : pc + 1#64 + 1#64 + 1#64 = pc + BitVec.ofNat 64 3 := by bv_omega
    rw [ha]; exact icache_synced_of_rank_ge_five (h 3 (by omega))
  simp only [CpuState.allIcacheSynced, h0, h1, h2, h3]; rfl

/-- Executable and I-cache-coherent instruction fetch from `fragCodeAt pc (leBytes32 word)`. -/
theorem fetchState_of_fragCodeAt_word {s : State} {pc : BitVec 64} {word : BitVec 32}
    {inst : Instr} {bf : MachineFrag}
    (hpc : s.pc = pc)
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hrel : MachineRelProp s (fragCodeAt pc (leBytes32 word) • bf)) :
    Program.pureMem.fetchState s = some inst := by
  have hfmem := fetchMem_of_fragCodeAt_word halign hdec hrel
  have hcode : MachineRelProp s (fragCodeAt pc (leBytes32 word)) :=
    machineRelProp_mono hrel ⟨bf, rfl⟩
  have hic := ((machineRelProp_iff_linux s _).mp hcode).2.2.2.1.1
  have hsync_byte : ∀ i : Nat, i < 4 → s.icache (pc + BitVec.ofNat 64 i) = .synced := by
    intro i hi
    have hlen4 : (leBytes32 word).length = 4 := rfl
    have hle64 : (leBytes32 word).length ≤ 2 ^ 64 := by rw [hlen4]; decide
    have hdiff : ((pc + BitVec.ofNat 64 i) - pc).toNat = i := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel]; simp [BitVec.toNat_ofNat]; omega
    have hidx : ((pc + BitVec.ofNat 64 i) - pc).toNat < (leBytes32 word).length := by omega
    have hc : (fragCodeAt pc (leBytes32 word)).codeMem (pc + BitVec.ofNat 64 i) =
        some (Iris.toAgree ⟨(leBytes32 word)[((pc + BitVec.ofNat 64 i) - pc).toNat]'hidx⟩) := by
      simp only [fragCodeAt, hle64, hidx, ↓reduceIte, ↓reduceDIte]
    exact icache_synced_of_rank_ge_five (hic _ _ hc)
  have hall : s.allIcacheSynced pc 4 = true := by
    have h0 : s.icache pc = .synced := by simpa using hsync_byte 0 (by omega)
    have h1 : s.icache (pc + 1#64) = .synced := by simpa using hsync_byte 1 (by omega)
    have h2 : s.icache (pc + 1#64 + 1#64) = .synced := by
      have : pc + 1#64 + 1#64 = pc + BitVec.ofNat 64 2 := by bv_omega
      rw [this]; exact hsync_byte 2 (by omega)
    have h3 : s.icache (pc + 1#64 + 1#64 + 1#64) = .synced := by
      have : pc + 1#64 + 1#64 + 1#64 = pc + BitVec.ofNat 64 3 := by bv_omega
      rw [this]; exact hsync_byte 3 (by omega)
    simp only [CpuState.allIcacheSynced, h0, h1, h2, h3]; rfl
  simp only [CpuProgram.fetchState, hpc, hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hfmem]

/-- Extract `Program.fetchMem` from an I-cache-coherent `Program.fetchState`. -/
theorem fetchMem_of_fetchState {prog : Program} {s : State} {inst : Instr}
    (h : prog.fetchState s = some inst) :
    prog.fetchMem s.mem s.pc = some inst := by
  unfold CpuProgram.fetchState at h
  split at h
  · cases h
  · exact h

theorem allPerm_of_pointwise {m : Memory} {p : Option Perm → Bool} {addr : BitVec 64} {n : Nat}
    (h : ∀ i, i < n → p (m.perm (addr + BitVec.ofNat 64 i)) = true) :
    m.allPerm p addr n = true :=
  allPerm_of_pointwise_core h

theorem metaReadable_eq_not_isLazyFree (m : Memory) (addr : BitVec 64) :
    m.metaReadable addr = !m.isLazyFree addr :=
  metaReadable_eq_not_isLazyFree_core m addr

theorem allNoLazyFree_of_pointwise {m : Memory} {addr : BitVec 64} {n : Nat}
    (h : ∀ i, i < n → m.isLazyFree (addr + BitVec.ofNat 64 i) = false) :
    m.allNoLazyFree addr n = true :=
  allNoLazyFree_of_pointwise_core h

theorem allMetaReadable_of_pointwise {m : Memory} {addr : BitVec 64} {n : Nat}
    (h : ∀ i, i < n → m.isLazyFree (addr + BitVec.ofNat 64 i) = false) :
    m.allMetaReadable addr n = true :=
  allMetaReadable_of_pointwise_core h

theorem readBytes_of_pointwise {m : Memory} {addr : BitVec 64} {bs : List (BitVec 8)}
    (h : ∀ (i : Nat) (hi : i < bs.length), m.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi) :
    m.readBytes addr bs.length = bs :=
  readBytes_of_pointwise_core h

theorem canRead_and_readBytes_of_fragPtsTo {s : State} {addr : BitVec 64} {dq : Iris.DFrac}
    {bs : List (BitVec 8)} {bf : MachineFrag}
    (hrel : MachineRelProp s (fragPtsTo addr dq bs • bf)) :
    bs.length ≤ 2 ^ 64 ∧
    s.mem.canRead addr bs.length = true ∧
    s.mem.readBytes addr bs.length = bs ∧
    (∀ (i : Nat) (hi : i < bs.length), s.mem.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi) :=
  canRead_and_readBytes_of_fragPtsToCore arm64LinuxCpuView hrel

@[simp]
theorem perm_write8 (m : Memory) (addr : BitVec 64) (val : BitVec 8) (a : BitVec 64) :
    (m.write8 addr val).perm a = m.perm a :=
  perm_write8_core m addr val a

@[simp]
theorem read8_write8_self (m : Memory) (addr : BitVec 64) (val : BitVec 8) :
    (m.write8 addr val).read8 addr = val :=
  read8_write8_self_core m addr val

theorem read8_write8_ne (m : Memory) {addr a : BitVec 64} (val : BitVec 8) (hne : a ≠ addr) :
    (m.write8 addr val).read8 a = m.read8 a :=
  read8_write8_ne_core m val hne

@[simp]
theorem isLazyFree_write8_self (m : Memory) (addr : BitVec 64) (val : BitVec 8) :
    (m.write8 addr val).isLazyFree addr = false :=
  isLazyFree_write8_self_core m addr val

theorem cells_write8_ne (m : Memory) {addr a : BitVec 64} (val : BitVec 8) (hne : a ≠ addr) :
    (m.write8 addr val).cells a = m.cells a :=
  cells_write8_ne_core m val hne

@[simp]
theorem perm_writeBytes (m : Memory) (base : BitVec 64) (bs : List (BitVec 8)) (a : BitVec 64) :
    (m.writeBytes base bs).perm a = m.perm a :=
  perm_writeBytes_core m base bs a

theorem writeBytes_pointwise (m : Memory) (base : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length ≤ 2 ^ 64) (a : BitVec 64) :
    (if hIdx : (a - base).toNat < bs.length then
      (m.writeBytes base bs).read8 a = bs[(a - base).toNat]'hIdx ∧
      (m.writeBytes base bs).isLazyFree a = false
    else
      (m.writeBytes base bs).cells a = m.cells a) :=
  writeBytes_pointwise_core m base bs hlen a

theorem write16_eq_writeBytes (m : Memory) (addr : BitVec 64) (v : BitVec 16) :
    m.write16 addr v = m.writeBytes addr (leBytes16 v) :=
  write16_eq_writeBytes_core m addr v

theorem write32_eq_writeBytes (m : Memory) (addr : BitVec 64) (v : BitVec 32) :
    m.write32 addr v = m.writeBytes addr (leBytes32 v) :=
  write32_eq_writeBytes_core m addr v

theorem writeBytes_append (m : Memory) (addr : BitVec 64) (bs1 bs2 : List (BitVec 8)) :
    (m.writeBytes addr bs1).writeBytes (addr + BitVec.ofNat 64 bs1.length) bs2 =
      m.writeBytes addr (bs1 ++ bs2) :=
  writeBytes_append_core m addr bs1 bs2

theorem write64_eq_writeBytes (m : Memory) (addr : BitVec 64) (v : BitVec 64) :
    m.write64 addr v = m.writeBytes addr (leBytes64 v) :=
  write64_eq_writeBytes_core m addr v

theorem write128_eq_writeBytes (m : Memory) (addr : BitVec 64) (v : BitVec 128) :
    m.write128 addr v = m.writeBytes addr (leBytes128 v) :=
  write128_eq_writeBytes_core m addr v

theorem isAnon_write8 (m : Memory) (addr : BitVec 64) (val : BitVec 8) (a : BitVec 64) :
    (m.write8 addr val).isAnon a = m.isAnon a :=
  isAnon_write8_core m addr val a

theorem isAnon_writeBytes (m : Memory) (ea : BitVec 64) (bs : List (BitVec 8)) (a : BitVec 64) :
    (m.writeBytes ea bs).isAnon a = m.isAnon a :=
  isAnon_writeBytes_core m ea bs a

theorem canWrite_of_fragPtsToUninit {s : State} {ea : BitVec 64} {len : Nat} {bf : MachineFrag}
    (hrel : MachineRelProp s (fragPtsToUninit ea len • bf)) :
    len ≤ 2 ^ 64 ∧ s.mem.canWrite ea len = true :=
  canWrite_of_fragPtsToUninitCore arm64LinuxCpuView hrel

theorem machineRelProp_setMem_writeBytes_uninit {s : State} {ea : BitVec 64}
    {newBs : List (BitVec 8)} {bf : MachineFrag}
    (hrel : MachineRelProp s (fragPtsToUninit ea newBs.length • bf)) :
    MachineRelProp (s.setMem (s.mem.writeBytes ea newBs)) (fragPtsTo ea (.own 1) newBs • bf) :=
  machineRelPropCore_setMem_writeBytes_uninit arm64LinuxCpuView
    rfl (MachineRegs.ofState_setMem s _) rfl rfl rfl hrel

/-! ### `wrapSvcState` Frozen-Cell Preservation -/

/-- `wrapSvcState s sRaw = { sRaw with exclMon := none }` whenever `sRaw` preserves frozen
    memory cells, `tpidrEl0`, `cpu`, and already-synced frozen `icache` entries. -/
theorem wrapSvcState_eq_of_preserves_frozen {s sRaw : State}
    (hmem : ∀ a, (s.mem.perm a).frozen = true → sRaw.mem.cells a = s.mem.cells a)
    (htpidr : sRaw.tpidrEl0 = s.tpidrEl0)
    (hic : ∀ a, (s.mem.perm a).frozen = true → s.icache a = .synced →
      sRaw.icache a = .synced := by intro _ _ h; exact h)
    (hcpu : sRaw.cpu = s.cpu := by rfl) :
    wrapSvcState s sRaw = { sRaw with exclMon := none } := by
  unfold wrapSvcState
  have hm : (⟨fun a => if (s.mem.perm a).frozen then s.mem.cells a else sRaw.mem.cells a⟩ : Memory) =
      sRaw.mem := by
    apply Mem.ext
    funext a
    by_cases hf : (s.mem.perm a).frozen = true
    · simp [hf, hmem a hf]
    · simp [hf]
  have hic_eq : (fun a => if (s.mem.perm a).frozen && s.icache a == .synced then .synced else sRaw.icache a) =
      sRaw.icache := by
    funext a
    by_cases hf : (s.mem.perm a).frozen = true
    · cases hs : s.icache a
      · simp [hf]
      · simp [hf]
      · simp [hf]
      · simp [hf]
      · simp [hf]
      · simp [hf, hic a hf hs]
    · simp [hf]
  rw [hm, ← htpidr, hic_eq, ← hcpu]

theorem writeBytes_preserves_frozen {m : Memory} {ea : BitVec 64} {bs : List (BitVec 8)}
    (hcw : m.canWrite ea bs.length = true) :
    ∀ a, (m.perm a).frozen = true → (m.writeBytes ea bs).cells a = m.cells a :=
  writeBytes_preserves_frozen_core hcw

theorem mapZero_preserves_frozen (m : Memory) (base : BitVec 64) (len : Nat) :
    ∀ a, (m.perm a).frozen = true → (m.mapZero base len).cells a = m.cells a :=
  mapZero_preserves_frozen_core m base len

theorem unmapNonFrozen_preserves_frozen (m : Memory) (base : BitVec 64) (len : Nat) :
    ∀ a, (m.perm a).frozen = true → (m.unmapNonFrozen base len).cells a = m.cells a :=
  unmapNonFrozen_preserves_frozen_core m base len

theorem setPermNonFrozen_preserves_frozen (m : Memory) (base : BitVec 64) (len : Nat)
    (newPerm : Perm) :
    ∀ a, (m.perm a).frozen = true → (m.setPermNonFrozen base len newPerm).cells a = m.cells a :=
  setPermNonFrozen_preserves_frozen_core m base len newPerm

theorem isAnon_setPermNonFrozen (m : Memory) (base : BitVec 64) (len : Nat)
    (newPerm : Perm) (a : BitVec 64) :
    (m.setPermNonFrozen base len newPerm).isAnon a = m.isAnon a :=
  isAnon_setPermNonFrozen_core m base len newPerm a

/-! ## Generic Instruction Step & Primitive ISA Rules (`ExecAtRaw`) -/

instance instFragOomNeutral_fragRegs (rb : MachineRegs) : FragOomNeutral (fragRegs rb) := {}
instance instFragOomNeutral_fragTpidr (dq : Iris.DFrac) (tp : BitVec 64) : FragOomNeutral (fragTpidr dq tp) := {}
instance instFragOomNeutral_fragPtsTo (addr : BitVec 64) (dq : Iris.DFrac) (bs : List (BitVec 8)) :
    FragOomNeutral (fragPtsTo addr dq bs) := {}
instance instFragOomNeutral_fragPtsToUninit (addr : BitVec 64) (len : Nat) :
    FragOomNeutral (fragPtsToUninit addr len) := {}
instance instFragOomNeutral_fragProtNone (addr : BitVec 64) (len : Nat) :
    FragOomNeutral (fragProtNone addr len) := {}
instance instFragOomNeutral_fragLazyFree (addr : BitVec 64) (len : Nat) :
    FragOomNeutral (fragLazyFree addr len) := {}
instance instFragOomNeutral_fragCodeAt (addr : BitVec 64) (bs : List (BitVec 8)) :
    FragOomNeutral (fragCodeAt addr bs) := {}
instance instFragOomNeutral_fragAnonRange (addr : BitVec 64) (len : Nat) :
    FragOomNeutral (fragAnonRange addr len) := {}
instance instFragOomNeutral_fragBrk (brkStart brk : BitVec 64) :
    FragOomNeutral (fragBrk brkStart brk) := {}
instance instFragOomNeutral_fragSigActions (acts : BitVec 32 → SigAction) :
    FragOomNeutral (fragSigActions acts) := {}
instance instFragOomNeutral_fragSigAltStack (sas : SigAltStack) :
    FragOomNeutral (fragSigAltStack sas) := {}
instance instFragOomNeutral_fragExclFuel (k : Nat) :
    FragOomNeutral (fragExclFuel k) := {}
instance instFragOomNeutral_fragFdOwn (fd : BitVec 64) (dq : Iris.DFrac) (entry : FdEntry) :
    FragOomNeutral (fragFdOwn fd dq entry) := {}
instance instFragOomNeutral_fragFdCredit (k : Nat) :
    FragOomNeutral (fragFdCredit k) := {}
instance instFragOomNeutral_fragStdin (bs : List (BitVec 8)) :
    FragOomNeutral (fragStdin bs) := {}
instance instFragOomNeutral_fragStdinInteractive (pos : Nat) (avail : List (BitVec 8))
    (queue : List (List (BitVec 8))) (kIn kOut kErr : StdioKind) (closed : BitVec 3)
    (allBytes : Option (List (BitVec 8))) :
    FragOomNeutral (fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes) := {}
instance instFragOomNeutral_fragStdout (bs : List (BitVec 8)) :
    FragOomNeutral (fragStdout bs) := {}
instance instFragOomNeutral_fragStderr (bs : List (BitVec 8)) :
    FragOomNeutral (fragStderr bs) := {}
instance instFragOomNeutral_fragChannelTrace (evs : List StdioChannelEvent) :
    FragOomNeutral (fragChannelTrace evs) := {}
instance instFragOomNeutral_fragFsEntries (dq : Iris.DFrac) (entries : FsPath → Option FsEntry) :
    FragOomNeutral (fragFsEntries dq entries) := {}
instance instFragOomNeutral_fragFsTree (dq : Iris.DFrac) (tree : FsTree) :
    FragOomNeutral (fragFsTree dq tree) := {}
instance instFragOomNeutral_fragSigMask (mask : BitVec 64) :
    FragOomNeutral (fragSigMask mask) := {}
instance instFragOomNeutral_fragSigPending (pend : BitVec 64) :
    FragOomNeutral (fragSigPending pend) := {}

instance instNoOomUPredCore_ownFrag_arm64 (b : MachineFrag) [FragOomNeutral b] :
    NoOomUPredCore arm64LinuxCpuView RegWidth (ownFrag b) :=
  instNoOomUPredCore_ownFrag arm64LinuxCpuView RegWidth b

instance instNoOomUPredCore_ownEffFrag_arm64 (f : EffFrag) :
    NoOomUPredCore arm64LinuxCpuView RegWidth (ownEffFrag f) :=
  instNoOomUPredCore_ownEffFrag arm64LinuxCpuView RegWidth f

instance instNoOomUPredCore_emp_arm64 :
    NoOomUPredCore arm64LinuxCpuView RegWidth (iprop(emp) : Iris.UPred WorldUR) where
  strip n w hv _ :=
    (Iris.BI.true_emp (PROP := Iris.UPred WorldUR)).mp n
      ⟨stripOomWorldCore arm64LinuxCpuView RegWidth w, stripOomWorldCore_validN _ _ hv⟩ trivial

theorem execAtRaw_of_safeRunMon {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : Iris.UPred WorldUR} [hP : NoOomUPredCore arm64LinuxCpuView RegWidth P]
    (h : P ⊢ iprop(∀ (mon : Bool) (s : State), ⌜s.status = .Running ∧ s.pc = pc⌝ -∗
      StateInterpMon mon s -∗ |==> ⌜SafeRunMon onExit mon s⌝)) :
    P ⊢ ExecAtRaw onExit pc :=
  @execAtRawCore_of_safeRunMon _ _ _ arm64ModelArch onExit pc P hP h

/-- Update `StateInterpMon mon s ∗ ownFrag b` to any target monitor bit `mon'` whenever both
    `b` and `b'` own the wildcard exclusive-monitor token `some (.excl ⟨none⟩)` (e.g. `fragRegs`). -/
theorem stateInterpMon_ownFrag_bupd_update_anyMon {mon mon' : Bool} {s s' : State}
    {b b' : MachineFrag}
    (hupd : ∀ bf, MachineRelProp s (b • bf) → MachineRelProp s' (b' • bf))
    (hva : UserVaMapped s.mem → UserVaMapped s'.mem := by intro h; exact h)
    (hsig : SigStateInv s → SigStateInv s' := by
      intro h; exact ⟨by simpa using h.1, by simpa using h.2⟩)
    (hinv : s.fpcr = 0#32 → s'.fpcr = 0#32 := by intro h; exact h)
    (hb : b.exclMon = some (.excl ⟨none⟩) := by rfl)
    (hb' : b'.exclMon = some (.excl ⟨none⟩) := by rfl)
    (hmov : s.sve.pendingMovprfx = none → s'.sve.pendingMovprfx = none := by intro h; exact h)
    (hzva : s'.zvaGranule = s.zvaGranule := by rfl)
    (hcl : s'.cacheLine = s.cacheLine := by rfl)
    (hhw_b : b.hwMon.exclMonAddr = some (.excl ⟨none⟩) := by rfl)
    (hhw_b' : b'.hwMon.exclMonAddr = some (.excl ⟨none⟩) := by rfl)
    (hhw_zva : b'.hwMon.zvaGranule = b.hwMon.zvaGranule := by rfl)
    (hhw_cl : b'.hwMon.cacheLine = b.hwMon.cacheLine := by rfl)
    (hcpu : s'.cpu = s.cpu := by rfl)
    (hhw_cpu : b'.hwMon.cpuBits = b.hwMon.cpuBits := by rfl) :
    iprop(StateInterpMon mon s ∗ ownFrag b) ⊢ |==> iprop(StateInterpMon mon' s' ∗ ownFrag b') :=
  stateInterpOomMon_ownFrag_bupd_update_mon (allowOom := false) (mon := mon) (mon' := mon') hupd
    (fun bf h => by
      rw [hb] at h
      obtain ⟨hbf, _⟩ := exclMonOptRel_op_some_frame_none h
      rw [hb', hbf]
      trivial)
    hva hsig hinv hmov
    (fun bf ⟨haddr, hz, hc, hcb⟩ => by
      refine ⟨?_, ?_, ?_, ?_⟩
      · change ExclMonAddrRel _ (b.hwMon.exclMonAddr • bf.hwMon.exclMonAddr) at haddr
        rw [hhw_b] at haddr
        have hbf : bf.hwMon.exclMonAddr = none := by
          cases h : bf.hwMon.exclMonAddr with
          | none => rfl
          | some e => rw [h] at haddr; exact False.elim haddr
        change ExclMonAddrRel _ (b'.hwMon.exclMonAddr • bf.hwMon.exclMonAddr)
        rw [hhw_b', hbf]; trivial
      · intro ag hag
        change b'.hwMon.zvaGranule • bf.hwMon.zvaGranule = some ag at hag
        rw [hhw_zva] at hag
        dsimp only [arm64LinuxCpuView]; rw [hzva]; exact hz ag hag
      · intro ag hag
        change b'.hwMon.cacheLine • bf.hwMon.cacheLine = some ag at hag
        rw [hhw_cl] at hag
        dsimp only [arm64LinuxCpuView]; rw [hcl]; exact hc ag hag
      · intro ag hag
        change b'.hwMon.cpuBits • bf.hwMon.cpuBits = some ag at hag
        rw [hhw_cpu] at hag
        dsimp only [arm64LinuxCpuView]; rw [hcpu]; exact hcb ag hag)

/-- Update `StateInterpMon mon s ∗ ownFrag b` to a target monitor bit `mon'` and exclusive-monitor
    token `some (.excl ⟨x'⟩)` whenever `b` exclusively owns `some (.excl ⟨x⟩)`. -/
theorem stateInterpMon_ownFrag_bupd_update_setMon {mon mon' : Bool} {s s' : State}
    {b b' : MachineFrag} {x x' : Option Bool}
    (hupd : ∀ bf, MachineRelProp s (b • bf) → MachineRelProp s' (b' • bf))
    (hva : UserVaMapped s.mem → UserVaMapped s'.mem := by intro h; exact h)
    (hsig : SigStateInv s → SigStateInv s' := by
      intro h; exact ⟨by simpa using h.1, by simpa using h.2⟩)
    (hb : b.exclMon = some (.excl ⟨x⟩) := by rfl)
    (hb' : b'.exclMon = some (.excl ⟨x'⟩) := by rfl)
    (hrel' : ExclMonOptRel mon' (some (.excl ⟨x'⟩)) := by trivial)
    (hinv : s.fpcr = 0#32 → s'.fpcr = 0#32 := by intro h; exact h)
    (hmov : s.sve.pendingMovprfx = none → s'.sve.pendingMovprfx = none := by intro h; exact h)
    (hzva : s'.zvaGranule = s.zvaGranule := by rfl)
    (hcl : s'.cacheLine = s.cacheLine := by rfl)
    (hhw_b : ∃ a, b.hwMon.exclMonAddr = some (.excl ⟨a⟩) := by exact ⟨none, rfl⟩)
    (hhw_b' : b'.hwMon.exclMonAddr = some (.excl ⟨none⟩) := by rfl)
    (hhw_zva : b'.hwMon.zvaGranule = b.hwMon.zvaGranule := by rfl)
    (hhw_cl : b'.hwMon.cacheLine = b.hwMon.cacheLine := by rfl)
    (hcpu : s'.cpu = s.cpu := by rfl)
    (hhw_cpu : b'.hwMon.cpuBits = b.hwMon.cpuBits := by rfl) :
    iprop(StateInterpMon mon s ∗ ownFrag b) ⊢ |==> iprop(StateInterpMon mon' s' ∗ ownFrag b') :=
  stateInterpOomMon_ownFrag_bupd_update_mon (allowOom := false) (mon := mon) (mon' := mon') hupd
    (fun bf h => by
      rw [hb] at h
      obtain ⟨hbf, _⟩ := exclMonOptRel_op_some_frame_none h
      rw [hb', hbf]
      exact hrel')
    hva hsig hinv hmov
    (fun bf ⟨haddr, hz, hc, hcb⟩ => by
      rcases hhw_b with ⟨a0, ha0⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · change ExclMonAddrRel _ (b.hwMon.exclMonAddr • bf.hwMon.exclMonAddr) at haddr
        rw [ha0] at haddr
        have hbf : bf.hwMon.exclMonAddr = none := by
          cases h : bf.hwMon.exclMonAddr with
          | none => rfl
          | some e => rw [h] at haddr; exact False.elim haddr
        change ExclMonAddrRel _ (b'.hwMon.exclMonAddr • bf.hwMon.exclMonAddr)
        rw [hhw_b', hbf]; trivial
      · intro ag hag
        change b'.hwMon.zvaGranule • bf.hwMon.zvaGranule = some ag at hag
        rw [hhw_zva] at hag
        dsimp only [arm64LinuxCpuView]; rw [hzva]; exact hz ag hag
      · intro ag hag
        change b'.hwMon.cacheLine • bf.hwMon.cacheLine = some ag at hag
        rw [hhw_cl] at hag
        dsimp only [arm64LinuxCpuView]; rw [hcl]; exact hc ag hag
      · intro ag hag
        change b'.hwMon.cpuBits • bf.hwMon.cpuBits = some ag at hag
        rw [hhw_cpu] at hag
        dsimp only [arm64LinuxCpuView]; rw [hcpu]; exact hcb ag hag)

/-- Update `StateInterpMon mon s ∗ ownFrag b` to set an exact architectural exclusive monitor
    reservation `s'.exclMon = some ⟨ea, sz⟩` (`mon' = true`, `b'.hwMon.exclMonAddr = some (.excl ⟨some (ea, sz)⟩)`). -/
theorem stateInterpMon_ownFrag_bupd_update_setMonAt {mon : Bool} {s s' : State}
    {b b' : MachineFrag} {x : Option Bool} {ea : BitVec 64} {sz : Nat}
    (hupd : ∀ bf, MachineRelProp s (b • bf) → MachineRelProp s' (b' • bf))
    (hexcl' : s'.exclMon = some ⟨ea, sz⟩)
    (hva : UserVaMapped s.mem → UserVaMapped s'.mem := by intro h; exact h)
    (hsig : SigStateInv s → SigStateInv s' := by
      intro h; exact ⟨by simpa using h.1, by simpa using h.2⟩)
    (hb : b.exclMon = some (.excl ⟨x⟩) := by rfl)
    (hb' : b'.exclMon = some (.excl ⟨some true⟩) := by rfl)
    (hinv : s.fpcr = 0#32 → s'.fpcr = 0#32 := by intro h; exact h)
    (hmov : s.sve.pendingMovprfx = none → s'.sve.pendingMovprfx = none := by intro h; exact h)
    (hzva : s'.zvaGranule = s.zvaGranule := by rfl)
    (hcl : s'.cacheLine = s.cacheLine := by rfl)
    (hhw_b : ∃ a, b.hwMon.exclMonAddr = some (.excl ⟨a⟩) := by exact ⟨none, rfl⟩)
    (hhw_b' : b'.hwMon.exclMonAddr = some (.excl ⟨some (ea, sz)⟩) := by rfl)
    (hhw_zva : b'.hwMon.zvaGranule = b.hwMon.zvaGranule := by rfl)
    (hhw_cl : b'.hwMon.cacheLine = b.hwMon.cacheLine := by rfl)
    (hcpu : s'.cpu = s.cpu := by rfl)
    (hhw_cpu : b'.hwMon.cpuBits = b.hwMon.cpuBits := by rfl) :
    iprop(StateInterpMon mon s ∗ ownFrag b) ⊢ |==> iprop(StateInterpMon true s' ∗ ownFrag b') :=
  stateInterpOomMon_ownFrag_bupd_update_mon (allowOom := false) (mon := mon) (mon' := true) hupd
    (fun bf h => by
      rw [hb] at h
      obtain ⟨hbf, _⟩ := exclMonOptRel_op_some_frame_none h
      rw [hb', hbf]
      rfl)
    hva hsig hinv hmov
    (fun bf ⟨haddr, hz, hc, hcb⟩ => by
      rcases hhw_b with ⟨a0, ha0⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · change ExclMonAddrRel _ (b.hwMon.exclMonAddr • bf.hwMon.exclMonAddr) at haddr
        rw [ha0] at haddr
        have hbf : bf.hwMon.exclMonAddr = none := by
          cases h : bf.hwMon.exclMonAddr with
          | none => rfl
          | some e => rw [h] at haddr; exact False.elim haddr
        change ExclMonAddrRel (s'.exclMon.map fun m => (m.addr, m.size))
          (b'.hwMon.exclMonAddr • bf.hwMon.exclMonAddr)
        rw [hhw_b', hbf, hexcl']; rfl
      · intro ag hag
        change b'.hwMon.zvaGranule • bf.hwMon.zvaGranule = some ag at hag
        rw [hhw_zva] at hag
        dsimp only [arm64LinuxCpuView]; rw [hzva]; exact hz ag hag
      · intro ag hag
        change b'.hwMon.cacheLine • bf.hwMon.cacheLine = some ag at hag
        rw [hhw_cl] at hag
        dsimp only [arm64LinuxCpuView]; rw [hcl]; exact hc ag hag
      · intro ag hag
        change b'.hwMon.cpuBits • bf.hwMon.cpuBits = some ag at hag
        rw [hhw_cpu] at hag
        dsimp only [arm64LinuxCpuView]; rw [hcpu]; exact hcb ag hag)

theorem execAtRaw_intro_exclFuel {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : Iris.UPred WorldUR}
    (h : ∀ k : Nat, iprop(ownFrag (fragExclFuel k) ∗ P) ⊢ ExecAtRaw onExit pc) :
    P ⊢ ExecAtRaw onExit pc :=
  execAtRawCore_intro_exclFuel arm64ModelArch h

theorem execAtRaw_materialize_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : Iris.UPred WorldUR} (addr : BitVec 64) (len : Nat)
    (h : ∀ bs : List (BitVec 8), bs.length = len →
      iprop(ownFrag (fragPtsTo addr (.own 1) bs) ∗ P) ⊢ ExecAtRaw onExit pc) :
    iprop(ownFrag (fragPtsToUninit addr len) ∗ P) ⊢ ExecAtRaw onExit pc :=
  execAtRawCore_materialize_uninit arm64ModelArch addr len h

/-- Case-split on `.gib64` VA-slot count under `ExecAtRaw`: in strict mode (`allowOom = false`),
    `k ≤ VaGranularity.gib64.numSlots`; in OOM mode (`allowOom = true`), mints persistent
    `ownFrag fragOomAllowed`. -/
theorem execAtRaw_vaSlots_le_or_oom {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {k : Nat} {P : Iris.UPred WorldUR}
    (hStrict : k ≤ VaGranularity.gib64.numSlots →
      iprop(ownFrag (fragVaSlots k) ∗ P) ⊢ ExecAtRaw onExit pc)
    (hOom : iprop(ownFrag fragOomAllowed ∗ ownFrag (fragVaSlots k) ∗ P) ⊢ ExecAtRaw onExit pc) :
    iprop(ownFrag (fragVaSlots k) ∗ P) ⊢ ExecAtRaw onExit pc :=
  execAtRawCore_vaSlots_le_or_oom arm64ModelArch hStrict hOom

/-- OOM- and exclusive-monitor-aware generic relational single-step transition rule for any
    instruction `word` decoding to `inst` at 4-byte aligned `pc`. -/
theorem step_exec_rel_oom_mon_raw {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {word : BitVec 32}
    {inst : Instr} {P : Iris.UPred WorldUR} {Q : BitVec 64 → Iris.UPred WorldUR}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hready : ∀ (allowOom mon : Bool) (s : State), s.status = .Running → s.pc = pc →
      Program.pureMem.fetchState s = some inst →
      iprop(StateInterpOomMon allowOom mon s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P) ⊢
        |==> ⌜arm64ExclMonReady Program.pureMem s mon⌝)
    (hstep : ∀ (allowOom mon : Bool) (s : State), s.status = .Running → s.pc = pc →
      Program.pureMem.fetchState s = some inst →
      ∀ s' : State, Step Program.pureMem s s' →
        iprop(StateInterpOomMon allowOom mon s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P) ⊢
          |==> (iprop(⌜allowOom = true ∧ s'.status = .OutOfMemory ∧ s'.mem = s.mem⌝) ∨
            ∃ nextPc : BitVec 64,
              iprop(⌜s'.status = .Running ∧ s'.pc = nextPc⌝ ∗
                    StateInterpOomMon allowOom (arm64ExclMonNext Program.pureMem s s' mon) s' ∗ Q nextPc))) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P ∗
      (∀ nextPc : BitVec 64, Q nextPc -∗ ExecAtRaw onExit nextPc)) ⊢
      ExecAtRaw onExit pc :=
  have hfetch_pre : ∀ (allowOom mon : Bool) (s : State), s.pc = pc →
      iprop(StateInterpOomMon allowOom mon s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P) ⊢
      iprop(⌜Program.pureMem.fetchState s = some inst⌝ ∗
        (StateInterpOomMon allowOom mon s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P)) :=
    fun allowOom mon s hpc => by
      refine assert_pure_l ?_
      refine Iris.BI.sep_assoc.mpr.trans ?_
      refine (Iris.BI.sep_mono (stateInterpOomMon_ownFrag_rel_va_sig allowOom mon s (fragCodeAt pc (leBytes32 word))) .rfl).trans ?_
      refine pure_sep_elim_l fun ⟨_, _, hrel_code⟩ => ?_
      apply Iris.BI.pure_intro
      have hrel_strict : MachineRelProp s (fragCodeAt pc (leBytes32 word)) := by
        have h := machineRelPropOomCore_stripOom arm64LinuxCpuView hrel_code
        rwa [stripOom_of_neutral] at h
      exact fetchState_of_fragCodeAt_word (bf := Iris.UORA.unit) hpc halign hdec (by
        rw [Iris.ORA.comm, Iris.UORA.unit_left_id]
        exact hrel_strict)
  step_exec_rel_oom_mon_raw_core arm64ModelArch
    (fun allowOom mon s hrun hpc =>
      (hfetch_pre allowOom mon s hpc).trans (pure_sep_elim_l fun hfetch => hready allowOom mon s hrun hpc hfetch))
    (fun allowOom mon s hrun hpc s' hmstep =>
      (hfetch_pre allowOom mon s hpc).trans (pure_sep_elim_l fun hfetch => hstep allowOom mon s hrun hpc hfetch s' hmstep))

/-- Exclusive-monitor-aware generic relational single-step transition rule for any instruction
    `word` decoding to `inst` at 4-byte aligned `pc` (OOM-neutral strict specialization). -/
theorem step_exec_rel_mon_raw {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {word : BitVec 32}
    {inst : Instr} {P : Iris.UPred WorldUR} {Q : BitVec 64 → Iris.UPred WorldUR}
    [hP : NoOomUPredCore arm64LinuxCpuView RegWidth P]
    [hQ : ∀ nextPc, NoOomUPredCore arm64LinuxCpuView RegWidth (Q nextPc)]
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hready : ∀ (mon : Bool) (s : State), s.status = .Running → s.pc = pc →
      Program.pureMem.fetchState s = some inst →
      iprop(StateInterpMon mon s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P) ⊢
        |==> ⌜arm64ExclMonReady Program.pureMem s mon⌝)
    (hstep : ∀ (mon : Bool) (s : State), s.status = .Running → s.pc = pc →
      Program.pureMem.fetchState s = some inst →
      ∀ s' : State, Step Program.pureMem s s' →
        iprop(StateInterpMon mon s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P) ⊢
          |==> ∃ nextPc : BitVec 64,
            iprop(⌜s'.status = .Running ∧ s'.pc = nextPc⌝ ∗
                  StateInterpMon (arm64ExclMonNext Program.pureMem s s' mon) s' ∗ Q nextPc)) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P ∗
      (∀ nextPc : BitVec 64, Q nextPc -∗ ExecAtRaw onExit nextPc)) ⊢
      ExecAtRaw onExit pc :=
  have hfetch_pre : ∀ (mon : Bool) (s : State), s.pc = pc →
      iprop(StateInterpMon mon s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P) ⊢
      iprop(⌜Program.pureMem.fetchState s = some inst⌝ ∗
        (StateInterpMon mon s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P)) :=
    fun mon s hpc => by
      refine assert_pure_l ?_
      refine Iris.BI.sep_assoc.mpr.trans ?_
      refine (Iris.BI.sep_mono (stateInterpMon_ownFrag_rel mon s (fragCodeAt pc (leBytes32 word))) .rfl).trans ?_
      refine pure_sep_elim_l fun hrel_code => ?_
      apply Iris.BI.pure_intro
      exact fetchState_of_fragCodeAt_word (bf := Iris.UORA.unit) hpc halign hdec (by
        rw [Iris.ORA.comm, Iris.UORA.unit_left_id]
        exact hrel_code)
  @step_exec_rel_mon_raw_core _ _ _ arm64ModelArch onExit pc
    (ownFrag (fragCodeAt pc (leBytes32 word))) P Q
    (instNoOomUPredCore_ownFrag_arm64 _) hP hQ
    (fun mon s hrun hpc =>
      (hfetch_pre mon s hpc).trans (pure_sep_elim_l fun hfetch => hready mon s hrun hpc hfetch))
    (fun mon s hrun hpc s' hmstep =>
      (hfetch_pre mon s hpc).trans (pure_sep_elim_l fun hfetch => hstep mon s hrun hpc hfetch s' hmstep))

/-- OOM-aware generic relational single-step transition rule for any non-`STXR`/non-`STXP`
    instruction `word` decoding to `inst` at 4-byte aligned `pc`, parameterized by
    `allowOom : Bool` and `mon : Bool`. -/
theorem step_exec_rel_oom_raw {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {word : BitVec 32}
    {inst : Instr} {P : Iris.UPred WorldUR} {Q : BitVec 64 → Iris.UPred WorldUR}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hstep : ∀ (allowOom mon : Bool) (s : State), s.status = .Running → s.pc = pc →
      Program.pureMem.fetchState s = some inst →
      ∀ s' : State, Step Program.pureMem s s' →
        iprop(StateInterpOomMon allowOom mon s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P) ⊢
          |==> (iprop(⌜allowOom = true ∧ s'.status = .OutOfMemory ∧ s'.mem = s.mem⌝) ∨
            ∃ nextPc : BitVec 64,
              iprop(⌜s'.status = .Running ∧ s'.pc = nextPc⌝ ∗
                    StateInterpOomMon allowOom (arm64ExclMonNext Program.pureMem s s' mon) s' ∗ Q nextPc)))
    (h_not_stx : (∀ sz rel rs rn rt, inst ≠ .stxr sz rel rs rn rt) ∧
      (∀ sz rel rs rn rt rt2, inst ≠ .stxp sz rel rs rn rt rt2) := by
      exact ⟨(fun _ _ _ _ _ h => by cases h), (fun _ _ _ _ _ _ h => by cases h)⟩) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P ∗
      (∀ nextPc : BitVec 64, Q nextPc -∗ ExecAtRaw onExit nextPc)) ⊢
      ExecAtRaw onExit pc :=
  step_exec_rel_oom_mon_raw halign hdec
    (fun _ _ _ _ _ hfetch =>
      (Iris.BI.pure_intro (arm64ExclMonReady_of_not_stx (fetchMem_of_fetchState hfetch) h_not_stx.1 h_not_stx.2)).trans
        Iris.BIUpdate.intro)
    hstep

/-- Generic relational single-step transition rule for any non-`STXR`/non-`STXP` instruction
    `word` decoding to `inst` at 4-byte aligned `pc`. -/
theorem step_exec_rel_raw {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {word : BitVec 32}
    {inst : Instr} {P : Iris.UPred WorldUR} {Q : BitVec 64 → Iris.UPred WorldUR}
    [hP : NoOomUPredCore arm64LinuxCpuView RegWidth P]
    [hQ : ∀ nextPc, NoOomUPredCore arm64LinuxCpuView RegWidth (Q nextPc)]
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hstep : ∀ (mon : Bool) (s : State), s.status = .Running → s.pc = pc →
      Program.pureMem.fetchState s = some inst →
      ∀ s' : State, Step Program.pureMem s s' →
        iprop(StateInterpMon mon s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P) ⊢
          |==> ∃ nextPc : BitVec 64,
            iprop(⌜s'.status = .Running ∧ s'.pc = nextPc⌝ ∗
                  StateInterpMon (arm64ExclMonNext Program.pureMem s s' mon) s' ∗ Q nextPc))
    (h_not_stx : (∀ sz rel rs rn rt, inst ≠ .stxr sz rel rs rn rt) ∧
      (∀ sz rel rs rn rt rt2, inst ≠ .stxp sz rel rs rn rt rt2) := by
      exact ⟨(fun _ _ _ _ _ h => by cases h), (fun _ _ _ _ _ _ h => by cases h)⟩) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P ∗
      (∀ nextPc : BitVec 64, Q nextPc -∗ ExecAtRaw onExit nextPc)) ⊢
      ExecAtRaw onExit pc :=
  step_exec_rel_mon_raw halign hdec
    (fun _ _ _ _ hfetch =>
      (Iris.BI.pure_intro (arm64ExclMonReady_of_not_stx (fetchMem_of_fetchState hfetch) h_not_stx.1 h_not_stx.2)).trans
        Iris.BIUpdate.intro)
    hstep

/-- Deterministic single-step transition rule for any non-`SVC #0`, non-`STXR`/non-`STXP`
    instruction `word` decoding to `inst` at 4-byte aligned `pc`. -/
theorem step_exec_raw {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {word : BitVec 32}
    {inst : Instr} {P : Iris.UPred WorldUR} {Q : BitVec 64 → Iris.UPred WorldUR}
    [NoOomUPredCore arm64LinuxCpuView RegWidth P]
    [∀ nextPc, NoOomUPredCore arm64LinuxCpuView RegWidth (Q nextPc)]
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hstep : ∀ (mon : Bool) (s : State), s.status = .Running → s.pc = pc →
      Program.pureMem.fetchState s = some inst →
      iprop(StateInterpMon mon s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P) ⊢
        |==> ∃ nextPc : BitVec 64,
          iprop(⌜(execInstPure inst s).status = .Running ∧
                 (execInstPure inst s).pc = nextPc⌝ ∗
                StateInterpMon (arm64ExclMonNext Program.pureMem s (execInstPure inst s) mon)
                  (execInstPure inst s) ∗ Q nextPc))
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h)
    (h_not_stx : (∀ sz rel rs rn rt, inst ≠ .stxr sz rel rs rn rt) ∧
      (∀ sz rel rs rn rt rt2, inst ≠ .stxp sz rel rs rn rt rt2) := by
      exact ⟨(fun _ _ _ _ _ h => by cases h), (fun _ _ _ _ _ _ h => by cases h)⟩)
    (hdet : inst.isDetPure = true := by rfl) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P ∗
      (∀ nextPc : BitVec 64, Q nextPc -∗ ExecAtRaw onExit nextPc)) ⊢
      ExecAtRaw onExit pc :=
  step_exec_rel_raw halign hdec (fun mon s hrun hpc hfetch s' hmstep => by
    have hmov_pre :
        iprop(StateInterpMon mon s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P) ⊢
        iprop(⌜s.sve.pendingMovprfx = none⌝ ∗
          (StateInterpMon mon s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P)) := by
      refine assert_pure_l ?_
      refine Iris.BI.sep_assoc.mpr.trans ?_
      exact (Iris.BI.sep_mono (stateInterpMon_ownFrag_pendingMovprfx mon s _) .rfl).trans Iris.BI.sep_elim_left
    refine hmov_pre.trans (pure_sep_elim_l fun hmov => ?_)
    rw [step_pureMem_non_svc_eq hfetch h_not_svc hmov hmstep hdet]
    exact hstep mon s hrun hpc hfetch) h_not_stx

/-- Canonical 32-bit machine encoding of `SVC #0` (`0xd4000001`). -/
def svc0Word : BitVec 32 := 0xd4000001#32

theorem decode_svc0Word : Arm64.decode svc0Word = some (.system false 0#16) := rfl

/-- Update the authoritative `StateInterpMon` SVE state (preserving `pendingMovprfx = none`). -/
theorem stateInterpMon_setSve (mon : Bool) (s : State) (sve' : SveState)
    (hmov : sve'.pendingMovprfx = none := by rfl) :
    StateInterpMon mon s ⊢ |==> StateInterpMon mon { s with sve := sve' } := by
  have h0 : StateInterpMon mon s ⊢ iprop(StateInterpMon mon s ∗ ownFrag ({} : MachineFrag)) := by
    rw [ownFrag_unit]; exact Iris.BI.sep_emp.mpr
  have h1 : iprop(StateInterpMon mon s ∗ ownFrag ({} : MachineFrag)) ⊢
      iprop(|==> (StateInterpMon mon { s with sve := sve' } ∗ ownFrag ({} : MachineFrag))) :=
    stateInterpMon_ownFrag_bupd_update (fun _ hrel => hrel) (fun h => h) (fun h => h)
      (hmov := fun _ => hmov)
  exact h0.trans (h1.trans (Iris.BIUpdate.mono Iris.BI.sep_elim_left))

/-- Update the authoritative `StateInterp` SVE state (preserving `pendingMovprfx = none`). -/
theorem stateInterp_setSve (s : State) (sve' : SveState)
    (hmov : sve'.pendingMovprfx = none := by rfl) :
    StateInterp s ⊢ |==> StateInterp { s with sve := sve' } :=
  stateInterpMon_setSve false s sve' hmov

/-- Relational `SVC #0` single-step transition rule at 4-byte aligned `pc`, quantifying over every
    post-state `sRaw` satisfying `Syscall.standard s sRaw` (wrapped by `wrapSvcState s sRaw`).
    Executing `SVC #0` clears the local exclusive monitor (`mon' = false`, i.e. `StateInterp s'`). -/
theorem step_exec_svc_raw {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : Iris.UPred WorldUR} {Q : BitVec 64 → Iris.UPred WorldUR}
    [NoOomUPredCore arm64LinuxCpuView RegWidth P]
    [∀ nextPc, NoOomUPredCore arm64LinuxCpuView RegWidth (Q nextPc)]
    (halign : pc.toNat % 4 = 0)
    (hstep : ∀ (mon : Bool) (s : State), s.status = .Running → s.pc = pc →
      ∀ sRaw : State, Syscall.standard s sRaw →
        let s' := wrapSvcState s sRaw
        iprop(StateInterpMon mon s ∗ ownFrag (fragCodeAt pc (leBytes32 svc0Word)) ∗ P) ⊢
          |==> ∃ nextPc : BitVec 64,
            iprop(⌜s'.status = .Running ∧ s'.pc = nextPc⌝ ∗
                  StateInterp s' ∗ Q nextPc)) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 svc0Word)) ∗ P ∗
      (∀ nextPc : BitVec 64, Q nextPc -∗ ExecAtRaw onExit nextPc)) ⊢
      ExecAtRaw onExit pc :=
  step_exec_rel_raw halign decode_svc0Word fun mon s hrun hpc hfetch s' hmstep => by
    rw [arm64ExclMonNext_svc hfetch]
    have hmov_pre :
        iprop(StateInterpMon mon s ∗ ownFrag (fragCodeAt pc (leBytes32 svc0Word)) ∗ P) ⊢
        iprop(⌜s.sve.pendingMovprfx = none⌝ ∗
          (StateInterpMon mon s ∗ ownFrag (fragCodeAt pc (leBytes32 svc0Word)) ∗ P)) := by
      refine assert_pure_l ?_
      refine Iris.BI.sep_assoc.mpr.trans ?_
      exact (Iris.BI.sep_mono (stateInterpMon_ownFrag_pendingMovprfx mon s _) .rfl).trans Iris.BI.sep_elim_left
    refine hmov_pre.trans (pure_sep_elim_l fun hmov => ?_)
    obtain ⟨sRaw, sve', hsRaw, _, hmov', rfl⟩ := (step_pureMem_svc_iff hrun hfetch hmov).mp hmstep
    refine (hstep mon s hrun hpc sRaw hsRaw).trans ?_
    refine (Iris.BIUpdate.mono (Iris.BI.exists_elim fun nextPc => ?_)).trans Iris.BIUpdate.trans
    refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono (stateInterp_setSve _ sve' hmov') .rfl)).trans ?_
    refine (Iris.BI.sep_mono .rfl Iris.BIUpdate.frame_right).trans ?_
    refine (Iris.BI.sep_symm.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_symm))).trans ?_
    exact Iris.BIUpdate.mono (Iris.BI.exists_intro_trans nextPc .rfl)

/-- Witness `evalSvcRel Syscall.standard s s'` from a deterministic characterization of all
    `Syscall.standard` successors of `s`. -/
theorem evalSvcRel_standard_of_det {s s' : State}
    (hdet : ∀ sRaw, Syscall.standard s sRaw → wrapSvcState s sRaw = s')
    (hvl : s'.sve.vlLen = s.sve.vlLen := by rfl)
    (hmov : s'.sve.pendingMovprfx = none := by rfl) :
    evalSvcRel Syscall.standard s s' := by
  obtain ⟨sRaw, hsRaw⟩ := syscall_standard_total s
  refine ⟨sRaw, s'.sve, hsRaw, hvl, hmov, ?_⟩
  rw [hdet sRaw hsRaw]

/-- Deterministic `SVC #0` single-step transition rule at 4-byte aligned `pc`: collapses
    relational branching to a single concrete post-state `s'` whenever every `Syscall.standard`
    successor wraps to `s'`. -/
theorem step_exec_det_svc_raw {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : Iris.UPred WorldUR} {Q : BitVec 64 → Iris.UPred WorldUR}
    [NoOomUPredCore arm64LinuxCpuView RegWidth P]
    [∀ nextPc, NoOomUPredCore arm64LinuxCpuView RegWidth (Q nextPc)]
    (halign : pc.toNat % 4 = 0)
    (hstep : ∀ (mon : Bool) (s : State), s.status = .Running → s.pc = pc →
      iprop(StateInterpMon mon s ∗ ownFrag (fragCodeAt pc (leBytes32 svc0Word)) ∗ P) ⊢
        ∃ s' : State,
          iprop(⌜∀ sRaw, Syscall.standard s sRaw → wrapSvcState s sRaw = s'⌝ ∗
            |==> ∃ nextPc : BitVec 64,
              iprop(⌜s'.status = .Running ∧ s'.pc = nextPc⌝ ∗
                    StateInterp s' ∗ Q nextPc))) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 svc0Word)) ∗ P ∗
      (∀ nextPc : BitVec 64, Q nextPc -∗ ExecAtRaw onExit nextPc)) ⊢
      ExecAtRaw onExit pc :=
  step_exec_svc_raw halign fun mon s hrun hpc sRaw hsRaw => by
    refine (hstep mon s hrun hpc).trans ?_
    refine Iris.BI.exists_elim fun s' => ?_
    refine pure_sep_elim_l fun hdet => ?_
    rw [hdet sRaw hsRaw]

private structure VaOk (m : Memory) : Prop where
  ok : UserVaMapped m

private def VaMono (f : State → State) : Prop :=
  ∀ s, VaOk s.mem → VaOk (f s).mem

private theorem vaMono_ite {c : Prop} [inst : Decidable c] {a b : State}
    (ha : VaOk a.mem) (hb : VaOk b.mem) :
    VaOk (if c then a else b).mem := by
  cases inst
  · exact hb
  · exact ha

private theorem perm_write16 (m : Memory) (addr : BitVec 64) (val : BitVec 16) (a : BitVec 64) :
    (m.write16 addr val).perm a = m.perm a := by
  simp [Mem.write16]

private theorem perm_write32 (m : Memory) (addr : BitVec 64) (val : BitVec 32) (a : BitVec 64) :
    (m.write32 addr val).perm a = m.perm a := by
  simp [Mem.write32]

private theorem perm_write64 (m : Memory) (addr : BitVec 64) (val : BitVec 64) (a : BitVec 64) :
    (m.write64 addr val).perm a = m.perm a := by
  simp [Mem.write64]

private theorem perm_write128 (m : Memory) (addr : BitVec 64) (val : BitVec 128) (a : BitVec 64) :
    (m.write128 addr val).perm a = m.perm a := by
  simp [Mem.write128, perm_write64]

private theorem perm_writeSized (m : Memory) (sz : MemWidth) (addr : BitVec 64) (val : BitVec 64)
    (a : BitVec 64) :
    (m.writeSized sz addr val).perm a = m.perm a := by
  cases sz <;> simp [Mem.writeSized, perm_write16, perm_write32, perm_write64]

private theorem perm_writeSimdSized (m : Memory) (sz : SimdMemSize) (addr : BitVec 64)
    (val : BitVec 128) (a : BitVec 64) :
    (m.writeSimdSized sz addr val).perm a = m.perm a := by
  cases sz <;> simp [Mem.writeSimdSized, perm_write16, perm_write32, perm_write64, perm_write128]

private theorem perm_simdStoreRegs (sz : SimdMemSize) (rd : BitVec 5 → BitVec 128) :
    ∀ (k : Nat) (vt : BitVec 5) (ea : BitVec 64) (m : Memory) (a : BitVec 64),
      (simdStoreRegs sz rd k vt ea m).perm a = m.perm a
  | 0, _, _, _, _ => rfl
  | k + 1, vt, ea, m, a => by
    unfold simdStoreRegs
    rw [perm_simdStoreRegs sz rd k, perm_writeSimdSized]

private theorem vaOk_ite_fst {β : Type} {c : Prop} [inst : Decidable c] {a b : Memory × β}
    (ha : VaOk a.1) (hb : VaOk b.1) :
    VaOk (if c then a else b).1 := by
  cases inst
  · exact hb
  · exact ha

private theorem vaOk_write8 {m : Memory} {addr : BitVec 64} {val : BitVec 8}
    (hva : VaOk m) : VaOk (m.write8 addr val) :=
  ⟨fun a hm => hva.ok a (by rwa [perm_write8] at hm)⟩

private theorem vaOk_write16 {m : Memory} {addr : BitVec 64} {val : BitVec 16}
    (hva : VaOk m) : VaOk (m.write16 addr val) :=
  ⟨fun a hm => hva.ok a (by rwa [perm_write16] at hm)⟩

private theorem vaOk_write32 {m : Memory} {addr : BitVec 64} {val : BitVec 32}
    (hva : VaOk m) : VaOk (m.write32 addr val) :=
  ⟨fun a hm => hva.ok a (by rwa [perm_write32] at hm)⟩

private theorem vaOk_write64 {m : Memory} {addr : BitVec 64} {val : BitVec 64}
    (hva : VaOk m) : VaOk (m.write64 addr val) :=
  ⟨fun a hm => hva.ok a (by rwa [perm_write64] at hm)⟩

private theorem vaOk_writeBytes {m : Memory} {base : BitVec 64} {bs : List (BitVec 8)}
    (hva : VaOk m) : VaOk (m.writeBytes base bs) :=
  ⟨fun a hm => hva.ok a (by rwa [perm_writeBytes] at hm)⟩

private theorem vaOk_writeSized {m : Memory} {sz : MemWidth} {addr val : BitVec 64}
    (hva : VaOk m) : VaOk (m.writeSized sz addr val) :=
  ⟨fun a hm => hva.ok a (by rwa [perm_writeSized] at hm)⟩

private theorem vaOk_writeSimdSized {m : Memory} {sz : SimdMemSize} {addr : BitVec 64}
    {val : BitVec 128} (hva : VaOk m) : VaOk (m.writeSimdSized sz addr val) :=
  ⟨fun a hm => hva.ok a (by rwa [perm_writeSimdSized] at hm)⟩

private theorem vaOk_simdStoreRegs {sz : SimdMemSize} {rd : BitVec 5 → BitVec 128}
    {k : Nat} {vt : BitVec 5} {ea : BitVec 64} {m : Memory}
    (hva : VaOk m) : VaOk (simdStoreRegs sz rd k vt ea m) :=
  ⟨fun a hm => hva.ok a (by rwa [perm_simdStoreRegs] at hm)⟩

private theorem vaOk_simdStoreRegsUntag {untag : BitVec 64 → BitVec 64} {sz : SimdMemSize}
    {rd : BitVec 5 → BitVec 128} :
    ∀ {k : Nat} {vt : BitVec 5} {ea : BitVec 64} {m : Memory},
      VaOk m → VaOk (simdStoreRegsUntag untag sz rd k vt ea m)
  | 0, _, _, _, hva => hva
  | k + 1, vt, ea, _, hva =>
    vaOk_simdStoreRegsUntag (k := k) (vt := vt + 1#5) (ea := ea + BitVec.ofNat 64 sz.bytes)
      (vaOk_writeSimdSized hva)

private theorem vaOk_zeroNonFrozen {m : Memory} {base : BitVec 64} {len : Nat}
    (hva : VaOk m) : VaOk (m.zeroNonFrozen base len) := ⟨by
  intro a hm; apply hva.ok a
  cases h : ((a - base).toNat < len && (m.perm a).mapped && !(m.perm a).frozen)
  · have hcells : (m.zeroNonFrozen base len).cells a = m.cells a := by
      unfold Mem.zeroNonFrozen; simp only [h, Bool.false_eq_true, ↓reduceIte]
    simpa [Mem.perm, hcells] using hm
  · simp only [Bool.and_eq_true] at h; exact h.1.2⟩

private theorem vaOk_madvFreeNonFrozen {m : Memory} {base : BitVec 64} {len : Nat}
    (hva : VaOk m) : VaOk (m.madvFreeNonFrozen base len) := ⟨by
  intro a hm; apply hva.ok a
  cases h : ((a - base).toNat < len && (m.perm a).mapped && !(m.perm a).frozen)
  · have hcells : (m.madvFreeNonFrozen base len).cells a = m.cells a := by
      unfold Mem.madvFreeNonFrozen; simp only [h, Bool.false_eq_true, ↓reduceIte]
    simpa [Mem.perm, hcells] using hm
  · simp only [Bool.and_eq_true] at h; exact h.1.2⟩

private theorem vaOk_setPermNonFrozen {m : Memory} {base : BitVec 64} {len : Nat} {p : Perm}
    (hva : VaOk m) : VaOk (m.setPermNonFrozen base len p) := ⟨by
  intro a hm; apply hva.ok a
  cases h : ((a - base).toNat < len && (m.perm a).mapped && !(m.perm a).frozen)
  · have hcells : (m.setPermNonFrozen base len p).cells a = m.cells a := by
      unfold Mem.setPermNonFrozen; simp only [h, Bool.false_eq_true, ↓reduceIte]
    simpa [Mem.perm, hcells] using hm
  · simp only [Bool.and_eq_true] at h; exact h.1.2⟩

private theorem vaOk_unmapNonFrozen {m : Memory} {base : BitVec 64} {len : Nat}
    (hva : VaOk m) : VaOk (m.unmapNonFrozen base len) := ⟨by
  intro a hm; apply hva.ok a
  cases h : ((a - base).toNat < len && !(m.perm a).frozen)
  · have hcells : (m.unmapNonFrozen base len).cells a = m.cells a := by
      unfold Mem.unmapNonFrozen; simp only [h, Bool.false_eq_true, ↓reduceIte]
    simpa [Mem.perm, hcells] using hm
  · have hcells : (m.unmapNonFrozen base len).cells a = none := by
      unfold Mem.unmapNonFrozen; simp only [h, ↓reduceIte]
    simp [Mem.perm, hcells] at hm⟩

private theorem va_lt_of_sub_lt {a base : BitVec 64} {len : Nat}
    (hlim : base.toNat + len ≤ USER_VA_LIMIT)
    (hsub : (a - base).toNat < len) :
    a.toNat < USER_VA_LIMIT := by
  have ha : base + (a - base) = a := by rw [BitVec.add_comm, BitVec.sub_add_cancel]
  have hlim_u64 : USER_VA_LIMIT < 2 ^ 64 := by decide
  have hsum_lt : base.toNat + (a - base).toNat < 2 ^ 64 := by omega
  have htoNat : (base + (a - base)).toNat = base.toNat + (a - base).toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt hsum_lt]
  rw [ha] at htoNat
  omega

private theorem vaOk_mapZero {m : Memory} {base : BitVec 64} {len : Nat}
    (hlim : base.toNat + len ≤ USER_VA_LIMIT)
    (hva : VaOk m) : VaOk (m.mapZero base len) := ⟨by
  intro a hm
  cases h : ((a - base).toNat < len && !(m.perm a).mapped)
  · have hcells : (m.mapZero base len).cells a = m.cells a := by
      unfold Mem.mapZero; simp only [h, Bool.false_eq_true, ↓reduceIte]
    exact hva.ok a (by simpa [Mem.perm, hcells] using hm)
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact va_lt_of_sub_lt hlim h.1⟩

private theorem vaOk_remapRw {m : Memory} {oldBase : BitVec 64} {oldSize : Nat}
    {newBase : BitVec 64} {newSize : Nat}
    (hlim : newBase.toNat + newSize ≤ USER_VA_LIMIT)
    (hva : VaOk m) : VaOk (m.remapRw oldBase oldSize newBase newSize) := ⟨by
  intro a hm
  by_cases hf : (m.perm a).frozen = true
  · have hmap : (m.perm a).mapped = true := by
      cases hp : m.perm a with
      | none => rw [hp] at hf; cases hf
      | some _ => rfl
    exact hva.ok a hmap
  · by_cases hnew : (a - newBase).toNat < newSize
    · exact va_lt_of_sub_lt hlim hnew
    · by_cases hold : (a - oldBase).toNat < oldSize
      · have hcells : (m.remapRw oldBase oldSize newBase newSize).cells a = none := by
          unfold Mem.remapRw; simp only [hf, hnew, hold, Bool.false_eq_true, ↓reduceIte]
        simp [Mem.perm, hcells] at hm
      · have hcells : (m.remapRw oldBase oldSize newBase newSize).cells a = m.cells a := by
          unfold Mem.remapRw; simp only [hf, hnew, hold, Bool.false_eq_true, ↓reduceIte]
        exact hva.ok a (by simpa [Mem.perm, hcells] using hm)⟩

private structure PureStepOk (s s' : State) : Prop where
  va : VaOk s.mem → VaOk s'.mem
  sigMask : (s'.sigMask, s'.os, s'.cpu, s'.sve.pendingMovprfx) =
    (s.sigMask, s.os, s.cpu, s.sve.pendingMovprfx)
  sigPending : (s'.sigPending, s'.fpcr) = (s.sigPending, s.fpcr)
  icacheMono : ∀ a, (s.icache a).rank ≤ (s'.icache a).rank

private theorem PureStepOk.trans {s s1 s2 : State}
    (h1 : PureStepOk s s1) (h2 : PureStepOk s1 s2) : PureStepOk s s2 :=
  ⟨fun hva => h2.va (h1.va hva), h2.sigMask.trans h1.sigMask, h2.sigPending.trans h1.sigPending,
    fun a => Nat.le_trans (h1.icacheMono a) (h2.icacheMono a)⟩

private theorem PureStepOk.ite {c : Prop} [inst : Decidable c] {s a b : State}
    (ha : PureStepOk s a) (hb : PureStepOk s b) :
    PureStepOk s (if c then a else b) := by
  cases inst
  · exact hb
  · exact ha

private theorem PureStepOk.ite_bool {b : Bool} {s t e : State}
    (ht : PureStepOk s t) (he : PureStepOk s e) :
    PureStepOk s (if b = true then t else e) := by
  cases b
  · exact he
  · exact ht

private theorem vaOk_ite {c : Prop} [inst : Decidable c] {m1 m2 : Memory}
    (h1 : VaOk m1) (h2 : VaOk m2) : VaOk (if c then m1 else m2) := by
  cases inst <;> assumption

private theorem PureStepOk.ite_ctx {c : Prop} [inst : Decidable c] {s a b : State}
    (ha : c → PureStepOk s a) (hb : ¬c → PureStepOk s b) :
    PureStepOk s (if c then a else b) := by
  cases inst with
  | isTrue hc => exact ha hc
  | isFalse hc => exact hb hc

private theorem PureStepOk.applySimdResult (s : State) (rd : BitVec 5)
    (r : Except String (BitVec 128)) :
    PureStepOk s (applySimdResult s rd r) := by
  cases r <;> exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩

private theorem PureStepOk.applySimdSatResult (s : State) (rd : BitVec 5)
    (r : Except String (BitVec 128)) (f : Option (BitVec 32)) :
    PureStepOk s (applySimdSatResult s rd r f) := by
  cases r <;> cases f <;> exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩

private theorem PureStepOk.simdLoadRegs (sz : SimdMemSize) (m : Memory) :
    ∀ (k : Nat) (vt : BitVec 5) (ea : BitVec 64) (s : State),
      PureStepOk s (simdLoadRegs sz m k vt ea s)
  | 0, _, _, _ => ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
  | k + 1, vt, ea, s =>
    have h := PureStepOk.simdLoadRegs sz m k (vt + 1#5) (ea + BitVec.ofNat 64 sz.bytes)
      (s.writeVReg128 vt (m.readSimdSized sz ea))
    ⟨h.va, h.sigMask, h.sigPending, h.icacheMono⟩

private theorem PureStepOk.simdLoadRegsUntag (untag : BitVec 64 → BitVec 64)
    (sz : SimdMemSize) (m : Memory) :
    ∀ (k : Nat) (vt : BitVec 5) (ea : BitVec 64) (s : State),
      PureStepOk s (simdLoadRegsUntag untag sz m k vt ea s)
  | 0, _, _, _ => ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
  | k + 1, vt, ea, s =>
    have h := PureStepOk.simdLoadRegsUntag untag sz m k (vt + 1#5) (ea + BitVec.ofNat 64 sz.bytes)
      (s.writeVReg128 vt (m.readSimdSized sz (untag ea)))
    ⟨h.va, h.sigMask, h.sigPending, h.icacheMono⟩

private theorem PureStepOk.writeReg_advancePC {s s1 : State} {w : Width} {rd : Reg} {v : BitVec 64}
    (h : PureStepOk s s1) : PureStepOk s ((s1.writeReg w rd v).advancePC) :=
  ⟨h.va, h.sigMask, h.sigPending, h.icacheMono⟩

private theorem PureStepOk.writeReg64_advancePC {s s1 : State} {rd : Reg} {v : BitVec 64}
    (h : PureStepOk s s1) : PureStepOk s ((s1.writeReg64 rd v).advancePC) :=
  ⟨h.va, h.sigMask, h.sigPending, h.icacheMono⟩

private theorem PureStepOk.advancePC {s s1 : State}
    (h : PureStepOk s s1) : PureStepOk s s1.advancePC :=
  ⟨h.va, h.sigMask, h.sigPending, h.icacheMono⟩

private theorem PureStepOk.writeVReg128 {s s1 : State} {vt : BitVec 5} {v : BitVec 128}
    (h : PureStepOk s s1) : PureStepOk s (s1.writeVReg128 vt v) :=
  ⟨h.va, h.sigMask, h.sigPending, h.icacheMono⟩

private theorem PureStepOk.writeReg2_advancePC {s s1 : State} {w : Width}
    {r1 r2 : Reg} {v1 v2 : BitVec 64}
    (h : PureStepOk s s1) : PureStepOk s (((s1.writeReg w r1 v1).writeReg w r2 v2).advancePC) :=
  ⟨h.va, h.sigMask, h.sigPending, h.icacheMono⟩

private theorem pureStepOk_execLdr (w : Width) (sz : MemWidth) (signed : Bool)
    (rt : Reg) (addr : AddrMode) (s : State) :
    PureStepOk s (execLdr w sz signed rt addr s) := by
  dsimp only [execLdr]
  repeat (first | with_reducible apply PureStepOk.ite | exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩)
  cases (evalAddrMode s addr).2 with
  | none => exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
  | some p => rcases p with ⟨_, _⟩; exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩

private theorem pureStepOk_execStr (sz : MemWidth) (rt : Reg) (addr : AddrMode) (s : State) :
    PureStepOk s (execStr sz rt addr s) := by
  dsimp only [execStr]
  repeat (first | with_reducible apply PureStepOk.ite | exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩ | exact ⟨vaOk_writeSized, rfl, rfl, fun _ => Nat.le_refl _⟩)
  cases (evalAddrMode s addr).2 with
  | none => exact ⟨vaOk_writeSized, rfl, rfl, fun _ => Nat.le_refl _⟩
  | some p => rcases p with ⟨_, _⟩; exact ⟨vaOk_writeSized, rfl, rfl, fun _ => Nat.le_refl _⟩

private theorem pureStepOk_execLdp (w : Width) (signed : Bool) (rt1 rt2 : Reg)
    (addr : AddrMode) (s : State) :
    PureStepOk s (execLdp w signed rt1 rt2 addr s) := by
  dsimp only [execLdp]
  repeat (first | with_reducible apply PureStepOk.ite | exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩)
  cases (evalAddrMode s addr).2 with
  | none => exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
  | some p => rcases p with ⟨_, _⟩; exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩

private theorem pureStepOk_execStp (w : Width) (rt1 rt2 : Reg) (addr : AddrMode) (s : State) :
    PureStepOk s (execStp w rt1 rt2 addr s) := by
  dsimp only [execStp]
  repeat (first | with_reducible apply PureStepOk.ite | exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩ | exact ⟨fun hva => vaOk_writeSized (vaOk_writeSized hva), rfl, rfl, fun _ => Nat.le_refl _⟩)
  cases (evalAddrMode s addr).2 with
  | none => exact ⟨fun hva => vaOk_writeSized (vaOk_writeSized hva), rfl, rfl, fun _ => Nat.le_refl _⟩
  | some p => rcases p with ⟨_, _⟩; exact ⟨fun hva => vaOk_writeSized (vaOk_writeSized hva), rfl, rfl, fun _ => Nat.le_refl _⟩

private theorem pureStepOk_execLdrLit (w : Width) (sz : MemWidth) (signed : Bool)
    (rt : Reg) (offset : BitVec 64) (s : State) :
    PureStepOk s (execLdrLit w sz signed rt offset s) := by
  dsimp only [execLdrLit]
  repeat (first | with_reducible apply PureStepOk.ite | exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩)

private theorem pureStepOk_execMoveWide (w : Width) (op : MoveWideOp) (rd : Reg)
    (imm16 : BitVec 16) (hw : Nat) (s : State) :
    PureStepOk s (execMoveWide w op rd imm16 hw s) := by
  dsimp only [execMoveWide]; exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩

private theorem pureStepOk_execBitfield (w : Width) (op : BitfieldOp) (rd rn : Reg)
    (immr imms : Nat) (s : State) :
    PureStepOk s (execBitfield w op rd rn immr imms s) := by
  dsimp only [execBitfield]; exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩

private theorem pureStepOk_execCondSelect (w : Width) (op : CondSelectOp) (rd rn rm : Reg)
    (cond : CondCode) (s : State) :
    PureStepOk s (execCondSelect w op rd rn rm cond s) := by
  dsimp only [execCondSelect]; exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩

private theorem pureStepOk_execDataProc1 (w : Width) (op : DataProc1Op) (rd rn : Reg) (s : State) :
    PureStepOk s (execDataProc1 w op rd rn s) := by
  dsimp only [execDataProc1]; exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩

private theorem pureStepOk_execDataProc2 (w : Width) (op : DataProc2Op) (rd rn rm : Reg) (s : State) :
    PureStepOk s (execDataProc2 w op rd rn rm s) := by
  dsimp only [execDataProc2]; exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩

private theorem pureStepOk_execDataProc3 (w : Width) (op : DataProc3Op) (rd rn rm ra : Reg) (s : State) :
    PureStepOk s (execDataProc3 w op rd rn rm ra s) := by
  dsimp only [execDataProc3]; exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩

private theorem PureStepOk.of_refl (s s' : State)
    (hva : VaOk s.mem → VaOk s'.mem)
    (hsm : s'.sigMask = s.sigMask) (hsp : s'.sigPending = s.sigPending)
    (hfpcr : s'.fpcr = s.fpcr)
    (hos : s'.os = s.os)
    (hcpu : s'.cpu = s.cpu)
    (hmp : s'.sve.pendingMovprfx = s.sve.pendingMovprfx)
    (hic : s'.icache = s.icache) :
    PureStepOk s s' :=
  ⟨hva, Prod.ext hsm (Prod.ext hos (Prod.ext hcpu hmp)), Prod.ext hsp hfpcr, fun a => by rw [hic]⟩

private meta partial def mkPureStepProof (s e : Lean.Expr) : Lean.MetaM Lean.Expr := do
  let mut cur := e.consumeMData.headBeta.consumeMData
  while true do
    match cur with
    | .letE _ _ v b _ => cur := (b.instantiate1 v).consumeMData.headBeta.consumeMData
    | _ =>
      if cur.isAppOfArity `letFun 4 then
        let args := cur.getAppArgs
        cur := (Lean.mkApp args[3]! args[2]!).consumeMData.headBeta.consumeMData
      else break
  if cur.isAppOfArity ``ite 5 then
    let args := cur.getAppArgs
    let ha ← mkPureStepProof s args[3]!
    let hb ← mkPureStepProof s args[4]!
    return Lean.mkAppN (Lean.mkConst ``PureStepOk.ite) #[args[1]!, args[2]!, s, args[3]!, args[4]!, ha, hb]
  else if cur.isAppOfArity ``Arm64.applySimdResult 5 then
    let args := cur.getAppArgs
    return Lean.mkAppN (Lean.mkConst ``PureStepOk.applySimdResult) #[s, args[3]!, args[4]!]
  else if cur.isAppOfArity ``Arm64.applySimdSatResult 6 then
    let args := cur.getAppArgs
    return Lean.mkAppN (Lean.mkConst ``PureStepOk.applySimdSatResult) #[s, args[3]!, args[4]!, args[5]!]
  else
    let vaTy := Lean.mkApp (Lean.mkConst ``VaOk) (Lean.mkProj ``Arm64.CpuState 5 s)
    let idVa := Lean.mkLambda `h .default vaTy (Lean.mkBVar 0)
    let bv64 := Lean.mkApp (Lean.mkConst ``BitVec) (Lean.mkNatLit 64)
    let sm := Lean.mkApp (Lean.mkConst ``CpuState.sigMask) s
    let sp := Lean.mkApp (Lean.mkConst ``CpuState.sigPending) s
    let osExpr := Lean.mkApp3 (Lean.mkConst ``Arm64.CpuState.os)
      (Lean.mkConst ``AsmCore.LinuxOsState) (Lean.mkConst ``AsmCore.LinuxVmMeta) s
    let rfl1 := Lean.mkApp2 (Lean.mkConst ``Eq.refl [1]) bv64 sm
    let rfl2 := Lean.mkApp2 (Lean.mkConst ``Eq.refl [1]) bv64 sp
    let bv32 := Lean.mkApp (Lean.mkConst ``BitVec) (Lean.mkNatLit 32)
    let fpcr := Lean.mkApp3 (Lean.mkConst ``Arm64.CpuState.fpcr)
      (Lean.mkConst ``AsmCore.LinuxOsState) (Lean.mkConst ``AsmCore.LinuxVmMeta) s
    let rflFpcr := Lean.mkApp2 (Lean.mkConst ``Eq.refl [1]) bv32 fpcr
    let rfl3 := Lean.mkApp2 (Lean.mkConst ``Eq.refl [1]) (Lean.mkConst ``AsmCore.LinuxOsState) osExpr
    let cpu := Lean.mkApp3 (Lean.mkConst ``Arm64.CpuState.cpu)
      (Lean.mkConst ``AsmCore.LinuxOsState) (Lean.mkConst ``AsmCore.LinuxVmMeta) s
    let rflCpu := Lean.mkApp2 (Lean.mkConst ``Eq.refl [1]) (Lean.mkConst ``Arm64.CpuProfile) cpu
    let sve := Lean.mkApp3 (Lean.mkConst ``Arm64.CpuState.sve)
      (Lean.mkConst ``AsmCore.LinuxOsState) (Lean.mkConst ``AsmCore.LinuxVmMeta) s
    let mp := Lean.mkApp (Lean.mkConst ``Arm64.SveState.pendingMovprfx) sve
    let optMpTy := Lean.mkApp (Lean.mkConst ``Option [0]) (Lean.mkConst ``Arm64.PendingMovprfx)
    let rflMp := Lean.mkApp2 (Lean.mkConst ``Eq.refl [1]) optMpTy mp
    let icTy := Lean.mkForall `_ .default bv64 (Lean.mkConst ``Arm64.ICacheState)
    let ic := Lean.mkApp3 (Lean.mkConst ``Arm64.CpuState.icache)
      (Lean.mkConst ``AsmCore.LinuxOsState) (Lean.mkConst ``AsmCore.LinuxVmMeta) s
    let rfl4 := Lean.mkApp2 (Lean.mkConst ``Eq.refl [1]) icTy ic
    return Lean.mkAppN (Lean.mkConst ``PureStepOk.of_refl) #[s, cur, idVa, rfl1, rfl2, rflFpcr, rfl3, rflCpu, rflMp, rfl4]

private meta def solvePureStepTac : Lean.Elab.Tactic.TacticM Unit := do
  let g ← Lean.Elab.Tactic.getMainGoal
  g.withContext do
    let ty ← Lean.instantiateMVars (← g.getType)
    let args := ty.getAppArgs
    let s := args[0]!
    let e := args[1]!
    let e1 := (← Lean.Meta.unfoldDefinition? e).getD e
    let e2 ← Lean.Meta.reduceMatcher? e1
    let eUnf := match e2 with | .reduced r => r | _ => e1
    let pf ← mkPureStepProof s eUnf
    g.assign pf

private meta def solvePureStepBodyTac : Lean.Elab.Tactic.TacticM Unit := do
  let g ← Lean.Elab.Tactic.getMainGoal
  g.withContext do
    let ty ← Lean.instantiateMVars (← g.getType)
    let args := ty.getAppArgs
    let pf ← mkPureStepProof args[0]! args[1]!
    g.assign pf

private theorem vaOk_writeMemElem {m : Memory} {msz : SveElemSize} {addr val : BitVec 64}
    (hva : VaOk m) : VaOk (Sve.writeMemElem m msz addr val) := by
  cases msz with
  | B8 => exact vaOk_write8 hva
  | H16 => exact vaOk_write16 hva
  | S32 => exact vaOk_write32 hva
  | D64 => exact vaOk_write64 hva

private theorem vaOk_writeMemZ_go (zVal : BitVec 2048) :
    ∀ (rem i : Nat) (curAddr : BitVec 64) (curMem : Memory),
      VaOk curMem → VaOk (Sve.writeMemZ.go zVal rem i curAddr curMem)
  | 0, _, _, _, hva => hva
  | k + 1, i, curAddr, _curMem, hva =>
    vaOk_writeMemZ_go zVal k (i + 1) (curAddr + 1#64) _ (vaOk_write8 hva)

private theorem vaOk_writeMemP_go (pVal : BitVec 256) :
    ∀ (rem i : Nat) (curAddr : BitVec 64) (curMem : Memory),
      VaOk curMem → VaOk (Sve.writeMemP.go pVal rem i curAddr curMem)
  | 0, _, _, _, hva => hva
  | k + 1, i, curAddr, _curMem, hva =>
    vaOk_writeMemP_go pVal k (i + 1) (curAddr + 1#64) _ (vaOk_write8 hva)

private theorem sve_ite_eq_ok {ε α : Type _} {c : Prop} [inst : Decidable c] {e : ε}
    {x : Except ε α} {v : α} (h : (if c then Except.error e else x) = .ok v) :
    ¬ c ∧ x = .ok v := by
  cases inst with
  | isTrue hc => simp only [hc, ↓reduceIte] at h; cases h
  | isFalse hc => simp only [hc, ↓reduceIte] at h; exact ⟨hc, h⟩

private theorem pureStepOk_execLd1Normal (es msz : SveElemSize) (signed : Bool)
    (pg : BitVec 3) (zt : BitVec 5) (addr : BitVec 64) (s : State) :
    PureStepOk s (Sve.execLd1Normal es msz signed pg zt addr s) := by
  dsimp only [Sve.execLd1Normal]
  split <;> exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩

private theorem pureStepOk_execLd1 (kind : SveLoadKind) (es msz : SveElemSize) (signed : Bool)
    (pg : BitVec 3) (zt : BitVec 5) (addr : BitVec 64) (s : State) :
    PureStepOk s (Sve.execLd1 kind es msz signed pg zt addr s) := by
  cases kind with
  | normal | nonTemporal => exact pureStepOk_execLd1Normal es msz signed pg zt addr s
  | firstFault | nonFault => exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩

private theorem vaOk_execSt1_go (es msz : SveElemSize) (s : State) (pgVal : BitVec 256) (srcVal : BitVec 2048)
    (step : BitVec 64) :
    ∀ (rem e : Nat) (curAddr : BitVec 64) (curMem m' : Memory),
      Sve.execSt1.go es msz s pgVal srcVal step rem e curAddr curMem = some m' →
      VaOk curMem → VaOk m'
  | 0, _, _, _, _, h, hva => by cases h; exact hva
  | k + 1, e, curAddr, curMem, m', h, hva => by
    unfold Sve.execSt1.go at h; dsimp only at h
    split at h
    · split at h
      · cases h
      · exact vaOk_execSt1_go es msz s pgVal srcVal step k (e + 1) (curAddr + step) _ m' h (vaOk_writeMemElem hva)
    · exact vaOk_execSt1_go es msz s pgVal srcVal step k (e + 1) (curAddr + step) curMem m' h hva

private theorem pureStepOk_execSt1 (es msz : SveElemSize) (pg : BitVec 3) (zt : BitVec 5)
    (addr : BitVec 64) (s : State) :
    PureStepOk s (Sve.execSt1 es msz pg zt addr s) := by
  dsimp only [Sve.execSt1]
  cases h : Sve.execSt1.go es msz s (s.readPReg (pg.zeroExtend 4)) (s.readZReg zt)
      (BitVec.ofNat 64 msz.bytes) (es.lanes s.sve.vlBytes) 0 addr s.mem with
  | none => exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
  | some m' => exact ⟨vaOk_execSt1_go _ _ _ _ _ _ _ _ _ _ _ h, rfl, rfl, fun _ => Nat.le_refl _⟩

private theorem pureStepOk_execLd1rq (es : SveElemSize) (pg : BitVec 3) (zt : BitVec 5)
    (addr : BitVec 64) (s : State) :
    PureStepOk s (Sve.execLd1rq es pg zt addr s) := by
  dsimp only [Sve.execLd1rq]
  split <;> exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩

private theorem pureStepOk_execLdN_goRegs (zt : BitVec 5) (loadOneReg : Nat → Option (BitVec 2048)) :
    ∀ (rem r : Nat) (cur s' : State),
      Sve.execLdN.goRegs zt loadOneReg rem r cur = some s' →
      PureStepOk cur s'
  | 0, _, _, _, h => by cases h; exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
  | k + 1, r, cur, s', h => by
    unfold Sve.execLdN.goRegs at h
    cases hl : loadOneReg r with
    | none => rw [hl] at h; cases h
    | some zVal =>
      rw [hl] at h
      have ih := pureStepOk_execLdN_goRegs zt loadOneReg k (r + 1) (cur.writeZReg (zt + BitVec.ofNat 5 r) zVal) s' h
      exact ⟨ih.va, ih.sigMask, ih.sigPending, ih.icacheMono⟩

private theorem pureStepOk_execLdN (nreg : Nat) (es : SveElemSize) (pg : BitVec 3) (zt : BitVec 5)
    (addr : BitVec 64) (s : State) :
    PureStepOk s (Sve.execLdN nreg es pg zt addr s) := by
  dsimp only [Sve.execLdN]
  cases h : Sve.execLdN.goRegs zt _ nreg 0 s with
  | none => exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
  | some s' =>
    have ih := pureStepOk_execLdN_goRegs zt _ nreg 0 s s' h
    exact ⟨ih.va, ih.sigMask, ih.sigPending, ih.icacheMono⟩

private theorem vaOk_execStN_goReg (es : SveElemSize) (zt : BitVec 5) (s : State)
    (pgVal : BitVec 256) (step : BitVec 64) :
    ∀ (remR r e : Nat) (curAddr : BitVec 64) (curMem m' : Memory) (nextAddr : BitVec 64),
      Sve.execStN.goReg es zt s pgVal step remR r e curAddr curMem = some (m', nextAddr) →
      VaOk curMem → VaOk m'
  | 0, _, _, _, _, _, _, h, hva => by cases h; exact hva
  | k + 1, r, e, curAddr, curMem, m', nextAddr, h, hva => by
    unfold Sve.execStN.goReg at h; dsimp only at h
    split at h
    · split at h
      · cases h
      · exact vaOk_execStN_goReg es zt s pgVal step k (r + 1) e (curAddr + step) _ m' nextAddr h (vaOk_writeMemElem hva)
    · exact vaOk_execStN_goReg es zt s pgVal step k (r + 1) e (curAddr + step) curMem m' nextAddr h hva

private theorem vaOk_execStN_goLane (nreg : Nat) (es : SveElemSize) (zt : BitVec 5) (s : State)
    (pgVal : BitVec 256) (step : BitVec 64) :
    ∀ (remE e : Nat) (curAddr : BitVec 64) (curMem m' : Memory),
      Sve.execStN.goLane nreg es zt s pgVal step remE e curAddr curMem = some m' →
      VaOk curMem → VaOk m'
  | 0, _, _, _, _, h, hva => by cases h; exact hva
  | k + 1, e, curAddr, curMem, m', h, hva => by
    unfold Sve.execStN.goLane at h
    cases hr : Sve.execStN.goReg es zt s pgVal step nreg 0 e curAddr curMem with
    | none => rw [hr] at h; cases h
    | some p =>
      rw [hr] at h
      exact vaOk_execStN_goLane nreg es zt s pgVal step k (e + 1) p.2 p.1 m' h
        (vaOk_execStN_goReg es zt s pgVal step nreg 0 e curAddr curMem p.1 p.2 hr hva)

private theorem pureStepOk_execStN (nreg : Nat) (es : SveElemSize) (pg : BitVec 3) (zt : BitVec 5)
    (addr : BitVec 64) (s : State) :
    PureStepOk s (Sve.execStN nreg es pg zt addr s) := by
  dsimp only [Sve.execStN]
  cases h : Sve.execStN.goLane nreg es zt s (s.readPReg (pg.zeroExtend 4)) (BitVec.ofNat 64 es.bytes)
      (es.lanes s.sve.vlBytes) 0 addr s.mem with
  | none => exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
  | some m' => exact ⟨vaOk_execStN_goLane _ _ _ _ _ _ _ _ _ _ _ h, rfl, rfl, fun _ => Nat.le_refl _⟩

private theorem vaOk_goScatterSV (s : State) (msz : SveElemSize) (offSigned offIs64 : Bool) (es : SveElemSize)
    (pgVal : BitVec 256) (base : BitVec 64) (zmVal ztVal : BitVec 2048) (scale : Nat) :
    ∀ (rem e : Nat) (m m' : Memory),
      Sve.execMemOrCtrl?.goScatterSV s msz offSigned offIs64 es pgVal base zmVal ztVal scale rem e m = .ok m' →
      VaOk m → VaOk m'
  | 0, _, _, _, h, hva => by cases h; exact hva
  | k + 1, e, m, m', h, hva => by
    unfold Sve.execMemOrCtrl?.goScatterSV at h
    split at h
    · exact vaOk_goScatterSV s msz offSigned offIs64 es pgVal base zmVal ztVal scale k (e + 1) _ m' (sve_ite_eq_ok h).2 (vaOk_writeMemElem hva)
    · exact vaOk_goScatterSV s msz offSigned offIs64 es pgVal base zmVal ztVal scale k (e + 1) m m' h hva

private theorem vaOk_goScatterVI (s : State) (is64 : Bool) (msz : SveElemSize) (es : SveElemSize)
    (pgVal : BitVec 256) (znVal ztVal : BitVec 2048) (immOff : BitVec 64) :
    ∀ (rem e : Nat) (m m' : Memory),
      Sve.execMemOrCtrl?.goScatterVI s is64 msz es pgVal znVal ztVal immOff rem e m = .ok m' →
      VaOk m → VaOk m'
  | 0, _, _, _, h, hva => by cases h; exact hva
  | k + 1, e, m, m', h, hva => by
    unfold Sve.execMemOrCtrl?.goScatterVI at h
    split at h
    · exact vaOk_goScatterVI s is64 msz es pgVal znVal ztVal immOff k (e + 1) _ m' (sve_ite_eq_ok h).2 (vaOk_writeMemElem hva)
    · exact vaOk_goScatterVI s is64 msz es pgVal znVal ztVal immOff k (e + 1) m m' h hva

private theorem pureStepOk_execMemOrCtrl? (op : SveInstr) (s s' : State)
    (h : Sve.execMemOrCtrl? op s = some s') : PureStepOk s s' := by
  cases op with
  | strZ _ _ _ =>
    dsimp only [Sve.execMemOrCtrl?] at h
    split at h
    · cases h; exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
    · split at h
      · cases h; exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
      · cases h; exact ⟨vaOk_writeMemZ_go _ _ _ _ _, rfl, rfl, fun _ => Nat.le_refl _⟩
  | strP _ _ _ =>
    dsimp only [Sve.execMemOrCtrl?] at h
    split at h
    · cases h; exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
    · split at h
      · cases h; exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
      · cases h; exact ⟨vaOk_writeMemP_go _ _ _ _ _, rfl, rfl, fun _ => Nat.le_refl _⟩
  | ld1Imm kind _ _ _ _ _ _ _ =>
    dsimp only [Sve.execMemOrCtrl?] at h
    cases kind with
    | firstFault | nonFault => cases h; exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
    | normal | nonTemporal =>
      dsimp only at h
      split at h
      · cases h; exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
      · cases h; exact pureStepOk_execLd1 ..
  | ld1Reg kind _ _ _ _ _ _ _ =>
    dsimp only [Sve.execMemOrCtrl?] at h
    cases kind with
    | firstFault | nonFault => cases h; exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
    | normal | nonTemporal =>
      dsimp only at h
      split at h
      · cases h; exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
      · cases h; exact pureStepOk_execLd1 ..
  | st1Imm _ _ _ _ _ _ _ =>
    dsimp only [Sve.execMemOrCtrl?] at h
    split at h
    · cases h; exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
    · cases h; exact pureStepOk_execSt1 ..
  | st1Reg _ _ _ _ _ _ _ =>
    dsimp only [Sve.execMemOrCtrl?] at h
    split at h
    · cases h; exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
    · cases h; exact pureStepOk_execSt1 ..
  | ld1rqImm _ _ _ _ _ =>
    dsimp only [Sve.execMemOrCtrl?] at h
    split at h
    · cases h; exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
    · cases h; exact pureStepOk_execLd1rq ..
  | ld1rqReg _ _ _ _ _ =>
    dsimp only [Sve.execMemOrCtrl?] at h
    split at h
    · cases h; exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
    · cases h; exact pureStepOk_execLd1rq ..
  | ldNImm _ _ _ _ _ _ =>
    dsimp only [Sve.execMemOrCtrl?] at h
    split at h
    · cases h; exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
    · cases h; exact pureStepOk_execLdN ..
  | ldNReg _ _ _ _ _ _ =>
    dsimp only [Sve.execMemOrCtrl?] at h
    split at h
    · cases h; exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
    · cases h; exact pureStepOk_execLdN ..
  | stNImm _ _ _ _ _ _ =>
    dsimp only [Sve.execMemOrCtrl?] at h
    split at h
    · cases h; exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
    · cases h; exact pureStepOk_execStN ..
  | stNReg _ _ _ _ _ _ =>
    dsimp only [Sve.execMemOrCtrl?] at h
    split at h
    · cases h; exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
    · cases h; exact pureStepOk_execStN ..
  | st1ScatterScalarVec _ _ _ _ _ _ _ _ _ =>
    dsimp only [Sve.execMemOrCtrl?] at h
    split at h
    · cases h; exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
    · cases hg : Sve.execMemOrCtrl?.goScatterSV s _ _ _ _ _ _ _ _ _ _ _ s.mem with
      | error _ => rw [hg] at h; cases h; exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
      | ok m' => rw [hg] at h; cases h; exact ⟨vaOk_goScatterSV s _ _ _ _ _ _ _ _ _ _ _ _ _ hg, rfl, rfl, fun _ => Nat.le_refl _⟩
  | st1ScatterVecImm _ _ _ _ _ _ =>
    dsimp only [Sve.execMemOrCtrl?] at h
    cases hg : Sve.execMemOrCtrl?.goScatterVI s _ _ _ _ _ _ _ _ _ s.mem with
    | error _ => rw [hg] at h; cases h; exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
    | ok m' => rw [hg] at h; cases h; exact ⟨vaOk_goScatterVI s _ _ _ _ _ _ _ _ _ _ _ hg, rfl, rfl, fun _ => Nat.le_refl _⟩
  | _ =>
    dsimp only [Sve.execMemOrCtrl?] at h
    repeat (first
      | (cases h; first
          | exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
          | exact PureStepOk.writeReg64_advancePC ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
          | (split <;> exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩)
          | done)
      | split at h)

private theorem pureStepOk_execArith? (op : SveInstr) (s s' : State)
    (hnm : (Instr.sve op).isMovprfx = false)
    (h : Sve.execArith? op s = some s') : PureStepOk s s' := by
  cases op <;> (
    first
    | (simp [Arm64.Instr.isMovprfx] at hnm; done)
    | (dsimp only [Sve.execArith?] at h
       repeat (first
         | (cases h; first
             | exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
             | exact PureStepOk.writeReg64_advancePC ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
             | done)
         | split at h)))

private theorem pureStepOk_execFp? (op : SveInstr) (s s' : State)
    (h : Sve.execFp? op s = some s') : PureStepOk s s' := by
  cases op <;> (
    dsimp only [Sve.execFp?] at h
    repeat (first | (cases h; first | exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩ | done) | split at h))

private theorem pureStepOk_execSveInst (op : SveInstr) (s : State)
    (hnm : (Instr.sve op).isMovprfx = false) :
    PureStepOk s (execSveInst op s) := by
  unfold execSveInst
  with_reducible apply PureStepOk.ite_bool; · exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
  with_reducible apply PureStepOk.ite_bool; · exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
  cases h1 : Sve.execMemOrCtrl? op s with
  | some s' => exact pureStepOk_execMemOrCtrl? op s s' h1
  | none =>
    cases h2 : Sve.execArith? op s with
    | some s' => exact pureStepOk_execArith? op s s' hnm h2
    | none =>
      cases h3 : Sve.execFp? op s with
      | some s' => exact pureStepOk_execFp? op s s' h3
      | none => exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩

private theorem pureStepOk_execInst (inst : Instr) (s : State)
    (hnot : ∀ rt, inst ≠ .sysReg false 0x5a20#15 rt)
    (hnm : inst.isMovprfx = false) :
    PureStepOk s (execInstPure inst s) := by
  cases inst with
  | sysReg isRead sysreg rt =>
    dsimp only [execInstPure]
    cases h1 : (sysreg == 0x5e82#15)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases h2 : (sysreg == 0x5a10#15)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases h3 : (sysreg == 0x5a20#15)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases isRead <;>
            repeat (first | with_reducible apply PureStepOk.ite | with_reducible apply PureStepOk.ite_bool | exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩)
        · simp only [↓reduceIte]
          cases isRead
          · have hsr : sysreg = 0x5a20#15 := beq_iff_eq.mp h3
            subst hsr; exact absurd rfl (hnot rt)
          · exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
      · simp only [↓reduceIte]; cases isRead <;> exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
    · simp only [↓reduceIte]; cases isRead <;> exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
  | addSubImm w op rd rn imm12 shift12 =>
    dsimp only [execInstPure, execAddSubImm]
    cases (evalAddSub w op (s.readReg w rn) _ none).2 <;> exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
  | addSubExt w op rd rn rm ext amount =>
    dsimp only [execInstPure, execAddSubExt]
    cases (evalAddSub w op (s.readReg w rn) _ none).2 <;> exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
  | addSubShift w op rd rn rm shift amount =>
    dsimp only [execInstPure, execAddSubShift]
    cases (evalAddSub w op (s.readReg w rn) _ none).2 <;> exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
  | addSubCarry w op rd rn rm =>
    dsimp only [execInstPure, execAddSubCarry]
    cases (evalAddSub w op (s.readReg w rn) (s.readReg w rm) (some s.pstate.c)).2 <;> exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
  | logicalImm w op rd rn mask =>
    dsimp only [execInstPure, execLogicalImm]
    cases (evalLogical w op (s.readReg w rn) mask s.pstate).2 <;> exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
  | logicalShift w op rd rn rm shift amount =>
    dsimp only [execInstPure, execLogicalShift]
    cases (evalLogical w op (s.readReg w rn) _ s.pstate).2 <;> exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
  | condCompareReg w isSub rn rm nzcv cond =>
    dsimp only [execInstPure, execCondCompare]
    refine PureStepOk.ite ?_ ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
    cases (evalAddSub w _ (s.readReg w rn) _ none).2 <;> exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
  | condCompareImm w isSub rn imm5 nzcv cond =>
    dsimp only [execInstPure, execCondCompare]
    refine PureStepOk.ite ?_ ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
    cases (evalAddSub w _ (s.readReg w rn) _ none).2 <;> exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
  | ldr w sz signed rt addr => exact pureStepOk_execLdr w sz signed rt addr s
  | ldrLit w signed rt offset => exact pureStepOk_execLdrLit w _ signed rt offset s
  | str sz rt addr => exact pureStepOk_execStr sz rt addr s
  | ldp w signed rt1 rt2 addr => exact pureStepOk_execLdp w signed rt1 rt2 addr s
  | stp w rt1 rt2 addr => exact pureStepOk_execStp w rt1 rt2 addr s
  | ldnp sz rn rt rt2 offset => exact pureStepOk_execLdp _ false rt rt2 (.Offset rn offset) s
  | stnp sz rn rt rt2 offset => exact pureStepOk_execStp _ rt rt2 (.Offset rn offset) s
  | moveWide w op rd imm16 hw => exact pureStepOk_execMoveWide w op rd imm16 hw s
  | bitfield w op rd rn immr imms => exact pureStepOk_execBitfield w op rd rn immr imms s
  | condSelect w op rd rn rm cond => exact pureStepOk_execCondSelect w op rd rn rm cond s
  | dataProc1 w op rd rn => exact pureStepOk_execDataProc1 w op rd rn s
  | dataProc2 w op rd rn rm => exact pureStepOk_execDataProc2 w op rd rn rm s
  | dataProc3 w op rd rn rm ra => exact pureStepOk_execDataProc3 w op rd rn rm ra s
  | ldpSimd sz vt1 vt2 addr =>
    dsimp only [execInstPure]
    repeat (first | with_reducible apply PureStepOk.ite_bool | exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩)
    cases (evalAddrMode s addr).2 with
    | none => exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
    | some p => rcases p with ⟨_, _⟩; exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
  | stpSimd sz vt1 vt2 addr =>
    dsimp only [execInstPure]
    repeat (first | with_reducible apply PureStepOk.ite_bool | exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩)
    cases (evalAddrMode s addr).2 with
    | none => exact ⟨fun hva => vaOk_writeSimdSized (vaOk_writeSimdSized hva), rfl, rfl, fun _ => Nat.le_refl _⟩
    | some p => rcases p with ⟨_, _⟩; exact ⟨fun hva => vaOk_writeSimdSized (vaOk_writeSimdSized hva), rfl, rfl, fun _ => Nat.le_refl _⟩
  | ldrSimd sz vt addr =>
    dsimp only [execInstPure]
    repeat (first | with_reducible apply PureStepOk.ite_bool | exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩)
    cases (evalAddrMode s addr).2 with
    | none => exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
    | some p => rcases p with ⟨_, _⟩; exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
  | strSimd sz vt addr =>
    dsimp only [execInstPure]
    repeat (first | with_reducible apply PureStepOk.ite_bool | exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩)
    cases (evalAddrMode s addr).2 with
    | none => exact ⟨vaOk_writeSimdSized, rfl, rfl, fun _ => Nat.le_refl _⟩
    | some p => rcases p with ⟨_, _⟩; exact ⟨vaOk_writeSimdSized, rfl, rfl, fun _ => Nat.le_refl _⟩
  | ldarStlr sz isLoad rn rt =>
    dsimp only [execInstPure]
    with_reducible apply PureStepOk.ite_bool; · exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
    with_reducible apply PureStepOk.ite_bool; · exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
    with_reducible apply PureStepOk.ite_bool
    · exact PureStepOk.ite_bool ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩ ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
    · exact PureStepOk.ite_bool ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩ ⟨vaOk_writeSized, rfl, rfl, fun _ => Nat.le_refl _⟩
  | stxr sz _rel rs rn rt =>
    dsimp only [execInstPure]
    with_reducible apply PureStepOk.ite_bool; · exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
    with_reducible apply PureStepOk.ite_bool; · exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
    with_reducible apply PureStepOk.ite_bool; · exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
    cases s.exclMon with
    | none => exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
    | some mon =>
      with_reducible apply PureStepOk.ite_bool; · exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
      exact PureStepOk.ite_bool ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩ ⟨vaOk_writeSized, rfl, rfl, fun _ => Nat.le_refl _⟩
  | st1SinglePost q rm opcode sBit size rn vt =>
    dsimp only [execInstPure]
    with_reducible apply PureStepOk.ite_bool; · exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
    with_reducible apply PureStepOk.ite_bool; · exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
    with_reducible apply PureStepOk.ite_bool; · exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
    refine ⟨fun hva => ?_, rfl, rfl, fun _ => Nat.le_refl _⟩
    exact vaOk_ite_fst (vaOk_write8 hva) (vaOk_ite_fst (vaOk_write16 hva)
      (vaOk_ite_fst (vaOk_write32 hva) (vaOk_write64 hva)))
  | stxp sz _rel rs rn rt rt2 =>
    dsimp only [execInstPure]
    with_reducible apply PureStepOk.ite_bool; · exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
    with_reducible apply PureStepOk.ite_bool; · exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
    with_reducible apply PureStepOk.ite_bool; · exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
    cases s.exclMon with
    | none => exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
    | some mon =>
      with_reducible apply PureStepOk.ite_bool; · exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
      exact PureStepOk.ite_bool ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩ ⟨fun hva => vaOk_writeSized (vaOk_writeSized hva), rfl, rfl, fun _ => Nat.le_refl _⟩
  | cas sz _ _ rs rn rt =>
    dsimp only [execInstPure]
    with_reducible apply PureStepOk.ite_bool; · exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
    with_reducible apply PureStepOk.ite_bool; · exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
    with_reducible apply PureStepOk.ite_bool; · exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
    with_reducible apply PureStepOk.ite_bool; · exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
    exact PureStepOk.writeReg_advancePC (PureStepOk.ite_bool ⟨vaOk_writeSized, rfl, rfl, fun _ => Nat.le_refl _⟩ ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩)
  | casp sz _ _ rs rs2 rn rt rt2 =>
    dsimp only [execInstPure]
    with_reducible apply PureStepOk.ite_bool; · exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
    with_reducible apply PureStepOk.ite_bool; · exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
    with_reducible apply PureStepOk.ite_bool; · exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
    with_reducible apply PureStepOk.ite_bool; · exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
    exact PureStepOk.writeReg2_advancePC
      (PureStepOk.ite_bool ⟨fun hva => vaOk_writeSized (vaOk_writeSized hva), rfl, rfl, fun _ => Nat.le_refl _⟩ ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩)
  | atomicRmw op sz _ _ rs rn rt =>
    dsimp only [execInstPure]
    with_reducible apply PureStepOk.ite_bool; · exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
    with_reducible apply PureStepOk.ite_bool; · exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
    with_reducible apply PureStepOk.ite_bool; · exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
    with_reducible apply PureStepOk.ite_bool; · exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
    exact ⟨vaOk_writeSized, rfl, rfl, fun _ => Nat.le_refl _⟩
  | ldapurStlur sz opc rn rt offset =>
    dsimp only [execInstPure]
    with_reducible apply PureStepOk.ite_bool; · exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
    with_reducible apply PureStepOk.ite_bool; · exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
    with_reducible apply PureStepOk.ite_bool; · exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
    with_reducible apply PureStepOk.ite_bool
    · exact PureStepOk.ite_bool ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩ ⟨vaOk_writeSized, rfl, rfl, fun _ => Nat.le_refl _⟩
    · exact PureStepOk.ite_bool ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
        (PureStepOk.ite_bool ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩ (PureStepOk.ite_bool ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩ ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩))
  | stnpSimd sz vt1 vt2 rn offset =>
    dsimp only [execInstPure]
    with_reducible apply PureStepOk.ite_bool; · exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
    with_reducible apply PureStepOk.ite_bool; · exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
    exact ⟨fun hva => vaOk_writeSimdSized (vaOk_writeSimdSized hva), rfl, rfl, fun _ => Nat.le_refl _⟩
  | simdLdSt1Single isLoad q postIdx rm opcode sBit size rn vt =>
    dsimp only [execInstPure]
    with_reducible apply PureStepOk.ite_bool; · exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
    with_reducible apply PureStepOk.ite_bool; · exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
    with_reducible apply PureStepOk.ite_bool
    · exact PureStepOk.ite_bool ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩ (PureStepOk.ite_bool ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩ ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩)
    · exact PureStepOk.ite_bool ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩ (PureStepOk.ite_bool ⟨vaOk_writeSized, rfl, rfl, fun _ => Nat.le_refl _⟩ ⟨vaOk_writeSized, rfl, rfl, fun _ => Nat.le_refl _⟩)
  | dcZva rt =>
    dsimp only [execInstPure]
    with_reducible apply PureStepOk.ite_bool; · exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
    exact ⟨vaOk_simdStoreRegs, rfl, rfl, fun _ => Nat.le_refl _⟩
  | barrier crm op2 =>
    dsimp only [execInstPure]
    refine PureStepOk.ite_bool ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
      (PureStepOk.ite_bool ?_ (PureStepOk.ite_bool ?_ ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩))
    · exact ⟨id, rfl, rfl, fun a => by dsimp only [CpuState.advancePC, CpuState.dsbIcache]; cases s.icache a <;> decide⟩
    · exact ⟨id, rfl, rfl, fun a => by dsimp only [CpuState.advancePC, CpuState.isbIcache]; cases s.icache a <;> decide⟩
  | dcCvau rt =>
    dsimp only [execInstPure]
    refine PureStepOk.ite_bool ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
      ⟨id, rfl, rfl, fun a => by
        dsimp only [CpuState.advancePC, CpuState.dcCvauLine]
        split
        · cases s.icache a <;> decide
        · exact Nat.le_refl _⟩
  | icIvau rt =>
    dsimp only [execInstPure]
    refine PureStepOk.ite_bool ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
      ⟨id, rfl, rfl, fun a => by
        dsimp only [CpuState.advancePC, CpuState.icIvauLine]
        split
        · cases s.icache a <;> decide
        · exact Nat.le_refl _⟩
  | simdLdSt1Multi isLoad q _ nregs rn postIdx rm vt =>
    dsimp only [execInstPure]
    with_reducible apply PureStepOk.ite_bool; · exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
    with_reducible apply PureStepOk.ite_bool; · exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
    cases isLoad
    · simp only [Bool.false_eq_true, ↓reduceIte]
      with_reducible apply PureStepOk.ite_bool; · exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
      cases postIdx <;> exact ⟨vaOk_simdStoreRegsUntag, rfl, rfl, fun _ => Nat.le_refl _⟩
    · simp only [↓reduceIte]
      with_reducible apply PureStepOk.ite_bool; · exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
      have h := PureStepOk.simdLoadRegsUntag s.untagDataAddr (SimdMemSize.ofQ q) s.mem nregs vt (s.readReg64 rn) s
      cases postIdx <;> exact ⟨h.va, h.sigMask, h.sigPending, h.icacheMono⟩
  | simdLdStSingle isLoad q postIdx selem rm scale sBit size rn vt =>
    dsimp only [execInstPure]
    with_reducible apply PureStepOk.ite_bool; · exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
    with_reducible apply PureStepOk.ite_bool; · exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
    with_reducible apply PureStepOk.ite_bool
    · with_reducible apply PureStepOk.ite_bool; · exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
      refine PureStepOk.ite_bool (PureStepOk.writeReg64_advancePC ?_) (PureStepOk.advancePC ?_) <;>
        exact PureStepOk.ite (PureStepOk.writeVReg128 (PureStepOk.ite ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩ ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩))
          (PureStepOk.ite ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩ ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩)
    · with_reducible apply PureStepOk.ite_bool; · exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
      refine PureStepOk.ite_bool ⟨fun hva => ?_, rfl, rfl, fun _ => Nat.le_refl _⟩ ⟨fun hva => ?_, rfl, rfl, fun _ => Nat.le_refl _⟩ <;>
        exact vaOk_ite
          (vaOk_writeSized (vaOk_ite (vaOk_writeSized (vaOk_writeSized (vaOk_writeSized hva)))
            (vaOk_writeSized (vaOk_writeSized hva))))
          (vaOk_ite (vaOk_writeSized (vaOk_writeSized (vaOk_writeSized hva)))
            (vaOk_writeSized (vaOk_writeSized hva)))
  | simdLdStMulti isLoad q size selem rn postIdx rm vt =>
    dsimp only [execInstPure]
    with_reducible apply PureStepOk.ite_bool; · exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
    with_reducible apply PureStepOk.ite_bool; · exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
    with_reducible apply PureStepOk.ite_bool
    · with_reducible apply PureStepOk.ite_bool; · exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
      refine PureStepOk.ite_bool (PureStepOk.writeReg64_advancePC ?_) (PureStepOk.advancePC ?_) <;>
        exact PureStepOk.ite (PureStepOk.writeVReg128 (PureStepOk.ite ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩ ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩))
          (PureStepOk.ite ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩ ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩)
    · with_reducible apply PureStepOk.ite_bool; · exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
      exact PureStepOk.ite_bool ⟨vaOk_simdStoreRegsUntag, rfl, rfl, fun _ => Nat.le_refl _⟩ ⟨vaOk_simdStoreRegsUntag, rfl, rfl, fun _ => Nat.le_refl _⟩
  | simdThreeSame q u size rm opcode rn rd =>
    dsimp only [execInstPure]
    with_reducible apply PureStepOk.ite_bool
    · cases u
      · rcases size with ⟨⟨_ | _ | _ | _ | _, hlt⟩⟩
        · exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
        · exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
        · exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
        · exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
        · omega
      · rcases size with ⟨⟨_ | _ | _ | _ | _, hlt⟩⟩
        · exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
        · exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
        · exact PureStepOk.applySimdSatResult s rd _ _
        · exact PureStepOk.applySimdSatResult s rd _ _
        · omega
    · run_tac solvePureStepBodyTac
  | simdElem op =>
    dsimp only [execInstPure]
    split
    · exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
    · with_reducible apply PureStepOk.ite_bool
      · exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
      · exact PureStepOk.applySimdSatResult s _ _ _
  | simdScalar op =>
    dsimp only [execInstPure]
    with_reducible apply PureStepOk.ite_bool
    · exact ⟨id, rfl, rfl, fun _ => Nat.le_refl _⟩
    · exact PureStepOk.applySimdSatResult s _ _ _
  | sve op =>
    dsimp only [execInstPure]
    exact pureStepOk_execSveInst op s hnm
  | _ => run_tac solvePureStepTac

private theorem ite_elim_prop {c : Prop} [inst : Decidable c] {P Q R : Prop}
    (hp : P → R) (hq : Q → R) (h : if c then P else Q) : R := by
  cases inst
  · exact hq h
  · exact hp h

private theorem ite_elim_prop_ctx {c : Prop} [inst : Decidable c] {P Q R : Prop}
    (hp : c → P → R) (hq : ¬c → Q → R) (h : if c then P else Q) : R := by
  cases inst with
  | isTrue hc => exact hp hc h
  | isFalse hc => exact hq hc h

private structure PureSvcOk (s s' : State) : Prop where
  va : VaOk s.mem → VaOk s'.mem
  sigMask : (s'.sigMask, s'.os.rlimits) = (s.sigMask, s.os.rlimits)
  sigPending : (s'.sigPending, s'.fpcr) = (s.sigPending, s.fpcr)

private structure SrPureOk (mem : Memory) (os : LinuxOsState) (r : SyscallResult) : Prop where
  va : VaOk mem → VaOk r.mem
  sigMask : (r.os.sigMask, r.os.rlimits) = (os.sigMask, os.rlimits)
  sigPending : r.os.sigPending = os.sigPending

private theorem SrPureOk.toPureSvcOk {s : State} {r : SyscallResult}
    (h : SrPureOk s.mem s.os r) : PureSvcOk s (applySyscallResult s r) :=
  ⟨h.va, h.sigMask, Prod.ext h.sigPending rfl⟩

private theorem SrPureOk.ite {c : Prop} [inst : Decidable c] {mem : Memory} {os : LinuxOsState}
    {a b : SyscallResult} (ha : SrPureOk mem os a) (hb : SrPureOk mem os b) :
    SrPureOk mem os (if c then a else b) := by
  cases inst
  · exact hb
  · exact ha

private theorem SrPureOk.ite_bool {b : Bool} {mem : Memory} {os : LinuxOsState}
    {t e : SyscallResult} (ht : SrPureOk mem os t) (he : SrPureOk mem os e) :
    SrPureOk mem os (if b = true then t else e) := by
  cases b
  · exact he
  · exact ht

private theorem SrPureOk.ite_ctx {c : Prop} [inst : Decidable c] {mem : Memory} {os : LinuxOsState}
    {a b : SyscallResult} (ha : c → SrPureOk mem os a) (hb : ¬c → SrPureOk mem os b) :
    SrPureOk mem os (if c then a else b) := by
  cases inst with
  | isTrue hc => exact ha hc
  | isFalse hc => exact hb hc

private theorem SrPureOk.trans {mem : Memory} {os : LinuxOsState} {r1 r2 : SyscallResult}
    (h1 : SrPureOk mem os r1) (h2 : SrPureOk r1.mem r1.os r2) : SrPureOk mem os r2 :=
  ⟨fun hva => h2.va (h1.va hva), h2.sigMask.trans h1.sigMask, h2.sigPending.trans h1.sigPending⟩

private def PureOkSr (f : SyscallHandler) : Prop :=
  ∀ abi args mem os, SrPureOk mem os (f abi args mem os)

private theorem applyOpenVerdict_srPureOk (mem : Memory) (os : LinuxOsState) (v : OpenVerdict) :
    SrPureOk mem os (AsmCore.applyOpenVerdict mem os v) := by
  cases v with
  | opened _ _ ch => cases ch <;> exact ⟨id, rfl, rfl⟩
  | errno _ => exact ⟨id, rfl, rfl⟩
  | trap _ => exact ⟨id, rfl, rfl⟩

private theorem readIovecs_error_srPureOk (mem : Memory) (os : LinuxOsState) :
    ∀ (k : Nat) (vec : BitVec 64) (e : SyscallResult),
      readIovecs mem os vec k = .error e → SrPureOk mem os e
  | 0, _, _, h => nomatch h
  | k + 1, vec, e, h => by
    unfold readIovecs at h
    try dsimp only at h
    cases h1 : !mem.allPerm (·.r) vec 16
    · rw [h1] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases h2 : !mem.canRead vec 16
      · rw [h2] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        cases h3 : (mem.read64 (vec + 8#64)).slt 0#64
        · rw [h3] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
          cases hr : readIovecs mem os (vec + 16#64) k with
          | ok _ => rw [hr] at h; cases h
          | error e' =>
            rw [hr] at h; injection h with he; subst he
            exact readIovecs_error_srPureOk mem os k (vec + 16#64) e' hr
        · rw [h3] at h; simp only [↓reduceIte] at h; injection h with he; subst he
          exact ⟨id, rfl, rfl⟩
      · rw [h2] at h; simp only [↓reduceIte] at h; injection h with he; subst he
        exact ⟨id, rfl, rfl⟩
    · rw [h1] at h; simp only [↓reduceIte] at h; injection h with he; subst he
      exact ⟨id, rfl, rfl⟩

private theorem execIovLoop_srPureOk {step : SyscallHandler} (hstep : PureOkSr step)
    (abi : SyscallAbi) (args : SyscallArgs) :
    ∀ (segs : List (BitVec 64 × BitVec 64)) (mem : Memory) (os : LinuxOsState) (acc : Nat),
      SrPureOk mem os (execIovLoop step abi args mem os acc segs)
  | [], _, _, _ => ⟨id, rfl, rfl⟩
  | (base, len) :: rest, mem, os, acc => by
    unfold execIovLoop
    dsimp only
    have hq : SrPureOk mem os (step abi { args with a1 := base, a2 := len } mem os) :=
      hstep abi { args with a1 := base, a2 := len } mem os
    generalize step abi { args with a1 := base, a2 := len } mem os = r at hq ⊢
    cases r.status
    · dsimp only
      cases r.ret.slt 0#64
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact SrPureOk.ite ⟨hq.va, hq.sigMask, hq.sigPending⟩
          (hq.trans (execIovLoop_srPureOk hstep abi args rest r.mem r.os _))
      · simp only [↓reduceIte]
        exact SrPureOk.ite ⟨hq.va, hq.sigMask, hq.sigPending⟩ ⟨hq.va, hq.sigMask, hq.sigPending⟩
    all_goals exact hq

private theorem evalPpollEntries_vaOk (fs : FsState) (ufds : BitVec 64) :
    ∀ (rem idx count : Nat) (m m' : Memory) (c' : Nat),
      VaOk m → evalPpollEntries fs m ufds rem idx count = some (m', c') → VaOk m'
  | 0, _, _, _, _, _, hva, h => by injection h with hp; injection hp with hm _; exact hm ▸ hva
  | rem + 1, idx, count, m, m', c', hva, h => by
    unfold evalPpollEntries at h
    dsimp only [] at h
    split at h
    · exact evalPpollEntries_vaOk fs ufds rem (idx + 1) count _ m' c' (vaOk_write16 hva) h
    · split at h
      · cases h
      · cases hfd : fs.fds ((m.read32 (ufds + BitVec.ofNat 64 (idx * 8))).zeroExtend 64) with
        | none =>
          rw [hfd] at h; dsimp only [] at h
          split at h
          · exact evalPpollEntries_vaOk fs ufds rem (idx + 1) (count + 1) _ m' c' (vaOk_write16 hva) h
          · cases h
        | some desc =>
          rw [hfd] at h; dsimp only [] at h
          split at h
          · exact evalPpollEntries_vaOk fs ufds rem (idx + 1) count _ m' c' (vaOk_write16 hva) h
          · cases h

private theorem pureOkSr_execRead : PureOkSr AsmCore.execRead := by
  intro abi args mem os; dsimp only [AsmCore.execRead, AsmCore.execEventfdRead]
  cases os.fs.lookupFd (args.a0.truncate 32) with
  | errno _ => exact ⟨id, rfl, rfl⟩
  | trap _ => exact ⟨id, rfl, rfl⟩
  | ok p =>
    rcases p with ⟨fd, desc⟩
    dsimp only []
    cases os.fs.stdinQueue <;>
      repeat (first
        | with_reducible apply SrPureOk.ite_bool
        | with_reducible apply SrPureOk.ite
        | split
        | exact ⟨id, rfl, rfl⟩
        | exact ⟨vaOk_writeBytes, rfl, rfl⟩)

private theorem pureStepOk_execRead (s : State) : PureSvcOk s (execRead s) :=
  (pureOkSr_execRead arm64Abi (arm64Args s) s.mem s.os).toPureSvcOk

private theorem pureOkSr_fsizeExceededResult (mem : Memory) (os : LinuxOsState) :
    SrPureOk mem os (AsmCore.fsizeExceededResult mem os) := by
  unfold AsmCore.fsizeExceededResult
  repeat (first | with_reducible apply SrPureOk.ite | exact ⟨id, rfl, rfl⟩)

private theorem pureOkSr_execWriteCommon (useExplicitPos : Bool) :
    PureOkSr (fun abi args mem os => AsmCore.execWriteCommon abi args mem os useExplicitPos) := by
  intro abi args mem os; dsimp only [AsmCore.execWriteCommon]
  with_reducible apply SrPureOk.ite_bool; · exact ⟨id, rfl, rfl⟩
  cases os.fs.lookupFdSlot (args.a0.truncate 32) with
  | errno _ => exact ⟨id, rfl, rfl⟩
  | trap _ => exact ⟨id, rfl, rfl⟩
  | ok p =>
    rcases p with ⟨fd32, slot, ofd⟩
    dsimp only []
    with_reducible apply SrPureOk.ite_bool; · exact ⟨id, rfl, rfl⟩
    with_reducible apply SrPureOk.ite_bool
    · cases useExplicitPos
      · simp only [Bool.false_eq_true, ↓reduceIte]
        repeat (first | with_reducible apply SrPureOk.ite_bool | with_reducible apply SrPureOk.ite | split | exact ⟨id, rfl, rfl⟩)
      · simp only [↓reduceIte]
        cases os.fs.stdioKindOfSlot fd32 slot ofd <;>
          repeat (first | with_reducible apply SrPureOk.ite_bool | with_reducible apply SrPureOk.ite | exact ⟨id, rfl, rfl⟩)
    · with_reducible apply SrPureOk.ite_bool
      · repeat (first | with_reducible apply SrPureOk.ite_bool | exact ⟨id, rfl, rfl⟩)
      with_reducible apply SrPureOk.ite_bool; · exact ⟨id, rfl, rfl⟩
      with_reducible apply SrPureOk.ite_bool; · exact SrPureOk.ite_bool ⟨id, rfl, rfl⟩ ⟨id, rfl, rfl⟩
      with_reducible apply SrPureOk.ite_bool
      · dsimp only [AsmCore.FdEntry.ofSlotOfd]
        cases ofd.kind with
        | eventfd efd =>
          with_reducible apply SrPureOk.ite_bool; · exact ⟨id, rfl, rfl⟩
          dsimp only [AsmCore.execEventfdWrite]
          repeat (first | with_reducible apply SrPureOk.ite_bool | with_reducible apply SrPureOk.ite | exact ⟨id, rfl, rfl⟩)
        | epoll _ => exact SrPureOk.ite_bool ⟨id, rfl, rfl⟩ ⟨id, rfl, rfl⟩
        | _ => exact ⟨id, rfl, rfl⟩
      with_reducible apply SrPureOk.ite_bool; · exact ⟨id, rfl, rfl⟩
      with_reducible apply SrPureOk.ite_bool; · exact ⟨id, rfl, rfl⟩
      with_reducible apply SrPureOk.ite_bool; · exact ⟨id, rfl, rfl⟩
      with_reducible apply SrPureOk.ite_bool; · exact ⟨id, rfl, rfl⟩
      cases os.rlimits.rlimFsize with
      | none =>
        dsimp only []
        repeat (first | with_reducible apply SrPureOk.ite_bool | with_reducible apply SrPureOk.ite | exact ⟨id, rfl, rfl⟩)
      | some lim =>
        dsimp only []
        have hcase : ∀ (b : Bool) (n : Nat) (f : Nat → SyscallResult),
            (∀ k, SrPureOk mem os (f k)) →
            SrPureOk mem os
              (match (if b = true then Except.error (AsmCore.fsizeExceededResult mem os) else Except.ok n) with
                | .error res => res
                | .ok k => f k) := by
          intro b n f hf; cases b
          · exact hf n
          · exact pureOkSr_fsizeExceededResult mem os
        refine hcase _ _ _ fun count'' => ?_
        repeat (first | with_reducible apply SrPureOk.ite_bool | with_reducible apply SrPureOk.ite | exact ⟨id, rfl, rfl⟩)

private theorem pureOkSr_execWrite : PureOkSr AsmCore.execWrite :=
  pureOkSr_execWriteCommon false

private theorem pureStepOk_execWrite (s : State) : PureSvcOk s (execWrite s) :=
  (pureOkSr_execWrite arm64Abi (arm64Args s) s.mem s.os).toPureSvcOk

private theorem pureStepOk_execPwrite64 (s : State) : PureSvcOk s (execPwrite64 s) :=
  (pureOkSr_execWriteCommon true arm64Abi (arm64Args s) s.mem s.os).toPureSvcOk

private theorem pureOkSr_execRwvCommon {step : SyscallHandler} (hstep : PureOkSr step)
    (isRead : Bool) : PureOkSr (execRwvCommon step isRead) := by
  intro abi args mem os; unfold execRwvCommon; dsimp only []
  with_reducible apply SrPureOk.ite_bool
  · repeat (first | with_reducible apply SrPureOk.ite_bool | with_reducible apply SrPureOk.ite | exact ⟨id, rfl, rfl⟩)
    cases hr : readIovecs mem os args.a1 (args.a2.truncate 32).toNat with
    | error e => exact readIovecs_error_srPureOk mem os _ _ e hr
    | ok segs =>
      dsimp only []
      repeat (first | with_reducible apply SrPureOk.ite_bool | with_reducible apply SrPureOk.ite | exact ⟨id, rfl, rfl⟩)
  · generalize step abi { args with a1 := 0#64, a2 := 0#64 } mem os = probe
    cases probe.status
    · dsimp only []
      repeat (first | with_reducible apply SrPureOk.ite_bool | with_reducible apply SrPureOk.ite | exact ⟨id, rfl, rfl⟩)
      cases hr : readIovecs mem os args.a1 (args.a2.truncate 32).toNat with
      | error e => exact readIovecs_error_srPureOk mem os _ _ e hr
      | ok segs =>
        dsimp only []
        repeat (first | with_reducible apply SrPureOk.ite_bool | with_reducible apply SrPureOk.ite | exact ⟨id, rfl, rfl⟩)
        cases os.fs.lookupFd (args.a0.truncate 32) with
        | errno _ => exact ⟨id, rfl, rfl⟩
        | trap _ => exact ⟨id, rfl, rfl⟩
        | ok p =>
          rcases p with ⟨_, desc⟩
          dsimp only []
          with_reducible apply SrPureOk.ite_bool; · exact ⟨id, rfl, rfl⟩
          with_reducible apply SrPureOk.ite_bool
          · cases os.rlimits.rlimFsize with
            | none => exact execIovLoop_srPureOk hstep abi args segs mem os 0
            | some lim =>
              with_reducible apply SrPureOk.ite_bool
              · exact pureOkSr_fsizeExceededResult mem os
              · exact execIovLoop_srPureOk hstep abi args (AsmCore.truncateIovecs segs (lim - os.fs.writePos desc)) mem os 0
          · exact execIovLoop_srPureOk hstep abi args segs mem os 0
    all_goals exact ⟨id, rfl, rfl⟩

private theorem pureStepOk_execRwvCommon {step : SyscallHandler} (hstep : PureOkSr step)
    (isRead : Bool) (s : State) :
    PureSvcOk s (applySyscallResult s (execRwvCommon step isRead arm64Abi (arm64Args s) s.mem s.os)) :=
  (pureOkSr_execRwvCommon hstep isRead arm64Abi (arm64Args s) s.mem s.os).toPureSvcOk

private theorem pureStepOk_execLseek (s : State) : PureSvcOk s (execLseek s) := by
  unfold execLseek AsmCore.execLseek; apply SrPureOk.toPureSvcOk; dsimp only []
  cases s.os.fs.lookupFd ((s.readReg64 Reg.x0).truncate 32) with
  | errno _ => exact ⟨id, rfl, rfl⟩
  | trap _ => exact ⟨id, rfl, rfl⟩
  | ok p =>
    rcases p with ⟨fd, desc⟩
    dsimp only []
    cases desc.kind <;> cases s.os.fs.stdioKindOf fd desc <;>
      repeat (first | with_reducible apply SrPureOk.ite_bool | with_reducible apply SrPureOk.ite | split | exact ⟨id, rfl, rfl⟩)

private theorem pureStepOk_execFcntl (s : State) : PureSvcOk s (execFcntl s) := by
  unfold execFcntl AsmCore.execFcntl; apply SrPureOk.toPureSvcOk; dsimp only []
  cases s.os.fs.lookupFdSlot ((s.readReg64 Reg.x0).truncate 32) with
  | errno _ => exact ⟨id, rfl, rfl⟩
  | trap _ => exact ⟨id, rfl, rfl⟩
  | ok _ =>
    dsimp only []
    repeat (first | with_reducible apply SrPureOk.ite_bool | with_reducible apply SrPureOk.ite | split | exact ⟨id, rfl, rfl⟩)

private theorem pureStepOk_execIoctl (s : State) : PureSvcOk s (execIoctl s) := by
  unfold execIoctl AsmCore.execIoctl; apply SrPureOk.toPureSvcOk; dsimp only []
  cases s.os.fs.lookupFd ((s.readReg64 Reg.x0).truncate 32) with
  | errno _ => exact ⟨id, rfl, rfl⟩
  | trap _ => exact ⟨id, rfl, rfl⟩
  | ok p =>
    rcases p with ⟨fd, desc⟩
    dsimp only []
    generalize s.os.fs.ttyWinsize.toBytes = wb
    generalize s.os.fs.ttyTermios.toBytes = tb
    cases desc.kind <;> cases s.os.fs.stdioKindOf fd desc <;>
      repeat (first | with_reducible apply SrPureOk.ite_bool | with_reducible apply SrPureOk.ite | exact ⟨id, rfl, rfl⟩ | exact ⟨vaOk_writeBytes, rfl, rfl⟩)

private theorem pureStepOk_execOpenat (s : State) : PureSvcOk s (execOpenat s) := by
  unfold execOpenat AsmCore.execOpenat; apply SrPureOk.toPureSvcOk; dsimp only []
  cases AsmCore.checkOpenFlags arm64Abi ((s.readReg64 Reg.x2).truncate 32) with
  | some v => exact applyOpenVerdict_srPureOk s.mem s.os v
  | none =>
    cases readCString s.mem (s.readReg64 Reg.x1) with
    | trap _ => exact ⟨id, rfl, rfl⟩
    | errno _ => cases s.os.fs.allocFdFrom 0 <;> exact ⟨id, rfl, rfl⟩
    | ok _ => exact applyOpenVerdict_srPureOk s.mem s.os _

private theorem pureStepOk_execUnlinkat (s : State) : PureSvcOk s (execUnlinkat s) := by
  unfold execUnlinkat AsmCore.execUnlinkat; apply SrPureOk.toPureSvcOk; dsimp only
  repeat (first | with_reducible apply SrPureOk.ite_bool | with_reducible apply SrPureOk.ite | split | exact ⟨id, rfl, rfl⟩)

private theorem pureOkSr_execRenameatCommon (flags : BitVec 32) :
    PureOkSr (AsmCore.execRenameatCommon flags) := by
  intro abi args mem os; dsimp only [AsmCore.execRenameatCommon]
  repeat (first | with_reducible apply SrPureOk.ite_bool | with_reducible apply SrPureOk.ite | split | exact ⟨id, rfl, rfl⟩)

private theorem pureStepOk_execRenameat (s : State) : PureSvcOk s (execRenameat s) :=
  (pureOkSr_execRenameatCommon 0#32 arm64Abi (arm64Args s) s.mem s.os).toPureSvcOk

private theorem pureStepOk_execRenameat2 (s : State) : PureSvcOk s (execRenameat2 s) :=
  (pureOkSr_execRenameatCommon ((s.readReg64 Reg.x4).truncate 32) arm64Abi (arm64Args s) s.mem s.os).toPureSvcOk

private theorem pureStepOk_execFtruncate (s : State) : PureSvcOk s (execFtruncate s) := by
  unfold execFtruncate AsmCore.execFtruncate; apply SrPureOk.toPureSvcOk; dsimp only []
  with_reducible apply SrPureOk.ite_bool; · exact ⟨id, rfl, rfl⟩
  cases s.os.fs.lookupFd ((s.readReg64 Reg.x0).truncate 32) with
  | errno _ => exact ⟨id, rfl, rfl⟩
  | trap _ => exact ⟨id, rfl, rfl⟩
  | ok p =>
    rcases p with ⟨fd, desc⟩
    dsimp only []
    with_reducible apply SrPureOk.ite_bool; · exact ⟨id, rfl, rfl⟩
    with_reducible apply SrPureOk.ite_bool; · exact ⟨id, rfl, rfl⟩
    with_reducible apply SrPureOk.ite_bool
    · cases s.os.fs.stdioKindOf fd desc <;>
        repeat (first | with_reducible apply SrPureOk.ite_bool | with_reducible apply SrPureOk.ite | exact ⟨id, rfl, rfl⟩)
    with_reducible apply SrPureOk.ite_bool; · exact ⟨id, rfl, rfl⟩
    with_reducible apply SrPureOk.ite_bool; · exact ⟨id, rfl, rfl⟩
    with_reducible apply SrPureOk.ite_bool; · exact ⟨id, rfl, rfl⟩
    have hcase : ∀ (b1 : Bool) (rlim : Option Nat) (b2 : Nat → Bool) (body : AsmCore.SyscallResult),
        SrPureOk s.mem s.os body →
        SrPureOk s.mem s.os
          (match (if b1 = true then
              match rlim with
              | some lim => if b2 lim = true then some (AsmCore.fsizeExceededResult s.mem s.os) else none
              | none => none
            else none) with
           | some res => res
           | none => body) := by
      intro b1 rlim b2 body hbody
      cases b1
      · exact hbody
      · simp only [↓reduceIte]
        cases rlim with
        | none => exact hbody
        | some lim =>
          dsimp only []
          cases b2 lim
          · exact hbody
          · exact pureOkSr_fsizeExceededResult s.mem s.os
    apply hcase
    with_reducible apply SrPureOk.ite_bool; · exact ⟨id, rfl, rfl⟩
    cases s.os.fs.tree.inodes desc.ino with
    | none => cases (if desc.kind == .localFile then s.os.fs.tree.pathOf desc.ino else none) <;> exact ⟨id, rfl, rfl⟩
    | some inode =>
      cases inode with
      | mk _ content => cases content <;> (try cases (if desc.kind == .localFile then s.os.fs.tree.pathOf desc.ino else none)) <;> exact ⟨id, rfl, rfl⟩

private theorem pureStepOk_execFsync (s : State) : PureSvcOk s (execFsync s) := by
  unfold execFsync AsmCore.execFsync; apply SrPureOk.toPureSvcOk; dsimp only []
  cases s.os.fs.lookupFd ((s.readReg64 Reg.x0).truncate 32) with
  | errno _ => exact ⟨id, rfl, rfl⟩
  | trap _ => exact ⟨id, rfl, rfl⟩
  | ok p =>
    rcases p with ⟨fd, desc⟩
    dsimp only []
    cases desc.kind with
    | oPath | socket _ | devUrandom | eventfd _ | epoll _ | memfd | localDir | localFile | pipeEnd _ _ | custom _ => exact ⟨id, rfl, rfl⟩
    | stdio => cases s.os.fs.stdioKindOf fd desc <;> exact ⟨id, rfl, rfl⟩

private theorem pureStepOk_execClose (s : State) : PureSvcOk s (execClose s) := by
  unfold execClose AsmCore.execClose; apply SrPureOk.toPureSvcOk; dsimp only []
  cases s.os.fs.lookupFd ((s.readReg64 Reg.x0).truncate 32) with
  | errno _ => exact ⟨id, rfl, rfl⟩
  | trap _ => exact ⟨id, rfl, rfl⟩
  | ok p =>
    rcases p with ⟨_, desc⟩
    dsimp only []
    cases desc.kind <;> exact ⟨id, rfl, rfl⟩

private theorem srPureOk_writeStat (mem : Memory) (os : LinuxOsState) (statbuf : BitVec 64)
    (vaLim : Nat) (msg : String) (statBytes : List (BitVec 8)) :
    SrPureOk mem os
      (if !decide (statbuf.toNat + statBytes.length ≤ vaLim) then
        AsmCore.SyscallResult.retVal mem os EFAULT_RET
       else if !mem.canWrite statbuf statBytes.length then
        if mem.canWrite statbuf 1 then
          AsmCore.SyscallResult.trap mem os msg
        else
          AsmCore.SyscallResult.retVal mem os EFAULT_RET
       else
        AsmCore.SyscallResult.retVal (mem.writeBytes statbuf statBytes) os 0#64) := by
  repeat (first | with_reducible apply SrPureOk.ite_bool | exact ⟨id, rfl, rfl⟩ | exact ⟨vaOk_writeBytes, rfl, rfl⟩)

private theorem pureStepOk_execNewfstatat (s : State) :
    PureSvcOk s (liftHandler AsmCore.execNewfstatat s) := by
  unfold liftHandler AsmCore.execNewfstatat; apply SrPureOk.toPureSvcOk; dsimp only []
  with_reducible apply SrPureOk.ite_bool; · exact ⟨id, rfl, rfl⟩
  cases (if (s.readReg64 Reg.x1 == 0#64 && (((s.readReg64 Reg.x3).truncate 32 &&& AT_EMPTY_PATH_W32) != 0#32)) = true
      then .ok "" else readCString s.mem (s.readReg64 Reg.x1)) with
  | trap _ | errno _ => exact ⟨id, rfl, rfl⟩
  | ok rawPath =>
    dsimp only []
    with_reducible apply SrPureOk.ite_bool
    · unfold AsmCore.execFstat; dsimp only []
      cases s.os.fs.lookupFd ((s.readReg64 Reg.x0).truncate 32) with
      | errno _ | trap _ => exact ⟨id, rfl, rfl⟩
      | ok p =>
        rcases p with ⟨fd, desc⟩
        dsimp only []
        with_reducible apply SrPureOk.ite_bool
        · with_reducible apply srPureOk_writeStat
        · with_reducible apply SrPureOk.ite_bool
          · with_reducible apply srPureOk_writeStat
          · with_reducible apply SrPureOk.ite_bool
            · exact ⟨id, rfl, rfl⟩
            · with_reducible apply srPureOk_writeStat
    · split
      · exact ⟨id, rfl, rfl⟩
      · exact ⟨id, rfl, rfl⟩
      · exact ⟨id, rfl, rfl⟩
      · split
        · exact ⟨id, rfl, rfl⟩
        · with_reducible apply srPureOk_writeStat

private theorem pureStepOk_execFstat (s : State) : PureSvcOk s (execFstat s) := by
  unfold execFstat AsmCore.execFstat; apply SrPureOk.toPureSvcOk; dsimp only []
  cases s.os.fs.lookupFd ((s.readReg64 Reg.x0).truncate 32) with
  | errno _ => exact ⟨id, rfl, rfl⟩
  | trap _ => exact ⟨id, rfl, rfl⟩
  | ok p =>
    rcases p with ⟨fd, desc⟩
    dsimp only []
    with_reducible apply SrPureOk.ite_bool
    · with_reducible apply srPureOk_writeStat
    · with_reducible apply SrPureOk.ite_bool
      · with_reducible apply srPureOk_writeStat
      · with_reducible apply SrPureOk.ite_bool
        · exact ⟨id, rfl, rfl⟩
        · with_reducible apply srPureOk_writeStat

private theorem vaOk_writePollRevents {m : Memory} {ufds : BitVec 64} :
    ∀ (revs : List (BitVec 16)), VaOk m → VaOk (writePollRevents m ufds revs)
  | [], hva => hva
  | _ :: rest, hva => vaOk_writePollRevents rest (vaOk_write16 hva)

private theorem pureStepOk_execMkdirat (s : State) : PureSvcOk s (execMkdirat s) := by
  unfold execMkdirat AsmCore.execMkdirat; apply SrPureOk.toPureSvcOk; dsimp only
  repeat (first | with_reducible apply SrPureOk.ite_bool | with_reducible apply SrPureOk.ite | split | exact ⟨id, rfl, rfl⟩)

private theorem pureStepOk_execSymlinkat (s : State) : PureSvcOk s (execSymlinkat s) := by
  unfold execSymlinkat AsmCore.execSymlinkat; apply SrPureOk.toPureSvcOk; dsimp only
  repeat (first | with_reducible apply SrPureOk.ite_bool | with_reducible apply SrPureOk.ite | split | exact ⟨id, rfl, rfl⟩)

private theorem pureStepOk_execFallocate (s : State) : PureSvcOk s (execFallocate s) := by
  unfold execFallocate AsmCore.execFallocate; apply SrPureOk.toPureSvcOk; dsimp only []
  cases s.os.fs.lookupFd ((s.readReg64 Reg.x0).truncate 32) with
  | errno _ => exact ⟨id, rfl, rfl⟩
  | trap _ => exact ⟨id, rfl, rfl⟩
  | ok p =>
    rcases p with ⟨fd, desc⟩
    dsimp only []
    with_reducible apply SrPureOk.ite_bool; · exact ⟨id, rfl, rfl⟩
    with_reducible apply SrPureOk.ite_bool; · exact ⟨id, rfl, rfl⟩
    with_reducible apply SrPureOk.ite_bool; · exact ⟨id, rfl, rfl⟩
    with_reducible apply SrPureOk.ite_bool; · exact ⟨id, rfl, rfl⟩
    with_reducible apply SrPureOk.ite_bool; · exact ⟨id, rfl, rfl⟩
    with_reducible apply SrPureOk.ite_bool
    · cases s.os.fs.stdioKindOf fd desc <;> exact ⟨id, rfl, rfl⟩
    with_reducible apply SrPureOk.ite_bool; · exact ⟨id, rfl, rfl⟩
    with_reducible apply SrPureOk.ite_bool; · exact ⟨id, rfl, rfl⟩
    with_reducible apply SrPureOk.ite_bool; · exact ⟨id, rfl, rfl⟩
    with_reducible apply SrPureOk.ite_bool; · exact ⟨id, rfl, rfl⟩
    with_reducible apply SrPureOk.ite_bool; · exact ⟨id, rfl, rfl⟩
    with_reducible apply SrPureOk.ite_bool; · exact ⟨id, rfl, rfl⟩
    with_reducible apply SrPureOk.ite_bool; · exact ⟨id, rfl, rfl⟩
    have hrlim : ∀ (rlim : Option Nat) (b : Nat → Bool) (body : AsmCore.SyscallResult),
        SrPureOk s.mem s.os body →
        SrPureOk s.mem s.os
          (match (match rlim with
            | some lim => if b lim = true then some (AsmCore.fsizeExceededResult s.mem s.os) else none
            | none => none) with
          | some res => res
          | none => body) := by
      intro rlim b body hbody
      cases rlim with
      | none => exact hbody
      | some lim =>
        dsimp only []
        cases b lim
        · exact hbody
        · exact pureOkSr_fsizeExceededResult s.mem s.os
    cases s.os.fs.tree.inodes desc.ino with
    | none =>
      dsimp only []
      with_reducible apply SrPureOk.ite_bool; · exact ⟨id, rfl, rfl⟩
      apply hrlim
      cases (if desc.kind == .localFile then s.os.fs.tree.pathOf desc.ino else none) <;> exact ⟨id, rfl, rfl⟩
    | some inode =>
      cases inode with
      | mk _ content =>
        cases content with
        | dir | symlink _ | opaqueSymlink _ => exact ⟨id, rfl, rfl⟩
        | file _ | opaqueFile _ =>
          dsimp only []
          with_reducible apply SrPureOk.ite_bool; · exact ⟨id, rfl, rfl⟩
          apply hrlim
          cases (if desc.kind == .localFile then s.os.fs.tree.pathOf desc.ino else none) <;> exact ⟨id, rfl, rfl⟩

private theorem pureStepOk_execFchmod (s : State) : PureSvcOk s (execFchmod s) := by
  unfold execFchmod AsmCore.execFchmod; apply SrPureOk.toPureSvcOk; dsimp only []
  repeat (first | with_reducible apply SrPureOk.ite_bool | with_reducible apply SrPureOk.ite | split | exact ⟨id, rfl, rfl⟩)

private theorem pureStepOk_execFchmodat (s : State) : PureSvcOk s (execFchmodat s) := by
  unfold execFchmodat AsmCore.execFchmodat; apply SrPureOk.toPureSvcOk; dsimp only []
  repeat (first | with_reducible apply SrPureOk.ite_bool | with_reducible apply SrPureOk.ite | split | exact ⟨id, rfl, rfl⟩)

private theorem pureStepOk_execUtimensat (s : State) : PureSvcOk s (execUtimensat s) := by
  unfold execUtimensat AsmCore.execUtimensat; apply SrPureOk.toPureSvcOk; dsimp only []
  repeat (first | with_reducible apply SrPureOk.ite_bool | with_reducible apply SrPureOk.ite | split | exact ⟨id, rfl, rfl⟩)

private theorem pureStepOk_execStatx (s : State) : PureSvcOk s (execStatx s) := by
  unfold execStatx AsmCore.execStatx; apply SrPureOk.toPureSvcOk; dsimp only []
  with_reducible apply SrPureOk.ite_bool; · exact ⟨id, rfl, rfl⟩
  have hpath : ∀ (r : FsResolve String), SrPureOk s.mem s.os (match r with
      | .errno e => _root_.AsmCore.SyscallResult.retVal s.mem s.os (-e)
      | .trap msg => _root_.AsmCore.SyscallResult.trap s.mem s.os msg
      | .ok rawPath =>
        match resolveAtPath s.os.fs ((s.readReg64 Reg.x0).truncate 32) rawPath
            (((s.readReg64 Reg.x2).truncate 32 &&& AT_SYMLINK_NOFOLLOW_W32) == 0#32)
            false false false false (((s.readReg64 Reg.x2).truncate 32 &&& AT_EMPTY_PATH_W32) != 0#32) with
        | .errno e => _root_.AsmCore.SyscallResult.retVal s.mem s.os (-e)
        | .trap msg => _root_.AsmCore.SyscallResult.trap s.mem s.os msg
        | .ok (_, _, none) => _root_.AsmCore.SyscallResult.retVal s.mem s.os (-ENOENT)
        | .ok (_, _, some targetIno) =>
          match s.os.fs.tree.inodes targetIno with
          | none => _root_.AsmCore.SyscallResult.retVal s.mem s.os (-ENOENT)
          | some inode =>
            if !decide ((s.readReg64 Reg.x4).toNat + 256 ≤ (BitVec.ofNat 64 USER_VA_LIMIT).toNat) ||
                !s.mem.canWrite (s.readReg64 Reg.x4) 256 then
              if !decide ((s.readReg64 Reg.x4).toNat + 256 ≤ (BitVec.ofNat 64 USER_VA_LIMIT).toNat) ||
                  !s.mem.canWrite (s.readReg64 Reg.x4) 1 then
                _root_.AsmCore.SyscallResult.retVal s.mem s.os EFAULT_RET
              else
                _root_.AsmCore.SyscallResult.trap s.mem s.os "unmodeled statx partial-fault copy_to_user"
            else
              let bytes := encodeStatx targetIno inode (s.os.fs.tree.linkCount targetIno)
              _root_.AsmCore.SyscallResult.retVal (s.mem.writeBytes (s.readReg64 Reg.x4) bytes) s.os 0#64) := by
    intro r
    cases r with
    | errno _ => exact ⟨id, rfl, rfl⟩
    | trap _ => exact ⟨id, rfl, rfl⟩
    | ok rawPath =>
      dsimp only []
      cases resolveAtPath s.os.fs ((s.readReg64 Reg.x0).truncate 32) rawPath
          (((s.readReg64 Reg.x2).truncate 32 &&& AT_SYMLINK_NOFOLLOW_W32) == 0#32)
          false false false false (((s.readReg64 Reg.x2).truncate 32 &&& AT_EMPTY_PATH_W32) != 0#32) with
      | errno _ => exact ⟨id, rfl, rfl⟩
      | trap _ => exact ⟨id, rfl, rfl⟩
      | ok res =>
        rcases res with ⟨_, _, target?⟩
        cases target? with
        | none => exact ⟨id, rfl, rfl⟩
        | some targetIno =>
          dsimp only []
          cases s.os.fs.tree.inodes targetIno with
          | none => exact ⟨id, rfl, rfl⟩
          | some inode =>
            with_reducible apply SrPureOk.ite_bool
            · exact SrPureOk.ite_bool ⟨id, rfl, rfl⟩ ⟨id, rfl, rfl⟩
            · generalize encodeStatx targetIno inode (s.os.fs.tree.linkCount targetIno) = bs
              exact ⟨vaOk_writeBytes, rfl, rfl⟩
  exact hpath _

private theorem pureStepOk_execOpenat2 (s : State) : PureSvcOk s (execOpenat2 s) := by
  unfold execOpenat2 AsmCore.execOpenat2; apply SrPureOk.toPureSvcOk; dsimp only []
  repeat (first
    | with_reducible apply SrPureOk.ite_bool
    | with_reducible apply SrPureOk.ite
    | exact ⟨id, rfl, rfl⟩)
  cases readCString s.mem (s.readReg64 Reg.x1) with
  | trap _ => exact ⟨id, rfl, rfl⟩
  | errno _ => cases s.os.fs.allocFdFrom 0 <;> exact ⟨id, rfl, rfl⟩
  | ok _ => exact applyOpenVerdict_srPureOk s.mem s.os _

private theorem pureStepOk_execSocket (s : State) : PureSvcOk s (execSocket s) := by
  unfold execSocket AsmCore.execSocket; apply SrPureOk.toPureSvcOk; dsimp only []
  repeat (first | with_reducible apply SrPureOk.ite_bool | with_reducible apply SrPureOk.ite | split | exact ⟨id, rfl, rfl⟩)

private theorem pureStepOk_execEventfd2 (s : State) : PureSvcOk s (execEventfd2 s) := by
  unfold execEventfd2 AsmCore.execEventfd2; apply SrPureOk.toPureSvcOk; dsimp only []
  repeat (first | with_reducible apply SrPureOk.ite_bool | with_reducible apply SrPureOk.ite | split | exact ⟨id, rfl, rfl⟩)

private theorem pureStepOk_execEpollCreate1 (s : State) : PureSvcOk s (execEpollCreate1 s) := by
  unfold execEpollCreate1 AsmCore.execEpollCreate1; apply SrPureOk.toPureSvcOk; dsimp only []
  repeat (first | with_reducible apply SrPureOk.ite_bool | with_reducible apply SrPureOk.ite | split | exact ⟨id, rfl, rfl⟩)

private theorem pureStepOk_execEpollCtl (s : State) : PureSvcOk s (execEpollCtl s) := by
  unfold execEpollCtl AsmCore.execEpollCtl; apply SrPureOk.toPureSvcOk; dsimp only []
  repeat (first | with_reducible apply SrPureOk.ite_bool | with_reducible apply SrPureOk.ite | split | exact ⟨id, rfl, rfl⟩)

private theorem pureStepOk_execSetsockopt (s : State) : PureSvcOk s (execSetsockopt s) := by
  unfold execSetsockopt AsmCore.execSetsockopt; apply SrPureOk.toPureSvcOk; dsimp only []
  repeat (first | with_reducible apply SrPureOk.ite_bool | with_reducible apply SrPureOk.ite | split | exact ⟨id, rfl, rfl⟩)

private theorem pureStepOk_execFchdir (s : State) : PureSvcOk s (execFchdir s) := by
  unfold execFchdir AsmCore.execFchdir; apply SrPureOk.toPureSvcOk; dsimp only
  repeat (first | with_reducible apply SrPureOk.ite_bool | with_reducible apply SrPureOk.ite | split | exact ⟨id, rfl, rfl⟩)

private theorem pureStepOk_execBrk (s : State) : PureSvcOk s (execBrk s) := by
  unfold execBrk AsmCore.execBrk; apply SrPureOk.toPureSvcOk; dsimp only
  have hvalim : (BitVec.ofNat 64 USER_VA_LIMIT).toNat = USER_VA_LIMIT := rfl
  with_reducible apply SrPureOk.ite_bool; · exact ⟨id, rfl, rfl⟩
  with_reducible apply SrPureOk.ite_bool; · exact ⟨id, rfl, rfl⟩
  with_reducible apply SrPureOk.ite_bool; · exact ⟨id, rfl, rfl⟩
  refine SrPureOk.ite_ctx (fun _ => ?_) (fun hge => ?_)
  · with_reducible apply SrPureOk.ite_bool; · exact ⟨id, rfl, rfl⟩
    with_reducible apply SrPureOk.ite_bool; · exact ⟨id, rfl, rfl⟩
    exact ⟨vaOk_unmapNonFrozen, rfl, rfl⟩
  · rw [hvalim]
    refine SrPureOk.ite_ctx (fun _ => ⟨id, rfl, rfl⟩) (fun hnot => ?_)
    have hlim_nat : Arm64.pageAlignUp (s.readReg64 Reg.x0).toNat + BRK_GUARD_GAP ≤ USER_VA_LIMIT :=
      Classical.byContradiction fun hlt => hnot (by simp [hlt])
    have hlim : (BitVec.ofNat 64 (Arm64.pageAlignUp s.os.brk.toNat)).toNat +
        (Arm64.pageAlignUp (s.readReg64 Reg.x0).toNat - Arm64.pageAlignUp s.os.brk.toNat) ≤ USER_VA_LIMIT := by
      have hu64 : USER_VA_LIMIT < 2 ^ 64 := by decide
      have hold_lt : Arm64.pageAlignUp s.os.brk.toNat < 2 ^ 64 := by omega
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hold_lt]
      omega
    with_reducible apply SrPureOk.ite_bool; · exact ⟨id, rfl, rfl⟩
    with_reducible apply SrPureOk.ite_bool; · exact ⟨id, rfl, rfl⟩
    exact ⟨vaOk_mapZero hlim, rfl, rfl⟩

private theorem pureStepOk_execMunmap (s : State) : PureSvcOk s (execMunmap s) := by
  unfold execMunmap AsmCore.execMunmap; apply SrPureOk.toPureSvcOk; dsimp only
  with_reducible apply SrPureOk.ite_bool; · exact ⟨id, rfl, rfl⟩
  with_reducible apply SrPureOk.ite_bool; · exact ⟨id, rfl, rfl⟩
  exact ⟨vaOk_unmapNonFrozen, rfl, rfl⟩

private theorem pureStepOk_execMprotect (s : State) : PureSvcOk s (execMprotect s) := by
  have hsr : SrPureOk s.mem s.os (AsmCore.execMprotect arm64Abi (arm64Args s) s.mem s.os) := by
    unfold AsmCore.execMprotect AsmCore.execMprotectMapped; dsimp only
    repeat (first | with_reducible apply SrPureOk.ite_bool | split | exact ⟨id, rfl, rfl⟩ | exact ⟨vaOk_setPermNonFrozen, rfl, rfl⟩)
  unfold execMprotect
  dsimp only
  split
  · exact ⟨hsr.va, hsr.sigMask, Prod.ext hsr.sigPending rfl⟩
  · exact hsr.toPureSvcOk

private theorem pureStepOk_execMadvise (s : State) : PureSvcOk s (execMadvise s) := by
  unfold execMadvise AsmCore.execMadvise; apply SrPureOk.toPureSvcOk; dsimp only
  repeat (first
    | with_reducible apply SrPureOk.ite_bool
    | exact ⟨id, rfl, rfl⟩
    | exact ⟨vaOk_zeroNonFrozen, rfl, rfl⟩
    | exact ⟨vaOk_madvFreeNonFrozen, rfl, rfl⟩)

private theorem PureSvcOk.of_eq {s s' t : State} (h : s' = t)
    (ht : PureSvcOk s t := by exact ⟨id, rfl, rfl⟩) : PureSvcOk s s' := h ▸ ht

private theorem pureStepOk_execSigaltstack (s : State) : PureSvcOk s (execSigaltstack s) := by
  unfold execSigaltstack AsmCore.execSigaltstack; apply SrPureOk.toPureSvcOk; dsimp only
  with_reducible apply SrPureOk.ite_bool; · exact ⟨id, rfl, rfl⟩
  with_reducible apply SrPureOk.ite_bool; · exact ⟨id, rfl, rfl⟩
  with_reducible apply SrPureOk.ite_bool; · exact ⟨id, rfl, rfl⟩
  with_reducible apply SrPureOk.ite_bool; · exact ⟨id, rfl, rfl⟩
  with_reducible apply SrPureOk.ite_bool; · exact ⟨id, rfl, rfl⟩
  have hos1 :
      let t :=
        if s.readReg64 Reg.x0 == 0#64 then s.os
        else if (s.mem.read32 (s.readReg64 Reg.x0 + 8#64) &&& ~~~SS_AUTODISARM) == SS_DISABLE then
          s.os.setSigAltStack { sp := 0#64, size := 0#64, ssFlags := s.mem.read32 (s.readReg64 Reg.x0 + 8#64) }
        else
          s.os.setSigAltStack
            { sp := s.mem.read64 (s.readReg64 Reg.x0)
              size := s.mem.read64 (s.readReg64 Reg.x0 + 16#64)
              ssFlags := s.mem.read32 (s.readReg64 Reg.x0 + 8#64) }
      (t.sigMask, t.rlimits) = (s.os.sigMask, s.os.rlimits) ∧ t.sigPending = s.os.sigPending := by
    dsimp only
    cases s.readReg64 Reg.x0 == 0#64
    · cases (s.mem.read32 (s.readReg64 Reg.x0 + 8#64) &&& ~~~SS_AUTODISARM) == SS_DISABLE <;> exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  generalize _ = os1 at hos1 ⊢
  with_reducible apply SrPureOk.ite_bool
  · exact ⟨id, hos1.1, hos1.2⟩
  · with_reducible apply SrPureOk.ite_bool
    · exact ⟨id, hos1.1, hos1.2⟩
    · with_reducible apply SrPureOk.ite_bool
      · exact SrPureOk.ite_bool ⟨id, hos1.1, hos1.2⟩ ⟨id, hos1.1, hos1.2⟩
      · exact ⟨vaOk_writeBytes, hos1.1, hos1.2⟩

private theorem pureStepOk_execFutex (s : State) : PureSvcOk s (execFutex s) := by
  unfold execFutex AsmCore.execFutex; apply SrPureOk.toPureSvcOk; dsimp only
  repeat (first | with_reducible apply SrPureOk.ite_bool | exact ⟨id, rfl, rfl⟩)

private theorem pureStepOk_execMmapAt {s : State} {base : BitVec 64} {size : Nat} {prot : BitVec 64}
    {baseMem : Memory} {reclaimed oldMapped oldData : Nat}
    (hlim : base.toNat + size ≤ USER_VA_LIMIT)
    (hbase : VaOk s.mem → VaOk baseMem) :
    PureSvcOk s (applySyscallResult s (AsmCore.execMmapAt s.mem s.os base size prot baseMem reclaimed oldMapped oldData)) := by
  unfold AsmCore.execMmapAt; apply SrPureOk.toPureSvcOk
  with_reducible apply SrPureOk.ite_bool
  · with_reducible apply SrPureOk.ite_bool; · exact ⟨id, rfl, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · intro hva
      cases reclaimed == 0 <;> exact vaOk_setPermNonFrozen (vaOk_mapZero hlim (hbase hva))
    · cases reclaimed == 0 <;> rfl
    · cases reclaimed == 0 <;> rfl
  · with_reducible apply SrPureOk.ite_bool
    · with_reducible apply SrPureOk.ite_bool; · exact ⟨id, rfl, rfl⟩
      refine ⟨?_, ?_, ?_⟩
      · intro hva
        cases reclaimed == 0 <;> exact vaOk_setPermNonFrozen (vaOk_mapZero hlim (hbase hva))
      · cases reclaimed == 0 <;> rfl
      · cases reclaimed == 0 <;> rfl
    · with_reducible apply SrPureOk.ite_bool; · exact ⟨id, rfl, rfl⟩
      with_reducible apply SrPureOk.ite_bool
      · exact ⟨id, rfl, rfl⟩
      · exact ⟨fun hva => vaOk_mapZero hlim (hbase hva), rfl, rfl⟩

private theorem pureStepOkRel_execMmapRel (s s' : State) (hrel : execMmapRel s s') :
    PureSvcOk s s' := by
  unfold execMmapRel AsmCore.execMmapRel at hrel
  dsimp only [arm64Abi, arm64Args] at hrel
  rw [show (BitVec.ofNat 64 USER_VA_LIMIT).toNat = USER_VA_LIMIT from rfl] at hrel
  refine ite_elim_prop (fun h => PureSvcOk.of_eq h) (fun hrel => ?_) hrel
  refine ite_elim_prop (fun h => PureSvcOk.of_eq h) (fun hrel => ?_) hrel
  refine ite_elim_prop (fun h => PureSvcOk.of_eq h) (fun hrel => ?_) hrel
  refine ite_elim_prop (fun hrel => ?_) (fun hrel => ?_) hrel
  · refine ite_elim_prop_ctx (fun _ h => PureSvcOk.of_eq h) (fun hnot hrel => ?_) hrel
    have hlim : (s.readReg64 Reg.x0).toNat + Arm64.pageAlignUp (s.readReg64 Reg.x1).toNat ≤ USER_VA_LIMIT := by
      apply Classical.byContradiction
      intro hlt
      exact hnot (by simp [hlt])
    refine ite_elim_prop (fun h => PureSvcOk.of_eq h) (fun hrel => ?_) hrel
    refine ite_elim_prop (fun h => ?_) (fun hrel => ?_) hrel
    · refine ite_elim_prop (fun h => ?_) (fun h => PureSvcOk.of_eq h) h
      rcases h with h | h | h <;> exact PureSvcOk.of_eq h
    · refine ite_elim_prop (fun h => PureSvcOk.of_eq h) (fun h => ?_) hrel
      rw [h]
      exact pureStepOk_execMmapAt hlim id
  · refine ite_elim_prop (fun hrel => ?_) (fun hrel => ?_) hrel
    · refine ite_elim_prop_ctx (fun _ h => PureSvcOk.of_eq h) (fun hnot hrel => ?_) hrel
      have hlim : (s.readReg64 Reg.x0).toNat + Arm64.pageAlignUp (s.readReg64 Reg.x1).toNat ≤ USER_VA_LIMIT := by
        apply Classical.byContradiction
        intro hlt
        exact hnot (by simp [hlt])
      refine ite_elim_prop (fun h => PureSvcOk.of_eq h) (fun h => ?_) hrel
      rw [h]
      exact pureStepOk_execMmapAt hlim vaOk_unmapNonFrozen
    · rcases hrel with ⟨base, hval, rfl⟩ | ⟨_, rfl⟩
      · exact pureStepOk_execMmapAt hval.2.2.2.2.1 id
      · exact ⟨id, rfl, rfl⟩

private theorem pureStepOkRel_execMadviseRel (s s' : State) (hrel : liftRel AsmCore.execMadviseRel s s') :
    PureSvcOk s s' := by
  unfold liftRel AsmCore.execMadviseRel at hrel
  dsimp only [arm64Abi, arm64Args] at hrel
  refine ite_elim_prop (fun hrel => ?_) (fun hrel => PureSvcOk.of_eq hrel (pureStepOk_execMadvise s)) hrel
  revert hrel
  repeat (first
    | refine ite_elim_prop ?_ ?_
    | exact fun h => PureSvcOk.of_eq h
    | refine fun h => h.elim ?_ ?_)

private theorem pureStepOkRel_execPrctlRel (s s' : State) (hrel : liftRel AsmCore.execPrctlRel s s') :
    PureSvcOk s s' := by
  unfold liftRel AsmCore.execPrctlRel at hrel
  dsimp only [arm64Abi, arm64Args] at hrel
  revert hrel
  repeat (first
    | refine ite_elim_prop ?_ ?_
    | (split; try dsimp only)
    | exact fun h => PureSvcOk.of_eq h
    | refine fun h => h.elim ?_ ?_)

private theorem pureStepOkRel_execMremapRel (s s' : State) (hrel : execMremapRel s s') :
    PureSvcOk s s' := by
  unfold execMremapRel AsmCore.execMremapRel at hrel
  dsimp only [arm64Abi, arm64Args] at hrel
  rw [show (BitVec.ofNat 64 USER_VA_LIMIT).toNat = USER_VA_LIMIT from rfl] at hrel
  refine ite_elim_prop (fun h => PureSvcOk.of_eq h) (fun hrel => ?_) hrel
  refine ite_elim_prop (fun h => PureSvcOk.of_eq h) (fun hrel => ?_) hrel
  refine ite_elim_prop (fun h => PureSvcOk.of_eq h) (fun hrel => ?_) hrel
  rcases hrel with rfl | hrel
  · exact ⟨id, rfl, rfl⟩
  · refine ite_elim_prop_ctx (fun _ hrel => ?_) (fun hnot_old hrel => ?_) hrel
    · refine ite_elim_prop (fun h => PureSvcOk.of_eq h) (fun hrel => ?_) hrel
      refine ite_elim_prop (fun h => PureSvcOk.of_eq h) (fun hrel => ?_) hrel
      exact ite_elim_prop (fun h => PureSvcOk.of_eq h) (fun h => PureSvcOk.of_eq h) hrel
    · have hold_lim : (untaggedAddr (s.readReg64 Reg.x0)).toNat +
          Arm64.pageAlignUp (s.readReg64 Reg.x1).toNat ≤ USER_VA_LIMIT :=
        Classical.byContradiction fun hlt => hnot_old (by simp [hlt])
      refine ite_elim_prop (fun h => PureSvcOk.of_eq h) (fun hrel => ?_) hrel
      refine ite_elim_prop (fun h => PureSvcOk.of_eq h) (fun hrel => ?_) hrel
      refine ite_elim_prop (fun h => PureSvcOk.of_eq h) (fun hrel => ?_) hrel
      refine ite_elim_prop (fun h => PureSvcOk.of_eq h) (fun hrel => ?_) hrel
      rcases hrel with rfl | hrel
      · exact ⟨id, rfl, rfl⟩
      · refine ite_elim_prop (fun hrel => ?_) (fun hrel => ?_) hrel
        · refine ite_elim_prop_ctx (fun hle h => ?_) (fun _ hrel => ?_) hrel
          · have hle' : Arm64.pageAlignUp (s.readReg64 Reg.x2).toNat ≤
                Arm64.pageAlignUp (s.readReg64 Reg.x1).toNat := of_decide_eq_true hle
            rw [h]; exact ⟨vaOk_remapRw (by omega), rfl, rfl⟩
          · refine ite_elim_prop_ctx (fun _ h => PureSvcOk.of_eq h) (fun hnot_new hrel => ?_) hrel
            have hnew_lim : (untaggedAddr (s.readReg64 Reg.x0)).toNat +
                Arm64.pageAlignUp (s.readReg64 Reg.x2).toNat ≤ USER_VA_LIMIT :=
              Classical.byContradiction fun hlt => hnot_new (by simp [hlt])
            refine ite_elim_prop (fun h => PureSvcOk.of_eq h) (fun hrel => ?_) hrel
            refine ite_elim_prop (fun h => PureSvcOk.of_eq h) (fun h => ?_) hrel
            rw [h]; exact ⟨vaOk_remapRw hnew_lim, rfl, rfl⟩
        · refine ite_elim_prop (fun h => PureSvcOk.of_eq h) (fun hrel => ?_) hrel
          rcases hrel with ⟨newBase, hval, rfl⟩ | ⟨_, rfl⟩
          · apply SrPureOk.toPureSvcOk
            exact SrPureOk.ite_bool ⟨id, rfl, rfl⟩ ⟨vaOk_remapRw hval.2.2.2.2.1, rfl, rfl⟩
          · exact ⟨id, rfl, rfl⟩

private theorem pureStepOkRel_execClockGettimeRel (s s' : State) (hrel : execClockGettimeRel s s') :
    PureSvcOk s s' := by
  unfold execClockGettimeRel AsmCore.execClockGettimeRel at hrel
  dsimp only [arm64Abi, arm64Args] at hrel
  refine ite_elim_prop (fun h => PureSvcOk.of_eq h) (fun hrel => ?_) hrel
  refine ite_elim_prop (fun h => PureSvcOk.of_eq h) (fun hrel => ?_) hrel
  refine ite_elim_prop (ite_elim_prop (fun h => PureSvcOk.of_eq h) (fun h => PureSvcOk.of_eq h)) (fun hrel => ?_) hrel
  rcases hrel with ⟨_, rfl⟩
  exact ⟨vaOk_writeBytes, rfl, rfl⟩

private theorem pureStepOkRel_execGetrandomRel (s s' : State) (hrel : execGetrandomRel s s') :
    PureSvcOk s s' := by
  unfold execGetrandomRel AsmCore.execGetrandomRel at hrel
  dsimp only [arm64Abi, arm64Args] at hrel
  refine ite_elim_prop (fun h => PureSvcOk.of_eq h) (fun hrel => ?_) hrel
  refine ite_elim_prop (fun h => PureSvcOk.of_eq h) (fun hrel => ?_) hrel
  refine ite_elim_prop
    (fun hrel => ite_elim_prop (fun h => PureSvcOk.of_eq h) (fun h => PureSvcOk.of_eq h) hrel)
    (fun hrel => ite_elim_prop
      (fun hrel => ite_elim_prop (fun h => PureSvcOk.of_eq h) (fun h => PureSvcOk.of_eq h) hrel)
      (fun hrel => by rcases hrel with ⟨_, _, rfl⟩; exact ⟨vaOk_writeBytes, rfl, rfl⟩) hrel) hrel

private theorem pureStepOkRel_execReadRel (s s' : State) (hrel : execReadRel s s') :
    PureSvcOk s s' := by
  unfold execReadRel AsmCore.execReadRel at hrel
  dsimp only [arm64Abi, arm64Args] at hrel
  cases hlu : s.os.fs.lookupFd ((s.readReg64 Reg.x0).truncate 32) with
  | errno _ | trap _ =>
    rw [hlu] at hrel; exact hrel ▸ pureStepOk_execRead s
  | ok p =>
    rcases p with ⟨_, desc⟩
    rw [hlu] at hrel; dsimp only [] at hrel
    by_cases hk : (desc.kind == .devUrandom) = true
    · simp only [hk, ↓reduceIte] at hrel
      unfold AsmCore.execDevUrandomReadRel at hrel
      dsimp only [arm64Abi] at hrel
      revert hrel
      repeat (first
        | exact fun h => PureSvcOk.of_eq h
        | exact fun h => PureSvcOk.of_eq h ⟨vaOk_writeBytes, rfl, rfl⟩
        | refine ite_elim_prop ?_ ?_
        | exact fun ⟨_, _, h⟩ => PureSvcOk.of_eq h ⟨vaOk_writeBytes, rfl, rfl⟩)
    · simp only [hk] at hrel; exact hrel ▸ pureStepOk_execRead s

private theorem pureStepOkRel_execPread64Rel (s s' : State) (hrel : execPread64Rel s s') :
    PureSvcOk s s' := by
  unfold execPread64Rel AsmCore.execPread64Rel at hrel
  dsimp only [arm64Abi, arm64Args] at hrel
  revert hrel
  repeat (first
    | exact fun h => PureSvcOk.of_eq h
    | exact fun h => PureSvcOk.of_eq h ⟨vaOk_writeBytes, rfl, rfl⟩
    | refine ite_elim_prop ?_ ?_
    | exact fun ⟨_, _, h⟩ => PureSvcOk.of_eq h ⟨vaOk_writeBytes, rfl, rfl⟩
    | (split; try dsimp only))

private theorem pureStepOkRel_execReadlinkatRel (s s' : State) (hrel : execReadlinkatRel s s') :
    PureSvcOk s s' := by
  unfold execReadlinkatRel AsmCore.execReadlinkatRel at hrel
  dsimp only [arm64Abi, arm64Args] at hrel
  revert hrel
  repeat (first
    | exact fun h => PureSvcOk.of_eq h
    | exact fun h => PureSvcOk.of_eq h ⟨vaOk_writeBytes, rfl, rfl⟩
    | refine ite_elim_prop ?_ ?_
    | exact fun ⟨_, _, _, h⟩ => PureSvcOk.of_eq h ⟨vaOk_writeBytes, rfl, rfl⟩
    | (split; try dsimp only))

private theorem pureStepOkRel_execGetdents64Rel (s s' : State) (hrel : execGetdents64Rel s s') :
    PureSvcOk s s' := by
  unfold execGetdents64Rel AsmCore.execGetdents64Rel at hrel
  dsimp only [arm64Abi, arm64Args] at hrel
  revert hrel
  repeat (first
    | exact fun h => PureSvcOk.of_eq h
    | exact fun h => PureSvcOk.of_eq h ⟨vaOk_writeBytes, rfl, rfl⟩
    | refine ite_elim_prop ?_ ?_
    | exact fun ⟨_, _, h⟩ => by
        revert h
        repeat (first
          | exact fun h => PureSvcOk.of_eq h
          | exact fun h => PureSvcOk.of_eq h ⟨vaOk_writeBytes, rfl, rfl⟩
          | refine ite_elim_prop ?_ ?_)
    | (split; try dsimp only []))

private theorem vaOk_writeEpollEvents {abi : SyscallAbi} {m : Memory} {ptr : BitVec 64} :
    ∀ {evs : List EpollEvent}, VaOk m → VaOk (writeEpollEvents abi m ptr evs)
  | [], h => h
  | ev :: rest, h => by
    unfold writeEpollEvents writeEpollEvent
    exact vaOk_writeEpollEvents (vaOk_write64 (vaOk_write32 h))

private theorem pureSvcOk_validEpollDelivery {s s' : State} {evs : List EpollEvent}
    (h : ValidEpollDelivery arm64Abi s.mem s.os (s.readReg64 Reg.x1) evs
      (fun r => s' = applySyscallResult s r)) : PureSvcOk s s' := by
  unfold ValidEpollDelivery at h
  revert h
  refine ite_elim_prop (fun h => PureSvcOk.of_eq h) ?_
  refine ite_elim_prop (fun h => PureSvcOk.of_eq h ⟨vaOk_writeEpollEvents, rfl, rfl⟩) ?_
  exact ite_elim_prop (fun h => PureSvcOk.of_eq h) (fun h => PureSvcOk.of_eq h)

private theorem pureStepOkRel_execEpollPwaitRel (s s' : State) (hrel : execEpollPwaitRel s s') :
    PureSvcOk s s' := by
  unfold execEpollPwaitRel AsmCore.execEpollPwaitRel at hrel
  dsimp only [arm64Abi, arm64Args] at hrel
  revert hrel
  refine ite_elim_prop (fun h => PureSvcOk.of_eq h) ?_
  refine ite_elim_prop (ite_elim_prop (fun h => PureSvcOk.of_eq h) (fun h => PureSvcOk.of_eq h)) ?_
  cases s.os.fs.lookupFd ((s.readReg64 Reg.x0).truncate 32) with
  | errno _ | trap _ => exact fun h => PureSvcOk.of_eq h
  | ok p =>
    rcases p with ⟨_, epDesc⟩
    dsimp only []
    cases epDesc.kind with
    | oPath => exact fun h => PureSvcOk.of_eq h
    | custom _ =>
      refine ite_elim_prop (fun h => PureSvcOk.of_eq h) ?_
      refine ite_elim_prop (fun h => PureSvcOk.of_eq h) ?_
      exact fun h => PureSvcOk.of_eq h
    | epoll ep =>
      dsimp only []
      refine ite_elim_prop (fun h => PureSvcOk.of_eq h) ?_
      refine ite_elim_prop (fun h => PureSvcOk.of_eq h) ?_
      refine ite_elim_prop (fun h => PureSvcOk.of_eq h) ?_
      refine ite_elim_prop ?_ ?_
      · refine ite_elim_prop ?_ ?_
        · exact fun ⟨_, _, hd⟩ => pureSvcOk_validEpollDelivery hd
        · exact fun ⟨_, _, _, hd⟩ => pureSvcOk_validEpollDelivery hd
      · refine ite_elim_prop ?_ ?_
        · exact fun h => h.elim (fun h => PureSvcOk.of_eq h) (fun ⟨_, _, _, hd⟩ => pureSvcOk_validEpollDelivery hd)
        · exact fun h => h.elim (fun h => PureSvcOk.of_eq h) (fun ⟨_, _, _, _, hd⟩ => pureSvcOk_validEpollDelivery hd)
    | _ =>
      refine ite_elim_prop (fun h => PureSvcOk.of_eq h) ?_
      refine ite_elim_prop (fun h => PureSvcOk.of_eq h) ?_
      exact fun h => PureSvcOk.of_eq h

private theorem pureStepOkRel_execPpollRel (s s' : State) (hrel : execPpollRel s s') :
    PureSvcOk s s' := by
  unfold execPpollRel AsmCore.execPpollRel at hrel
  dsimp only [arm64Abi, arm64Args] at hrel
  have hfinishTsp : ∀ (tvSec tvNsec : BitVec 64) (isZeroTimeout : Bool)
      (m1 : Memory) (ret : BitVec 64),
      (VaOk s.mem → VaOk m1) →
      (let tsp := s.readReg64 Reg.x2
       if tsp == 0#64 || isZeroTimeout then
         s' = applySyscallResult s (AsmCore.SyscallResult.retVal m1 s.os ret)
       else if !s.mem.canWrite tsp 16 then
         if !s.mem.canWrite tsp 1 then
           s' = applySyscallResult s (AsmCore.SyscallResult.retVal m1 s.os ret)
         else
           s' = applySyscallResult s (AsmCore.SyscallResult.trap s.mem s.os "unmodeled ppoll partial tsp writeback fault")
       else
         ∃ remSec remNsec : BitVec 64,
           !remSec.slt 0#64 ∧ !remNsec.slt 0#64 ∧ remNsec.toNat < NSEC_PER_SEC ∧
           (remSec.slt tvSec ∨ (remSec = tvSec ∧ !tvNsec.slt remNsec)) ∧
           s' = applySyscallResult s (AsmCore.SyscallResult.retVal
             (m1.writeBytes tsp (leBytes64 remSec ++ leBytes64 remNsec)) s.os ret)) →
      PureSvcOk s s' := by
    intro tvSec tvNsec isZeroTimeout m1 ret hm1
    dsimp only []
    refine ite_elim_prop (fun h => PureSvcOk.of_eq h ⟨hm1, rfl, rfl⟩) ?_
    refine ite_elim_prop (ite_elim_prop (fun h => PureSvcOk.of_eq h ⟨hm1, rfl, rfl⟩)
      (fun h => PureSvcOk.of_eq h)) ?_
    exact fun ⟨_, _, _, _, _, _, h⟩ => PureSvcOk.of_eq h ⟨fun hva => vaOk_writeBytes (hm1 hva), rfl, rfl⟩
  have hcheck : ∀ (tvSec tvNsec : BitVec 64) (isZeroTimeout : Bool),
      (let ufds := s.readReg64 Reg.x0
       let nfds := ((s.readReg64 Reg.x1).truncate 32).toNat
       let tsp := s.readReg64 Reg.x2
       let sigmask := s.readReg64 Reg.x3
       let sigsetsize := s.readReg64 Reg.x4
       let vaLim := (BitVec.ofNat 64 USER_VA_LIMIT).toNat
       let finishTsp (tvSec tvNsec : BitVec 64) (isZeroTimeout : Bool)
           (m1 : Memory) (ret : BitVec 64) : Prop :=
         if tsp == 0#64 || isZeroTimeout then
           s' = applySyscallResult s (AsmCore.SyscallResult.retVal m1 s.os ret)
         else if !s.mem.canWrite tsp 16 then
           if !s.mem.canWrite tsp 1 then
             s' = applySyscallResult s (AsmCore.SyscallResult.retVal m1 s.os ret)
           else
             s' = applySyscallResult s (AsmCore.SyscallResult.trap s.mem s.os "unmodeled ppoll partial tsp writeback fault")
         else
           ∃ remSec remNsec : BitVec 64,
             !remSec.slt 0#64 ∧ !remNsec.slt 0#64 ∧ remNsec.toNat < NSEC_PER_SEC ∧
             (remSec.slt tvSec ∨ (remSec = tvSec ∧ !tvNsec.slt remNsec)) ∧
             s' = applySyscallResult s (AsmCore.SyscallResult.retVal
               (m1.writeBytes tsp (leBytes64 remSec ++ leBytes64 remNsec)) s.os ret)
       if sigmask != 0#64 && sigsetsize != 8#64 then
         s' = applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os (-EINVAL))
       else if sigmask != 0#64 then
         if !decide (sigmask.toNat + 8 ≤ 2 ^ 64) || !s.mem.allPerm (·.r) sigmask 8 then
           s' = applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os EFAULT_RET)
         else
           s' = applySyscallResult s (AsmCore.SyscallResult.trap s.mem s.os "unmodeled ppoll (non-null sigmask)")
       else if nfds > FsState.maxOpenFds then
         finishTsp tvSec tvNsec isZeroTimeout s.mem (-EINVAL)
       else if nfds == 0 then
         if !decide (ufds.toNat ≤ vaLim) then
           finishTsp tvSec tvNsec isZeroTimeout s.mem EFAULT_RET
         else if isZeroTimeout then
           s' = applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os 0#64)
         else if tsp == 0#64 then
           s' = applySyscallResult s (AsmCore.SyscallResult.trap s.mem s.os "unmodeled ppoll (null timeout)")
         else
           finishTsp tvSec tvNsec false s.mem 0#64 ∨
           finishTsp tvSec tvNsec false s.mem (-EINTR)
       else if !decide (ufds.toNat + nfds * 8 ≤ 2 ^ 64) || !s.mem.allPerm (·.r) ufds (nfds * 8) then
         finishTsp tvSec tvNsec isZeroTimeout s.mem EFAULT_RET
       else if !s.mem.canRead ufds (nfds * 8) then
         s' = applySyscallResult s (AsmCore.SyscallResult.trap s.mem s.os "ppoll ufds in lazy-free memory")
       else
         let runRel : Prop :=
           let allRelOk := (List.range nfds).all fun i =>
             let entry := ufds + BitVec.ofNat 64 (i * 8)
             let fd := s.mem.read32 entry
             let events := s.mem.read16 (entry + 4#64)
             if fd.slt 0#32 then true
             else
               match s.os.fs.fds (fd.zeroExtend 64) with
               | none => !decide (fd.toNat < 3) || s.os.fs.isStdioClosed fd.toNat
               | some desc =>
                 match desc.kind with
                 | .oPath => true
                 | .socket sock =>
                   sock.isPollable &&
                     (events &&& ~~~(POLLIN ||| POLLOUT ||| POLLERR ||| POLLHUP)) == 0#16
                 | _ => false
           let hasPollableSock := (List.range nfds).any fun i =>
             let fd := s.mem.read32 (ufds + BitVec.ofNat 64 (i * 8))
             if fd.slt 0#32 then false
             else
               match s.os.fs.fds (fd.zeroExtend 64) with
               | some desc =>
                 match desc.kind with
                 | .socket sock => sock.isPollable
                 | _ => false
               | none => false
           if allRelOk && hasPollableSock then
             if !allPpollReventsWritable s.mem ufds nfds then
               if !anyPpollReventsWritable s.mem ufds nfds then
                 finishTsp tvSec tvNsec isZeroTimeout s.mem EFAULT_RET
               else
                 s' = applySyscallResult s (AsmCore.SyscallResult.trap s.mem s.os "unmodeled ppoll partial revents fault")
             else if isZeroTimeout then
               ∃ revs : List (BitVec 16),
                 revs.length = nfds ∧
                 ValidPollRevents s.os.fs ufds s.mem revs ∧
                 s' = applySyscallResult s (AsmCore.SyscallResult.retVal (writePollRevents s.mem ufds revs) s.os
                   (BitVec.ofNat 64 (revs.countP (· != 0#16))))
             else if tsp == 0#64 then
               s' = applySyscallResult s (AsmCore.SyscallResult.retVal
                 (writePollRevents s.mem ufds (List.replicate nfds 0#16)) s.os (-EINTR)) ∨
               ∃ revs : List (BitVec 16),
                 revs.length = nfds ∧
                 ValidPollRevents s.os.fs ufds s.mem revs ∧
                 revs.countP (· != 0#16) > 0 ∧
                 s' = applySyscallResult s (AsmCore.SyscallResult.retVal (writePollRevents s.mem ufds revs) s.os
                   (BitVec.ofNat 64 (revs.countP (· != 0#16))))
             else
               finishTsp tvSec tvNsec false
                 (writePollRevents s.mem ufds (List.replicate nfds 0#16)) (-EINTR) ∨
               ∃ revs : List (BitVec 16),
                 revs.length = nfds ∧
                 ValidPollRevents s.os.fs ufds s.mem revs ∧
                 finishTsp tvSec tvNsec false (writePollRevents s.mem ufds revs)
                   (BitVec.ofNat 64 (revs.countP (· != 0#16)))
           else if tsp == 0#64 then
             s' = applySyscallResult s (AsmCore.SyscallResult.trap s.mem s.os "unmodeled ppoll (null timeout)")
           else if !isZeroTimeout then
             s' = applySyscallResult s (AsmCore.SyscallResult.trap s.mem s.os "unmodeled ppoll (non-zero timeout)")
           else
             s' = applySyscallResult s (AsmCore.SyscallResult.trap s.mem s.os "unmodeled ppoll")
         if isZeroTimeout then
           match evalPpollEntries s.os.fs s.mem ufds nfds 0 0 with
           | some (m', count) =>
             if !allPpollReventsWritable s.mem ufds nfds then
               if !anyPpollReventsWritable s.mem ufds nfds then
                 s' = applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os EFAULT_RET)
               else
                 s' = applySyscallResult s (AsmCore.SyscallResult.trap s.mem s.os "unmodeled ppoll partial revents fault")
             else
               s' = applySyscallResult s (AsmCore.SyscallResult.retVal m' s.os (BitVec.ofNat 64 count))
           | none => runRel
         else
           runRel) →
      PureSvcOk s s' := by
    intro tvSec tvNsec isZeroTimeout
    dsimp only []
    refine ite_elim_prop (fun h => PureSvcOk.of_eq h) ?_
    refine ite_elim_prop (ite_elim_prop (fun h => PureSvcOk.of_eq h) (fun h => PureSvcOk.of_eq h)) ?_
    refine ite_elim_prop (hfinishTsp tvSec tvNsec isZeroTimeout s.mem (-EINVAL) id) ?_
    refine ite_elim_prop (by
      refine ite_elim_prop (hfinishTsp tvSec tvNsec isZeroTimeout s.mem EFAULT_RET id) ?_
      refine ite_elim_prop (fun h => PureSvcOk.of_eq h) ?_
      refine ite_elim_prop (fun h => PureSvcOk.of_eq h) ?_
      exact fun h => Or.elim h (hfinishTsp tvSec tvNsec false s.mem 0#64 id)
        (hfinishTsp tvSec tvNsec false s.mem (-EINTR) id)) ?_
    refine ite_elim_prop (hfinishTsp tvSec tvNsec isZeroTimeout s.mem EFAULT_RET id) ?_
    refine ite_elim_prop (fun h => PureSvcOk.of_eq h) ?_
    refine ite_elim_prop ?_ ?_
    · cases hp : evalPpollEntries s.os.fs s.mem (s.readReg64 Reg.x0) ((s.readReg64 Reg.x1).truncate 32).toNat 0 0 with
      | none =>
        repeat (first
          | exact fun h => PureSvcOk.of_eq h
          | exact fun h => PureSvcOk.of_eq h ⟨vaOk_writePollRevents _, rfl, rfl⟩
          | exact hfinishTsp tvSec tvNsec isZeroTimeout s.mem EFAULT_RET id
          | exact hfinishTsp tvSec tvNsec false _ (-EINTR) (vaOk_writePollRevents _)
          | exact fun ⟨_, _, _, h⟩ => PureSvcOk.of_eq h ⟨vaOk_writePollRevents _, rfl, rfl⟩
          | exact fun ⟨_, _, _, _, h⟩ => PureSvcOk.of_eq h ⟨vaOk_writePollRevents _, rfl, rfl⟩
          | exact fun ⟨_, _, _, h⟩ => hfinishTsp tvSec tvNsec false _ _ (vaOk_writePollRevents _) h
          | refine ite_elim_prop ?_ ?_
          | refine fun h => Or.elim h ?_ ?_)
      | some p =>
        rcases p with ⟨m', c'⟩
        have hm' : VaOk s.mem → VaOk m' := fun hva =>
          evalPpollEntries_vaOk s.os.fs (s.readReg64 Reg.x0)
            ((s.readReg64 Reg.x1).truncate 32).toNat 0 0 s.mem m' c' hva hp
        repeat (first
          | exact fun h => PureSvcOk.of_eq h
          | exact fun h => PureSvcOk.of_eq h ⟨hm', rfl, rfl⟩
          | refine ite_elim_prop ?_ ?_)
    · repeat (first
        | exact fun h => PureSvcOk.of_eq h
        | exact fun h => PureSvcOk.of_eq h ⟨vaOk_writePollRevents _, rfl, rfl⟩
        | exact hfinishTsp tvSec tvNsec isZeroTimeout s.mem EFAULT_RET id
        | exact hfinishTsp tvSec tvNsec false _ (-EINTR) (vaOk_writePollRevents _)
        | exact fun ⟨_, _, _, h⟩ => PureSvcOk.of_eq h ⟨vaOk_writePollRevents _, rfl, rfl⟩
        | exact fun ⟨_, _, _, _, h⟩ => PureSvcOk.of_eq h ⟨vaOk_writePollRevents _, rfl, rfl⟩
        | exact fun ⟨_, _, _, h⟩ => hfinishTsp tvSec tvNsec false _ _ (vaOk_writePollRevents _) h
        | refine ite_elim_prop ?_ ?_
        | refine fun h => Or.elim h ?_ ?_)
  revert hrel
  refine ite_elim_prop (hcheck 0#64 0#64 false) ?_
  cases readTimespec s.mem (s.readReg64 Reg.x2) with
  | errno _ => exact fun h => PureSvcOk.of_eq h
  | trap _ => exact fun h => PureSvcOk.of_eq h
  | ok p =>
    rcases p with ⟨tvSec, tvNsec⟩
    exact ite_elim_prop (fun h => PureSvcOk.of_eq h) (hcheck tvSec tvNsec (tvSec == 0#64 && tvNsec == 0#64))

private theorem pureStepOkRel_execConnectRel (s s' : State) (hrel : execConnectRel s s') :
    PureSvcOk s s' := by
  unfold execConnectRel AsmCore.execConnectRel at hrel
  dsimp only [arm64Abi, arm64Args] at hrel
  revert hrel
  repeat (first
    | exact fun h => PureSvcOk.of_eq h
    | refine ite_elim_prop ?_ ?_
    | refine fun h => Or.elim h ?_ ?_
    | exact fun ⟨_, _, h⟩ => PureSvcOk.of_eq h
    | (split; try dsimp only))

private theorem pureStepOkRel_execSendtoRel (s s' : State) (hrel : execSendtoRel s s') :
    PureSvcOk s s' := by
  unfold execSendtoRel AsmCore.execSendtoRel at hrel
  dsimp only [arm64Abi, arm64Args] at hrel
  have hepipe : PureSvcOk s (applySyscallResult s
      (let flags := (s.readReg64 Reg.x3).truncate 32
       if (flags &&& MSG_NOSIGNAL) != 0#32 then
         _root_.AsmCore.SyscallResult.retVal s.mem s.os (-EPIPE)
       else
         let blocked := (s.os.sigMask &&& (1#64 <<< 12)) != 0#64
         let act := s.os.getSigAction 13#32
         if !blocked && act.handler == 1#64 then
           _root_.AsmCore.SyscallResult.retVal s.mem s.os (-EPIPE)
         else if !blocked && act.handler == 0#64 then
           _root_.AsmCore.SyscallResult.halt s.mem s.os (.Signaled 13#7)
         else
           _root_.AsmCore.SyscallResult.trap s.mem s.os "unmodeled blocked or caught SIGPIPE")) := by
    apply SrPureOk.toPureSvcOk; dsimp only
    repeat (first | with_reducible apply SrPureOk.ite_bool | with_reducible apply SrPureOk.ite | exact ⟨id, rfl, rfl⟩)
  revert hrel
  repeat (first
    | exact fun h => PureSvcOk.of_eq h
    | exact fun h => PureSvcOk.of_eq h hepipe
    | refine ite_elim_prop ?_ ?_
    | refine fun h => Or.elim h ?_ ?_
    | exact fun ⟨_, _, h⟩ => by
        rw [h]; apply SrPureOk.toPureSvcOk
        repeat (first | with_reducible apply SrPureOk.ite_bool | with_reducible apply SrPureOk.ite | exact ⟨id, rfl, rfl⟩)
    | (split; try dsimp only))

private theorem pureStepOkRel_execRecvfromRel (s s' : State) (hrel : execRecvfromRel s s') :
    PureSvcOk s s' := by
  unfold execRecvfromRel AsmCore.execRecvfromRel at hrel
  dsimp only [arm64Abi, arm64Args] at hrel
  have hdoRecv : ∀ (st : SocketType) (peer? : Option SockaddrIn),
      (let buf := s.readReg64 Reg.x1
       let len' := min (s.readReg64 Reg.x2).toNat MAX_RW_COUNT
       let flags := (s.readReg64 Reg.x3).truncate 32
       let srcAddr := s.readReg64 Reg.x4
       let addrlenPtr := s.readReg64 Reg.x5
       let vaLim := (BitVec.ofNat 64 USER_VA_LIMIT).toNat
       let hasTrunc := (flags &&& MSG_TRUNC) != 0#32
       let recvErr : Prop :=
         ∃ e : BitVec 64,
           (IsSocketErrno e ∨ e = ENOTCONN ∨ (peer?.isNone ∧ st = .stream ∧ e = EINVAL)) ∧
           s' = applySyscallResult s (_root_.AsmCore.SyscallResult.retVal s.mem s.os (-e))
       let checkSrcAddr (bufWritable : Bool) : Prop :=
         if srcAddr == 0#64 then
           if bufWritable then
             (∃ origLen : Nat, ∃ outBytes : List (BitVec 8),
               (if hasTrunc && (st == .dgram || st == .seqpacket) then
                 origLen ≤ INT_MAX ∧ outBytes.length = min len' origLen
                else
                 origLen ≤ len' ∧ outBytes.length = origLen) ∧
               s' = applySyscallResult s (_root_.AsmCore.SyscallResult.retVal (s.mem.writeBytes buf outBytes) s.os (BitVec.ofNat 64 origLen))) ∨
             recvErr
           else
             s' = applySyscallResult s (_root_.AsmCore.SyscallResult.retVal s.mem s.os EFAULT_RET) ∨
             recvErr ∨
             s' = applySyscallResult s (_root_.AsmCore.SyscallResult.retVal s.mem s.os 0#64)
         else
           match peer? with
           | none =>
             s' = applySyscallResult s (_root_.AsmCore.SyscallResult.trap s.mem s.os "unmodeled recvfrom srcAddr on AF_UNIX socket")
           | some peer =>
             let failSrc (mBase : Memory) (errRet : BitVec 64) : Prop :=
               if bufWritable then
                 (∃ outBytes : List (BitVec 8), outBytes.length ≤ len' ∧
                   s' = applySyscallResult s (_root_.AsmCore.SyscallResult.retVal (mBase.writeBytes buf outBytes) s.os errRet)) ∨
                 recvErr
               else
                 s' = applySyscallResult s (_root_.AsmCore.SyscallResult.retVal mBase s.os EFAULT_RET) ∨
                 s' = applySyscallResult s (_root_.AsmCore.SyscallResult.retVal mBase s.os errRet) ∨
                 recvErr
             if !decide (addrlenPtr.toNat + 4 ≤ vaLim) || !s.mem.allPerm (·.r) addrlenPtr 4 then
               failSrc s.mem EFAULT_RET
             else if !s.mem.canRead addrlenPtr 4 then
               s' = applySyscallResult s (_root_.AsmCore.SyscallResult.trap s.mem s.os "recvfrom addrlen in lazy-free memory")
             else
               let userLen := s.mem.read32 addrlenPtr
               if userLen.slt 0#32 then
                 failSrc s.mem (-EINVAL)
               else
                 let klen : Nat := if st == .dgram then 16 else 0
                 let copyLen := min userLen.toNat klen
                 if !s.mem.canWrite addrlenPtr 4 then
                   if !s.mem.canWrite addrlenPtr 1 then
                     failSrc s.mem EFAULT_RET
                   else
                     s' = applySyscallResult s (_root_.AsmCore.SyscallResult.trap s.mem s.os "unmodeled recvfrom partial-fault addrlen")
                 else
                   let mLen := s.mem.writeBytes addrlenPtr (leBytes32 (BitVec.ofNat 32 klen))
                   if copyLen > 0 && (!decide (srcAddr.toNat + copyLen ≤ vaLim) ||
                       !s.mem.canWrite srcAddr copyLen) then
                     if !decide (srcAddr.toNat + copyLen ≤ vaLim) || !s.mem.canWrite srcAddr 1 then
                       failSrc mLen EFAULT_RET
                     else
                       s' = applySyscallResult s (_root_.AsmCore.SyscallResult.trap s.mem s.os "unmodeled recvfrom partial-fault srcAddr")
                   else
                     let sinBytes := encodeSockaddrIn peer
                     let applySrc (m : Memory) : Memory :=
                       let m1 := m.writeBytes addrlenPtr (leBytes32 (BitVec.ofNat 32 klen))
                       if copyLen > 0 then m1.writeBytes srcAddr (sinBytes.take copyLen) else m1
                     if bufWritable then
                       (∃ origLen : Nat, ∃ outBytes : List (BitVec 8),
                         (if hasTrunc && (st == .dgram || st == .seqpacket) then
                           origLen ≤ INT_MAX ∧ outBytes.length = min len' origLen
                          else
                           origLen ≤ len' ∧ outBytes.length = origLen) ∧
                         s' = applySyscallResult s (_root_.AsmCore.SyscallResult.retVal
                           (applySrc (s.mem.writeBytes buf outBytes)) s.os (BitVec.ofNat 64 origLen))) ∨
                       recvErr
                     else
                       s' = applySyscallResult s (_root_.AsmCore.SyscallResult.retVal s.mem s.os EFAULT_RET) ∨
                       recvErr ∨
                       s' = applySyscallResult s (_root_.AsmCore.SyscallResult.retVal (applySrc s.mem) s.os 0#64)
       if len' > 0 && !s.mem.canWrite buf len' then
         if !s.mem.canWrite buf 1 then
           checkSrcAddr false
         else
           s' = applySyscallResult s (_root_.AsmCore.SyscallResult.trap s.mem s.os "unmodeled recvfrom partial-fault buf")
       else
         checkSrcAddr true) →
      PureSvcOk s s' := by
    intro st peer?
    dsimp only []
    have hcheckSrc : ∀ (bufWritable : Bool),
        (let buf := s.readReg64 Reg.x1
         let len' := min (s.readReg64 Reg.x2).toNat MAX_RW_COUNT
         let flags := (s.readReg64 Reg.x3).truncate 32
         let srcAddr := s.readReg64 Reg.x4
         let addrlenPtr := s.readReg64 Reg.x5
         let vaLim := (BitVec.ofNat 64 USER_VA_LIMIT).toNat
         let hasTrunc := (flags &&& MSG_TRUNC) != 0#32
         let recvErr : Prop :=
           ∃ e : BitVec 64,
             (IsSocketErrno e ∨ e = ENOTCONN ∨ (peer?.isNone ∧ st = .stream ∧ e = EINVAL)) ∧
             s' = applySyscallResult s (_root_.AsmCore.SyscallResult.retVal s.mem s.os (-e))
         if srcAddr == 0#64 then
           if bufWritable then
             (∃ origLen : Nat, ∃ outBytes : List (BitVec 8),
               (if hasTrunc && (st == .dgram || st == .seqpacket) then
                 origLen ≤ INT_MAX ∧ outBytes.length = min len' origLen
                else
                 origLen ≤ len' ∧ outBytes.length = origLen) ∧
               s' = applySyscallResult s (_root_.AsmCore.SyscallResult.retVal (s.mem.writeBytes buf outBytes) s.os (BitVec.ofNat 64 origLen))) ∨
             recvErr
           else
             s' = applySyscallResult s (_root_.AsmCore.SyscallResult.retVal s.mem s.os EFAULT_RET) ∨
             recvErr ∨
             s' = applySyscallResult s (_root_.AsmCore.SyscallResult.retVal s.mem s.os 0#64)
         else
           match peer? with
           | none =>
             s' = applySyscallResult s (_root_.AsmCore.SyscallResult.trap s.mem s.os "unmodeled recvfrom srcAddr on AF_UNIX socket")
           | some peer =>
             let failSrc (mBase : Memory) (errRet : BitVec 64) : Prop :=
               if bufWritable then
                 (∃ outBytes : List (BitVec 8), outBytes.length ≤ len' ∧
                   s' = applySyscallResult s (_root_.AsmCore.SyscallResult.retVal (mBase.writeBytes buf outBytes) s.os errRet)) ∨
                 recvErr
               else
                 s' = applySyscallResult s (_root_.AsmCore.SyscallResult.retVal mBase s.os EFAULT_RET) ∨
                 s' = applySyscallResult s (_root_.AsmCore.SyscallResult.retVal mBase s.os errRet) ∨
                 recvErr
             if !decide (addrlenPtr.toNat + 4 ≤ vaLim) || !s.mem.allPerm (·.r) addrlenPtr 4 then
               failSrc s.mem EFAULT_RET
             else if !s.mem.canRead addrlenPtr 4 then
               s' = applySyscallResult s (_root_.AsmCore.SyscallResult.trap s.mem s.os "recvfrom addrlen in lazy-free memory")
             else
               let userLen := s.mem.read32 addrlenPtr
               if userLen.slt 0#32 then
                 failSrc s.mem (-EINVAL)
               else
                 let klen : Nat := if st == .dgram then 16 else 0
                 let copyLen := min userLen.toNat klen
                 if !s.mem.canWrite addrlenPtr 4 then
                   if !s.mem.canWrite addrlenPtr 1 then
                     failSrc s.mem EFAULT_RET
                   else
                     s' = applySyscallResult s (_root_.AsmCore.SyscallResult.trap s.mem s.os "unmodeled recvfrom partial-fault addrlen")
                 else
                   let mLen := s.mem.writeBytes addrlenPtr (leBytes32 (BitVec.ofNat 32 klen))
                   if copyLen > 0 && (!decide (srcAddr.toNat + copyLen ≤ vaLim) ||
                       !s.mem.canWrite srcAddr copyLen) then
                     if !decide (srcAddr.toNat + copyLen ≤ vaLim) || !s.mem.canWrite srcAddr 1 then
                       failSrc mLen EFAULT_RET
                     else
                       s' = applySyscallResult s (_root_.AsmCore.SyscallResult.trap s.mem s.os "unmodeled recvfrom partial-fault srcAddr")
                   else
                     let sinBytes := encodeSockaddrIn peer
                     let applySrc (m : Memory) : Memory :=
                       let m1 := m.writeBytes addrlenPtr (leBytes32 (BitVec.ofNat 32 klen))
                       if copyLen > 0 then m1.writeBytes srcAddr (sinBytes.take copyLen) else m1
                     if bufWritable then
                       (∃ origLen : Nat, ∃ outBytes : List (BitVec 8),
                         (if hasTrunc && (st == .dgram || st == .seqpacket) then
                           origLen ≤ INT_MAX ∧ outBytes.length = min len' origLen
                          else
                           origLen ≤ len' ∧ outBytes.length = origLen) ∧
                         s' = applySyscallResult s (_root_.AsmCore.SyscallResult.retVal
                           (applySrc (s.mem.writeBytes buf outBytes)) s.os (BitVec.ofNat 64 origLen))) ∨
                       recvErr
                     else
                       s' = applySyscallResult s (_root_.AsmCore.SyscallResult.retVal s.mem s.os EFAULT_RET) ∨
                       recvErr ∨
                       s' = applySyscallResult s (_root_.AsmCore.SyscallResult.retVal (applySrc s.mem) s.os 0#64)) →
        PureSvcOk s s' := by
      intro bufWritable
      dsimp only []
      have hfail : ∀ (mBase : Memory) (hm : VaOk s.mem → VaOk mBase) (errRet : BitVec 64),
          (if bufWritable then
            (∃ outBytes : List (BitVec 8), outBytes.length ≤ min (s.readReg64 Reg.x2).toNat MAX_RW_COUNT ∧
              s' = applySyscallResult s (_root_.AsmCore.SyscallResult.retVal (mBase.writeBytes (s.readReg64 Reg.x1) outBytes) s.os errRet)) ∨
            (∃ e : BitVec 64,
              (IsSocketErrno e ∨ e = ENOTCONN ∨ (peer?.isNone ∧ st = .stream ∧ e = EINVAL)) ∧
              s' = applySyscallResult s (_root_.AsmCore.SyscallResult.retVal s.mem s.os (-e)))
           else
            s' = applySyscallResult s (_root_.AsmCore.SyscallResult.retVal mBase s.os EFAULT_RET) ∨
            s' = applySyscallResult s (_root_.AsmCore.SyscallResult.retVal mBase s.os errRet) ∨
            (∃ e : BitVec 64,
              (IsSocketErrno e ∨ e = ENOTCONN ∨ (peer?.isNone ∧ st = .stream ∧ e = EINVAL)) ∧
              s' = applySyscallResult s (_root_.AsmCore.SyscallResult.retVal s.mem s.os (-e)))) →
          PureSvcOk s s' := by
        intro mBase hm errRet
        refine ite_elim_prop ?_ ?_
        · rintro (⟨_, _, h⟩ | ⟨_, _, h⟩)
          · exact PureSvcOk.of_eq h ⟨fun hva => vaOk_writeBytes (hm hva), rfl, rfl⟩
          · exact PureSvcOk.of_eq h
        · rintro (h | h | ⟨_, _, h⟩)
          · exact PureSvcOk.of_eq h ⟨hm, rfl, rfl⟩
          · exact PureSvcOk.of_eq h ⟨hm, rfl, rfl⟩
          · exact PureSvcOk.of_eq h
      refine ite_elim_prop ?_ ?_
      · refine ite_elim_prop ?_ ?_
        · rintro (⟨_, _, _, h⟩ | ⟨_, _, h⟩)
          · exact PureSvcOk.of_eq h ⟨vaOk_writeBytes, rfl, rfl⟩
          · exact PureSvcOk.of_eq h
        · rintro (h | ⟨_, _, h⟩ | h) <;> exact PureSvcOk.of_eq h
      · cases peer? with
        | none => exact fun h => PureSvcOk.of_eq h
        | some _ =>
          refine ite_elim_prop (hfail s.mem id EFAULT_RET) ?_
          refine ite_elim_prop (fun h => PureSvcOk.of_eq h) ?_
          refine ite_elim_prop (hfail s.mem id (-EINVAL)) ?_
          refine ite_elim_prop (ite_elim_prop (hfail s.mem id EFAULT_RET) (fun h => PureSvcOk.of_eq h)) ?_
          refine ite_elim_prop (ite_elim_prop (hfail _ vaOk_writeBytes EFAULT_RET) (fun h => PureSvcOk.of_eq h)) ?_
          refine ite_elim_prop ?_ ?_
          · rintro (⟨_, _, _, h⟩ | ⟨_, _, h⟩)
            · rw [h]
              refine ⟨fun hva => ?_, rfl, rfl⟩
              dsimp only [applySyscallResult, _root_.AsmCore.SyscallResult.retVal]
              repeat (first
                | exact vaOk_writeBytes (vaOk_writeBytes (vaOk_writeBytes hva))
                | exact vaOk_writeBytes (vaOk_writeBytes hva)
                | split)
            · exact PureSvcOk.of_eq h
          · rintro (h | ⟨_, _, h⟩ | h)
            · exact PureSvcOk.of_eq h
            · exact PureSvcOk.of_eq h
            · rw [h]
              refine ⟨fun hva => ?_, rfl, rfl⟩
              dsimp only [applySyscallResult, _root_.AsmCore.SyscallResult.retVal]
              repeat (first
                | exact vaOk_writeBytes (vaOk_writeBytes hva)
                | exact vaOk_writeBytes hva
                | split)
    exact ite_elim_prop (ite_elim_prop (hcheckSrc false) (fun h => PureSvcOk.of_eq h)) (hcheckSrc true)
  revert hrel
  refine ite_elim_prop (fun h => PureSvcOk.of_eq h) ?_
  cases s.os.fs.lookupFd ((s.readReg64 Reg.x0).truncate 32) with
  | errno _ => exact fun h => PureSvcOk.of_eq h
  | trap _ => exact fun h => PureSvcOk.of_eq h
  | ok p =>
    rcases p with ⟨_, desc⟩
    dsimp only []
    cases desc.kind with
    | socket sock =>
      dsimp only []
      refine ite_elim_prop (fun h => PureSvcOk.of_eq h) ?_
      cases sock with
      | unix st => exact ite_elim_prop (fun h => PureSvcOk.of_eq h) (hdoRecv st none)
      | inet st sockState =>
        cases st <;> cases sockState <;> try exact fun h => PureSvcOk.of_eq h
        · exact ite_elim_prop (fun h => PureSvcOk.of_eq h) (ite_elim_prop (fun h => PureSvcOk.of_eq h) (fun h => PureSvcOk.of_eq h))
        · exact ite_elim_prop (fun h => PureSvcOk.of_eq h) (hdoRecv .stream (some _))
        · exact ite_elim_prop (fun h => PureSvcOk.of_eq h) (ite_elim_prop (fun h => by rcases h with ⟨_, _, h⟩ | h <;> exact PureSvcOk.of_eq h) (ite_elim_prop (fun h => PureSvcOk.of_eq h) (fun h => PureSvcOk.of_eq h)))
        · exact hdoRecv .dgram (some _)
    | _ => exact fun h => PureSvcOk.of_eq h

private theorem pureStepOkRel_execGetsockoptRel (s s' : State) (hrel : execGetsockoptRel s s') :
    PureSvcOk s s' := by
  unfold execGetsockoptRel AsmCore.execGetsockoptRel at hrel
  dsimp only [arm64Abi, arm64Args] at hrel
  revert hrel
  repeat (first
    | exact fun h => PureSvcOk.of_eq h
    | refine ite_elim_prop ?_ ?_
    | exact fun ⟨_, _, h⟩ => PureSvcOk.of_eq h ⟨fun hva => vaOk_writeBytes (vaOk_writeBytes hva), rfl, rfl⟩
    | (split; try dsimp only))

private theorem pureStepOkRel_execShutdownRel (s s' : State) (hrel : execShutdownRel s s') :
    PureSvcOk s s' := by
  unfold execShutdownRel AsmCore.execShutdownRel at hrel
  dsimp only [arm64Abi, arm64Args] at hrel
  revert hrel
  repeat (first
    | exact fun h => PureSvcOk.of_eq h
    | refine ite_elim_prop ?_ ?_
    | refine fun h => Or.elim h ?_ ?_
    | (split; try dsimp only))

private theorem pureStepOkRel_execSchedGetaffinityRel (s s' : State)
    (hrel : execSchedGetaffinityRel s s') : PureSvcOk s s' := by
  unfold execSchedGetaffinityRel AsmCore.execSchedGetaffinityRel at hrel
  dsimp only [arm64Abi, arm64Args] at hrel
  refine ite_elim_prop (fun h => PureSvcOk.of_eq h) (fun hrel => ?_) hrel
  rcases hrel with ⟨_, _, _, hrel⟩
  refine ite_elim_prop (fun h => PureSvcOk.of_eq h) (fun hrel => ?_) hrel
  rcases hrel with rfl | hrel
  · exact ⟨id, rfl, rfl⟩
  · refine ite_elim_prop (fun h => PureSvcOk.of_eq h) (fun hrel => ?_) hrel
    refine ite_elim_prop (fun h => PureSvcOk.of_eq h) (fun hrel => ?_) hrel
    rcases hrel with rfl | hrel
    · exact ⟨id, rfl, rfl⟩
    · refine ite_elim_prop
        (fun hrel => ite_elim_prop (fun h => PureSvcOk.of_eq h) (fun h => PureSvcOk.of_eq h) hrel)
        (fun hrel => by rcases hrel with ⟨_, rfl⟩; exact ⟨vaOk_writeBytes, rfl, rfl⟩) hrel

private structure SvcStepOk (s s' : State) : Prop where
  va : VaOk s.mem → VaOk s'.mem
  sigInv : s'.status = .Running →
    SigStateInv s →
    (s'.sigPending &&& ~~~s'.sigMask) = 0#64 ∧
    (s'.sigPending &&& ~~~SIGABRT_BIT) = 0#64 ∧
    s'.os.rlimits = {}
  fpcr : s'.fpcr = s.fpcr

private structure SrSvcOk (mem : Memory) (os : LinuxOsState) (r : SyscallResult) : Prop where
  va : VaOk mem → VaOk r.mem
  sigInv : r.status = .Running →
    SigStateInvCore os →
    (r.os.sigPending &&& ~~~r.os.sigMask) = 0#64 ∧
    (r.os.sigPending &&& ~~~SIGABRT_BIT) = 0#64 ∧
    r.os.rlimits = {}

private theorem SrSvcOk.toSvcStepOk {s : State} {r : SyscallResult}
    (h : SrSvcOk s.mem s.os r) : SvcStepOk s (applySyscallResult s r) :=
  ⟨h.va, (fun hrun hsig => by
    cases hr : r.status with
    | Running => exact h.sigInv hr hsig
    | _ => rw [applySyscallResult, hr] at hrun; nomatch hrun), rfl⟩

private theorem SrSvcOk.ite {c : Prop} [inst : Decidable c] {mem : Memory} {os : LinuxOsState}
    {a b : SyscallResult} (ha : SrSvcOk mem os a) (hb : SrSvcOk mem os b) :
    SrSvcOk mem os (if c then a else b) := by
  cases inst
  · exact hb
  · exact ha

private theorem SrSvcOk.ite_ctx {c : Prop} [inst : Decidable c] {mem : Memory} {os : LinuxOsState}
    {a b : SyscallResult} (ha : c → SrSvcOk mem os a) (hb : ¬c → SrSvcOk mem os b) :
    SrSvcOk mem os (if c then a else b) := by
  cases inst with
  | isTrue hc => exact ha hc
  | isFalse hc => exact hb hc

private theorem SrSvcOk.same {mem : Memory} {os : LinuxOsState} {r : SyscallResult}
    (h : SrPureOk mem os r := by exact ⟨id, rfl, rfl⟩) : SrSvcOk mem os r :=
  ⟨h.va, fun _ hsig =>
    ⟨(Prod.mk.inj h.sigMask).1 ▸ h.sigPending ▸ hsig.1,
     h.sigPending ▸ hsig.2.1,
     (Prod.mk.inj h.sigMask).2 ▸ hsig.2.2⟩⟩

private theorem PureStepOk.toSigStateInv {s s' : State} (h : PureStepOk s s')
    (hsig : SigStateInv s) : SigStateInv s' :=
  ⟨(Prod.mk.inj h.sigMask).1 ▸ (Prod.mk.inj h.sigPending).1 ▸ hsig.1,
   (Prod.mk.inj h.sigPending).1 ▸ hsig.2.1,
   congrArg AsmCore.LinuxOsState.rlimits (Prod.mk.inj (Prod.mk.inj h.sigMask).2).1 ▸ hsig.2.2⟩

private theorem PureSvcOk.toSvcStepOk {s s' : State} (h : PureSvcOk s s') : SvcStepOk s s' :=
  ⟨h.va, fun _ hsig =>
    ⟨(Prod.mk.inj h.sigMask).1 ▸ (Prod.mk.inj h.sigPending).1 ▸ hsig.1,
     (Prod.mk.inj h.sigPending).1 ▸ hsig.2.1,
     (Prod.mk.inj h.sigMask).2 ▸ hsig.2.2⟩,
   (Prod.mk.inj h.sigPending).2⟩

private theorem sigabrt_bit_getElem_ne5 :
    ∀ (i : Nat) (hi : i < 64), i ≠ 5 → SIGABRT_BIT[i] = false := by
  decide

private theorem sigStateInv_set_sigabrt {pend mask : BitVec 64}
    (hsig : (pend &&& ~~~mask) = 0#64 ∧ (pend &&& ~~~SIGABRT_BIT) = 0#64)
    (hblk : (mask &&& SIGABRT_BIT) ≠ 0#64) :
    ((pend ||| SIGABRT_BIT) &&& ~~~mask) = 0#64 ∧
      ((pend ||| SIGABRT_BIT) &&& ~~~SIGABRT_BIT) = 0#64 := by
  have hm5 : mask[5] = true := by
    apply Classical.byContradiction
    intro hm5_f
    apply hblk
    apply BitVec.eq_of_getElem_eq
    intro i hi
    simp only [BitVec.getElem_and, BitVec.getElem_zero]
    by_cases hi5 : i = 5
    · subst hi5; simp [hm5_f]
    · simp [sigabrt_bit_getElem_ne5 i hi hi5]
  have habrt_mask : SIGABRT_BIT &&& ~~~mask = 0#64 := by
    apply BitVec.eq_of_getElem_eq
    intro i hi
    simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_zero]
    by_cases hi5 : i = 5
    · subst hi5; simp [hm5]
    · simp [sigabrt_bit_getElem_ne5 i hi hi5]
  refine ⟨?_, ?_⟩
  · rw [BitVec.and_or_distrib_right, hsig.1, habrt_mask]; rfl
  · rw [BitVec.and_or_distrib_right, hsig.2, BitVec.and_not_self]; rfl

private theorem sigStateInv_clear_bit {pend mask clr : BitVec 64}
    (hsig : (pend &&& ~~~mask) = 0#64 ∧ (pend &&& ~~~SIGABRT_BIT) = 0#64) :
    ((pend &&& ~~~clr) &&& ~~~mask) = 0#64 ∧
      ((pend &&& ~~~clr) &&& ~~~SIGABRT_BIT) = 0#64 := by
  refine ⟨?_, ?_⟩
  · rw [BitVec.and_assoc, BitVec.and_comm (~~~clr), ← BitVec.and_assoc, hsig.1, BitVec.zero_and]
  · rw [BitVec.and_assoc, BitVec.and_comm (~~~clr), ← BitVec.and_assoc, hsig.2, BitVec.zero_and]

private theorem svcStepOk_execTkill (s : State) : SvcStepOk s (execTkill s) := by
  unfold execTkill AsmCore.execTkill; apply SrSvcOk.toSvcStepOk; dsimp only
  with_reducible apply SrSvcOk.ite; · exact SrSvcOk.same
  with_reducible apply SrSvcOk.ite; · exact SrSvcOk.ite SrSvcOk.same SrSvcOk.same
  with_reducible apply SrSvcOk.ite; · exact SrSvcOk.same
  with_reducible apply SrSvcOk.ite; · exact SrSvcOk.same
  with_reducible apply SrSvcOk.ite
  · refine SrSvcOk.ite_ctx (fun hne => ⟨id, fun _ hsig =>
        let h := sigStateInv_set_sigabrt (pend := s.os.sigPending) (mask := s.os.sigMask) ⟨hsig.1, hsig.2.1⟩ (bne_iff_ne.mp hne)
        ⟨h.1, h.2, hsig.2.2⟩⟩)
      (fun _ => SrSvcOk.ite SrSvcOk.same (SrSvcOk.ite SrSvcOk.same SrSvcOk.same))
  · exact SrSvcOk.same

private theorem svcStepOk_execTgkill (s : State) : SvcStepOk s (execTgkill s) := by
  unfold execTgkill AsmCore.execTgkill; apply SrSvcOk.toSvcStepOk; dsimp only []
  with_reducible apply SrSvcOk.ite; · exact SrSvcOk.same
  with_reducible apply SrSvcOk.ite; · exact SrSvcOk.ite SrSvcOk.same SrSvcOk.same
  with_reducible apply SrSvcOk.ite; · exact SrSvcOk.same
  with_reducible apply SrSvcOk.ite; · exact SrSvcOk.same
  with_reducible apply SrSvcOk.ite; · exact SrSvcOk.same
  with_reducible apply SrSvcOk.ite
  · refine SrSvcOk.ite_ctx (fun hne => ⟨id, fun _ hsig =>
        let h := sigStateInv_set_sigabrt (pend := s.os.sigPending) (mask := s.os.sigMask) ⟨hsig.1, hsig.2.1⟩ (bne_iff_ne.mp hne)
        ⟨h.1, h.2, hsig.2.2⟩⟩)
      (fun _ => SrSvcOk.ite SrSvcOk.same (SrSvcOk.ite SrSvcOk.same SrSvcOk.same))
  · exact SrSvcOk.same

private theorem svcStepOk_execRtSigaction (s : State) : SvcStepOk s (execRtSigaction s) := by
  unfold execRtSigaction AsmCore.execRtSigaction; apply SrSvcOk.toSvcStepOk; dsimp only []
  with_reducible apply SrSvcOk.ite; · exact SrSvcOk.same
  with_reducible apply SrSvcOk.ite; · exact SrSvcOk.same
  with_reducible apply SrSvcOk.ite; · exact SrSvcOk.same
  with_reducible apply SrSvcOk.ite; · exact SrSvcOk.same
  with_reducible apply SrSvcOk.ite; · exact SrSvcOk.same
  have hos1 :
      let t := if s.readReg64 Reg.x1 == 0#64 then s.os else
        let handler := s.mem.read64 (s.readReg64 Reg.x1)
        let osAct := s.os.setSigAction ((s.readReg64 Reg.x0).truncate 32)
          { handler := handler
            flags := s.mem.read64 (s.readReg64 Reg.x1 + 8#64) &&& UAPI_SA_FLAGS
            restorer := s.mem.read64 (s.readReg64 Reg.x1 + 16#64)
            mask := s.mem.read64 (s.readReg64 Reg.x1 + 24#64) &&& ~~~SIG_UNBLOCKABLE_MASK }
        if (s.readReg64 Reg.x0).truncate 32 == LINUX_SIGABRT && handler == SIG_IGN then
          osAct.setSigPending (osAct.sigPending &&& ~~~SIGABRT_MASK)
        else osAct
      SigStateInvCore s.os →
      (t.sigPending &&& ~~~t.sigMask) = 0#64 ∧
      (t.sigPending &&& ~~~SIGABRT_BIT) = 0#64 ∧
      t.rlimits = {} := by
    dsimp only []
    cases s.readReg64 Reg.x1 == 0#64
    · cases ((s.readReg64 Reg.x0).truncate 32 == LINUX_SIGABRT && s.mem.read64 (s.readReg64 Reg.x1) == SIG_IGN)
      · exact fun hsig => ⟨hsig.1, hsig.2.1, hsig.2.2⟩
      · exact fun hsig =>
          let h := sigStateInv_clear_bit ⟨hsig.1, hsig.2.1⟩
          ⟨h.1, h.2, hsig.2.2⟩
    · exact fun hsig => ⟨hsig.1, hsig.2.1, hsig.2.2⟩
  generalize _ = os1 at hos1 ⊢
  with_reducible apply SrSvcOk.ite
  · exact ⟨id, fun _ hsig => hos1 hsig⟩
  · with_reducible apply SrSvcOk.ite
    · exact ⟨id, fun _ hsig => hos1 hsig⟩
    · with_reducible apply SrSvcOk.ite
      · exact SrSvcOk.ite ⟨id, fun _ hsig => hos1 hsig⟩ ⟨id, fun _ hsig => hos1 hsig⟩
      · exact ⟨vaOk_writeBytes, fun _ hsig => hos1 hsig⟩

private theorem srSvcOk_rtSigprocmask_deliver (mem mem2 : Memory) (os os1 : LinuxOsState)
    (ret2 : BitVec 64) (hmem2_va : VaOk mem → VaOk mem2)
    (hos1_sp : os1.sigPending = os.sigPending) (hos1_rl : os1.rlimits = os.rlimits) :
    SrSvcOk mem os
      (let deliverable := os1.sigPending &&& ~~~os1.sigMask
       if deliverable == 0#64 then
         _root_.AsmCore.SyscallResult.retVal mem2 os1 ret2
       else if deliverable == SIGABRT_MASK then
         let os3 := os1.setSigPending (os1.sigPending &&& ~~~SIGABRT_MASK)
         let disp := (os3.getSigAction LINUX_SIGABRT).handler
         if disp == SIG_DFL then
           { mem := mem2, os := os3, status := .Signaled 6#7, ret := ret2, writeRet := true, advancePc := true }
         else if disp == SIG_IGN then
           _root_.AsmCore.SyscallResult.retVal mem2 os3 ret2
         else
           { mem := mem2, os := os3, status := .Exception "unmodeled signal handler delivery",
             ret := ret2, writeRet := true, advancePc := true }
       else
         { mem := mem2, os := os1, status := .Exception "unmodeled pending signal delivery",
           ret := ret2, writeRet := true, advancePc := true }) := by
  refine SrSvcOk.ite_ctx (fun hd0 => ⟨hmem2_va, fun _ hsig =>
      ⟨beq_iff_eq.mp hd0, hos1_sp ▸ hsig.2.1, hos1_rl ▸ hsig.2.2⟩⟩) (fun _ => ?_)
  with_reducible apply SrSvcOk.ite
  · with_reducible apply SrSvcOk.ite
    · exact ⟨hmem2_va, fun hrun' _ => nomatch (show ExecStatus.Signaled 6#7 = .Running from hrun')⟩
    · with_reducible apply SrSvcOk.ite
      · refine ⟨hmem2_va, fun _ hsig => ?_⟩
        have hs3_sp : (os1.setSigPending (os1.sigPending &&& ~~~SIGABRT_MASK)).sigPending = 0#64 := by
          show os1.sigPending &&& ~~~SIGABRT_MASK = 0#64
          rw [hos1_sp]; exact hsig.2.1
        exact ⟨by dsimp only [_root_.AsmCore.SyscallResult.retVal]; rw [hs3_sp, BitVec.zero_and],
               by dsimp only [_root_.AsmCore.SyscallResult.retVal]; rw [hs3_sp, BitVec.zero_and],
               hos1_rl ▸ hsig.2.2⟩
      · exact ⟨hmem2_va, fun hrun' _ => nomatch (show ExecStatus.Exception _ = .Running from hrun')⟩
  · exact ⟨hmem2_va, fun hrun' _ => nomatch (show ExecStatus.Exception _ = .Running from hrun')⟩

private theorem svcStepOk_execRtSigprocmask (s : State) : SvcStepOk s (execRtSigprocmask s) := by
  unfold execRtSigprocmask AsmCore.execRtSigprocmask; apply SrSvcOk.toSvcStepOk; dsimp only
  with_reducible apply SrSvcOk.ite; · exact SrSvcOk.same
  with_reducible apply SrSvcOk.ite; · exact SrSvcOk.same
  with_reducible apply SrSvcOk.ite; · exact SrSvcOk.same
  with_reducible apply SrSvcOk.ite
  · exact ⟨id, fun hrun' _ => nomatch (show ExecStatus.Exception _ = .Running from hrun')⟩
  with_reducible apply SrSvcOk.ite; · exact SrSvcOk.same
  with_reducible apply SrSvcOk.ite
  · exact ⟨id, fun hrun' _ => nomatch (show ExecStatus.Exception _ = .Running from hrun')⟩
  refine srSvcOk_rtSigprocmask_deliver s.mem _ s.os _ _ ?_ ?_ ?_
  · intro hva
    cases s.readReg64 Reg.x2 == 0#64
    · cases (!decide ((s.readReg64 Reg.x2).toNat + 8 ≤ (BitVec.ofNat 64 USER_VA_LIMIT).toNat) || !s.mem.canWrite (s.readReg64 Reg.x2) 8)
      · exact vaOk_writeBytes hva
      · exact hva
    · exact hva
  · cases s.readReg64 Reg.x1 == 0#64 <;> rfl
  · cases s.readReg64 Reg.x1 == 0#64 <;> rfl

private def SvcStepOkRel (R : State → State → Prop) : Prop :=
  ∀ s s', R s s' → SvcStepOk s s'

private theorem svcStepOkRel_ofFn {f : State → State} (hf : ∀ s, SvcStepOk s (f s)) :
    SvcStepOkRel (SvcRel.ofFn f) := fun s _ h => h ▸ hf s

private theorem svcStepOkRel_ofPureFn {f : State → State} (hf : ∀ s, PureSvcOk s (f s)) :
    SvcStepOkRel (SvcRel.ofFn f) := fun s _ h => h ▸ (hf s).toSvcStepOk

private theorem svcStepOkRel_ofPureRel {R : State → State → Prop}
    (hR : ∀ s s', R s s' → PureSvcOk s s') : SvcStepOkRel R :=
  fun s s' h => (hR s s' h).toSvcStepOk

private theorem svcStepOkRel_dispatch_table :
    ∀ (table : List (BitVec 64 × Syscall.SyscallRel)),
      (∀ p ∈ table, SvcStepOkRel p.2) →
      ∀ s s',
        (match table.find? (·.1 == s.readReg64 Reg.x8) with
         | some (_, h) => h s s'
         | none => s' = s.setStatus (.Exception "unmodeled syscall (svc)")) →
        SvcStepOk s s'
  | [], _ => fun _ _ h => ⟨fun hva => h ▸ hva, (fun hrun' _ => by rw [h] at hrun'; nomatch hrun'), h ▸ rfl⟩
  | (nr, h) :: rest, hall => fun s s' hrel => by
    unfold List.find? at hrel
    cases hnr : nr == s.readReg64 Reg.x8
    · rw [hnr] at hrel
      exact svcStepOkRel_dispatch_table rest (fun p hp => hall p (List.mem_cons_of_mem _ hp)) s s' hrel
    · rw [hnr] at hrel
      exact hall (nr, h) (List.Mem.head _) s s' hrel

private theorem svcStepOkRel_dispatch (table : List (BitVec 64 × Syscall.SyscallRel))
    (hall : ∀ p ∈ table, SvcStepOkRel p.2) :
    SvcStepOkRel (Syscall.dispatch table) :=
  svcStepOkRel_dispatch_table table hall

private theorem svcStepOkRel_nil :
    ∀ p ∈ ([] : List (BitVec 64 × Syscall.SyscallRel)), SvcStepOkRel p.2 :=
  fun _ hp => nomatch hp

private theorem svcStepOkRel_cons {nr : BitVec 64} {R : Syscall.SyscallRel}
    {rest : List (BitVec 64 × Syscall.SyscallRel)}
    (hf : SvcStepOkRel R) (hrest : ∀ p ∈ rest, SvcStepOkRel p.2) :
    ∀ p ∈ (nr, R) :: rest, SvcStepOkRel p.2 := by
  intro p hp
  cases hp with
  | head => exact hf
  | tail _ hm => exact hrest p hm

private theorem svcStepOkRel_append {t1 t2 : List (BitVec 64 × Syscall.SyscallRel)}
    (h1 : ∀ p ∈ t1, SvcStepOkRel p.2) (h2 : ∀ p ∈ t2, SvcStepOkRel p.2) :
    ∀ p ∈ t1 ++ t2, SvcStepOkRel p.2 := by
  intro p hp
  rcases List.mem_append.mp hp with hp1 | hp2
  · exact h1 p hp1
  · exact h2 p hp2

private theorem svcStepOkRel_stdioTable : ∀ p ∈ Syscall.stdioTable, SvcStepOkRel p.2 :=
  svcStepOkRel_cons (svcStepOkRel_ofPureRel pureStepOkRel_execReadRel) <|
  svcStepOkRel_cons (svcStepOkRel_ofPureFn pureStepOk_execWrite) <|
  svcStepOkRel_cons (svcStepOkRel_ofPureFn (pureStepOk_execRwvCommon pureOkSr_execRead true)) <|
  svcStepOkRel_cons (svcStepOkRel_ofPureFn (pureStepOk_execRwvCommon pureOkSr_execWrite false)) <|
  svcStepOkRel_cons (svcStepOkRel_ofPureFn fun _ => ⟨id, rfl, rfl⟩) <|
  svcStepOkRel_cons (svcStepOkRel_ofPureFn fun _ => ⟨id, rfl, rfl⟩) svcStepOkRel_nil

private theorem svcStepOkRel_fileIoOnlyTable : ∀ p ∈ Syscall.fileIoOnlyTable, SvcStepOkRel p.2 :=
  svcStepOkRel_cons (svcStepOkRel_ofPureFn pureStepOk_execFcntl) <|
  svcStepOkRel_cons (svcStepOkRel_ofPureFn pureStepOk_execIoctl) <|
  svcStepOkRel_cons (svcStepOkRel_ofPureFn pureStepOk_execUnlinkat) <|
  svcStepOkRel_cons (svcStepOkRel_ofPureFn pureStepOk_execRenameat) <|
  svcStepOkRel_cons (svcStepOkRel_ofPureFn pureStepOk_execFtruncate) <|
  svcStepOkRel_cons (svcStepOkRel_ofPureFn pureStepOk_execFchdir) <|
  svcStepOkRel_cons (svcStepOkRel_ofPureFn pureStepOk_execOpenat) <|
  svcStepOkRel_cons (svcStepOkRel_ofPureFn pureStepOk_execClose) <|
  svcStepOkRel_cons (svcStepOkRel_ofPureFn pureStepOk_execLseek) <|
  svcStepOkRel_cons (svcStepOkRel_ofPureRel pureStepOkRel_execPread64Rel) <|
  svcStepOkRel_cons (svcStepOkRel_ofPureFn pureStepOk_execPwrite64) <|
  svcStepOkRel_cons (svcStepOkRel_ofPureFn pureStepOk_execNewfstatat) <|
  svcStepOkRel_cons (svcStepOkRel_ofPureFn pureStepOk_execFstat) <|
  svcStepOkRel_cons (svcStepOkRel_ofPureFn pureStepOk_execFsync) <|
  svcStepOkRel_cons (svcStepOkRel_ofPureFn pureStepOk_execRenameat2) <|
  svcStepOkRel_cons (svcStepOkRel_ofPureFn pureStepOk_execMkdirat) <|
  svcStepOkRel_cons (svcStepOkRel_ofPureFn pureStepOk_execSymlinkat) <|
  svcStepOkRel_cons (svcStepOkRel_ofPureFn pureStepOk_execFallocate) <|
  svcStepOkRel_cons (svcStepOkRel_ofPureFn pureStepOk_execFchmod) <|
  svcStepOkRel_cons (svcStepOkRel_ofPureFn pureStepOk_execFchmodat) <|
  svcStepOkRel_cons (svcStepOkRel_ofPureRel pureStepOkRel_execGetdents64Rel) <|
  svcStepOkRel_cons (svcStepOkRel_ofPureRel pureStepOkRel_execReadlinkatRel) <|
  svcStepOkRel_cons (svcStepOkRel_ofPureFn pureStepOk_execUtimensat) <|
  svcStepOkRel_cons (svcStepOkRel_ofPureFn fun _ => ⟨id, rfl, rfl⟩) <|
  svcStepOkRel_cons (svcStepOkRel_ofPureFn pureStepOk_execStatx) <|
  svcStepOkRel_cons (svcStepOkRel_ofPureFn pureStepOk_execOpenat2) svcStepOkRel_nil

private theorem svcStepOkRel_pollTable : ∀ p ∈ Syscall.pollTable, SvcStepOkRel p.2 :=
  svcStepOkRel_cons (svcStepOkRel_ofPureRel pureStepOkRel_execPpollRel) svcStepOkRel_nil

private theorem svcStepOkRel_eventpollTable : ∀ p ∈ Syscall.eventpollTable, SvcStepOkRel p.2 :=
  svcStepOkRel_cons (svcStepOkRel_ofPureFn pureStepOk_execEventfd2) <|
  svcStepOkRel_cons (svcStepOkRel_ofPureFn pureStepOk_execEpollCreate1) <|
  svcStepOkRel_cons (svcStepOkRel_ofPureFn pureStepOk_execEpollCtl) <|
  svcStepOkRel_cons (svcStepOkRel_ofPureRel pureStepOkRel_execEpollPwaitRel) svcStepOkRel_nil

private theorem svcStepOkRel_overrideEntry {nr : BitVec 64} {h : Syscall.SyscallRel}
    {t : List (BitVec 64 × Syscall.SyscallRel)}
    (hh : SvcStepOkRel h) (ht : ∀ p ∈ t, SvcStepOkRel p.2) :
    ∀ p ∈ AsmCore.Syscall.overrideEntry nr h t, SvcStepOkRel p.2 := by
  induction t with
  | nil => exact fun _ hp => nomatch hp
  | cons hd tl ih =>
    intro p hp
    cases hp with
    | head =>
      dsimp only []
      split
      · exact hh
      · exact ht hd (List.Mem.head tl)
    | tail _ hmem =>
      exact ih (fun q hq => ht q (List.Mem.tail hd hq)) p hmem

private theorem svcStepOkRel_allocTable : ∀ p ∈ Syscall.allocTable, SvcStepOkRel p.2 :=
  svcStepOkRel_overrideEntry (svcStepOkRel_ofPureFn pureStepOk_execMprotect) <|
  svcStepOkRel_cons (svcStepOkRel_ofPureFn pureStepOk_execBrk) <|
  svcStepOkRel_cons (svcStepOkRel_ofPureFn pureStepOk_execMunmap) <|
  svcStepOkRel_cons (svcStepOkRel_ofPureRel pureStepOkRel_execMremapRel) <|
  svcStepOkRel_cons (svcStepOkRel_ofPureRel pureStepOkRel_execMmapRel) <|
  svcStepOkRel_cons (svcStepOkRel_ofPureFn fun s => by
    unfold AsmCore.execMprotect AsmCore.execMprotectMapped; apply SrPureOk.toPureSvcOk; dsimp only
    repeat (first | with_reducible apply SrPureOk.ite_bool | split | exact ⟨id, rfl, rfl⟩ | exact ⟨vaOk_setPermNonFrozen, rfl, rfl⟩)) <|
  svcStepOkRel_cons (svcStepOkRel_ofPureRel pureStepOkRel_execMadviseRel) svcStepOkRel_nil

private theorem svcStepOkRel_signalsTable : ∀ p ∈ Syscall.signalsTable, SvcStepOkRel p.2 :=
  svcStepOkRel_cons (svcStepOkRel_ofFn svcStepOk_execTkill) <|
  svcStepOkRel_cons (svcStepOkRel_ofFn svcStepOk_execTgkill) <|
  svcStepOkRel_cons (svcStepOkRel_ofPureFn pureStepOk_execSigaltstack) <|
  svcStepOkRel_cons (svcStepOkRel_ofFn svcStepOk_execRtSigaction) <|
  svcStepOkRel_cons (svcStepOkRel_ofFn svcStepOk_execRtSigprocmask) svcStepOkRel_nil

private theorem svcStepOkRel_timeTable : ∀ p ∈ Syscall.timeTable, SvcStepOkRel p.2 :=
  svcStepOkRel_cons (svcStepOkRel_ofPureRel pureStepOkRel_execClockGettimeRel) svcStepOkRel_nil

private theorem svcStepOkRel_randomTable : ∀ p ∈ Syscall.randomTable, SvcStepOkRel p.2 :=
  svcStepOkRel_cons (svcStepOkRel_ofPureRel pureStepOkRel_execGetrandomRel) svcStepOkRel_nil

private theorem svcStepOkRel_miscTable : ∀ p ∈ Syscall.miscTable, SvcStepOkRel p.2 :=
  svcStepOkRel_cons (svcStepOkRel_ofPureFn fun _ => ⟨id, rfl, rfl⟩) <|
  svcStepOkRel_cons (svcStepOkRel_ofPureFn pureStepOk_execFutex) <|
  svcStepOkRel_cons (svcStepOkRel_ofPureRel pureStepOkRel_execSchedGetaffinityRel) <|
  svcStepOkRel_cons (svcStepOkRel_ofPureFn fun _ => ⟨id, rfl, rfl⟩) <|
  svcStepOkRel_cons (svcStepOkRel_ofPureRel pureStepOkRel_execPrctlRel) <|
  svcStepOkRel_cons (svcStepOkRel_ofPureFn fun _ => ⟨id, rfl, rfl⟩) <|
  svcStepOkRel_cons (svcStepOkRel_ofPureFn fun _ => ⟨id, rfl, rfl⟩) svcStepOkRel_nil

private theorem svcStepOkRel_netTable : ∀ p ∈ Syscall.netTable, SvcStepOkRel p.2 :=
  svcStepOkRel_cons (svcStepOkRel_ofPureFn pureStepOk_execSocket) <|
  svcStepOkRel_cons (svcStepOkRel_ofPureRel pureStepOkRel_execConnectRel) <|
  svcStepOkRel_cons (svcStepOkRel_ofPureRel pureStepOkRel_execSendtoRel) <|
  svcStepOkRel_cons (svcStepOkRel_ofPureRel pureStepOkRel_execRecvfromRel) <|
  svcStepOkRel_cons (svcStepOkRel_ofPureFn pureStepOk_execSetsockopt) <|
  svcStepOkRel_cons (svcStepOkRel_ofPureRel pureStepOkRel_execGetsockoptRel) <|
  svcStepOkRel_cons (svcStepOkRel_ofPureRel pureStepOkRel_execShutdownRel) svcStepOkRel_nil

private theorem svcStepOkRel_standard : SvcStepOkRel Syscall.standard :=
  svcStepOkRel_dispatch Syscall.standardTable
    (svcStepOkRel_append
      (svcStepOkRel_append
        (svcStepOkRel_append
          (svcStepOkRel_append
            (svcStepOkRel_append
              (svcStepOkRel_append
                (svcStepOkRel_append
                  (svcStepOkRel_append
                    (svcStepOkRel_append svcStepOkRel_stdioTable svcStepOkRel_fileIoOnlyTable)
                    svcStepOkRel_pollTable)
                  svcStepOkRel_eventpollTable)
                svcStepOkRel_allocTable)
              svcStepOkRel_signalsTable)
            svcStepOkRel_timeTable)
          svcStepOkRel_randomTable)
        svcStepOkRel_miscTable)
      svcStepOkRel_netTable)

private theorem vaMonoRel_evalSvcRel {svc : Syscall.SyscallRel}
    (hsvc : ∀ s s', svc s s' → VaOk s.mem → VaOk s'.mem)
    (s s' : State) (h : evalSvcRel svc s s') (hva : VaOk s.mem) : VaOk s'.mem := by
  rcases h with ⟨sRaw, sve', hsRaw, _, _, hs'⟩
  subst hs'
  refine ⟨fun a hm => ?_⟩
  by_cases hf : (s.mem.perm a).frozen = true
  · have hmap : (s.mem.perm a).mapped = true := by
      cases hp : s.mem.perm a with
      | none => rw [hp] at hf; cases hf
      | some _ => rfl
    exact hva.ok a hmap
  · have hcells : ((wrapSvcState s sRaw).mem).cells a = sRaw.mem.cells a := by
      unfold wrapSvcState; simp only [hf, Bool.false_eq_true, ↓reduceIte]
    exact (hsvc s sRaw hsRaw hva).ok a (by simpa [Mem.perm, hcells] using hm)

private theorem movprfx_basic_eq {inst : Instr} (s : State) (hmp : inst.isMovprfx = true) :
    (execInstPure inst s).mem = s.mem ∧
    (execInstPure inst s).cpu = s.cpu ∧
    (execInstPure inst s).sigMask = s.sigMask ∧
    (execInstPure inst s).sigPending = s.sigPending ∧
    (execInstPure inst s).os = s.os ∧
    (execInstPure inst s).fpcr = s.fpcr ∧
    (execInstPure inst s).icache = s.icache := by
  cases inst with
  | sve op =>
    cases op with
    | movprfxUnpred _ _ =>
      cases h1 : s.cpu.sve <;>
        simp [execInstPure, execSveInst, SveInstr.isSve2, Sve.execMemOrCtrl?, Sve.execArith?,
          CpuState.setStatus, CpuState.advancePC, CpuState.writeZReg, CpuState.sigMask,
          CpuState.sigPending, h1]
    | movprfxPred _ _ _ _ _ =>
      cases h1 : s.cpu.sve <;>
        simp [execInstPure, execSveInst, SveInstr.isSve2, Sve.execMemOrCtrl?, Sve.execArith?,
          CpuState.setStatus, CpuState.advancePC, CpuState.writeZReg, CpuState.sigMask,
          CpuState.sigPending, h1]
    | _ => cases hmp
  | _ => cases hmp

/-- Every non-`SVC #0` `execInstPure` step preserves `UserVaMapped`. -/
theorem execInstPure_userVaMapped (inst : Instr) {s : State}
    (hva : UserVaMapped s.mem) :
    UserVaMapped (execInstPure inst s).mem := by
  by_cases hmp : inst.isMovprfx = true
  · rw [(movprfx_basic_eq s hmp).1]; exact hva
  · have hnm : inst.isMovprfx = false := Bool.eq_false_iff.mpr hmp
    by_cases h : ∃ rt, inst = .sysReg false 0x5a20#15 rt
    · rcases h with ⟨rt, rfl⟩
      dsimp only [execInstPure]
      repeat (first | exact hva | split)
    · exact ((pureStepOk_execInst inst s (fun rt hEq => h ⟨rt, hEq⟩) hnm).va ⟨hva⟩).ok

/-- Every non-`SVC #0` `execInstPure` step preserves `cpu`. -/
theorem execInstPure_cpu (inst : Instr) (s : State) :
    (execInstPure inst s).cpu = s.cpu := by
  by_cases hmp : inst.isMovprfx = true
  · exact (movprfx_basic_eq s hmp).2.1
  · have hnm : inst.isMovprfx = false := Bool.eq_false_iff.mpr hmp
    by_cases h : ∃ rt, inst = .sysReg false 0x5a20#15 rt
    · rcases h with ⟨rt, rfl⟩; dsimp only [execInstPure]; repeat (first | rfl | split)
    · exact (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (pureStepOk_execInst inst s (fun rt hEq => h ⟨rt, hEq⟩) hnm).sigMask).2).2).1

/-- Every non-`SVC #0` `execInstPure` step preserves `zvaGranule`. -/
theorem execInstPure_zvaGranule (inst : Instr) (s : State) :
    (execInstPure inst s).zvaGranule = s.zvaGranule :=
  congrArg CpuProfile.zvaGranule (execInstPure_cpu inst s)

/-- Every non-`SVC #0` `execInstPure` step preserves `cacheLine`. -/
theorem execInstPure_cacheLine (inst : Instr) (s : State) :
    (execInstPure inst s).cacheLine = s.cacheLine :=
  congrArg CpuProfile.cacheLine (execInstPure_cpu inst s)

/-- Every non-`MOVPRFX` `execInstPure` step preserves `pendingMovprfx = none`. -/
theorem execInstPure_pendingMovprfx_none (inst : Instr) {s : State}
    (hmov : s.sve.pendingMovprfx = none)
    (hnm : inst.isMovprfx = false := by rfl) :
    (execInstPure inst s).sve.pendingMovprfx = none := by
  by_cases h : ∃ rt, inst = .sysReg false 0x5a20#15 rt
  · rcases h with ⟨rt, rfl⟩
    dsimp only [execInstPure]
    repeat (first | exact hmov | split)
  · exact (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (pureStepOk_execInst inst s (fun rt hEq => h ⟨rt, hEq⟩) hnm).sigMask).2).2).2.trans hmov

/-- Every `(execInstCore inst s).Rel s'` preserves `UserVaMapped`. -/
theorem execInstCore_userVaMapped {inst : Instr} {s s' : State}
    (hrel : (execInstCore inst s).Rel s') (hva : UserVaMapped s.mem) :
    UserVaMapped s'.mem := by
  unfold execInstCore at hrel
  split at hrel
  · dsimp only [] at hrel
    split at hrel
    · dsimp only [ExecResult.Rel] at hrel; rw [hrel]; exact hva
    · split at hrel
      · dsimp only [ExecResult.Rel] at hrel; rw [hrel]; exact hva
      · dsimp only [ExecResult.Rel] at hrel; rcases hrel with ⟨_, rfl⟩; exact hva
  · dsimp only [ExecResult.Rel] at hrel
    rw [hrel]; exact execInstPure_userVaMapped _ hva

/-- Every `(execInst inst s).Rel s'` preserves `UserVaMapped`. -/
theorem execInst_userVaMapped {inst : Instr} {s s' : State}
    (hrel : (execInst inst s).Rel s') (hva : UserVaMapped s.mem) :
    UserVaMapped s'.mem := by
  unfold execInst at hrel
  cases hmp : s.sve.pendingMovprfx with
  | none => rw [hmp] at hrel; exact execInstCore_userVaMapped hrel hva
  | some mp =>
    rw [hmp] at hrel; dsimp only [] at hrel
    split at hrel
    · exact execInstCore_userVaMapped hrel hva
    · dsimp only [ExecResult.Rel] at hrel; rw [hrel]; exact hva

/-- Every relational `Syscall.standard` supervisor-call step preserves `UserVaMapped`. -/
theorem evalSvcRel_standard_userVaMapped {s s' : State}
    (hsvc : evalSvcRel Syscall.standard s s')
    (hva : UserVaMapped s.mem) :
    UserVaMapped s'.mem :=
  (vaMonoRel_evalSvcRel (fun s s' h => (svcStepOkRel_standard s s' h).va) s s' hsvc ⟨hva⟩).ok

/-- Every `Step Program.pureMem` transition preserves `UserVaMapped`. -/
theorem step_pureMem_userVaMapped {s s' : State}
    (hstep : Step Program.pureMem s s')
    (hva : UserVaMapped s.mem) :
    UserVaMapped s'.mem := by
  cases hstep with
  | exec _ _ _ hrel => exact execInst_userVaMapped hrel hva
  | exec_svc _ _ _ hsvc => exact evalSvcRel_standard_userVaMapped hsvc hva
  | exec_svc_movprfx _ _ _ => exact hva
  | halt_unmapped _ _ => exact hva

/-- Every `.Running`-preserving non-`SVC #0` `execInstPure` step preserves `SigStateInv`. -/
theorem execInstPure_sigStateInv (inst : Instr) {s : State}
    (_hrun' : (execInstPure inst s).status = .Running)
    (hsig : SigStateInv s) :
    SigStateInv (execInstPure inst s) := by
  by_cases hmp : inst.isMovprfx = true
  · have hb := movprfx_basic_eq s hmp
    exact ⟨hb.2.2.1 ▸ hb.2.2.2.1 ▸ hsig.1, hb.2.2.2.1 ▸ hsig.2.1,
      congrArg AsmCore.LinuxOsState.rlimits hb.2.2.2.2.1 ▸ hsig.2.2⟩
  · have hnm : inst.isMovprfx = false := Bool.eq_false_iff.mpr hmp
    by_cases h : ∃ rt, inst = .sysReg false 0x5a20#15 rt
    · rcases h with ⟨rt, rfl⟩
      dsimp only [execInstPure]
      repeat (first | exact hsig | split)
    · exact (pureStepOk_execInst inst s (fun rt hEq => h ⟨rt, hEq⟩) hnm).toSigStateInv hsig

/-- Every `.Running`-preserving `(execInstCore inst s).Rel s'` preserves `SigStateInv`. -/
theorem execInstCore_sigStateInv {inst : Instr} {s s' : State}
    (hrel : (execInstCore inst s).Rel s') (hrun' : s'.status = .Running) (hsig : SigStateInv s) :
    SigStateInv s' := by
  unfold execInstCore at hrel
  split at hrel
  · dsimp only [] at hrel
    split at hrel
    · dsimp only [ExecResult.Rel] at hrel; rw [hrel]; exact hsig
    · split at hrel
      · dsimp only [ExecResult.Rel] at hrel; rw [hrel]; exact hsig
      · dsimp only [ExecResult.Rel] at hrel; rcases hrel with ⟨_, rfl⟩; exact hsig
  · dsimp only [ExecResult.Rel] at hrel
    rw [hrel] at hrun' ⊢; exact execInstPure_sigStateInv _ hrun' hsig

/-- Every `.Running`-preserving `(execInst inst s).Rel s'` preserves `SigStateInv`. -/
theorem execInst_sigStateInv {inst : Instr} {s s' : State}
    (hrel : (execInst inst s).Rel s') (hrun' : s'.status = .Running) (hsig : SigStateInv s) :
    SigStateInv s' := by
  unfold execInst at hrel
  cases hmp : s.sve.pendingMovprfx with
  | none => rw [hmp] at hrel; exact execInstCore_sigStateInv hrel hrun' hsig
  | some mp =>
    rw [hmp] at hrel; dsimp only [] at hrel
    split at hrel
    · exact execInstCore_sigStateInv hrel hrun' hsig
    · dsimp only [ExecResult.Rel] at hrel; rw [hrel]; exact hsig

/-- Every non-`SVC #0` `execInstPure` step is monotone on per-byte I-cache coherency rank. -/
theorem execInstPure_icache_rank_mono (inst : Instr) (s : State) (a : BitVec 64) :
    (s.icache a).rank ≤ ((execInstPure inst s).icache a).rank := by
  by_cases hmp : inst.isMovprfx = true
  · rw [(movprfx_basic_eq s hmp).2.2.2.2.2.2]
  · have hnm : inst.isMovprfx = false := Bool.eq_false_iff.mpr hmp
    by_cases h : ∃ rt, inst = .sysReg false 0x5a20#15 rt
    · rcases h with ⟨rt, rfl⟩
      dsimp only [execInstPure]
      repeat (first | exact Nat.le_refl _ | split)
    · exact (pureStepOk_execInst inst s (fun rt hEq => h ⟨rt, hEq⟩) hnm).icacheMono a

/-- Every non-`SVC #0` `execInstPure` step preserves `s.os`. -/
theorem execInstPure_os_eq (inst : Instr) (s : State) :
    (execInstPure inst s).os = s.os := by
  by_cases hmp : inst.isMovprfx = true
  · exact (movprfx_basic_eq s hmp).2.2.2.2.1
  · have hnm : inst.isMovprfx = false := Bool.eq_false_iff.mpr hmp
    by_cases h : ∃ rt, inst = .sysReg false 0x5a20#15 rt
    · rcases h with ⟨rt, rfl⟩
      dsimp only [execInstPure]
      repeat (first | rfl | split)
    · exact (Prod.mk.inj (Prod.mk.inj (pureStepOk_execInst inst s (fun rt hEq => h ⟨rt, hEq⟩) hnm).sigMask).2).1

/-- Every non-`MSR FPCR` `execInstPure` step preserves `s.fpcr`. -/
theorem execInstPure_fpcr_eq (inst : Instr) {s : State}
    (hnot : ∀ rt, inst ≠ .sysReg false 0x5a20#15 rt) :
    (execInstPure inst s).fpcr = s.fpcr := by
  by_cases hmp : inst.isMovprfx = true
  · exact (movprfx_basic_eq s hmp).2.2.2.2.2.1
  · exact (Prod.mk.inj (pureStepOk_execInst inst s hnot (Bool.eq_false_iff.mpr hmp)).sigPending).2

/-- Every relational `Syscall.standard` supervisor-call step preserves `s.fpcr`. -/
theorem evalSvcRel_standard_fpcr_eq {s s' : State}
    (hsvc : evalSvcRel Syscall.standard s s') :
    s'.fpcr = s.fpcr := by
  rcases hsvc with ⟨sRaw, sve', hsRaw, _, _, rfl⟩
  exact (svcStepOkRel_standard s sRaw hsRaw).fpcr

/-- Every `.Running`-preserving relational `Syscall.standard` step preserves `SigStateInv`. -/
theorem evalSvcRel_standard_sigStateInv {s s' : State}
    (hsvc : evalSvcRel Syscall.standard s s')
    (hrun' : s'.status = .Running)
    (hsig : SigStateInv s) :
    SigStateInv s' := by
  rcases hsvc with ⟨sRaw, sve', hsRaw, _, _, rfl⟩
  have hrun_raw : sRaw.status = .Running := hrun'
  exact (svcStepOkRel_standard s sRaw hsRaw).sigInv hrun_raw hsig

/-- Every `.Running`-preserving `Step Program.pureMem` transition preserves `SigStateInv`. -/
theorem step_pureMem_sigStateInv {s s' : State}
    (hstep : Step Program.pureMem s s')
    (hrun' : s'.status = .Running)
    (hsig : SigStateInv s) :
    SigStateInv s' := by
  cases hstep with
  | exec _ _ _ hrel => exact execInst_sigStateInv hrel hrun' hsig
  | exec_svc _ _ _ hsvc => exact evalSvcRel_standard_sigStateInv hsvc hrun' hsig
  | exec_svc_movprfx _ _ _ => nomatch hrun'
  | halt_unmapped _ _ => nomatch hrun'


theorem exclOptRel_mono {α : Type} {P Q : α → Prop} (h : ∀ x, P x → Q x)
    {o : Option (Iris.Excl (DiscreteVal α))} (hr : ExclOptRel P o) :
    ExclOptRel Q o :=
  exclOptRel_mono_core h hr

theorem machineRelProp_update_regs {s s' : State} {rb rb' : MachineRegs} {bf : MachineFrag}
    (hrb' : MachineRegs.ofState s' = rb')
    (hmem : s'.mem = s.mem)
    (htpidr : s'.tpidrEl0 = s.tpidrEl0)
    (hbrk : s'.brkStart = s.brkStart ∧ s'.brk = s.brk)
    (hphys : s'.physMemAvail = s.physMemAvail)
    (hfs : s'.fs = s.fs)
    (htrace : s'.trace = s.trace)
    (hsa : s'.sigActions = s.sigActions)
    (hsas : s'.sigAltStack = s.sigAltStack)
    (hexcl : s'.exclFails = s.exclFails)
    (hrel : MachineRelProp s (fragRegs rb • bf))
    (hsm : s'.sigMask = s.sigMask := by rfl)
    (hsp : s'.sigPending = s.sigPending := by rfl)
    (hic : ∀ a, (s.icache a).rank ≤ (s'.icache a).rank := by intro _; exact Nat.le_refl _)
    (hstk : s'.os.isStackByte = s.os.isStackByte := by rfl) :
    MachineRelProp s' (fragRegs rb' • bf) :=
  machineRelPropCore_update_regs arm64LinuxCpuView
    hrb' hmem htpidr hbrk hphys hfs htrace hsa hsas hexcl hrel hsm hsp hic hstk

theorem machineRelProp_update_regsRaw {s s' : State} {rb rb' : MachineRegs} {bf : MachineFrag}
    (hrb' : MachineRegs.ofState s' = rb')
    (hmem : s'.mem = s.mem)
    (htpidr : s'.tpidrEl0 = s.tpidrEl0)
    (hbrk : s'.brkStart = s.brkStart ∧ s'.brk = s.brk)
    (hphys : s'.physMemAvail = s.physMemAvail)
    (hfs : s'.fs = s.fs)
    (htrace : s'.trace = s.trace)
    (hsa : s'.sigActions = s.sigActions)
    (hsas : s'.sigAltStack = s.sigAltStack)
    (hexcl : s'.exclFails = s.exclFails)
    (hrel : MachineRelProp s (fragRegsRaw rb • bf))
    (hsm : s'.sigMask = s.sigMask := by rfl)
    (hsp : s'.sigPending = s.sigPending := by rfl)
    (hic : ∀ a, (s.icache a).rank ≤ (s'.icache a).rank := by intro _; exact Nat.le_refl _)
    (hstk : s'.os.isStackByte = s.os.isStackByte := by rfl) :
    MachineRelProp s' (fragRegsRaw rb' • bf) :=
  machineRelProp_update_regs hrb' hmem htpidr hbrk hphys hfs htrace hsa hsas hexcl hrel hsm hsp hic hstk

/-- Predicate that `inst` neither requires an active local exclusive reservation (`STXR`/`STXP`)
    nor modifies the local exclusive monitor occupancy bit (`LDXR`/`LDXP`/`CLREX`/`SVC #0`). -/
def InstrPreservesExclMon (inst : Instr) : Prop :=
  (∀ sz acq rn rt, inst ≠ .ldxr sz acq rn rt) ∧
  (∀ sz acq rn rt rt2, inst ≠ .ldxp sz acq rn rt rt2) ∧
  (∀ sz rel rs rn rt, inst ≠ .stxr sz rel rs rn rt) ∧
  (∀ sz rel rs rn rt rt2, inst ≠ .stxp sz rel rs rn rt rt2) ∧
  (∀ crm, inst ≠ .barrier crm 2#3) ∧
  inst ≠ .system false 0#16

theorem cont_eq_elim {onExit : ProcessOutcome → Prop} {nextPc : BitVec 64}
    {R : Iris.UPred WorldUR} :
    iprop(R -∗ ExecAtRaw onExit nextPc) ⊢
      iprop(∀ pc' : BitVec 64, (⌜pc' = nextPc⌝ ∗ R) -∗ ExecAtRaw onExit pc') :=
  cont_eq_elim_core arm64ModelArch

/-- Lift a fixed-`nextPc` non-`SVC #0`, non-`STXR`/non-`STXP` `StateInterpMon` basic-update step
    to `ExecAtRaw`. -/
theorem execAtRaw_of_bupd_nextPc {onExit : ProcessOutcome → Prop} {pc nextPc : BitVec 64}
    {word : BitVec 32} {inst : Instr} {P Q : Iris.UPred WorldUR}
    [NoOomUPredCore arm64LinuxCpuView RegWidth P]
    [NoOomUPredCore arm64LinuxCpuView RegWidth Q]
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hstep : ∀ (mon : Bool) (s : State), s.status = .Running → s.pc = pc →
      iprop(StateInterpMon mon s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P) ⊢
        |==> ∃ nextPc' : BitVec 64,
          iprop(⌜(execInstPure inst s).status = .Running ∧
                 (execInstPure inst s).pc = nextPc'⌝ ∗
                StateInterpMon (arm64ExclMonNext Program.pureMem s (execInstPure inst s) mon)
                  (execInstPure inst s) ∗ (⌜nextPc' = nextPc⌝ ∗ Q)))
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h)
    (h_not_stx : (∀ sz rel rs rn rt, inst ≠ .stxr sz rel rs rn rt) ∧
      (∀ sz rel rs rn rt rt2, inst ≠ .stxp sz rel rs rn rt rt2) := by
      exact ⟨(fun _ _ _ _ _ h => by cases h), (fun _ _ _ _ _ _ h => by cases h)⟩)
    (hdet : inst.isDetPure = true := by rfl) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P ∗ (Q -∗ ExecAtRaw onExit nextPc)) ⊢
      ExecAtRaw onExit pc := by
  have h := step_exec_raw (onExit := onExit) (pc := pc) (word := word) (inst := inst)
    (P := P) (Q := fun pc' => iprop(⌜pc' = nextPc⌝ ∗ Q)) halign hdec
    (fun mon s hrun hpc _ => hstep mon s hrun hpc) h_not_svc h_not_stx hdet
  exact (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl cont_eq_elim)).trans h

/-- Pure/branching register-only instruction step with access to `s.fpcr = 0#32` and explicit
    `s'.fpcr = s.fpcr` preservation (`ADD`, `SUB`, `MOV`, `ADR`, `ADRP`, `CMP`, `B`, `B.cond`,
    `CBZ`, `CBNZ`, `TBZ`, `TBNZ`, `BL`, `BLR`, `BR`, `RET`, scalar FP, SIMD ALU, etc.). -/
theorem step_pure_instr_inv {onExit : ProcessOutcome → Prop} {pc nextPc : BitVec 64}
    {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      s.fpcr = 0#32 →
      let s' := execInstPure inst s
      s'.status = .Running ∧
      s'.pc = nextPc ∧
      MachineRegs.ofState s' = rb' ∧
      s'.mem = s.mem ∧
      s'.tpidrEl0 = s.tpidrEl0 ∧
      s'.brkStart = s.brkStart ∧
      s'.brk = s.brk ∧
      s'.physMemAvail = s.physMemAvail ∧
      s'.fs = s.fs ∧
      s'.trace = s.trace ∧
      s'.sigActions = s.sigActions ∧
      s'.sigAltStack = s.sigAltStack ∧
      s'.sigMask = s.sigMask ∧
      s'.sigPending = s.sigPending ∧
      s'.exclFails = s.exclFails ∧
      s'.fpcr = s.fpcr)
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h)
    (h_not_stx : (∀ sz rel rs rn rt, inst ≠ .stxr sz rel rs rn rt) ∧
      (∀ sz rel rs rn rt rt2, inst ≠ .stxp sz rel rs rn rt rt2) := by
      exact ⟨(fun _ _ _ _ _ h => by cases h), (fun _ _ _ _ _ _ h => by cases h)⟩)
    (hdet : inst.isDetPure = true := by rfl)
    (hnm : inst.isMovprfx = false := by rfl) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗
      ownFrag (fragRegs rb) ∗
      (ownFrag (fragRegs rb') -∗ ExecAtRaw onExit nextPc)) ⊢
      ExecAtRaw onExit pc := by
  have h := step_exec_raw (onExit := onExit) (pc := pc) (word := word) (inst := inst)
    (P := ownFrag (fragRegs rb))
    (Q := fun pc' => iprop(⌜pc' = nextPc⌝ ∗ ownFrag (fragRegs rb')))
    halign hdec ?_ h_not_svc h_not_stx hdet
  · exact (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl cont_eq_elim)).trans h
  · intro mon s hrun hpc _
    have hdrop :
        iprop(StateInterpMon mon s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ ownFrag (fragRegs rb)) ⊢
        iprop(StateInterpMon mon s ∗ ownFrag (fragRegs rb)) :=
      Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right
    refine hdrop.trans ?_
    have hrel_pre :
        iprop(StateInterpMon mon s ∗ ownFrag (fragRegs rb)) ⊢
        iprop(⌜MachineRegs.ofState s = rb ∧ s.fpcr = 0#32⌝ ∗ (StateInterpMon mon s ∗ ownFrag (fragRegs rb))) := by
      refine assert_pure_l ?_
      refine (Iris.BI.and_intro (stateInterpMon_ownFrag_rel mon s (fragRegs rb))
        (stateInterpMon_ownFrag_inv mon s (fragRegs rb))).trans ?_
      exact (Iris.BI.pure_and.mp).trans (Iris.BI.pure_mono fun ⟨hr, hinv⟩ => ⟨hr.1, hinv⟩)
    refine hrel_pre.trans ?_
    refine pure_sep_elim_l fun ⟨hrb, hfpcr⟩ => ?_
    obtain ⟨hst', hpc', hrb', hmem', htpidr', hbrks', hbrk', hphys', hfs', htrace', hsa', hsas', hsm', hsp', hexcl', hfpcr'⟩ :=
      heval s hrun hpc hrb hfpcr
    refine (stateInterpMon_ownFrag_bupd_update_anyMon
      (mon' := arm64ExclMonNext Program.pureMem s (execInstPure inst s) mon)
      (fun bf hrel =>
        machineRelProp_update_regs hrb' hmem' htpidr' ⟨hbrks', hbrk'⟩ hphys' hfs' htrace' hsa' hsas' hexcl' hrel hsm' hsp'
          (execInstPure_icache_rank_mono inst s)
          (congrArg AsmCore.LinuxOsState.isStackByte (execInstPure_os_eq inst s)))
      (fun h => execInstPure_userVaMapped _ h)
      (execInstPure_sigStateInv _ hst')
      (fun h => hfpcr'.trans h)
      (hmov := fun h => execInstPure_pendingMovprfx_none inst h hnm)
      (hzva := execInstPure_zvaGranule inst s)
      (hcl := execInstPure_cacheLine inst s)
      (hcpu := execInstPure_cpu inst s)).trans ?_
    apply Iris.BIUpdate.mono
    refine Iris.BI.exists_intro_trans nextPc ?_
    refine pure_sep_intro_l ⟨hst', hpc'⟩ ?_
    exact Iris.BI.sep_mono .rfl (pure_sep_intro_l rfl .rfl)

/-- Pure/branching register-only instruction step (`ADD`, `SUB`, `MOV`, `ADR`, `ADRP`, `CMP`,
    `B`, `B.cond`, `CBZ`, `CBNZ`, `TBZ`, `TBNZ`, `BL`, `BLR`, `BR`, `RET`, SIMD ALU, etc.). -/
theorem step_pure_instr {onExit : ProcessOutcome → Prop} {pc nextPc : BitVec 64}
    {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      let s' := execInstPure inst s
      s'.status = .Running ∧
      s'.pc = nextPc ∧
      MachineRegs.ofState s' = rb' ∧
      s'.mem = s.mem ∧
      s'.tpidrEl0 = s.tpidrEl0 ∧
      s'.brkStart = s.brkStart ∧
      s'.brk = s.brk ∧
      s'.physMemAvail = s.physMemAvail ∧
      s'.fs = s.fs ∧
      s'.trace = s.trace ∧
      s'.sigActions = s.sigActions ∧
      s'.sigAltStack = s.sigAltStack ∧
      s'.sigMask = s.sigMask ∧
      s'.sigPending = s.sigPending ∧
      s'.exclFails = s.exclFails)
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h)
    (h_not_stx : (∀ sz rel rs rn rt, inst ≠ .stxr sz rel rs rn rt) ∧
      (∀ sz rel rs rn rt rt2, inst ≠ .stxp sz rel rs rn rt rt2) := by
      exact ⟨(fun _ _ _ _ _ h => by cases h), (fun _ _ _ _ _ _ h => by cases h)⟩)
    (h_not_msr_fpcr : ∀ rt, inst ≠ .sysReg false 0x5a20#15 rt := by intro rt h; cases h)
    (hdet : inst.isDetPure = true := by rfl)
    (hnm : inst.isMovprfx = false := by rfl) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗
      ownFrag (fragRegs rb) ∗
      (ownFrag (fragRegs rb') -∗ ExecAtRaw onExit nextPc)) ⊢
      ExecAtRaw onExit pc :=
  step_pure_instr_inv halign hdec (fun s hrun hpc hrb _ => by
    obtain ⟨hst', hpc', hrb', hmem', htpidr', hbrks', hbrk', hphys', hfs', htrace', hsa', hsas', hsm', hsp', hexcl'⟩ :=
      heval s hrun hpc hrb
    exact ⟨hst', hpc', hrb', hmem', htpidr', hbrks', hbrk', hphys', hfs', htrace', hsa', hsas', hsm', hsp', hexcl',
      execInstPure_fpcr_eq inst h_not_msr_fpcr⟩) h_not_svc h_not_stx hdet hnm

/-- Memory load instruction step with `UserVaMapped s.mem` and `s'.fpcr = s.fpcr` (`LDR`, `LDRB`,
    `LDRH`, `LDRSW`, `LDRSB`, `LDRSH`, `LDP`, `LDAR`, `LDXR`, SIMD `LDR`, `LD1`, etc.) over
    `fragPtsTo ea dq bs` for ANY `dq : Iris.DFrac` (including `.discard`). -/
theorem step_mem_read_va {onExit : ProcessOutcome → Prop} {pc nextPc ea : BitVec 64}
    {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {dq : Iris.DFrac} {bs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      UserVaMapped s.mem →
      s.mem.canRead ea bs.length = true →
      s.mem.readBytes ea bs.length = bs →
      (∀ (i : Nat) (hi : i < bs.length), s.mem.read8 (ea + BitVec.ofNat 64 i) = bs[i]'hi) →
      let s' := execInstPure inst s
      s'.status = .Running ∧
      s'.pc = nextPc ∧
      MachineRegs.ofState s' = rb' ∧
      s'.mem = s.mem ∧
      s'.tpidrEl0 = s.tpidrEl0 ∧
      s'.brkStart = s.brkStart ∧
      s'.brk = s.brk ∧
      s'.physMemAvail = s.physMemAvail ∧
      s'.fs = s.fs ∧
      s'.trace = s.trace ∧
      s'.sigActions = s.sigActions ∧
      s'.sigAltStack = s.sigAltStack ∧
      s'.sigMask = s.sigMask ∧
      s'.sigPending = s.sigPending ∧
      s'.exclFails = s.exclFails ∧
      s'.fpcr = s.fpcr)
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h)
    (h_not_stx : (∀ sz rel rs rn rt, inst ≠ .stxr sz rel rs rn rt) ∧
      (∀ sz rel rs rn rt rt2, inst ≠ .stxp sz rel rs rn rt rt2) := by
      exact ⟨(fun _ _ _ _ _ h => by cases h), (fun _ _ _ _ _ _ h => by cases h)⟩)
    (hdet : inst.isDetPure = true := by rfl)
    (hnm : inst.isMovprfx = false := by rfl) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗
      (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo ea dq bs)) ∗
      ((ownFrag (fragRegs rb') ∗ ownFrag (fragPtsTo ea dq bs)) -∗ ExecAtRaw onExit nextPc)) ⊢
      ExecAtRaw onExit pc := by
  have h := step_exec_raw (onExit := onExit) (pc := pc) (word := word) (inst := inst)
    (P := iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo ea dq bs)))
    (Q := fun pc' => iprop(⌜pc' = nextPc⌝ ∗ (ownFrag (fragRegs rb') ∗ ownFrag (fragPtsTo ea dq bs))))
    halign hdec ?_ h_not_svc h_not_stx hdet
  · exact (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl cont_eq_elim)).trans h
  · intro mon s hrun hpc _
    have hdrop :
        iprop(StateInterpMon mon s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗
          (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo ea dq bs))) ⊢
        iprop(StateInterpMon mon s ∗ ownFrag (fragRegs rb • fragPtsTo ea dq bs)) := by
      rw [ownFrag_op]
      exact Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right
    refine hdrop.trans ?_
    have hrel_pre :
        iprop(StateInterpMon mon s ∗ ownFrag (fragRegs rb • fragPtsTo ea dq bs)) ⊢
        iprop(⌜UserVaMapped s.mem ∧ SigStateInv s ∧ MachineRelProp s (fragRegs rb • fragPtsTo ea dq bs)⌝ ∗
          (StateInterpMon mon s ∗ ownFrag (fragRegs rb • fragPtsTo ea dq bs))) :=
      assert_pure_l (stateInterpMon_ownFrag_rel_va_sig mon s _)
    refine hrel_pre.trans ?_
    refine pure_sep_elim_l fun ⟨hva, _, hrel0⟩ => ?_
    have hrb : MachineRegs.ofState s = rb := (exclOptRel_op_some_frame_none hrel0.1).2
    have hrel_pts : MachineRelProp s (fragPtsTo ea dq bs • fragRegs rb) := by
      rw [Iris.ORA.comm]; exact hrel0
    obtain ⟨_, hcan, hrbytes, hr8⟩ := canRead_and_readBytes_of_fragPtsTo hrel_pts
    obtain ⟨hst', hpc', hrb', hmem', htpidr', hbrks', hbrk', hphys', hfs', htrace', hsa', hsas', hsm', hsp', hexcl', hfpcr'⟩ :=
      heval s hrun hpc hrb hva hcan hrbytes hr8
    refine (stateInterpMon_ownFrag_bupd_update_anyMon
      (mon' := arm64ExclMonNext Program.pureMem s (execInstPure inst s) mon)
      (b := fragRegs rb • fragPtsTo ea dq bs)
      (b' := fragRegs rb' • fragPtsTo ea dq bs) (fun bf hrel => by
        rw [← Iris.ORA.assoc] at hrel ⊢
        exact machineRelProp_update_regs hrb' hmem' htpidr' ⟨hbrks', hbrk'⟩ hphys' hfs' htrace' hsa' hsas' hexcl' hrel hsm' hsp'
          (execInstPure_icache_rank_mono inst s)
          (congrArg AsmCore.LinuxOsState.isStackByte (execInstPure_os_eq inst s)))
      (fun h => execInstPure_userVaMapped _ h)
      (execInstPure_sigStateInv _ hst')
      (fun h => hfpcr'.trans h)
      (hmov := fun h => execInstPure_pendingMovprfx_none inst h hnm)
      (hzva := execInstPure_zvaGranule inst s)
      (hcl := execInstPure_cacheLine inst s)
      (hcpu := execInstPure_cpu inst s)).trans ?_
    rw [ownFrag_op]
    apply Iris.BIUpdate.mono
    refine Iris.BI.exists_intro_trans nextPc ?_
    refine pure_sep_intro_l ⟨hst', hpc'⟩ ?_
    exact Iris.BI.sep_mono .rfl (pure_sep_intro_l rfl .rfl)

/-- Memory load instruction step (`LDR`, `LDRB`, `LDRH`, `LDRSW`, `LDRSB`, `LDRSH`, `LDP`,
    `LDAR`, `LDXR`, SIMD `LDR`, `LD1`, etc.) over `fragPtsTo ea dq bs` for ANY `dq : Iris.DFrac`
    (including `.discard`). -/
theorem step_mem_read {onExit : ProcessOutcome → Prop} {pc nextPc ea : BitVec 64}
    {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {dq : Iris.DFrac} {bs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      s.mem.canRead ea bs.length = true →
      s.mem.readBytes ea bs.length = bs →
      (∀ (i : Nat) (hi : i < bs.length), s.mem.read8 (ea + BitVec.ofNat 64 i) = bs[i]'hi) →
      let s' := execInstPure inst s
      s'.status = .Running ∧
      s'.pc = nextPc ∧
      MachineRegs.ofState s' = rb' ∧
      s'.mem = s.mem ∧
      s'.tpidrEl0 = s.tpidrEl0 ∧
      s'.brkStart = s.brkStart ∧
      s'.brk = s.brk ∧
      s'.physMemAvail = s.physMemAvail ∧
      s'.fs = s.fs ∧
      s'.trace = s.trace ∧
      s'.sigActions = s.sigActions ∧
      s'.sigAltStack = s.sigAltStack ∧
      s'.sigMask = s.sigMask ∧
      s'.sigPending = s.sigPending ∧
      s'.exclFails = s.exclFails)
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h)
    (h_not_stx : (∀ sz rel rs rn rt, inst ≠ .stxr sz rel rs rn rt) ∧
      (∀ sz rel rs rn rt rt2, inst ≠ .stxp sz rel rs rn rt rt2) := by
      exact ⟨(fun _ _ _ _ _ h => by cases h), (fun _ _ _ _ _ _ h => by cases h)⟩)
    (h_not_msr_fpcr : ∀ rt, inst ≠ .sysReg false 0x5a20#15 rt := by intro rt h; cases h)
    (hdet : inst.isDetPure = true := by rfl)
    (hnm : inst.isMovprfx = false := by rfl) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗
      (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo ea dq bs)) ∗
      ((ownFrag (fragRegs rb') ∗ ownFrag (fragPtsTo ea dq bs)) -∗ ExecAtRaw onExit nextPc)) ⊢
      ExecAtRaw onExit pc :=
  step_mem_read_va halign hdec (fun s hrun hpc hrb _ hcan hrbytes hr8 => by
    obtain ⟨hst', hpc', hrb', hmem', htpidr', hbrks', hbrk', hphys', hfs', htrace', hsa', hsas', hsm', hsp', hexcl'⟩ :=
      heval s hrun hpc hrb hcan hrbytes hr8
    exact ⟨hst', hpc', hrb', hmem', htpidr', hbrks', hbrk', hphys', hfs', htrace', hsa', hsas', hsm', hsp', hexcl',
      execInstPure_fpcr_eq inst h_not_msr_fpcr⟩) h_not_svc h_not_stx hdet hnm

/-- Memory store instruction step onto uninitialized writable bytes `fragPtsToUninit ea newBs.length`
    with `UserVaMapped s.mem` and `s'.fpcr = s.fpcr`, initializing them to `fragPtsTo ea (.own 1) newBs`. -/
theorem step_mem_write_uninit_va {onExit : ProcessOutcome → Prop} {pc nextPc ea : BitVec 64}
    {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {newBs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      UserVaMapped s.mem →
      s.mem.canWrite ea newBs.length = true →
      let s' := execInstPure inst s
      s'.status = .Running ∧
      s'.pc = nextPc ∧
      MachineRegs.ofState s' = rb' ∧
      s'.mem = s.mem.writeBytes ea newBs ∧
      s'.tpidrEl0 = s.tpidrEl0 ∧
      s'.brkStart = s.brkStart ∧
      s'.brk = s.brk ∧
      s'.physMemAvail = s.physMemAvail ∧
      s'.fs = s.fs ∧
      s'.trace = s.trace ∧
      s'.sigActions = s.sigActions ∧
      s'.sigAltStack = s.sigAltStack ∧
      s'.sigMask = s.sigMask ∧
      s'.sigPending = s.sigPending ∧
      s'.exclFails = s.exclFails ∧
      s'.fpcr = s.fpcr)
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h)
    (h_not_stx : (∀ sz rel rs rn rt, inst ≠ .stxr sz rel rs rn rt) ∧
      (∀ sz rel rs rn rt rt2, inst ≠ .stxp sz rel rs rn rt rt2) := by
      exact ⟨(fun _ _ _ _ _ h => by cases h), (fun _ _ _ _ _ _ h => by cases h)⟩)
    (hdet : inst.isDetPure = true := by rfl)
    (hnm : inst.isMovprfx = false := by rfl) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗
      (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsToUninit ea newBs.length)) ∗
      ((ownFrag (fragRegs rb') ∗ ownFrag (fragPtsTo ea (.own 1) newBs)) -∗ ExecAtRaw onExit nextPc)) ⊢
      ExecAtRaw onExit pc := by
  have h := step_exec_raw (onExit := onExit) (pc := pc) (word := word) (inst := inst)
    (P := iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragPtsToUninit ea newBs.length)))
    (Q := fun pc' => iprop(⌜pc' = nextPc⌝ ∗ (ownFrag (fragRegs rb') ∗ ownFrag (fragPtsTo ea (.own 1) newBs))))
    halign hdec ?_ h_not_svc h_not_stx hdet
  · exact (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl cont_eq_elim)).trans h
  · intro mon s hrun hpc _
    have hdrop :
        iprop(StateInterpMon mon s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗
          (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsToUninit ea newBs.length))) ⊢
        iprop(StateInterpMon mon s ∗ ownFrag (fragRegs rb • fragPtsToUninit ea newBs.length)) := by
      rw [ownFrag_op]
      exact Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right
    refine hdrop.trans ?_
    have hrel_pre :
        iprop(StateInterpMon mon s ∗ ownFrag (fragRegs rb • fragPtsToUninit ea newBs.length)) ⊢
        iprop(⌜UserVaMapped s.mem ∧ SigStateInv s ∧ MachineRelProp s (fragRegs rb • fragPtsToUninit ea newBs.length)⌝ ∗
          (StateInterpMon mon s ∗ ownFrag (fragRegs rb • fragPtsToUninit ea newBs.length))) :=
      assert_pure_l (stateInterpMon_ownFrag_rel_va_sig mon s _)
    refine hrel_pre.trans ?_
    refine pure_sep_elim_l fun ⟨hva, _, hrel0⟩ => ?_
    have hrb : MachineRegs.ofState s = rb := (exclOptRel_op_some_frame_none hrel0.1).2
    have hrel_uninit : MachineRelProp s (fragPtsToUninit ea newBs.length • fragRegs rb) := by
      rw [Iris.ORA.comm]; exact hrel0
    obtain ⟨_, hcw⟩ := canWrite_of_fragPtsToUninit hrel_uninit
    obtain ⟨hst', hpc', hrb', hmem', htpidr', hbrks', hbrk', hphys', hfs', htrace', hsa', hsas', hsm', hsp', hexcl', hfpcr'⟩ :=
      heval s hrun hpc hrb hva hcw
    refine (stateInterpMon_ownFrag_bupd_update_anyMon
      (mon' := arm64ExclMonNext Program.pureMem s (execInstPure inst s) mon)
      (b := fragRegs rb • fragPtsToUninit ea newBs.length)
      (b' := fragRegs rb' • fragPtsTo ea (.own 1) newBs) (fun bf hrel => by
        have hrel_comm : MachineRelProp s (fragPtsToUninit ea newBs.length • (fragRegs rb • bf)) := by
          have heq : (fragRegs rb • fragPtsToUninit ea newBs.length) • bf =
              fragPtsToUninit ea newBs.length • (fragRegs rb • bf) := by
            rw [Iris.ORA.comm (x := fragRegs rb) (y := fragPtsToUninit ea newBs.length),
                ← Iris.ORA.assoc]
          rw [← heq]
          exact hrel
        have hstep1 := machineRelProp_setMem_writeBytes_uninit hrel_comm
        have hstep1' : MachineRelProp (s.setMem (s.mem.writeBytes ea newBs))
            (fragRegs rb • (fragPtsTo ea (.own 1) newBs • bf)) := by
          have heq : fragPtsTo ea (.own 1) newBs • (fragRegs rb • bf) =
              fragRegs rb • (fragPtsTo ea (.own 1) newBs • bf) := by
            rw [Iris.ORA.assoc,
                Iris.ORA.comm (x := fragPtsTo ea (.own 1) newBs) (y := fragRegs rb),
                ← Iris.ORA.assoc]
          rw [← heq]
          exact hstep1
        have hstep2 := machineRelProp_update_regs (s := s.setMem (s.mem.writeBytes ea newBs))
          (s' := execInstPure inst s) (rb := rb) (rb' := rb')
          hrb' hmem' htpidr' ⟨hbrks', hbrk'⟩ hphys' hfs' htrace' hsa' hsas' hexcl' hstep1' hsm' hsp'
          (execInstPure_icache_rank_mono inst s)
          (congrArg AsmCore.LinuxOsState.isStackByte (execInstPure_os_eq inst s))
        rw [← Iris.ORA.assoc]
        exact hstep2)
      (fun h => execInstPure_userVaMapped _ h)
      (execInstPure_sigStateInv _ hst')
      (fun h => hfpcr'.trans h)
      (hmov := fun h => execInstPure_pendingMovprfx_none inst h hnm)
      (hzva := execInstPure_zvaGranule inst s)
      (hcl := execInstPure_cacheLine inst s)
      (hcpu := execInstPure_cpu inst s)).trans ?_
    rw [ownFrag_op]
    apply Iris.BIUpdate.mono
    refine Iris.BI.exists_intro_trans nextPc ?_
    refine pure_sep_intro_l ⟨hst', hpc'⟩ ?_
    exact Iris.BI.sep_mono .rfl (pure_sep_intro_l rfl .rfl)

/-- Memory store instruction step onto uninitialized writable bytes `fragPtsToUninit ea newBs.length`,
    initializing them to `fragPtsTo ea (.own 1) newBs`. -/
theorem step_mem_write_uninit {onExit : ProcessOutcome → Prop} {pc nextPc ea : BitVec 64}
    {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {newBs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      s.mem.canWrite ea newBs.length = true →
      let s' := execInstPure inst s
      s'.status = .Running ∧
      s'.pc = nextPc ∧
      MachineRegs.ofState s' = rb' ∧
      s'.mem = s.mem.writeBytes ea newBs ∧
      s'.tpidrEl0 = s.tpidrEl0 ∧
      s'.brkStart = s.brkStart ∧
      s'.brk = s.brk ∧
      s'.physMemAvail = s.physMemAvail ∧
      s'.fs = s.fs ∧
      s'.trace = s.trace ∧
      s'.sigActions = s.sigActions ∧
      s'.sigAltStack = s.sigAltStack ∧
      s'.sigMask = s.sigMask ∧
      s'.sigPending = s.sigPending ∧
      s'.exclFails = s.exclFails)
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h)
    (h_not_stx : (∀ sz rel rs rn rt, inst ≠ .stxr sz rel rs rn rt) ∧
      (∀ sz rel rs rn rt rt2, inst ≠ .stxp sz rel rs rn rt rt2) := by
      exact ⟨(fun _ _ _ _ _ h => by cases h), (fun _ _ _ _ _ _ h => by cases h)⟩)
    (h_not_msr_fpcr : ∀ rt, inst ≠ .sysReg false 0x5a20#15 rt := by intro rt h; cases h)
    (hdet : inst.isDetPure = true := by rfl)
    (hnm : inst.isMovprfx = false := by rfl) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗
      (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsToUninit ea newBs.length)) ∗
      ((ownFrag (fragRegs rb') ∗ ownFrag (fragPtsTo ea (.own 1) newBs)) -∗ ExecAtRaw onExit nextPc)) ⊢
      ExecAtRaw onExit pc :=
  step_mem_write_uninit_va halign hdec (fun s hrun hpc hrb _ hcw => by
    obtain ⟨hst', hpc', hrb', hmem', htpidr', hbrks', hbrk', hphys', hfs', htrace', hsa', hsas', hsm', hsp', hexcl'⟩ :=
      heval s hrun hpc hrb hcw
    exact ⟨hst', hpc', hrb', hmem', htpidr', hbrks', hbrk', hphys', hfs', htrace', hsa', hsas', hsm', hsp', hexcl',
      execInstPure_fpcr_eq inst h_not_msr_fpcr⟩) h_not_svc h_not_stx hdet hnm

/-- Memory store instruction step overwriting initialized writable bytes `fragPtsTo ea (.own 1) oldBs`
    (`oldBs.length = newBs.length`) with `UserVaMapped s.mem` and `s'.fpcr = s.fpcr`. -/
theorem step_mem_write_ptsTo_va {onExit : ProcessOutcome → Prop} {pc nextPc ea : BitVec 64}
    {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {oldBs newBs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hlen : oldBs.length = newBs.length)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      UserVaMapped s.mem →
      s.mem.canWrite ea newBs.length = true →
      let s' := execInstPure inst s
      s'.status = .Running ∧
      s'.pc = nextPc ∧
      MachineRegs.ofState s' = rb' ∧
      s'.mem = s.mem.writeBytes ea newBs ∧
      s'.tpidrEl0 = s.tpidrEl0 ∧
      s'.brkStart = s.brkStart ∧
      s'.brk = s.brk ∧
      s'.physMemAvail = s.physMemAvail ∧
      s'.fs = s.fs ∧
      s'.trace = s.trace ∧
      s'.sigActions = s.sigActions ∧
      s'.sigAltStack = s.sigAltStack ∧
      s'.sigMask = s.sigMask ∧
      s'.sigPending = s.sigPending ∧
      s'.exclFails = s.exclFails ∧
      s'.fpcr = s.fpcr)
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h)
    (h_not_stx : (∀ sz rel rs rn rt, inst ≠ .stxr sz rel rs rn rt) ∧
      (∀ sz rel rs rn rt rt2, inst ≠ .stxp sz rel rs rn rt rt2) := by
      exact ⟨(fun _ _ _ _ _ h => by cases h), (fun _ _ _ _ _ _ h => by cases h)⟩)
    (hdet : inst.isDetPure = true := by rfl)
    (hnm : inst.isMovprfx = false := by rfl) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗
      (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo ea (.own 1) oldBs)) ∗
      ((ownFrag (fragRegs rb') ∗ ownFrag (fragPtsTo ea (.own 1) newBs)) -∗ ExecAtRaw onExit nextPc)) ⊢
      ExecAtRaw onExit pc := by
  have huninit :
      ownFrag (fragPtsTo ea (.own 1) oldBs) ⊢ |==> ownFrag (fragPtsToUninit ea newBs.length) := by
    rw [← hlen]
    exact ownFrag_fragPtsTo_uninit_of_full ea oldBs
  have h1 :
      iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗
        (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo ea (.own 1) oldBs)) ∗
        ((ownFrag (fragRegs rb') ∗ ownFrag (fragPtsTo ea (.own 1) newBs)) -∗ ExecAtRaw onExit nextPc)) ⊢
      iprop(|==> (ownFrag (fragCodeAt pc (leBytes32 word)) ∗
        (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsToUninit ea newBs.length)) ∗
        ((ownFrag (fragRegs rb') ∗ ownFrag (fragPtsTo ea (.own 1) newBs)) -∗ ExecAtRaw onExit nextPc))) := by
    have hinner :
        iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo ea (.own 1) oldBs)) ⊢
        iprop(|==> (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsToUninit ea newBs.length))) :=
      (Iris.BI.sep_mono .rfl huninit).trans
        (Iris.BI.sep_symm.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_symm)))
    have hmid :
        iprop((ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo ea (.own 1) oldBs)) ∗
          ((ownFrag (fragRegs rb') ∗ ownFrag (fragPtsTo ea (.own 1) newBs)) -∗ ExecAtRaw onExit nextPc)) ⊢
        iprop(|==> ((ownFrag (fragRegs rb) ∗ ownFrag (fragPtsToUninit ea newBs.length)) ∗
          ((ownFrag (fragRegs rb') ∗ ownFrag (fragPtsTo ea (.own 1) newBs)) -∗ ExecAtRaw onExit nextPc))) :=
      (Iris.BI.sep_mono hinner .rfl).trans Iris.BIUpdate.frame_right
    exact (Iris.BI.sep_mono .rfl hmid).trans
      (Iris.BI.sep_symm.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_symm)))
  exact h1.trans ((Iris.BIUpdate.mono (step_mem_write_uninit_va halign hdec heval h_not_svc h_not_stx hdet hnm)).trans bupd_execAtRaw)

/-- Memory store instruction step overwriting initialized writable bytes
    `fragPtsTo ea (.own 1) oldBs` (`oldBs.length = newBs.length`). -/
theorem step_mem_write_ptsTo {onExit : ProcessOutcome → Prop} {pc nextPc ea : BitVec 64}
    {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {oldBs newBs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hlen : oldBs.length = newBs.length)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      s.mem.canWrite ea newBs.length = true →
      let s' := execInstPure inst s
      s'.status = .Running ∧
      s'.pc = nextPc ∧
      MachineRegs.ofState s' = rb' ∧
      s'.mem = s.mem.writeBytes ea newBs ∧
      s'.tpidrEl0 = s.tpidrEl0 ∧
      s'.brkStart = s.brkStart ∧
      s'.brk = s.brk ∧
      s'.physMemAvail = s.physMemAvail ∧
      s'.fs = s.fs ∧
      s'.trace = s.trace ∧
      s'.sigActions = s.sigActions ∧
      s'.sigAltStack = s.sigAltStack ∧
      s'.sigMask = s.sigMask ∧
      s'.sigPending = s.sigPending ∧
      s'.exclFails = s.exclFails)
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h)
    (h_not_stx : (∀ sz rel rs rn rt, inst ≠ .stxr sz rel rs rn rt) ∧
      (∀ sz rel rs rn rt rt2, inst ≠ .stxp sz rel rs rn rt rt2) := by
      exact ⟨(fun _ _ _ _ _ h => by cases h), (fun _ _ _ _ _ _ h => by cases h)⟩)
    (h_not_msr_fpcr : ∀ rt, inst ≠ .sysReg false 0x5a20#15 rt := by intro rt h; cases h)
    (hdet : inst.isDetPure = true := by rfl)
    (hnm : inst.isMovprfx = false := by rfl) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗
      (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo ea (.own 1) oldBs)) ∗
      ((ownFrag (fragRegs rb') ∗ ownFrag (fragPtsTo ea (.own 1) newBs)) -∗ ExecAtRaw onExit nextPc)) ⊢
      ExecAtRaw onExit pc :=
  step_mem_write_ptsTo_va halign hdec hlen (fun s hrun hpc hrb _ hcw => by
    obtain ⟨hst', hpc', hrb', hmem', htpidr', hbrks', hbrk', hphys', hfs', htrace', hsa', hsas', hsm', hsp', hexcl'⟩ :=
      heval s hrun hpc hrb hcw
    exact ⟨hst', hpc', hrb', hmem', htpidr', hbrks', hbrk', hphys', hfs', htrace', hsa', hsas', hsm', hsp', hexcl',
      execInstPure_fpcr_eq inst h_not_msr_fpcr⟩) h_not_svc h_not_stx hdet hnm

/-- `MRS Xt, TPIDR_EL0` (`Instr.sysReg true 0x5e82#15 rt`) step for ANY `dq : Iris.DFrac`
    (including `.discard`). -/
theorem step_mrs_tpidr {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {word : BitVec 32}
    {rt : Reg} {rb : MachineRegs} {dq : Iris.DFrac} {tp : BitVec 64}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.sysReg true 0x5e82#15 rt)) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗
      (ownFrag (fragRegs rb) ∗ ownFrag (fragTpidr dq tp)) ∗
      ((ownFrag (fragRegs (rb.writeReg64 rt tp)) ∗ ownFrag (fragTpidr dq tp)) -∗
        ExecAtRaw onExit (pc + 4#64))) ⊢
      ExecAtRaw onExit pc := by
  have h := step_exec_raw (onExit := onExit) (pc := pc) (word := word)
    (inst := .sysReg true 0x5e82#15 rt)
    (P := iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragTpidr dq tp)))
    (Q := fun pc' => iprop(⌜pc' = pc + 4#64⌝ ∗
      (ownFrag (fragRegs (rb.writeReg64 rt tp)) ∗ ownFrag (fragTpidr dq tp))))
    halign hdec ?_
  · exact (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl cont_eq_elim)).trans h
  · intro mon s hrun hpc _
    have hdrop :
        iprop(StateInterpMon mon s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗
          (ownFrag (fragRegs rb) ∗ ownFrag (fragTpidr dq tp))) ⊢
        iprop(StateInterpMon mon s ∗ ownFrag (fragRegs rb • fragTpidr dq tp)) := by
      rw [ownFrag_op]
      exact Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right
    refine hdrop.trans ?_
    have hrel_pre :
        iprop(StateInterpMon mon s ∗ ownFrag (fragRegs rb • fragTpidr dq tp)) ⊢
        iprop(⌜MachineRelProp s (fragRegs rb • fragTpidr dq tp)⌝ ∗
          (StateInterpMon mon s ∗ ownFrag (fragRegs rb • fragTpidr dq tp))) :=
      assert_pure_l (stateInterpMon_ownFrag_rel mon s _)
    refine hrel_pre.trans ?_
    refine pure_sep_elim_l fun hrel0 => ?_
    have hrb : MachineRegs.ofState s = rb := (exclOptRel_op_some_frame_none hrel0.1).2
    have htp : s.tpidrEl0 = tp := by
      have hr2 : MachineRelProp s (fragTpidr dq tp) :=
        machineRelProp_mono hrel0 ⟨_, Iris.ORA.comm⟩
      have heq : (⟨tp⟩ : DiscreteVal (BitVec 64)) = ⟨s.tpidrEl0⟩ :=
        Iris.toAgree.inj (Iris.OFE.Dist.of_eq (n := 0) hr2.2.1.2)
      cases heq; rfl
    have heval_eq : execInstPure (.sysReg true 0x5e82#15 rt) s =
        (s.writeReg64 rt tp).advancePC := by
      rw [← htp]
      rfl
    refine (stateInterpMon_ownFrag_bupd_update_anyMon
      (mon' := arm64ExclMonNext Program.pureMem s (execInstPure (.sysReg true 0x5e82#15 rt) s) mon)
      (s' := execInstPure (.sysReg true 0x5e82#15 rt) s)
      (b := fragRegs rb • fragTpidr dq tp)
      (b' := fragRegs (rb.writeReg64 rt tp) • fragTpidr dq tp) (fun bf hrel => by
        rw [← Iris.ORA.assoc] at hrel ⊢
        refine machineRelProp_update_regs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hrel
          (by rw [heval_eq]; cases rt <;> rfl) (by rw [heval_eq]; cases rt <;> rfl)
          (fun _ => by rw [heval_eq]; cases rt <;> exact Nat.le_refl _)
        · rw [heval_eq, MachineRegs.ofState_advancePC, MachineRegs.ofState_writeReg64, hrb]
        · rw [heval_eq]; rfl
        · rw [heval_eq]; rfl
        · rw [heval_eq]; exact ⟨rfl, rfl⟩
        · rw [heval_eq]; rfl
        · rw [heval_eq]; rfl
        · rw [heval_eq]; rfl
        · rw [heval_eq]; cases rt <;> rfl
        · rw [heval_eq]; cases rt <;> rfl
        · rw [heval_eq]; cases rt <;> rfl)
      (fun h => execInstPure_userVaMapped _ h)
      (fun h => by rw [heval_eq]; cases rt <;> exact h)
      (fun h => by rw [heval_eq]; cases rt <;> exact h)).trans ?_
    rw [ownFrag_op]
    apply Iris.BIUpdate.mono
    refine Iris.BI.exists_intro_trans (pc + 4#64) ?_
    have hst' : (execInstPure (.sysReg true 0x5e82#15 rt) s).status = s.status := by
      rw [heval_eq]; cases rt <;> rfl
    have hpc' : (execInstPure (.sysReg true 0x5e82#15 rt) s).pc = pc + 4#64 := by
      rw [heval_eq]; cases rt <;> simp [CpuState.advancePC, CpuState.writeReg64, hpc]
    refine pure_sep_intro_l ⟨hst'.trans hrun, hpc'⟩ ?_
    exact Iris.BI.sep_mono .rfl (pure_sep_intro_l rfl .rfl)

/-- `MSR TPIDR_EL0, Xt` (`Instr.sysReg false 0x5e82#15 rt`) step over exclusive
    `fragTpidr (.own 1) oldTp`. -/
theorem step_msr_tpidr {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {word : BitVec 32}
    {rt : Reg} {rb : MachineRegs} {oldTp : BitVec 64}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.sysReg false 0x5e82#15 rt)) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗
      (ownFrag (fragRegs rb) ∗ ownFrag (fragTpidr (.own 1) oldTp)) ∗
      ((ownFrag (fragRegs rb) ∗ ownFrag (fragTpidr (.own 1) (rb.readReg64 rt))) -∗
        ExecAtRaw onExit (pc + 4#64))) ⊢
      ExecAtRaw onExit pc := by
  have h := step_exec_raw (onExit := onExit) (pc := pc) (word := word)
    (inst := .sysReg false 0x5e82#15 rt)
    (P := iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragTpidr (.own 1) oldTp)))
    (Q := fun pc' => iprop(⌜pc' = pc + 4#64⌝ ∗
      (ownFrag (fragRegs rb) ∗ ownFrag (fragTpidr (.own 1) (rb.readReg64 rt)))))
    halign hdec ?_
  · exact (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl cont_eq_elim)).trans h
  · intro mon s hrun hpc _
    have hdrop :
        iprop(StateInterpMon mon s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗
          (ownFrag (fragRegs rb) ∗ ownFrag (fragTpidr (.own 1) oldTp))) ⊢
        iprop(StateInterpMon mon s ∗ ownFrag (fragRegs rb • fragTpidr (.own 1) oldTp)) := by
      rw [ownFrag_op]
      exact Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right
    refine hdrop.trans ?_
    have hrel_pre :
        iprop(StateInterpMon mon s ∗ ownFrag (fragRegs rb • fragTpidr (.own 1) oldTp)) ⊢
        iprop(⌜MachineRelProp s (fragRegs rb • fragTpidr (.own 1) oldTp)⌝ ∗
          (StateInterpMon mon s ∗ ownFrag (fragRegs rb • fragTpidr (.own 1) oldTp))) :=
      assert_pure_l (stateInterpMon_ownFrag_rel mon s _)
    refine hrel_pre.trans ?_
    refine pure_sep_elim_l fun hrel0 => ?_
    have hrb : MachineRegs.ofState s = rb := (exclOptRel_op_some_frame_none hrel0.1).2
    have hval : s.readReg64 rt = rb.readReg64 rt := by
      rw [← hrb, MachineRegs.readReg64_ofState]
    have heval_eq : execInstPure (.sysReg false 0x5e82#15 rt) s =
        ({ s with tpidrEl0 := rb.readReg64 rt }).advancePC := by
      rw [← hval]; rfl
    refine (stateInterpMon_ownFrag_bupd_update_anyMon
      (mon' := arm64ExclMonNext Program.pureMem s (execInstPure (.sysReg false 0x5e82#15 rt) s) mon)
      (s' := execInstPure (.sysReg false 0x5e82#15 rt) s)
      (b := fragRegs rb • fragTpidr (.own 1) oldTp)
      (b' := fragRegs rb • fragTpidr (.own 1) (rb.readReg64 rt)) (fun bf hrel => by
        rcases hrel with ⟨hr_regs, hr_tpidr, hr_data, hr_code, hr_anon, hr_brk, hr_phys,
                          hr_fds, hr_fdc, hr_stdin, hr_stdout, hr_stderr, hr_fs,
                          hr_vas, hr_sa, hr_sas, hr_excl, hr_sm, hr_sp⟩
        obtain ⟨hbf_regs, _⟩ := exclOptRel_op_some_frame_none
          (show ExclOptRel (fun r => MachineRegs.ofState s = r) ((fragRegs rb).regs • bf.regs) from hr_regs)
        obtain ⟨hbf_tp, _⟩ := dfracAgreeOptRel_op_own_one_frame_none
          (show DfracAgreeOptRel s.tpidrEl0 ((fragTpidr (.own 1) oldTp).tpidr • bf.tpidr) from hr_tpidr)
        rw [heval_eq]
        refine ⟨?_, ?_, hr_data, hr_code, hr_anon, hr_brk, hr_phys,
                hr_fds, hr_fdc, hr_stdin, hr_stdout, hr_stderr, hr_fs,
                hr_vas, hr_sa, hr_sas, hr_excl, hr_sm, hr_sp⟩
        · show ExclOptRel _ ((fragRegs rb).regs • bf.regs)
          rw [hbf_regs]
          show MachineRegs.ofState ({ s with tpidrEl0 := rb.readReg64 rt }.advancePC) = rb
          exact hrb
        · show DfracAgreeOptRel (rb.readReg64 rt)
            ((fragTpidr (.own 1) (rb.readReg64 rt)).tpidr • bf.tpidr)
          rw [hbf_tp]
          exact ⟨Iris.DFrac.valid_own_one, rfl⟩)
      (fun h => execInstPure_userVaMapped _ h)
      (fun h => by rw [heval_eq]; exact h)
      (fun h => by rw [heval_eq]; exact h)).trans ?_
    rw [ownFrag_op]
    apply Iris.BIUpdate.mono
    refine Iris.BI.exists_intro_trans (pc + 4#64) ?_
    have hst' : (execInstPure (.sysReg false 0x5e82#15 rt) s).status = .Running := by
      rw [heval_eq]; exact hrun
    have hpc' : (execInstPure (.sysReg false 0x5e82#15 rt) s).pc = pc + 4#64 := by
      rw [heval_eq, CpuState.advancePC, hpc]
    refine pure_sep_intro_l ⟨hst', hpc'⟩ ?_
    exact Iris.BI.sep_mono .rfl (pure_sep_intro_l rfl .rfl)

/-! ### `fragRegsRaw`, `fragRegsExcl`, `LDXR`, & `CLREX` Exclusive-Monitor Step Rules -/

private theorem frame_excl_helper {A B C D E F : Iris.UPred WorldUR}
    (h : iprop(A ∗ B ∗ (C -∗ D)) ⊢ E) :
    iprop(A ∗ (B ∗ F) ∗ ((C ∗ F) -∗ D)) ⊢ E := by
  refine (Iris.BI.sep_mono .rfl ?_).trans h
  refine Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl ?_)
  apply Iris.BI.wand_intro
  have hre : iprop((F ∗ ((C ∗ F) -∗ D)) ∗ C) ⊢ iprop((C ∗ F) ∗ ((C ∗ F) -∗ D)) :=
    (Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans
      (Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_symm.trans (Iris.BI.sep_mono Iris.BI.sep_symm .rfl)))
  exact hre.trans (Iris.BI.sep_symm.trans (Iris.BI.wand_elim .rfl))

private theorem frame_excl_pair_helper {A B C M M' D E F : Iris.UPred WorldUR}
    (h : iprop(A ∗ (B ∗ M) ∗ ((C ∗ M') -∗ D)) ⊢ E) :
    iprop(A ∗ ((B ∗ F) ∗ M) ∗ (((C ∗ F) ∗ M') -∗ D)) ⊢ E := by
  refine (Iris.BI.sep_mono .rfl ?_).trans h
  have h1 : iprop((B ∗ F) ∗ M) ⊢ iprop((B ∗ M) ∗ F) :=
    Iris.BI.sep_assoc.mp.trans ((Iris.BI.sep_mono .rfl Iris.BI.sep_symm).trans Iris.BI.sep_assoc.mpr)
  refine (Iris.BI.sep_mono h1 .rfl).trans (Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl ?_))
  apply Iris.BI.wand_intro
  have h2 : iprop((F ∗ (((C ∗ F) ∗ M') -∗ D)) ∗ (C ∗ M')) ⊢
      iprop(((C ∗ F) ∗ M') ∗ (((C ∗ F) ∗ M') -∗ D)) := by
    have ha : iprop((C ∗ M') ∗ F) ⊢ iprop((C ∗ F) ∗ M') :=
      Iris.BI.sep_assoc.mp.trans ((Iris.BI.sep_mono .rfl Iris.BI.sep_symm).trans Iris.BI.sep_assoc.mpr)
    exact (Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans
      (Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_symm.trans (Iris.BI.sep_mono (Iris.BI.sep_symm.trans ha) .rfl)))
  exact h2.trans (Iris.BI.sep_symm.trans (Iris.BI.wand_elim .rfl))

/-- Pure/branching register-only instruction step over `fragRegsRaw` (framing out `fragExclMon`)
    for any instruction preserving the local exclusive monitor (`InstrPreservesExclMon inst`). -/
theorem step_pure_instr_raw {onExit : ProcessOutcome → Prop} {pc nextPc : BitVec 64}
    {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      let s' := execInstPure inst s
      s'.status = .Running ∧
      s'.pc = nextPc ∧
      MachineRegs.ofState s' = rb' ∧
      s'.mem = s.mem ∧
      s'.tpidrEl0 = s.tpidrEl0 ∧
      s'.brkStart = s.brkStart ∧
      s'.brk = s.brk ∧
      s'.physMemAvail = s.physMemAvail ∧
      s'.fs = s.fs ∧
      s'.trace = s.trace ∧
      s'.sigActions = s.sigActions ∧
      s'.sigAltStack = s.sigAltStack ∧
      s'.sigMask = s.sigMask ∧
      s'.sigPending = s.sigPending ∧
      s'.exclFails = s.exclFails)
    (hpres : InstrPreservesExclMon inst := by
      exact ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ _ h => by cases h),
        (fun _ _ _ _ _ h => by cases h), (fun _ _ _ _ _ _ h => by cases h),
        (fun _ h => by cases h), (fun h => by cases h)⟩)
    (h_not_msr_fpcr : ∀ rt, inst ≠ .sysReg false 0x5a20#15 rt := by intro _ h; cases h)
    (hdet : inst.isDetPure = true := by rfl)
    (hnm : inst.isMovprfx = false := by rfl)
    (hexclMon : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      (execInstPure inst s).exclMon = s.exclMon := by intro _ _ _ _; rfl) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗
      ownFrag (fragRegsRaw rb) ∗
      (ownFrag (fragRegsRaw rb') -∗ ExecAtRaw onExit nextPc)) ⊢
      ExecAtRaw onExit pc := by
  have h := step_exec_raw (onExit := onExit) (pc := pc) (word := word) (inst := inst)
    (P := ownFrag (fragRegsRaw rb))
    (Q := fun pc' => iprop(⌜pc' = nextPc⌝ ∗ ownFrag (fragRegsRaw rb')))
    halign hdec ?_ hpres.2.2.2.2.2 ⟨hpres.2.2.1, hpres.2.2.2.1⟩ hdet
  · exact (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl cont_eq_elim)).trans h
  · intro mon s hrun hpc hfetch
    rw [arm64ExclMonNext_of_preserve hfetch hpres.1 hpres.2.1 hpres.2.2.1 hpres.2.2.2.1
      hpres.2.2.2.2.1 hpres.2.2.2.2.2]
    have hdrop :
        iprop(StateInterpMon mon s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ ownFrag (fragRegsRaw rb)) ⊢
        iprop(StateInterpMon mon s ∗ ownFrag (fragRegsRaw rb)) :=
      Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right
    refine hdrop.trans ?_
    have hrel_pre :
        iprop(StateInterpMon mon s ∗ ownFrag (fragRegsRaw rb)) ⊢
        iprop(⌜MachineRegs.ofState s = rb⌝ ∗ (StateInterpMon mon s ∗ ownFrag (fragRegsRaw rb))) := by
      refine assert_pure_l ?_
      refine (stateInterpMon_ownFrag_rel mon s (fragRegsRaw rb)).trans ?_
      exact Iris.BI.pure_mono fun hr => hr.1
    refine hrel_pre.trans (pure_sep_elim_l fun hrb => ?_)
    obtain ⟨hst', hpc', hrb', hmem', htpidr', hbrks', hbrk', hphys', hfs', htrace', hsa', hsas', hsm', hsp', hexcl'⟩ :=
      heval s hrun hpc hrb
    refine (stateInterpMon_ownFrag_bupd_update (mon := mon)
      (b := fragRegsRaw rb) (b' := fragRegsRaw rb') (fun bf hrel =>
        machineRelProp_update_regsRaw hrb' hmem' htpidr' ⟨hbrks', hbrk'⟩ hphys' hfs' htrace' hsa' hsas' hexcl' hrel hsm' hsp'
          (execInstPure_icache_rank_mono inst s)
          (congrArg AsmCore.LinuxOsState.isStackByte (execInstPure_os_eq inst s)))
      (fun h => execInstPure_userVaMapped _ h)
      (execInstPure_sigStateInv _ hst')
      (fun h => (execInstPure_fpcr_eq (s := s) inst h_not_msr_fpcr).trans h)
      (hmov := fun h => execInstPure_pendingMovprfx_none inst h hnm)
      (hhw := fun bf ⟨haddr, hz, hc, hcb⟩ =>
        ⟨by dsimp only [arm64LinuxCpuView]; rw [hexclMon s hrun hpc hrb]; exact haddr,
         by intro ag hag; dsimp only [arm64LinuxCpuView]; rw [execInstPure_zvaGranule inst s]; exact hz ag hag,
         by intro ag hag; dsimp only [arm64LinuxCpuView]; rw [execInstPure_cacheLine inst s]; exact hc ag hag,
         by intro ag hag; dsimp only [arm64LinuxCpuView]; rw [execInstPure_cpu inst s]; exact hcb ag hag⟩)).trans ?_
    apply Iris.BIUpdate.mono
    refine Iris.BI.exists_intro_trans nextPc ?_
    refine pure_sep_intro_l ⟨hst', hpc'⟩ ?_
    exact Iris.BI.sep_mono .rfl (pure_sep_intro_l rfl .rfl)

/-- Pure/branching register-only instruction step preserving an active exclusive reservation
    (`fragRegsExcl rb → fragRegsExcl rb'`). -/
theorem step_pure_instr_excl {onExit : ProcessOutcome → Prop} {pc nextPc : BitVec 64}
    {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      let s' := execInstPure inst s
      s'.status = .Running ∧
      s'.pc = nextPc ∧
      MachineRegs.ofState s' = rb' ∧
      s'.mem = s.mem ∧
      s'.tpidrEl0 = s.tpidrEl0 ∧
      s'.brkStart = s.brkStart ∧
      s'.brk = s.brk ∧
      s'.physMemAvail = s.physMemAvail ∧
      s'.fs = s.fs ∧
      s'.trace = s.trace ∧
      s'.sigActions = s.sigActions ∧
      s'.sigAltStack = s.sigAltStack ∧
      s'.sigMask = s.sigMask ∧
      s'.sigPending = s.sigPending ∧
      s'.exclFails = s.exclFails)
    (hpres : InstrPreservesExclMon inst := by
      exact ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ _ h => by cases h),
        (fun _ _ _ _ _ h => by cases h), (fun _ _ _ _ _ _ h => by cases h),
        (fun _ h => by cases h), (fun h => by cases h)⟩)
    (h_not_msr_fpcr : ∀ rt, inst ≠ .sysReg false 0x5a20#15 rt := by intro _ h; cases h)
    (hdet : inst.isDetPure = true := by rfl)
    (hnm : inst.isMovprfx = false := by rfl) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗
      ownFrag (fragRegsExcl rb) ∗
      (ownFrag (fragRegsExcl rb') -∗ ExecAtRaw onExit nextPc)) ⊢
      ExecAtRaw onExit pc := by
  have h := step_exec_raw (onExit := onExit) (pc := pc) (word := word) (inst := inst)
    (P := ownFrag (fragRegsExcl rb))
    (Q := fun pc' => iprop(⌜pc' = nextPc⌝ ∗ ownFrag (fragRegsExcl rb')))
    halign hdec ?_ hpres.2.2.2.2.2 ⟨hpres.2.2.1, hpres.2.2.2.1⟩ hdet
  · exact (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl cont_eq_elim)).trans h
  · intro mon s hrun hpc hfetch
    rw [arm64ExclMonNext_of_preserve hfetch hpres.1 hpres.2.1 hpres.2.2.1 hpres.2.2.2.1
      hpres.2.2.2.2.1 hpres.2.2.2.2.2]
    have hdrop :
        iprop(StateInterpMon mon s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ ownFrag (fragRegsExcl rb)) ⊢
        iprop(StateInterpMon mon s ∗ ownFrag (fragRegsExcl rb)) :=
      Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right
    refine hdrop.trans ?_
    refine (assert_pure_l (stateInterpOomMon_ownFrag_rel_va_sig_mon false mon s (fragRegsExcl rb))).trans ?_
    refine pure_sep_elim_l fun ⟨_, _, hrel0, hmon0⟩ => ?_
    have hmon_true : mon = true := hmon0
    subst hmon_true
    have hrb : MachineRegs.ofState s = rb := hrel0.1
    obtain ⟨hst', hpc', hrb', hmem', htpidr', hbrks', hbrk', hphys', hfs', htrace', hsa', hsas', hsm', hsp', hexcl'⟩ :=
      heval s hrun hpc hrb
    refine (stateInterpMon_ownFrag_bupd_update_setMon (mon := true) (mon' := true)
      (x := some true) (x' := some true)
      (b := fragRegsExcl rb) (b' := fragRegsExcl rb')
      (fun bf hrel =>
        machineRelProp_update_regs hrb' hmem' htpidr' ⟨hbrks', hbrk'⟩ hphys' hfs' htrace' hsa' hsas' hexcl' hrel hsm' hsp'
          (execInstPure_icache_rank_mono inst s)
          (congrArg AsmCore.LinuxOsState.isStackByte (execInstPure_os_eq inst s)))
      (fun h => execInstPure_userVaMapped _ h)
      (execInstPure_sigStateInv _ hst') rfl rfl rfl
      (fun h => (execInstPure_fpcr_eq (s := s) inst h_not_msr_fpcr).trans h)
      (hmov := fun h => execInstPure_pendingMovprfx_none inst h hnm)
      (hzva := execInstPure_zvaGranule inst s)
      (hcl := execInstPure_cacheLine inst s)
      (hcpu := execInstPure_cpu inst s)).trans ?_
    apply Iris.BIUpdate.mono
    refine Iris.BI.exists_intro_trans nextPc ?_
    refine pure_sep_intro_l ⟨hst', hpc'⟩ ?_
    exact Iris.BI.sep_mono .rfl (pure_sep_intro_l rfl .rfl)

/-- Pure/branching register-only instruction step preserving an exact exclusive reservation
    (`fragRegsExclAt rb ea sz → fragRegsExclAt rb' ea sz`). -/
theorem step_pure_instr_exclAt {onExit : ProcessOutcome → Prop} {pc nextPc ea : BitVec 64} {sz : Nat}
    {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      let s' := execInstPure inst s
      s'.status = .Running ∧
      s'.pc = nextPc ∧
      MachineRegs.ofState s' = rb' ∧
      s'.mem = s.mem ∧
      s'.tpidrEl0 = s.tpidrEl0 ∧
      s'.brkStart = s.brkStart ∧
      s'.brk = s.brk ∧
      s'.physMemAvail = s.physMemAvail ∧
      s'.fs = s.fs ∧
      s'.trace = s.trace ∧
      s'.sigActions = s.sigActions ∧
      s'.sigAltStack = s.sigAltStack ∧
      s'.sigMask = s.sigMask ∧
      s'.sigPending = s.sigPending ∧
      s'.exclFails = s.exclFails)
    (hpres : InstrPreservesExclMon inst := by
      exact ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ _ h => by cases h),
        (fun _ _ _ _ _ h => by cases h), (fun _ _ _ _ _ _ h => by cases h),
        (fun _ h => by cases h), (fun h => by cases h)⟩)
    (h_not_msr_fpcr : ∀ rt, inst ≠ .sysReg false 0x5a20#15 rt := by intro _ h; cases h)
    (hdet : inst.isDetPure = true := by rfl)
    (hnm : inst.isMovprfx = false := by rfl)
    (hexclMon : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      (execInstPure inst s).exclMon = s.exclMon := by intro _ _ _ _; rfl) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗
      ownFrag (fragRegsExclAt rb ea sz) ∗
      (ownFrag (fragRegsExclAt rb' ea sz) -∗ ExecAtRaw onExit nextPc)) ⊢
      ExecAtRaw onExit pc := by
  rw [fragRegsExclAt_eq_raw_op_exclMonAt rb ea sz, fragRegsExclAt_eq_raw_op_exclMonAt rb' ea sz,
      ownFrag_op, ownFrag_op]
  exact frame_excl_helper (step_pure_instr_raw halign hdec heval hpres h_not_msr_fpcr hdet hnm hexclMon)

/-- Memory load instruction step over `fragRegsRaw` (framing out `fragExclMon`) for any
    monitor-preserving instruction (`InstrPreservesExclMon inst`). -/
theorem step_mem_read_raw {onExit : ProcessOutcome → Prop} {pc nextPc ea : BitVec 64}
    {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {dq : Iris.DFrac} {bs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      s.mem.canRead ea bs.length = true →
      s.mem.readBytes ea bs.length = bs →
      (∀ (i : Nat) (hi : i < bs.length), s.mem.read8 (ea + BitVec.ofNat 64 i) = bs[i]'hi) →
      let s' := execInstPure inst s
      s'.status = .Running ∧
      s'.pc = nextPc ∧
      MachineRegs.ofState s' = rb' ∧
      s'.mem = s.mem ∧
      s'.tpidrEl0 = s.tpidrEl0 ∧
      s'.brkStart = s.brkStart ∧
      s'.brk = s.brk ∧
      s'.physMemAvail = s.physMemAvail ∧
      s'.fs = s.fs ∧
      s'.trace = s.trace ∧
      s'.sigActions = s.sigActions ∧
      s'.sigAltStack = s.sigAltStack ∧
      s'.sigMask = s.sigMask ∧
      s'.sigPending = s.sigPending ∧
      s'.exclFails = s.exclFails)
    (hpres : InstrPreservesExclMon inst := by
      exact ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ _ h => by cases h),
        (fun _ _ _ _ _ h => by cases h), (fun _ _ _ _ _ _ h => by cases h),
        (fun _ h => by cases h), (fun h => by cases h)⟩)
    (h_not_msr_fpcr : ∀ rt, inst ≠ .sysReg false 0x5a20#15 rt := by intro _ h; cases h)
    (hdet : inst.isDetPure = true := by rfl)
    (hnm : inst.isMovprfx = false := by rfl)
    (hexclMon : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      s.mem.canRead ea bs.length = true →
      (execInstPure inst s).exclMon = s.exclMon := by intro _ _ _ _ _; rfl) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗
      (ownFrag (fragRegsRaw rb) ∗ ownFrag (fragPtsTo ea dq bs)) ∗
      ((ownFrag (fragRegsRaw rb') ∗ ownFrag (fragPtsTo ea dq bs)) -∗ ExecAtRaw onExit nextPc)) ⊢
      ExecAtRaw onExit pc := by
  have h := step_exec_raw (onExit := onExit) (pc := pc) (word := word) (inst := inst)
    (P := iprop(ownFrag (fragRegsRaw rb) ∗ ownFrag (fragPtsTo ea dq bs)))
    (Q := fun pc' => iprop(⌜pc' = nextPc⌝ ∗ (ownFrag (fragRegsRaw rb') ∗ ownFrag (fragPtsTo ea dq bs))))
    halign hdec ?_ hpres.2.2.2.2.2 ⟨hpres.2.2.1, hpres.2.2.2.1⟩ hdet
  · exact (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl cont_eq_elim)).trans h
  · intro mon s hrun hpc hfetch
    rw [arm64ExclMonNext_of_preserve hfetch hpres.1 hpres.2.1 hpres.2.2.1 hpres.2.2.2.1
      hpres.2.2.2.2.1 hpres.2.2.2.2.2]
    have hdrop :
        iprop(StateInterpMon mon s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗
          (ownFrag (fragRegsRaw rb) ∗ ownFrag (fragPtsTo ea dq bs))) ⊢
        iprop(StateInterpMon mon s ∗ ownFrag (fragRegsRaw rb • fragPtsTo ea dq bs)) := by
      rw [ownFrag_op]
      exact Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right
    refine hdrop.trans ?_
    refine (assert_pure_l (stateInterpMon_ownFrag_rel mon s _)).trans (pure_sep_elim_l fun hrel0 => ?_)
    have hrb : MachineRegs.ofState s = rb := (exclOptRel_op_some_frame_none hrel0.1).2
    have hrel_pts : MachineRelProp s (fragPtsTo ea dq bs • fragRegsRaw rb) := by
      rw [Iris.ORA.comm]; exact hrel0
    obtain ⟨_, hcan, hrbytes, hr8⟩ := canRead_and_readBytes_of_fragPtsTo hrel_pts
    obtain ⟨hst', hpc', hrb', hmem', htpidr', hbrks', hbrk', hphys', hfs', htrace', hsa', hsas', hsm', hsp', hexcl'⟩ :=
      heval s hrun hpc hrb hcan hrbytes hr8
    refine (stateInterpMon_ownFrag_bupd_update (mon := mon)
      (b := fragRegsRaw rb • fragPtsTo ea dq bs)
      (b' := fragRegsRaw rb' • fragPtsTo ea dq bs) (fun bf hrel => by
        rw [← Iris.ORA.assoc] at hrel ⊢
        exact machineRelProp_update_regsRaw hrb' hmem' htpidr' ⟨hbrks', hbrk'⟩ hphys' hfs' htrace' hsa' hsas' hexcl' hrel hsm' hsp'
          (execInstPure_icache_rank_mono inst s)
          (congrArg AsmCore.LinuxOsState.isStackByte (execInstPure_os_eq inst s)))
      (fun h => execInstPure_userVaMapped _ h)
      (execInstPure_sigStateInv _ hst')
      (fun h => (execInstPure_fpcr_eq (s := s) inst h_not_msr_fpcr).trans h)
      (hmov := fun h => execInstPure_pendingMovprfx_none inst h hnm)
      (hhw := fun bf ⟨haddr, hz, hc, hcb⟩ =>
        ⟨by dsimp only [arm64LinuxCpuView]; rw [hexclMon s hrun hpc hrb hcan]; exact haddr,
         by intro ag hag; dsimp only [arm64LinuxCpuView]; rw [execInstPure_zvaGranule inst s]; exact hz ag hag,
         by intro ag hag; dsimp only [arm64LinuxCpuView]; rw [execInstPure_cacheLine inst s]; exact hc ag hag,
         by intro ag hag; dsimp only [arm64LinuxCpuView]; rw [execInstPure_cpu inst s]; exact hcb ag hag⟩)).trans ?_
    rw [ownFrag_op]
    apply Iris.BIUpdate.mono
    refine Iris.BI.exists_intro_trans nextPc ?_
    refine pure_sep_intro_l ⟨hst', hpc'⟩ ?_
    exact Iris.BI.sep_mono .rfl (pure_sep_intro_l rfl .rfl)

/-- Memory load instruction step preserving an active exclusive reservation
    (`fragRegsExcl rb → fragRegsExcl rb'`). -/
theorem step_mem_read_excl {onExit : ProcessOutcome → Prop} {pc nextPc ea : BitVec 64}
    {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {dq : Iris.DFrac} {bs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      s.mem.canRead ea bs.length = true →
      s.mem.readBytes ea bs.length = bs →
      (∀ (i : Nat) (hi : i < bs.length), s.mem.read8 (ea + BitVec.ofNat 64 i) = bs[i]'hi) →
      let s' := execInstPure inst s
      s'.status = .Running ∧
      s'.pc = nextPc ∧
      MachineRegs.ofState s' = rb' ∧
      s'.mem = s.mem ∧
      s'.tpidrEl0 = s.tpidrEl0 ∧
      s'.brkStart = s.brkStart ∧
      s'.brk = s.brk ∧
      s'.physMemAvail = s.physMemAvail ∧
      s'.fs = s.fs ∧
      s'.trace = s.trace ∧
      s'.sigActions = s.sigActions ∧
      s'.sigAltStack = s.sigAltStack ∧
      s'.sigMask = s.sigMask ∧
      s'.sigPending = s.sigPending ∧
      s'.exclFails = s.exclFails)
    (hpres : InstrPreservesExclMon inst := by
      exact ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ _ h => by cases h),
        (fun _ _ _ _ _ h => by cases h), (fun _ _ _ _ _ _ h => by cases h),
        (fun _ h => by cases h), (fun h => by cases h)⟩)
    (h_not_msr_fpcr : ∀ rt, inst ≠ .sysReg false 0x5a20#15 rt := by intro _ h; cases h)
    (hdet : inst.isDetPure = true := by rfl)
    (hnm : inst.isMovprfx = false := by rfl) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗
      (ownFrag (fragRegsExcl rb) ∗ ownFrag (fragPtsTo ea dq bs)) ∗
      ((ownFrag (fragRegsExcl rb') ∗ ownFrag (fragPtsTo ea dq bs)) -∗ ExecAtRaw onExit nextPc)) ⊢
      ExecAtRaw onExit pc := by
  have h := step_exec_raw (onExit := onExit) (pc := pc) (word := word) (inst := inst)
    (P := iprop(ownFrag (fragRegsExcl rb) ∗ ownFrag (fragPtsTo ea dq bs)))
    (Q := fun pc' => iprop(⌜pc' = nextPc⌝ ∗ (ownFrag (fragRegsExcl rb') ∗ ownFrag (fragPtsTo ea dq bs))))
    halign hdec ?_ hpres.2.2.2.2.2 ⟨hpres.2.2.1, hpres.2.2.2.1⟩ hdet
  · exact (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl cont_eq_elim)).trans h
  · intro mon s hrun hpc hfetch
    rw [arm64ExclMonNext_of_preserve hfetch hpres.1 hpres.2.1 hpres.2.2.1 hpres.2.2.2.1
      hpres.2.2.2.2.1 hpres.2.2.2.2.2]
    have hdrop :
        iprop(StateInterpMon mon s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗
          (ownFrag (fragRegsExcl rb) ∗ ownFrag (fragPtsTo ea dq bs))) ⊢
        iprop(StateInterpMon mon s ∗ ownFrag (fragRegsExcl rb • fragPtsTo ea dq bs)) := by
      rw [ownFrag_op]
      exact Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right
    refine hdrop.trans ?_
    refine (assert_pure_l (stateInterpOomMon_ownFrag_rel_va_sig_mon false mon s _)).trans
      (pure_sep_elim_l fun ⟨_, _, hrel0, hmon0⟩ => ?_)
    have hmon_true : mon = true := hmon0
    subst hmon_true
    have hrb : MachineRegs.ofState s = rb := (exclOptRel_op_some_frame_none hrel0.1).2
    have hrel_pts : MachineRelProp s (fragPtsTo ea dq bs • fragRegsExcl rb) := by
      rw [Iris.ORA.comm]; exact hrel0
    obtain ⟨_, hcan, hrbytes, hr8⟩ := canRead_and_readBytes_of_fragPtsTo hrel_pts
    obtain ⟨hst', hpc', hrb', hmem', htpidr', hbrks', hbrk', hphys', hfs', htrace', hsa', hsas', hsm', hsp', hexcl'⟩ :=
      heval s hrun hpc hrb hcan hrbytes hr8
    refine (stateInterpMon_ownFrag_bupd_update_setMon (mon := true) (mon' := true)
      (x := some true) (x' := some true)
      (b := fragRegsExcl rb • fragPtsTo ea dq bs)
      (b' := fragRegsExcl rb' • fragPtsTo ea dq bs) (fun bf hrel => by
        rw [← Iris.ORA.assoc] at hrel ⊢
        exact machineRelProp_update_regs hrb' hmem' htpidr' ⟨hbrks', hbrk'⟩ hphys' hfs' htrace' hsa' hsas' hexcl' hrel hsm' hsp'
          (execInstPure_icache_rank_mono inst s)
          (congrArg AsmCore.LinuxOsState.isStackByte (execInstPure_os_eq inst s)))
      (fun h => execInstPure_userVaMapped _ h)
      (execInstPure_sigStateInv _ hst') rfl rfl rfl
      (fun h => (execInstPure_fpcr_eq (s := s) inst h_not_msr_fpcr).trans h)
      (hmov := fun h => execInstPure_pendingMovprfx_none inst h hnm)
      (hzva := execInstPure_zvaGranule inst s)
      (hcl := execInstPure_cacheLine inst s)
      (hcpu := execInstPure_cpu inst s)).trans ?_
    rw [ownFrag_op]
    apply Iris.BIUpdate.mono
    refine Iris.BI.exists_intro_trans nextPc ?_
    refine pure_sep_intro_l ⟨hst', hpc'⟩ ?_
    exact Iris.BI.sep_mono .rfl (pure_sep_intro_l rfl .rfl)

/-- Memory load instruction step preserving an exact exclusive reservation
    (`fragRegsExclAt rb eaMon szMon → fragRegsExclAt rb' eaMon szMon`). -/
theorem step_mem_read_exclAt {onExit : ProcessOutcome → Prop} {pc nextPc ea eaMon : BitVec 64}
    {szMon : Nat} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {dq : Iris.DFrac} {bs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      s.mem.canRead ea bs.length = true →
      s.mem.readBytes ea bs.length = bs →
      (∀ (i : Nat) (hi : i < bs.length), s.mem.read8 (ea + BitVec.ofNat 64 i) = bs[i]'hi) →
      let s' := execInstPure inst s
      s'.status = .Running ∧
      s'.pc = nextPc ∧
      MachineRegs.ofState s' = rb' ∧
      s'.mem = s.mem ∧
      s'.tpidrEl0 = s.tpidrEl0 ∧
      s'.brkStart = s.brkStart ∧
      s'.brk = s.brk ∧
      s'.physMemAvail = s.physMemAvail ∧
      s'.fs = s.fs ∧
      s'.trace = s.trace ∧
      s'.sigActions = s.sigActions ∧
      s'.sigAltStack = s.sigAltStack ∧
      s'.sigMask = s.sigMask ∧
      s'.sigPending = s.sigPending ∧
      s'.exclFails = s.exclFails)
    (hpres : InstrPreservesExclMon inst := by
      exact ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ _ h => by cases h),
        (fun _ _ _ _ _ h => by cases h), (fun _ _ _ _ _ _ h => by cases h),
        (fun _ h => by cases h), (fun h => by cases h)⟩)
    (h_not_msr_fpcr : ∀ rt, inst ≠ .sysReg false 0x5a20#15 rt := by intro _ h; cases h)
    (hdet : inst.isDetPure = true := by rfl)
    (hnm : inst.isMovprfx = false := by rfl)
    (hexclMon : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      s.mem.canRead ea bs.length = true →
      (execInstPure inst s).exclMon = s.exclMon := by intro _ _ _ _ _; rfl) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗
      (ownFrag (fragRegsExclAt rb eaMon szMon) ∗ ownFrag (fragPtsTo ea dq bs)) ∗
      ((ownFrag (fragRegsExclAt rb' eaMon szMon) ∗ ownFrag (fragPtsTo ea dq bs)) -∗ ExecAtRaw onExit nextPc)) ⊢
      ExecAtRaw onExit pc := by
  rw [fragRegsExclAt_eq_raw_op_exclMonAt rb eaMon szMon,
      fragRegsExclAt_eq_raw_op_exclMonAt rb' eaMon szMon, ownFrag_op, ownFrag_op]
  exact frame_excl_pair_helper (step_mem_read_raw halign hdec heval hpres h_not_msr_fpcr hdet hnm hexclMon)

/-- Memory store instruction step onto uninitialized writable bytes over `fragRegsRaw`
    (framing out `fragExclMon`) for any monitor-preserving instruction. -/
theorem step_mem_write_uninit_raw {onExit : ProcessOutcome → Prop} {pc nextPc ea : BitVec 64}
    {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {newBs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      s.mem.canWrite ea newBs.length = true →
      let s' := execInstPure inst s
      s'.status = .Running ∧
      s'.pc = nextPc ∧
      MachineRegs.ofState s' = rb' ∧
      s'.mem = s.mem.writeBytes ea newBs ∧
      s'.tpidrEl0 = s.tpidrEl0 ∧
      s'.brkStart = s.brkStart ∧
      s'.brk = s.brk ∧
      s'.physMemAvail = s.physMemAvail ∧
      s'.fs = s.fs ∧
      s'.trace = s.trace ∧
      s'.sigActions = s.sigActions ∧
      s'.sigAltStack = s.sigAltStack ∧
      s'.sigMask = s.sigMask ∧
      s'.sigPending = s.sigPending ∧
      s'.exclFails = s.exclFails)
    (hpres : InstrPreservesExclMon inst := by
      exact ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ _ h => by cases h),
        (fun _ _ _ _ _ h => by cases h), (fun _ _ _ _ _ _ h => by cases h),
        (fun _ h => by cases h), (fun h => by cases h)⟩)
    (h_not_msr_fpcr : ∀ rt, inst ≠ .sysReg false 0x5a20#15 rt := by intro _ h; cases h)
    (hdet : inst.isDetPure = true := by rfl)
    (hnm : inst.isMovprfx = false := by rfl)
    (hexclMon : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      s.mem.canWrite ea newBs.length = true →
      (execInstPure inst s).exclMon = s.exclMon := by intro _ _ _ _ _; rfl) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗
      (ownFrag (fragRegsRaw rb) ∗ ownFrag (fragPtsToUninit ea newBs.length)) ∗
      ((ownFrag (fragRegsRaw rb') ∗ ownFrag (fragPtsTo ea (.own 1) newBs)) -∗ ExecAtRaw onExit nextPc)) ⊢
      ExecAtRaw onExit pc := by
  have h := step_exec_raw (onExit := onExit) (pc := pc) (word := word) (inst := inst)
    (P := iprop(ownFrag (fragRegsRaw rb) ∗ ownFrag (fragPtsToUninit ea newBs.length)))
    (Q := fun pc' => iprop(⌜pc' = nextPc⌝ ∗ (ownFrag (fragRegsRaw rb') ∗ ownFrag (fragPtsTo ea (.own 1) newBs))))
    halign hdec ?_ hpres.2.2.2.2.2 ⟨hpres.2.2.1, hpres.2.2.2.1⟩ hdet
  · exact (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl cont_eq_elim)).trans h
  · intro mon s hrun hpc hfetch
    rw [arm64ExclMonNext_of_preserve hfetch hpres.1 hpres.2.1 hpres.2.2.1 hpres.2.2.2.1
      hpres.2.2.2.2.1 hpres.2.2.2.2.2]
    have hdrop :
        iprop(StateInterpMon mon s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗
          (ownFrag (fragRegsRaw rb) ∗ ownFrag (fragPtsToUninit ea newBs.length))) ⊢
        iprop(StateInterpMon mon s ∗ ownFrag (fragRegsRaw rb • fragPtsToUninit ea newBs.length)) := by
      rw [ownFrag_op]
      exact Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right
    refine hdrop.trans ?_
    refine (assert_pure_l (stateInterpMon_ownFrag_rel mon s _)).trans (pure_sep_elim_l fun hrel0 => ?_)
    have hrb : MachineRegs.ofState s = rb := (exclOptRel_op_some_frame_none hrel0.1).2
    have hrel_uninit : MachineRelProp s (fragPtsToUninit ea newBs.length • fragRegsRaw rb) := by
      rw [Iris.ORA.comm]; exact hrel0
    obtain ⟨_, hcw⟩ := canWrite_of_fragPtsToUninit hrel_uninit
    obtain ⟨hst', hpc', hrb', hmem', htpidr', hbrks', hbrk', hphys', hfs', htrace', hsa', hsas', hsm', hsp', hexcl'⟩ :=
      heval s hrun hpc hrb hcw
    refine (stateInterpMon_ownFrag_bupd_update (mon := mon)
      (b := fragRegsRaw rb • fragPtsToUninit ea newBs.length)
      (b' := fragRegsRaw rb' • fragPtsTo ea (.own 1) newBs) (fun bf hrel => by
        have hrel_comm : MachineRelProp s (fragPtsToUninit ea newBs.length • (fragRegsRaw rb • bf)) := by
          have heq : (fragRegsRaw rb • fragPtsToUninit ea newBs.length) • bf =
              fragPtsToUninit ea newBs.length • (fragRegsRaw rb • bf) := by
            rw [Iris.ORA.comm (x := fragRegsRaw rb) (y := fragPtsToUninit ea newBs.length),
                ← Iris.ORA.assoc]
          rw [← heq]; exact hrel
        have hstep1 := machineRelProp_setMem_writeBytes_uninit hrel_comm
        have hstep1' : MachineRelProp (s.setMem (s.mem.writeBytes ea newBs))
            (fragRegsRaw rb • (fragPtsTo ea (.own 1) newBs • bf)) := by
          have heq : fragPtsTo ea (.own 1) newBs • (fragRegsRaw rb • bf) =
              fragRegsRaw rb • (fragPtsTo ea (.own 1) newBs • bf) := by
            rw [Iris.ORA.assoc,
                Iris.ORA.comm (x := fragPtsTo ea (.own 1) newBs) (y := fragRegsRaw rb),
                ← Iris.ORA.assoc]
          rw [← heq]; exact hstep1
        have hstep2 := machineRelProp_update_regsRaw (s := s.setMem (s.mem.writeBytes ea newBs))
          (s' := execInstPure inst s) (rb := rb) (rb' := rb')
          hrb' hmem' htpidr' ⟨hbrks', hbrk'⟩ hphys' hfs' htrace' hsa' hsas' hexcl' hstep1' hsm' hsp'
          (execInstPure_icache_rank_mono inst s)
          (congrArg AsmCore.LinuxOsState.isStackByte (execInstPure_os_eq inst s))
        rw [← Iris.ORA.assoc]; exact hstep2)
      (fun h => execInstPure_userVaMapped _ h)
      (execInstPure_sigStateInv _ hst')
      (fun h => (execInstPure_fpcr_eq (s := s) inst h_not_msr_fpcr).trans h)
      (hmov := fun h => execInstPure_pendingMovprfx_none inst h hnm)
      (hhw := fun bf ⟨haddr, hz, hc, hcb⟩ =>
        ⟨by dsimp only [arm64LinuxCpuView]; rw [hexclMon s hrun hpc hrb hcw]; exact haddr,
         by intro ag hag; dsimp only [arm64LinuxCpuView]; rw [execInstPure_zvaGranule inst s]; exact hz ag hag,
         by intro ag hag; dsimp only [arm64LinuxCpuView]; rw [execInstPure_cacheLine inst s]; exact hc ag hag,
         by intro ag hag; dsimp only [arm64LinuxCpuView]; rw [execInstPure_cpu inst s]; exact hcb ag hag⟩)).trans ?_
    rw [ownFrag_op]
    apply Iris.BIUpdate.mono
    refine Iris.BI.exists_intro_trans nextPc ?_
    refine pure_sep_intro_l ⟨hst', hpc'⟩ ?_
    exact Iris.BI.sep_mono .rfl (pure_sep_intro_l rfl .rfl)

/-- Memory store onto uninitialized writable bytes over `fragRegsExcl` (wildcard hardware
    exclusive monitor; stores clear `s.exclMon := none` while keeping `mon = true`). -/
theorem step_mem_write_uninit_excl {onExit : ProcessOutcome → Prop} {pc nextPc ea : BitVec 64}
    {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {newBs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      s.mem.canWrite ea newBs.length = true →
      let s' := execInstPure inst s
      s'.status = .Running ∧
      s'.pc = nextPc ∧
      MachineRegs.ofState s' = rb' ∧
      s'.mem = s.mem.writeBytes ea newBs ∧
      s'.tpidrEl0 = s.tpidrEl0 ∧
      s'.brkStart = s.brkStart ∧
      s'.brk = s.brk ∧
      s'.physMemAvail = s.physMemAvail ∧
      s'.fs = s.fs ∧
      s'.trace = s.trace ∧
      s'.sigActions = s.sigActions ∧
      s'.sigAltStack = s.sigAltStack ∧
      s'.sigMask = s.sigMask ∧
      s'.sigPending = s.sigPending ∧
      s'.exclFails = s.exclFails)
    (hpres : InstrPreservesExclMon inst := by
      exact ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ _ h => by cases h),
        (fun _ _ _ _ _ h => by cases h), (fun _ _ _ _ _ _ h => by cases h),
        (fun _ h => by cases h), (fun h => by cases h)⟩)
    (h_not_msr_fpcr : ∀ rt, inst ≠ .sysReg false 0x5a20#15 rt := by intro _ h; cases h)
    (hdet : inst.isDetPure = true := by rfl)
    (hnm : inst.isMovprfx = false := by rfl) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗
      (ownFrag (fragRegsExcl rb) ∗ ownFrag (fragPtsToUninit ea newBs.length)) ∗
      ((ownFrag (fragRegsExcl rb') ∗ ownFrag (fragPtsTo ea (.own 1) newBs)) -∗ ExecAtRaw onExit nextPc)) ⊢
      ExecAtRaw onExit pc := by
  have h := step_exec_raw (onExit := onExit) (pc := pc) (word := word) (inst := inst)
    (P := iprop(ownFrag (fragRegsExcl rb) ∗ ownFrag (fragPtsToUninit ea newBs.length)))
    (Q := fun pc' => iprop(⌜pc' = nextPc⌝ ∗ (ownFrag (fragRegsExcl rb') ∗ ownFrag (fragPtsTo ea (.own 1) newBs))))
    halign hdec ?_ hpres.2.2.2.2.2 ⟨hpres.2.2.1, hpres.2.2.2.1⟩ hdet
  · exact (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl cont_eq_elim)).trans h
  · intro mon s hrun hpc hfetch
    rw [arm64ExclMonNext_of_preserve hfetch hpres.1 hpres.2.1 hpres.2.2.1 hpres.2.2.2.1
      hpres.2.2.2.2.1 hpres.2.2.2.2.2]
    have hdrop :
        iprop(StateInterpMon mon s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗
          (ownFrag (fragRegsExcl rb) ∗ ownFrag (fragPtsToUninit ea newBs.length))) ⊢
        iprop(StateInterpMon mon s ∗ ownFrag (fragRegsExcl rb • fragPtsToUninit ea newBs.length)) := by
      rw [ownFrag_op]
      exact Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right
    refine hdrop.trans ?_
    refine (assert_pure_l (stateInterpOomMon_ownFrag_rel_va_sig_mon false mon s _)).trans
      (pure_sep_elim_l fun ⟨_, _, hrel0, hmon0⟩ => ?_)
    have hmon_true : mon = true := hmon0
    subst hmon_true
    have hrb : MachineRegs.ofState s = rb := (exclOptRel_op_some_frame_none hrel0.1).2
    have hrel_uninit : MachineRelProp s (fragPtsToUninit ea newBs.length • fragRegsExcl rb) := by
      rw [Iris.ORA.comm]; exact hrel0
    obtain ⟨_, hcw⟩ := canWrite_of_fragPtsToUninit hrel_uninit
    obtain ⟨hst', hpc', hrb', hmem', htpidr', hbrks', hbrk', hphys', hfs', htrace', hsa', hsas', hsm', hsp', hexcl'⟩ :=
      heval s hrun hpc hrb hcw
    refine (stateInterpMon_ownFrag_bupd_update_setMon (mon := true) (mon' := true)
      (x := some true) (x' := some true)
      (b := fragRegsExcl rb • fragPtsToUninit ea newBs.length)
      (b' := fragRegsExcl rb' • fragPtsTo ea (.own 1) newBs) (fun bf hrel => by
        have hrel_comm : MachineRelProp s (fragPtsToUninit ea newBs.length • (fragRegsExcl rb • bf)) := by
          have heq : (fragRegsExcl rb • fragPtsToUninit ea newBs.length) • bf =
              fragPtsToUninit ea newBs.length • (fragRegsExcl rb • bf) := by
            rw [Iris.ORA.comm (x := fragRegsExcl rb) (y := fragPtsToUninit ea newBs.length),
                ← Iris.ORA.assoc]
          rw [← heq]; exact hrel
        have hstep1 := machineRelProp_setMem_writeBytes_uninit hrel_comm
        have hstep1' : MachineRelProp (s.setMem (s.mem.writeBytes ea newBs))
            (fragRegsExcl rb • (fragPtsTo ea (.own 1) newBs • bf)) := by
          have heq : fragPtsTo ea (.own 1) newBs • (fragRegsExcl rb • bf) =
              fragRegsExcl rb • (fragPtsTo ea (.own 1) newBs • bf) := by
            rw [Iris.ORA.assoc,
                Iris.ORA.comm (x := fragPtsTo ea (.own 1) newBs) (y := fragRegsExcl rb),
                ← Iris.ORA.assoc]
          rw [← heq]; exact hstep1
        have hstep2 := machineRelProp_update_regs (s := s.setMem (s.mem.writeBytes ea newBs))
          (s' := execInstPure inst s) (rb := rb) (rb' := rb')
          hrb' hmem' htpidr' ⟨hbrks', hbrk'⟩ hphys' hfs' htrace' hsa' hsas' hexcl' hstep1' hsm' hsp'
          (execInstPure_icache_rank_mono inst s)
          (congrArg AsmCore.LinuxOsState.isStackByte (execInstPure_os_eq inst s))
        rw [← Iris.ORA.assoc]; exact hstep2)
      (fun h => execInstPure_userVaMapped _ h)
      (execInstPure_sigStateInv _ hst') rfl rfl rfl
      (fun h => (execInstPure_fpcr_eq (s := s) inst h_not_msr_fpcr).trans h)
      (hmov := fun h => execInstPure_pendingMovprfx_none inst h hnm)
      (hzva := execInstPure_zvaGranule inst s)
      (hcl := execInstPure_cacheLine inst s)
      (hcpu := execInstPure_cpu inst s)).trans ?_
    rw [ownFrag_op]
    apply Iris.BIUpdate.mono
    refine Iris.BI.exists_intro_trans nextPc ?_
    refine pure_sep_intro_l ⟨hst', hpc'⟩ ?_
    exact Iris.BI.sep_mono .rfl (pure_sep_intro_l rfl .rfl)

/-- Memory store instruction step overwriting initialized writable bytes over `fragRegsRaw`
    (framing out `fragExclMon`) for any monitor-preserving instruction. -/
theorem step_mem_write_raw {onExit : ProcessOutcome → Prop} {pc nextPc ea : BitVec 64}
    {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {oldBs newBs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hlen : oldBs.length = newBs.length)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      s.mem.canWrite ea newBs.length = true →
      let s' := execInstPure inst s
      s'.status = .Running ∧
      s'.pc = nextPc ∧
      MachineRegs.ofState s' = rb' ∧
      s'.mem = s.mem.writeBytes ea newBs ∧
      s'.tpidrEl0 = s.tpidrEl0 ∧
      s'.brkStart = s.brkStart ∧
      s'.brk = s.brk ∧
      s'.physMemAvail = s.physMemAvail ∧
      s'.fs = s.fs ∧
      s'.trace = s.trace ∧
      s'.sigActions = s.sigActions ∧
      s'.sigAltStack = s.sigAltStack ∧
      s'.sigMask = s.sigMask ∧
      s'.sigPending = s.sigPending ∧
      s'.exclFails = s.exclFails)
    (hpres : InstrPreservesExclMon inst := by
      exact ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ _ h => by cases h),
        (fun _ _ _ _ _ h => by cases h), (fun _ _ _ _ _ _ h => by cases h),
        (fun _ h => by cases h), (fun h => by cases h)⟩)
    (h_not_msr_fpcr : ∀ rt, inst ≠ .sysReg false 0x5a20#15 rt := by intro _ h; cases h)
    (hdet : inst.isDetPure = true := by rfl)
    (hnm : inst.isMovprfx = false := by rfl)
    (hexclMon : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      s.mem.canWrite ea newBs.length = true →
      (execInstPure inst s).exclMon = s.exclMon := by intro _ _ _ _ _; rfl) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗
      (ownFrag (fragRegsRaw rb) ∗ ownFrag (fragPtsTo ea (.own 1) oldBs)) ∗
      ((ownFrag (fragRegsRaw rb') ∗ ownFrag (fragPtsTo ea (.own 1) newBs)) -∗ ExecAtRaw onExit nextPc)) ⊢
      ExecAtRaw onExit pc := by
  have huninit :
      ownFrag (fragPtsTo ea (.own 1) oldBs) ⊢ |==> ownFrag (fragPtsToUninit ea newBs.length) := by
    rw [← hlen]
    exact ownFrag_fragPtsTo_uninit_of_full ea oldBs
  have hinner :
      iprop(ownFrag (fragRegsRaw rb) ∗ ownFrag (fragPtsTo ea (.own 1) oldBs)) ⊢
      iprop(|==> (ownFrag (fragRegsRaw rb) ∗ ownFrag (fragPtsToUninit ea newBs.length))) :=
    (Iris.BI.sep_mono .rfl huninit).trans
      (Iris.BI.sep_symm.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_symm)))
  have hmid :
      iprop((ownFrag (fragRegsRaw rb) ∗ ownFrag (fragPtsTo ea (.own 1) oldBs)) ∗
        ((ownFrag (fragRegsRaw rb') ∗ ownFrag (fragPtsTo ea (.own 1) newBs)) -∗ ExecAtRaw onExit nextPc)) ⊢
      iprop(|==> ((ownFrag (fragRegsRaw rb) ∗ ownFrag (fragPtsToUninit ea newBs.length)) ∗
        ((ownFrag (fragRegsRaw rb') ∗ ownFrag (fragPtsTo ea (.own 1) newBs)) -∗ ExecAtRaw onExit nextPc))) :=
    (Iris.BI.sep_mono hinner .rfl).trans Iris.BIUpdate.frame_right
  refine ((Iris.BI.sep_mono .rfl hmid).trans
    (Iris.BI.sep_symm.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_symm)))).trans
    ((Iris.BIUpdate.mono (step_mem_write_uninit_raw halign hdec heval hpres h_not_msr_fpcr hdet hnm hexclMon)).trans bupd_execAtRaw)

/-- Memory store overwriting initialized writable bytes over `fragRegsExcl` (wildcard hardware
    exclusive monitor; stores clear `s.exclMon := none` while keeping `mon = true`). -/
theorem step_mem_write_excl {onExit : ProcessOutcome → Prop} {pc nextPc ea : BitVec 64}
    {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {oldBs newBs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hlen : oldBs.length = newBs.length)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      s.mem.canWrite ea newBs.length = true →
      let s' := execInstPure inst s
      s'.status = .Running ∧
      s'.pc = nextPc ∧
      MachineRegs.ofState s' = rb' ∧
      s'.mem = s.mem.writeBytes ea newBs ∧
      s'.tpidrEl0 = s.tpidrEl0 ∧
      s'.brkStart = s.brkStart ∧
      s'.brk = s.brk ∧
      s'.physMemAvail = s.physMemAvail ∧
      s'.fs = s.fs ∧
      s'.trace = s.trace ∧
      s'.sigActions = s.sigActions ∧
      s'.sigAltStack = s.sigAltStack ∧
      s'.sigMask = s.sigMask ∧
      s'.sigPending = s.sigPending ∧
      s'.exclFails = s.exclFails)
    (hpres : InstrPreservesExclMon inst := by
      exact ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ _ h => by cases h),
        (fun _ _ _ _ _ h => by cases h), (fun _ _ _ _ _ _ h => by cases h),
        (fun _ h => by cases h), (fun h => by cases h)⟩)
    (h_not_msr_fpcr : ∀ rt, inst ≠ .sysReg false 0x5a20#15 rt := by intro _ h; cases h)
    (hdet : inst.isDetPure = true := by rfl)
    (hnm : inst.isMovprfx = false := by rfl) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗
      (ownFrag (fragRegsExcl rb) ∗ ownFrag (fragPtsTo ea (.own 1) oldBs)) ∗
      ((ownFrag (fragRegsExcl rb') ∗ ownFrag (fragPtsTo ea (.own 1) newBs)) -∗ ExecAtRaw onExit nextPc)) ⊢
      ExecAtRaw onExit pc := by
  have huninit :
      ownFrag (fragPtsTo ea (.own 1) oldBs) ⊢ |==> ownFrag (fragPtsToUninit ea newBs.length) := by
    rw [← hlen]
    exact ownFrag_fragPtsTo_uninit_of_full ea oldBs
  have hinner :
      iprop(ownFrag (fragRegsExcl rb) ∗ ownFrag (fragPtsTo ea (.own 1) oldBs)) ⊢
      iprop(|==> (ownFrag (fragRegsExcl rb) ∗ ownFrag (fragPtsToUninit ea newBs.length))) :=
    (Iris.BI.sep_mono .rfl huninit).trans
      (Iris.BI.sep_symm.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_symm)))
  have hmid :
      iprop((ownFrag (fragRegsExcl rb) ∗ ownFrag (fragPtsTo ea (.own 1) oldBs)) ∗
        ((ownFrag (fragRegsExcl rb') ∗ ownFrag (fragPtsTo ea (.own 1) newBs)) -∗ ExecAtRaw onExit nextPc)) ⊢
      iprop(|==> ((ownFrag (fragRegsExcl rb) ∗ ownFrag (fragPtsToUninit ea newBs.length)) ∗
        ((ownFrag (fragRegsExcl rb') ∗ ownFrag (fragPtsTo ea (.own 1) newBs)) -∗ ExecAtRaw onExit nextPc))) :=
    (Iris.BI.sep_mono hinner .rfl).trans Iris.BIUpdate.frame_right
  refine ((Iris.BI.sep_mono .rfl hmid).trans
    (Iris.BI.sep_symm.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_symm)))).trans
    ((Iris.BIUpdate.mono (step_mem_write_uninit_excl halign hdec heval hpres h_not_msr_fpcr hdet hnm)).trans bupd_execAtRaw)

/-- `MRS Xt, TPIDR_EL0` (`Instr.sysReg true 0x5e82#15 rt`) step over `fragRegsRaw`
    (framing out `fragExclMon`) for ANY `dq : Iris.DFrac` (including `.discard`). -/
theorem step_tpidr_read_raw {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {word : BitVec 32}
    {rt : Reg} {rb : MachineRegs} {dq : Iris.DFrac} {tp : BitVec 64}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.sysReg true 0x5e82#15 rt)) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗
      (ownFrag (fragRegsRaw rb) ∗ ownFrag (fragTpidr dq tp)) ∗
      ((ownFrag (fragRegsRaw (rb.writeReg64 rt tp)) ∗ ownFrag (fragTpidr dq tp)) -∗
        ExecAtRaw onExit (pc + 4#64))) ⊢
      ExecAtRaw onExit pc := by
  have h := step_exec_raw (onExit := onExit) (pc := pc) (word := word)
    (inst := .sysReg true 0x5e82#15 rt)
    (P := iprop(ownFrag (fragRegsRaw rb) ∗ ownFrag (fragTpidr dq tp)))
    (Q := fun pc' => iprop(⌜pc' = pc + 4#64⌝ ∗
      (ownFrag (fragRegsRaw (rb.writeReg64 rt tp)) ∗ ownFrag (fragTpidr dq tp))))
    halign hdec ?_
  · exact (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl cont_eq_elim)).trans h
  · intro mon s hrun hpc hfetch
    rw [arm64ExclMonNext_of_preserve hfetch
      (fun _ _ _ _ h => nomatch h) (fun _ _ _ _ _ h => nomatch h)
      (fun _ _ _ _ _ h => nomatch h) (fun _ _ _ _ _ _ h => nomatch h)
      (fun _ h => nomatch h) (fun h => nomatch h)]
    have hdrop :
        iprop(StateInterpMon mon s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗
          (ownFrag (fragRegsRaw rb) ∗ ownFrag (fragTpidr dq tp))) ⊢
        iprop(StateInterpMon mon s ∗ ownFrag (fragRegsRaw rb • fragTpidr dq tp)) := by
      rw [ownFrag_op]
      exact Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right
    refine hdrop.trans ?_
    refine (assert_pure_l (stateInterpMon_ownFrag_rel mon s _)).trans (pure_sep_elim_l fun hrel0 => ?_)
    have hrb : MachineRegs.ofState s = rb := (exclOptRel_op_some_frame_none hrel0.1).2
    have htp : s.tpidrEl0 = tp := by
      have hr2 : MachineRelProp s (fragTpidr dq tp) :=
        machineRelProp_mono hrel0 ⟨_, Iris.ORA.comm⟩
      have heq : (⟨tp⟩ : DiscreteVal (BitVec 64)) = ⟨s.tpidrEl0⟩ :=
        Iris.toAgree.inj (Iris.OFE.Dist.of_eq (n := 0) hr2.2.1.2)
      cases heq; rfl
    have heval_eq : execInstPure (.sysReg true 0x5e82#15 rt) s =
        (s.writeReg64 rt tp).advancePC := by
      rw [← htp]; rfl
    refine (stateInterpMon_ownFrag_bupd_update (mon := mon)
      (s' := execInstPure (.sysReg true 0x5e82#15 rt) s)
      (b := fragRegsRaw rb • fragTpidr dq tp)
      (b' := fragRegsRaw (rb.writeReg64 rt tp) • fragTpidr dq tp) (fun bf hrel => by
        rw [← Iris.ORA.assoc] at hrel ⊢
        refine machineRelProp_update_regsRaw ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hrel
          (by rw [heval_eq]; cases rt <;> rfl) (by rw [heval_eq]; cases rt <;> rfl)
          (fun _ => by rw [heval_eq]; cases rt <;> exact Nat.le_refl _)
        · rw [heval_eq, MachineRegs.ofState_advancePC, MachineRegs.ofState_writeReg64, hrb]
        · rw [heval_eq]; rfl
        · rw [heval_eq]; rfl
        · rw [heval_eq]; exact ⟨rfl, rfl⟩
        · rw [heval_eq]; rfl
        · rw [heval_eq]; rfl
        · rw [heval_eq]; rfl
        · rw [heval_eq]; cases rt <;> rfl
        · rw [heval_eq]; cases rt <;> rfl
        · rw [heval_eq]; cases rt <;> rfl)
      (fun h => execInstPure_userVaMapped _ h)
      (fun h => by rw [heval_eq]; cases rt <;> exact h)
      (hinv := fun h => by rw [heval_eq]; cases rt <;> exact h)
      (hmov := fun h => by rw [heval_eq]; cases rt <;> exact h)
      (hhw := fun bf ⟨haddr, hz, hc, hcb⟩ =>
        ⟨by dsimp only [arm64LinuxCpuView]; rw [heval_eq]; cases rt <;> exact haddr,
         by intro ag hag; dsimp only [arm64LinuxCpuView]; rw [heval_eq]; cases rt <;> exact hz ag hag,
         by intro ag hag; dsimp only [arm64LinuxCpuView]; rw [heval_eq]; cases rt <;> exact hc ag hag,
         by intro ag hag; dsimp only [arm64LinuxCpuView]; rw [heval_eq]; cases rt <;> exact hcb ag hag⟩)).trans ?_
    rw [ownFrag_op]
    apply Iris.BIUpdate.mono
    refine Iris.BI.exists_intro_trans (pc + 4#64) ?_
    have hst' : (execInstPure (.sysReg true 0x5e82#15 rt) s).status = s.status := by
      rw [heval_eq]; cases rt <;> rfl
    have hpc' : (execInstPure (.sysReg true 0x5e82#15 rt) s).pc = pc + 4#64 := by
      rw [heval_eq]; cases rt <;> simp [CpuState.advancePC, CpuState.writeReg64, hpc]
    refine pure_sep_intro_l ⟨hst'.trans hrun, hpc'⟩ ?_
    exact Iris.BI.sep_mono .rfl (pure_sep_intro_l rfl .rfl)

/-- `MRS Xt, TPIDR_EL0` step preserving an active exclusive reservation (`fragRegsExcl`). -/
theorem step_tpidr_read_excl {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {word : BitVec 32}
    {rt : Reg} {rb : MachineRegs} {dq : Iris.DFrac} {tp : BitVec 64}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.sysReg true 0x5e82#15 rt)) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗
      (ownFrag (fragRegsExcl rb) ∗ ownFrag (fragTpidr dq tp)) ∗
      ((ownFrag (fragRegsExcl (rb.writeReg64 rt tp)) ∗ ownFrag (fragTpidr dq tp)) -∗
        ExecAtRaw onExit (pc + 4#64))) ⊢
      ExecAtRaw onExit pc := by
  rw [fragRegsExcl_eq_raw_op_exclMon rb, fragRegsExcl_eq_raw_op_exclMon (rb.writeReg64 rt tp),
      ownFrag_op, ownFrag_op]
  exact frame_excl_pair_helper (step_tpidr_read_raw halign hdec)

/-- `MRS Xt, TPIDR_EL0` step preserving an exact exclusive reservation (`fragRegsExclAt`). -/
theorem step_tpidr_read_exclAt {onExit : ProcessOutcome → Prop} {pc eaMon : BitVec 64} {szMon : Nat}
    {word : BitVec 32} {rt : Reg} {rb : MachineRegs} {dq : Iris.DFrac} {tp : BitVec 64}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.sysReg true 0x5e82#15 rt)) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗
      (ownFrag (fragRegsExclAt rb eaMon szMon) ∗ ownFrag (fragTpidr dq tp)) ∗
      ((ownFrag (fragRegsExclAt (rb.writeReg64 rt tp) eaMon szMon) ∗ ownFrag (fragTpidr dq tp)) -∗
        ExecAtRaw onExit (pc + 4#64))) ⊢
      ExecAtRaw onExit pc := by
  rw [fragRegsExclAt_eq_raw_op_exclMonAt rb eaMon szMon,
      fragRegsExclAt_eq_raw_op_exclMonAt (rb.writeReg64 rt tp) eaMon szMon,
      ownFrag_op, ownFrag_op]
  exact frame_excl_pair_helper (step_tpidr_read_raw halign hdec)

/-- Load-Exclusive (`LDXR*` / `LDAXR*`) step setting the local exclusive monitor (`mon' = true`)
    and upgrading `fragRegs rb` to `fragRegsExcl rb'`. -/
theorem step_ldxr_mem_read_raw {onExit : ProcessOutcome → Prop} {pc nextPc ea : BitVec 64}
    {word : BitVec 32} {sz : MemWidth} {acq : Bool} {rn rt : Reg}
    {rb rb' : MachineRegs} {dq : Iris.DFrac} {bs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldxr sz acq rn rt))
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      s.mem.canRead ea bs.length = true →
      s.mem.readBytes ea bs.length = bs →
      (∀ (i : Nat) (hi : i < bs.length), s.mem.read8 (ea + BitVec.ofNat 64 i) = bs[i]'hi) →
      let s' := execInstPure (.ldxr sz acq rn rt) s
      s'.status = .Running ∧
      s'.pc = nextPc ∧
      MachineRegs.ofState s' = rb' ∧
      s'.mem = s.mem ∧
      s'.tpidrEl0 = s.tpidrEl0 ∧
      s'.brkStart = s.brkStart ∧
      s'.brk = s.brk ∧
      s'.physMemAvail = s.physMemAvail ∧
      s'.fs = s.fs ∧
      s'.trace = s.trace ∧
      s'.sigActions = s.sigActions ∧
      s'.sigAltStack = s.sigAltStack ∧
      s'.sigMask = s.sigMask ∧
      s'.sigPending = s.sigPending ∧
      s'.exclFails = s.exclFails) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗
      (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo ea dq bs)) ∗
      ((ownFrag (fragRegsExcl rb') ∗ ownFrag (fragPtsTo ea dq bs)) -∗ ExecAtRaw onExit nextPc)) ⊢
      ExecAtRaw onExit pc := by
  have h := step_exec_raw (onExit := onExit) (pc := pc) (word := word)
    (inst := .ldxr sz acq rn rt)
    (P := iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo ea dq bs)))
    (Q := fun pc' => iprop(⌜pc' = nextPc⌝ ∗ (ownFrag (fragRegsExcl rb') ∗ ownFrag (fragPtsTo ea dq bs))))
    halign hdec ?_
  · exact (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl cont_eq_elim)).trans h
  · intro mon s hrun hpc hfetch
    rw [arm64ExclMonNext_ldxr hfetch]
    have hdrop :
        iprop(StateInterpMon mon s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗
          (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo ea dq bs))) ⊢
        iprop(StateInterpMon mon s ∗ ownFrag (fragRegs rb • fragPtsTo ea dq bs)) := by
      rw [ownFrag_op]
      exact Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right
    refine hdrop.trans ?_
    refine (assert_pure_l (stateInterpMon_ownFrag_rel mon s _)).trans (pure_sep_elim_l fun hrel0 => ?_)
    have hrb : MachineRegs.ofState s = rb := (exclOptRel_op_some_frame_none hrel0.1).2
    have hrel_pts : MachineRelProp s (fragPtsTo ea dq bs • fragRegs rb) := by
      rw [Iris.ORA.comm]; exact hrel0
    obtain ⟨_, hcan, hrbytes, hr8⟩ := canRead_and_readBytes_of_fragPtsTo hrel_pts
    obtain ⟨hst', hpc', hrb', hmem', htpidr', hbrks', hbrk', hphys', hfs', htrace', hsa', hsas', hsm', hsp', hexcl'⟩ :=
      heval s hrun hpc hrb hcan hrbytes hr8
    have hmon_true : ((execInstPure (.ldxr sz acq rn rt) s).status == .Running) = true := by
      rw [hst']; rfl
    rw [hmon_true]
    refine (stateInterpMon_ownFrag_bupd_update_setMon (mon := mon) (mon' := true)
      (x := none) (x' := some true)
      (b := fragRegs rb • fragPtsTo ea dq bs)
      (b' := fragRegsExcl rb' • fragPtsTo ea dq bs) (fun bf hrel => by
        rw [← Iris.ORA.assoc] at hrel ⊢
        exact machineRelProp_update_regs hrb' hmem' htpidr' ⟨hbrks', hbrk'⟩ hphys' hfs' htrace' hsa' hsas' hexcl' hrel hsm' hsp'
          (execInstPure_icache_rank_mono (.ldxr sz acq rn rt) s)
          (congrArg AsmCore.LinuxOsState.isStackByte (execInstPure_os_eq (.ldxr sz acq rn rt) s)))
      (fun h => execInstPure_userVaMapped _ h)
      (execInstPure_sigStateInv _ hst') rfl rfl rfl
      (fun h => (execInstPure_fpcr_eq _ (fun _ hc => by cases hc)).trans h)
      (hmov := fun h => execInstPure_pendingMovprfx_none _ h)
      (hzva := execInstPure_zvaGranule _ s)
      (hcl := execInstPure_cacheLine _ s)
      (hcpu := execInstPure_cpu _ s)).trans ?_
    rw [ownFrag_op]
    apply Iris.BIUpdate.mono
    refine Iris.BI.exists_intro_trans nextPc ?_
    refine pure_sep_intro_l ⟨hst', hpc'⟩ ?_
    exact Iris.BI.sep_mono .rfl (pure_sep_intro_l rfl .rfl)

/-- Load-Exclusive (`LDXR*` / `LDAXR*`) step refreshing an already-active local exclusive
    reservation (`fragRegsExcl rb → fragRegsExcl rb'`). -/
theorem step_ldxr_mem_read_excl_raw {onExit : ProcessOutcome → Prop} {pc nextPc ea : BitVec 64}
    {word : BitVec 32} {sz : MemWidth} {acq : Bool} {rn rt : Reg}
    {rb rb' : MachineRegs} {dq : Iris.DFrac} {bs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldxr sz acq rn rt))
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      s.mem.canRead ea bs.length = true →
      s.mem.readBytes ea bs.length = bs →
      (∀ (i : Nat) (hi : i < bs.length), s.mem.read8 (ea + BitVec.ofNat 64 i) = bs[i]'hi) →
      let s' := execInstPure (.ldxr sz acq rn rt) s
      s'.status = .Running ∧
      s'.pc = nextPc ∧
      MachineRegs.ofState s' = rb' ∧
      s'.mem = s.mem ∧
      s'.tpidrEl0 = s.tpidrEl0 ∧
      s'.brkStart = s.brkStart ∧
      s'.brk = s.brk ∧
      s'.physMemAvail = s.physMemAvail ∧
      s'.fs = s.fs ∧
      s'.trace = s.trace ∧
      s'.sigActions = s.sigActions ∧
      s'.sigAltStack = s.sigAltStack ∧
      s'.sigMask = s.sigMask ∧
      s'.sigPending = s.sigPending ∧
      s'.exclFails = s.exclFails) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗
      (ownFrag (fragRegsExcl rb) ∗ ownFrag (fragPtsTo ea dq bs)) ∗
      ((ownFrag (fragRegsExcl rb') ∗ ownFrag (fragPtsTo ea dq bs)) -∗ ExecAtRaw onExit nextPc)) ⊢
      ExecAtRaw onExit pc := by
  have hinner :
      iprop(ownFrag (fragRegsExcl rb) ∗ ownFrag (fragPtsTo ea dq bs)) ⊢
      iprop(|==> (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo ea dq bs))) :=
    (Iris.BI.sep_mono (ownFrag_regsExcl_to_regs rb) .rfl).trans Iris.BIUpdate.frame_right
  have hmid :
      iprop((ownFrag (fragRegsExcl rb) ∗ ownFrag (fragPtsTo ea dq bs)) ∗
        ((ownFrag (fragRegsExcl rb') ∗ ownFrag (fragPtsTo ea dq bs)) -∗ ExecAtRaw onExit nextPc)) ⊢
      iprop(|==> ((ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo ea dq bs)) ∗
        ((ownFrag (fragRegsExcl rb') ∗ ownFrag (fragPtsTo ea dq bs)) -∗ ExecAtRaw onExit nextPc))) :=
    (Iris.BI.sep_mono hinner .rfl).trans Iris.BIUpdate.frame_right
  refine ((Iris.BI.sep_mono .rfl hmid).trans
    (Iris.BI.sep_symm.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_symm)))).trans
    ((Iris.BIUpdate.mono (step_ldxr_mem_read_raw halign hdec heval)).trans bupd_execAtRaw)

/-- `CLREX` (`Instr.barrier crm 2#3`) step clearing the local exclusive monitor (`mon' = false`)
    over `fragRegs rb → fragRegs rb`. -/
theorem step_clrex_raw {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {word : BitVec 32}
    {crm : BitVec 4} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.barrier crm 2#3)) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗
      ownFrag (fragRegs rb) ∗
      (ownFrag (fragRegs rb) -∗ ExecAtRaw onExit (pc + 4#64))) ⊢
      ExecAtRaw onExit pc := by
  have h := step_exec_raw (onExit := onExit) (pc := pc) (word := word)
    (inst := .barrier crm 2#3)
    (P := ownFrag (fragRegs rb))
    (Q := fun pc' => iprop(⌜pc' = pc + 4#64⌝ ∗ ownFrag (fragRegs rb)))
    halign hdec ?_
  · exact (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl cont_eq_elim)).trans h
  · intro mon s hrun hpc hfetch
    simp only [arm64ExclMonNext_barrier hfetch, beq_self_eq_true, ↓reduceIte]
    have hdrop :
        iprop(StateInterpMon mon s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ ownFrag (fragRegs rb)) ⊢
        iprop(StateInterpMon mon s ∗ ownFrag (fragRegs rb)) :=
      Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right
    refine hdrop.trans ?_
    refine (assert_pure_l (stateInterpMon_ownFrag_rel mon s (fragRegs rb))).trans
      (pure_sep_elim_l fun hrel0 => ?_)
    have hrb : MachineRegs.ofState s = rb := hrel0.1
    refine (stateInterpMon_ownFrag_bupd_update_anyMon (mon := mon) (mon' := false)
      (s := s) (s' := execInstPure (.barrier crm 2#3) s) (b := fragRegs rb) (b' := fragRegs rb)
      (fun bf hrel =>
        machineRelProp_update_regs (s := s) (s' := execInstPure (.barrier crm 2#3) s)
          hrb rfl rfl ⟨rfl, rfl⟩ rfl rfl rfl rfl rfl rfl hrel rfl rfl)
      (fun h => h) (fun h => h)).trans ?_
    apply Iris.BIUpdate.mono
    refine Iris.BI.exists_intro_trans (pc + 4#64) ?_
    refine pure_sep_intro_l ⟨hrun, by simp [execInstPure, CpuState.advancePC, CpuState.clearExclMon, hpc]⟩ ?_
    exact Iris.BI.sep_mono .rfl (pure_sep_intro_l rfl .rfl)

/-- `CLREX` (`Instr.barrier crm 2#3`) step clearing an active exclusive reservation
    (`fragRegsExcl rb → fragRegs rb`). -/
theorem step_clrex_excl_raw {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {word : BitVec 32}
    {crm : BitVec 4} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.barrier crm 2#3)) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗
      ownFrag (fragRegsExcl rb) ∗
      (ownFrag (fragRegs rb) -∗ ExecAtRaw onExit (pc + 4#64))) ⊢
      ExecAtRaw onExit pc := by
  have hmid :
      iprop(ownFrag (fragRegsExcl rb) ∗ (ownFrag (fragRegs rb) -∗ ExecAtRaw onExit (pc + 4#64))) ⊢
      iprop(|==> (ownFrag (fragRegs rb) ∗ (ownFrag (fragRegs rb) -∗ ExecAtRaw onExit (pc + 4#64)))) :=
    (Iris.BI.sep_mono (ownFrag_regsExcl_to_regs rb) .rfl).trans Iris.BIUpdate.frame_right
  refine ((Iris.BI.sep_mono .rfl hmid).trans
    (Iris.BI.sep_symm.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_symm)))).trans
    ((Iris.BIUpdate.mono (step_clrex_raw halign hdec)).trans bupd_execAtRaw)

/-- `CLREX` (`Instr.barrier crm 2#3`) step clearing an exact active exclusive reservation
    (`fragRegsExclAt rb ea sz → fragRegs rb`). -/
theorem step_clrex_exclAt_raw {onExit : ProcessOutcome → Prop} {pc ea : BitVec 64} {sz : Nat}
    {word : BitVec 32} {crm : BitVec 4} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.barrier crm 2#3)) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗
      ownFrag (fragRegsExclAt rb ea sz) ∗
      (ownFrag (fragRegs rb) -∗ ExecAtRaw onExit (pc + 4#64))) ⊢
      ExecAtRaw onExit pc := by
  have hmid :
      iprop(ownFrag (fragRegsExclAt rb ea sz) ∗ (ownFrag (fragRegs rb) -∗ ExecAtRaw onExit (pc + 4#64))) ⊢
      iprop(|==> (ownFrag (fragRegs rb) ∗ (ownFrag (fragRegs rb) -∗ ExecAtRaw onExit (pc + 4#64)))) :=
    (Iris.BI.sep_mono (ownFrag_regsExclAt_to_regs rb ea sz) .rfl).trans Iris.BIUpdate.frame_right
  refine ((Iris.BI.sep_mono .rfl hmid).trans
    (Iris.BI.sep_symm.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_symm)))).trans
    ((Iris.BIUpdate.mono (step_clrex_raw halign hdec)).trans bupd_execAtRaw)

/-- Load-Exclusive (`LDXR*` / `LDAXR*`) step setting the exact architectural exclusive monitor
    reservation `s'.exclMon = some ⟨ea, sz.bytes⟩` and upgrading `fragRegs rb` to
    `fragRegsExclAt rb' ea sz.bytes`. -/
theorem step_ldxr_mem_read_at_raw {onExit : ProcessOutcome → Prop} {pc nextPc ea : BitVec 64}
    {word : BitVec 32} {sz : MemWidth} {acq : Bool} {rn rt : Reg}
    {rb rb' : MachineRegs} {dq : Iris.DFrac} {bs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldxr sz acq rn rt))
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      UserVaMapped s.mem →
      s.mem.canRead ea bs.length = true →
      s.mem.readBytes ea bs.length = bs →
      (∀ (i : Nat) (hi : i < bs.length), s.mem.read8 (ea + BitVec.ofNat 64 i) = bs[i]'hi) →
      let s' := execInstPure (.ldxr sz acq rn rt) s
      s'.status = .Running ∧
      s'.pc = nextPc ∧
      MachineRegs.ofState s' = rb' ∧
      s'.mem = s.mem ∧
      s'.tpidrEl0 = s.tpidrEl0 ∧
      s'.brkStart = s.brkStart ∧
      s'.brk = s.brk ∧
      s'.physMemAvail = s.physMemAvail ∧
      s'.fs = s.fs ∧
      s'.trace = s.trace ∧
      s'.sigActions = s.sigActions ∧
      s'.sigAltStack = s.sigAltStack ∧
      s'.sigMask = s.sigMask ∧
      s'.sigPending = s.sigPending ∧
      s'.exclFails = s.exclFails ∧
      s'.exclMon = some ⟨ea, sz.bytes⟩) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗
      (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo ea dq bs)) ∗
      ((ownFrag (fragRegsExclAt rb' ea sz.bytes) ∗ ownFrag (fragPtsTo ea dq bs)) -∗
        ExecAtRaw onExit nextPc)) ⊢
      ExecAtRaw onExit pc := by
  have h := step_exec_raw (onExit := onExit) (pc := pc) (word := word)
    (inst := .ldxr sz acq rn rt)
    (P := iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo ea dq bs)))
    (Q := fun pc' => iprop(⌜pc' = nextPc⌝ ∗
      (ownFrag (fragRegsExclAt rb' ea sz.bytes) ∗ ownFrag (fragPtsTo ea dq bs))))
    halign hdec ?_
  · exact (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl cont_eq_elim)).trans h
  · intro mon s hrun hpc hfetch
    rw [arm64ExclMonNext_ldxr hfetch]
    have hdrop :
        iprop(StateInterpMon mon s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗
          (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo ea dq bs))) ⊢
        iprop(StateInterpMon mon s ∗ ownFrag (fragRegs rb • fragPtsTo ea dq bs)) := by
      rw [ownFrag_op]
      exact Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right
    refine hdrop.trans ?_
    refine (assert_pure_l (stateInterpMon_ownFrag_rel_va_sig mon s _)).trans
      (pure_sep_elim_l fun ⟨hva, _, hrel0⟩ => ?_)
    have hrb : MachineRegs.ofState s = rb := (exclOptRel_op_some_frame_none hrel0.1).2
    have hrel_pts : MachineRelProp s (fragPtsTo ea dq bs • fragRegs rb) := by
      rw [Iris.ORA.comm]; exact hrel0
    obtain ⟨_, hcan, hrbytes, hr8⟩ := canRead_and_readBytes_of_fragPtsTo hrel_pts
    obtain ⟨hst', hpc', hrb', hmem', htpidr', hbrks', hbrk', hphys', hfs', htrace',
        hsa', hsas', hsm', hsp', hexcl', hmon'⟩ :=
      heval s hrun hpc hrb hva hcan hrbytes hr8
    have hmon_true : ((execInstPure (.ldxr sz acq rn rt) s).status == .Running) = true := by
      rw [hst']; rfl
    rw [hmon_true]
    refine (stateInterpMon_ownFrag_bupd_update_setMonAt (mon := mon)
      (x := none) (ea := ea) (sz := sz.bytes)
      (b := fragRegs rb • fragPtsTo ea dq bs)
      (b' := fragRegsExclAt rb' ea sz.bytes • fragPtsTo ea dq bs) (fun bf hrel => by
        rw [← Iris.ORA.assoc] at hrel ⊢
        exact machineRelProp_update_regs hrb' hmem' htpidr' ⟨hbrks', hbrk'⟩ hphys' hfs' htrace' hsa' hsas' hexcl' hrel hsm' hsp'
          (execInstPure_icache_rank_mono (.ldxr sz acq rn rt) s)
          (congrArg AsmCore.LinuxOsState.isStackByte (execInstPure_os_eq (.ldxr sz acq rn rt) s)))
      hmon'
      (fun h => execInstPure_userVaMapped _ h)
      (execInstPure_sigStateInv _ hst') rfl rfl
      (fun h => (execInstPure_fpcr_eq _ (fun _ hc => by cases hc)).trans h)
      (hmov := fun h => execInstPure_pendingMovprfx_none _ h)
      (hzva := execInstPure_zvaGranule _ s)
      (hcl := execInstPure_cacheLine _ s)
      (hcpu := execInstPure_cpu _ s)).trans ?_
    rw [ownFrag_op]
    apply Iris.BIUpdate.mono
    refine Iris.BI.exists_intro_trans nextPc ?_
    refine pure_sep_intro_l ⟨hst', hpc'⟩ ?_
    exact Iris.BI.sep_mono .rfl (pure_sep_intro_l rfl .rfl)

/-- `MRS Xt, DCZID_EL0` (`Instr.sysReg true 0x5807#15 rt`) step minting the persistent
    `fragZvaGranule g` token for the runtime `s.zvaGranule` (`CacheLineSize.b64` or `.b128`). -/
theorem step_mrs_dczid_raw {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {word : BitVec 32}
    {rt : Reg} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.sysReg true 0x5807#15 rt)) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗
      ownFrag (fragRegs rb) ∗
      (∀ g : AsmCore.CacheLineSize,
        (ownFrag (fragZvaGranule g) ∗ ownFrag (fragRegs (rb.writeReg64 rt (dczidVal g)))) -∗
          ExecAtRaw onExit (pc + 4#64))) ⊢
      ExecAtRaw onExit pc := by
  have h := step_exec_raw (onExit := onExit) (pc := pc) (word := word)
    (inst := .sysReg true 0x5807#15 rt)
    (P := ownFrag (fragRegs rb))
    (Q := fun pc' => iprop(⌜pc' = pc + 4#64⌝ ∗
      ∃ g : AsmCore.CacheLineSize,
        ownFrag (fragZvaGranule g) ∗ ownFrag (fragRegs (rb.writeReg64 rt (dczidVal g)))))
    halign hdec ?_
  · refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl ?_)).trans h
    refine Iris.BI.forall_intro fun pc' => Iris.BI.wand_intro ?_
    refine Iris.BI.sep_symm.trans (Iris.BI.sep_assoc.mp.trans (pure_sep_elim_l fun hpc' => ?_))
    subst hpc'
    refine Iris.BI.sep_exists_right.mp.trans (Iris.BI.exists_elim fun g => ?_)
    exact (Iris.BI.sep_mono .rfl (Iris.BI.forall_elim g)).trans (Iris.BI.sep_symm.trans (Iris.BI.wand_elim .rfl))
  · intro mon s hrun hpc _
    have hdrop :
        iprop(StateInterpMon mon s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ ownFrag (fragRegs rb)) ⊢
        iprop(StateInterpMon mon s ∗ ownFrag (fragRegs rb)) :=
      Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right
    refine hdrop.trans ?_
    refine (assert_pure_l (stateInterpMon_ownFrag_rel mon s (fragRegs rb))).trans
      (pure_sep_elim_l fun hrel0 => ?_)
    have hrb : MachineRegs.ofState s = rb := hrel0.1
    have heval_eq : execInstPure (.sysReg true 0x5807#15 rt) s =
        (s.writeReg64 rt (dczidVal s.zvaGranule)).advancePC := rfl
    have hupd :
        iprop(StateInterpMon mon s ∗ ownFrag (fragRegs rb)) ⊢
        iprop(|==> (StateInterpMon (arm64ExclMonNext Program.pureMem s (execInstPure (.sysReg true 0x5807#15 rt) s) mon)
          (execInstPure (.sysReg true 0x5807#15 rt) s) ∗
          ownFrag (fragRegs (rb.writeReg64 rt (dczidVal s.zvaGranule))))) :=
      stateInterpMon_ownFrag_bupd_update_anyMon
        (mon' := arm64ExclMonNext Program.pureMem s (execInstPure (.sysReg true 0x5807#15 rt) s) mon)
        (s' := execInstPure (.sysReg true 0x5807#15 rt) s)
        (fun bf hrel => by
          refine machineRelProp_update_regs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hrel
            (by rw [heval_eq]; cases rt <;> rfl) (by rw [heval_eq]; cases rt <;> rfl)
            (fun _ => by rw [heval_eq]; cases rt <;> exact Nat.le_refl _)
          · rw [heval_eq, MachineRegs.ofState_advancePC, MachineRegs.ofState_writeReg64, hrb]
          · rw [heval_eq]; rfl
          · rw [heval_eq]; rfl
          · rw [heval_eq]; exact ⟨rfl, rfl⟩
          · rw [heval_eq]; rfl
          · rw [heval_eq]; rfl
          · rw [heval_eq]; rfl
          · rw [heval_eq]; cases rt <;> rfl
          · rw [heval_eq]; cases rt <;> rfl
          · rw [heval_eq]; cases rt <;> rfl)
        (fun h => execInstPure_userVaMapped _ h)
        (fun h => by rw [heval_eq]; cases rt <;> exact h)
        (hinv := fun h => by rw [heval_eq]; cases rt <;> exact h)
        (hmov := fun h => by rw [heval_eq]; cases rt <;> exact h)
        (hzva := by rw [heval_eq]; cases rt <;> rfl)
        (hcl := by rw [heval_eq]; cases rt <;> rfl)
        (hcpu := by rw [heval_eq]; cases rt <;> rfl)
    refine hupd.trans ((Iris.BIUpdate.mono ?_).trans Iris.BIUpdate.trans)
    have hmint := stateInterpOomMon_mint_zvaGranule false
      (arm64ExclMonNext Program.pureMem s (execInstPure (.sysReg true 0x5807#15 rt) s) mon)
      (execInstPure (.sysReg true 0x5807#15 rt) s)
    have hzva_eq : (execInstPure (.sysReg true 0x5807#15 rt) s).zvaGranule = s.zvaGranule := by
      rw [heval_eq]; cases rt <;> rfl
    rw [hzva_eq] at hmint
    refine ((Iris.BI.sep_mono hmint .rfl).trans Iris.BIUpdate.frame_right).trans (Iris.BIUpdate.mono ?_)
    refine Iris.BI.exists_intro_trans (pc + 4#64) ?_
    have hst' : (execInstPure (.sysReg true 0x5807#15 rt) s).status = .Running := by
      rw [heval_eq]; cases rt <;> exact hrun
    have hpc' : (execInstPure (.sysReg true 0x5807#15 rt) s).pc = pc + 4#64 := by
      rw [heval_eq]; cases rt <;> simp [CpuState.advancePC, CpuState.writeReg64, hpc]
    refine pure_sep_intro_l ⟨hst', hpc'⟩ ?_
    refine Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl ?_)
    refine pure_sep_intro_l rfl ?_
    exact Iris.BI.exists_intro_trans s.zvaGranule .rfl

/-- `MRS Xt, CTR_EL0` (`Instr.sysReg true 0x5801#15 rt`) step minting the persistent
    `fragCacheLine c` token for the runtime `s.cacheLine` (`CacheLineSize.b64` or `.b128`). -/
theorem step_mrs_ctr_raw {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {word : BitVec 32}
    {rt : Reg} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.sysReg true 0x5801#15 rt)) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗
      ownFrag (fragRegs rb) ∗
      (∀ c : AsmCore.CacheLineSize,
        (ownFrag (fragCacheLine c) ∗ ownFrag (fragRegs (rb.writeReg64 rt (ctrEl0ValOf c)))) -∗
          ExecAtRaw onExit (pc + 4#64))) ⊢
      ExecAtRaw onExit pc := by
  have h := step_exec_raw (onExit := onExit) (pc := pc) (word := word)
    (inst := .sysReg true 0x5801#15 rt)
    (P := ownFrag (fragRegs rb))
    (Q := fun pc' => iprop(⌜pc' = pc + 4#64⌝ ∗
      ∃ c : AsmCore.CacheLineSize,
        ownFrag (fragCacheLine c) ∗ ownFrag (fragRegs (rb.writeReg64 rt (ctrEl0ValOf c)))))
    halign hdec ?_
  · refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl ?_)).trans h
    refine Iris.BI.forall_intro fun pc' => Iris.BI.wand_intro ?_
    refine Iris.BI.sep_symm.trans (Iris.BI.sep_assoc.mp.trans (pure_sep_elim_l fun hpc' => ?_))
    subst hpc'
    refine Iris.BI.sep_exists_right.mp.trans (Iris.BI.exists_elim fun c => ?_)
    exact (Iris.BI.sep_mono .rfl (Iris.BI.forall_elim c)).trans (Iris.BI.sep_symm.trans (Iris.BI.wand_elim .rfl))
  · intro mon s hrun hpc _
    have hdrop :
        iprop(StateInterpMon mon s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ ownFrag (fragRegs rb)) ⊢
        iprop(StateInterpMon mon s ∗ ownFrag (fragRegs rb)) :=
      Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right
    refine hdrop.trans ?_
    refine (assert_pure_l (stateInterpMon_ownFrag_rel mon s (fragRegs rb))).trans
      (pure_sep_elim_l fun hrel0 => ?_)
    have hrb : MachineRegs.ofState s = rb := hrel0.1
    have heval_eq : execInstPure (.sysReg true 0x5801#15 rt) s =
        (s.writeReg64 rt (ctrEl0ValOf s.cacheLine)).advancePC := rfl
    have hupd :
        iprop(StateInterpMon mon s ∗ ownFrag (fragRegs rb)) ⊢
        iprop(|==> (StateInterpMon (arm64ExclMonNext Program.pureMem s (execInstPure (.sysReg true 0x5801#15 rt) s) mon)
          (execInstPure (.sysReg true 0x5801#15 rt) s) ∗
          ownFrag (fragRegs (rb.writeReg64 rt (ctrEl0ValOf s.cacheLine))))) :=
      stateInterpMon_ownFrag_bupd_update_anyMon
        (mon' := arm64ExclMonNext Program.pureMem s (execInstPure (.sysReg true 0x5801#15 rt) s) mon)
        (s' := execInstPure (.sysReg true 0x5801#15 rt) s)
        (fun bf hrel => by
          refine machineRelProp_update_regs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hrel
            (by rw [heval_eq]; cases rt <;> rfl) (by rw [heval_eq]; cases rt <;> rfl)
            (fun _ => by rw [heval_eq]; cases rt <;> exact Nat.le_refl _)
          · rw [heval_eq, MachineRegs.ofState_advancePC, MachineRegs.ofState_writeReg64, hrb]
          · rw [heval_eq]; rfl
          · rw [heval_eq]; rfl
          · rw [heval_eq]; exact ⟨rfl, rfl⟩
          · rw [heval_eq]; rfl
          · rw [heval_eq]; rfl
          · rw [heval_eq]; rfl
          · rw [heval_eq]; cases rt <;> rfl
          · rw [heval_eq]; cases rt <;> rfl
          · rw [heval_eq]; cases rt <;> rfl)
        (fun h => execInstPure_userVaMapped _ h)
        (fun h => by rw [heval_eq]; cases rt <;> exact h)
        (hinv := fun h => by rw [heval_eq]; cases rt <;> exact h)
        (hmov := fun h => by rw [heval_eq]; cases rt <;> exact h)
        (hzva := by rw [heval_eq]; cases rt <;> rfl)
        (hcl := by rw [heval_eq]; cases rt <;> rfl)
        (hcpu := by rw [heval_eq]; cases rt <;> rfl)
    refine hupd.trans ((Iris.BIUpdate.mono ?_).trans Iris.BIUpdate.trans)
    have hmint := stateInterpOomMon_mint_cacheLine false
      (arm64ExclMonNext Program.pureMem s (execInstPure (.sysReg true 0x5801#15 rt) s) mon)
      (execInstPure (.sysReg true 0x5801#15 rt) s)
    have hcl_eq : (execInstPure (.sysReg true 0x5801#15 rt) s).cacheLine = s.cacheLine := by
      rw [heval_eq]; cases rt <;> rfl
    rw [hcl_eq] at hmint
    refine ((Iris.BI.sep_mono hmint .rfl).trans Iris.BIUpdate.frame_right).trans (Iris.BIUpdate.mono ?_)
    refine Iris.BI.exists_intro_trans (pc + 4#64) ?_
    have hst' : (execInstPure (.sysReg true 0x5801#15 rt) s).status = .Running := by
      rw [heval_eq]; cases rt <;> exact hrun
    have hpc' : (execInstPure (.sysReg true 0x5801#15 rt) s).pc = pc + 4#64 := by
      rw [heval_eq]; cases rt <;> simp [CpuState.advancePC, CpuState.writeReg64, hpc]
    refine pure_sep_intro_l ⟨hst', hpc'⟩ ?_
    refine Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl ?_)
    refine pure_sep_intro_l rfl ?_
    exact Iris.BI.exists_intro_trans s.cacheLine .rfl

private theorem list_replicate_add {α : Type} (a b : Nat) (x : α) :
    List.replicate (a + b) x = List.replicate a x ++ List.replicate b x := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, List.cons_append, ih]

private theorem simdStoreRegs_zero_quads_eq_writeBytes (k : Nat) (vt : BitVec 5)
    (ea : BitVec 64) (m : Memory) :
    simdStoreRegs .Q128 (fun _ => 0#128) k vt ea m =
      m.writeBytes ea (List.replicate (k * 16) 0#8) := by
  induction k generalizing vt ea m with
  | zero => rfl
  | succ k ih =>
    dsimp only [simdStoreRegs]
    have hq : m.writeSimdSized .Q128 ea 0#128 = m.writeBytes ea (List.replicate 16 0#8) := by
      change m.write128 ea 0#128 = _
      rw [write128_eq_writeBytes]
      rfl
    rw [hq, ih]
    have hrep : List.replicate ((k + 1) * 16) (0#8 : BitVec 8) =
        List.replicate 16 0#8 ++ List.replicate (k * 16) 0#8 := by
      rw [show (k + 1) * 16 = 16 + k * 16 by omega, list_replicate_add]
    rw [hrep]
    have hstep : SimdMemSize.Q128.bytes = (List.replicate 16 (0#8 : BitVec 8)).length := rfl
    rw [hstep, writeBytes_append]

private theorem toNat_lt_2_48_of_and_alignMask_lt (x : BitVec 64) (g : AsmCore.CacheLineSize)
    (h : (x &&& g.alignMask).toNat < 2 ^ 48) :
    x.toNat < 2 ^ 48 := by
  have hhi : (x &&& g.alignMask) >>> 48 = x >>> 48 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and]
    by_cases hlt : 48 + i < 64
    · have hm : g.alignMask.getLsbD (48 + i) = true := by
        have hi16 : i < 16 := by omega
        cases g with
        | b64 => revert i hi16; decide
        | b128 => revert i hi16; decide
      rw [hm, Bool.and_true]
    · have h1 : x.getLsbD (48 + i) = false := BitVec.getLsbD_of_ge x (48 + i) (by omega)
      rw [h1, Bool.false_and]
  have hdiv : x.toNat / 2 ^ 48 = (x &&& g.alignMask).toNat / 2 ^ 48 := by
    have hnat := congrArg BitVec.toNat hhi
    simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at hnat
    exact hnat.symm
  have hzero : (x &&& g.alignMask).toNat / 2 ^ 48 = 0 := Nat.div_eq_of_lt h
  rw [hzero] at hdiv
  have := Nat.div_add_mod x.toNat (2 ^ 48)
  have := Nat.mod_lt x.toNat (show 0 < 2 ^ 48 by decide)
  omega

/-- `DC ZVA, Xt` (`Instr.dcZva rt`) onto uninitialized writable bytes, parameterized by the
    persistent `fragZvaGranule g` token (`64B` for `.b64` or `128B` for `.b128`). -/
theorem step_dc_zva_uninit_raw {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {word : BitVec 32} {rt : Reg} {rb : MachineRegs} {g : AsmCore.CacheLineSize}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.dcZva rt)) :
    let ea := rb.readReg64 rt &&& g.alignMask
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗
      (ownFrag (fragZvaGranule g) ∗ ownFrag (fragRegs rb) ∗ ownFrag (fragPtsToUninit ea g.bytes)) ∗
      ((ownFrag (fragZvaGranule g) ∗ ownFrag (fragRegs rb) ∗
        ownFrag (fragPtsTo ea (.own 1) (List.replicate g.bytes 0#8))) -∗
          ExecAtRaw onExit (pc + 4#64))) ⊢
      ExecAtRaw onExit pc := by
  intro ea
  have h := step_exec_raw (onExit := onExit) (pc := pc) (word := word) (inst := .dcZva rt)
    (P := iprop(ownFrag (fragZvaGranule g) ∗ ownFrag (fragRegs rb) ∗ ownFrag (fragPtsToUninit ea g.bytes)))
    (Q := fun pc' => iprop(⌜pc' = pc + 4#64⌝ ∗
      (ownFrag (fragZvaGranule g) ∗ ownFrag (fragRegs rb) ∗
        ownFrag (fragPtsTo ea (.own 1) (List.replicate g.bytes 0#8)))))
    halign hdec ?_
  · exact (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl cont_eq_elim)).trans h
  · intro mon s hrun hpc _
    have hdrop :
        iprop(StateInterpMon mon s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗
          (ownFrag (fragZvaGranule g) ∗ ownFrag (fragRegs rb) ∗ ownFrag (fragPtsToUninit ea g.bytes))) ⊢
        iprop(StateInterpMon mon s ∗
          ownFrag (fragZvaGranule g • (fragRegs rb • fragPtsToUninit ea g.bytes))) := by
      rw [ownFrag_op, ownFrag_op]
      exact Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right
    refine hdrop.trans ?_
    refine (assert_pure_l (stateInterpOomMon_ownFrag_rel_va_sig_inv_mon_hw false mon s _)).trans
      (pure_sep_elim_l fun ⟨hva, _, _, hrel0, _, hhw0⟩ => ?_)
    have hg_eq : s.zvaGranule = g := by
      have hag : (fragZvaGranule g • (fragRegs rb • fragPtsToUninit ea g.bytes)).hwMon.zvaGranule =
          some (Iris.toAgree ⟨g⟩) := rfl
      have heq := hhw0.2.1 _ hag
      exact congrArg DiscreteVal.val (Iris.toAgree.inj (Iris.OFE.Dist.of_eq (n := 0) heq)).symm
    have hrest1 : MachineRelProp s (fragRegs rb • fragPtsToUninit ea g.bytes) :=
      machineRelProp_mono hrel0 ⟨_, Iris.ORA.comm⟩
    have hrb : MachineRegs.ofState s = rb := (exclOptRel_op_some_frame_none hrest1.1).2
    have hrel_uninit : MachineRelProp s (fragPtsToUninit ea g.bytes • fragRegs rb) := by
      rw [Iris.ORA.comm]; exact hrest1
    obtain ⟨_, hcw⟩ := canWrite_of_fragPtsToUninit hrel_uninit
    have hpos : 0 < g.bytes := by cases g <;> decide
    have hle64 : g.bytes ≤ 2 ^ 64 := by cases g <;> decide
    have hea_va : ea.toNat + g.bytes ≤ USER_VA_LIMIT := va_bound_of_canWrite hva hpos hle64 hcw
    have hea_lt : ea.toNat < 2 ^ 48 := by unfold USER_VA_LIMIT at hea_va; omega
    have hrt_eq : s.readReg64 rt = rb.readReg64 rt := by rw [← hrb, MachineRegs.readReg64_ofState]
    have hrt_lt : (s.readReg64 rt).toNat < 2 ^ 48 := by
      rw [hrt_eq]; exact toNat_lt_2_48_of_and_alignMask_lt (rb.readReg64 rt) g hea_lt
    have huntag : s.untagDataAddr (s.readReg64 rt) = rb.readReg64 rt := by
      rw [untagDataAddr_eq_of_lt_2_48 s hrt_lt, hrt_eq]
    have hbytes_eq : g.quads * 16 = g.bytes := by cases g <;> rfl
    have heval_eq : execInstPure (.dcZva rt) s =
        (s.storeMem (s.mem.writeBytes ea (List.replicate g.bytes 0#8))).advancePC := by
      dsimp only [execInstPure]
      rw [hg_eq, huntag]
      change (if !s.mem.canWrite ea g.bytes then _ else _) = _
      rw [hcw]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [simdStoreRegs_zero_quads_eq_writeBytes, hbytes_eq]
    refine (stateInterpMon_ownFrag_bupd_update_anyMon (mon := mon)
      (mon' := arm64ExclMonNext Program.pureMem s (execInstPure (.dcZva rt) s) mon)
      (s := s) (s' := execInstPure (.dcZva rt) s)
      (b := fragZvaGranule g • (fragRegs rb • fragPtsToUninit ea g.bytes))
      (b' := fragZvaGranule g • (fragRegs rb • fragPtsTo ea (.own 1) (List.replicate g.bytes 0#8)))
      (fun bf hrel => by
        have hrel_comm : MachineRelProp s
            (fragPtsToUninit ea g.bytes • (fragRegs rb • (fragZvaGranule g • bf))) := by
          have heq : (fragZvaGranule g • (fragRegs rb • fragPtsToUninit ea g.bytes)) • bf =
              fragPtsToUninit ea g.bytes • (fragRegs rb • (fragZvaGranule g • bf)) := by
            calc
              (fragZvaGranule g • (fragRegs rb • fragPtsToUninit ea g.bytes)) • bf
                  = fragZvaGranule g • ((fragRegs rb • fragPtsToUninit ea g.bytes) • bf) :=
                    Iris.ORA.assoc.symm
              _ = fragZvaGranule g • (fragPtsToUninit ea g.bytes • (fragRegs rb • bf)) :=
                    congrArg (fun t : MachineFrag => Iris.ORA.op (fragZvaGranule g) t)
                      (by rw [Iris.ORA.comm (x := fragRegs rb) (y := fragPtsToUninit ea g.bytes)]
                          exact Iris.ORA.assoc.symm)
              _ = (fragZvaGranule g • fragPtsToUninit ea g.bytes) • (fragRegs rb • bf) :=
                    Iris.ORA.assoc
              _ = (fragPtsToUninit ea g.bytes • fragZvaGranule g) • (fragRegs rb • bf) := by
                    rw [Iris.ORA.comm (x := fragZvaGranule g) (y := fragPtsToUninit ea g.bytes)]
              _ = fragPtsToUninit ea g.bytes • (fragZvaGranule g • (fragRegs rb • bf)) :=
                    Iris.ORA.assoc.symm
              _ = fragPtsToUninit ea g.bytes • ((fragZvaGranule g • fragRegs rb) • bf) :=
                    congrArg (fun t : MachineFrag => Iris.ORA.op (fragPtsToUninit ea g.bytes) t)
                      Iris.ORA.assoc
              _ = fragPtsToUninit ea g.bytes • ((fragRegs rb • fragZvaGranule g) • bf) := by
                    rw [Iris.ORA.comm (x := fragZvaGranule g) (y := fragRegs rb)]
              _ = fragPtsToUninit ea g.bytes • (fragRegs rb • (fragZvaGranule g • bf)) :=
                    congrArg (fun t : MachineFrag => Iris.ORA.op (fragPtsToUninit ea g.bytes) t)
                      Iris.ORA.assoc.symm
          rw [← heq]; exact hrel
        have hstep1 := machineRelProp_setMem_writeBytes_uninit
          (newBs := List.replicate g.bytes 0#8) (by simpa [List.length_replicate] using hrel_comm)
        have hstep1' : MachineRelProp (s.setMem (s.mem.writeBytes ea (List.replicate g.bytes 0#8)))
            (fragRegs rb • (fragZvaGranule g • (fragPtsTo ea (.own 1) (List.replicate g.bytes 0#8) • bf))) := by
          have heq : fragPtsTo ea (.own 1) (List.replicate g.bytes 0#8) • (fragRegs rb • (fragZvaGranule g • bf)) =
              fragRegs rb • (fragZvaGranule g • (fragPtsTo ea (.own 1) (List.replicate g.bytes 0#8) • bf)) := by
            calc
              fragPtsTo ea (.own 1) (List.replicate g.bytes 0#8) • (fragRegs rb • (fragZvaGranule g • bf))
                  = (fragPtsTo ea (.own 1) (List.replicate g.bytes 0#8) • fragRegs rb) • (fragZvaGranule g • bf) :=
                    Iris.ORA.assoc
              _ = (fragRegs rb • fragPtsTo ea (.own 1) (List.replicate g.bytes 0#8)) • (fragZvaGranule g • bf) := by
                    rw [Iris.ORA.comm (x := fragPtsTo ea (.own 1) (List.replicate g.bytes 0#8)) (y := fragRegs rb)]
              _ = fragRegs rb • (fragPtsTo ea (.own 1) (List.replicate g.bytes 0#8) • (fragZvaGranule g • bf)) :=
                    Iris.ORA.assoc.symm
              _ = fragRegs rb • ((fragPtsTo ea (.own 1) (List.replicate g.bytes 0#8) • fragZvaGranule g) • bf) :=
                    congrArg (fun t : MachineFrag => Iris.ORA.op (fragRegs rb) t) Iris.ORA.assoc
              _ = fragRegs rb • ((fragZvaGranule g • fragPtsTo ea (.own 1) (List.replicate g.bytes 0#8)) • bf) := by
                    rw [Iris.ORA.comm (x := fragPtsTo ea (.own 1) (List.replicate g.bytes 0#8)) (y := fragZvaGranule g)]
              _ = fragRegs rb • (fragZvaGranule g • (fragPtsTo ea (.own 1) (List.replicate g.bytes 0#8) • bf)) :=
                    congrArg (fun t : MachineFrag => Iris.ORA.op (fragRegs rb) t) Iris.ORA.assoc.symm
          rw [← heq]; exact hstep1
        have hstep2 := machineRelProp_update_regs
          (s := s.setMem (s.mem.writeBytes ea (List.replicate g.bytes 0#8)))
          (s' := execInstPure (.dcZva rt) s) (rb := rb) (rb' := rb)
          (by rw [heval_eq]; exact hrb) (by rw [heval_eq]; rfl) (by rw [heval_eq]; rfl)
          (by rw [heval_eq]; exact ⟨rfl, rfl⟩) (by rw [heval_eq]; rfl) (by rw [heval_eq]; rfl)
          (by rw [heval_eq]; rfl) (by rw [heval_eq]; rfl) (by rw [heval_eq]; rfl)
          (by rw [heval_eq]; rfl) hstep1' (by rw [heval_eq]; rfl) (by rw [heval_eq]; rfl)
          (execInstPure_icache_rank_mono (.dcZva rt) s)
          (by rw [heval_eq]; rfl)
        have heq_out : fragRegs rb • (fragZvaGranule g • (fragPtsTo ea (.own 1) (List.replicate g.bytes 0#8) • bf)) =
            (fragZvaGranule g • (fragRegs rb • fragPtsTo ea (.own 1) (List.replicate g.bytes 0#8))) • bf := by
          calc
            fragRegs rb • (fragZvaGranule g • (fragPtsTo ea (.own 1) (List.replicate g.bytes 0#8) • bf))
                = (fragRegs rb • fragZvaGranule g) • (fragPtsTo ea (.own 1) (List.replicate g.bytes 0#8) • bf) :=
                  Iris.ORA.assoc
            _ = (fragZvaGranule g • fragRegs rb) • (fragPtsTo ea (.own 1) (List.replicate g.bytes 0#8) • bf) := by
                  rw [Iris.ORA.comm (x := fragRegs rb) (y := fragZvaGranule g)]
            _ = fragZvaGranule g • (fragRegs rb • (fragPtsTo ea (.own 1) (List.replicate g.bytes 0#8) • bf)) :=
                  Iris.ORA.assoc.symm
            _ = fragZvaGranule g • ((fragRegs rb • fragPtsTo ea (.own 1) (List.replicate g.bytes 0#8)) • bf) :=
                  congrArg (fun t : MachineFrag => Iris.ORA.op (fragZvaGranule g) t) Iris.ORA.assoc
            _ = (fragZvaGranule g • (fragRegs rb • fragPtsTo ea (.own 1) (List.replicate g.bytes 0#8))) • bf :=
                  Iris.ORA.assoc
        rw [← heq_out]; exact hstep2)
      (fun h => execInstPure_userVaMapped _ h)
      (fun h => by rw [heval_eq]; exact h)
      (hinv := fun h => by rw [heval_eq]; exact h)
      (hmov := fun h => by rw [heval_eq]; exact h)
      (hzva := by rw [heval_eq]; rfl)
      (hcl := by rw [heval_eq]; rfl)
      (hcpu := by rw [heval_eq]; rfl)).trans ?_
    rw [ownFrag_op, ownFrag_op]
    apply Iris.BIUpdate.mono
    refine Iris.BI.exists_intro_trans (pc + 4#64) ?_
    refine pure_sep_intro_l ⟨by rw [heval_eq]; exact hrun, by rw [heval_eq]; simp [CpuState.advancePC, CpuState.storeMem, hpc]⟩ ?_
    exact Iris.BI.sep_mono .rfl (pure_sep_intro_l rfl .rfl)

/-- `DC ZVA, Xt` (`Instr.dcZva rt`) overwriting initialized writable bytes (`ptsTo`), parameterized
    by `fragZvaGranule g`. -/
theorem step_dc_zva_ptsTo_raw {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {word : BitVec 32} {rt : Reg} {rb : MachineRegs} {g : AsmCore.CacheLineSize}
    {oldBs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.dcZva rt))
    (hlen : oldBs.length = g.bytes) :
    let ea := rb.readReg64 rt &&& g.alignMask
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗
      (ownFrag (fragZvaGranule g) ∗ ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo ea (.own 1) oldBs)) ∗
      ((ownFrag (fragZvaGranule g) ∗ ownFrag (fragRegs rb) ∗
        ownFrag (fragPtsTo ea (.own 1) (List.replicate g.bytes 0#8))) -∗
          ExecAtRaw onExit (pc + 4#64))) ⊢
      ExecAtRaw onExit pc := by
  intro ea
  have huninit :
      ownFrag (fragPtsTo ea (.own 1) oldBs) ⊢ |==> ownFrag (fragPtsToUninit ea g.bytes) := by
    rw [← hlen]
    exact ownFrag_fragPtsTo_uninit_of_full ea oldBs
  have hinner1 :
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo ea (.own 1) oldBs)) ⊢
      iprop(|==> (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsToUninit ea g.bytes))) :=
    (Iris.BI.sep_mono .rfl huninit).trans
      (Iris.BI.sep_symm.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_symm)))
  have hinner :
      iprop(ownFrag (fragZvaGranule g) ∗ ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo ea (.own 1) oldBs)) ⊢
      iprop(|==> (ownFrag (fragZvaGranule g) ∗ ownFrag (fragRegs rb) ∗ ownFrag (fragPtsToUninit ea g.bytes))) :=
    (Iris.BI.sep_mono .rfl hinner1).trans
      (Iris.BI.sep_symm.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_symm)))
  have hmid :
      iprop((ownFrag (fragZvaGranule g) ∗ ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo ea (.own 1) oldBs)) ∗
        ((ownFrag (fragZvaGranule g) ∗ ownFrag (fragRegs rb) ∗
          ownFrag (fragPtsTo ea (.own 1) (List.replicate g.bytes 0#8))) -∗
            ExecAtRaw onExit (pc + 4#64))) ⊢
      iprop(|==> ((ownFrag (fragZvaGranule g) ∗ ownFrag (fragRegs rb) ∗ ownFrag (fragPtsToUninit ea g.bytes)) ∗
        ((ownFrag (fragZvaGranule g) ∗ ownFrag (fragRegs rb) ∗
          ownFrag (fragPtsTo ea (.own 1) (List.replicate g.bytes 0#8))) -∗
            ExecAtRaw onExit (pc + 4#64)))) :=
    (Iris.BI.sep_mono hinner .rfl).trans Iris.BIUpdate.frame_right
  refine ((Iris.BI.sep_mono .rfl hmid).trans
    (Iris.BI.sep_symm.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_symm)))).trans
    ((Iris.BIUpdate.mono (step_dc_zva_uninit_raw halign hdec)).trans bupd_execAtRaw)


theorem ownFrag_fragCodeAt_to_fragPtsTo_discard (addr : BitVec 64) (bs : List (BitVec 8)) :
    ownFrag (fragCodeAt addr bs) ⊢ |==> ownFrag (fragPtsTo addr .discard bs) :=
  ownFragCore_fragCodeAt_to_fragPtsTo_discard arm64LinuxCpuView RegWidth addr bs

/-! ## `SVC #0` Linux AArch64 Syscall Step Soundness (`ExecAtRaw`) -/

theorem traceStreamBytes_append (st : OutputStream) (t1 t2 : List TraceEvent) :
    ProcessOutcome.traceStreamBytes st (t1 ++ t2) =
      ProcessOutcome.traceStreamBytes st t1 ++ ProcessOutcome.traceStreamBytes st t2 :=
  traceStreamBytes_append_core st t1 t2

theorem traceStreamBytes_ofBytes_self (st : OutputStream) (bs : List (BitVec 8)) :
    ProcessOutcome.traceStreamBytes st (TraceEvent.ofBytes st bs) = bs :=
  traceStreamBytes_ofBytes_self_core st bs

theorem traceStreamBytes_ofBytes_ne {st1 st2 : OutputStream} (hne : (st2 == st1) = false)
    (bs : List (BitVec 8)) :
    ProcessOutcome.traceStreamBytes st1 (TraceEvent.ofBytes st2 bs) = [] :=
  traceStreamBytes_ofBytes_ne_core hne bs

/-- `SYS_exit` (`93`) and `SYS_exit_group` (`94`) terminate execution immediately with
    `ProcessOutcome.ofState rb.x0 s`. -/
theorem step_sys_exit {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {rb : MachineRegs}
    {outBytes errBytes : List (BitVec 8)} {dq : Iris.DFrac} {entries : FsPath → Option FsEntry}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_EXIT ∨ rb.x8 = SYS_EXIT_GROUP)
    (hexit : ∀ fs : FsState, fs.entries = entries →
      onExit { exitCode := rb.x0 &&& 0xff#64, signal := none, stdout := outBytes, stderr := errBytes, fs := fs }) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 svc0Word)) ∗
      ownFrag (fragRegs rb) ∗
      ownFrag (fragStdout outBytes) ∗
      ownFrag (fragStderr errBytes) ∗
      ownFrag (fragFsEntries dq entries)) ⊢
      ExecAtRaw onExit pc := by
  apply execAtRaw_of_safeRunMon
  refine Iris.BI.forall_intro fun mon => Iris.BI.forall_intro fun s => ?_
  apply Iris.BI.wand_intro
  apply Iris.BI.wand_intro
  have hcomb :
      iprop(((ownFrag (fragCodeAt pc (leBytes32 svc0Word)) ∗
        ownFrag (fragRegs rb) ∗
        ownFrag (fragStdout outBytes) ∗
        ownFrag (fragStderr errBytes) ∗
        ownFrag (fragFsEntries dq entries)) ∗
        ⌜s.status = .Running ∧ s.pc = pc⌝) ∗ StateInterpMon mon s) ⊢
      iprop(⌜s.status = .Running ∧ s.pc = pc⌝ ∗
        (StateInterpMon mon s ∗ ownFrag (fragCodeAt pc (leBytes32 svc0Word) •
          (fragRegs rb • (fragStdout outBytes • (fragStderr errBytes • fragFsEntries dq entries)))))) := by
    rw [ownFrag_op, ownFrag_op, ownFrag_op, ownFrag_op]
    refine (Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans ?_
    refine Iris.BI.sep_assoc.mp.trans ?_
    exact Iris.BI.sep_mono .rfl Iris.BI.sep_symm
  refine hcomb.trans ?_
  refine pure_sep_elim_l fun ⟨hrun, hpc⟩ => ?_
  refine (stateInterpOomMon_ownFrag_rel_va_sig_inv_mon_hw false mon s _).trans ?_
  refine (Iris.BI.pure_mono (PROP := Iris.UPred WorldUR) ?_).trans Iris.BIUpdate.intro
  rintro ⟨_, _, ⟨_, hmov⟩, hrel, _, _⟩
  -- Extract fetchMem, rb, outBytes, errBytes, entries
  have hr_code : MachineRelProp s (fragCodeAt pc (leBytes32 svc0Word)) :=
    machineRelProp_mono hrel ⟨_, rfl⟩
  have hrest1 : MachineRelProp s (fragRegs rb • (fragStdout outBytes • (fragStderr errBytes • fragFsEntries dq entries))) :=
    machineRelProp_mono hrel ⟨_, Iris.ORA.comm⟩
  have hrb : MachineRegs.ofState s = rb :=
    (exclOptRel_op_some_frame_none hrest1.1).2
  have hrest2 : MachineRelProp s (fragStdout outBytes • (fragStderr errBytes • fragFsEntries dq entries)) :=
    machineRelProp_mono hrest1 ⟨_, Iris.ORA.comm⟩
  have hout : ProcessOutcome.traceStreamBytes .stdout s.trace = outBytes :=
    (exclOptRel_op_some_frame_none (fragStdout outBytes • (fragStderr errBytes • fragFsEntries dq entries) |> fun _ => hrest2.2.2.2.2.2.2.2.2.2.2.1)).2.2.2
  have hrest3 : MachineRelProp s (fragStderr errBytes • fragFsEntries dq entries) :=
    machineRelProp_mono hrest2 ⟨_, Iris.ORA.comm⟩
  have herr : ProcessOutcome.traceStreamBytes .stderr s.trace = errBytes :=
    (exclOptRel_op_some_frame_none hrest3.2.2.2.2.2.2.2.2.2.2.2.1).2.2.2
  have hrest4 : MachineRelProp s (fragFsEntries dq entries) :=
    machineRelProp_mono hrest3 ⟨_, Iris.ORA.comm⟩
  have hent : s.fs.entries = entries := by
    rcases hrest4 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hr_fs4, _⟩
    obtain ⟨_, v, hag, hrelv⟩ := hr_fs4
    cases Iris.toAgree.inj (Iris.OFE.Dist.of_eq (n := 0) hag)
    exact hrelv.1
  have hfetch : Program.pureMem.fetchState s = some (.system false 0#16) :=
    fetchState_of_fragCodeAt_word (bf := Iris.UORA.unit) hpc halign decode_svc0Word (by
      rw [Iris.ORA.comm, Iris.UORA.unit_left_id]
      exact hr_code)
  have hx8 : s.readReg64 Reg.x8 = rb.x8 := by rw [← hrb]; rfl
  have hx0 : s.readReg64 Reg.x0 = rb.x0 := by rw [← hrb]; rfl
  have hstd : ∀ sRaw, Syscall.standard s sRaw → sRaw = s.setStatus (.Exited (rb.x0 &&& 0xff#64)) := by
    intro sRaw hrel
    have hd : Syscall.standard s sRaw ↔ sRaw = execExit s := by
      unfold Syscall.standard Syscall.dispatch
      rcases hnr with h | h <;> (rw [hx8, h]; rfl)
    rw [hd.mp hrel, execExit, AsmCore.execExit]; dsimp only; rw [hx0]; rfl
  refine SafeRunMonCore.step hrun (by simp [arm64ExclMonReady, hfetch]) (step_pureMem_exists_of_running hrun) fun s' hstep => ?_
  obtain ⟨sRaw, sve', hsRaw, _, _, rfl⟩ := (step_pureMem_svc_iff hrun hfetch hmov).mp hstep
  have hsRaw_eq : sRaw = s.setStatus (.Exited (rb.x0 &&& 0xff#64)) := hstd sRaw hsRaw
  have hwrap : wrapSvcState s sRaw = { s.setStatus (.Exited (rb.x0 &&& 0xff#64)) with exclMon := none } := by
    rw [hsRaw_eq]
    exact wrapSvcState_eq_of_preserves_frozen (fun _ _ => rfl) rfl
  rw [hwrap]
  refine SafeRunMonCore.exited rfl ?_
  show onExit (ProcessOutcome.ofState (rb.x0 &&& 0xff#64) { { s.setStatus (.Exited (rb.x0 &&& 0xff#64)) with exclMon := none } with sve := sve' })
  have htr : ({ { s.setStatus (.Exited (rb.x0 &&& 0xff#64)) with exclMon := none } with sve := sve' } : State).trace = s.trace := rfl
  have hfs : ({ { s.setStatus (.Exited (rb.x0 &&& 0xff#64)) with exclMon := none } with sve := sve' } : State).fs = s.fs := rfl
  simp only [ProcessOutcome.ofState, htr, hfs, hout, herr]
  exact hexit s.fs hent

/-- `SYS_exit` / `SYS_exit_group` witnessing the full inode-backed filesystem tree via
    `fragFsTree dq tree` (works at any `dq`, including `.discard`). -/
theorem step_sys_exit_tree {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {rb : MachineRegs}
    {outBytes errBytes : List (BitVec 8)} {dq : Iris.DFrac} {tree : FsTree}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_EXIT ∨ rb.x8 = SYS_EXIT_GROUP)
    (hexit : ∀ fs : FsState, fs.tree = tree →
      onExit { exitCode := rb.x0 &&& 0xff#64, signal := none, stdout := outBytes, stderr := errBytes, fs := fs }) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 svc0Word)) ∗
      ownFrag (fragRegs rb) ∗
      ownFrag (fragStdout outBytes) ∗
      ownFrag (fragStderr errBytes) ∗
      ownFrag (fragFsTree dq tree)) ⊢
      ExecAtRaw onExit pc := by
  apply execAtRaw_of_safeRunMon
  refine Iris.BI.forall_intro fun mon => Iris.BI.forall_intro fun s => ?_
  apply Iris.BI.wand_intro
  apply Iris.BI.wand_intro
  have hcomb :
      iprop(((ownFrag (fragCodeAt pc (leBytes32 svc0Word)) ∗
        ownFrag (fragRegs rb) ∗
        ownFrag (fragStdout outBytes) ∗
        ownFrag (fragStderr errBytes) ∗
        ownFrag (fragFsTree dq tree)) ∗
        ⌜s.status = .Running ∧ s.pc = pc⌝) ∗ StateInterpMon mon s) ⊢
      iprop(⌜s.status = .Running ∧ s.pc = pc⌝ ∗
        (StateInterpMon mon s ∗ ownFrag (fragCodeAt pc (leBytes32 svc0Word) •
          (fragRegs rb • (fragStdout outBytes • (fragStderr errBytes • fragFsTree dq tree)))))) := by
    rw [ownFrag_op, ownFrag_op, ownFrag_op, ownFrag_op]
    refine (Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans ?_
    refine Iris.BI.sep_assoc.mp.trans ?_
    exact Iris.BI.sep_mono .rfl Iris.BI.sep_symm
  refine hcomb.trans ?_
  refine pure_sep_elim_l fun ⟨hrun, hpc⟩ => ?_
  refine (stateInterpOomMon_ownFrag_rel_va_sig_inv_mon_hw false mon s _).trans ?_
  refine (Iris.BI.pure_mono (PROP := Iris.UPred WorldUR) ?_).trans Iris.BIUpdate.intro
  rintro ⟨_, _, ⟨_, hmov⟩, hrel, _, _⟩
  have hr_code : MachineRelProp s (fragCodeAt pc (leBytes32 svc0Word)) :=
    machineRelProp_mono hrel ⟨_, rfl⟩
  have hrest1 : MachineRelProp s (fragRegs rb • (fragStdout outBytes • (fragStderr errBytes • fragFsTree dq tree))) :=
    machineRelProp_mono hrel ⟨_, Iris.ORA.comm⟩
  have hrb : MachineRegs.ofState s = rb :=
    (exclOptRel_op_some_frame_none hrest1.1).2
  have hrest2 : MachineRelProp s (fragStdout outBytes • (fragStderr errBytes • fragFsTree dq tree)) :=
    machineRelProp_mono hrest1 ⟨_, Iris.ORA.comm⟩
  have hout : ProcessOutcome.traceStreamBytes .stdout s.trace = outBytes :=
    (exclOptRel_op_some_frame_none (fragStdout outBytes • (fragStderr errBytes • fragFsTree dq tree) |> fun _ => hrest2.2.2.2.2.2.2.2.2.2.2.1)).2.2.2
  have hrest3 : MachineRelProp s (fragStderr errBytes • fragFsTree dq tree) :=
    machineRelProp_mono hrest2 ⟨_, Iris.ORA.comm⟩
  have herr : ProcessOutcome.traceStreamBytes .stderr s.trace = errBytes :=
    (exclOptRel_op_some_frame_none hrest3.2.2.2.2.2.2.2.2.2.2.2.1).2.2.2
  have hrest4 : MachineRelProp s (fragFsTree dq tree) :=
    machineRelProp_mono hrest3 ⟨_, Iris.ORA.comm⟩
  have htree : s.fs.tree = tree := by
    rcases hrest4 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hr_fs4, _⟩
    obtain ⟨_, v, hag, hrelv⟩ := hr_fs4
    cases Iris.toAgree.inj (Iris.OFE.Dist.of_eq (n := 0) hag)
    exact hrelv.1
  have hfetch : Program.pureMem.fetchState s = some (.system false 0#16) :=
    fetchState_of_fragCodeAt_word (bf := Iris.UORA.unit) hpc halign decode_svc0Word (by
      rw [Iris.ORA.comm, Iris.UORA.unit_left_id]
      exact hr_code)
  have hx8 : s.readReg64 Reg.x8 = rb.x8 := by rw [← hrb]; rfl
  have hx0 : s.readReg64 Reg.x0 = rb.x0 := by rw [← hrb]; rfl
  have hstd : ∀ sRaw, Syscall.standard s sRaw → sRaw = s.setStatus (.Exited (rb.x0 &&& 0xff#64)) := by
    intro sRaw hrel
    have hd : Syscall.standard s sRaw ↔ sRaw = execExit s := by
      unfold Syscall.standard Syscall.dispatch
      rcases hnr with h | h <;> (rw [hx8, h]; rfl)
    rw [hd.mp hrel, execExit, AsmCore.execExit]; dsimp only; rw [hx0]; rfl
  refine SafeRunMonCore.step hrun (by simp [arm64ExclMonReady, hfetch]) (step_pureMem_exists_of_running hrun) fun s' hstep => ?_
  obtain ⟨sRaw, sve', hsRaw, _, _, rfl⟩ := (step_pureMem_svc_iff hrun hfetch hmov).mp hstep
  have hsRaw_eq : sRaw = s.setStatus (.Exited (rb.x0 &&& 0xff#64)) := hstd sRaw hsRaw
  have hwrap : wrapSvcState s sRaw = { s.setStatus (.Exited (rb.x0 &&& 0xff#64)) with exclMon := none } := by
    rw [hsRaw_eq]
    exact wrapSvcState_eq_of_preserves_frozen (fun _ _ => rfl) rfl
  rw [hwrap]
  refine SafeRunMonCore.exited rfl ?_
  show onExit (ProcessOutcome.ofState (rb.x0 &&& 0xff#64) { { s.setStatus (.Exited (rb.x0 &&& 0xff#64)) with exclMon := none } with sve := sve' })
  have htr : ({ { s.setStatus (.Exited (rb.x0 &&& 0xff#64)) with exclMon := none } with sve := sve' } : State).trace = s.trace := rfl
  have hfs : ({ { s.setStatus (.Exited (rb.x0 &&& 0xff#64)) with exclMon := none } with sve := sve' } : State).fs = s.fs := rfl
  simp only [ProcessOutcome.ofState, htr, hfs, hout, herr]
  exact hexit s.fs htree

/-- `SYS_tkill` (`130`, `tid = 1, sig = SIGABRT`) or `SYS_tgkill` (`131`, `tgid = 1, tid = 1,
    sig = SIGABRT`) with unblocked `SIGABRT` (`(mask &&& SIGABRT_BIT) = 0#64`) and `SIG_DFL`
    disposition terminates execution immediately with `.Signaled 6#7` (`exitCode = 134#64`,
    `signal = some 6`). -/
theorem step_sys_tkill_sigabrt_deliver {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {acts : BitVec 32 → SigAction} {mask : BitVec 64}
    {outBytes errBytes : List (BitVec 8)} {dq : Iris.DFrac} {entries : FsPath → Option FsEntry}
    (halign : pc.toNat % 4 = 0)
    (hnr : (rb.x8 = SYS_TKILL ∧ rb.x0.truncate 32 = 1#32 ∧ rb.x1.truncate 32 = LINUX_SIGABRT) ∨
           (rb.x8 = SYS_TGKILL ∧ rb.x0.truncate 32 = 1#32 ∧ rb.x1.truncate 32 = 1#32 ∧
             rb.x2.truncate 32 = LINUX_SIGABRT))
    (hdfl : (acts LINUX_SIGABRT).handler = SIG_DFL)
    (hunblk : (mask &&& SIGABRT_BIT) = 0#64)
    (hexit : ∀ fs : FsState, fs.entries = entries →
      onExit { exitCode := 134#64, signal := some 6, stdout := outBytes, stderr := errBytes, fs := fs }) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 svc0Word)) ∗
      ownFrag (fragRegs rb) ∗
      ownFrag (fragSigActions acts) ∗
      ownFrag (fragSigMask mask) ∗
      ownFrag (fragStdout outBytes) ∗
      ownFrag (fragStderr errBytes) ∗
      ownFrag (fragFsEntries dq entries)) ⊢
      ExecAtRaw onExit pc := by
  apply execAtRaw_of_safeRunMon
  refine Iris.BI.forall_intro fun mon => Iris.BI.forall_intro fun s => ?_
  apply Iris.BI.wand_intro
  apply Iris.BI.wand_intro
  have hcomb :
      iprop(((ownFrag (fragCodeAt pc (leBytes32 svc0Word)) ∗
        ownFrag (fragRegs rb) ∗
        ownFrag (fragSigActions acts) ∗
        ownFrag (fragSigMask mask) ∗
        ownFrag (fragStdout outBytes) ∗
        ownFrag (fragStderr errBytes) ∗
        ownFrag (fragFsEntries dq entries)) ∗
        ⌜s.status = .Running ∧ s.pc = pc⌝) ∗ StateInterpMon mon s) ⊢
      iprop(⌜s.status = .Running ∧ s.pc = pc⌝ ∗
        (StateInterpMon mon s ∗ ownFrag (fragCodeAt pc (leBytes32 svc0Word) •
          (fragRegs rb • (fragSigActions acts • (fragSigMask mask •
            (fragStdout outBytes • (fragStderr errBytes • fragFsEntries dq entries)))))))) := by
    rw [ownFrag_op, ownFrag_op, ownFrag_op, ownFrag_op, ownFrag_op, ownFrag_op]
    refine (Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans ?_
    refine Iris.BI.sep_assoc.mp.trans ?_
    exact Iris.BI.sep_mono .rfl Iris.BI.sep_symm
  refine hcomb.trans ?_
  refine pure_sep_elim_l fun ⟨hrun, hpc⟩ => ?_
  refine (stateInterpOomMon_ownFrag_rel_va_sig_inv_mon_hw false mon s _).trans ?_
  refine (Iris.BI.pure_mono (PROP := Iris.UPred WorldUR) ?_).trans Iris.BIUpdate.intro
  rintro ⟨_, _, ⟨_, hmov⟩, hrel, _, _⟩
  have hr_code : MachineRelProp s (fragCodeAt pc (leBytes32 svc0Word)) :=
    machineRelProp_mono hrel ⟨_, rfl⟩
  have hrest1 := machineRelProp_mono hrel ⟨_, Iris.ORA.comm⟩
  have hrb : MachineRegs.ofState s = rb := (exclOptRel_op_some_frame_none hrest1.1).2
  have hrest2 := machineRelProp_mono hrest1 ⟨_, Iris.ORA.comm⟩
  have hr_sa : MachineRelProp s (fragSigActions acts) := machineRelProp_mono hrest2 ⟨_, rfl⟩
  have hacts : s.sigActions = acts := hr_sa.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrest3 := machineRelProp_mono hrest2 ⟨_, Iris.ORA.comm⟩
  have hr_sm : MachineRelProp s (fragSigMask mask) := machineRelProp_mono hrest3 ⟨_, rfl⟩
  have hmask : s.sigMask = mask := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsm0, _⟩ := hr_sm
    exact hsm0
  have hrest4 := machineRelProp_mono hrest3 ⟨_, Iris.ORA.comm⟩
  have hr_so : MachineRelProp s (fragStdout outBytes) := machineRelProp_mono hrest4 ⟨_, rfl⟩
  have hout : ProcessOutcome.traceStreamBytes .stdout s.trace = outBytes :=
    hr_so.2.2.2.2.2.2.2.2.2.2.1.2.2
  have hrest5 := machineRelProp_mono hrest4 ⟨_, Iris.ORA.comm⟩
  have hr_se : MachineRelProp s (fragStderr errBytes) := machineRelProp_mono hrest5 ⟨_, rfl⟩
  have herr : ProcessOutcome.traceStreamBytes .stderr s.trace = errBytes :=
    hr_se.2.2.2.2.2.2.2.2.2.2.2.1.2.2
  have hr_fs : MachineRelProp s (fragFsEntries dq entries) := machineRelProp_mono hrest5 ⟨_, Iris.ORA.comm⟩
  have hent : s.fs.entries = entries := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hr_fs4, _⟩ := hr_fs
    obtain ⟨_, v, hag, hrelv⟩ := hr_fs4
    cases Iris.toAgree.inj (Iris.OFE.Dist.of_eq (n := 0) hag)
    exact hrelv.1
  have hfetch : Program.pureMem.fetchState s = some (.system false 0#16) :=
    fetchState_of_fragCodeAt_word (bf := Iris.UORA.unit) hpc halign decode_svc0Word (by
      rw [Iris.ORA.comm, Iris.UORA.unit_left_id]
      exact hr_code)
  have hx8 : s.readReg64 Reg.x8 = rb.x8 := by rw [← hrb]; rfl
  have hx0_32 : s.readReg32 Reg.x0 = rb.x0.truncate 32 := by
    have hx0 : s.readReg64 Reg.x0 = rb.x0 := by rw [← hrb]; rfl
    change (s.readReg64 Reg.x0).truncate 32 = _; rw [hx0]
  have hx1_32 : s.readReg32 Reg.x1 = rb.x1.truncate 32 := by
    have hx1 : s.readReg64 Reg.x1 = rb.x1 := by rw [← hrb]; rfl
    change (s.readReg64 Reg.x1).truncate 32 = _; rw [hx1]
  have hx2_32 : s.readReg32 Reg.x2 = rb.x2.truncate 32 := by
    have hx2 : s.readReg64 Reg.x2 = rb.x2 := by rw [← hrb]; rfl
    change (s.readReg64 Reg.x2).truncate 32 = _; rw [hx2]
  have hdisp : (s.getSigAction LINUX_SIGABRT).handler = SIG_DFL := by
    change (s.sigActions LINUX_SIGABRT).handler = SIG_DFL
    rw [hacts, hdfl]
  have hstd : ∀ sRaw, Syscall.standard s sRaw → sRaw = s.setStatus (.Signaled 6#7) := by
    intro sRaw hrel
    rcases hnr with ⟨hn, htid, hsig⟩ | ⟨hn, htgid, htid, hsig⟩
    · have hd : Syscall.standard s sRaw ↔ sRaw = execTkill s := by
        unfold Syscall.standard Syscall.dispatch
        rw [hx8, hn]; rfl
      rw [hd.mp hrel]
      unfold execTkill AsmCore.execTkill
      dsimp only []
      dsimp only [CpuState.readReg32, CpuState.sigMask] at hx0_32 hx1_32 hmask
      have hdisp' : (s.os.getSigAction LINUX_SIGABRT).handler = SIG_DFL := hdisp
      rw [hx0_32, hx1_32, htid, hsig, hmask, show SIGABRT_MASK = SIGABRT_BIT from rfl, hunblk, hdisp']
      rfl
    · have hd : Syscall.standard s sRaw ↔ sRaw = execTgkill s := by
        unfold Syscall.standard Syscall.dispatch
        rw [hx8, hn]; rfl
      rw [hd.mp hrel]
      unfold execTgkill AsmCore.execTgkill
      dsimp only
      dsimp only [CpuState.readReg32, CpuState.sigMask] at hx0_32 hx1_32 hx2_32 hmask
      have hdisp' : (s.os.getSigAction LINUX_SIGABRT).handler = SIG_DFL := hdisp
      rw [hx0_32, hx1_32, hx2_32, htgid, htid, hsig, hmask, show SIGABRT_MASK = SIGABRT_BIT from rfl, hunblk, hdisp']
      rfl
  refine SafeRunMonCore.step hrun (by simp [arm64ExclMonReady, hfetch]) (step_pureMem_exists_of_running hrun) fun s' hstep => ?_
  obtain ⟨sRaw, sve', hsRaw, _, _, rfl⟩ := (step_pureMem_svc_iff hrun hfetch hmov).mp hstep
  have hsRaw_eq : sRaw = s.setStatus (.Signaled 6#7) := hstd sRaw hsRaw
  have hwrap : wrapSvcState s sRaw = { s.setStatus (.Signaled 6#7) with exclMon := none } := by
    rw [hsRaw_eq]
    exact wrapSvcState_eq_of_preserves_frozen (fun _ _ => rfl) rfl
  rw [hwrap]
  refine SafeRunMonCore.signaled rfl ?_
  show onExit (ProcessOutcome.ofSignal 6#7 { { s.setStatus (.Signaled 6#7) with exclMon := none } with sve := sve' })
  have htr : ({ { s.setStatus (.Signaled 6#7) with exclMon := none } with sve := sve' } : State).trace = s.trace := rfl
  have hfs : ({ { s.setStatus (.Signaled 6#7) with exclMon := none } with sve := sve' } : State).fs = s.fs := rfl
  simp only [ProcessOutcome.ofSignal, htr, hfs, hout, herr]
  exact hexit s.fs hent

/-- `SYS_set_tid_address` (`96`), `SYS_getpid` (`172`), and `SYS_gettid` (`178`) return
    `SIM_TID = 1` in `X0` without touching memory, TLS, or file descriptors. -/
theorem step_sys_tid {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_SET_TID_ADDRESS ∨ rb.x8 = SYS_GETPID ∨ rb.x8 = SYS_GETTID) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 svc0Word)) ∗
      ownFrag (fragRegs rb) ∗
      (ownFrag (fragRegs { rb with x0 := SIM_TID }) -∗ ExecAtRaw onExit (pc + 4#64))) ⊢
      ExecAtRaw onExit pc := by
  have h := step_exec_det_svc_raw (onExit := onExit) (pc := pc)
    (P := ownFrag (fragRegs rb))
    (Q := fun pc' => iprop(⌜pc' = pc + 4#64⌝ ∗ ownFrag (fragRegs { rb with x0 := SIM_TID })))
    halign ?_
  · exact (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl cont_eq_elim)).trans h
  · intro mon s hrun hpc
    have hdrop :
        iprop(StateInterpMon mon s ∗ ownFrag (fragCodeAt pc (leBytes32 svc0Word)) ∗ ownFrag (fragRegs rb)) ⊢
        iprop(StateInterpMon mon s ∗ ownFrag (fragRegs rb)) :=
      Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right
    refine hdrop.trans ?_
    refine (assert_pure_l (stateInterpMon_ownFrag_rel mon s (fragRegs rb))).trans ?_
    refine pure_sep_elim_l fun hrel0 => ?_
    have hrb : MachineRegs.ofState s = rb := hrel0.1
    have hx8 : s.readReg64 Reg.x8 = rb.x8 := by rw [← hrb]; rfl
    let s_raw := (s.writeReg64 Reg.x0 SIM_TID).advancePC
    let s_post := { s_raw with exclMon := none }
    have hdet : ∀ sRaw, Syscall.standard s sRaw → wrapSvcState s sRaw = s_post := by
      intro sRaw hsRaw
      have hsRaw_eq : sRaw = s_raw := by
        unfold Syscall.standard Syscall.dispatch at hsRaw
        rcases hnr with h | h | h <;> (rw [hx8, h] at hsRaw; exact hsRaw)
      rw [hsRaw_eq]
      exact wrapSvcState_eq_of_preserves_frozen (fun _ _ => rfl) rfl
    refine Iris.BI.exists_intro_trans s_post (pure_sep_intro_l hdet ?_)
    refine (stateInterpMon_ownFrag_bupd_update_anyMon (mon := mon) (mon' := false) (s := s) (s' := s_post)
      (b := fragRegs rb) (b' := fragRegs { rb with x0 := SIM_TID }) (fun bf hrel => by
        refine machineRelProp_update_regs (s := s) (s' := s_post) ?_ rfl rfl ⟨rfl, rfl⟩ rfl rfl rfl rfl rfl rfl hrel rfl rfl
        show MachineRegs.ofState s_raw = _
        simp only [s_raw, MachineRegs.ofState_advancePC, MachineRegs.ofState_writeReg64, hrb]; rfl)
      (fun h => h)
      (fun h => h)).trans ?_
    apply Iris.BIUpdate.mono
    refine Iris.BI.exists_intro_trans (pc + 4#64) ?_
    refine pure_sep_intro_l ⟨hrun, by simp [s_post, s_raw, CpuState.advancePC, CpuState.writeReg64, hpc]⟩ ?_
    exact Iris.BI.sep_mono .rfl (pure_sep_intro_l rfl .rfl)

/-- `SYS_futex` (`98`) with `op = FUTEX_WAKE_PRIVATE` (`129 = FUTEX_WAKE ||| FUTEX_PRIVATE_FLAG`)
    on a 4-byte-aligned user address (`uaddr + 4 ≤ USER_VA_LIMIT`) returns `0` (`0` threads woken
    in single-threaded execution) without touching memory, TLS, or file descriptors. -/
theorem step_sys_futex_wake_private {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_FUTEX)
    (hop : rb.x1.truncate 32 = FUTEX_WAKE_PRIVATE)
    (haddr_align : rb.x0.toNat % 4 = 0)
    (haddr_va : rb.x0.toNat + 4 ≤ USER_VA_LIMIT := by omega) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 svc0Word)) ∗
      ownFrag (fragRegs rb) ∗
      (ownFrag (fragRegs { rb with x0 := 0#64 }) -∗ ExecAtRaw onExit (pc + 4#64))) ⊢
      ExecAtRaw onExit pc := by
  have h := step_exec_det_svc_raw (onExit := onExit) (pc := pc)
    (P := ownFrag (fragRegs rb))
    (Q := fun pc' => iprop(⌜pc' = pc + 4#64⌝ ∗ ownFrag (fragRegs { rb with x0 := 0#64 })))
    halign ?_
  · exact (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl cont_eq_elim)).trans h
  · intro mon s hrun hpc
    have hdrop :
        iprop(StateInterpMon mon s ∗ ownFrag (fragCodeAt pc (leBytes32 svc0Word)) ∗ ownFrag (fragRegs rb)) ⊢
        iprop(StateInterpMon mon s ∗ ownFrag (fragRegs rb)) :=
      Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right
    refine hdrop.trans ?_
    refine (assert_pure_l (stateInterpMon_ownFrag_rel mon s (fragRegs rb))).trans ?_
    refine pure_sep_elim_l fun hrel0 => ?_
    have hrb : MachineRegs.ofState s = rb := hrel0.1
    have hx0 : s.readReg64 Reg.x0 = rb.x0 := by rw [← hrb]; rfl
    have hx1 : s.readReg64 Reg.x1 = rb.x1 := by rw [← hrb]; rfl
    have hx8 : s.readReg64 Reg.x8 = rb.x8 := by rw [← hrb]; rfl
    let s_raw := (s.writeReg64 Reg.x0 0#64).advancePC
    let s_post := { s_raw with exclMon := none }
    have hdet : ∀ sRaw, Syscall.standard s sRaw → wrapSvcState s sRaw = s_post := by
      intro sRaw hsRaw
      have hd : Syscall.standard s sRaw ↔ sRaw = execFutex s := by
        unfold Syscall.standard Syscall.dispatch
        rw [hx8, hnr]; rfl
      have hsRaw_eq : sRaw = s_raw := by
        rw [hd.mp hsRaw]
        have hva : ¬ (281474976710652 < rb.x0.toNat) := by
          unfold USER_VA_LIMIT at haddr_va; omega
        unfold execFutex liftHandler AsmCore.execFutex applySyscallResult arm64Abi arm64Args
        simp [s_raw, hx0, hx1, hop, FUTEX_WAKE_PRIVATE, FUTEX_WAKE, FUTEX_PRIVATE_FLAG,
          haddr_align, hva, AsmCore.SyscallResult.retVal, USER_VA_LIMIT,
          CpuState.writeReg64, CpuState.advancePC]
      rw [hsRaw_eq]
      exact wrapSvcState_eq_of_preserves_frozen (fun _ _ => rfl) rfl
    refine Iris.BI.exists_intro_trans s_post (pure_sep_intro_l hdet ?_)
    refine (stateInterpMon_ownFrag_bupd_update_anyMon (mon := mon) (mon' := false) (s := s) (s' := s_post)
      (b := fragRegs rb) (b' := fragRegs { rb with x0 := 0#64 }) (fun bf hrel => by
        refine machineRelProp_update_regs (s := s) (s' := s_post) ?_ rfl rfl ⟨rfl, rfl⟩ rfl rfl rfl rfl rfl rfl hrel rfl rfl
        show MachineRegs.ofState s_raw = { rb with x0 := 0#64 }
        simp only [s_raw, MachineRegs.ofState_advancePC, MachineRegs.ofState_writeReg64, hrb]; rfl)
      (fun h => h)
      (fun h => h)).trans ?_
    apply Iris.BIUpdate.mono
    refine Iris.BI.exists_intro_trans (pc + 4#64) ?_
    refine pure_sep_intro_l ⟨hrun, by simp [s_post, s_raw, CpuState.advancePC, CpuState.writeReg64, hpc]⟩ ?_
    exact Iris.BI.sep_mono .rfl (pure_sep_intro_l rfl .rfl)

private theorem allPerm_prefix {m : Memory} {p : Option Perm → Bool} {addr : BitVec 64} {k n : Nat}
    (hk : k ≤ n) (h : m.allPerm p addr n = true) :
    m.allPerm p addr k = true := by
  induction k generalizing addr n with
  | zero => rfl
  | succ k' ih =>
    cases n with
    | zero => omega
    | succ n' =>
      simp only [Mem.allPerm, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, ih (by omega) h.2⟩

private theorem allMetaReadable_prefix {m : Memory} {addr : BitVec 64} {k n : Nat}
    (hk : k ≤ n) (h : m.allMetaReadable addr n = true) :
    m.allMetaReadable addr k = true := by
  induction k generalizing addr n with
  | zero => rfl
  | succ k' ih =>
    cases n with
    | zero => omega
    | succ n' =>
      simp only [Mem.allMetaReadable, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, ih (by omega) h.2⟩

private theorem canRead_prefix {m : Memory} {addr : BitVec 64} {k n : Nat}
    (hk : k ≤ n) (hcr : m.canRead addr n = true) :
    m.canRead addr k = true := by
  simp only [Mem.canRead, Bool.and_eq_true] at hcr ⊢
  exact ⟨allPerm_prefix hk hcr.1, allMetaReadable_prefix hk hcr.2⟩

private theorem readBytes_take_of_le (m : Memory) :
    ∀ (addr : BitVec 64) (k m0 : Nat), k ≤ m0 → m.readBytes addr k = (m.readBytes addr m0).take k
  | _, 0, _, _ => rfl
  | _, _ + 1, 0, h => by omega
  | addr, k + 1, m0 + 1, h =>
    congrArg (m.read8 addr :: ·) (readBytes_take_of_le m (addr + 1#64) k m0 (by omega))

/-- `SYS_write` (`64`) on `stdout` (`W0 = 1`), clamped to `MAX_RW_COUNT`. -/
private theorem appendTrace_nil (s : State) : s.appendTrace [] = s := by
  cases s; simp only [CpuState.appendTrace, List.append_nil]

private theorem execWrite_stdio_eq (s : State) (fd32 : BitVec 32) (stream : OutputStream)
    (bs : List (BitVec 8))
    (hinv : FsOfdInv s.fs)
    (hstream : (fd32 = 1#32 ∧ stream = .stdout) ∨ (fd32 = 2#32 ∧ stream = .stderr))
    (hopen : s.fs.isStdioClosed (fd32.zeroExtend 64) = false)
    (hfd12 : ∃ d, s.fs.fds (fd32.zeroExtend 64) = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true)
    (hx0_32 : s.readReg32 Reg.x0 = fd32)
    (hlen : (s.readReg64 Reg.x2).toNat = bs.length)
    (hva_le : (s.readReg64 Reg.x1).toNat + (s.readReg64 Reg.x2).toNat ≤ USER_VA_LIMIT)
    (hcr_n : s.mem.canRead (s.readReg64 Reg.x1) (min bs.length MAX_RW_COUNT) = true)
    (hrb_n : s.mem.readBytes (s.readReg64 Reg.x1) (min bs.length MAX_RW_COUNT) =
      bs.take (min bs.length MAX_RW_COUNT)) :
    let n := min bs.length MAX_RW_COUNT
    execWrite s =
      ((s.appendTrace (TraceEvent.ofBytes stream (bs.take n))).writeReg64
        Reg.x0 (BitVec.ofNat 64 n)).advancePC := by
  intro n
  unfold execWrite AsmCore.execWrite AsmCore.execWriteCommon
  dsimp only [arm64Abi, arm64Args]
  dsimp only [CpuState.readReg32, CpuState.fs] at hx0_32 hopen hfd12 hinv
  obtain ⟨d, hfd, hdk, hdw⟩ := hfd12
  rw [hx0_32]
  have hgt : decide ((s.readReg64 Reg.x1).toNat + (s.readReg64 Reg.x2).toNat > (BitVec.ofNat 64 USER_VA_LIMIT).toNat) = false :=
    decide_eq_false (by rw [show (BitVec.ofNat 64 USER_VA_LIMIT).toNat = USER_VA_LIMIT from rfl]; omega)
  have hst : (FdKind.stdio == FdKind.stdio) = true := rfl
  have hop : (FdKind.stdio == FdKind.oPath) = false := rfl
  rcases hstream with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨slot, ofd, hlook, hproc, _, hof⟩ := fs_lookupFdSlot_eq_ok_of_fds (by rfl) hfd
    rw [show ((1#32 : BitVec 32).zeroExtend 64) = 1#64 from rfl] at hopen hproc
    have hst_out : s.os.fs.stdioOutputStream? 1#64 slot = some .stdout :=
      fs_stdioOutputStream_one hinv hopen hproc
    simp only [hlook, hof, hdk, hop, hst, hdw, hst_out,
      show ((1#32 : BitVec 32).zeroExtend 64) = 1#64 from rfl,
      Bool.not_true, hgt, Bool.false_eq_true, ↓reduceIte]
    by_cases hc0 : (s.readReg64 Reg.x2 == 0#64) = true
    · have hbs0 : bs.length = 0 := by rw [← hlen, eq_of_beq hc0]; rfl
      have hn0 : n = 0 := by dsimp only [n]; rw [hbs0]; exact Nat.zero_min _
      simp only [hc0, ↓reduceIte, hn0, List.take_zero]
      change ((s.writeReg64 Reg.x0 0#64).advancePC) =
        (((s.appendTrace []).writeReg64 Reg.x0 0#64).advancePC)
      rw [appendTrace_nil]
    · simp only [hc0, Bool.false_eq_true, ↓reduceIte, hlen, hcr_n, hrb_n, n,
        AsmCore.SyscallResult.retVal]
      rfl
  · obtain ⟨slot, ofd, hlook, hproc, _, hof⟩ := fs_lookupFdSlot_eq_ok_of_fds (by rfl) hfd
    rw [show ((2#32 : BitVec 32).zeroExtend 64) = 2#64 from rfl] at hopen hproc
    have hst_out : s.os.fs.stdioOutputStream? 2#64 slot = some .stderr :=
      fs_stdioOutputStream_two hinv hopen hproc
    simp only [hlook, hof, hdk, hop, hst, hdw, hst_out,
      show ((2#32 : BitVec 32).zeroExtend 64) = 2#64 from rfl,
      Bool.not_true, hgt, Bool.false_eq_true, ↓reduceIte]
    by_cases hc0 : (s.readReg64 Reg.x2 == 0#64) = true
    · have hbs0 : bs.length = 0 := by rw [← hlen, eq_of_beq hc0]; rfl
      have hn0 : n = 0 := by dsimp only [n]; rw [hbs0]; exact Nat.zero_min _
      simp only [hc0, ↓reduceIte, hn0, List.take_zero]
      change ((s.writeReg64 Reg.x0 0#64).advancePC) =
        (((s.appendTrace []).writeReg64 Reg.x0 0#64).advancePC)
      rw [appendTrace_nil]
    · simp only [hc0, Bool.false_eq_true, ↓reduceIte, hlen, hcr_n, hrb_n, n,
        AsmCore.SyscallResult.retVal]
      rfl

private theorem step_sys_write_stdio_clamped {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {dq : Iris.DFrac} {bs stBytes : List (BitVec 8)}
    (stream : OutputStream) (fd32 : BitVec 32) (mkF : List (BitVec 8) → MachineFrag)
    (hstream : (fd32 = 1#32 ∧ stream = .stdout ∧ mkF = fragStdout) ∨
      (fd32 = 2#32 ∧ stream = .stderr ∧ mkF = fragStderr))
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_WRITE)
    (hfd : rb.x0.truncate 32 = fd32)
    (hlen : rb.x2.toNat = bs.length)
    (hzero : bs = [] → rb.x1.toNat ≤ USER_VA_LIMIT) :
    let n := min bs.length MAX_RW_COUNT
    iprop(ownFrag (fragCodeAt pc (leBytes32 svc0Word)) ∗
      (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo rb.x1 dq bs) ∗ ownFrag (mkF stBytes)) ∗
      ((ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 n }) ∗
        ownFrag (fragPtsTo rb.x1 dq bs) ∗
        ownFrag (mkF (stBytes ++ bs.take n))) -∗ ExecAtRaw onExit (pc + 4#64))) ⊢
      ExecAtRaw onExit pc := by
  intro n
  haveI : ∀ l, FragOomNeutral (mkF l) := fun l => by
    rcases hstream with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact {}
  have h := step_exec_det_svc_raw (onExit := onExit) (pc := pc)
    (P := iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo rb.x1 dq bs) ∗ ownFrag (mkF stBytes)))
    (Q := fun pc' => iprop(⌜pc' = pc + 4#64⌝ ∗
      (ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 n }) ∗
       ownFrag (fragPtsTo rb.x1 dq bs) ∗
       ownFrag (mkF (stBytes ++ bs.take n)))))
    halign ?_
  · exact (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl cont_eq_elim)).trans h
  · intro mon s hrun hpc
    have hdrop :
        iprop(StateInterpMon mon s ∗ ownFrag (fragCodeAt pc (leBytes32 svc0Word)) ∗
          (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo rb.x1 dq bs) ∗ ownFrag (mkF stBytes))) ⊢
        iprop(StateInterpMon mon s ∗ ownFrag (fragRegs rb • (fragPtsTo rb.x1 dq bs • mkF stBytes))) := by
      rw [ownFrag_op, ownFrag_op]
      exact Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right
    refine hdrop.trans ?_
    refine (assert_pure_l (stateInterpMon_ownFrag_rel_va mon s _)).trans ?_
    refine pure_sep_elim_l fun ⟨hva, hrel0⟩ => ?_
    have hrb : MachineRegs.ofState s = rb := (exclOptRel_op_some_frame_none hrel0.1).2
    have hr_pts_op : MachineRelProp s (fragPtsTo rb.x1 dq bs • mkF stBytes) :=
      machineRelProp_mono hrel0 ⟨_, Iris.ORA.comm⟩
    obtain ⟨hlen_u64, hcanRead, hreadBytes, _⟩ := canRead_and_readBytes_of_fragPtsTo hr_pts_op
    have hva_le : rb.x1.toNat + rb.x2.toNat ≤ USER_VA_LIMIT := by
      rw [hlen]
      cases bs with
      | nil => have h0 := hzero rfl; simp only [List.length_nil]; omega
      | cons _ _ => exact va_bound_of_canRead hva (Nat.zero_lt_succ _) hlen_u64 hcanRead
    have hn_le : n ≤ bs.length := Nat.min_le_left _ _
    have hcr_n : s.mem.canRead rb.x1 n = true := canRead_prefix hn_le hcanRead
    have hrb_n : s.mem.readBytes rb.x1 n = bs.take n := by
      rw [readBytes_take_of_le s.mem rb.x1 n bs.length hn_le, hreadBytes]
    have hx8 : s.readReg64 Reg.x8 = rb.x8 := by rw [← hrb]; rfl
    have hx0_32 : s.readReg32 Reg.x0 = fd32 := by
      have hx0 : s.readReg64 Reg.x0 = rb.x0 := by rw [← hrb]; rfl
      change (s.readReg64 Reg.x0).truncate 32 = fd32
      rw [hx0]; exact hfd
    have hx1 : s.readReg64 Reg.x1 = rb.x1 := by rw [← hrb]; rfl
    have hx2 : s.readReg64 Reg.x2 = rb.x2 := by rw [← hrb]; rfl
    have hinv : FsOfdInv s.fs := by
      have hr_st : MachineRelProp s (mkF stBytes) := machineRelProp_mono hr_pts_op ⟨_, Iris.ORA.comm⟩
      rcases hstream with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact hr_st.2.2.2.2.2.2.2.1.1 (Or.inr (Or.inr (Or.inl rfl)))
      · exact hr_st.2.2.2.2.2.2.2.1.1 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    have hopen : s.fs.isStdioClosed (fd32.zeroExtend 64) = false := by
      have hr_st : MachineRelProp s (mkF stBytes) := machineRelProp_mono hr_pts_op ⟨_, Iris.ORA.comm⟩
      rcases hstream with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact hr_st.2.2.2.2.2.2.2.2.2.2.1.1
      · exact hr_st.2.2.2.2.2.2.2.2.2.2.2.1.1
    have hfd12 : ∃ d, s.fs.fds (fd32.zeroExtend 64) = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true := by
      have hr_st : MachineRelProp s (mkF stBytes) := machineRelProp_mono hr_pts_op ⟨_, Iris.ORA.comm⟩
      rcases hstream with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact hr_st.2.2.2.2.2.2.2.2.2.2.1.2.1
      · exact hr_st.2.2.2.2.2.2.2.2.2.2.2.1.2.1
    let s_raw := ((s.appendTrace (TraceEvent.ofBytes stream (bs.take n))).writeReg64
      Reg.x0 (BitVec.ofNat 64 n)).advancePC
    let s_post := { s_raw with exclMon := none }
    have hdet : ∀ sRaw, Syscall.standard s sRaw → wrapSvcState s sRaw = s_post := by
      intro sRaw hsRaw
      have hd : Syscall.standard s sRaw ↔ sRaw = execWrite s := by
        unfold Syscall.standard Syscall.dispatch
        rw [hx8, hnr]; rfl
      have hst2 : (fd32 = 1#32 ∧ stream = .stdout) ∨ (fd32 = 2#32 ∧ stream = .stderr) :=
        hstream.imp (fun h => ⟨h.1, h.2.1⟩) (fun h => ⟨h.1, h.2.1⟩)
      rw [hd.mp hsRaw, execWrite_stdio_eq s fd32 stream bs hinv hst2 hopen hfd12 hx0_32
        (by rw [hx2]; exact hlen) (by rw [hx1, hx2]; exact hva_le)
        (by rw [hx1]; exact hcr_n) (by rw [hx1]; exact hrb_n)]
      exact wrapSvcState_eq_of_preserves_frozen (fun _ _ => rfl) rfl
    have hregs_post : MachineRegs.ofState s_post = { rb with x0 := BitVec.ofNat 64 n } := by
      show MachineRegs.ofState s_raw = _
      simp only [s_raw, MachineRegs.ofState_advancePC, MachineRegs.ofState_writeReg64]
      have htr : MachineRegs.ofState (s.appendTrace (TraceEvent.ofBytes stream (bs.take n))) =
          MachineRegs.ofState s := rfl
      rw [htr, hrb]; rfl
    have hmkF_mon : ∀ l, (mkF l).exclMon = none := fun l => by
      rcases hstream with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
    refine Iris.BI.exists_intro_trans s_post (pure_sep_intro_l hdet ?_)
    refine (stateInterpMon_ownFrag_bupd_update_anyMon (mon := mon) (mon' := false) (s := s) (s' := s_post)
      (b := fragRegs rb • (fragPtsTo rb.x1 dq bs • mkF stBytes))
      (b' := fragRegs { rb with x0 := BitVec.ofNat 64 n } •
        (fragPtsTo rb.x1 dq bs • mkF (stBytes ++ bs.take n))) (fun bf hrel => by
        rcases hstream with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · rcases hrel with ⟨hr_r, hr_tp, hr_d, hr_c, hr_v, hr_b, hr_p, hr_f, hr_fc, hr_si, hr_so, hr_se, hr_fs, hr_vas, hr_sa, hr_sas, hr_excl, hr_sm, hr_sp⟩
          obtain ⟨hbf_r, _⟩ := exclOptRel_op_some_frame_none
            (show ExclOptRel (fun r => MachineRegs.ofState s = r) ((fragRegs rb).regs • bf.regs) from hr_r)
          obtain ⟨hbf_so, hso_open, hso_fd, hso_eq⟩ := exclOptRel_op_some_frame_none
            (show ExclOptRel (StdoutViewRel s.os bf.stderr)
              ((fragStdout stBytes).stdout • bf.stdout) from hr_so)
          refine ⟨?_, hr_tp, hr_d, hr_c, hr_v, hr_b, hr_p, ⟨fun _ => hinv, hr_f.2⟩, hr_fc, ?_, ?_, ?_, hr_fs, hr_vas, hr_sa, hr_sas, hr_excl, hr_sm, hr_sp⟩
          · show ExclOptRel (fun r => MachineRegs.ofState s_post = r)
              ((fragRegs { rb with x0 := BitVec.ofNat 64 n }).regs • bf.regs)
            rw [hbf_r]; exact hregs_post
          · show ExclOptRel (StdinViewRel s_post.os ((fragStdout (stBytes ++ bs.take n)).stdout • bf.stdout)) bf.stdin
            change ExclOptRel (StdinViewRel s.os ((fragStdout stBytes).stdout • bf.stdout)) bf.stdin at hr_si
            cases hbfi : bf.stdin with
            | none => trivial
            | some e =>
              rw [hbfi] at hr_si
              cases e with
              | invalid => exact False.elim hr_si
              | excl w =>
                rcases w with ⟨w⟩
                cases w with
                | interactive _ _ _ _ _ _ => exact hr_si
                | batch _ =>
                  refine ⟨(fun evs hch => by rw [hbf_so] at hch; cases hch), hr_si.2⟩
          · show ExclOptRel (StdoutViewRel s_post.os bf.stderr)
              ((fragStdout (stBytes ++ bs.take n)).stdout • bf.stdout)
            rw [hbf_so]
            refine ⟨hso_open, hso_fd, ?_⟩
            show ProcessOutcome.traceStreamBytes .stdout (s.os.trace ++ TraceEvent.ofBytes .stdout (bs.take n)) =
              stBytes ++ bs.take n
            rw [traceStreamBytes_append, hso_eq, traceStreamBytes_ofBytes_self]
          · show ExclOptRel (StderrViewRel s_post.os) bf.stderr
            change ExclOptRel (StderrViewRel s.os) bf.stderr at hr_se
            cases hbfe : bf.stderr with
            | none => trivial
            | some e =>
              rw [hbfe] at hr_se
              cases e with
              | invalid => exact False.elim hr_se
              | excl w =>
                rcases w with ⟨w⟩
                cases w with
                | inChannel => trivial
                | batch _ =>
                  refine ⟨hr_se.1, hr_se.2.1, ?_⟩
                  show ProcessOutcome.traceStreamBytes .stderr (s.trace ++ TraceEvent.ofBytes .stdout (bs.take n)) = _
                  rw [traceStreamBytes_append, traceStreamBytes_ofBytes_ne rfl, List.append_nil]
                  exact hr_se.2.2
        · rcases hrel with ⟨hr_r, hr_tp, hr_d, hr_c, hr_v, hr_b, hr_p, hr_f, hr_fc, hr_si, hr_so, hr_se, hr_fs, hr_vas, hr_sa, hr_sas, hr_excl, hr_sm, hr_sp⟩
          obtain ⟨hbf_r, _⟩ := exclOptRel_op_some_frame_none
            (show ExclOptRel (fun r => MachineRegs.ofState s = r) ((fragRegs rb).regs • bf.regs) from hr_r)
          obtain ⟨hbf_se, hse_open, hse_fd, hse_eq⟩ := exclOptRel_op_some_frame_none
            (show ExclOptRel (StderrViewRel s.os)
              ((fragStderr stBytes).stderr • bf.stderr) from hr_se)
          refine ⟨?_, hr_tp, hr_d, hr_c, hr_v, hr_b, hr_p, ⟨fun _ => hinv, hr_f.2⟩, hr_fc, hr_si, ?_, ?_, hr_fs, hr_vas, hr_sa, hr_sas, hr_excl, hr_sm, hr_sp⟩
          · show ExclOptRel (fun r => MachineRegs.ofState s_post = r)
              ((fragRegs { rb with x0 := BitVec.ofNat 64 n }).regs • bf.regs)
            rw [hbf_r]; exact hregs_post
          · show ExclOptRel (StdoutViewRel s_post.os ((fragStderr (stBytes ++ bs.take n)).stderr • bf.stderr)) bf.stdout
            change ExclOptRel (StdoutViewRel s.os ((fragStderr stBytes).stderr • bf.stderr)) bf.stdout at hr_so
            cases hbfo : bf.stdout with
            | none => trivial
            | some e =>
              rw [hbfo] at hr_so
              cases e with
              | invalid => exact False.elim hr_so
              | excl w =>
                rcases w with ⟨w⟩
                cases w with
                | batch _ =>
                  refine ⟨hr_so.1, hr_so.2.1, ?_⟩
                  show ProcessOutcome.traceStreamBytes .stdout (s.trace ++ TraceEvent.ofBytes .stderr (bs.take n)) = _
                  rw [traceStreamBytes_append, traceStreamBytes_ofBytes_ne rfl, List.append_nil]
                  exact hr_so.2.2
                | channel evs =>
                  exact False.elim (hr_so.1 stBytes (by rw [hbf_se]; rfl))
          · show ExclOptRel (StderrViewRel s_post.os)
              ((fragStderr (stBytes ++ bs.take n)).stderr • bf.stderr)
            rw [hbf_se]
            refine ⟨hse_open, hse_fd, ?_⟩
            show ProcessOutcome.traceStreamBytes .stderr (s.os.trace ++ TraceEvent.ofBytes .stderr (bs.take n)) =
              stBytes ++ bs.take n
            rw [traceStreamBytes_append, hse_eq, traceStreamBytes_ofBytes_self])
      (fun h => h)
      (fun h => h)
      (fun h => h)
      (by simp [MachineFrag.op_exclMon, hmkF_mon]; rfl)
      (by simp [MachineFrag.op_exclMon, hmkF_mon]; rfl)
      (hhw_b := by rcases hstream with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl)
      (hhw_b' := by rcases hstream with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl)
      (hhw_zva := by rcases hstream with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl)
      (hhw_cl := by rcases hstream with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl)
      (hhw_cpu := by rcases hstream with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl)).trans ?_
    rw [ownFrag_op, ownFrag_op]
    apply Iris.BIUpdate.mono
    refine Iris.BI.exists_intro_trans (pc + 4#64) ?_
    refine pure_sep_intro_l ⟨hrun, congrArg (· + 4#64) hpc⟩ ?_
    exact Iris.BI.sep_mono .rfl (pure_sep_intro_l rfl .rfl)

theorem step_sys_write_stdout_clamped {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {dq : Iris.DFrac} {bs outBytes : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_WRITE)
    (hfd : rb.x0.truncate 32 = 1#32)
    (hlen : rb.x2.toNat = bs.length)
    (hzero : bs = [] → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    let n := min bs.length MAX_RW_COUNT
    iprop(ownFrag (fragCodeAt pc (leBytes32 svc0Word)) ∗
      (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo rb.x1 dq bs) ∗ ownFrag (fragStdout outBytes)) ∗
      ((ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 n }) ∗
        ownFrag (fragPtsTo rb.x1 dq bs) ∗
        ownFrag (fragStdout (outBytes ++ bs.take n))) -∗ ExecAtRaw onExit (pc + 4#64))) ⊢
      ExecAtRaw onExit pc :=
  step_sys_write_stdio_clamped .stdout 1#32 fragStdout (Or.inl ⟨rfl, rfl, rfl⟩) halign hnr hfd hlen hzero

/-- `SYS_write` (`64`) on `stdout` (`W0 = 1`) reads `fragPtsTo rb.x1 dq bs` (for ANY fraction `dq`,
    including `.discard`) and appends `bs` to `fragStdout`. -/
theorem step_sys_write_stdout {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {dq : Iris.DFrac} {bs outBytes : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_WRITE)
    (hfd : rb.x0.truncate 32 = 1#32)
    (hlen : rb.x2.toNat = bs.length)
    (hmax : bs.length ≤ MAX_RW_COUNT := by omega)
    (hzero : bs = [] → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 svc0Word)) ∗
      (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo rb.x1 dq bs) ∗ ownFrag (fragStdout outBytes)) ∗
      ((ownFrag (fragRegs { rb with x0 := rb.x2 }) ∗
        ownFrag (fragPtsTo rb.x1 dq bs) ∗
        ownFrag (fragStdout (outBytes ++ bs))) -∗ ExecAtRaw onExit (pc + 4#64))) ⊢
      ExecAtRaw onExit pc := by
  have hcl := step_sys_write_stdout_clamped (onExit := onExit) (dq := dq) (outBytes := outBytes)
    halign hnr hfd hlen hzero
  dsimp only at hcl
  have hn : min bs.length MAX_RW_COUNT = bs.length := Nat.min_eq_left hmax
  have htake : bs.take (min bs.length MAX_RW_COUNT) = bs := by rw [hn, List.take_length]
  have hx2 : BitVec.ofNat 64 (min bs.length MAX_RW_COUNT) = rb.x2 := by
    rw [hn, ← hlen, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rwa [htake, hx2] at hcl

/-- `SYS_write` (`64`) on `stderr` (`W0 = 2`), clamped to `MAX_RW_COUNT`. -/
theorem step_sys_write_stderr_clamped {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {dq : Iris.DFrac} {bs errBytes : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_WRITE)
    (hfd : rb.x0.truncate 32 = 2#32)
    (hlen : rb.x2.toNat = bs.length)
    (hzero : bs = [] → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    let n := min bs.length MAX_RW_COUNT
    iprop(ownFrag (fragCodeAt pc (leBytes32 svc0Word)) ∗
      (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo rb.x1 dq bs) ∗ ownFrag (fragStderr errBytes)) ∗
      ((ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 n }) ∗
        ownFrag (fragPtsTo rb.x1 dq bs) ∗
        ownFrag (fragStderr (errBytes ++ bs.take n))) -∗ ExecAtRaw onExit (pc + 4#64))) ⊢
      ExecAtRaw onExit pc :=
  step_sys_write_stdio_clamped .stderr 2#32 fragStderr (Or.inr ⟨rfl, rfl, rfl⟩) halign hnr hfd hlen hzero

/-- `SYS_write` (`64`) on `stderr` (`W0 = 2`) reads `fragPtsTo rb.x1 dq bs` (for ANY fraction `dq`,
    including `.discard`) and appends `bs` to `fragStderr`. -/
theorem step_sys_write_stderr {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {dq : Iris.DFrac} {bs errBytes : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_WRITE)
    (hfd : rb.x0.truncate 32 = 2#32)
    (hlen : rb.x2.toNat = bs.length)
    (hmax : bs.length ≤ MAX_RW_COUNT := by omega)
    (hzero : bs = [] → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 svc0Word)) ∗
      (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo rb.x1 dq bs) ∗ ownFrag (fragStderr errBytes)) ∗
      ((ownFrag (fragRegs { rb with x0 := rb.x2 }) ∗
        ownFrag (fragPtsTo rb.x1 dq bs) ∗
        ownFrag (fragStderr (errBytes ++ bs))) -∗ ExecAtRaw onExit (pc + 4#64))) ⊢
      ExecAtRaw onExit pc := by
  have hcl := step_sys_write_stderr_clamped (onExit := onExit) (dq := dq) (errBytes := errBytes)
    halign hnr hfd hlen hzero
  dsimp only at hcl
  have hn : min bs.length MAX_RW_COUNT = bs.length := Nat.min_eq_left hmax
  have htake : bs.take (min bs.length MAX_RW_COUNT) = bs := by rw [hn, List.take_length]
  have hx2 : BitVec.ofNat 64 (min bs.length MAX_RW_COUNT) = rb.x2 := by
    rw [hn, ← hlen, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rwa [htake, hx2] at hcl

private theorem canWrite_prefix {m : Memory} {addr : BitVec 64} {k n : Nat}
    (hk : k ≤ n) (hcw : m.canWrite addr n = true) :
    m.canWrite addr k = true := by
  induction k generalizing addr n with
  | zero => rfl
  | succ k' ih =>
    cases n with
    | zero => omega
    | succ n' =>
      simp only [Mem.canWrite, Mem.allPerm, Bool.and_eq_true] at hcw ⊢
      exact ⟨hcw.1, ih (by omega) hcw.2⟩

private theorem freeDynamicFds_setFd_zero (fs : FsState) (e : Option FdEntry)
    (hinv : FsOfdInv fs) (hinv' : FsOfdInv (fs.setFd 0#64 e)) :
    freeDynamicFds (fs.setFd 0#64 e) = freeDynamicFds fs := by
  unfold freeDynamicFds
  apply List.countP_congr
  intro i hi
  have hlt : i < FsState.maxOpenFds - 3 := List.mem_range.mp hi
  have hne : BitVec.ofNat 64 (i + 3) ≠ 0#64 := by
    intro heq
    have hval : (BitVec.ofNat 64 (i + 3)).toNat = (0#64).toNat :=
      congrArg BitVec.toNat heq
    simp only [BitVec.toNat_ofNat, FsState.maxOpenFds] at hlt hval
    omega
  rw [fs_fds_setFd_eq_none_iff_ne hinv hne e hinv']

private theorem bupd_frame_left_raw {P Q : Iris.UPred WorldUR} :
    iprop(P ∗ |==> Q) ⊢ |==> iprop(P ∗ Q) :=
  Iris.BI.sep_symm.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_symm))

private theorem frag_reassoc4 (a b c d e : MachineFrag) :
    (a • ((b • c) • d)) • e = b • (a • (c • (d • e))) := by
  rw [← Iris.ORA.assoc, ← Iris.ORA.assoc, ← Iris.ORA.assoc,
    Iris.ORA.assoc (x := a), Iris.ORA.comm (x := a) (y := b), ← Iris.ORA.assoc]

private theorem frag_reassoc4' (a b c d e : MachineFrag) :
    (a • (b • (c • d))) • e = b • (a • (c • (d • e))) := by
  rw [← Iris.ORA.assoc, ← Iris.ORA.assoc, ← Iris.ORA.assoc,
    Iris.ORA.assoc (x := a), Iris.ORA.comm (x := a) (y := b), ← Iris.ORA.assoc]

private theorem execRead_stdin_eq_nonempty (s : State) (pos : Nat) (rem : List (BitVec 8))
    (hx0_32 : s.readReg32 Reg.x0 = 0#32)
    (hfd0 : s.fs.fds 0#64 = some (stdioStdinFd pos))
    (hposEq : s.fs.stdinPos = pos)
    (hdrop_pos : s.fs.stdin.drop pos = rem)
    (hva_le : (s.readReg64 Reg.x1).toNat + (s.readReg64 Reg.x2).toNat ≤ USER_VA_LIMIT)
    (hnotempty : ¬ (rem.isEmpty && decide (min (s.readReg64 Reg.x2).toNat MAX_RW_COUNT > 0)) = true)
    (hcw_chunk : s.mem.canWrite (s.readReg64 Reg.x1)
      (rem.take (min (s.readReg64 Reg.x2).toNat MAX_RW_COUNT)).length = true) :
    let chunk := rem.take (min (s.readReg64 Reg.x2).toNat MAX_RW_COUNT)
    let s1 := s.setMem (s.mem.writeBytes (s.readReg64 Reg.x1) chunk)
    execRead s =
      ((((s1.setFs ((s1.fs.setStdinPos (pos + chunk.length)).setFd 0#64
        (some (stdioStdinFd (pos + chunk.length))))).appendTrace (TraceEvent.ofStdinBytes chunk)).writeReg64
        Reg.x0 (BitVec.ofNat 64 chunk.length))).advancePC := by
  intro chunk s1
  unfold execRead AsmCore.execRead
  dsimp only []
  dsimp only [CpuState.readReg32, CpuState.fs] at hx0_32 hfd0 hposEq hdrop_pos
  rw [hx0_32]
  have hcond2 : ((0#32 : BitVec 32).slt 0#32) = false := rfl
  have hfd_zero : (0#32 : BitVec 32).zeroExtend 64 = 0#64 := rfl
  obtain ⟨slot, ofd, hlook, _, _, hof⟩ := fs_lookupFdSlot_eq_ok_of_fds hcond2 (hfd_zero.symm ▸ hfd0)
  simp only [FsState.lookupFd, hlook, hof, hfd_zero]
  have hgt : decide ((s.readReg64 Reg.x1).toNat + (s.readReg64 Reg.x2).toNat > (BitVec.ofNat 64 USER_VA_LIMIT).toNat) = false :=
    decide_eq_false (by rw [show (BitVec.ofNat 64 USER_VA_LIMIT).toNat = USER_VA_LIMIT from rfl]; omega)
  simp only [stdioStdinFd, FdAccessMode.canRead,
    show (FdKind.stdio == FdKind.oPath) = false from rfl,
    show (FdKind.stdio == FdKind.localDir) = false from rfl,
    show (FdKind.stdio == FdKind.stdio) = true from rfl,
    show (FdKind.stdio == FdKind.localFile) = false from rfl,
    show (FdKind.stdio == FdKind.memfd) = false from rfl,
    hgt, hposEq, hdrop_pos, Bool.or_true, Bool.false_or, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, hnotempty, hcw_chunk]
  rfl

private theorem execRead_stdin_eq_empty (s : State) (pos : Nat) (rem : List (BitVec 8))
    (hx0_32 : s.readReg32 Reg.x0 = 0#32)
    (hfd0 : s.fs.fds 0#64 = some (stdioStdinFd pos))
    (hposEq : s.fs.stdinPos = pos)
    (hq : s.fs.stdinQueue = [])
    (hdrop_pos : s.fs.stdin.drop pos = rem)
    (hva_le : (s.readReg64 Reg.x1).toNat + (s.readReg64 Reg.x2).toNat ≤ USER_VA_LIMIT)
    (hempty : (rem.isEmpty && decide (min (s.readReg64 Reg.x2).toNat MAX_RW_COUNT > 0)) = true) :
    execRead s = (s.writeReg64 Reg.x0 0#64).advancePC := by
  unfold execRead AsmCore.execRead
  dsimp only []
  dsimp only [CpuState.readReg32, CpuState.fs] at hx0_32 hfd0 hposEq hq hdrop_pos
  rw [hx0_32]
  have hcond2 : ((0#32 : BitVec 32).slt 0#32) = false := rfl
  have hfd_zero : (0#32 : BitVec 32).zeroExtend 64 = 0#64 := rfl
  obtain ⟨slot, ofd, hlook, _, _, hof⟩ := fs_lookupFdSlot_eq_ok_of_fds hcond2 (hfd_zero.symm ▸ hfd0)
  simp only [FsState.lookupFd, hlook, hof, hfd_zero]
  have hgt : decide ((s.readReg64 Reg.x1).toNat + (s.readReg64 Reg.x2).toNat > (BitVec.ofNat 64 USER_VA_LIMIT).toNat) = false :=
    decide_eq_false (by rw [show (BitVec.ofNat 64 USER_VA_LIMIT).toNat = USER_VA_LIMIT from rfl]; omega)
  have hcw0 : s.mem.canWrite (s.readReg64 Reg.x1) 0 = true := rfl
  simp only [stdioStdinFd, FdAccessMode.canRead,
    show (FdKind.stdio == FdKind.oPath) = false from rfl,
    show (FdKind.stdio == FdKind.localDir) = false from rfl,
    show (FdKind.stdio == FdKind.stdio) = true from rfl,
    show (FdKind.stdio == FdKind.localFile) = false from rfl,
    show (FdKind.stdio == FdKind.memfd) = false from rfl,
    hgt, hposEq, hdrop_pos, hq, hempty, hcw0, Bool.or_true, Bool.false_or,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- `SYS_read` (`63`) on `stdin` (`W0 = 0`) clamps the requested count to
    `n := min rb.x2.toNat MAX_RW_COUNT`, reads `chunk := rem.take n` bytes into
    `fragPtsToUninit rb.x1 rb.x2.toNat`, producing initialized `fragPtsTo rb.x1 (.own 1) chunk`,
    preserving the unwritten tail `fragPtsToUninit (rb.x1 + chunk.length) (rb.x2.toNat - chunk.length)`,
    advancing `fragStdin` to `rem.drop n`, and returning `chunk.length` in `X0`. -/
theorem step_sys_read_stdin_clamped {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {rem : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_READ)
    (hfd : rb.x0.truncate 32 = 0#32)
    (hzero : rb.x2 = 0#64 → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    let n := min rb.x2.toNat MAX_RW_COUNT
    let chunk := rem.take n
    iprop(ownFrag (fragCodeAt pc (leBytes32 svc0Word)) ∗
      (ownFrag (fragRegs rb) ∗
       ownFrag (fragPtsToUninit rb.x1 rb.x2.toNat) ∗
       ownFrag (fragStdin rem)) ∗
      ((ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 chunk.length }) ∗
        ownFrag (fragPtsTo rb.x1 (.own 1) chunk) ∗
        ownFrag (fragPtsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length)) ∗
        ownFrag (fragStdin (rem.drop n))) -∗ ExecAtRaw onExit (pc + 4#64))) ⊢
      ExecAtRaw onExit pc := by
  intro n chunk
  have h := step_exec_det_svc_raw (onExit := onExit) (pc := pc)
    (P := iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragPtsToUninit rb.x1 rb.x2.toNat) ∗ ownFrag (fragStdin rem)))
    (Q := fun pc' => iprop(⌜pc' = pc + 4#64⌝ ∗
      (ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 chunk.length }) ∗
       ownFrag (fragPtsTo rb.x1 (.own 1) chunk) ∗
       ownFrag (fragPtsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length)) ∗
       ownFrag (fragStdin (rem.drop n)))))
    halign ?_
  · exact (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl cont_eq_elim)).trans h
  · intro mon s hrun hpc
    have hdrop :
        iprop(StateInterpMon mon s ∗ ownFrag (fragCodeAt pc (leBytes32 svc0Word)) ∗
          (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsToUninit rb.x1 rb.x2.toNat) ∗ ownFrag (fragStdin rem))) ⊢
        iprop(StateInterpMon mon s ∗ ownFrag (fragRegs rb • (fragPtsToUninit rb.x1 rb.x2.toNat • fragStdin rem))) := by
      rw [ownFrag_op, ownFrag_op]
      exact Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right
    refine hdrop.trans ?_
    refine (assert_pure_l (stateInterpMon_ownFrag_rel_va mon s _)).trans ?_
    refine pure_sep_elim_l fun ⟨hva, hrel0⟩ => ?_
    have hrb : MachineRegs.ofState s = rb := (exclOptRel_op_some_frame_none hrel0.1).2
    have hr_uninit_op : MachineRelProp s (fragPtsToUninit rb.x1 rb.x2.toNat • fragStdin rem) :=
      machineRelProp_mono hrel0 ⟨_, Iris.ORA.comm⟩
    obtain ⟨hlen_u64, hcw_full⟩ := canWrite_of_fragPtsToUninit hr_uninit_op
    have hva_le : rb.x1.toNat + rb.x2.toNat ≤ USER_VA_LIMIT := by
      by_cases hc0 : rb.x2 = 0#64
      · have h0 := hzero hc0; rw [hc0]; simp only [BitVec.toNat_ofNat]; omega
      · exact va_bound_of_canWrite hva (Nat.pos_of_ne_zero fun hz => hc0 (BitVec.eq_of_toNat_eq hz))
          hlen_u64 hcw_full
    have hr_stdin : MachineRelProp s (fragStdin rem) :=
      machineRelProp_mono hr_uninit_op ⟨_, Iris.ORA.comm⟩
    have hinv : FsOfdInv s.fs := hr_stdin.2.2.2.2.2.2.2.1.1 (Or.inr (Or.inl rfl))
    obtain ⟨hstd0, pos, hfd0, hposEq, hq, hdrop_pos⟩ :
        s.fs.stdioClosed = 0#3 ∧ ∃ pos : Nat, s.fs.fds 0#64 = some (stdioStdinFd pos) ∧
          s.fs.stdinPos = pos ∧ s.fs.stdinQueue = [] ∧ s.fs.stdin.drop pos = rem :=
      hr_stdin.2.2.2.2.2.2.2.2.2.1.2
    have hchunk_le : chunk.length ≤ rb.x2.toNat := by
      simp only [chunk, n, List.length_take]
      exact Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _)
    have hcw_chunk : s.mem.canWrite rb.x1 chunk.length = true :=
      canWrite_prefix hchunk_le hcw_full
    have hx8 : s.readReg64 Reg.x8 = rb.x8 := by rw [← hrb]; rfl
    have hx0_32 : s.readReg32 Reg.x0 = 0#32 := by
      have hx0 : s.readReg64 Reg.x0 = rb.x0 := by rw [← hrb]; rfl
      change (s.readReg64 Reg.x0).truncate 32 = 0#32
      rw [hx0]; exact hfd
    have hx1 : s.readReg64 Reg.x1 = rb.x1 := by rw [← hrb]; rfl
    have hx2 : s.readReg64 Reg.x2 = rb.x2 := by rw [← hrb]; rfl
    have hsplit_uninit :
        fragPtsToUninit rb.x1 rb.x2.toNat =
          fragPtsToUninit rb.x1 chunk.length •
            fragPtsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length) := by
      have hsum : chunk.length + (rb.x2.toNat - chunk.length) = rb.x2.toNat :=
        Nat.add_sub_of_le hchunk_le
      rw [← fragPtsToUninit_add (by omega), hsum]
    rw [hsplit_uninit]
    let remUninit := fragPtsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length)
    by_cases hempty : (rem.isEmpty && decide (n > 0)) = true
    · have hremNil : rem = [] := List.isEmpty_iff.mp (Bool.and_eq_true _ _ |>.mp hempty).1
      have hchunkNil : chunk = [] := by simp [chunk, hremNil]
      let s_raw := (s.writeReg64 Reg.x0 0#64).advancePC
      let s_post := { s_raw with exclMon := none }
      have hdet : ∀ sRaw, Syscall.standard s sRaw → wrapSvcState s sRaw = s_post := by
        intro sRaw hsRaw
        have hd : Syscall.standard s sRaw ↔ sRaw = execRead s := by
          unfold Syscall.standard Syscall.dispatch
          rw [hx8, hnr]
          change execReadRel s sRaw ↔ sRaw = execRead s
          unfold execReadRel AsmCore.execReadRel FsState.lookupFd
          have hx0t : (s.readReg64 Reg.x0).truncate 32 = 0#32 := hx0_32
          have hfd0' : s.os.fs.fds 0#64 = some (stdioStdinFd pos) := hfd0
          obtain ⟨slot, ofd, hlook, _, _, hof⟩ := fs_lookupFdSlot_eq_ok_of_fds (rawFd := 0#32) (by rfl) hfd0'
          simp [arm64Args, hx0t, hlook, hof, stdioStdinFd, execRead,
            show (FdKind.stdio == .devUrandom) = false from rfl]
        have hsRaw_eq : sRaw = s_raw := by
          rw [hd.mp hsRaw]
          exact execRead_stdin_eq_empty s pos rem hx0_32 hfd0 hposEq hq hdrop_pos
            (by rw [hx1, hx2]; exact hva_le) (by rw [hx2]; exact hempty)
        rw [hsRaw_eq]
        exact wrapSvcState_eq_of_preserves_frozen (fun _ _ => rfl) rfl
      refine Iris.BI.exists_intro_trans s_post (pure_sep_intro_l hdet ?_)
      refine (stateInterpMon_ownFrag_bupd_update_anyMon (mon := mon) (mon' := false) (s := s) (s' := s_post)
        (b := fragRegs rb • ((fragPtsToUninit rb.x1 chunk.length • remUninit) • fragStdin rem))
        (b' := fragRegs { rb with x0 := BitVec.ofNat 64 chunk.length } •
          (fragPtsTo rb.x1 (.own 1) chunk • (remUninit • fragStdin (rem.drop n)))) (fun bf hrel => by
          rw [frag_reassoc4] at hrel
          have hmem_upd := machineRelProp_setMem_writeBytes_uninit (s := s) (ea := rb.x1)
            (newBs := chunk) (bf := fragRegs rb • (remUninit • (fragStdin rem • bf))) hrel
          rw [frag_reassoc4']
          rw [hchunkNil, hremNil] at hmem_upd ⊢
          have hs_mem : s.setMem (s.mem.writeBytes rb.x1 []) = s := by cases s; rfl
          rw [hs_mem] at hmem_upd
          rcases hmem_upd with ⟨hr_r, hr_tp, hr_d, hr_c, hr_v, hr_b, hr_p, hr_f, hr_fc, hr_si, hr_so, hr_se, hr_fs, hr_vas, hr_sa, hr_sas, hr_excl, hr_sm, hr_sp⟩
          obtain ⟨hbf_r, _⟩ := exclOptRel_op_some_frame_none
            (show ExclOptRel (fun r => MachineRegs.ofState s = r) ((fragRegs rb).regs • bf.regs) from hr_r)
          refine ⟨?_, hr_tp, hr_d, hr_c, hr_v, hr_b, hr_p, ⟨fun _ => hinv, hr_f.2⟩, hr_fc, ?_,
            hr_so, hr_se, hr_fs, hr_vas, hr_sa, hr_sas, hr_excl, hr_sm, hr_sp⟩
          · show ExclOptRel (fun r => MachineRegs.ofState s_post = r)
              ((fragRegs { rb with x0 := BitVec.ofNat 64 [].length }).regs • bf.regs)
            rw [hbf_r]
            show MachineRegs.ofState s_raw = _
            simp only [s_raw, MachineRegs.ofState_advancePC, MachineRegs.ofState_writeReg64, hrb]; rfl
          · rw [List.drop_nil]; exact hr_si)
        (fun h => h)
        (fun h => h)).trans ?_
      rw [ownFrag_op, ownFrag_op, ownFrag_op]
      apply Iris.BIUpdate.mono
      refine Iris.BI.exists_intro_trans (pc + 4#64) ?_
      refine pure_sep_intro_l ⟨hrun, congrArg (· + 4#64) hpc⟩ ?_
      exact Iris.BI.sep_mono .rfl (pure_sep_intro_l rfl .rfl)
    · let s1 := s.setMem (s.mem.writeBytes rb.x1 chunk)
      let fs1 := s1.fs.setStdinPos (pos + chunk.length)
      let s_raw := ((((s1.setFs (fs1.setFd 0#64
        (some (stdioStdinFd (pos + chunk.length))))).appendTrace (TraceEvent.ofStdinBytes chunk)).writeReg64
        Reg.x0 (BitVec.ofNat 64 chunk.length))).advancePC
      let s_post := { s_raw with exclMon := none }
      have hdet : ∀ sRaw, Syscall.standard s sRaw → wrapSvcState s sRaw = s_post := by
        intro sRaw hsRaw
        have hd : Syscall.standard s sRaw ↔ sRaw = execRead s := by
          unfold Syscall.standard Syscall.dispatch
          rw [hx8, hnr]
          change execReadRel s sRaw ↔ sRaw = execRead s
          unfold execReadRel AsmCore.execReadRel FsState.lookupFd
          have hx0t : (s.readReg64 Reg.x0).truncate 32 = 0#32 := hx0_32
          have hfd0' : s.os.fs.fds 0#64 = some (stdioStdinFd pos) := hfd0
          obtain ⟨slot, ofd, hlook, _, _, hof⟩ := fs_lookupFdSlot_eq_ok_of_fds (rawFd := 0#32) (by rfl) hfd0'
          simp [arm64Args, hx0t, hlook, hof, stdioStdinFd, execRead,
            show (FdKind.stdio == .devUrandom) = false from rfl]
        have hsRaw_eq : sRaw = s_raw := by
          rw [hd.mp hsRaw]
          have h := execRead_stdin_eq_nonempty s pos rem hx0_32 hfd0 hposEq hdrop_pos
            (by rw [hx1, hx2]; exact hva_le) (by rw [hx2]; exact hempty) (by rw [hx1, hx2]; exact hcw_chunk)
          rw [hx1, hx2] at h
          exact h
        rw [hsRaw_eq]
        exact wrapSvcState_eq_of_preserves_frozen (fun a hf => writeBytes_preserves_frozen hcw_chunk a hf) rfl
      refine Iris.BI.exists_intro_trans s_post (pure_sep_intro_l hdet ?_)
      refine (stateInterpMon_ownFrag_bupd_update_anyMon (mon := mon) (mon' := false) (s := s) (s' := s_post)
        (b := fragRegs rb • ((fragPtsToUninit rb.x1 chunk.length • remUninit) • fragStdin rem))
        (b' := fragRegs { rb with x0 := BitVec.ofNat 64 chunk.length } •
          (fragPtsTo rb.x1 (.own 1) chunk • (remUninit • fragStdin (rem.drop n)))) (fun bf hrel => by
          rw [frag_reassoc4] at hrel
          have hmem_upd := machineRelProp_setMem_writeBytes_uninit (s := s) (ea := rb.x1)
            (newBs := chunk) (bf := fragRegs rb • (remUninit • (fragStdin rem • bf))) hrel
          rw [frag_reassoc4']
          rcases hmem_upd with ⟨hr_r, hr_tp, hr_d, hr_c, hr_v, hr_b, hr_p, hr_f, hr_fc, hr_si, hr_so, hr_se, hr_fs, hr_vas, hr_sa, hr_sas, hr_excl, hr_sm, hr_sp⟩
          obtain ⟨hbf_r, _⟩ := exclOptRel_op_some_frame_none
            (show ExclOptRel (fun r => MachineRegs.ofState s1 = r) ((fragRegs rb).regs • bf.regs) from hr_r)
          obtain ⟨hbf_si, hnoCh, _⟩ := exclOptRel_op_some_frame_none
            (show ExclOptRel (StdinViewRel s1.os bf.stdout)
              ((fragStdin rem).stdin • bf.stdin) from hr_si)
          have hinv1 : FsOfdInv fs1 := fsOfdInv_setStdinPos hinv (pos + chunk.length)
          have hfd0_1 : fs1.fds 0#64 = some (stdioStdinFd pos) := hfd0
          have hinv' : FsOfdInv (fs1.setFd 0#64 (some (stdioStdinFd (pos + chunk.length)))) :=
            fsOfdInv_setFd_existing hinv1 hfd0_1 (stdioStdinFd (pos + chunk.length)) (fun _ => ⟨rfl, rfl⟩)
          have hts : ∀ st : OutputStream,
              ProcessOutcome.traceStreamBytes st (s1.trace ++ TraceEvent.ofStdinBytes chunk) =
                ProcessOutcome.traceStreamBytes st s1.trace := fun st => by
            have hnil : ProcessOutcome.traceStreamBytes st (TraceEvent.ofStdinBytes chunk) = [] := by
              induction chunk with
              | nil => rfl
              | cons _ _ ih => exact ih
            unfold ProcessOutcome.traceStreamBytes at hnil ⊢
            rw [List.filterMap_append, hnil, List.append_nil]
          refine ⟨?_, hr_tp, hr_d, hr_c, hr_v, hr_b, hr_p, ?_, ?_, ?_, ?_, ?_, ?_, hr_vas, hr_sa, hr_sas, hr_excl, hr_sm, hr_sp⟩
          · show ExclOptRel (fun r => MachineRegs.ofState s_post = r)
              ((fragRegs { rb with x0 := BitVec.ofNat 64 chunk.length }).regs • bf.regs)
            rw [hbf_r]
            show MachineRegs.ofState s_raw = { rb with x0 := BitVec.ofNat 64 chunk.length }
            simp only [s_raw, MachineRegs.ofState_advancePC, MachineRegs.ofState_writeReg64]
            have hs1_r : MachineRegs.ofState (((s1.setFs (fs1.setFd 0#64
                (some (stdioStdinFd (pos + chunk.length))))).appendTrace (TraceEvent.ofStdinBytes chunk))) = MachineRegs.ofState s := rfl
            rw [hs1_r, hrb]; rfl
          · refine ⟨fun _ => hinv', fun fd x hfd_x => ?_⟩
            obtain ⟨hne0, hdq_x, entry, hag_x, hsfd⟩ := hr_f.2 fd x hfd_x
            exact ⟨hne0, hdq_x, entry, hag_x,
              fs_fds_setFd_stdio_read_entryRel hinv1 hne0.1 hfd0_1 rfl hsfd⟩
          · exact (freeDynamicFds_setFd_zero fs1 (some (stdioStdinFd (pos + chunk.length))) hinv1 hinv').symm ▸ hr_fc
          · show ExclOptRel (StdinViewRel s_post.os bf.stdout)
              ((fragStdin (rem.drop n)).stdin • bf.stdin)
            rw [hbf_si]
            refine ⟨hnoCh, (fs_setFd_stdioClosed fs1 ..).trans hstd0, pos + chunk.length,
              fs_fds_setFd_self fs1 .., fs_setFd_stdinPos fs1 .., (fs_setFd_stdinQueue fs1 ..).trans hq, ?_⟩
            show (fs1.setFd 0#64 (some (stdioStdinFd (pos + chunk.length)))).stdin.drop (pos + chunk.length) = rem.drop n
            rw [fs_setFd_stdin fs1]
            show s.fs.stdin.drop (pos + chunk.length) = rem.drop n
            rw [← List.drop_drop, hdrop_pos, List.length_take]
            by_cases hle : n ≤ rem.length
            · rw [Nat.min_eq_left hle]
            · rw [Nat.min_eq_right (by omega), List.drop_length, List.drop_of_length_le (by omega)]
          · show ExclOptRel (StdoutViewRel s_post.os bf.stderr) bf.stdout
            change ExclOptRel (StdoutViewRel s1.os bf.stderr) bf.stdout at hr_so
            cases hbfo : bf.stdout with
            | none => trivial
            | some e =>
              rw [hbfo] at hr_so
              cases e with
              | invalid => exact False.elim hr_so
              | excl w =>
                rcases w with ⟨w⟩
                cases w with
                | batch _ =>
                  obtain ⟨hso_cl, ⟨d1, hd1, hdk1, hdw1⟩, hso_eq⟩ := hr_so
                  refine ⟨(fs_setFd_isStdioClosed fs1 ..).trans hso_cl,
                    ⟨d1, fs_fds_setFd_zero_stdin_of_canWrite (by decide) hfd0_1 hd1 hdw1, hdk1, hdw1⟩, ?_⟩
                  show ProcessOutcome.traceStreamBytes .stdout (s1.trace ++ TraceEvent.ofStdinBytes chunk) = _
                  rw [hts .stdout]; exact hso_eq
                | channel evs => exact False.elim (hnoCh evs hbfo)
          · show ExclOptRel (StderrViewRel s_post.os) bf.stderr
            change ExclOptRel (StderrViewRel s1.os) bf.stderr at hr_se
            cases hbfe : bf.stderr with
            | none => trivial
            | some e =>
              rw [hbfe] at hr_se
              cases e with
              | invalid => exact False.elim hr_se
              | excl w =>
                rcases w with ⟨w⟩
                cases w with
                | inChannel => trivial
                | batch _ =>
                  obtain ⟨hse_cl, ⟨d2, hd2, hdk2, hdw2⟩, hse_eq⟩ := hr_se
                  refine ⟨(fs_setFd_isStdioClosed fs1 ..).trans hse_cl,
                    ⟨d2, fs_fds_setFd_zero_stdin_of_canWrite (by decide) hfd0_1 hd2 hdw2, hdk2, hdw2⟩, ?_⟩
                  show ProcessOutcome.traceStreamBytes .stderr (s1.trace ++ TraceEvent.ofStdinBytes chunk) = _
                  rw [hts .stderr]; exact hse_eq
          · show DfracAgreePredOptRel (FsViewRel s_post.os) bf.fsEntries
            change DfracAgreePredOptRel (FsViewRel s1.os) bf.fsEntries at hr_fs
            cases hbf_fs : bf.fsEntries with
            | none => trivial
            | some p =>
              rw [hbf_fs] at hr_fs
              obtain ⟨hdq, v, hag, hv⟩ := hr_fs
              refine ⟨hdq, v, hag, ?_⟩
              cases v with
              | plain ents =>
                exact ⟨by funext path; unfold FsState.entries
                          change (fs1.setFd 0#64 (some (stdioStdinFd (pos + chunk.length)))).kernel.tree.entries path = ents path
                          rw [show (fs1.setFd 0#64 (some (stdioStdinFd (pos + chunk.length)))).kernel.tree = s1.fs.kernel.tree from fs_setFd_tree fs1 ..]
                          exact congrFun hv.1 path,
                  (fs_setFd_cwd fs1 ..).trans hv.2.1, (fs_setFd_umask fs1 ..).trans hv.2.2⟩
              | tree t =>
                exact ⟨(fs_setFd_tree fs1 ..).trans hv.1,
                  (fs_setFd_cwd fs1 ..).trans hv.2.1, (fs_setFd_umask fs1 ..).trans hv.2.2⟩)
        (fun h => (vaOk_writeBytes ⟨h⟩).ok)
        (fun h => h)).trans ?_
      rw [ownFrag_op, ownFrag_op, ownFrag_op]
      apply Iris.BIUpdate.mono
      refine Iris.BI.exists_intro_trans (pc + 4#64) ?_
      refine pure_sep_intro_l ⟨hrun, congrArg (· + 4#64) hpc⟩ ?_
      exact Iris.BI.sep_mono .rfl (pure_sep_intro_l rfl .rfl)

/-- `SYS_read` (`63`) on `stdin` (`W0 = 0`) reads `chunk := rem.take rb.x2.toNat` bytes into
    `fragPtsToUninit rb.x1 rb.x2.toNat`, producing initialized `fragPtsTo rb.x1 (.own 1) chunk`,
    preserving the unwritten tail `fragPtsToUninit (rb.x1 + chunk.length) (rb.x2.toNat - chunk.length)`,
    advancing `fragStdin` to `rem.drop rb.x2.toNat`, and returning `chunk.length` in `X0`. -/
theorem step_sys_read_stdin {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {rem : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_READ)
    (hfd : rb.x0.truncate 32 = 0#32)
    (hmax : rb.x2.toNat ≤ MAX_RW_COUNT := by omega)
    (hzero : rb.x2 = 0#64 → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    let chunk := rem.take rb.x2.toNat
    iprop(ownFrag (fragCodeAt pc (leBytes32 svc0Word)) ∗
      (ownFrag (fragRegs rb) ∗
       ownFrag (fragPtsToUninit rb.x1 rb.x2.toNat) ∗
       ownFrag (fragStdin rem)) ∗
      ((ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 chunk.length }) ∗
        ownFrag (fragPtsTo rb.x1 (.own 1) chunk) ∗
        ownFrag (fragPtsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length)) ∗
        ownFrag (fragStdin (rem.drop rb.x2.toNat))) -∗ ExecAtRaw onExit (pc + 4#64))) ⊢
      ExecAtRaw onExit pc := by
  intro chunk
  have hcl := step_sys_read_stdin_clamped (onExit := onExit) (pc := pc) (rb := rb) (rem := rem)
    halign hnr hfd hzero
  dsimp only at hcl
  rwa [Nat.min_eq_left hmax] at hcl

/-- `SYS_read` (`63`) on `stdin` (`W0 = 0`) over initialized writable buffer
    `fragPtsTo rb.x1 (.own 1) oldBs` (`oldBs.length = rb.x2.toNat`). -/
theorem step_sys_read_stdin_ptsTo {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {oldBs rem : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_READ)
    (hfd : rb.x0.truncate 32 = 0#32)
    (hlen : oldBs.length = rb.x2.toNat)
    (hmax : rb.x2.toNat ≤ MAX_RW_COUNT := by omega)
    (hzero : rb.x2 = 0#64 → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    let chunk := rem.take rb.x2.toNat
    iprop(ownFrag (fragCodeAt pc (leBytes32 svc0Word)) ∗
      (ownFrag (fragRegs rb) ∗
       ownFrag (fragPtsTo rb.x1 (.own 1) oldBs) ∗
       ownFrag (fragStdin rem)) ∗
      ((ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 chunk.length }) ∗
        ownFrag (fragPtsTo rb.x1 (.own 1) chunk) ∗
        ownFrag (fragPtsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length)) ∗
        ownFrag (fragStdin (rem.drop rb.x2.toNat))) -∗ ExecAtRaw onExit (pc + 4#64))) ⊢
      ExecAtRaw onExit pc := by
  intro chunk
  have huninit :
      ownFrag (fragPtsTo rb.x1 (.own 1) oldBs) ⊢
        |==> ownFrag (fragPtsToUninit rb.x1 rb.x2.toNat) := by
    rw [← hlen]
    exact ownFrag_fragPtsTo_uninit_of_full rb.x1 oldBs
  have hmid :
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo rb.x1 (.own 1) oldBs) ∗ ownFrag (fragStdin rem)) ⊢
      |==> iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragPtsToUninit rb.x1 rb.x2.toNat) ∗ ownFrag (fragStdin rem)) := by
    refine (Iris.BI.sep_mono .rfl ((Iris.BI.sep_mono huninit .rfl).trans Iris.BIUpdate.frame_right)).trans ?_
    exact bupd_frame_left_raw
  refine ((Iris.BI.sep_mono .rfl (Iris.BI.sep_mono hmid .rfl)).trans ?_).trans bupd_execAtRaw
  refine (Iris.BI.sep_mono .rfl Iris.BIUpdate.frame_right).trans ?_
  refine bupd_frame_left_raw.trans ?_
  exact Iris.BIUpdate.mono (step_sys_read_stdin halign hnr hfd hmax hzero)

/-- `SYS_rt_sigprocmask` (`135`) with `set = 0` and `oldset = 0` (`sigsetsize = 8`). -/
theorem step_sys_rt_sigprocmask_null {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_RT_SIGPROCMASK)
    (hset : rb.x1 = 0#64)
    (hold : rb.x2 = 0#64)
    (hsz : rb.x3 = 8#64) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 svc0Word)) ∗
      ownFrag (fragRegs rb) ∗
      (ownFrag (fragRegs { rb with x0 := 0#64 }) -∗ ExecAtRaw onExit (pc + 4#64))) ⊢
      ExecAtRaw onExit pc := by
  have h := step_exec_det_svc_raw (onExit := onExit) (pc := pc)
    (P := ownFrag (fragRegs rb))
    (Q := fun pc' => iprop(⌜pc' = pc + 4#64⌝ ∗ ownFrag (fragRegs { rb with x0 := 0#64 })))
    halign ?_
  · exact (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl cont_eq_elim)).trans h
  · intro mon s hrun hpc
    have hdrop :
        iprop(StateInterpMon mon s ∗ ownFrag (fragCodeAt pc (leBytes32 svc0Word)) ∗ ownFrag (fragRegs rb)) ⊢
        iprop(StateInterpMon mon s ∗ ownFrag (fragRegs rb)) :=
      Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right
    refine hdrop.trans ?_
    refine (assert_pure_l (stateInterpMon_ownFrag_rel_va_sig mon s _)).trans ?_
    refine pure_sep_elim_l fun ⟨_, hsig, hrel0⟩ => ?_
    have hrb : MachineRegs.ofState s = rb := hrel0.1
    have hx8 : s.readReg64 Reg.x8 = rb.x8 := by rw [← hrb]; rfl
    have hx1 : s.readReg64 Reg.x1 = 0#64 := by rw [← hset, ← hrb]; rfl
    have hx2 : s.readReg64 Reg.x2 = 0#64 := by rw [← hold, ← hrb]; rfl
    have hx3 : s.readReg64 Reg.x3 = 8#64 := by rw [← hsz, ← hrb]; rfl
    let s_raw := (s.writeReg64 Reg.x0 0#64).advancePC
    let s_post := { s_raw with exclMon := none }
    have hdet : ∀ sRaw, Syscall.standard s sRaw → wrapSvcState s sRaw = s_post := by
      intro sRaw hsRaw
      have hd : Syscall.standard s sRaw ↔ sRaw = execRtSigprocmask s := by
        unfold Syscall.standard Syscall.dispatch
        rw [hx8, hnr]; rfl
      have hsRaw_eq : sRaw = s_raw := by
        rw [hd.mp hsRaw]
        unfold execRtSigprocmask AsmCore.execRtSigprocmask
        dsimp only
        rw [hx1, hx2, hx3]
        have hsp : s.os.sigPending &&& ~~~s.os.sigMask = 0#64 := hsig.1
        simp [s_raw, hsp, AsmCore.SyscallResult.retVal, CpuState.advancePC, CpuState.writeReg64]
      rw [hsRaw_eq]
      exact wrapSvcState_eq_of_preserves_frozen (fun _ _ => rfl) rfl
    refine Iris.BI.exists_intro_trans s_post (pure_sep_intro_l hdet ?_)
    refine (stateInterpMon_ownFrag_bupd_update_anyMon (mon := mon) (mon' := false) (s := s) (s' := s_post)
      (b := fragRegs rb) (b' := fragRegs { rb with x0 := 0#64 }) (fun bf hrel => by
        refine machineRelProp_update_regs (s := s) (s' := s_post) ?_ rfl rfl ⟨rfl, rfl⟩ rfl rfl rfl rfl rfl rfl hrel rfl rfl
        show MachineRegs.ofState s_raw = _
        simp only [s_raw, MachineRegs.ofState_advancePC, MachineRegs.ofState_writeReg64, hrb]; rfl)
      (fun h => h)
      (fun h => h)).trans ?_
    apply Iris.BIUpdate.mono
    refine Iris.BI.exists_intro_trans (pc + 4#64) ?_
    refine pure_sep_intro_l ⟨hrun, by simp [s_post, s_raw, CpuState.advancePC, CpuState.writeReg64, hpc]⟩ ?_
    exact Iris.BI.sep_mono .rfl (pure_sep_intro_l rfl .rfl)

private theorem append32_4x8_eq_sig (hi32 : BitVec 32) (b3 b2 b1 b0 : BitVec 8) :
    (hi32 ++ b3 ++ b2 ++ b1 ++ b0 : BitVec 64) =
      (hi32 ++ (b3 ++ b2 ++ b1 ++ b0 : BitVec 32)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _hi
  simp only [BitVec.getLsbD_append]
  by_cases h32 : i < 32
  · simp only [show i - 8 - 8 - 8 < 8 by omega, h32, ↓reduceIte]
  · simp only [show ¬(i < 8) by omega,
               show ¬(i - 8 < 8) by omega,
               show ¬(i - 8 - 8 < 8) by omega,
               show ¬(i - 8 - 8 - 8 < 8) by omega,
               h32, ↓reduceIte]
    exact congrArg hi32.getLsbD (by omega)

private theorem mem_read64_zero_eq_word64OfBytesLE (m : Memory) (ea : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length = 8)
    (hread8 : ∀ (i : Nat) (hi : i < bs.length), m.read8 (ea + BitVec.ofNat 64 i) = bs[i]'hi) :
    m.read64 ea = word64OfBytesLE bs 0 := by
  have hr (i : Nat) (hi : i < 8) : m.read8 (ea + BitVec.ofNat 64 i) = bs.getD i 0#8 := by
    have hi' : i < bs.length := by omega
    rw [hread8 i hi']
    simp [List.getD, hi']
  simp only [Mem.read64, append32_4x8_eq_sig (_ ++ _ ++ _ ++ _), word64OfBytesLE, word32OfBytesLE]
  have h0 : m.read8 (ea + 0#64) = bs.getD 0 0#8 := hr 0 (by omega)
  have h1 : m.read8 (ea + 1#64) = bs.getD 1 0#8 := hr 1 (by omega)
  have h2 : m.read8 (ea + 2#64) = bs.getD 2 0#8 := hr 2 (by omega)
  have h3 : m.read8 (ea + 3#64) = bs.getD 3 0#8 := hr 3 (by omega)
  have h4 : m.read8 (ea + 4#64) = bs.getD 4 0#8 := hr 4 (by omega)
  have h5 : m.read8 (ea + 5#64) = bs.getD 5 0#8 := hr 5 (by omega)
  have h6 : m.read8 (ea + 6#64) = bs.getD 6 0#8 := hr 6 (by omega)
  have h7 : m.read8 (ea + 7#64) = bs.getD 7 0#8 := hr 7 (by omega)
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

/-- `SYS_rt_sigprocmask` (`135`) with `oldset = 0` (`rb.x2 = 0#64`) unblocking a pending `SIGABRT`
    (`(pend &&& ~~~evalRtSigprocmaskUpdate (rb.x0.truncate 32) mask setBs) = SIGABRT_BIT`) under
    `SIG_DFL` terminates execution immediately with `.Signaled 6#7` (`exitCode = 134#64`,
    `signal = some 6`). -/
private theorem extract_sig_io_fs_tail {s : State} {acts : BitVec 32 → SigAction}
    {mask pend : BitVec 64} {outBytes errBytes : List (BitVec 8)}
    {dqFs : Iris.DFrac} {entries : FsPath → Option FsEntry}
    (hrel : MachineRelProp s
      (fragSigActions acts • (fragSigMask mask • (fragSigPending pend •
        (fragStdout outBytes • (fragStderr errBytes • fragFsEntries dqFs entries)))))) :
    s.sigActions = acts ∧ s.sigMask = mask ∧ s.sigPending = pend ∧
      ProcessOutcome.traceStreamBytes .stdout s.trace = outBytes ∧
      ProcessOutcome.traceStreamBytes .stderr s.trace = errBytes ∧
      s.fs.entries = entries := by
  rcases hrel with ⟨_, _, _, _, _, _, _, _, _, _, hso, hse, hfs, _, hsa, _, _, hsm, hsp, _⟩
  have hent : s.fs.entries = entries := by
    obtain ⟨_, v, hag, hrelv⟩ := hfs
    cases Iris.toAgree.inj (Iris.OFE.Dist.of_eq (n := 0) hag)
    exact hrelv.1
  exact ⟨hsa, hsm, hsp, hso.2.2, hse.2.2, hent⟩

private theorem deliver_sigabrt_eq (s2 : State)
    (hdeliv : (s2.sigPending &&& ~~~s2.sigMask) = SIGABRT_BIT)
    (hdisp : (s2.sigActions LINUX_SIGABRT).handler = SIG_DFL) :
    (let deliverable := s2.sigPending &&& ~~~s2.sigMask
      if deliverable == 0#64 then s2
      else if deliverable == SIGABRT_MASK then
        let s3 := s2.setSigPending (s2.sigPending &&& ~~~SIGABRT_MASK)
        let disp := (s3.getSigAction LINUX_SIGABRT).handler
        if disp == SIG_DFL then s3.setStatus (.Signaled 6#7)
        else if disp == SIG_IGN then s3
        else s3.setStatus (.Exception "unmodeled signal handler delivery")
      else s2.setStatus (.Exception "unmodeled pending signal delivery")) =
    (s2.setSigPending (s2.sigPending &&& ~~~SIGABRT_MASK)).setStatus (.Signaled 6#7) := by
  dsimp only
  rw [hdeliv]
  change (if (SIGABRT_BIT == 0#64) = true then s2
    else if (SIGABRT_BIT == SIGABRT_MASK) = true then
      let s3 := s2.setSigPending (s2.sigPending &&& ~~~SIGABRT_MASK)
      if (s2.sigActions LINUX_SIGABRT).handler == SIG_DFL then s3.setStatus (.Signaled 6#7)
      else if (s2.sigActions LINUX_SIGABRT).handler == SIG_IGN then s3
      else s3.setStatus (.Exception "unmodeled signal handler delivery")
    else s2.setStatus (.Exception "unmodeled pending signal delivery")) = _
  rw [hdisp]; rfl

private theorem rt_sigprocmask_deliver_sigabrt_core {onExit : ProcessOutcome → Prop}
    {mon : Bool} {s : State} {rb : MachineRegs} {setBs : List (BitVec 8)}
    {acts : BitVec 32 → SigAction} {mask pend : BitVec 64}
    {outBytes errBytes : List (BitVec 8)} {entries : FsPath → Option FsEntry}
    (hrun : s.status = .Running)
    (hva : UserVaMapped s.mem)
    (hmov : s.sve.pendingMovprfx = none)
    (hrb : MachineRegs.ofState s = rb)
    (hfetch : Program.pureMem.fetchState s = some (.system false 0#16))
    (hcanRead : s.mem.canRead rb.x1 setBs.length = true)
    (hr8 : ∀ (i : Nat) (hi : i < setBs.length), s.mem.read8 (rb.x1 + BitVec.ofNat 64 i) = setBs[i])
    (hacts : s.sigActions = acts) (hmask : s.sigMask = mask) (hpend : s.sigPending = pend)
    (hout : ProcessOutcome.traceStreamBytes .stdout s.trace = outBytes)
    (herr : ProcessOutcome.traceStreamBytes .stderr s.trace = errBytes)
    (hent : s.fs.entries = entries)
    (hnr : rb.x8 = SYS_RT_SIGPROCMASK)
    (hhow : ValidRtSigprocmaskHow (rb.x0.truncate 32))
    (hset_ne : rb.x1 ≠ 0#64) (hset_len : setBs.length = 8)
    (hold_case : rb.x2 = 0#64 ∨ (rb.x2 ≠ 0#64 ∧ s.mem.canWrite rb.x2 8 = true))
    (hsz : rb.x3 = 8#64)
    (hdeliv : (pend &&& ~~~evalRtSigprocmaskUpdate (rb.x0.truncate 32) mask setBs) = SIGABRT_BIT)
    (hdfl : (acts LINUX_SIGABRT).handler = SIG_DFL)
    (hexit : ∀ fs : FsState, fs.entries = entries →
      onExit { exitCode := 134#64, signal := some 6, stdout := outBytes, stderr := errBytes, fs := fs }) :
    SafeRunMon onExit mon s := by
  have hcr8 : s.mem.canRead rb.x1 8 = true := by rwa [← hset_len]
  have hallR : s.mem.allPerm (·.r) rb.x1 8 = true := (Bool.and_eq_true _ _).mp hcr8 |>.1
  have hva_le1 : rb.x1.toNat + 8 ≤ USER_VA_LIMIT := va_bound_of_canRead hva (by decide) (by decide) hcr8
  have hlim_eq : (BitVec.ofNat 64 USER_VA_LIMIT).toNat = USER_VA_LIMIT := by decide
  have hbound1 : decide (rb.x1.toNat + 8 ≤ (BitVec.ofNat 64 USER_VA_LIMIT).toNat) = true :=
    decide_eq_true (by omega)
  have hr64 : s.mem.read64 rb.x1 = word64OfBytesLE setBs 0 :=
    mem_read64_zero_eq_word64OfBytesLE s.mem rb.x1 setBs hset_len hr8
  have hx8 : s.readReg64 Reg.x8 = rb.x8 := by rw [← hrb]; rfl
  have hx0_32 : s.readReg32 Reg.x0 = rb.x0.truncate 32 := by
    have hx0 : s.readReg64 Reg.x0 = rb.x0 := by rw [← hrb]; rfl
    change (s.readReg64 Reg.x0).truncate 32 = _; rw [hx0]
  have hx1 : s.readReg64 Reg.x1 = rb.x1 := by rw [← hrb]; rfl
  have hx2 : s.readReg64 Reg.x2 = rb.x2 := by rw [← hrb]; rfl
  have hx3 : s.readReg64 Reg.x3 = 8#64 := by rw [← hsz, ← hrb]; rfl
  have hset_bne : (rb.x1 != 0#64) = true := bne_iff_ne.mpr hset_ne
  have hset_beq : (rb.x1 == 0#64) = false := beq_eq_false_iff_ne.mpr hset_ne
  have hhow_guard : (rb.x0.truncate 32 != 0#32 && rb.x0.truncate 32 != 1#32 &&
      rb.x0.truncate 32 != 2#32) = false := by
    rcases hhow with hh | hh | hh <;> (rw [hh]; rfl)
  let newMask := evalRtSigprocmaskUpdate (rb.x0.truncate 32) mask setBs
  have hnm_eq : ((if rb.x0.truncate 32 == 0#32 then mask ||| word64OfBytesLE setBs 0
      else if rb.x0.truncate 32 == 1#32 then mask &&& ~~~word64OfBytesLE setBs 0
      else word64OfBytesLE setBs 0) &&& ~~~SIG_UNBLOCKABLE_MASK) = newMask := rfl
  refine SafeRunMonCore.step hrun (by simp [arm64ExclMonReady, hfetch]) (step_pureMem_exists_of_running hrun) fun s' hstep => ?_
  obtain ⟨sRaw, sve', hsRaw, _, _, rfl⟩ := (step_pureMem_svc_iff hrun hfetch hmov).mp hstep
  have hsRaw_eq : sRaw = execRtSigprocmask s := by
    have hd : Syscall.standard s sRaw ↔ sRaw = execRtSigprocmask s := by
      unfold Syscall.standard Syscall.dispatch
      rw [hx8, hnr]; rfl
    exact hd.mp hsRaw
  rw [hsRaw_eq]
  rcases hold_case with hold | ⟨hold_ne, hcw8⟩
  · let s2 := ((s.setSigMask newMask).writeReg64 Reg.x0 0#64).advancePC
    let s3 := s2.setSigPending (s2.sigPending &&& ~~~SIGABRT_MASK)
    have hexec : execRtSigprocmask s = s3.setStatus (.Signaled 6#7) := by
      unfold execRtSigprocmask AsmCore.execRtSigprocmask
      dsimp only
      dsimp only [CpuState.readReg32, CpuState.sigMask] at hx0_32 hmask
      rw [hx0_32, hx1, hx2, hold, hx3]
      have hdisp : ((s.os.setSigMask newMask).setSigPending (pend &&& ~~~SIGABRT_BIT) |>.getSigAction LINUX_SIGABRT).handler = SIG_DFL := by
        change (s.sigActions LINUX_SIGABRT).handler = SIG_DFL
        rw [hacts, hdfl]
      have hsp1 : (s.os.setSigMask newMask).sigPending = pend := hpend
      have hsm1 : (s.os.setSigMask newMask).sigMask = newMask := rfl
      have hdeliv' : pend &&& ~~~newMask = SIGABRT_BIT := hdeliv
      rw [hbound1, hr64, hmask]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hset_bne,
        Bool.not_true, Bool.and_false, hallR, hcr8, hhow_guard, hset_beq, hnm_eq,
        beq_self_eq_true, hsp1, hsm1, show SIGABRT_MASK = SIGABRT_BIT from rfl]
      rw [hdeliv', hdisp]
      have hpend_eq : s2.sigPending = pend := hpend
      dsimp only [s3]
      rw [hpend_eq]
      rfl
    have hwrap : wrapSvcState s (execRtSigprocmask s) = { s3.setStatus (.Signaled 6#7) with exclMon := none } := by
      rw [hexec]
      exact wrapSvcState_eq_of_preserves_frozen (fun _ _ => rfl) rfl
    rw [hwrap]
    refine SafeRunMonCore.signaled rfl ?_
    show onExit (ProcessOutcome.ofSignal 6#7 { { s3.setStatus (.Signaled 6#7) with exclMon := none } with sve := sve' })
    have htr3 : ({ { s3.setStatus (.Signaled 6#7) with exclMon := none } with sve := sve' } : State).trace = s.trace := rfl
    have hfs3 : ({ { s3.setStatus (.Signaled 6#7) with exclMon := none } with sve := sve' } : State).fs = s.fs := rfl
    simp only [ProcessOutcome.ofSignal, htr3, hfs3, hout, herr]
    exact hexit s.fs hent
  · have hva_le2 : rb.x2.toNat + 8 ≤ USER_VA_LIMIT := va_bound_of_canWrite hva (by decide) (by decide) hcw8
    have hbound2 : decide (rb.x2.toNat + 8 ≤ (BitVec.ofNat 64 USER_VA_LIMIT).toNat) = true :=
      decide_eq_true (by omega)
    have hold_beq : (rb.x2 == 0#64) = false := beq_eq_false_iff_ne.mpr hold_ne
    let s1 := s.setSigMask newMask
    let s2 := ((s1.setMem (s.mem.writeBytes rb.x2 (leBytes64 mask))).writeReg64 Reg.x0 0#64).advancePC
    let s3 := s2.setSigPending (s2.sigPending &&& ~~~SIGABRT_MASK)
    have hexec : execRtSigprocmask s = s3.setStatus (.Signaled 6#7) := by
      unfold execRtSigprocmask AsmCore.execRtSigprocmask
      dsimp only
      dsimp only [CpuState.readReg32, CpuState.sigMask] at hx0_32 hmask
      rw [hx0_32, hx1, hx2, hx3]
      have hdisp : ((s.os.setSigMask newMask).setSigPending (pend &&& ~~~SIGABRT_BIT) |>.getSigAction LINUX_SIGABRT).handler = SIG_DFL := by
        change (s.sigActions LINUX_SIGABRT).handler = SIG_DFL
        rw [hacts, hdfl]
      have hsp1 : (s.os.setSigMask newMask).sigPending = pend := hpend
      have hsm1 : (s.os.setSigMask newMask).sigMask = newMask := rfl
      have hdeliv' : pend &&& ~~~newMask = SIGABRT_BIT := hdeliv
      rw [hbound1, hbound2, hr64, hmask]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hset_bne,
        Bool.not_true, Bool.and_false, Bool.or_false, hallR, hcr8, hhow_guard, hset_beq,
        hold_beq, hnm_eq, hcw8, hsp1, hsm1, show SIGABRT_MASK = SIGABRT_BIT from rfl]
      rw [hdeliv', hdisp]
      have hpend_eq : s2.sigPending = pend := hpend
      dsimp only [s3]
      rw [hpend_eq]
      rfl
    have hwrap : wrapSvcState s (execRtSigprocmask s) = { s3.setStatus (.Signaled 6#7) with exclMon := none } := by
      rw [hexec]
      exact wrapSvcState_eq_of_preserves_frozen
        (fun a hf => writeBytes_preserves_frozen (by simp only [leBytes64, List.length_cons, List.length_nil]; exact hcw8) a hf) rfl
    rw [hwrap]
    refine SafeRunMonCore.signaled rfl ?_
    show onExit (ProcessOutcome.ofSignal 6#7 { { s3.setStatus (.Signaled 6#7) with exclMon := none } with sve := sve' })
    have htr3 : ({ { s3.setStatus (.Signaled 6#7) with exclMon := none } with sve := sve' } : State).trace = s.trace := rfl
    have hfs3 : ({ { s3.setStatus (.Signaled 6#7) with exclMon := none } with sve := sve' } : State).fs = s.fs := rfl
    simp only [ProcessOutcome.ofSignal, htr3, hfs3, hout, herr]
    exact hexit s.fs hent

theorem step_sys_rt_sigprocmask_deliver_sigabrt {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {dqSet dqFs : Iris.DFrac} {setBs : List (BitVec 8)}
    {acts : BitVec 32 → SigAction} {mask pend : BitVec 64}
    {outBytes errBytes : List (BitVec 8)} {entries : FsPath → Option FsEntry}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_RT_SIGPROCMASK)
    (hhow : ValidRtSigprocmaskHow (rb.x0.truncate 32))
    (hset_ne : rb.x1 ≠ 0#64)
    (hset_len : setBs.length = 8)
    (hold : rb.x2 = 0#64)
    (hsz : rb.x3 = 8#64)
    (hdeliv : (pend &&& ~~~evalRtSigprocmaskUpdate (rb.x0.truncate 32) mask setBs) = SIGABRT_BIT)
    (hdfl : (acts LINUX_SIGABRT).handler = SIG_DFL)
    (hexit : ∀ fs : FsState, fs.entries = entries →
      onExit { exitCode := 134#64, signal := some 6, stdout := outBytes, stderr := errBytes, fs := fs }) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 svc0Word)) ∗
      ownFrag (fragRegs rb) ∗
      ownFrag (fragPtsTo rb.x1 dqSet setBs) ∗
      ownFrag (fragSigActions acts) ∗
      ownFrag (fragSigMask mask) ∗
      ownFrag (fragSigPending pend) ∗
      ownFrag (fragStdout outBytes) ∗
      ownFrag (fragStderr errBytes) ∗
      ownFrag (fragFsEntries dqFs entries)) ⊢
      ExecAtRaw onExit pc := by
  apply execAtRaw_of_safeRunMon
  refine Iris.BI.forall_intro fun mon => Iris.BI.forall_intro fun s => ?_
  apply Iris.BI.wand_intro
  apply Iris.BI.wand_intro
  let tail := fragSigActions acts • (fragSigMask mask • (fragSigPending pend •
    (fragStdout outBytes • (fragStderr errBytes • fragFsEntries dqFs entries))))
  have hcomb :
      iprop(((ownFrag (fragCodeAt pc (leBytes32 svc0Word)) ∗
        ownFrag (fragRegs rb) ∗
        ownFrag (fragPtsTo rb.x1 dqSet setBs) ∗
        ownFrag (fragSigActions acts) ∗
        ownFrag (fragSigMask mask) ∗
        ownFrag (fragSigPending pend) ∗
        ownFrag (fragStdout outBytes) ∗
        ownFrag (fragStderr errBytes) ∗
        ownFrag (fragFsEntries dqFs entries)) ∗
        ⌜s.status = .Running ∧ s.pc = pc⌝) ∗ StateInterpMon mon s) ⊢
      iprop(⌜s.status = .Running ∧ s.pc = pc⌝ ∗
        (StateInterpMon mon s ∗ ownFrag (fragCodeAt pc (leBytes32 svc0Word) •
          (fragRegs rb • (fragPtsTo rb.x1 dqSet setBs • tail))))) := by
    simp only [tail, ownFrag_op]
    exact (Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans
      (Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl Iris.BI.sep_symm))
  refine hcomb.trans ?_
  refine pure_sep_elim_l fun ⟨hrun, hpc⟩ => ?_
  refine (stateInterpOomMon_ownFrag_rel_va_sig_inv_mon_hw false mon s _).trans ?_
  refine (Iris.BI.pure_mono (PROP := Iris.UPred WorldUR) ?_).trans Iris.BIUpdate.intro
  rintro ⟨hva, _, ⟨_, hmov⟩, hrel, _, _⟩
  have hr_code : MachineRelProp s (fragCodeAt pc (leBytes32 svc0Word)) :=
    machineRelProp_mono hrel ⟨_, rfl⟩
  have hrest1 := machineRelProp_mono hrel ⟨_, Iris.ORA.comm⟩
  have hrb : MachineRegs.ofState s = rb := (exclOptRel_op_some_frame_none hrest1.1).2
  have hrest2 := machineRelProp_mono hrest1 ⟨_, Iris.ORA.comm⟩
  obtain ⟨_, hcanRead, _, hr8⟩ := canRead_and_readBytes_of_fragPtsTo hrest2
  obtain ⟨hacts, hmask, hpend, hout, herr, hent⟩ :=
    extract_sig_io_fs_tail (machineRelProp_mono hrest2 ⟨_, Iris.ORA.comm⟩)
  have hfetch : Program.pureMem.fetchState s = some (.system false 0#16) :=
    fetchState_of_fragCodeAt_word (bf := Iris.UORA.unit) hpc halign decode_svc0Word (by
      rw [Iris.ORA.comm, Iris.UORA.unit_left_id]; exact hr_code)
  exact rt_sigprocmask_deliver_sigabrt_core hrun hva hmov hrb hfetch hcanRead hr8
    hacts hmask hpend hout herr hent hnr hhow hset_ne hset_len (Or.inl hold) hsz hdeliv hdfl hexit

/-- `SYS_rt_sigprocmask` (`135`) with non-null writable `oldset` (`rb.x2 ≠ 0#64`,
    `ptsToUninit rb.x2 8`) unblocking a pending `SIGABRT` under `SIG_DFL` writes `leBytes64 mask`
    and terminates immediately with `.Signaled 6#7` (`exitCode = 134#64`, `signal = some 6`). -/
theorem step_sys_rt_sigprocmask_deliver_sigabrt_old {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {dqSet dqFs : Iris.DFrac} {setBs : List (BitVec 8)}
    {acts : BitVec 32 → SigAction} {mask pend : BitVec 64}
    {outBytes errBytes : List (BitVec 8)} {entries : FsPath → Option FsEntry}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_RT_SIGPROCMASK)
    (hhow : ValidRtSigprocmaskHow (rb.x0.truncate 32))
    (hset_ne : rb.x1 ≠ 0#64)
    (hset_len : setBs.length = 8)
    (hold_ne : rb.x2 ≠ 0#64)
    (hsz : rb.x3 = 8#64)
    (hdeliv : (pend &&& ~~~evalRtSigprocmaskUpdate (rb.x0.truncate 32) mask setBs) = SIGABRT_BIT)
    (hdfl : (acts LINUX_SIGABRT).handler = SIG_DFL)
    (hexit : ∀ fs : FsState, fs.entries = entries →
      onExit { exitCode := 134#64, signal := some 6, stdout := outBytes, stderr := errBytes, fs := fs }) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 svc0Word)) ∗
      ownFrag (fragRegs rb) ∗
      ownFrag (fragPtsTo rb.x1 dqSet setBs) ∗
      ownFrag (fragPtsToUninit rb.x2 8) ∗
      ownFrag (fragSigActions acts) ∗
      ownFrag (fragSigMask mask) ∗
      ownFrag (fragSigPending pend) ∗
      ownFrag (fragStdout outBytes) ∗
      ownFrag (fragStderr errBytes) ∗
      ownFrag (fragFsEntries dqFs entries)) ⊢
      ExecAtRaw onExit pc := by
  apply execAtRaw_of_safeRunMon
  refine Iris.BI.forall_intro fun mon => Iris.BI.forall_intro fun s => ?_
  apply Iris.BI.wand_intro
  apply Iris.BI.wand_intro
  let tail := fragSigActions acts • (fragSigMask mask • (fragSigPending pend •
    (fragStdout outBytes • (fragStderr errBytes • fragFsEntries dqFs entries))))
  have hcomb :
      iprop(((ownFrag (fragCodeAt pc (leBytes32 svc0Word)) ∗
        ownFrag (fragRegs rb) ∗
        ownFrag (fragPtsTo rb.x1 dqSet setBs) ∗
        ownFrag (fragPtsToUninit rb.x2 8) ∗
        ownFrag (fragSigActions acts) ∗
        ownFrag (fragSigMask mask) ∗
        ownFrag (fragSigPending pend) ∗
        ownFrag (fragStdout outBytes) ∗
        ownFrag (fragStderr errBytes) ∗
        ownFrag (fragFsEntries dqFs entries)) ∗
        ⌜s.status = .Running ∧ s.pc = pc⌝) ∗ StateInterpMon mon s) ⊢
      iprop(⌜s.status = .Running ∧ s.pc = pc⌝ ∗
        (StateInterpMon mon s ∗ ownFrag (fragCodeAt pc (leBytes32 svc0Word) •
          (fragRegs rb • (fragPtsTo rb.x1 dqSet setBs • (fragPtsToUninit rb.x2 8 • tail)))))) := by
    simp only [tail, ownFrag_op]
    exact (Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans
      (Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl Iris.BI.sep_symm))
  refine hcomb.trans ?_
  refine pure_sep_elim_l fun ⟨hrun, hpc⟩ => ?_
  refine (stateInterpOomMon_ownFrag_rel_va_sig_inv_mon_hw false mon s _).trans ?_
  refine (Iris.BI.pure_mono (PROP := Iris.UPred WorldUR) ?_).trans Iris.BIUpdate.intro
  rintro ⟨hva, _, ⟨_, hmov⟩, hrel, _, _⟩
  have hr_code : MachineRelProp s (fragCodeAt pc (leBytes32 svc0Word)) :=
    machineRelProp_mono hrel ⟨_, rfl⟩
  have hrest1 := machineRelProp_mono hrel ⟨_, Iris.ORA.comm⟩
  have hrb : MachineRegs.ofState s = rb := (exclOptRel_op_some_frame_none hrest1.1).2
  have hrest2 := machineRelProp_mono hrest1 ⟨_, Iris.ORA.comm⟩
  obtain ⟨_, hcanRead, _, hr8⟩ := canRead_and_readBytes_of_fragPtsTo hrest2
  have hrest2b := machineRelProp_mono hrest2 ⟨_, Iris.ORA.comm⟩
  obtain ⟨_, hcw8⟩ := canWrite_of_fragPtsToUninit hrest2b
  obtain ⟨hacts, hmask, hpend, hout, herr, hent⟩ :=
    extract_sig_io_fs_tail (machineRelProp_mono hrest2b ⟨_, Iris.ORA.comm⟩)
  have hfetch : Program.pureMem.fetchState s = some (.system false 0#16) :=
    fetchState_of_fragCodeAt_word (bf := Iris.UORA.unit) hpc halign decode_svc0Word (by
      rw [Iris.ORA.comm, Iris.UORA.unit_left_id]; exact hr_code)
  exact rt_sigprocmask_deliver_sigabrt_core hrun hva hmov hrb hfetch hcanRead hr8
    hacts hmask hpend hout herr hent hnr hhow hset_ne hset_len (Or.inr ⟨hold_ne, hcw8⟩) hsz hdeliv hdfl hexit

/-- `SYS_ioctl` (`29`) on an open `.localFile` descriptor (`fragFdOwn fd dq entry` for ANY `dq`)
    with a terminal-only command (`isTtyOnlyIoctl (rb.x1.truncate 32) = true`)
    returns `-ENOTTY` in `X0` without modifying memory or descriptors. -/
theorem step_sys_ioctl_file {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {fd : BitVec 64} {dq : Iris.DFrac} {entry : FdEntry}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_IOCTL)
    (hnonneg : (rb.x0.truncate 32).slt 0#32 = false)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hkind : entry.kind = .localFile)
    (hcmd : isTtyOnlyIoctl (rb.x1.truncate 32) = true := by decide) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 svc0Word)) ∗
      (ownFrag (fragRegs rb) ∗ ownFrag (fragFdOwn fd dq entry)) ∗
      ((ownFrag (fragRegs { rb with x0 := -ENOTTY }) ∗ ownFrag (fragFdOwn fd dq entry)) -∗
        ExecAtRaw onExit (pc + 4#64))) ⊢
      ExecAtRaw onExit pc := by
  have h := step_exec_det_svc_raw (onExit := onExit) (pc := pc)
    (P := iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragFdOwn fd dq entry)))
    (Q := fun pc' => iprop(⌜pc' = pc + 4#64⌝ ∗
      (ownFrag (fragRegs { rb with x0 := -ENOTTY }) ∗ ownFrag (fragFdOwn fd dq entry))))
    halign ?_
  · exact (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl cont_eq_elim)).trans h
  · intro mon s hrun hpc
    have hdrop :
        iprop(StateInterpMon mon s ∗ ownFrag (fragCodeAt pc (leBytes32 svc0Word)) ∗
          (ownFrag (fragRegs rb) ∗ ownFrag (fragFdOwn fd dq entry))) ⊢
        iprop(StateInterpMon mon s ∗ ownFrag (fragRegs rb • fragFdOwn fd dq entry)) := by
      rw [ownFrag_op]
      exact Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right
    refine hdrop.trans ?_
    refine (assert_pure_l (stateInterpMon_ownFrag_rel mon s _)).trans ?_
    refine pure_sep_elim_l fun hrel0 => ?_
    have hrb : MachineRegs.ofState s = rb := (exclOptRel_op_some_frame_none hrel0.1).2
    have hr_fd : MachineRelProp s (fragFdOwn fd dq entry) :=
      machineRelProp_mono hrel0 ⟨_, Iris.ORA.comm⟩
    have hsfd : s.fs.fds fd = some entry := by
      by_cases h0 : (fd == 0#64) = true
      · exfalso
        have hf0 : (fragFdOwn fd dq entry).fds 0#64 = some (.discard, badAgreeFd) := by
          simp [fragFdOwn, h0]
        exact (hr_fd.2.2.2.2.2.2.2.1.2 0#64 _ hf0).1.1 rfl
      · have hf1 : (fragFdOwn fd dq entry).fds fd = some (dq, Iris.toAgree ⟨entry⟩) := by
          simp [fragFdOwn, h0]
        obtain ⟨_, _, e0, he0, hs0⟩ := hr_fd.2.2.2.2.2.2.2.1.2 fd _ hf1
        have heq : (⟨entry⟩ : DiscreteVal FdEntry) = ⟨e0⟩ :=
          Iris.toAgree.inj (Iris.OFE.Dist.of_eq (n := 0) he0)
        cases heq
        exact fdsEntryRel_eq_of_ne_stdio (by rw [hkind]; intro h; cases h) hs0
    have hx8 : s.readReg64 Reg.x8 = rb.x8 := by rw [← hrb]; rfl
    have hx0_32 : s.readReg32 Reg.x0 = rb.x0.truncate 32 := by
      have hx0 : s.readReg64 Reg.x0 = rb.x0 := by rw [← hrb]; rfl
      change (s.readReg64 Reg.x0).truncate 32 = _; rw [hx0]
    have hx1_32 : s.readReg32 Reg.x1 = rb.x1.truncate 32 := by
      have hx1 : s.readReg64 Reg.x1 = rb.x1 := by rw [← hrb]; rfl
      change (s.readReg64 Reg.x1).truncate 32 = _; rw [hx1]
    have hnot_fioclex : (rb.x1.truncate 32 == FIOCLEX_W32) = false :=
      Bool.eq_false_iff.mpr fun h => by rw [eq_of_beq h] at hcmd; cases hcmd
    have hnot_fionclex : (rb.x1.truncate 32 == FIONCLEX_W32) = false :=
      Bool.eq_false_iff.mpr fun h => by rw [eq_of_beq h] at hcmd; cases hcmd
    have hnot_fionread : (rb.x1.truncate 32 == FIONREAD_W32) = false :=
      Bool.eq_false_iff.mpr fun h => by rw [eq_of_beq h] at hcmd; cases hcmd
    let s_raw := (s.writeReg64 Reg.x0 (-ENOTTY)).advancePC
    let s_post := { s_raw with exclMon := none }
    have hdet : ∀ sRaw, Syscall.standard s sRaw → wrapSvcState s sRaw = s_post := by
      intro sRaw hsRaw
      have hd : Syscall.standard s sRaw ↔ sRaw = execIoctl s := by
        unfold Syscall.standard Syscall.dispatch
        rw [hx8, hnr]; rfl
      have hsRaw_eq : sRaw = s_raw := by
        rw [hd.mp hsRaw]
        unfold execIoctl AsmCore.execIoctl
        dsimp only []
        dsimp only [CpuState.readReg32, CpuState.fs] at hx0_32 hx1_32 hsfd
        rw [hx0_32, hx1_32]
        obtain ⟨slot, ofd, hlook, _, _, hof⟩ := fs_lookupFdSlot_eq_ok_of_fds hnonneg (by rwa [hfd])
        simp only [FsState.lookupFd, hlook, hof]
        rw [hkind, hnot_fioclex, hnot_fionclex, hnot_fionread, hcmd]
        rfl
      rw [hsRaw_eq]
      exact wrapSvcState_eq_of_preserves_frozen (fun _ _ => rfl) rfl
    refine Iris.BI.exists_intro_trans s_post (pure_sep_intro_l hdet ?_)
    refine (stateInterpMon_ownFrag_bupd_update_anyMon (mon := mon) (mon' := false) (s := s) (s' := s_post)
      (b := fragRegs rb • fragFdOwn fd dq entry)
      (b' := fragRegs { rb with x0 := -ENOTTY } • fragFdOwn fd dq entry) (fun bf hrel => by
        rw [← Iris.ORA.assoc] at hrel ⊢
        refine machineRelProp_update_regs (s := s) (s' := s_post) ?_ rfl rfl ⟨rfl, rfl⟩ rfl rfl rfl rfl rfl rfl hrel rfl rfl
        show MachineRegs.ofState s_raw = _
        simp only [s_raw, MachineRegs.ofState_advancePC, MachineRegs.ofState_writeReg64, hrb]; rfl)
      (fun h => h)
      (fun h => h)).trans ?_
    rw [ownFrag_op]
    apply Iris.BIUpdate.mono
    refine Iris.BI.exists_intro_trans (pc + 4#64) ?_
    refine pure_sep_intro_l ⟨hrun, by simp [s_post, s_raw, CpuState.advancePC, CpuState.writeReg64, hpc]⟩ ?_
    exact Iris.BI.sep_mono .rfl (pure_sep_intro_l rfl .rfl)

private theorem countP_set_true_of_mem {l : List Nat} (hnd : l.Nodup) {p q : Nat → Bool}
    {i0 : Nat} (hmem : i0 ∈ l) (hp0 : p i0 = false) (hq0 : q i0 = true)
    (heq : ∀ i ∈ l, i ≠ i0 → q i = p i) :
    l.countP q = l.countP p + 1 := by
  induction l with
  | nil => nomatch hmem
  | cons a rest ih =>
    obtain ⟨ha_not_mem, hnd_rest⟩ := List.nodup_cons.mp hnd
    by_cases hai : a = i0
    · subst hai
      have hrest_eq : rest.countP q = rest.countP p :=
        List.countP_congr fun i hi => by
          have hne : i ≠ a := fun h => ha_not_mem (h ▸ hi)
          rw [heq i (List.mem_cons_of_mem _ hi) hne]
      simp [hp0, hq0, hrest_eq]
    · have hmem_rest : i0 ∈ rest := by
        rcases List.mem_cons.mp hmem with rfl | hr
        · exact absurd rfl hai
        · exact hr
      have hqa : q a = p a := heq a (List.mem_cons_self ..) hai
      have hih := ih hnd_rest hmem_rest (fun i hi hne => heq i (List.mem_cons_of_mem _ hi) hne)
      simp only [List.countP_cons, hqa, hih]
      omega

/-- `SYS_close` (`57`) on an exclusive open dynamic descriptor `fragFdOwn fd (.own 1) entry`
    (`3 ≤ fd.toNat ∧ fd.toNat < 1024`, `entry.kind = .localFile ∨ entry.kind = .localDir`)
    closes the descriptor, restores `fragFdCredit 1`, and returns `0` in `X0`. -/
private theorem freeDynamicFds_setFd_none (fs : FsState) (fd : BitVec 64) (entry : FdEntry)
    (hrange : 3 ≤ fd.toNat ∧ fd.toNat < FsState.maxOpenFds)
    (hsfd : fs.fds fd = some entry) :
    freeDynamicFds (fs.setFd fd none) = freeDynamicFds fs + 1 := by
  unfold freeDynamicFds
  have hi0 : BitVec.ofNat 64 (fd.toNat - 3 + 3) = fd := by
    have hadd : fd.toNat - 3 + 3 = fd.toNat := by omega
    rw [hadd, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine countP_set_true_of_mem (l := List.range (FsState.maxOpenFds - 3))
    List.nodup_range (i0 := fd.toNat - 3)
    (List.mem_range.mpr (by unfold FsState.maxOpenFds at hrange ⊢; omega))
    ?_ ?_ ?_
  · rw [hi0, hsfd]; rfl
  · rw [hi0, fs_fds_setFd_self fs fd none]; rfl
  · intro i hi hne
    have hlt : i < FsState.maxOpenFds - 3 := List.mem_range.mp hi
    have hne_bv : BitVec.ofNat 64 (i + 3) ≠ fd := by
      intro heq
      have hval : (BitVec.ofNat 64 (i + 3)).toNat = fd.toNat := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat] at hval
      unfold FsState.maxOpenFds at hlt hrange
      omega
    rw [fs_fds_setFd_none_ne fs hne_bv]

theorem step_sys_close {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {fd : BitVec 64} {entry : FdEntry}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_CLOSE)
    (hnonneg : (rb.x0.truncate 32).slt 0#32 = false)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hrange : 3 ≤ fd.toNat ∧ fd.toNat < FsState.maxOpenFds)
    (hkind : entry.kind = .localFile ∨ entry.kind = .localDir) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 svc0Word)) ∗
      (ownFrag (fragRegs rb) ∗ ownFrag (fragFdOwn fd (.own 1) entry)) ∗
      ((ownFrag (fragRegs { rb with x0 := 0#64 }) ∗ ownFrag (fragFdCredit 1)) -∗
        ExecAtRaw onExit (pc + 4#64))) ⊢
      ExecAtRaw onExit pc := by
  have h := step_exec_det_svc_raw (onExit := onExit) (pc := pc)
    (P := iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragFdOwn fd (.own 1) entry)))
    (Q := fun pc' => iprop(⌜pc' = pc + 4#64⌝ ∗
      (ownFrag (fragRegs { rb with x0 := 0#64 }) ∗ ownFrag (fragFdCredit 1))))
    halign ?_
  · exact (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl cont_eq_elim)).trans h
  · intro mon s hrun hpc
    have hdrop :
        iprop(StateInterpMon mon s ∗ ownFrag (fragCodeAt pc (leBytes32 svc0Word)) ∗
          (ownFrag (fragRegs rb) ∗ ownFrag (fragFdOwn fd (.own 1) entry))) ⊢
        iprop(StateInterpMon mon s ∗ ownFrag (fragRegs rb • fragFdOwn fd (.own 1) entry)) := by
      rw [ownFrag_op]
      exact Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right
    refine hdrop.trans ?_
    refine (assert_pure_l (stateInterpMon_ownFrag_rel mon s _)).trans ?_
    refine pure_sep_elim_l fun hrel0 => ?_
    have hrb : MachineRegs.ofState s = rb := (exclOptRel_op_some_frame_none hrel0.1).2
    have hr_fd : MachineRelProp s (fragFdOwn fd (.own 1) entry) :=
      machineRelProp_mono hrel0 ⟨_, Iris.ORA.comm⟩
    have hfd_ne0_prop : fd ≠ 0#64 := fun heq => by
      have h0 : fd.toNat = 0 := congrArg BitVec.toNat heq; omega
    have hfd_ne0 : (fd == 0#64) = false := beq_eq_false_iff_ne.mpr hfd_ne0_prop
    have hfrag_fd : (fragFdOwn fd (.own 1) entry).fds fd =
        some (.own 1, Iris.toAgree ⟨entry⟩) := by
      change (if (fd == 0#64) = true then _ else if (fd == fd) = true then _ else _) = _
      simp only [hfd_ne0, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
    have hinv : FsOfdInv s.fs :=
      hr_fd.2.2.2.2.2.2.2.1.1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨fd, by
        change ((fragFdOwn fd (.own 1) entry).fds fd).isSome = true; rw [hfrag_fd]; rfl⟩)))))
    have hsfd : s.fs.fds fd = some entry := by
      obtain ⟨_, _, e0, he0, hs0⟩ := hr_fd.2.2.2.2.2.2.2.1.2 fd _ hfrag_fd
      have heq : (⟨entry⟩ : DiscreteVal FdEntry) = ⟨e0⟩ :=
        Iris.toAgree.inj (Iris.OFE.Dist.of_eq (n := 0) he0)
      cases heq
      exact fdsEntryRel_eq_of_ne_stdio (by rcases hkind with hk | hk <;> rw [hk] <;> intro h <;> cases h) hs0
    have hx8 : s.readReg64 Reg.x8 = rb.x8 := by rw [← hrb]; rfl
    have hx0_32 : s.readReg32 Reg.x0 = rb.x0.truncate 32 := by
      have hx0 : s.readReg64 Reg.x0 = rb.x0 := by rw [← hrb]; rfl
      change (s.readReg64 Reg.x0).truncate 32 = _; rw [hx0]
    let s_raw := ((s.setFs (s.fs.setFd fd none)).writeReg64 Reg.x0 0#64).advancePC
    let s_post := { s_raw with exclMon := none }
    have hdet : ∀ sRaw, Syscall.standard s sRaw → wrapSvcState s sRaw = s_post := by
      intro sRaw hsRaw
      have hd : Syscall.standard s sRaw ↔ sRaw = execClose s := by
        unfold Syscall.standard Syscall.dispatch
        rw [hx8, hnr]; rfl
      have hsRaw_eq : sRaw = s_raw := by
        rw [hd.mp hsRaw]
        unfold execClose AsmCore.execClose
        dsimp only []
        dsimp only [CpuState.readReg32, CpuState.fs] at hx0_32 hsfd
        rw [hx0_32]
        obtain ⟨slot, ofd, hlook, _, _, hof⟩ := fs_lookupFdSlot_eq_ok_of_fds hnonneg (by rwa [hfd])
        simp only [FsState.lookupFd, hlook, hof, hfd]
        have hcl : (s.os.fs.setFd fd none).closeStdio fd = s.os.fs.setFd fd none := by
          simp [FsState.closeStdio, AsmCore.ProcFsState.closeStdio, show ¬ fd.toNat < 3 by omega]
        rcases hkind with hk | hk <;> (rw [hk]; simp only [hcl]; rfl)
      rw [hsRaw_eq]
      exact wrapSvcState_eq_of_preserves_frozen (fun _ _ => rfl) rfl
    refine Iris.BI.exists_intro_trans s_post (pure_sep_intro_l hdet ?_)
    refine (stateInterpMon_ownFrag_bupd_update_anyMon (mon := mon) (mon' := false) (s := s) (s' := s_post)
      (b := fragRegs rb • fragFdOwn fd (.own 1) entry)
      (b' := fragRegs { rb with x0 := 0#64 } • fragFdCredit 1) (fun bf hrel => by
        rcases hrel with ⟨hr_r, hr_tp, hr_d, hr_c, hr_v, hr_b, hr_p, hr_f, hr_fc, hr_si, hr_so, hr_se, hr_fs, hr_vas, hr_sa, hr_sas, hr_excl, hr_sm, hr_sp⟩
        obtain ⟨hbf_r, _⟩ := exclOptRel_op_some_frame_none
          (show ExclOptRel (fun r => MachineRegs.ofState s = r) ((fragRegs rb).regs • bf.regs) from hr_r)
        have hbf_fd_none : bf.fds fd = none := by
          cases hbff : bf.fds fd with
          | none => rfl
          | some p2 =>
            rcases p2 with ⟨dq2, ag2⟩
            have hl : ((fragRegs rb • fragFdOwn fd (.own 1) entry) • bf).fds fd =
                some (Iris.DFrac.own 1 • dq2, Iris.ORA.op (Iris.toAgree ⟨entry⟩) ag2) := by
              change (fragFdOwn fd (.own 1) entry).fds fd • bf.fds fd = _
              rw [hfrag_fd, hbff]; rfl
            obtain ⟨_, hdq_op, _⟩ := hr_f.2 fd _ hl
            exact False.elim (Iris.DFrac.own_whole_exclusive.exclusive0_l dq2 hdq_op.validN)
        have hfd_ne1 : (1#64 : BitVec 64) ≠ fd := fun h => by subst h; simp at hrange
        have hfd_ne2 : (2#64 : BitVec 64) ≠ fd := fun h => by subst h; simp at hrange
        have hfd1_eq : (s.fs.setFd fd none).fds 1#64 = s.fs.fds 1#64 := fs_fds_setFd_none_ne s.fs hfd_ne1
        have hfd2_eq : (s.fs.setFd fd none).fds 2#64 = s.fs.fds 2#64 := fs_fds_setFd_none_ne s.fs hfd_ne2
        refine ⟨?_, hr_tp, hr_d, hr_c, hr_v, hr_b, hr_p, ?_, ?_, ?_, ?_, ?_, hr_fs, hr_vas, hr_sa, hr_sas, hr_excl, hr_sm, hr_sp⟩
        · show ExclOptRel (fun r => MachineRegs.ofState s_post = r)
            ((fragRegs { rb with x0 := 0#64 }).regs • bf.regs)
          rw [hbf_r]
          show MachineRegs.ofState s_raw = { rb with x0 := 0#64 }
          simp only [s_raw, MachineRegs.ofState_advancePC, MachineRegs.ofState_writeReg64]
          have hfs_r : MachineRegs.ofState (s.setFs (s.fs.setFd fd none)) = MachineRegs.ofState s := rfl
          rw [hfs_r, hrb]; rfl
        · refine ⟨fun _ => fsOfdInv_setFd_none hinv fd, fun k x hk_x => ?_⟩
          have hne_k : k ≠ fd := fun h => by
            subst h; change bf.fds k = some x at hk_x; rw [hbf_fd_none] at hk_x; cases hk_x
          have hprev : ((fragRegs rb • fragFdOwn fd (.own 1) entry) • bf).fds k = some x := by
            change (fragFdOwn fd (.own 1) entry).fds k • bf.fds k = some x
            have hown_none : (fragFdOwn fd (.own 1) entry).fds k = none := by
              change (if (fd == 0#64) = true then _ else if (k == fd) = true then _ else _) = none
              simp only [hfd_ne0, beq_eq_false_iff_ne.mpr hne_k, Bool.false_eq_true, ↓reduceIte]
            rw [hown_none]; exact hk_x
          obtain ⟨hne0, hdq_x, e0, hag_x, hs0⟩ := hr_f.2 k x hprev
          exact ⟨hne0, hdq_x, e0, hag_x, fdsEntryRel_congr (fs_fds_setFd_none_ne s.fs hne_k) hs0⟩
        · show 1 + bf.fdCredit.val ≤ freeDynamicFds (s.fs.setFd fd none)
          have hbf_fc : bf.fdCredit.val ≤ freeDynamicFds s.fs := by
            change 0 + bf.fdCredit.val ≤ freeDynamicFds s.fs at hr_fc; omega
          have hinc := freeDynamicFds_setFd_none s.fs fd entry hrange hsfd
          omega
        · show ExclOptRel (StdinViewRel s_post.os bf.stdout) bf.stdin
          change ExclOptRel (StdinViewRel s.os bf.stdout) bf.stdin at hr_si
          cases hsi : bf.stdin with
          | none => trivial
          | some z =>
            rw [hsi] at hr_si
            cases z with
            | invalid => exact hr_si
            | excl v =>
              rcases v with ⟨v⟩
              cases v with
              | batch _ =>
                obtain ⟨hnoCh, hstd0, pos, h0, hposEq, hq, hdp⟩ := hr_si
                refine ⟨hnoCh, hstd0, pos, ?_, hposEq, hq, hdp⟩
                exact (fs_fds_setFd_none_ne s.fs hfd_ne0_prop.symm).trans h0
              | interactive _ _ _ _ _ _ _ =>
                obtain ⟨hk1, hk2, hk3, hcl, h0, h0_cl, h1, h1_cl, h2, h2_cl, hpos, hplen, hdp, hq⟩ := hr_si
                refine ⟨hk1, hk2, hk3, hcl,
                  (fun ho => by
                    obtain ⟨off0, hoff0, hget0⟩ := h0 ho
                    exact ⟨off0, hoff0, (fs_fds_setFd_none_ne s.fs hfd_ne0_prop.symm).trans hget0⟩),
                  (fun hcl0 => (fs_fds_setFd_none_ne s.fs hfd_ne0_prop.symm).trans (h0_cl hcl0)),
                  (fun ho1 => hfd1_eq.symm ▸ h1 ho1),
                  (fun hc1 => hfd1_eq.symm ▸ h1_cl hc1),
                  (fun ho2 => hfd2_eq.symm ▸ h2 ho2),
                  (fun hc2 => hfd2_eq.symm ▸ h2_cl hc2),
                  hpos, hplen, hdp, hq⟩
        · show ExclOptRel (StdoutViewRel s_post.os bf.stderr) bf.stdout
          change ExclOptRel (StdoutViewRel s.os bf.stderr) bf.stdout at hr_so
          cases hso : bf.stdout with
          | none => trivial
          | some z =>
            rw [hso] at hr_so
            cases z with
            | invalid => exact hr_so
            | excl v =>
              rcases v with ⟨v⟩
              cases v with
              | channel _ => exact hr_so
              | batch _ => exact ⟨hr_so.1, hfd1_eq.symm ▸ hr_so.2.1, hr_so.2.2⟩
        · show ExclOptRel (StderrViewRel s_post.os) bf.stderr
          change ExclOptRel (StderrViewRel s.os) bf.stderr at hr_se
          cases hse : bf.stderr with
          | none => trivial
          | some z =>
            rw [hse] at hr_se
            cases z with
            | invalid => exact hr_se
            | excl v =>
              rcases v with ⟨v⟩
              cases v with
              | inChannel => trivial
              | batch _ => exact ⟨hr_se.1, hfd2_eq.symm ▸ hr_se.2.1, hr_se.2.2⟩)
      (fun h => h)
      (fun h => h)).trans ?_
    rw [ownFrag_op]
    apply Iris.BIUpdate.mono
    refine Iris.BI.exists_intro_trans (pc + 4#64) ?_
    refine pure_sep_intro_l ⟨hrun, congrArg (· + 4#64) hpc⟩ ?_
    exact Iris.BI.sep_mono .rfl (pure_sep_intro_l rfl .rfl)



/-! ## Initial-World Memory Pool, `MachineViewRel` Initialization, & Process Adequacy -/

def memPoolFrag (m : Memory) (dom : BitVec 64 → Bool) : MachineFrag where
  dataMem := fun a =>
    if dom a then
      if m.perm a == some Perm.rw then
        if !m.isLazyFree a then
          some (.inr (.own 1, Iris.toAgree ⟨m.read8 a⟩))
        else
          none
      else if (m.perm a == some Perm.ro || m.perm a == some Perm.rx) && !m.isLazyFree a then
        some (.inr (.discard, Iris.toAgree ⟨m.read8 a⟩))
      else
        none
    else
      none
  codeMem := fun a =>
    if dom a && m.perm a == some Perm.rx && !m.isLazyFree a then
      some (Iris.toAgree ⟨m.read8 a⟩)
    else
      none
  os := {}

abbrev rangeDom (addr : BitVec 64) (len : Nat) : BitVec 64 → Bool :=
  rangeDomCore addr len

theorem memPoolFrag_false (m : Memory) :
    memPoolFrag m (fun _ => false) = Iris.UORA.unit :=
  memPoolFragCore_false m

theorem memPoolFrag_disjoint (m : Memory) {dom1 dom2 : BitVec 64 → Bool}
    (hdisj : ∀ a, !(dom1 a && dom2 a) = true) :
    memPoolFrag m (fun a => dom1 a || dom2 a) = memPoolFrag m dom1 • memPoolFrag m dom2 :=
  memPoolFragCore_disjoint m hdisj

theorem memPoolFrag_carve (m : Memory) {dom sub : BitVec 64 → Bool}
    (hsub : ∀ a, sub a = true → dom a = true) :
    memPoolFrag m dom = memPoolFrag m sub • memPoolFrag m (fun a => dom a && !sub a) :=
  memPoolFragCore_carve m hsub

theorem memPoolFrag_range_rx (m : Memory) (addr : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length ≤ 2 ^ 64)
    (hrx : ∀ i (hi : i < bs.length),
      m.perm (addr + BitVec.ofNat 64 i) = some Perm.rx ∧
      m.isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
      m.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi) :
    memPoolFrag m (rangeDom addr bs.length) =
      fragCodeAt addr bs • fragPtsTo addr .discard bs :=
  memPoolFragCore_range_rx m addr bs hlen hrx

theorem memPoolFrag_range_ro (m : Memory) (addr : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length ≤ 2 ^ 64)
    (hro : ∀ i (hi : i < bs.length),
      m.perm (addr + BitVec.ofNat 64 i) = some Perm.ro ∧
      m.isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
      m.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi) :
    memPoolFrag m (rangeDom addr bs.length) = fragPtsTo addr .discard bs :=
  memPoolFragCore_range_ro m addr bs hlen hro

theorem memPoolFrag_range_rw (m : Memory) (addr : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length ≤ 2 ^ 64)
    (hrw : ∀ i (hi : i < bs.length),
      m.perm (addr + BitVec.ofNat 64 i) = some Perm.rw ∧
      m.isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
      m.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi) :
    memPoolFrag m (rangeDom addr bs.length) = fragPtsTo addr (.own 1) bs :=
  memPoolFragCore_range_rw m addr bs hlen hrw

/-- Exclusive-monitor-tracked trace adequacy theorem (`SafeRunTraceMon ... false [s0] s0`). -/
theorem adequacy_safeRunTraceMon_raw {onExit : ProcessOutcome → Prop} {onStop : State → Prop}
    {s0 : State} {entryPc : BitVec 64} {f0 : MachineFrag}
    (hrun : s0.status = .Running)
    (hpc : s0.pc = entryPc)
    (hva : UserVaMapped s0.mem)
    (hrel : MachineRelProp s0 f0)
    (hexec : iprop(ownFrag f0 ∗ ownStopAllowed onStop) ⊢ ExecAtRaw onExit entryPc)
    (hsig : SigStateInv s0 := by decide)
    (hinv : s0.fpcr = 0#32 := by rfl)
    (hmon : ExclMonOptRel false f0.exclMon := by first | assumption | trivial)
    (hmov : s0.sve.pendingMovprfx = none := by rfl)
    (hhw : HwMonRel arm64LinuxCpuView s0 f0.hwMon := by
      first | assumption | exact ⟨trivial, (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩) :
    SafeRunTraceMon onExit (fun _ st => onStop st) false [s0] s0 :=
  adequacy_safeRunTraceMon_raw_core arm64ModelArch hrun hpc hva hrel hexec hsig ⟨hinv, hmov⟩ hmon hhw

theorem adequacy_safeRunOr_raw {onExit : ProcessOutcome → Prop} {onStop : State → Prop}
    {s0 : State} {entryPc : BitVec 64} {f0 : MachineFrag}
    (hrun : s0.status = .Running)
    (hpc : s0.pc = entryPc)
    (hva : UserVaMapped s0.mem)
    (hrel : MachineRelProp s0 f0)
    (hexec : iprop(ownFrag f0 ∗ ownStopAllowed onStop) ⊢ ExecAtRaw onExit entryPc)
    (hsig : SigStateInv s0 := by decide)
    (hinv : s0.fpcr = 0#32 := by rfl)
    (hmon : ExclMonOptRel false f0.exclMon := by first | assumption | trivial)
    (hmov : s0.sve.pendingMovprfx = none := by rfl)
    (hhw : HwMonRel arm64LinuxCpuView s0 f0.hwMon := by
      first | assumption | exact ⟨trivial, (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩) :
    SafeRunOr onExit onStop s0 :=
  adequacy_safeRunOr_raw_core arm64ModelArch hrun hpc hva hrel hexec hsig ⟨hinv, hmov⟩ hmon hhw

theorem adequacy_safeRun_raw {onExit : ProcessOutcome → Prop} {s0 : State} {entryPc : BitVec 64}
    {f0 : MachineFrag}
    (hrun : s0.status = .Running)
    (hpc : s0.pc = entryPc)
    (hva : UserVaMapped s0.mem)
    (hrel : MachineRelProp s0 f0)
    (hexec : ownFrag f0 ⊢ ExecAtRaw onExit entryPc)
    (hsig : SigStateInv s0 := by decide)
    (hinv : s0.fpcr = 0#32 := by rfl)
    (hmon : ExclMonOptRel false f0.exclMon := by first | assumption | trivial)
    (hmov : s0.sve.pendingMovprfx = none := by rfl)
    (hhw : HwMonRel arm64LinuxCpuView s0 f0.hwMon := by
      first | assumption | exact ⟨trivial, (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩) :
    SafeRun onExit s0 :=
  adequacy_safeRun_raw_core arm64ModelArch hrun hpc hva hrel hexec hsig ⟨hinv, hmov⟩ hmon hhw

theorem processRunsTo_mono_oom {prog : Program} {s0 : State} {post : ProcessOutcome → Prop}
    {oom : State → Prop} {tracePost : ProcessOutcome → List Effect → Prop}
    (h : SingleProcessRunsTo prog s0 post (fun _ => False) tracePost) :
    SingleProcessRunsTo prog s0 post oom tracePost :=
  processRunsTo_mono_oom_core arm64MachineOpLaws h

theorem adequacy_processRunsTo_or_stop_raw {onExit : ProcessOutcome → Prop}
    {onStop : State → Prop} {oom : State → Prop} {s0 : State} {entryPc : BitVec 64}
    {f0 : MachineFrag}
    (hrun : s0.status = .Running)
    (hpc : s0.pc = entryPc)
    (hva : UserVaMapped s0.mem)
    (hrel : MachineRelProp s0 f0)
    (hexec : iprop(ownFrag f0 ∗ ownStopAllowed onStop) ⊢ ExecAtRaw onExit entryPc)
    (hsig : SigStateInv s0 := by decide)
    (hinv : s0.fpcr = 0#32 := by rfl)
    (hmon : ExclMonOptRel false f0.exclMon := by first | assumption | trivial)
    (hmov : s0.sve.pendingMovprfx = none := by rfl)
    (hhw : HwMonRel arm64LinuxCpuView s0 f0.hwMon := by
      first | assumption | exact ⟨trivial, (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩) :
    SingleProcessRunsTo Program.pureMem s0 onExit oom ∨
      (∃ u, Steps Program.pureMem s0 u ∧ u.status = .Running ∧ onStop u) :=
  adequacy_processRunsTo_or_stop_raw_core arm64ModelArch hrun hpc hva hrel hexec hsig ⟨hinv, hmov⟩ hmon hhw

theorem adequacy_processPartialRunsTo_or_stop_raw {onExit : ProcessOutcome → Prop}
    {onStop : State → Prop} {oom : State → Prop} {s0 : State} {entryPc : BitVec 64}
    {f0 : MachineFrag}
    (hrun : s0.status = .Running)
    (hpc : s0.pc = entryPc)
    (hva : UserVaMapped s0.mem)
    (hrel : MachineRelProp s0 f0)
    (hexec : iprop(ownFrag f0 ∗ ownStopAllowed onStop) ⊢ ExecAtRaw onExit entryPc)
    (hstop_part : ∀ u, u.status = .Running → onStop u →
      SingleProcessPartialRunsTo Program.pureMem u onExit oom)
    (hsig : SigStateInv s0 := by decide)
    (hinv : s0.fpcr = 0#32 := by rfl)
    (hmon : ExclMonOptRel false f0.exclMon := by first | assumption | trivial)
    (hmov : s0.sve.pendingMovprfx = none := by rfl)
    (hhw : HwMonRel arm64LinuxCpuView s0 f0.hwMon := by
      first | assumption | exact ⟨trivial, (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩) :
    SingleProcessPartialRunsTo Program.pureMem s0 onExit oom :=
  adequacy_processPartialRunsTo_or_stop_raw_core arm64ModelArch hrun hpc hva hrel hexec hstop_part hsig ⟨hinv, hmov⟩ hmon hhw

theorem adequacy_processRunsTo_raw {onExit : ProcessOutcome → Prop}
    {oom : State → Prop} {s0 : State} {entryPc : BitVec 64} {f0 : MachineFrag}
    (hrun : s0.status = .Running)
    (hpc : s0.pc = entryPc)
    (hva : UserVaMapped s0.mem)
    (hrel : MachineRelProp s0 f0)
    (hexec : ownFrag f0 ⊢ ExecAtRaw onExit entryPc)
    (hsig : SigStateInv s0 := by decide)
    (hinv : s0.fpcr = 0#32 := by rfl)
    (hmon : ExclMonOptRel false f0.exclMon := by first | assumption | trivial)
    (hmov : s0.sve.pendingMovprfx = none := by rfl)
    (hhw : HwMonRel arm64LinuxCpuView s0 f0.hwMon := by
      first | assumption | exact ⟨trivial, (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩) :
    SingleProcessRunsTo Program.pureMem s0 onExit oom :=
  adequacy_processRunsTo_raw_core arm64ModelArch hrun hpc hva hrel hexec hsig ⟨hinv, hmov⟩ hmon hhw

/-- Exclusive-monitor-tracked OOM-tolerant adequacy theorem (`SafeRunOomOrMon ... false s0`). -/
theorem adequacy_safeRunOomOrMon_raw {onExit : ProcessOutcome → Prop}
    {s0 : State} {entryPc : BitVec 64} {f0 : MachineFrag}
    (hrun : s0.status = .Running)
    (hpc : s0.pc = entryPc)
    (hva : UserVaMapped s0.mem)
    (hrel : MachineRelPropOom true s0 f0)
    (hexec : iprop(ownFrag fragOomAllowed ∗ ownFrag f0) ⊢ ExecAtRaw onExit entryPc)
    (hsig : SigStateInv s0 := by decide)
    (hinv : s0.fpcr = 0#32 := by rfl)
    (hmon : ExclMonOptRel false f0.exclMon := by first | assumption | trivial)
    (hmov : s0.sve.pendingMovprfx = none := by rfl)
    (hhw : HwMonRel arm64LinuxCpuView s0 f0.hwMon := by
      first | assumption | exact ⟨trivial, (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩) :
    SafeRunOomOrMon onExit (fun _ => False) false s0 :=
  adequacy_safeRunOomOrMon_raw_core arm64ModelArch hrun hpc hva hrel hexec hsig ⟨hinv, hmov⟩ hmon hhw

/-- Core OOM-tolerant adequacy theorem for `ExecAtRaw`: initializes the world with
    `allowOom = true` and persistent `ownFrag fragOomAllowed`, deriving
    `SafeRunOom onExit s0` directly without shifting `physMemAvail`. -/
theorem adequacy_safeRunOom_raw {onExit : ProcessOutcome → Prop}
    {s0 : State} {entryPc : BitVec 64} {f0 : MachineFrag}
    (hrun : s0.status = .Running)
    (hpc : s0.pc = entryPc)
    (hva : UserVaMapped s0.mem)
    (hrel : MachineRelPropOom true s0 f0)
    (hexec : iprop(ownFrag fragOomAllowed ∗ ownFrag f0) ⊢ ExecAtRaw onExit entryPc)
    (hsig : SigStateInv s0 := by decide)
    (hinv : s0.fpcr = 0#32 := by rfl)
    (hmon : ExclMonOptRel false f0.exclMon := by first | assumption | trivial)
    (hmov : s0.sve.pendingMovprfx = none := by rfl)
    (hhw : HwMonRel arm64LinuxCpuView s0 f0.hwMon := by
      first | assumption | exact ⟨trivial, (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩) :
    SafeRunOom onExit s0 :=
  adequacy_safeRunOom_raw_core arm64ModelArch hrun hpc hva hrel hexec hsig ⟨hinv, hmov⟩ hmon hhw

/-- Direct OOM-tolerant process-level adequacy (`SingleProcessRunsTo Program.pureMem s0 onExit (fun _ => True)`)
    requiring zero `physMemAvail` shifting and supporting arbitrary initial physical memory. -/
theorem adequacy_processRunsTo_oom_raw {onExit : ProcessOutcome → Prop}
    {s0 : State} {entryPc : BitVec 64} {f0 : MachineFrag}
    (hrun : s0.status = .Running)
    (hpc : s0.pc = entryPc)
    (hva : UserVaMapped s0.mem)
    (hrel : MachineRelPropOom true s0 f0)
    (hexec : iprop(ownFrag fragOomAllowed ∗ ownFrag f0) ⊢ ExecAtRaw onExit entryPc)
    (hsig : SigStateInv s0 := by decide)
    (hinv : s0.fpcr = 0#32 := by rfl)
    (hmon : ExclMonOptRel false f0.exclMon := by first | assumption | trivial)
    (hmov : s0.sve.pendingMovprfx = none := by rfl)
    (hhw : HwMonRel arm64LinuxCpuView s0 f0.hwMon := by
      first | assumption | exact ⟨trivial, (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩) :
    SingleProcessRunsTo Program.pureMem s0 onExit (fun _ => True) :=
  adequacy_processRunsTo_oom_raw_core arm64ModelArch hrun hpc hva hrel hexec hsig ⟨hinv, hmov⟩ hmon hhw

/-- Unconditional multi-threaded adequacy (`ProcessRunsTo Program.pureMem (MtState.ofSingle s0)`)
    with zero `ExclMonReady` side-condition. -/
theorem adequacy_mt_processRunsTo_raw {onExit : ProcessOutcome → Prop}
    {oom : MtState → Prop} {s0 : State} {entryPc : BitVec 64} {f0 : MachineFrag}
    (hrun : s0.status = .Running)
    (hpc : s0.pc = entryPc)
    (hva : UserVaMapped s0.mem)
    (hrel : MachineRelProp s0 f0)
    (hexec : ownFrag f0 ⊢ ExecAtRaw onExit entryPc)
    (hsig : SigStateInv s0 := by decide)
    (hinv : s0.fpcr = 0#32 := by rfl)
    (hmon : ExclMonOptRel false f0.exclMon := by first | assumption | trivial)
    (hmov : s0.sve.pendingMovprfx = none := by rfl)
    (hhw : HwMonRel arm64LinuxCpuView s0 f0.hwMon := by
      first | assumption | exact ⟨trivial, (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩) :
    ProcessRunsTo Program.pureMem (MtState.ofSingle s0) onExit oom :=
  (adequacy_safeRunTraceMon_raw (onStop := fun _ => False) hrun hpc hva hrel
    (sep_elim_l.trans hexec) hsig hinv hmon hmov hhw).to_mt_processRunsTo_pureMem
    (singleSigInv_of_sigStateInv hsig)

/-- Unconditional multi-threaded OOM-tolerant adequacy
    (`ProcessRunsTo Program.pureMem (MtState.ofSingle s0) onExit (fun _ => True)`) with zero
    `ExclMonReady` side-condition. -/
theorem adequacy_mt_processRunsTo_oom_raw {onExit : ProcessOutcome → Prop}
    {s0 : State} {entryPc : BitVec 64} {f0 : MachineFrag}
    (hrun : s0.status = .Running)
    (hpc : s0.pc = entryPc)
    (hva : UserVaMapped s0.mem)
    (hrel : MachineRelPropOom true s0 f0)
    (hexec : iprop(ownFrag fragOomAllowed ∗ ownFrag f0) ⊢ ExecAtRaw onExit entryPc)
    (hsig : SigStateInv s0 := by decide)
    (hinv : s0.fpcr = 0#32 := by rfl)
    (hmon : ExclMonOptRel false f0.exclMon := by first | assumption | trivial)
    (hmov : s0.sve.pendingMovprfx = none := by rfl)
    (hhw : HwMonRel arm64LinuxCpuView s0 f0.hwMon := by
      first | assumption | exact ⟨trivial, (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩) :
    ProcessRunsTo Program.pureMem (MtState.ofSingle s0) onExit (fun _ => True) :=
  (adequacy_safeRunOomOrMon_raw hrun hpc hva hrel hexec hsig hinv hmon hmov hhw).to_mt_processRunsTo_oom_pureMem
    (singleSigInv_of_sigStateInv hsig)

/-- Monitor-aware trace-stop adequacy theorem for `ExecAtRaw`: initializes the world with
    `mon = false` and `ownStopTraceMonCore (fun m _ st => onStop m st)`. -/
theorem adequacy_safeRunTraceMon_mon_raw {onExit : ProcessOutcome → Prop}
    {onStop : Bool → State → Prop} {s0 : State} {entryPc : BitVec 64} {f0 : MachineFrag}
    (hrun : s0.status = .Running)
    (hpc : s0.pc = entryPc)
    (hva : UserVaMapped s0.mem)
    (hrel : MachineRelProp s0 f0)
    (hexec : iprop(ownFrag f0 ∗ ownStopTraceMonCore arm64LinuxCpuView RegWidth (fun m _ st => onStop m st)) ⊢
      ExecAtRaw onExit entryPc)
    (hsig : SigStateInv s0 := by decide)
    (hinv : s0.fpcr = 0#32 := by rfl)
    (hmon : ExclMonOptRel false f0.exclMon := by first | assumption | trivial)
    (hmov : s0.sve.pendingMovprfx = none := by rfl)
    (hhw : HwMonRel arm64LinuxCpuView s0 f0.hwMon := by
      first | assumption | exact ⟨trivial, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩) :
    SafeRunTraceMonCore (fun s : State => s.status) (fun s : State => s.os)
      (Step Program.pureMem) (arm64ExclMonReady Program.pureMem) (arm64ExclMonNext Program.pureMem)
      onExit (fun m _ st => onStop m st) false [s0] s0 := by
  let onStopMon : StopPredMonCore State := fun m _ st => onStop m st
  let Pre := iprop(ownFrag f0 ∗ ownStopTraceMonCore arm64LinuxCpuView RegWidth onStopMon)
  have h1 : Pre ⊢
      iprop(⌜s0.status = .Running ∧ s0.pc = entryPc ∧ ([s0] : List State).getLast? = some s0⌝ -∗
        StateInterpTraceHMonCore arm64LinuxCpuView RegWidth onStopMon none [s0] false s0 -∗
        |==> ⌜SafeRunTraceMonCore (fun s : State => s.status) (fun s : State => s.os)
          (Step Program.pureMem) (arm64ExclMonReady Program.pureMem) (arm64ExclMonNext Program.pureMem)
          onExit (addHorizonMonCore onStopMon none) false [s0] s0⌝) := by
    have hs := hexec.trans Iris.BI.and_elim_l
    unfold ExecAtStrictRawCore at hs
    exact (((((hs.trans (Iris.BI.forall_elim (DiscreteVal.mk onStopMon))).trans
      (Iris.BI.forall_elim (none : Option Nat))).trans
      (Iris.BI.forall_elim [s0])).trans (Iris.BI.forall_elim false)).trans (Iris.BI.forall_elim s0))
  have h2 :
      iprop(StateInterpTraceHMonCore arm64LinuxCpuView RegWidth onStopMon none [s0] false s0 ∗ Pre) ⊢
        |==> (⌜SafeRunTraceMonCore (fun s : State => s.status) (fun s : State => s.os)
          (Step Program.pureMem) (arm64ExclMonReady Program.pureMem) (arm64ExclMonNext Program.pureMem)
          onExit (addHorizonMonCore onStopMon none) false [s0] s0⌝ : Iris.UPred WorldUR) := by
    have h1' : Pre ⊢
        iprop(StateInterpTraceHMonCore arm64LinuxCpuView RegWidth onStopMon none [s0] false s0 -∗
          |==> ⌜SafeRunTraceMonCore (fun s : State => s.status) (fun s : State => s.os)
            (Step Program.pureMem) (arm64ExclMonReady Program.pureMem) (arm64ExclMonNext Program.pureMem)
            onExit (addHorizonMonCore onStopMon none) false [s0] s0⌝) :=
      (pure_sep_intro_l_core ⟨hrun, hpc, rfl⟩ h1).trans
        (Iris.BI.sep_symm.trans (Iris.BI.wand_elim .rfl))
    exact Iris.BI.sep_symm.trans ((Iris.BI.sep_mono h1' .rfl).trans (Iris.BI.wand_elim .rfl))
  have h3 :
      iprop(StateInterpTraceHMonCore arm64LinuxCpuView RegWidth onStopMon none [s0] false s0 ∗ Pre) ⊢
        (⌜SafeRunTraceMonCore (fun s : State => s.status) (fun s : State => s.os)
          (Step Program.pureMem) (arm64ExclMonReady Program.pureMem) (arm64ExclMonNext Program.pureMem)
          onExit onStopMon false [s0] s0⌝ : Iris.UPred WorldUR) :=
    (h2.trans bupd_pure_elim_core).trans
      (Iris.BI.pure_mono fun h =>
        h.mono_stop fun _ _ _ hs => hs.elim id fun ⟨_, hsome, _⟩ => nomatch hsome)
  let x0 : WorldUR :=
    (Iris.ORA.op (authStateMonCore arm64LinuxCpuView false s0) (◯V f0),
      (Iris.ORA.op (authStopTraceMonCore (DivW := RegWidth) onStopMon [s0])
        (fragStopTraceMonCore (DivW := RegWidth) onStopMon),
        (Iris.UORA.unit : GhostUR)))
  have hv0 : ✓{0} x0 := by
    refine ⟨?_, ⟨?_, Iris.UORA.unit_valid.validN⟩⟩
    · exact (Iris.View.auth_one_op_frag_validN_iff (R := MachineViewRelCore arm64LinuxCpuView) (n := 0)).mpr
        ⟨hva, hsig, ⟨hinv, hmov⟩, hrel, hmon, hhw⟩
    · refine (Iris.View.auth_one_op_frag_validN_iff (R := StopTraceViewRelCore State RegWidth) (n := 0)).mpr
        ⟨?_, ?_, ?_, EffFragCore.isErasedOnly_unit⟩
      · intro ag hag; injection hag with heq; subst heq; exact .rfl
      · intro _ h; exact nomatch h
      · intro _ _ h; exact nomatch h
  have hop_eq :
      iprop(StateInterpTraceHMonCore arm64LinuxCpuView RegWidth onStopMon none [s0] false s0 ∗ Pre) =
        UPred.ownM x0 := by
    have hsi :
        StateInterpTraceHMonCore arm64LinuxCpuView RegWidth onStopMon none [s0] false s0 =
          UPred.ownM (authStateMonCore arm64LinuxCpuView false s0,
            (authStopTraceMonCore (DivW := RegWidth) onStopMon [s0], (Iris.UORA.unit : GhostUR))) := by
      unfold StateInterpTraceHMonCore StateInterpMonCore StateInterpOomMonCore StopTraceInterpHMonCore stopTraceWorldCore
      rw [← (UPred.ownM_op _ _).to_eq]
      exact congrArg UPred.ownM
        (Prod.ext
          (by change Iris.ORA.op (authStateMonCore arm64LinuxCpuView false s0) Iris.UORA.unit =
                authStateMonCore arm64LinuxCpuView false s0
              rw [Iris.ORA.comm, Iris.UORA.unit_left_id])
          (Prod.ext Iris.UORA.unit_left_id Iris.UORA.unit_left_id))
    have hfr :
        Pre =
          UPred.ownM (◯V f0,
            (fragStopTraceMonCore (DivW := RegWidth) onStopMon, (Iris.UORA.unit : GhostUR))) := by
      dsimp only [Pre]
      change iprop(UPred.ownM (◯V f0,
          (Iris.UORA.unit : StopTraceURCore State RegWidth), (Iris.UORA.unit : GhostUR)) ∗
        UPred.ownM ((Iris.UORA.unit : MachineUR),
          fragStopTraceMonCore (DivW := RegWidth) onStopMon, (Iris.UORA.unit : GhostUR))) = _
      rw [← (UPred.ownM_op _ _).to_eq]
      exact congrArg UPred.ownM
        (Prod.ext
          (by change Iris.ORA.op (◯V f0) Iris.UORA.unit = ◯V f0
              rw [Iris.ORA.comm, Iris.UORA.unit_left_id])
          (Prod.ext Iris.UORA.unit_left_id Iris.UORA.unit_left_id))
    rw [hsi, hfr, ← (UPred.ownM_op _ _).to_eq]
    exact congrArg UPred.ownM (Prod.ext rfl (Prod.ext rfl Iris.UORA.unit_left_id))
  rw [hop_eq] at h3
  exact h3 0 ⟨x0, hv0⟩ (Iris.ORA.ordN_refl _)

/-- Unconditional multi-threaded partial-correctness adequacy with monitor-aware excused stop
    (`ProcessPartialRunsTo Program.pureMem (MtState.ofSingle s0) onExit oom`) with zero
    `ExclMonReady` side-condition. -/
theorem adequacy_mt_processPartialRunsTo_or_stopMon_raw_sig {onExit : ProcessOutcome → Prop}
    {onStop : Bool → State → Prop} {oom : MtState → Prop} {s0 : State} {entryPc : BitVec 64}
    {f0 : MachineFrag}
    (hrun : s0.status = .Running)
    (hpc : s0.pc = entryPc)
    (hva : UserVaMapped s0.mem)
    (hrel : MachineRelProp s0 f0)
    (hexec : iprop(ownFrag f0 ∗ ownStopTraceMonCore arm64LinuxCpuView RegWidth (fun m _ st => onStop m st)) ⊢
      ExecAtRaw onExit entryPc)
    (hstop_part : ∀ (u : State) (mu : MtState) (mon : Bool),
      IsSingleThreadMonOf mu u mon → SingleSigInv u → u.status = .Running → onStop mon u →
      ProcessPartialRunsTo Program.pureMem mu onExit oom)
    (hsig : SigStateInv s0 := by decide)
    (hinv : s0.fpcr = 0#32 := by rfl)
    (hmon : ExclMonOptRel false f0.exclMon := by first | assumption | trivial)
    (hmov : s0.sve.pendingMovprfx = none := by rfl)
    (hhw : HwMonRel arm64LinuxCpuView s0 f0.hwMon := by
      first | assumption | exact ⟨trivial, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩) :
    ProcessPartialRunsTo Program.pureMem (MtState.ofSingle s0) onExit oom :=
  SafeRunTraceMon.to_mt_processPartialRunsTo_mon_pureMem_sig
    (adequacy_safeRunTraceMon_mon_raw hrun hpc hva hrel hexec hsig hinv hmon hmov hhw)
    hstop_part (singleSigInv_of_sigStateInv hsig)

theorem adequacy_mt_processPartialRunsTo_or_stopMon_raw {onExit : ProcessOutcome → Prop}
    {onStop : Bool → State → Prop} {oom : MtState → Prop} {s0 : State} {entryPc : BitVec 64}
    {f0 : MachineFrag}
    (hrun : s0.status = .Running)
    (hpc : s0.pc = entryPc)
    (hva : UserVaMapped s0.mem)
    (hrel : MachineRelProp s0 f0)
    (hexec : iprop(ownFrag f0 ∗ ownStopTraceMonCore arm64LinuxCpuView RegWidth (fun m _ st => onStop m st)) ⊢
      ExecAtRaw onExit entryPc)
    (hstop_part : ∀ (u : State) (mu : MtState) (mon : Bool),
      IsSingleThreadMonOf mu u mon → u.status = .Running → onStop mon u →
      ProcessPartialRunsTo Program.pureMem mu onExit oom)
    (hsig : SigStateInv s0 := by decide)
    (hinv : s0.fpcr = 0#32 := by rfl)
    (hmon : ExclMonOptRel false f0.exclMon := by first | assumption | trivial)
    (hmov : s0.sve.pendingMovprfx = none := by rfl)
    (hhw : HwMonRel arm64LinuxCpuView s0 f0.hwMon := by
      first | assumption | exact ⟨trivial, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩) :
    ProcessPartialRunsTo Program.pureMem (MtState.ofSingle s0) onExit oom :=
  adequacy_mt_processPartialRunsTo_or_stopMon_raw_sig hrun hpc hva hrel hexec
    (fun u mu mon his _ hrun hstop => hstop_part u mu mon his hrun hstop)
    hsig hinv hmon hmov hhw

theorem adequacy_mt_processPartialRunsTo_or_stop_raw_sig {onExit : ProcessOutcome → Prop}
    {onStop : State → Prop} {oom : MtState → Prop} {s0 : State} {entryPc : BitVec 64}
    {f0 : MachineFrag}
    (hrun : s0.status = .Running)
    (hpc : s0.pc = entryPc)
    (hva : UserVaMapped s0.mem)
    (hrel : MachineRelProp s0 f0)
    (hexec : iprop(ownFrag f0 ∗ ownStopAllowed onStop) ⊢ ExecAtRaw onExit entryPc)
    (hstop_part : ∀ (u : State) (mu : MtState) (mon : Bool),
      IsSingleThreadMonOf mu u mon → SingleSigInv u → u.status = .Running → onStop u →
      ProcessPartialRunsTo Program.pureMem mu onExit oom)
    (hsig : SigStateInv s0 := by decide)
    (hinv : s0.fpcr = 0#32 := by rfl)
    (hmon : ExclMonOptRel false f0.exclMon := by first | assumption | trivial)
    (hmov : s0.sve.pendingMovprfx = none := by rfl)
    (hhw : HwMonRel arm64LinuxCpuView s0 f0.hwMon := by
      first | assumption | exact ⟨trivial, (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩) :
    ProcessPartialRunsTo Program.pureMem (MtState.ofSingle s0) onExit oom :=
  (adequacy_safeRunTraceMon_raw hrun hpc hva hrel hexec hsig hinv hmon hmov hhw).to_mt_processPartialRunsTo_pureMem_sig
    hstop_part (singleSigInv_of_sigStateInv hsig)

/-- Unconditional multi-threaded partial-correctness adequacy with excused stop
    (`ProcessPartialRunsTo Program.pureMem (MtState.ofSingle s0) onExit oom`) with zero
    `ExclMonReady` side-condition. -/
theorem adequacy_mt_processPartialRunsTo_or_stop_raw {onExit : ProcessOutcome → Prop}
    {onStop : State → Prop} {oom : MtState → Prop} {s0 : State} {entryPc : BitVec 64}
    {f0 : MachineFrag}
    (hrun : s0.status = .Running)
    (hpc : s0.pc = entryPc)
    (hva : UserVaMapped s0.mem)
    (hrel : MachineRelProp s0 f0)
    (hexec : iprop(ownFrag f0 ∗ ownStopAllowed onStop) ⊢ ExecAtRaw onExit entryPc)
    (hstop_part : ∀ (u : State) (mu : MtState) (mon : Bool),
      IsSingleThreadMonOf mu u mon → u.status = .Running → onStop u →
      ProcessPartialRunsTo Program.pureMem mu onExit oom)
    (hsig : SigStateInv s0 := by decide)
    (hinv : s0.fpcr = 0#32 := by rfl)
    (hmon : ExclMonOptRel false f0.exclMon := by first | assumption | trivial)
    (hmov : s0.sve.pendingMovprfx = none := by rfl)
    (hhw : HwMonRel arm64LinuxCpuView s0 f0.hwMon := by
      first | assumption | exact ⟨trivial, (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩) :
    ProcessPartialRunsTo Program.pureMem (MtState.ofSingle s0) onExit oom :=
  adequacy_mt_processPartialRunsTo_or_stop_raw_sig hrun hpc hva hrel hexec
    (fun u mu mon his _ hrun hstop => hstop_part u mu mon his hrun hstop)
    hsig hinv hmon hmov hhw

/-- Core OOM-tolerant trace-stop adequacy theorem for `ExecAtRaw`: initializes the world
    with `allowOom = true`, persistent `ownFrag fragOomAllowed`, and `ownStopAllowed onStop`,
    deriving `SafeRunTraceOomCore` with an arbitrary stop predicate `onStop`. -/
theorem adequacy_safeRunTraceOom_raw {onExit : ProcessOutcome → Prop}
    {onStop : State → Prop} {s0 : State} {entryPc : BitVec 64} {f0 : MachineFrag}
    (hrun : s0.status = .Running)
    (hpc : s0.pc = entryPc)
    (hva : UserVaMapped s0.mem)
    (hrel : MachineRelPropOom true s0 f0)
    (hexec : iprop(ownFrag fragOomAllowed ∗ ownFrag f0 ∗ ownStopAllowed onStop) ⊢
      ExecAtRaw onExit entryPc)
    (hsig : SigStateInv s0 := by decide)
    (hinv : s0.fpcr = 0#32 := by rfl)
    (hmon : ExclMonOptRel false f0.exclMon := by first | assumption | trivial)
    (hmov : s0.sve.pendingMovprfx = none := by rfl)
    (hhw : HwMonRel arm64LinuxCpuView s0 f0.hwMon := by
      first | assumption | exact ⟨trivial, (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩) :
    SafeRunTraceOomCore (fun u : State => u.status) (fun u : State => u.os)
      (Step Program.pureMem) onExit
      (oomRelaxStopCore (fun u : State => u.status) (fun u : State => u.os)
        (Step Program.pureMem) onExit (fun _ u => onStop u))
      [s0] s0 :=
  adequacy_safeRunTraceOom_raw_core arm64ModelArch hrun hpc hva hrel hexec hsig ⟨hinv, hmov⟩ hmon hhw

/-- Exclusive-monitor-tracked OOM-tolerant trace-stop adequacy theorem for `ExecAtRaw` with
    monitor-aware `onStop : Bool → State → Prop`: initializes the world with `allowOom = true`,
    `mon = false`, persistent `ownFrag fragOomAllowed`, and `ownStopTraceMonCore`, deriving
    `SafeRunTraceOomMon`. -/
theorem adequacy_safeRunTraceOomMon_mon_raw {onExit : ProcessOutcome → Prop}
    {onStop : Bool → State → Prop} {s0 : State} {entryPc : BitVec 64} {f0 : MachineFrag}
    (hrun : s0.status = .Running)
    (hpc : s0.pc = entryPc)
    (hva : UserVaMapped s0.mem)
    (hrel : MachineRelPropOom true s0 f0)
    (hexec : iprop(ownFrag fragOomAllowed ∗ ownFrag f0 ∗
        ownStopTraceMonCore arm64LinuxCpuView RegWidth (fun m _ st => onStop m st)) ⊢
      ExecAtRaw onExit entryPc)
    (hsig : SigStateInv s0 := by decide)
    (hinv : s0.fpcr = 0#32 := by rfl)
    (hmon : ExclMonOptRel false f0.exclMon := by first | assumption | trivial)
    (hmov : s0.sve.pendingMovprfx = none := by rfl)
    (hhw : HwMonRel arm64LinuxCpuView s0 f0.hwMon := by
      first | assumption | exact ⟨trivial, (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩) :
    SafeRunTraceOomMon onExit
      (oomRelaxStopMonCore (fun u : State => u.status) (fun u : State => u.os)
        (Step Program.pureMem) (arm64ExclMonReady Program.pureMem) (arm64ExclMonNext Program.pureMem)
        onExit (fun m _ st => onStop m st))
      false [s0] s0 := by
  let onStopMon : StopPredMonCore State := fun m _ st => onStop m st
  let Pre := iprop(ownFrag fragOomAllowed ∗ ownFrag f0 ∗
    ownStopTraceMonCore arm64LinuxCpuView RegWidth onStopMon)
  have h1 : Pre ⊢
      iprop(⌜s0.status = .Running ∧ s0.pc = entryPc ∧ ([s0] : List State).getLast? = some s0⌝ -∗
        StateInterpTraceHOomMonCore arm64LinuxCpuView RegWidth onStopMon none [s0] false s0 -∗
        |==> ⌜SafeRunTraceOomMon onExit
          (addHorizonMonCore (oomRelaxStopMonCore (fun u : State => u.status) (fun u : State => u.os)
            (Step Program.pureMem) (arm64ExclMonReady Program.pureMem) (arm64ExclMonNext Program.pureMem)
            onExit onStopMon) none)
          false [s0] s0⌝) := by
    have hs := hexec.trans (Iris.BI.and_elim_r.trans Iris.BI.and_elim_r)
    unfold ExecAtOomPartialRawCore at hs
    exact (((((hs.trans (Iris.BI.forall_elim (DiscreteVal.mk onStopMon))).trans
      (Iris.BI.forall_elim (none : Option Nat))).trans
      (Iris.BI.forall_elim [s0])).trans (Iris.BI.forall_elim false)).trans (Iris.BI.forall_elim s0))
  have h2 :
      iprop(StateInterpTraceHOomMonCore arm64LinuxCpuView RegWidth onStopMon none [s0] false s0 ∗ Pre) ⊢
        |==> (⌜SafeRunTraceOomMon onExit
          (addHorizonMonCore (oomRelaxStopMonCore (fun u : State => u.status) (fun u : State => u.os)
            (Step Program.pureMem) (arm64ExclMonReady Program.pureMem) (arm64ExclMonNext Program.pureMem)
            onExit onStopMon) none)
          false [s0] s0⌝ : Iris.UPred WorldUR) := by
    have h1' : Pre ⊢
        iprop(StateInterpTraceHOomMonCore arm64LinuxCpuView RegWidth onStopMon none [s0] false s0 -∗
          |==> ⌜SafeRunTraceOomMon onExit
            (addHorizonMonCore (oomRelaxStopMonCore (fun u : State => u.status) (fun u : State => u.os)
              (Step Program.pureMem) (arm64ExclMonReady Program.pureMem) (arm64ExclMonNext Program.pureMem)
              onExit onStopMon) none)
            false [s0] s0⌝) :=
      (pure_sep_intro_l_core ⟨hrun, hpc, rfl⟩ h1).trans
        (Iris.BI.sep_symm.trans (Iris.BI.wand_elim .rfl))
    exact Iris.BI.sep_symm.trans ((Iris.BI.sep_mono h1' .rfl).trans (Iris.BI.wand_elim .rfl))
  have h3 :
      iprop(StateInterpTraceHOomMonCore arm64LinuxCpuView RegWidth onStopMon none [s0] false s0 ∗ Pre) ⊢
        (⌜SafeRunTraceOomMon onExit
          (oomRelaxStopMonCore (fun u : State => u.status) (fun u : State => u.os)
            (Step Program.pureMem) (arm64ExclMonReady Program.pureMem) (arm64ExclMonNext Program.pureMem)
            onExit onStopMon)
          false [s0] s0⌝ : Iris.UPred WorldUR) :=
    (h2.trans bupd_pure_elim_core).trans
      (Iris.BI.pure_mono fun h =>
        h.mono_stop fun _ _ _ hs => hs.elim id fun ⟨_, hsome, _⟩ => nomatch hsome)
  have hrel_all : MachineRelPropOom true s0 (fragOomAllowed • f0) := by
    change MachineRelPropOomCore arm64LinuxCpuView true s0 f0 at hrel
    change MachineRelPropOomCore arm64LinuxCpuView true s0 (fragOomAllowedCore • f0)
    rw [machineRelPropOomCore_iff_linux] at hrel ⊢
    rcases hrel with ⟨hr, htp, hex, hic, hd, hc, han, hbrk, _, hfds, hfdc, hsi_, hso, hse, hfs, hva_, hsa, hsas, hsm, hsp, hoom, hmp⟩
    refine ⟨hr, htp, hex, hic, hd, hc, han, hbrk, trivial,
      fdsRel_op_left_no_fs rfl rfl rfl rfl rfl rfl hfds,
      by show 0 + (toLinuxCore f0).os.fdCredit.val ≤ freeDynamicFds (arm64LinuxCpuView.stateOs s0).fs
         exact Nat.zero_add _ ▸ hfdc,
      hsi_, hso, hse, hfs, ?_, hsa, hsas, hsm, hsp, ?_, hmp⟩
    · change VaSlotsRelOomCore arm64LinuxCpuView.vaCfg (arm64LinuxCpuView.stateMem s0)
        (Iris.ORA.op (Iris.UORA.unit : VaAccount) (toLinuxCore f0).os.vaSlots)
      rw [Iris.UORA.unit_left_id]; exact hva_
    · intro ag hag
      change Iris.ORA.op (some (Iris.toAgree (DiscreteVal.mk true))) (toLinuxCore f0).os.oomMode = some ag at hag
      cases hf0 : (toLinuxCore f0).os.oomMode with
      | none => rw [hf0] at hag; injection hag with h; exact h.symm
      | some ag0 =>
        have hag0 := hoom ag0 hf0
        subst hag0
        rw [hf0] at hag
        injection hag with h
        rw [← h]; exact Iris.Agree.idemp
  let x0 : WorldUR :=
    (Iris.ORA.op (authStateOomCore arm64LinuxCpuView true s0) (◯V (fragOomAllowed • f0)),
      (Iris.ORA.op (authStopTraceMonCore (DivW := RegWidth) onStopMon [s0])
        (fragStopTraceMonCore (DivW := RegWidth) onStopMon),
        (Iris.UORA.unit : GhostUR)))
  have hv0 : ✓{0} x0 := by
    refine ⟨?_, ⟨?_, Iris.UORA.unit_valid.validN⟩⟩
    · exact (Iris.View.auth_one_op_frag_validN_iff (R := MachineViewRelCore arm64LinuxCpuView) (n := 0)).mpr
        ⟨hva, hsig, ⟨hinv, hmov⟩, hrel_all,
          by change ExclMonOptRel false (Iris.ORA.op (none : Option (Iris.Excl (DiscreteVal (Option Bool)))) f0.exclMon)
             exact hmon,
          hhw⟩
    · refine (Iris.View.auth_one_op_frag_validN_iff (R := StopTraceViewRelCore State RegWidth) (n := 0)).mpr
        ⟨?_, ?_, ?_, EffFragCore.isErasedOnly_unit⟩
      · intro ag hag; injection hag with heq; subst heq; exact .rfl
      · intro _ h; exact nomatch h
      · intro _ _ h; exact nomatch h
  have hop_eq :
      iprop(StateInterpTraceHOomMonCore arm64LinuxCpuView RegWidth onStopMon none [s0] false s0 ∗ Pre) =
        UPred.ownM x0 := by
    have hsi :
        StateInterpTraceHOomMonCore arm64LinuxCpuView RegWidth onStopMon none [s0] false s0 =
          UPred.ownM (authStateOomCore arm64LinuxCpuView true s0,
            (authStopTraceMonCore (DivW := RegWidth) onStopMon [s0], (Iris.UORA.unit : GhostUR))) := by
      unfold StateInterpTraceHOomMonCore StateInterpOomMonCore StopTraceInterpHMonCore stopTraceWorldCore
      rw [← (UPred.ownM_op _ _).to_eq]
      exact congrArg UPred.ownM
        (Prod.ext
          (by change Iris.ORA.op (authStateOomCore arm64LinuxCpuView true s0) Iris.UORA.unit =
                authStateOomCore arm64LinuxCpuView true s0
              rw [Iris.ORA.comm, Iris.UORA.unit_left_id])
          (Prod.ext Iris.UORA.unit_left_id Iris.UORA.unit_left_id))
    have hfr :
        Pre =
          UPred.ownM (◯V (fragOomAllowed • f0),
            (fragStopTraceMonCore (DivW := RegWidth) onStopMon, (Iris.UORA.unit : GhostUR))) := by
      dsimp only [Pre]
      rw [← (Iris.BI.sep_assoc (PROP := Iris.UPred WorldUR)).to_eq, ← ownFrag_op]
      change iprop(UPred.ownM (◯V (fragOomAllowed • f0),
          (Iris.UORA.unit : StopTraceURCore State RegWidth), (Iris.UORA.unit : GhostUR)) ∗
        UPred.ownM ((Iris.UORA.unit : MachineUR),
          fragStopTraceMonCore (DivW := RegWidth) onStopMon, (Iris.UORA.unit : GhostUR))) = _
      rw [← (UPred.ownM_op _ _).to_eq]
      exact congrArg UPred.ownM
        (Prod.ext
          (by change Iris.ORA.op (◯V (fragOomAllowed • f0)) Iris.UORA.unit = ◯V (fragOomAllowed • f0)
              rw [Iris.ORA.comm, Iris.UORA.unit_left_id])
          (Prod.ext Iris.UORA.unit_left_id Iris.UORA.unit_left_id))
    rw [hsi, hfr, ← (UPred.ownM_op _ _).to_eq]
    exact congrArg UPred.ownM (Prod.ext rfl (Prod.ext rfl Iris.UORA.unit_left_id))
  rw [hop_eq] at h3
  exact h3 0 ⟨x0, hv0⟩ (Iris.ORA.ordN_refl _)

/-- Exclusive-monitor-tracked OOM-tolerant trace-stop adequacy theorem for `ExecAtRaw`:
    initializes the world with `allowOom = true`, `mon = false`, persistent
    `ownFrag fragOomAllowed`, and `ownStopAllowed onStop`, deriving `SafeRunTraceOomMon`. -/
theorem adequacy_safeRunTraceOomMon_raw {onExit : ProcessOutcome → Prop}
    {onStop : State → Prop} {s0 : State} {entryPc : BitVec 64} {f0 : MachineFrag}
    (hrun : s0.status = .Running)
    (hpc : s0.pc = entryPc)
    (hva : UserVaMapped s0.mem)
    (hrel : MachineRelPropOom true s0 f0)
    (hexec : iprop(ownFrag fragOomAllowed ∗ ownFrag f0 ∗ ownStopAllowed onStop) ⊢
      ExecAtRaw onExit entryPc)
    (hsig : SigStateInv s0 := by decide)
    (hinv : s0.fpcr = 0#32 := by rfl)
    (hmon : ExclMonOptRel false f0.exclMon := by first | assumption | trivial)
    (hmov : s0.sve.pendingMovprfx = none := by rfl)
    (hhw : HwMonRel arm64LinuxCpuView s0 f0.hwMon := by
      first | assumption | exact ⟨trivial, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩) :
    SafeRunTraceOomMon onExit
      (oomRelaxStopMonCore (fun u : State => u.status) (fun u : State => u.os)
        (Step Program.pureMem) (arm64ExclMonReady Program.pureMem) (arm64ExclMonNext Program.pureMem)
        onExit (fun _ _ st => onStop st))
      false [s0] s0 :=
  adequacy_safeRunTraceOomMon_mon_raw (onStop := fun _ st => onStop st) hrun hpc hva hrel hexec
    hsig hinv hmon hmov hhw

/-- Direct OOM-tolerant single-thread partial process adequacy (`SingleProcessPartialRunsTo
    Program.pureMem s0 onExit (fun _ => True)`) supporting simultaneous `ownFrag fragOomAllowed`
    and `ownStopAllowed onStop`. -/
theorem adequacy_processPartialRunsTo_oom_or_stop_raw {onExit : ProcessOutcome → Prop}
    {onStop : State → Prop} {s0 : State} {entryPc : BitVec 64} {f0 : MachineFrag}
    (hrun : s0.status = .Running)
    (hpc : s0.pc = entryPc)
    (hva : UserVaMapped s0.mem)
    (hrel : MachineRelPropOom true s0 f0)
    (hexec : iprop(ownFrag fragOomAllowed ∗ ownFrag f0 ∗ ownStopAllowed onStop) ⊢
      ExecAtRaw onExit entryPc)
    (hstop_part : ∀ u, u.status = .Running → onStop u →
      SingleProcessPartialRunsTo Program.pureMem u onExit (fun _ => True))
    (hsig : SigStateInv s0 := by decide)
    (hinv : s0.fpcr = 0#32 := by rfl)
    (hmon : ExclMonOptRel false f0.exclMon := by first | assumption | trivial)
    (hmov : s0.sve.pendingMovprfx = none := by rfl)
    (hhw : HwMonRel arm64LinuxCpuView s0 f0.hwMon := by
      first | assumption | exact ⟨trivial, (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩) :
    SingleProcessPartialRunsTo Program.pureMem s0 onExit (fun _ => True) :=
  adequacy_processPartialRunsTo_oom_or_stop_raw_core arm64ModelArch hrun hpc hva hrel hexec
    hstop_part hsig ⟨hinv, hmov⟩ hmon hhw

/-- Unconditional multi-threaded OOM-tolerant partial process adequacy
    (`ProcessPartialRunsTo Program.pureMem (MtState.ofSingle s0) onExit (fun _ => True)`)
    supporting simultaneous `ownFrag fragOomAllowed` and monitor-aware `ownStopTraceMonCore`
    with zero `ExclMonReady` side-condition. -/
theorem adequacy_mt_processPartialRunsTo_oom_or_stopMon_raw_sig {onExit : ProcessOutcome → Prop}
    {onStop : Bool → State → Prop} {s0 : State} {entryPc : BitVec 64} {f0 : MachineFrag}
    (hrun : s0.status = .Running)
    (hpc : s0.pc = entryPc)
    (hva : UserVaMapped s0.mem)
    (hrel : MachineRelPropOom true s0 f0)
    (hexec : iprop(ownFrag fragOomAllowed ∗ ownFrag f0 ∗
        ownStopTraceMonCore arm64LinuxCpuView RegWidth (fun m _ st => onStop m st)) ⊢
      ExecAtRaw onExit entryPc)
    (hstop_part : ∀ (u : State) (mu : MtState) (mon : Bool),
      IsSingleThreadMonOf mu u mon → SingleSigInv u → u.status = .Running → onStop mon u →
      ProcessPartialRunsTo Program.pureMem mu onExit (fun _ => True))
    (hsig : SigStateInv s0 := by decide)
    (hinv : s0.fpcr = 0#32 := by rfl)
    (hmon : ExclMonOptRel false f0.exclMon := by first | assumption | trivial)
    (hmov : s0.sve.pendingMovprfx = none := by rfl)
    (hhw : HwMonRel arm64LinuxCpuView s0 f0.hwMon := by
      first | assumption | exact ⟨trivial, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩) :
    ProcessPartialRunsTo Program.pureMem (MtState.ofSingle s0) onExit (fun _ => True) :=
  SafeRunTraceOomMon.to_mt_processPartialRunsTo_oom_mon_pureMem_sig
    (adequacy_safeRunTraceOomMon_mon_raw hrun hpc hva hrel hexec hsig hinv hmon hmov hhw)
    hstop_part (singleSigInv_of_sigStateInv hsig)

theorem adequacy_mt_processPartialRunsTo_oom_or_stopMon_raw {onExit : ProcessOutcome → Prop}
    {onStop : Bool → State → Prop} {s0 : State} {entryPc : BitVec 64} {f0 : MachineFrag}
    (hrun : s0.status = .Running)
    (hpc : s0.pc = entryPc)
    (hva : UserVaMapped s0.mem)
    (hrel : MachineRelPropOom true s0 f0)
    (hexec : iprop(ownFrag fragOomAllowed ∗ ownFrag f0 ∗
        ownStopTraceMonCore arm64LinuxCpuView RegWidth (fun m _ st => onStop m st)) ⊢
      ExecAtRaw onExit entryPc)
    (hstop_part : ∀ (u : State) (mu : MtState) (mon : Bool),
      IsSingleThreadMonOf mu u mon → u.status = .Running → onStop mon u →
      ProcessPartialRunsTo Program.pureMem mu onExit (fun _ => True))
    (hsig : SigStateInv s0 := by decide)
    (hinv : s0.fpcr = 0#32 := by rfl)
    (hmon : ExclMonOptRel false f0.exclMon := by first | assumption | trivial)
    (hmov : s0.sve.pendingMovprfx = none := by rfl)
    (hhw : HwMonRel arm64LinuxCpuView s0 f0.hwMon := by
      first | assumption | exact ⟨trivial, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩) :
    ProcessPartialRunsTo Program.pureMem (MtState.ofSingle s0) onExit (fun _ => True) :=
  adequacy_mt_processPartialRunsTo_oom_or_stopMon_raw_sig hrun hpc hva hrel hexec
    (fun u mu mon his _ hrun hstop => hstop_part u mu mon his hrun hstop)
    hsig hinv hmon hmov hhw

theorem adequacy_mt_processPartialRunsTo_oom_or_stop_raw_sig {onExit : ProcessOutcome → Prop}
    {onStop : State → Prop} {s0 : State} {entryPc : BitVec 64} {f0 : MachineFrag}
    (hrun : s0.status = .Running)
    (hpc : s0.pc = entryPc)
    (hva : UserVaMapped s0.mem)
    (hrel : MachineRelPropOom true s0 f0)
    (hexec : iprop(ownFrag fragOomAllowed ∗ ownFrag f0 ∗ ownStopAllowed onStop) ⊢
      ExecAtRaw onExit entryPc)
    (hstop_part : ∀ (u : State) (mu : MtState) (mon : Bool),
      IsSingleThreadMonOf mu u mon → SingleSigInv u → u.status = .Running → onStop u →
      ProcessPartialRunsTo Program.pureMem mu onExit (fun _ => True))
    (hsig : SigStateInv s0 := by decide)
    (hinv : s0.fpcr = 0#32 := by rfl)
    (hmon : ExclMonOptRel false f0.exclMon := by first | assumption | trivial)
    (hmov : s0.sve.pendingMovprfx = none := by rfl)
    (hhw : HwMonRel arm64LinuxCpuView s0 f0.hwMon := by
      first | assumption | exact ⟨trivial, (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩) :
    ProcessPartialRunsTo Program.pureMem (MtState.ofSingle s0) onExit (fun _ => True) :=
  SafeRunTraceOomMon.to_mt_processPartialRunsTo_oom_pureMem_sig
    (adequacy_safeRunTraceOomMon_raw hrun hpc hva hrel hexec hsig hinv hmon hmov hhw)
    hstop_part (singleSigInv_of_sigStateInv hsig)

/-- Unconditional multi-threaded OOM-tolerant partial process adequacy
    (`ProcessPartialRunsTo Program.pureMem (MtState.ofSingle s0) onExit (fun _ => True)`)
    supporting simultaneous `ownFrag fragOomAllowed` and `ownStopAllowed onStop` with zero
    `ExclMonReady` side-condition. -/
theorem adequacy_mt_processPartialRunsTo_oom_or_stop_raw {onExit : ProcessOutcome → Prop}
    {onStop : State → Prop} {s0 : State} {entryPc : BitVec 64} {f0 : MachineFrag}
    (hrun : s0.status = .Running)
    (hpc : s0.pc = entryPc)
    (hva : UserVaMapped s0.mem)
    (hrel : MachineRelPropOom true s0 f0)
    (hexec : iprop(ownFrag fragOomAllowed ∗ ownFrag f0 ∗ ownStopAllowed onStop) ⊢
      ExecAtRaw onExit entryPc)
    (hstop_part : ∀ (u : State) (mu : MtState) (mon : Bool),
      IsSingleThreadMonOf mu u mon → u.status = .Running → onStop u →
      ProcessPartialRunsTo Program.pureMem mu onExit (fun _ => True))
    (hsig : SigStateInv s0 := by decide)
    (hinv : s0.fpcr = 0#32 := by rfl)
    (hmon : ExclMonOptRel false f0.exclMon := by first | assumption | trivial)
    (hmov : s0.sve.pendingMovprfx = none := by rfl)
    (hhw : HwMonRel arm64LinuxCpuView s0 f0.hwMon := by
      first | assumption | exact ⟨trivial, (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩) :
    ProcessPartialRunsTo Program.pureMem (MtState.ofSingle s0) onExit (fun _ => True) :=
  adequacy_mt_processPartialRunsTo_oom_or_stop_raw_sig hrun hpc hva hrel hexec
    (fun u mu mon his _ hrun hstop => hstop_part u mu mon his hrun hstop)
    hsig hinv hmon hmov hhw

theorem memPoolFrag_dataCellRel (m : Memory) (a : BitVec 64) (c : DataCellUR)
    (hc : (memPoolFrag m (fun _ => true)).dataMem a = some c) :
    DataCellRel m a c :=
  memPoolFragCore_dataCellRel (Regs := MachineRegs) m a c hc

theorem memPoolFrag_codeMem_rel (m : Memory) (a : BitVec 64) (ag : CodeCellUR)
    (hc : (memPoolFrag m (fun _ => true)).codeMem a = some ag) :
    ∃ b : BitVec 8, ag = Iris.toAgree ⟨b⟩ ∧ m.perm a = some Perm.rx ∧
      m.isLazyFree a = false ∧ m.read8 a = b :=
  memPoolFragCore_codeMem_rel (Regs := MachineRegs) m a ag hc

local infixr:65 " ⊙ " => Iris.ORA.op

noncomputable abbrev stateBaseFragStructAt (g : VaGranularity) (s : State) : MachineFrag :=
  stateBaseFragStructAtCore arm64LinuxCpuView g s

noncomputable abbrev stateBaseFragStruct (s : State) : MachineFrag :=
  stateBaseFragStructAt .gib64 s

noncomputable def stateBaseFragAt (g : VaGranularity) (s : State) : MachineFrag :=
  fragRegs (MachineRegs.ofState s) ⊙
  fragTpidr (.own 1) s.tpidrEl0 ⊙
  fragBrk s.brkStart s.brk ⊙
  fragPhysMem s.physMemAvail ⊙
  fragFdCredit (freeDynamicFds s.fs) ⊙
  fragVaSlotsAt g (freeVaSlotsAt g s.mem) ⊙
  fragSigActions s.sigActions ⊙
  fragSigAltStack s.sigAltStack ⊙
  fragSigMask s.sigMask ⊙
  fragSigPending s.sigPending ⊙
  fragStdout (ProcessOutcome.traceStreamBytes .stdout s.trace) ⊙
  fragStderr (ProcessOutcome.traceStreamBytes .stderr s.trace) ⊙
  fragFsEntries (.own 1) s.fs.entries ⊙
  memPoolFrag s.mem (fun _ => true)

noncomputable abbrev stateBaseFrag (s : State) : MachineFrag :=
  stateBaseFragAt .gib64 s

theorem stateBaseFragAt_eq_struct (g : VaGranularity) (s : State) :
    stateBaseFragAt g s = stateBaseFragStructAt g s :=
  stateBaseFragAtCore_eq_struct arm64LinuxCpuView g s

theorem stateBaseFrag_eq_struct (s : State) :
    stateBaseFrag s = stateBaseFragStruct s :=
  stateBaseFragAt_eq_struct .gib64 s

theorem machineRelProp_stateBaseFragAt (g : VaGranularity) (s : State)
    (hstd : s.fs.stdioClosed = 0#3 := by rfl)
    (hfd1 : ∃ d, s.fs.fds 1#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true := by
      exact ⟨stdioOutFd, rfl, rfl, rfl⟩)
    (hfd2 : ∃ d, s.fs.fds 2#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true := by
      exact ⟨stdioOutFd, rfl, rfl, rfl⟩)
    (hcwd : s.fs.cwd = rootInodeId := by rfl)
    (humask : s.fs.umask = 0o022#16 := by rfl)
    (hicache : ∀ a, s.mem.perm a = some Perm.rx → 5 ≤ (s.icache a).rank := by
      intro _ _; exact Nat.le_refl 5)
    (hofd : FsOfdInv s.fs := by first | exact fsOfdInv_initFsState _ | exact fsOfdInv_empty) :
    MachineRelProp s (stateBaseFragAt g s) :=
  machineRelPropCore_stateBaseFragAt arm64LinuxCpuView g s hstd hfd1 hfd2 hcwd humask hicache hofd

theorem machineRelProp_stateBaseFrag (s : State)
    (hstd : s.fs.stdioClosed = 0#3 := by rfl)
    (hfd1 : ∃ d, s.fs.fds 1#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true := by
      exact ⟨stdioOutFd, rfl, rfl, rfl⟩)
    (hfd2 : ∃ d, s.fs.fds 2#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true := by
      exact ⟨stdioOutFd, rfl, rfl, rfl⟩)
    (hcwd : s.fs.cwd = rootInodeId := by rfl)
    (humask : s.fs.umask = 0o022#16 := by rfl)
    (hicache : ∀ a, s.mem.perm a = some Perm.rx → 5 ≤ (s.icache a).rank := by
      intro _ _; exact Nat.le_refl 5)
    (hofd : FsOfdInv s.fs := by first | exact fsOfdInv_initFsState _ | exact fsOfdInv_empty) :
    MachineRelProp s (stateBaseFrag s) :=
  machineRelProp_stateBaseFragAt .gib64 s hstd hfd1 hfd2 hcwd humask hicache hofd

theorem initFsState_fds (inputs : ProcessInputs) (k : BitVec 64) :
    (initFsState inputs).fds k =
      if k == 2#64 then some stdioOutFd
      else if k == 1#64 then some stdioOutFd
      else if k == 0#64 then some (stdioStdinFd 0)
      else none :=
  initFsState_fds_core inputs k

theorem initFsState_cwd (inputs : ProcessInputs) :
    (initFsState inputs).cwd = rootInodeId :=
  initFsState_cwd_core inputs

theorem initFsState_umask (inputs : ProcessInputs) :
    (initFsState inputs).umask = 0o022#16 :=
  initFsState_umask_core inputs

theorem initFsState_root_lookupName (inputs : ProcessInputs) :
    (initFsState inputs).tree.lookupName [] = some rootInodeId :=
  initFsState_root_lookupName_core inputs

theorem initFsState_root_pathOf (inputs : ProcessInputs) :
    (initFsState inputs).tree.pathOf rootInodeId = some [] :=
  initFsState_root_pathOf_core inputs

theorem initFsState_root_inode (inputs : ProcessInputs) :
    (initFsState inputs).tree.inodes rootInodeId = some { mode := 0o755#16, content := .dir } :=
  initFsState_root_inode_core inputs

theorem initFsState_root_entries (inputs : ProcessInputs) :
    (initFsState inputs).entries [] = some .dir :=
  initFsState_root_entries_core inputs

theorem freeDynamicFds_initFsState (inputs : ProcessInputs) :
    freeDynamicFds (initFsState inputs) = FsState.maxOpenFds - 3 :=
  freeDynamicFds_initFsState_core inputs

noncomputable abbrev fullStateFragStructAt (g : VaGranularity) (s : State) : MachineFrag :=
  fullStateFragStructAtCore arm64LinuxCpuView g s

noncomputable abbrev fullStateFragStruct (s : State) : MachineFrag :=
  fullStateFragStructAt .gib64 s

noncomputable def fullStateFragAt (g : VaGranularity) (s : State) : MachineFrag :=
  fragStdin s.fs.stdin ⊙
  fragFdOwn 1#64 (.own 1) stdioOutFd ⊙
  fragFdOwn 2#64 (.own 1) stdioOutFd ⊙
  stateBaseFragAt g s

noncomputable abbrev fullStateFrag (s : State) : MachineFrag :=
  fullStateFragAt .gib64 s

theorem fullStateFragAt_eq_struct (g : VaGranularity) (s : State) :
    fullStateFragAt g s = fullStateFragStructAt g s :=
  fullStateFragAtCore_eq_struct arm64LinuxCpuView g s

theorem fullStateFrag_eq_struct (s : State) :
    fullStateFrag s = fullStateFragStruct s :=
  fullStateFragAt_eq_struct .gib64 s

theorem machineRelProp_fullStateFragAt (g : VaGranularity) {s : State}
    (hfd0 : s.fs.fds 0#64 = some (stdioStdinFd 0))
    (hfd1 : s.fs.fds 1#64 = some stdioOutFd)
    (hfd2 : s.fs.fds 2#64 = some stdioOutFd)
    (hstd : s.fs.stdioClosed = 0#3 := by rfl)
    (hpos : s.fs.stdinPos = 0 := by rfl)
    (hq : s.fs.stdinQueue = [] := by rfl)
    (hcwd : s.fs.cwd = rootInodeId := by rfl)
    (humask : s.fs.umask = 0o022#16 := by rfl)
    (hicache : ∀ a, s.mem.perm a = some Perm.rx → 5 ≤ (s.icache a).rank := by
      intro _ _; exact Nat.le_refl 5)
    (hofd : FsOfdInv s.fs := by first | exact fsOfdInv_initFsState _ | exact fsOfdInv_empty) :
    MachineRelProp s (fullStateFragAt g s) :=
  machineRelPropCore_fullStateFragAt arm64LinuxCpuView g hfd0 hfd1 hfd2 hstd hpos hq hcwd humask hicache hofd

theorem machineRelProp_fullStateFrag {s : State}
    (hfd0 : s.fs.fds 0#64 = some (stdioStdinFd 0))
    (hfd1 : s.fs.fds 1#64 = some stdioOutFd)
    (hfd2 : s.fs.fds 2#64 = some stdioOutFd)
    (hstd : s.fs.stdioClosed = 0#3 := by rfl)
    (hpos : s.fs.stdinPos = 0 := by rfl)
    (hq : s.fs.stdinQueue = [] := by rfl)
    (hcwd : s.fs.cwd = rootInodeId := by rfl)
    (humask : s.fs.umask = 0o022#16 := by rfl)
    (hicache : ∀ a, s.mem.perm a = some Perm.rx → 5 ≤ (s.icache a).rank := by
      intro _ _; exact Nat.le_refl 5)
    (hofd : FsOfdInv s.fs := by first | exact fsOfdInv_initFsState _ | exact fsOfdInv_empty) :
    MachineRelProp s (fullStateFrag s) :=
  machineRelProp_fullStateFragAt .gib64 hfd0 hfd1 hfd2 hstd hpos hq hcwd humask hicache hofd

noncomputable abbrev stateBaseFragTreeStructAt (g : VaGranularity) (s : State) : MachineFrag :=
  stateBaseFragTreeStructAtCore arm64LinuxCpuView g s

noncomputable abbrev stateBaseFragTreeStruct (s : State) : MachineFrag :=
  stateBaseFragTreeStructAt .gib64 s

noncomputable def stateBaseFragTreeAt (g : VaGranularity) (s : State) : MachineFrag :=
  stateBaseFragTreeAtCore arm64LinuxCpuView g s

noncomputable abbrev stateBaseFragTree (s : State) : MachineFrag :=
  stateBaseFragTreeAt .gib64 s

theorem stateBaseFragTreeAt_eq_struct (g : VaGranularity) (s : State) :
    stateBaseFragTreeAt g s = stateBaseFragTreeStructAt g s :=
  stateBaseFragTreeAtCore_eq_struct arm64LinuxCpuView g s

theorem stateBaseFragTree_eq_struct (s : State) :
    stateBaseFragTree s = stateBaseFragTreeStruct s :=
  stateBaseFragTreeAt_eq_struct .gib64 s

theorem machineRelProp_stateBaseFragTreeAt (g : VaGranularity) (s : State)
    (hstd : s.fs.stdioClosed = 0#3 := by rfl)
    (hfd1 : ∃ d, s.fs.fds 1#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true := by
      exact ⟨stdioOutFd, rfl, rfl, rfl⟩)
    (hfd2 : ∃ d, s.fs.fds 2#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true := by
      exact ⟨stdioOutFd, rfl, rfl, rfl⟩)
    (hcwd : s.fs.cwd = rootInodeId := by rfl)
    (humask : s.fs.umask = 0o022#16 := by rfl)
    (hicache : ∀ a, s.mem.perm a = some Perm.rx → 5 ≤ (s.icache a).rank := by
      intro _ _; exact Nat.le_refl 5)
    (hofd : FsOfdInv s.fs := by first | exact fsOfdInv_initFsState _ | exact fsOfdInv_empty) :
    MachineRelProp s (stateBaseFragTreeAt g s) :=
  machineRelPropCore_stateBaseFragTreeAt arm64LinuxCpuView g s hstd hfd1 hfd2 hcwd humask hicache hofd

theorem machineRelProp_stateBaseFragTree (s : State)
    (hstd : s.fs.stdioClosed = 0#3 := by rfl)
    (hfd1 : ∃ d, s.fs.fds 1#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true := by
      exact ⟨stdioOutFd, rfl, rfl, rfl⟩)
    (hfd2 : ∃ d, s.fs.fds 2#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true := by
      exact ⟨stdioOutFd, rfl, rfl, rfl⟩)
    (hcwd : s.fs.cwd = rootInodeId := by rfl)
    (humask : s.fs.umask = 0o022#16 := by rfl)
    (hicache : ∀ a, s.mem.perm a = some Perm.rx → 5 ≤ (s.icache a).rank := by
      intro _ _; exact Nat.le_refl 5)
    (hofd : FsOfdInv s.fs := by first | exact fsOfdInv_initFsState _ | exact fsOfdInv_empty) :
    MachineRelProp s (stateBaseFragTree s) :=
  machineRelProp_stateBaseFragTreeAt .gib64 s hstd hfd1 hfd2 hcwd humask hicache hofd

noncomputable abbrev fullStateFragTreeStructAt (g : VaGranularity) (s : State) : MachineFrag :=
  fullStateFragTreeStructAtCore arm64LinuxCpuView g s

noncomputable abbrev fullStateFragTreeStruct (s : State) : MachineFrag :=
  fullStateFragTreeStructAt .gib64 s

noncomputable def fullStateFragTreeAt (g : VaGranularity) (s : State) : MachineFrag :=
  fullStateFragTreeAtCore arm64LinuxCpuView g s

noncomputable abbrev fullStateFragTree (s : State) : MachineFrag :=
  fullStateFragTreeAt .gib64 s

theorem fullStateFragTreeAt_eq_struct (g : VaGranularity) (s : State) :
    fullStateFragTreeAt g s = fullStateFragTreeStructAt g s :=
  fullStateFragTreeAtCore_eq_struct arm64LinuxCpuView g s

theorem fullStateFragTree_eq_struct (s : State) :
    fullStateFragTree s = fullStateFragTreeStruct s :=
  fullStateFragTreeAt_eq_struct .gib64 s

theorem machineRelProp_fullStateFragTreeAt (g : VaGranularity) {s : State}
    (hfd0 : s.fs.fds 0#64 = some (stdioStdinFd 0))
    (hfd1 : s.fs.fds 1#64 = some stdioOutFd)
    (hfd2 : s.fs.fds 2#64 = some stdioOutFd)
    (hstd : s.fs.stdioClosed = 0#3 := by rfl)
    (hpos : s.fs.stdinPos = 0 := by rfl)
    (hq : s.fs.stdinQueue = [] := by rfl)
    (hcwd : s.fs.cwd = rootInodeId := by rfl)
    (humask : s.fs.umask = 0o022#16 := by rfl)
    (hicache : ∀ a, s.mem.perm a = some Perm.rx → 5 ≤ (s.icache a).rank := by
      intro _ _; exact Nat.le_refl 5)
    (hofd : FsOfdInv s.fs := by first | exact fsOfdInv_initFsState _ | exact fsOfdInv_empty) :
    MachineRelProp s (fullStateFragTreeAt g s) :=
  machineRelPropCore_fullStateFragTreeAt arm64LinuxCpuView g hfd0 hfd1 hfd2 hstd hpos hq hcwd humask hicache hofd

theorem machineRelProp_fullStateFragTree {s : State}
    (hfd0 : s.fs.fds 0#64 = some (stdioStdinFd 0))
    (hfd1 : s.fs.fds 1#64 = some stdioOutFd)
    (hfd2 : s.fs.fds 2#64 = some stdioOutFd)
    (hstd : s.fs.stdioClosed = 0#3 := by rfl)
    (hpos : s.fs.stdinPos = 0 := by rfl)
    (hq : s.fs.stdinQueue = [] := by rfl)
    (hcwd : s.fs.cwd = rootInodeId := by rfl)
    (humask : s.fs.umask = 0o022#16 := by rfl)
    (hicache : ∀ a, s.mem.perm a = some Perm.rx → 5 ≤ (s.icache a).rank := by
      intro _ _; exact Nat.le_refl 5)
    (hofd : FsOfdInv s.fs := by first | exact fsOfdInv_initFsState _ | exact fsOfdInv_empty) :
    MachineRelProp s (fullStateFragTree s) :=
  machineRelProp_fullStateFragTreeAt .gib64 hfd0 hfd1 hfd2 hstd hpos hq hcwd humask hicache hofd

theorem loadState_icache {img : ElfImage} {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : State}
    (hload : img.loadState inputs cpu = .ok s0) :
    s0.icache = fun _ => .synced := by
  unfold ElfImage.loadState at hload
  simp only [Bind.bind, Pure.pure, Except.bind, Except.pure] at hload
  by_cases hwf : (!img.WellFormed) = true
  · simp [hwf] at hload
  · simp only [hwf, Bool.false_eq_true, ↓reduceIte] at hload
    by_cases hdirs : (inputs.dirs.any (fun d => hasLeadingSlash d || hasDotDot d)) = true
    · simp [hdirs] at hload
    · simp only [hdirs, Bool.false_eq_true, ↓reduceIte] at hload
      by_cases hfiles : (inputs.files.any (fun (p, bs) =>
          hasLeadingSlash p || hasDotDot p || !decide (bs.length ≤ MAX_LFS_FILESIZE))) = true
      · simp [hfiles] at hload
      · simp only [hfiles, Bool.false_eq_true, ↓reduceIte] at hload
        cases hb : buildInitialStack img inputs with
        | error _ => rw [hb] at hload; cases hload
        | ok pair =>
          rcases pair with ⟨sp, stackReg⟩
          rw [hb] at hload
          have hite : ∀ {α : Type} {c : Bool} {e : String} {x : Except String α} {y : α},
              (if c = true then Except.error e else x) = Except.ok y → x = Except.ok y := by
            intro _ c _ _ _ h; cases c <;> simp_all
          replace hload := hite (hite hload)
          injection hload with hs0
          subst hs0
          rfl

theorem loadState_pendingMovprfx {img : ElfImage} {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : State}
    (hload : img.loadState inputs cpu = .ok s0) :
    s0.sve.pendingMovprfx = none := by
  unfold ElfImage.loadState at hload
  simp only [Bind.bind, Pure.pure, Except.bind, Except.pure] at hload
  by_cases hwf : (!img.WellFormed) = true
  · simp [hwf] at hload
  · simp only [hwf, Bool.false_eq_true, ↓reduceIte] at hload
    by_cases hdirs : (inputs.dirs.any (fun d => hasLeadingSlash d || hasDotDot d)) = true
    · simp [hdirs] at hload
    · simp only [hdirs, Bool.false_eq_true, ↓reduceIte] at hload
      by_cases hfiles : (inputs.files.any (fun (p, bs) =>
          hasLeadingSlash p || hasDotDot p || !decide (bs.length ≤ MAX_LFS_FILESIZE))) = true
      · simp [hfiles] at hload
      · simp only [hfiles, Bool.false_eq_true, ↓reduceIte] at hload
        cases hb : buildInitialStack img inputs with
        | error _ => rw [hb] at hload; cases hload
        | ok pair =>
          rcases pair with ⟨sp, stackReg⟩
          rw [hb] at hload
          have hite : ∀ {α : Type} {c : Bool} {e : String} {x : Except String α} {y : α},
              (if c = true then Except.error e else x) = Except.ok y → x = Except.ok y := by
            intro _ c _ _ _ h; cases c <;> simp_all
          replace hload := hite (hite hload)
          injection hload with hs0
          subst hs0
          rfl

theorem loadState_fpcr {img : ElfImage} {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : State}
    (hload : img.loadState inputs cpu = .ok s0) :
    s0.fpcr = 0#32 := by
  unfold ElfImage.loadState at hload
  simp only [Bind.bind, Pure.pure, Except.bind, Except.pure] at hload
  by_cases hwf : (!img.WellFormed) = true
  · simp [hwf] at hload
  · simp only [hwf, Bool.false_eq_true, ↓reduceIte] at hload
    by_cases hdirs : (inputs.dirs.any (fun d => hasLeadingSlash d || hasDotDot d)) = true
    · simp [hdirs] at hload
    · simp only [hdirs, Bool.false_eq_true, ↓reduceIte] at hload
      by_cases hfiles : (inputs.files.any (fun (p, bs) =>
          hasLeadingSlash p || hasDotDot p || !decide (bs.length ≤ MAX_LFS_FILESIZE))) = true
      · simp [hfiles] at hload
      · simp only [hfiles, Bool.false_eq_true, ↓reduceIte] at hload
        cases hb : buildInitialStack img inputs with
        | error _ => rw [hb] at hload; cases hload
        | ok pair =>
          rcases pair with ⟨sp, stackReg⟩
          rw [hb] at hload
          have hite : ∀ {α : Type} {c : Bool} {e : String} {x : Except String α} {y : α},
              (if c = true then Except.error e else x) = Except.ok y → x = Except.ok y := by
            intro _ c _ _ _ h; cases c <;> simp_all
          replace hload := hite (hite hload)
          injection hload with hs0
          subst hs0
          rfl

theorem loadState_cpu {img : ElfImage} {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : State}
    (hload : img.loadState inputs cpu = .ok s0) :
    s0.cpu = cpu := by
  unfold ElfImage.loadState at hload
  simp only [Bind.bind, Pure.pure, Except.bind, Except.pure] at hload
  by_cases hwf : (!img.WellFormed) = true
  · simp [hwf] at hload
  · simp only [hwf, Bool.false_eq_true, ↓reduceIte] at hload
    by_cases hdirs : (inputs.dirs.any (fun d => hasLeadingSlash d || hasDotDot d)) = true
    · simp [hdirs] at hload
    · simp only [hdirs, Bool.false_eq_true, ↓reduceIte] at hload
      by_cases hfiles : (inputs.files.any (fun (p, bs) =>
          hasLeadingSlash p || hasDotDot p || !decide (bs.length ≤ MAX_LFS_FILESIZE))) = true
      · simp [hfiles] at hload
      · simp only [hfiles, Bool.false_eq_true, ↓reduceIte] at hload
        cases hb : buildInitialStack img inputs with
        | error _ => rw [hb] at hload; cases hload
        | ok pair =>
          rcases pair with ⟨sp, stackReg⟩
          rw [hb] at hload
          have hite : ∀ {α : Type} {c : Bool} {e : String} {x : Except String α} {y : α},
              (if c = true then Except.error e else x) = Except.ok y → x = Except.ok y := by
            intro _ c _ _ _ h; cases c <;> simp_all
          replace hload := hite (hite hload)
          injection hload with hs0
          subst hs0
          rfl

theorem loadState_status_and_fs {img : ElfImage} {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : State}
    (hload : img.loadState inputs cpu = .ok s0) :
    s0.status = .Running ∧
    s0.pc = img.entry ∧
    s0.fs = initFsState inputs ∧
    s0.trace = [] := by
  unfold ElfImage.loadState at hload
  simp only [Bind.bind, Pure.pure, Except.bind, Except.pure] at hload
  by_cases hwf : (!img.WellFormed) = true
  · simp [hwf] at hload
  · simp only [hwf, Bool.false_eq_true, ↓reduceIte] at hload
    by_cases hdirs : (inputs.dirs.any (fun d => hasLeadingSlash d || hasDotDot d)) = true
    · simp [hdirs] at hload
    · simp only [hdirs, Bool.false_eq_true, ↓reduceIte] at hload
      by_cases hfiles : (inputs.files.any (fun (p, bs) =>
          hasLeadingSlash p || hasDotDot p || !decide (bs.length ≤ MAX_LFS_FILESIZE))) = true
      · simp [hfiles] at hload
      · simp only [hfiles, Bool.false_eq_true, ↓reduceIte] at hload
        cases hb : buildInitialStack img inputs with
        | error _ => rw [hb] at hload; cases hload
        | ok pair =>
          rcases pair with ⟨sp, stackReg⟩
          rw [hb] at hload
          have hite : ∀ {α : Type} {c : Bool} {e : String} {x : Except String α} {y : α},
              (if c = true then Except.error e else x) = Except.ok y → x = Except.ok y := by
            intro _ c _ _ _ h; cases c <;> simp_all
          replace hload := hite (hite hload)
          injection hload with hs0
          subst hs0
          exact ⟨rfl, rfl, rfl, rfl⟩

theorem loadState_sigMask_and_sigPending_raw {img : ElfImage} {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : State}
    (hload : img.loadState inputs cpu = .ok s0) :
    s0.sigMask = (inputs.init.initSigMask &&& ~~~0x40100#64) ∧
    s0.sigPending = 0#64 ∧
    s0.os.rlimits = inputs.init.rlimits := by
  unfold ElfImage.loadState at hload
  simp only [Bind.bind, Pure.pure, Except.bind, Except.pure] at hload
  by_cases hwf : (!img.WellFormed) = true
  · simp [hwf] at hload
  · simp only [hwf, Bool.false_eq_true, ↓reduceIte] at hload
    by_cases hdirs : (inputs.dirs.any (fun d => hasLeadingSlash d || hasDotDot d)) = true
    · simp [hdirs] at hload
    · simp only [hdirs, Bool.false_eq_true, ↓reduceIte] at hload
      by_cases hfiles : (inputs.files.any (fun (p, bs) =>
          hasLeadingSlash p || hasDotDot p || !decide (bs.length ≤ MAX_LFS_FILESIZE))) = true
      · simp [hfiles] at hload
      · simp only [hfiles, Bool.false_eq_true, ↓reduceIte] at hload
        cases hb : buildInitialStack img inputs with
        | error _ => rw [hb] at hload; cases hload
        | ok pair =>
          rcases pair with ⟨sp, stackReg⟩
          rw [hb] at hload
          have hite : ∀ {α : Type} {c : Bool} {e : String} {x : Except String α} {y : α},
              (if c = true then Except.error e else x) = Except.ok y → x = Except.ok y := by
            intro _ c _ _ _ h; cases c <;> simp_all
          replace hload := hite (hite hload)
          injection hload with hs0
          subst hs0
          exact ⟨rfl, rfl, rfl⟩

theorem loadState_sigMask_and_sigPending {img : ElfImage} {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : State}
    (hload : img.loadState inputs cpu = .ok s0)
    (hmask : inputs.init.initSigMask = 0#64 := by rfl) :
    s0.sigMask = 0#64 ∧ s0.sigPending = 0#64 ∧ s0.os.rlimits = inputs.init.rlimits := by
  obtain ⟨hm, hp, hr⟩ := loadState_sigMask_and_sigPending_raw hload
  exact ⟨by rw [hm, hmask]; rfl, hp, hr⟩

theorem loadState_sigStateInv {img : ElfImage} {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : State}
    (hrlim : inputs.init.rlimits = {})
    (hload : img.loadState inputs cpu = .ok s0) :
    SigStateInv s0 := by
  obtain ⟨_, hp, hr⟩ := loadState_sigMask_and_sigPending_raw hload
  exact ⟨by rw [hp, BitVec.zero_and], by rw [hp, BitVec.zero_and], by rw [hr, hrlim]⟩


/-- Every initial state produced by `ElfImage.loadState` with `stackTop ≤ USER_VA_LIMIT`
    satisfies `UserVaMapped`. -/
theorem loadState_userVaMapped {img : ElfImage} {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : State}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hload : img.loadState inputs cpu = .ok s0) :
    UserVaMapped s0.mem := by
  unfold ElfImage.loadState at hload
  simp only [Bind.bind, Pure.pure, Except.bind, Except.pure] at hload
  by_cases hwf : (!img.WellFormed) = true
  · simp [hwf] at hload
  · simp only [hwf, Bool.false_eq_true, ↓reduceIte] at hload
    by_cases hdirs : (inputs.dirs.any (fun d => hasLeadingSlash d || hasDotDot d)) = true
    · simp [hdirs] at hload
    · simp only [hdirs, Bool.false_eq_true, ↓reduceIte] at hload
      by_cases hfiles : (inputs.files.any (fun (p, bs) =>
          hasLeadingSlash p || hasDotDot p || !decide (bs.length ≤ MAX_LFS_FILESIZE))) = true
      · simp [hfiles] at hload
      · simp only [hfiles, Bool.false_eq_true, ↓reduceIte] at hload
        have hwf_true : img.WellFormed = true := by
          cases h : img.WellFormed with
          | true => rfl
          | false => exact False.elim (hwf (by rw [h]; rfl))
        cases hb : buildInitialStack img inputs with
        | error _ => rw [hb] at hload; cases hload
        | ok pair =>
          rcases pair with ⟨sp, stackRegion⟩
          rw [hb] at hload
          have hite : ∀ {α : Type} {c : Bool} {e : String} {x : Except String α} {y : α},
              (if c = true then Except.error e else x) = Except.ok y → x = Except.ok y := by
            intro _ c _ _ _ h; cases c <;> simp_all
          replace hload := hite (hite hload)
          injection hload with hs0
          subst hs0
          obtain ⟨hsz_le, hbrk_le, hsr_lim⟩ := buildInitialStackFor_bounds htop hb
          have hseg_all : img.segments.all
              (fun r => decide (r.start.toNat + r.bytes.length ≤ img.brkStart.toNat)) = true := by
            unfold ElfImage.WellFormed at hwf_true
            exact ((Bool.and_eq_true _ _).mp hwf_true).2
          have hrs : ∀ r ∈ img.segments ++ [stackRegion],
              r.start.toNat + r.bytes.length ≤ USER_VA_LIMIT := by
            intro r hr
            rcases List.mem_append.mp hr with hseg | hst
            · have hle : r.start.toNat + r.bytes.length ≤ img.brkStart.toNat :=
                of_decide_eq_true (List.all_eq_true.mp hseg_all r hseg)
              omega
            · rcases List.mem_singleton.mp hst with rfl
              exact hsr_lim
          have hlim_u64 : USER_VA_LIMIT < 2 ^ 64 := by decide
          have hmsz_le :
              (if inputs.init.rlimits.rlimAs.isSome = true then
                initialMappedStackBytes inputs sp.toNat
               else inputs.init.stackSize) ≤ inputs.init.stackSize := by
            cases inputs.init.rlimits.rlimAs <;> simp [initialMappedStackBytes, Nat.min_le_left]
          have hstack_lim :
              (BitVec.ofNat 64 (inputs.init.stackTop.toNat -
                (if inputs.init.rlimits.rlimAs.isSome = true then
                  initialMappedStackBytes inputs sp.toNat
                 else inputs.init.stackSize))).toNat +
                (if inputs.init.rlimits.rlimAs.isSome = true then
                  initialMappedStackBytes inputs sp.toNat
                 else inputs.init.stackSize) ≤ USER_VA_LIMIT := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            omega
          exact userVaMappedCore_mapZero (by decide) hstack_lim
            (userVaMappedCore_loadCellAt (by decide) hrs)

theorem elf_loadState_adequacy_raw_at (g : VaGranularity) {img : ElfImage}
    {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : State} {onExit : ProcessOutcome → Prop} {oom : State → Prop}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hrlim : inputs.init.rlimits = {})
    (hload : img.loadState inputs cpu = .ok s0)
    (hexec : ownFrag (fullStateFragAt g s0) ⊢ ExecAtRaw onExit img.entry) :
    SingleProcessRunsTo Program.pureMem s0 onExit oom := by
  obtain ⟨hrun, hpc, hfs, _⟩ := loadState_status_and_fs hload
  refine adequacy_processRunsTo_raw hrun hpc (loadState_userVaMapped htop hload) ?_ hexec
    (loadState_sigStateInv hrlim hload) (loadState_fpcr hload) (hmov := loadState_pendingMovprfx hload)
  refine machineRelProp_fullStateFragAt g ?_ ?_ ?_ ?_ ?_ ?_
    (by rw [hfs]; exact initFsState_cwd inputs)
    (by rw [hfs]; exact initFsState_umask inputs)
    (by rw [loadState_icache hload]; intro _ _; exact Nat.le_refl 5)
    (by rw [hfs]; exact fsOfdInv_initFsState inputs)
  · rw [hfs, initFsState_fds]; rfl
  · rw [hfs, initFsState_fds]; rfl
  · rw [hfs, initFsState_fds]; rfl
  · rw [hfs]; rfl
  · rw [hfs]; rfl
  · rw [hfs]; rfl

theorem elf_loadState_adequacy_raw {img : ElfImage} {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : State}
    {onExit : ProcessOutcome → Prop} {oom : State → Prop}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hrlim : inputs.init.rlimits = {})
    (hload : img.loadState inputs cpu = .ok s0)
    (hexec : ownFrag (fullStateFrag s0) ⊢ ExecAtRaw onExit img.entry) :
    SingleProcessRunsTo Program.pureMem s0 onExit oom :=
  elf_loadState_adequacy_raw_at .gib64 htop hrlim hload hexec

theorem elf_loadState_adequacy_fsTree_raw_at (g : VaGranularity) {img : ElfImage}
    {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : State} {onExit : ProcessOutcome → Prop} {oom : State → Prop}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hrlim : inputs.init.rlimits = {})
    (hload : img.loadState inputs cpu = .ok s0)
    (hexec : ownFrag (fullStateFragTreeAt g s0) ⊢ ExecAtRaw onExit img.entry) :
    SingleProcessRunsTo Program.pureMem s0 onExit oom := by
  obtain ⟨hrun, hpc, hfs, _⟩ := loadState_status_and_fs hload
  refine adequacy_processRunsTo_raw hrun hpc (loadState_userVaMapped htop hload) ?_ hexec
    (loadState_sigStateInv hrlim hload) (loadState_fpcr hload)
    (by rw [fullStateFragTreeAt_eq_struct]; trivial) (hmov := loadState_pendingMovprfx hload)
    (hhw := by rw [fullStateFragTreeAt_eq_struct]; exact ⟨trivial, (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩)
  refine machineRelProp_fullStateFragTreeAt g ?_ ?_ ?_ ?_ ?_ ?_
    (by rw [hfs]; exact initFsState_cwd inputs)
    (by rw [hfs]; exact initFsState_umask inputs)
    (by rw [loadState_icache hload]; intro _ _; exact Nat.le_refl 5)
    (by rw [hfs]; exact fsOfdInv_initFsState inputs)
  · rw [hfs, initFsState_fds]; rfl
  · rw [hfs, initFsState_fds]; rfl
  · rw [hfs, initFsState_fds]; rfl
  · rw [hfs]; rfl
  · rw [hfs]; rfl
  · rw [hfs]; rfl

theorem elf_loadState_adequacy_fsTree_raw {img : ElfImage} {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : State}
    {onExit : ProcessOutcome → Prop} {oom : State → Prop}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hrlim : inputs.init.rlimits = {})
    (hload : img.loadState inputs cpu = .ok s0)
    (hexec : ownFrag (fullStateFragTree s0) ⊢ ExecAtRaw onExit img.entry) :
    SingleProcessRunsTo Program.pureMem s0 onExit oom :=
  elf_loadState_adequacy_fsTree_raw_at .gib64 htop hrlim hload hexec

noncomputable abbrev stateBaseFragBrkStruct (lo hi : Nat) (s : State) : MachineFrag :=
  stateBaseFragBrkStructCore arm64LinuxCpuView lo hi s

noncomputable def stateBaseFragBrk (lo hi : Nat) (s : State) : MachineFrag :=
  fragRegs (MachineRegs.ofState s) ⊙
  fragTpidr (.own 1) s.tpidrEl0 ⊙
  fragBrk s.brkStart s.brk ⊙
  fragPhysMem s.physMemAvail ⊙
  fragFdCredit (freeDynamicFds s.fs) ⊙
  fragBrkUnmapped lo hi ⊙
  fragSigActions s.sigActions ⊙
  fragSigAltStack s.sigAltStack ⊙
  fragSigMask s.sigMask ⊙
  fragSigPending s.sigPending ⊙
  fragStdout (ProcessOutcome.traceStreamBytes .stdout s.trace) ⊙
  fragStderr (ProcessOutcome.traceStreamBytes .stderr s.trace) ⊙
  fragFsEntries (.own 1) s.fs.entries ⊙
  memPoolFrag s.mem (fun _ => true)

theorem stateBaseFragBrk_eq_struct (lo hi : Nat) (s : State) :
    stateBaseFragBrk lo hi s = stateBaseFragBrkStruct lo hi s :=
  stateBaseFragBrkCore_eq_struct arm64LinuxCpuView lo hi s

theorem machineRelProp_stateBaseFragBrk {lo hi : Nat} {s : State}
    (hlo : lo ≤ hi) (hhi : hi ≤ USER_VA_LIMIT)
    (hun : ∀ a : BitVec 64, lo ≤ a.toNat → a.toNat < hi → s.mem.perm a = none)
    (hstd : s.fs.stdioClosed = 0#3 := by rfl)
    (hfd1 : ∃ d, s.fs.fds 1#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true := by
      exact ⟨stdioOutFd, rfl, rfl, rfl⟩)
    (hfd2 : ∃ d, s.fs.fds 2#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true := by
      exact ⟨stdioOutFd, rfl, rfl, rfl⟩)
    (hcwd : s.fs.cwd = rootInodeId := by rfl)
    (humask : s.fs.umask = 0o022#16 := by rfl)
    (hicache : ∀ a, s.mem.perm a = some Perm.rx → 5 ≤ (s.icache a).rank := by
      intro _ _; exact Nat.le_refl 5)
    (hofd : FsOfdInv s.fs := by first | exact fsOfdInv_initFsState _ | exact fsOfdInv_empty) :
    MachineRelProp s (stateBaseFragBrk lo hi s) :=
  machineRelPropCore_stateBaseFragBrk arm64LinuxCpuView hlo hhi hun hstd hfd1 hfd2 hcwd humask hicache hofd

noncomputable abbrev fullStateFragBrkStruct (lo hi : Nat) (s : State) : MachineFrag :=
  fullStateFragBrkStructCore arm64LinuxCpuView lo hi s

noncomputable def fullStateFragBrk (lo hi : Nat) (s : State) : MachineFrag :=
  fragStdin s.fs.stdin ⊙
  fragFdOwn 1#64 (.own 1) stdioOutFd ⊙
  fragFdOwn 2#64 (.own 1) stdioOutFd ⊙
  stateBaseFragBrk lo hi s

theorem fullStateFragBrk_eq_struct (lo hi : Nat) (s : State) :
    fullStateFragBrk lo hi s = fullStateFragBrkStruct lo hi s :=
  fullStateFragBrkCore_eq_struct arm64LinuxCpuView lo hi s

theorem machineRelProp_fullStateFragBrk {lo hi : Nat} {s : State}
    (hlo : lo ≤ hi) (hhi : hi ≤ USER_VA_LIMIT)
    (hun : ∀ a : BitVec 64, lo ≤ a.toNat → a.toNat < hi → s.mem.perm a = none)
    (hfd0 : s.fs.fds 0#64 = some (stdioStdinFd 0))
    (hfd1 : s.fs.fds 1#64 = some stdioOutFd)
    (hfd2 : s.fs.fds 2#64 = some stdioOutFd)
    (hstd : s.fs.stdioClosed = 0#3 := by rfl)
    (hpos : s.fs.stdinPos = 0 := by rfl)
    (hq : s.fs.stdinQueue = [] := by rfl)
    (hcwd : s.fs.cwd = rootInodeId := by rfl)
    (humask : s.fs.umask = 0o022#16 := by rfl)
    (hicache : ∀ a, s.mem.perm a = some Perm.rx → 5 ≤ (s.icache a).rank := by
      intro _ _; exact Nat.le_refl 5)
    (hofd : FsOfdInv s.fs := by first | exact fsOfdInv_initFsState _ | exact fsOfdInv_empty) :
    MachineRelProp s (fullStateFragBrk lo hi s) :=
  machineRelPropCore_fullStateFragBrk arm64LinuxCpuView hlo hhi hun hfd0 hfd1 hfd2 hstd hpos hq hcwd humask hicache hofd

theorem elf_loadState_adequacy_raw_brk {lo hi : Nat} {img : ElfImage}
    {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : State} {onExit : ProcessOutcome → Prop} {oom : State → Prop}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hrlim : inputs.init.rlimits = {})
    (hload : img.loadState inputs cpu = .ok s0)
    (hlo : lo ≤ hi) (hhi : hi ≤ USER_VA_LIMIT)
    (hun : ∀ a : BitVec 64, lo ≤ a.toNat → a.toNat < hi → s0.mem.perm a = none)
    (hexec : ownFrag (fullStateFragBrk lo hi s0) ⊢ ExecAtRaw onExit img.entry) :
    SingleProcessRunsTo Program.pureMem s0 onExit oom := by
  obtain ⟨hrun, hpc, hfs, _⟩ := loadState_status_and_fs hload
  refine adequacy_processRunsTo_raw hrun hpc (loadState_userVaMapped htop hload) ?_ hexec
    (loadState_sigStateInv hrlim hload) (loadState_fpcr hload) (hmov := loadState_pendingMovprfx hload)
  refine machineRelProp_fullStateFragBrk hlo hhi hun ?_ ?_ ?_ ?_ ?_ ?_
    (by rw [hfs]; exact initFsState_cwd inputs)
    (by rw [hfs]; exact initFsState_umask inputs)
    (by rw [loadState_icache hload]; intro _ _; exact Nat.le_refl 5)
    (by rw [hfs]; exact fsOfdInv_initFsState inputs)
  · rw [hfs, initFsState_fds]; rfl
  · rw [hfs, initFsState_fds]; rfl
  · rw [hfs, initFsState_fds]; rfl
  · rw [hfs]; rfl
  · rw [hfs]; rfl
  · rw [hfs]; rfl

/-! ## Excused-Stop Rules, Non-Terminating Loop Divergence, & Stop Adequacy (`ExecAtRaw`) -/

theorem elf_loadState_adequacy_or_stop_raw_at (g : VaGranularity) {img : ElfImage}
    {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : State} {onExit : ProcessOutcome → Prop}
    {onStop : State → Prop} {oom : State → Prop}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hrlim : inputs.init.rlimits = {})
    (hload : img.loadState inputs cpu = .ok s0)
    (hexec : iprop(ownFrag (fullStateFragAt g s0) ∗ ownStopAllowed onStop) ⊢
      ExecAtRaw onExit img.entry) :
    SingleProcessRunsTo Program.pureMem s0 onExit oom ∨
      (∃ u, Steps Program.pureMem s0 u ∧ u.status = .Running ∧ onStop u) := by
  obtain ⟨hrun, hpc, hfs, _⟩ := loadState_status_and_fs hload
  refine adequacy_processRunsTo_or_stop_raw hrun hpc (loadState_userVaMapped htop hload) ?_ hexec
    (loadState_sigStateInv hrlim hload) (loadState_fpcr hload) (hmov := loadState_pendingMovprfx hload)
  refine machineRelProp_fullStateFragAt g ?_ ?_ ?_ ?_ ?_ ?_
    (by rw [hfs]; exact initFsState_cwd inputs)
    (by rw [hfs]; exact initFsState_umask inputs)
    (by rw [loadState_icache hload]; intro _ _; exact Nat.le_refl 5)
    (by rw [hfs]; exact fsOfdInv_initFsState inputs)
  · rw [hfs, initFsState_fds]; rfl
  · rw [hfs, initFsState_fds]; rfl
  · rw [hfs, initFsState_fds]; rfl
  · rw [hfs]; rfl
  · rw [hfs]; rfl
  · rw [hfs]; rfl

theorem elf_loadState_adequacy_or_stop_raw {img : ElfImage}
    {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : State} {onExit : ProcessOutcome → Prop}
    {onStop : State → Prop} {oom : State → Prop}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hrlim : inputs.init.rlimits = {})
    (hload : img.loadState inputs cpu = .ok s0)
    (hexec : iprop(ownFrag (fullStateFrag s0) ∗ ownStopAllowed onStop) ⊢
      ExecAtRaw onExit img.entry) :
    SingleProcessRunsTo Program.pureMem s0 onExit oom ∨
      (∃ u, Steps Program.pureMem s0 u ∧ u.status = .Running ∧ onStop u) :=
  elf_loadState_adequacy_or_stop_raw_at .gib64 htop hrlim hload hexec

theorem elf_loadState_adequacy_or_stop_fsTree_raw_at (g : VaGranularity) {img : ElfImage}
    {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : State} {onExit : ProcessOutcome → Prop}
    {onStop : State → Prop} {oom : State → Prop}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hrlim : inputs.init.rlimits = {})
    (hload : img.loadState inputs cpu = .ok s0)
    (hexec : iprop(ownFrag (fullStateFragTreeAt g s0) ∗ ownStopAllowed onStop) ⊢
      ExecAtRaw onExit img.entry) :
    SingleProcessRunsTo Program.pureMem s0 onExit oom ∨
      (∃ u, Steps Program.pureMem s0 u ∧ u.status = .Running ∧ onStop u) := by
  obtain ⟨hrun, hpc, hfs, _⟩ := loadState_status_and_fs hload
  refine adequacy_processRunsTo_or_stop_raw hrun hpc (loadState_userVaMapped htop hload) ?_ hexec
    (loadState_sigStateInv hrlim hload) (loadState_fpcr hload)
    (by rw [fullStateFragTreeAt_eq_struct]; trivial) (hmov := loadState_pendingMovprfx hload)
    (hhw := by rw [fullStateFragTreeAt_eq_struct]; exact ⟨trivial, (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩)
  refine machineRelProp_fullStateFragTreeAt g ?_ ?_ ?_ ?_ ?_ ?_
    (by rw [hfs]; exact initFsState_cwd inputs)
    (by rw [hfs]; exact initFsState_umask inputs)
    (by rw [loadState_icache hload]; intro _ _; exact Nat.le_refl 5)
    (by rw [hfs]; exact fsOfdInv_initFsState inputs)
  · rw [hfs, initFsState_fds]; rfl
  · rw [hfs, initFsState_fds]; rfl
  · rw [hfs, initFsState_fds]; rfl
  · rw [hfs]; rfl
  · rw [hfs]; rfl
  · rw [hfs]; rfl

theorem elf_loadState_adequacy_or_stop_fsTree_raw {img : ElfImage}
    {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : State} {onExit : ProcessOutcome → Prop}
    {onStop : State → Prop} {oom : State → Prop}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hrlim : inputs.init.rlimits = {})
    (hload : img.loadState inputs cpu = .ok s0)
    (hexec : iprop(ownFrag (fullStateFragTree s0) ∗ ownStopAllowed onStop) ⊢
      ExecAtRaw onExit img.entry) :
    SingleProcessRunsTo Program.pureMem s0 onExit oom ∨
      (∃ u, Steps Program.pureMem s0 u ∧ u.status = .Running ∧ onStop u) :=
  elf_loadState_adequacy_or_stop_fsTree_raw_at .gib64 htop hrlim hload hexec

theorem execAtRaw_stop_of_obs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {onStop : State → Prop} {P : Iris.UPred WorldUR}
    [hP : NoOomUPredCore arm64LinuxCpuView RegWidth P]
    (hobs : ∀ (s : State) (mon : Bool), s.status = .Running → s.pc = pc →
      iprop(StateInterpMon mon s ∗ P) ⊢ ⌜onStop s⌝) :
    iprop(ownStopAllowed onStop ∗ P) ⊢ ExecAtRaw onExit pc :=
  @execAtRawCore_stop_of_obs _ _ _ arm64ModelArch onExit pc onStop P hP hobs

theorem execAtRaw_stop_here {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {onStop : State → Prop}
    (hstop : ∀ u : State, u.status = .Running → u.pc = pc → onStop u) :
    ownStopAllowed onStop ⊢ ExecAtRaw onExit pc :=
  execAtRawCore_stop_here arm64ModelArch hstop

theorem execAtRaw_stop_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {onStop : State → Prop} {rb : MachineRegs}
    (hstop : ∀ u : State, u.status = .Running → u.pc = pc →
      MachineRegs.ofState u = rb → onStop u) :
    iprop(ownStopAllowed onStop ∗ ownFrag (fragRegs rb)) ⊢ ExecAtRaw onExit pc :=
  execAtRawCore_stop_regs arm64ModelArch hstop

theorem stateInterp_regs_ptsTo_obs (s : State) (rb : MachineRegs)
    (ptr : BitVec 64) (dq : Iris.DFrac) (bs : List (BitVec 8)) :
    iprop(StateInterp s ∗ ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo ptr dq bs)) ⊢
      ⌜MachineRegs.ofState s = rb ∧ s.mem.readBytes ptr bs.length = bs⌝ :=
  stateInterpCore_regs_ptsTo_obs arm64LinuxCpuView RegWidth s rb ptr dq bs

theorem stateInterp_regs_ptsTo2_obs (s : State) (rb : MachineRegs)
    (ptr1 : BitVec 64) (dq1 : Iris.DFrac) (bs1 : List (BitVec 8))
    (ptr2 : BitVec 64) (dq2 : Iris.DFrac) (bs2 : List (BitVec 8)) :
    iprop(StateInterp s ∗ ownFrag (fragRegs rb) ∗
      ownFrag (fragPtsTo ptr1 dq1 bs1) ∗ ownFrag (fragPtsTo ptr2 dq2 bs2)) ⊢
      ⌜MachineRegs.ofState s = rb ∧
        s.mem.readBytes ptr1 bs1.length = bs1 ∧
        s.mem.readBytes ptr2 bs2.length = bs2⌝ :=
  stateInterpCore_regs_ptsTo2_obs arm64LinuxCpuView RegWidth s rb ptr1 dq1 bs1 ptr2 dq2 bs2

theorem execAtRaw_stop_ptsTo {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {onStop : State → Prop} {rb : MachineRegs}
    {ptr : BitVec 64} {dq : Iris.DFrac} {bs : List (BitVec 8)}
    (hstop : ∀ u : State, u.status = .Running → u.pc = pc →
      MachineRegs.ofState u = rb → u.mem.readBytes ptr bs.length = bs → onStop u) :
    iprop(ownStopAllowed onStop ∗ ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo ptr dq bs)) ⊢
      ExecAtRaw onExit pc :=
  execAtRawCore_stop_ptsTo arm64ModelArch hstop

theorem execAtRaw_stop_ptsTo2 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {onStop : State → Prop} {rb : MachineRegs}
    {ptr1 : BitVec 64} {dq1 : Iris.DFrac} {bs1 : List (BitVec 8)}
    {ptr2 : BitVec 64} {dq2 : Iris.DFrac} {bs2 : List (BitVec 8)}
    (hstop : ∀ u : State, u.status = .Running → u.pc = pc →
      MachineRegs.ofState u = rb →
      u.mem.readBytes ptr1 bs1.length = bs1 →
      u.mem.readBytes ptr2 bs2.length = bs2 → onStop u) :
    iprop(ownStopAllowed onStop ∗ ownFrag (fragRegs rb) ∗
      ownFrag (fragPtsTo ptr1 dq1 bs1) ∗ ownFrag (fragPtsTo ptr2 dq2 bs2)) ⊢
      ExecAtRaw onExit pc :=
  execAtRawCore_stop_ptsTo2 arm64ModelArch hstop

/-- Interactive-mode full-state ownership fragment at VA granularity `g`, owning
    `fragStdinInteractive` and `fragChannelTrace` instead of batch stdio stream fragments. -/
noncomputable def fullStateInteractiveFragAt (g : VaGranularity) (s : State) : MachineFrag :=
  fullStateInteractiveFragAtCore arm64LinuxCpuView g s

/-- Interactive-mode full-state ownership fragment at default `64 GiB` VA granularity. -/
noncomputable abbrev fullStateInteractiveFrag (s : State) : MachineFrag :=
  fullStateInteractiveFragAt .gib64 s

theorem machineRelProp_fullStateInteractiveFragAt (g : VaGranularity) {s : State}
    (hfd0 : s.fs.fds 0#64 = some (stdioStdinFd 0))
    (hfd1 : s.fs.fds 1#64 = some stdioOutFd)
    (hfd2 : s.fs.fds 2#64 = some stdioOutFd)
    (hpos : s.fs.stdinPos = 0 := by rfl)
    (hstd : s.fs.stdioClosed = 0#3 := by rfl)
    (hcwd : s.fs.cwd = rootInodeId := by rfl)
    (humask : s.fs.umask = 0o022#16 := by rfl)
    (hicache : ∀ a, s.mem.perm a = some Perm.rx → 5 ≤ (s.icache a).rank := by
      intro _ _; exact Nat.le_refl 5)
    (hofd : FsOfdInv s.fs := by first | exact fsOfdInv_initFsState _ | exact fsOfdInv_empty) :
    MachineRelProp s (fullStateInteractiveFragAt g s) :=
  machineRelPropCore_fullStateInteractiveFragAt arm64LinuxCpuView g hfd0 hfd1 hfd2 hpos hstd hcwd humask hicache hofd

theorem execAtRaw_stop_interactive_exit {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {onStop : State → Prop} {rb : MachineRegs} {word : BitVec 32}
    {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {closed : BitVec 3}
    {evs : List StdioChannelEvent} {dq : Iris.DFrac} {entries : FsPath → Option FsEntry}
    {allBytes : Option (List (BitVec 8))}
    (hstop : ∀ u : State, u.status = .Running → u.pc = pc →
      MachineRegs.ofState u = rb →
      u.mem.canExec pc 4 = true →
      u.mem.read32 pc = word →
      u.allIcacheSynced pc 4 = true →
      u.fs.unreadStdin = avail ++ queue.flatten →
      stdioChannelTrace u.trace = evs →
      u.fs.entries = entries →
      onStop u) :
    iprop(ownStopAllowed onStop ∗
      ownFrag (fragRegs rb) ∗
      ownFrag (fragCodeAt pc (leBytes32 word)) ∗
      ownFrag (fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes) ∗
      ownFrag (fragChannelTrace evs) ∗
      ownFrag (fragFsEntries dq entries)) ⊢
      ExecAtRaw onExit pc :=
  execAtRawCore_stop_interactive_exit arm64ModelArch fun u hrun hpc hrb hexec hword hic =>
    hstop u hrun hpc hrb hexec hword (allIcacheSynced_4_of_rank_ge_five hic)

/-- Interactive-mode whole-ELF adequacy with a 1-step terminal continuation from `onStop`:
    for `img.loadState inputs = .ok s0` with queued interactive `stdin` chunks `queue`, derives
    safe termination (`SingleProcessRunsTo Program.pureMem s0' (fun _ => True) (fun _ => False)`) and
    any whole-state terminal postcondition `P sf out` over all reachable terminated states. -/
theorem elf_loadState_setStdinQueue_adequacy_interactive_stop_raw_at (g : VaGranularity)
    {img : ElfImage} {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : State}
    {queue : List (List (BitVec 8))}
    {onStop : State → Prop} {P : State → ProcessOutcome → Prop}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hrlim : inputs.init.rlimits = {})
    (hload : img.loadState inputs cpu = .ok s0)
    (hexec :
      let s0' : State := { s0 with os := s0.os.setFs (s0.os.fs.setStdinQueue queue) }
      iprop(ownFrag (fullStateInteractiveFragAt g s0') ∗ ownStopAllowed onStop) ⊢
        ExecAtRaw (fun _ => False) img.entry)
    (hstop_step : ∀ u, u.status = .Running → onStop u →
      (∃ s', Step Program.pureMem u s') ∧
      (∀ s', Step Program.pureMem u s' → ∃ out, SingleProcessTerminatedOutcome s' out ∧ P s' out)) :
    let s0' : State := { s0 with os := s0.os.setFs (s0.os.fs.setStdinQueue queue) }
    SingleProcessRunsTo Program.pureMem s0' (fun _ => True) (fun _ => False) ∧
      (∀ sf out, Steps Program.pureMem s0' sf → SingleProcessTerminatedOutcome sf out → P sf out) := by
  intro s0'
  obtain ⟨hrun, hpc, hfs, _⟩ := loadState_status_and_fs hload
  have hrel : MachineRelProp s0' (fullStateInteractiveFragAt g s0') := by
    refine machineRelProp_fullStateInteractiveFragAt g ?_ ?_ ?_ ?_ ?_
      (by change s0.fs.cwd = rootInodeId; rw [hfs]; exact initFsState_cwd inputs)
      (by change s0.fs.umask = 0o022#16; rw [hfs]; exact initFsState_umask inputs)
      (by change ∀ a, s0.mem.perm a = some Perm.rx → 5 ≤ (s0.icache a).rank; rw [loadState_icache hload]; intro _ _; exact Nat.le_refl 5)
      (by change FsOfdInv (s0.fs.setStdinQueue queue); rw [hfs]; exact fsOfdInv_initFsState inputs)
    · change s0.fs.fds 0#64 = some (stdioStdinFd 0); rw [hfs, initFsState_fds]; rfl
    · change s0.fs.fds 1#64 = some stdioOutFd; rw [hfs, initFsState_fds]; rfl
    · change s0.fs.fds 2#64 = some stdioOutFd; rw [hfs, initFsState_fds]; rfl
    · change s0.fs.stdinPos = 0; rw [hfs]; rfl
    · change s0.fs.stdioClosed = 0#3; rw [hfs]; rfl
  have hva0 : UserVaMapped s0.mem := loadState_userVaMapped htop hload
  have hsig0 : SigStateInv s0 := loadState_sigStateInv hrlim hload
  have hfpcr0 : s0.fpcr = 0#32 := loadState_fpcr hload
  have hmov0 : s0.sve.pendingMovprfx = none := loadState_pendingMovprfx hload
  have hsafe := adequacy_safeRunOr_raw (s0 := s0') hrun hpc hva0 hrel hexec hsig0 hfpcr0 (hmov := hmov0)
  exact hsafe.to_processRunsTo_and_terminated arm64MachineOpLaws hstop_step

abbrev ReachesRaw (onExit : ProcessOutcome → Prop) (pc : BitVec 64)
    (P : Iris.UPred WorldUR) (post : BitVec 64 → Iris.UPred WorldUR) : Prop :=
  ReachesRawCore arm64ModelArch onExit pc P post

theorem diverge_loop_step_raw {pc_entry pc_hdr : BitVec 64} {pc_mid : Nat → BitVec 64}
    {P_entry : Iris.UPred WorldUR} {Inv Mid : Nat → Iris.UPred WorldUR}
    (hnoStop : NoStopUPred P_entry)
    (hEntry : ReachesRaw (fun _ => False) pc_entry P_entry
      (fun pc => iprop(⌜pc = pc_hdr⌝ ∗ Inv 0)))
    (hMid : ∀ r, ReachesRaw (fun _ => False) pc_hdr (Inv r)
      (fun pc => iprop(⌜pc = pc_mid r⌝ ∗ Mid r)))
    (hBack : ∀ r, ReachesRaw (fun _ => False) (pc_mid r) (Mid r)
      (fun pc => iprop(⌜pc = pc_hdr⌝ ∗ Inv (r + 1))))
    (hne : ∀ r, pc_mid r ≠ pc_hdr)
    (u : State) :
    iprop(StateInterp u ∗ P_entry) ⊢
      ⌜u.status = .Running → u.pc = pc_entry →
        ∀ sf, Steps Program.pureMem u sf →
          sf.status = .Running ∧ ∃ sf', Step Program.pureMem sf sf'⌝ :=
  diverge_loop_step_raw_core arm64ModelArch hnoStop hEntry hMid hBack hne u

theorem diverge_loop_raw {pc_entry pc_hdr : BitVec 64} {pc_mid : Nat → BitVec 64}
    {P_entry : Iris.UPred WorldUR} {Inv Mid : Nat → Iris.UPred WorldUR}
    (hnoStop : NoStopUPred P_entry)
    (hEntry : ReachesRaw (fun _ => False) pc_entry P_entry
      (fun pc => iprop(⌜pc = pc_hdr⌝ ∗ Inv 0)))
    (hMid : ∀ r, ReachesRaw (fun _ => False) pc_hdr (Inv r)
      (fun pc => iprop(⌜pc = pc_mid r⌝ ∗ Mid r)))
    (hBack : ∀ r, ReachesRaw (fun _ => False) (pc_mid r) (Mid r)
      (fun pc => iprop(⌜pc = pc_hdr⌝ ∗ Inv (r + 1))))
    (hne : ∀ r, pc_mid r ≠ pc_hdr)
    (u : State) :
    iprop(StateInterp u ∗ P_entry) ⊢
      ⌜u.status = .Running → u.pc = pc_entry →
        ∀ sf, Steps Program.pureMem u sf → sf.status = .Running⌝ :=
  diverge_loop_raw_core arm64ModelArch hnoStop hEntry hMid hBack hne u

theorem execAtRaw_stop_diverge_loop_step_of_obs {onExit : ProcessOutcome → Prop}
    {onStop onStopCore : State → Prop}
    {pc_entry pc_hdr : BitVec 64} {pc_mid : Nat → BitVec 64}
    {P_entry : Iris.UPred WorldUR} {Inv Mid : Nat → Iris.UPred WorldUR}
    (hnoStop : NoStopUPred P_entry)
    (hobs : ∀ (u : State) (mon : Bool), u.status = .Running → u.pc = pc_entry →
      iprop(StateInterpMon mon u ∗ P_entry) ⊢ ⌜onStopCore u⌝)
    (hEntry : ReachesRaw (fun _ => False) pc_entry P_entry
      (fun pc => iprop(⌜pc = pc_hdr⌝ ∗ Inv 0)))
    (hMid : ∀ r, ReachesRaw (fun _ => False) pc_hdr (Inv r)
      (fun pc => iprop(⌜pc = pc_mid r⌝ ∗ Mid r)))
    (hBack : ∀ r, ReachesRaw (fun _ => False) (pc_mid r) (Mid r)
      (fun pc => iprop(⌜pc = pc_hdr⌝ ∗ Inv (r + 1))))
    (hne : ∀ r, pc_mid r ≠ pc_hdr)
    (hstop : ∀ u : State,
      u.status = .Running → u.pc = pc_entry → onStopCore u →
      (∀ sf, Steps Program.pureMem u sf →
        sf.status = .Running ∧ ∃ sf', Step Program.pureMem sf sf') → onStop u) :
    iprop(ownStopAllowed onStop ∗ P_entry) ⊢ ExecAtRaw onExit pc_entry :=
  execAtRawCore_stop_diverge_loop_step_of_obs arm64ModelArch hnoStop hobs hEntry hMid hBack hne hstop

theorem execAtRaw_stop_diverge_loop_of_obs {onExit : ProcessOutcome → Prop}
    {onStop onStopCore : State → Prop}
    {pc_entry pc_hdr : BitVec 64} {pc_mid : Nat → BitVec 64}
    {P_entry : Iris.UPred WorldUR} {Inv Mid : Nat → Iris.UPred WorldUR}
    (hnoStop : NoStopUPred P_entry)
    (hobs : ∀ (u : State) (mon : Bool), u.status = .Running → u.pc = pc_entry →
      iprop(StateInterpMon mon u ∗ P_entry) ⊢ ⌜onStopCore u⌝)
    (hEntry : ReachesRaw (fun _ => False) pc_entry P_entry
      (fun pc => iprop(⌜pc = pc_hdr⌝ ∗ Inv 0)))
    (hMid : ∀ r, ReachesRaw (fun _ => False) pc_hdr (Inv r)
      (fun pc => iprop(⌜pc = pc_mid r⌝ ∗ Mid r)))
    (hBack : ∀ r, ReachesRaw (fun _ => False) (pc_mid r) (Mid r)
      (fun pc => iprop(⌜pc = pc_hdr⌝ ∗ Inv (r + 1))))
    (hne : ∀ r, pc_mid r ≠ pc_hdr)
    (hstop : ∀ u : State,
      u.status = .Running → u.pc = pc_entry → onStopCore u →
      (∀ sf, Steps Program.pureMem u sf → sf.status = .Running) → onStop u) :
    iprop(ownStopAllowed onStop ∗ P_entry) ⊢ ExecAtRaw onExit pc_entry :=
  execAtRawCore_stop_diverge_loop_of_obs arm64ModelArch hnoStop hobs hEntry hMid hBack hne hstop

theorem reachesRaw_partial_loop_multi
    {onExit : ProcessOutcome → Prop} {onStop : State → Prop}
    {pc_hdr : BitVec 64}
    {Inv : Iris.UPred WorldUR}
    {Mid post : BitVec 64 → Iris.UPred WorldUR}
    (hMid : ReachesRaw onExit pc_hdr Inv
      (fun pc => iprop((⌜pc ≠ pc_hdr⌝ ∗ Mid pc) ∨ post pc)))
    (hBack : ∀ pc_mid, pc_mid ≠ pc_hdr →
      ReachesRaw onExit pc_mid (Mid pc_mid)
        (fun pc => iprop((⌜pc = pc_hdr⌝ ∗ Inv) ∨ post pc)))
    (hstop_elim : ∀ u : State, u.status = .Running → onStop u →
      SingleProcessPartialRunsTo Program.pureMem u onExit (fun _ => False))
    (hstop_intro : ∀ u : State, u.status = .Running → u.pc = pc_hdr →
      SingleProcessPartialRunsTo Program.pureMem u onExit (fun _ => False) → onStop u) :
    ReachesRaw onExit pc_hdr iprop(ownStopAllowed onStop ∗ Inv) post :=
  reachesRawCore_partial_loop_multi arm64ModelArch hMid hBack hstop_elim hstop_intro

theorem reachesRaw_partial_loop_here
    {onExit : ProcessOutcome → Prop} {onStop : State → Prop}
    {pc_hdr pc_mid : BitVec 64}
    {Inv Mid : Iris.UPred WorldUR}
    {post : BitVec 64 → Iris.UPred WorldUR}
    (hne : pc_mid ≠ pc_hdr)
    (hMid : ReachesRaw onExit pc_hdr Inv
      (fun pc => iprop((⌜pc = pc_mid⌝ ∗ Mid) ∨ post pc)))
    (hBack : ReachesRaw onExit pc_mid Mid
      (fun pc => iprop((⌜pc = pc_hdr⌝ ∗ Inv) ∨ post pc)))
    (hstop_elim : ∀ u : State, u.status = .Running → onStop u →
      SingleProcessPartialRunsTo Program.pureMem u onExit (fun _ => False))
    (hstop_intro : ∀ u : State, u.status = .Running → u.pc = pc_hdr →
      SingleProcessPartialRunsTo Program.pureMem u onExit (fun _ => False) → onStop u) :
    ReachesRaw onExit pc_hdr iprop(ownStopAllowed onStop ∗ Inv) post :=
  reachesRawCore_partial_loop_here arm64ModelArch hne hMid hBack hstop_elim hstop_intro

theorem elf_loadState_partial_adequacy_raw_at (g : VaGranularity) {img : ElfImage}
    {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : State} {onExit : ProcessOutcome → Prop}
    {onStop : State → Prop} {oom : State → Prop}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hrlim : inputs.init.rlimits = {})
    (hload : img.loadState inputs cpu = .ok s0)
    (hexec : iprop(ownFrag (fullStateFragAt g s0) ∗ ownStopAllowed onStop) ⊢
      ExecAtRaw onExit img.entry)
    (hstop_part : ∀ u, u.status = .Running → onStop u →
      SingleProcessPartialRunsTo Program.pureMem u onExit oom) :
    SingleProcessPartialRunsTo Program.pureMem s0 onExit oom := by
  obtain ⟨hrun, hpc, hfs, _⟩ := loadState_status_and_fs hload
  refine adequacy_processPartialRunsTo_or_stop_raw hrun hpc (loadState_userVaMapped htop hload) ?_
    hexec hstop_part (loadState_sigStateInv hrlim hload) (loadState_fpcr hload)
    (hmov := loadState_pendingMovprfx hload)
  refine machineRelProp_fullStateFragAt g ?_ ?_ ?_ ?_ ?_ ?_
    (by rw [hfs]; exact initFsState_cwd inputs)
    (by rw [hfs]; exact initFsState_umask inputs)
    (by rw [loadState_icache hload]; intro _ _; exact Nat.le_refl 5)
    (by rw [hfs]; exact fsOfdInv_initFsState inputs)
  · rw [hfs, initFsState_fds]; rfl
  · rw [hfs, initFsState_fds]; rfl
  · rw [hfs, initFsState_fds]; rfl
  · rw [hfs]; rfl
  · rw [hfs]; rfl
  · rw [hfs]; rfl

end AtomSep
