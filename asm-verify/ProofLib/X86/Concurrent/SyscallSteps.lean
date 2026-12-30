/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.Concurrent.Wp
public import ProofLib.X86.Concurrent.Adequacy
public import ProofLib.X86.Concurrent.Steps
import ProofLib.X86.Core.Decode
import ProofLib.X86.Core.ModelSyscalls
import ProofLib.Core.LinuxMemHelpers
import Iris.BI.DerivedLaws
import Iris.BI.DerivedLawsLater

/-!
# Multi-Threaded Linux x86-64 `SYSCALL` Step Rules (`ProofLib.X86.Concurrent.SyscallSteps`)

- **Layer / Role**: Untrusted verification infrastructure (`ProofLib.X86:Proof`, zero `Arm64` imports).
- **Purpose**: Atomic `wpOneStepStop` and CPS `wpStop` rules over `ProofLib.X86.Concurrent.{World,Invariants,Wp}`
  for multi-threaded Linux x86-64 `SYSCALL` (`0F 05`) transitions: fetch/inversion, `SYS_clone`,
  `SYS_futex` (`FUTEX_WAIT[_PRIVATE]`, `FUTEX_WAIT_BITSET[_PRIVATE]`, `FUTEX_WAKE_PRIVATE`,
  `FUTEX_WAKE_BITSET_PRIVATE`, `FUTEX_REQUEUE_PRIVATE`, `FUTEX_CMP_REQUEUE_PRIVATE`,
  `FUTEX_WAKE_OP_PRIVATE`), `SYS_exit`, `SYS_exit_group`, `SYS_read` (`fd = 0`), and `SYS_write` (`fd = 1/2`).
-/

set_option autoImplicit false

public section

local stepindex Nat

namespace X86.Concurrent

open AsmCore AsmCore.Process X86 X86.Process X86.World
open AtomSep (DiscreteVal ExclOptRel DfracAgreeOptRel LinuxMemFrag LinuxMemRel)
open Iris Iris.OFE Iris.ORA Iris.UORA Iris.CMRA

/-! ## 0. Encoding, Register Updates, `always` Preservation, & Core Helpers -/

/-- Two-byte x86-64 `SYSCALL` instruction encoding (`0F 05`). -/
@[expose] def syscallBytes : List (BitVec 8) := [0x0f#8, 0x05#8]

/-- `FUTEX_WAIT_PRIVATE` (`FUTEX_WAIT | FUTEX_PRIVATE_FLAG = 128`). -/
@[expose] def FUTEX_WAIT_PRIVATE : BitVec 32 := 128#32

theorem decode_syscallBytes : X86.decode syscallBytes = some (.syscall, 2) := by decide

/-- Architectural register bank after a returning x86-64 `SYSCALL`: `RAX := ret`, `RCX := rcx'`, `R11 := r11'`. -/
@[expose, inline] def syscallRetRegs (rb : X86Regs) (ret rcx' r11' : BitVec 64) : X86Regs :=
  ((rb.writeReg64 .rax ret).writeReg64 .rcx rcx').writeReg64 .r11 r11'

/-- Architectural register bank of a newly spawned `SYS_clone` child thread. -/
@[expose, inline] def cloneChildRegs (rb : X86Regs) (rcx' r11' : BitVec 64) : X86Regs :=
  syscallRetRegs (if rb.readReg64 .rsi == 0#64 then rb else rb.writeReg64 .rsp (rb.readReg64 .rsi)) 0#64 rcx' r11'

theorem wakeRegs_eq_syscallRetRegs (rb : X86Regs) (rcx' r11' : BitVec 64) :
    wakeRegs rb rcx' r11' = syscallRetRegs rb 0#64 rcx' r11' := rfl

theorem x86RegsOfThread_syscallRet (ts : ThreadState) (ret nextRip rcx' r11' : BitVec 64) :
    x86RegsOfThread (ts.syscallRet ret nextRip rcx' r11') = syscallRetRegs (x86RegsOfThread ts) ret rcx' r11' := rfl

/-- Standard `always` invariant ensuring no worker thread (`t ≠ mainTid`) registers `clearChildTid`. -/
@[expose] def NoWorkerClearChildTid (ms : MtState) (_tr : List X86.Effect) : Prop :=
  ∀ t ts, t ≠ mainTid → ms.threads t = some ts → ts.clearChildTid = none

/-- Standard `always` invariant for programs whose main thread exits only via `SYS_exit_group`
    and whose workers spawn without `CLONE_CHILD_CLEARTID`. -/
@[expose] def WorkerExitAlways (ms : MtState) (_tr : List X86.Effect) : Prop :=
  (ms.shared.groupExit = none → ∃ mts, ms.threads mainTid = some mts ∧ mts.status = .Running) ∧
  (∀ t ts, t ≠ mainTid → ms.threads t = some ts → ts.clearChildTid = none)

theorem workerExitAlways_ofSingle {s : X86.State} (hrun : s.status = .Running) :
    WorkerExitAlways (MtState.ofSingle s) [] :=
  ⟨fun _ => ⟨ThreadState.ofSingle s, by simp [MtState.ofSingle], hrun⟩,
   fun _ _ hne hts => by simp [MtState.ofSingle, hne] at hts⟩

/-- Trace-independent `always` invariants preserved by multi-threaded x86-64 syscalls that keep
    `mainTid` live while `groupExit = none` and never set a worker's `clearChildTid`. -/
class AlwaysSyscallPreserved (always : MtState → List X86.Effect → Prop) : Prop where
  preserved {ms ms' : MtState} {tr tr' : List X86.Effect} :
    always ms tr →
    (ms'.shared.groupExit = none → ms.shared.groupExit = none ∧
      (∀ mts, ms.threads mainTid = some mts → mts.status = .Running →
        ∃ mts', ms'.threads mainTid = some mts' ∧ mts'.status = .Running)) →
    (∀ t ts', t ≠ mainTid → ms'.threads t = some ts' →
      ts'.clearChildTid = none ∨ ∃ ts, ms.threads t = some ts ∧ ts'.clearChildTid = ts.clearChildTid) →
    always ms' tr'

instance : AlwaysSyscallPreserved (fun _ _ => True) := ⟨fun _ _ _ => trivial⟩
instance : AlwaysSyscallPreserved NoWorkerClearChildTid where
  preserved halw _ hcct t ts' hne hts' := (hcct t ts' hne hts').elim id fun ⟨ts, hts, heq⟩ => heq ▸ halw t ts hne hts
instance : AlwaysSyscallPreserved WorkerExitAlways where
  preserved halw hmain hcct :=
    ⟨fun hge' => let ⟨hge, hlive⟩ := hmain hge'; let ⟨mts, hmts, hr⟩ := halw.1 hge; hlive mts hmts hr,
     fun t ts' hne hts' => (hcct t ts' hne hts').elim id fun ⟨ts, hts, heq⟩ => heq ▸ halw.2 t ts hne hts⟩

instance instAlwaysStepPreservedNoWorkerCct (prog : X86.Program) :
    AlwaysStepPreserved prog NoWorkerClearChildTid where
  step ms tr tid ts sRaw halw _ hts _ _ t ts' hne hts' := by
    simp only [MtState.applyThreadSingle] at hts'
    by_cases ht : t = tid
    · subst ht; simp at hts'; subst hts'; exact halw t ts hne hts
    · simp [ht] at hts'; exact halw t ts' hne hts'

instance instAlwaysStepPreservedWorkerExitAlways (prog : X86.Program) :
    AlwaysStepPreserved prog WorkerExitAlways where
  step ms tr tid ts sRaw halw hge hts _ hrun' := by
    refine ⟨fun _ => ?_, fun t ts' hne hts' => ?_⟩
    · by_cases hm : tid = mainTid
      · subst hm; simp [MtState.applyThreadSingle, hrun']
      · obtain ⟨mts, hmts, hmr⟩ := halw.1 hge
        exact ⟨mts, by simp [MtState.applyThreadSingle, Ne.symm hm, hmts], hmr⟩
    · simp only [MtState.applyThreadSingle] at hts'
      by_cases ht : t = tid
      · subst ht; simp at hts'; subst hts'; exact halw.2 t ts hne hts
      · simp [ht] at hts'; exact halw.2 t ts' hne hts'

theorem alwaysSpuriousWakePreserved_workerExitAlways :
    AlwaysSpuriousWakePreserved WorkerExitAlways := by
  intro ms tid ts uaddr rcx' r11' tr hge hts hrun _ halw
  refine ⟨fun _ => ?_, fun t ts' hne hts' => ?_⟩
  · by_cases hm : tid = mainTid
    · subst hm; simp [MtState.setThread, ThreadState.syscallRet, hrun]
    · obtain ⟨mts, hmts, hmr⟩ := halw.1 hge
      exact ⟨mts, by simp [MtState.setThread, Ne.symm hm, hmts], hmr⟩
  · simp only [MtState.setThread] at hts'
    by_cases ht : t = tid
    · subst ht; simp at hts'; subst hts'; simpa [ThreadState.syscallRet] using halw.2 t ts hne hts
    · simp [ht] at hts'; exact halw.2 t ts' hne hts'

private theorem upred_eq {Extra : ExtraGF} {P Q : X86MtIPropFor Extra} (h1 : P ⊢ Q) (h2 : Q ⊢ P) : P = Q := by
  apply Iris.UPred.ext; funext n x; exact propext ⟨fun hp => h1 n x hp, fun hq => h2 n x hq⟩

local instance {Extra : ExtraGF} : Std.Commutative (Iris.BI.BIBase.sep (PROP := X86MtIPropFor Extra)) :=
  ⟨fun _ _ => upred_eq Iris.BI.sep_comm.mp Iris.BI.sep_comm.mp⟩
local instance {Extra : ExtraGF} : Std.Associative (Iris.BI.BIBase.sep (PROP := X86MtIPropFor Extra)) :=
  ⟨fun _ _ _ => upred_eq Iris.BI.sep_assoc.mp Iris.BI.sep_assoc.mpr⟩

private theorem entails_of_eq {Extra : ExtraGF} {P Q : X86MtIPropFor Extra} (h : P = Q) : P ⊢ Q := h ▸ .rfl
private theorem sep_pure_elim_l {Extra : ExtraGF} {φ : Prop} {P Q : X86MtIPropFor Extra} (h : φ → P ⊢ Q) :
    iprop(⌜φ⌝ ∗ P) ⊢ Q := (Iris.BI.and_intro Iris.BI.sep_elim_left Iris.BI.sep_elim_right).trans (Iris.BI.pure_elim_left h)
private theorem sep_pure_intro_l {Extra : ExtraGF} {φ : Prop} {P Q : X86MtIPropFor Extra} (h : φ) (hPQ : P ⊢ Q) :
    P ⊢ iprop(⌜φ⌝ ∗ Q) := Iris.BI.emp_sep.mpr.trans (Iris.BI.sep_mono (Iris.BI.pure_intro h) hPQ)
private theorem swap3 {Extra : ExtraGF} {A B C : X86MtIPropFor Extra} : iprop((A ∗ B) ∗ C) ⊢ iprop((A ∗ C) ∗ B) :=
  entails_of_eq (by ac_rfl)
private theorem pure_have {Extra : ExtraGF} {φ : Prop} {P A R Q : X86MtIPropFor Extra}
    (hsplit : P ⊢ iprop(A ∗ R)) (hagree : A ⊢ ⌜φ⌝) (hcont : φ → iprop(A ∗ R) ⊢ Q) : P ⊢ Q :=
  hsplit.trans ((Iris.BI.sep_mono ((Iris.BI.and_intro hagree .rfl).trans
    (Iris.BI.pure_elim_left fun h => sep_pure_intro_l h .rfl)) .rfl).trans (Iris.BI.sep_assoc.mp.trans (sep_pure_elim_l hcont)))
private theorem bupd_step {Extra : ExtraGF} {P A B R Q : X86MtIPropFor Extra}
    (hupd : A ⊢ |==> B) (hsplit : P ⊢ iprop(A ∗ R)) (hcont : iprop(B ∗ R) ⊢ |==> Q) : P ⊢ |==> Q :=
  hsplit.trans ((Iris.BI.sep_mono hupd .rfl).trans (Iris.BIUpdate.frame_right.trans ((Iris.BIUpdate.mono hcont).trans Iris.BIUpdate.trans)))
private theorem sep_or_distrib_r {Extra : ExtraGF} {A B C : X86MtIPropFor Extra} :
    iprop(C ∗ (A ∨ B)) ⊢ iprop((C ∗ A) ∨ (C ∗ B)) :=
  Iris.BI.sep_comm.mp.trans ((Iris.BI.sep_mono (Iris.BI.or_elim (Iris.BI.wand_intro (Iris.BI.sep_comm.mp.trans Iris.BI.or_intro_l))
    (Iris.BI.wand_intro (Iris.BI.sep_comm.mp.trans Iris.BI.or_intro_r))) .rfl).trans (Iris.BI.wand_elim .rfl))
private theorem sep_exists_distrib_r {Extra : ExtraGF} {α : Sort _} {C : X86MtIPropFor Extra} {Ψ : α → X86MtIPropFor Extra} :
    iprop(C ∗ (∃ x, Ψ x)) ⊢ iprop(∃ x, C ∗ Ψ x) :=
  Iris.BI.sep_comm.mp.trans ((Iris.BI.sep_mono (Iris.BI.exists_elim fun x => Iris.BI.wand_intro
    (Iris.BI.sep_comm.mp.trans (Iris.BI.exists_intro (Ψ := fun y => iprop(C ∗ Ψ y)) x))) .rfl).trans (Iris.BI.wand_elim .rfl))
private theorem ex2_intro {Extra : ExtraGF} {α β : Sort _} {P : X86MtIPropFor Extra} {Ψ : α → β → X86MtIPropFor Extra}
    (a : α) (b : β) (h : P ⊢ Ψ a b) : P ⊢ iprop(∃ x y, Ψ x y) :=
  h.trans ((Iris.BI.exists_intro (Ψ := Ψ a) b).trans (Iris.BI.exists_intro (Ψ := fun x => iprop(∃ y, Ψ x y)) a))
private theorem ex3_intro {Extra : ExtraGF} {α β γ : Sort _} {P : X86MtIPropFor Extra} {Ψ : α → β → γ → X86MtIPropFor Extra}
    (a : α) (b : β) (c : γ) (h : P ⊢ Ψ a b c) : P ⊢ iprop(∃ x y z, Ψ x y z) :=
  (ex2_intro b c h).trans (Iris.BI.exists_intro (Ψ := fun x => iprop(∃ y z, Ψ x y z)) a)
private theorem ex2_elim_r {Extra : ExtraGF} {α β : Sort _} {C Q : X86MtIPropFor Extra} {Ψ : α → β → X86MtIPropFor Extra}
    (h : ∀ a b, iprop(C ∗ Ψ a b) ⊢ Q) : iprop(C ∗ ∃ a b, Ψ a b) ⊢ Q :=
  sep_exists_distrib_r.trans (Iris.BI.exists_elim fun a => sep_exists_distrib_r.trans (Iris.BI.exists_elim fun b => h a b))
private theorem fupd_empty_mask_intro {Extra : ExtraGF} {E : CoPset} {P : X86MtIPropFor Extra} : P ⊢ iprop(|={E, ∅}=> P) :=
  (Iris.BI.emp_sep.mpr.trans (Iris.BI.sep_mono (fupd_mask_subseteq (fun _ h => False.elim (CoPset.mem_empty h))) .rfl)).trans
    (fupd_frame_r.trans (fupd_mono Iris.BI.sep_elim_right))
private theorem execStatus_beq_running : (ExecStatus.Running == ExecStatus.Running) = true := rfl
private theorem execStatus_beq_running_false {st : ExecStatus} (h : st ≠ .Running) : (st == .Running) = false := by
  cases st with | Running => exact absurd rfl h | _ => rfl
private theorem readReg64_of_x86Regs {ms : MtState} {ts : ThreadState} {rb : X86Regs}
    (hrb : x86RegsOfThread ts = rb) (r : Reg64) : (ms.toThreadSingle ts).readReg64 r = rb.readReg64 r := by rw [← hrb]; rfl
private theorem spawnAuth_eq_of_single {Extra : ExtraGF} {b : Bool} {dq : DFrac} :
    iprop(ownSpawnAuth (Extra := Extra) b ∗ singleThread dq) ⊢ ⌜b = false⌝ := by
  cases b with | false => exact Iris.BI.pure_intro rfl | true => exact (spawnAuth_true_single_false dq).trans (Iris.BI.pure_mono False.elim)
private theorem spawnAuth_eq_of_multi {Extra : ExtraGF} {b : Bool} :
    iprop(ownSpawnAuth (Extra := Extra) b ∗ multiThreaded) ⊢ ⌜b = true⌝ := by
  cases b with | true => exact Iris.BI.pure_intro rfl | false => exact spawnAuth_false_multi_false.trans (Iris.BI.pure_mono False.elim)
private theorem regFile_set_syscall_clobber (rf : RegFile) (rcx0 r110 ret rcx' r11' : BitVec 64) :
    (((((rf.set .rcx rcx0).set .r11 r110).set .rax ret).set .rcx rcx').set .r11 r11') =
      (((rf.set .rax ret).set .rcx rcx').set .r11 r11') := by apply RegFile.ext <;> simp [RegFile.set]
private theorem always_setThread_running {always : MtState → List X86.Effect → Prop} [AlwaysSyscallPreserved always]
    {ms msBase : MtState} {tid : Tid} {ts ts' : ThreadState} {tr tr' : List X86.Effect} (halw : always ms tr)
    (hge : ms.shared.groupExit = none) (_ : msBase.shared.groupExit = none) (hthB : msBase.threads = ms.threads)
    (hts : ms.threads tid = some ts) (hrun' : ts'.status = .Running) (hcct' : ts'.clearChildTid = ts.clearChildTid) :
    always (msBase.setThread tid ts') tr' :=
  AlwaysSyscallPreserved.preserved halw
    (fun _ => ⟨hge, fun mts hmts hr => by
      by_cases hm : mainTid = tid
      · subst hm; exact ⟨ts', by simp [MtState.setThread], hrun'⟩
      · exact ⟨mts, by simp [MtState.setThread, hm, hthB, hmts], hr⟩⟩)
    (fun t t0 _ ht0 => by
      simp only [MtState.setThread, hthB] at ht0
      by_cases ht : t = tid
      · subst t; simp at ht0; subst ht0; exact Or.inr ⟨ts, hts, hcct'⟩
      · simp [ht] at ht0; exact Or.inr ⟨t0, ht0, rfl⟩)

/-! ## 1. `SYSCALL` Fetch, Extraction, & Step Inversion -/

/-- Owning executable `codeBytes rip bs` (`1 ≤ bs.length ≤ 15`) with `X86.decode bs = some (inst, bs.length)`
    determines `prog.fetchMem ms.shared.mem rip` whenever `prog.externAt? rip = none`. -/
theorem codeBytes_fetchMem_svc {Extra : ExtraGF} {prog : X86.Program} {ms : GhostMtState} {rip : BitVec 64}
    {bs : List (BitVec 8)} {inst : Instr} (hext : prog.externAt? rip = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15) (hdec : X86.decode bs = some (inst, bs.length)) :
    iprop(ownMtStateAuth (Extra := Extra) ms ∗ codeBytes rip bs) ⊢
      ⌜prog.fetchMem ms.shared.mem rip = some (inst, bs.length)⌝ := by
  rw [codeBytes_eq]; refine (ownMtStateAuth_frag_agree ms _).trans (Iris.BI.pure_mono fun hrel => ?_)
  have hlen64 : bs.length ≤ 2 ^ 64 := by omega
  have hfetch : X86.fetchInst ms.shared.mem rip = some (inst, bs.length) := by
    refine X86.fetchInst_of_rx_bytes hpos hle15 hdec fun i hi => ?_
    have hdiff : ((rip + BitVec.ofNat 64 i) - rip).toNat = i := by
      have : (rip + BitVec.ofNat 64 i) - rip = BitVec.ofNat 64 i := by bv_omega
      rw [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hIdx : ((rip + BitVec.ofNat 64 i) - rip).toNat < bs.length := by rw [hdiff]; exact hi
    have hsome : (LinuxMemFrag.fragCodeAt rip bs).codeMem (rip + BitVec.ofNat 64 i) =
        some (toAgree ⟨bs[(rip + BitVec.ofNat 64 i - rip).toNat]'hIdx⟩) := by
      simp only [LinuxMemFrag.fragCodeAt, hlen64, ↓reduceIte, hIdx, ↓reduceDIte]
    obtain ⟨b, hag, hp, hnlf, hr8⟩ := hrel.2.2.2.2.2.1 _ _ hsome
    have hb : bs[(rip + BitVec.ofNat 64 i - rip).toNat]'hIdx = b :=
      congrArg DiscreteVal.val (OFE.Discrete.discrete_0 (Iris.toAgree.inj (OFE.Dist.of_eq (n := 0) hag)))
    exact ⟨hp, hnlf, hr8.trans (hb.symm.trans (by congr 1))⟩
  unfold CpuProgram.fetchMem; simp [hext, hfetch]

/-- Step inversion for `MtStep` at a `SYSCALL` instruction: extracts `MtSvcStep`. -/
theorem mtStep_svc_inv {prog : X86.Program} {ms ms' : MtState} {tid : Tid} {ts : ThreadState} {len : Nat}
    (hts : ms.threads tid = some ts) (hawake : ts.futexWait = none)
    (hfetch : prog.fetchMem ms.shared.mem ts.rip = some (.syscall, len))
    (hstep : MtStep prog ms tid ms') : MtSvcStep prog ms tid ts len ms' := by
  cases hstep with
  | exec _ ht _ _ hf hns _ _ => rw [hts] at ht; cases ht; rw [hfetch] at hf; cases hf; exact absurd rfl hns
  | exec_nondet _ ht _ _ hf hn _ => rw [hts] at ht; cases ht; rw [hfetch] at hf; cases hf; cases hn
  | exec_svc _ ht _ _ hf hsvc => rw [hts] at ht; cases ht; rw [hfetch] at hf; cases hf; exact hsvc
  | halt_unmapped _ ht _ _ hf _ => rw [hts] at ht; cases ht; rw [hfetch] at hf; cases hf
  | futex_spurious_wake _ ht _ hw => rw [hts] at ht; cases ht; rw [hawake] at hw; cases hw
  | futex_deadlock_stutter _ ht _ hw _ => rw [hts] at ht; cases ht; rw [hawake] at hw; cases hw

/-- Agreement lemma for `fsOwn`: extracts `ms.shared.fs.entries = entries`. -/
theorem fsOwn_agree {Extra : ExtraGF} (ms : GhostMtState) (dq : DFrac) (entries : FsPath → Option FsEntry) :
    iprop(ownMtStateAuth (Extra := Extra) ms ∗ fsOwn dq entries) ⊢ ⌜ms.shared.fs.entries = entries⌝ := by
  rw [fsOwn_eq]; exact (ownMtStateAuth_frag_agree ms _).trans (Iris.BI.pure_mono fun hrel => (AtomSep.linuxMemRel_fsEntries_eq hrel.2.2.2.2).2)

private theorem read32_of_readBytes_leBytes32 {m : Memory} {addr : BitVec 64} {v : BitVec 32}
    (h : m.readBytes addr 4 = AsmCore.leBytes32 v) : m.read32 addr = v := by
  have h0 : m.read8 addr = v.extractLsb' 0 8 := by have := congrArg (·[0]?) h; simpa [AsmCore.Mem.readBytes, AsmCore.leBytes32] using this
  have h1 : m.read8 (addr + 1#64) = v.extractLsb' 8 8 := by have := congrArg (·[1]?) h; simpa [AsmCore.Mem.readBytes, AsmCore.leBytes32] using this
  have h2 : m.read8 (addr + 1#64 + 1#64) = v.extractLsb' 16 8 := by have := congrArg (·[2]?) h; simpa [AsmCore.Mem.readBytes, AsmCore.leBytes32] using this
  have h3 : m.read8 (addr + 1#64 + 1#64 + 1#64) = v.extractLsb' 24 8 := by have := congrArg (·[3]?) h; simpa [AsmCore.Mem.readBytes, AsmCore.leBytes32] using this
  have hbits : v.extractLsb' 24 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 0 8 = v := by
    apply BitVec.eq_of_getElem_eq; intro i hi; simp only [BitVec.getElem_append, BitVec.getElem_extractLsb']
    split
    · rw [Nat.zero_add]; exact BitVec.getLsbD_eq_getElem hi
    · split
      · rw [BitVec.getLsbD_eq_getElem (by omega)]; congr 1; omega
      · split <;> (rw [BitVec.getLsbD_eq_getElem (by omega)]; congr 1; omega)
  unfold AsmCore.Mem.read32
  rw [show addr + 0#64 = addr by bv_omega, show addr + 2#64 = addr + 1#64 + 1#64 by bv_omega,
    show addr + 3#64 = addr + 1#64 + 1#64 + 1#64 by bv_omega, h0, h1, h2, h3]; exact hbits

/-- Agreement lemma for `ptsTo32`: extracts `canRead`, `read32 = v`, and canonical user-VA bound. -/
theorem ptsTo32_read32_agree {Extra : ExtraGF} (ms : GhostMtState) (addr : BitVec 64) (dq : DFrac) (v : BitVec 32) :
    iprop(ownMtStateAuth (Extra := Extra) ms ∗ ptsTo32 addr dq v) ⊢
      ⌜ms.shared.mem.canRead addr 4 = true ∧ ms.shared.mem.read32 addr = v ∧
       addr.toNat + 4 ≤ X86_USER_VA_LIMIT.toNat⌝ := by
  rw [ptsTo32_eq, ptsToBytes_eq]; refine (ownMtStateAuth_frag_agree ms _).trans (Iris.BI.pure_mono fun hrel => ?_)
  have hcr := AtomSep.linuxMemRel_ptsTo_canRead hrel.2.2.2.2
  exact ⟨hcr, read32_of_readBytes_leBytes32 (AtomSep.linuxMemRel_ptsTo_readBytes hrel.2.2.2.2),
    AtomSep.va_bound_of_canReadCore x86VaSlotConfig.vaLimit_le hrel.1 (by omega) (by decide) hcr⟩

private theorem ptsTo32_canWrite_of_ne_discard {Extra : ExtraGF} (ms : GhostMtState) (addr : BitVec 64)
    (dq : DFrac) (v : BitVec 32) (hne : dq ≠ .discard) :
    iprop(ownMtStateAuth (Extra := Extra) ms ∗ ptsTo32 addr dq v) ⊢
      ⌜ms.shared.mem.canWrite addr 4 = true⌝ := by
  rw [ptsTo32_eq, ptsToBytes_eq]
  refine (ownMtStateAuth_frag_agree ms _).trans (Iris.BI.pure_mono fun hrel => ?_)
  have hlen := AtomSep.linuxMemRel_ptsTo_len_le hrel.2.2.2.2
  have hperm : ∀ a, (a - addr).toNat < (leBytes32 v).length → ms.shared.mem.perm a = some Perm.rw := fun a hIdx => by
    obtain ⟨_, _, _, _, _, hp⟩ := hrel.2.2.2.2.1 a (.inr (dq, Iris.toAgree ⟨(leBytes32 v)[(a - addr).toNat]'hIdx⟩))
      (by simp only [fragOfLinux, LinuxMemFrag.fragPtsTo, hlen, ↓reduceIte, hIdx, ↓reduceDIte])
    cases dq with
    | discard => exact absurd rfl hne
    | own _ | ownDiscard _ => exact hp
  exact AtomSep.LinuxMem.allPerm_of_pointwise fun i hi => by
    have hdiff := AtomSep.LinuxMem.sub_add_ofNat64_toNat (addr := addr) (i := i) (by omega)
    rw [hperm _ (by simp [leBytes32]; omega)]; rfl

section CommonVars
variable {Extra : ExtraGF} {prog : X86.Program} {stop always : MtState → List X86.Effect → Prop}
variable {cpuPre : CpuProfile → Prop} {childWp : WpCarrier Extra} {tid : Tid} {E : CoPset} {rip : BitVec 64} {rb : X86Regs}

private theorem wpOneStep_svc_intro {P : X86MtIPropFor Extra} {Post : ThreadNext → X86MtIPropFor Extra}
    (hext : prog.externAt? rip = none)
    (h : ∀ (g : GhostMtState) (tr : List X86.Effect) (os : Tid) (ts : ThreadState),
      MtStateWf cpuPre g → always g.ms tr → g.shared.groupExit = none →
      g.lthreads tid = some (os, ts) → ts.status = .Running → ts.rip = rip → ts.futexWait = none →
      x86RegsOfThread ts = rb → ts.vecHi = VecHiFile.empty → ts.kmasks = KMaskRegFile.empty →
      prog.fetchMem g.shared.mem ts.rip = some (.syscall, 2) →
      iprop(P ∗ ownMtStateAuth (Extra := Extra) g ∗ regsOwnAt tid rb ∗
            ownSpawnAuth (mtIsMultiThreaded g) ∗ blockedRegsPool g (g.nextTid - 1)) ⊢
        iprop(⌜∃ ms', MtSvcStep prog g.ms os ts 2 ms'⌝ ∗
          ∀ ms' : MtState, ⌜MtSvcStep prog g.ms os ts 2 ms'⌝ -∗ (£ 1 : X86MtIPropFor Extra) -∗ |==> (
            ∃ g' : GhostMtState,
              ⌜g'.ms = ms' ∧ GhostStepCompat g g' tid⌝ ∗
              MtStateInterpStop prog stop g' (tr ++ mtStepEffects prog g.ms os ms') always cpuPre ∗
              Post (threadNext g' tid) ∗ wokenRegsPool g g' tid (g.nextTid - 1) ∗
              (if g'.nextTid > g.nextTid then threadCont childWp g' g.nextTid ⊤ else emp)))) :
    iprop(codeBytes (Extra := Extra) rip syscallBytes ∗ regsOwnAt tid rb ∗ P) ⊢
      wpOneStepStop prog stop childWp tid E rip Post always cpuPre := by
  rw [wpOneStepStop_eq]; refine Iris.BI.forall_intro fun g => Iris.BI.forall_intro fun tr => Iris.BI.wand_intro (Iris.BI.wand_intro ?_)
  cases hge : g.shared.groupExit with
  | some st =>
    have hge' : g.ms.shared.groupExit = some st := hge
    refine (Iris.BI.affine.trans ((sep_pure_intro_l (by rw [threadCanStepOrDone_eq]; exact Or.inl (by simp [hge]))
      (Iris.BI.forall_intro fun _ => Iris.BI.forall_intro fun _ => Iris.BI.wand_intro (Iris.BI.sep_comm.mp.trans (sep_pure_elim_l fun ⟨_, hs⟩ => by
        cases hs with | exec h | exec_nondet h | exec_svc h | halt_unmapped h | futex_spurious_wake h | futex_deadlock_stutter h => rw [hge'] at h; cases h)))).trans
      Iris.BI.or_intro_r)).trans fupd_empty_mask_intro
  | none =>
    cases hl : g.lthreads tid with
    | none =>
      refine (Iris.BI.affine.trans ((sep_pure_intro_l (by rw [threadCanStepOrDone_eq]; exact Or.inr (by simp [hl]))
        (Iris.BI.forall_intro fun _ => Iris.BI.forall_intro fun _ => Iris.BI.wand_intro (Iris.BI.sep_comm.mp.trans (sep_pure_elim_l fun ⟨⟨_, hl', _, _⟩, _⟩ => by
          cases hl')))).trans
        Iris.BI.or_intro_r)).trans fupd_empty_mask_intro
    | some p =>
      rcases p with ⟨os, ts⟩
      by_cases hrun : ts.status = .Running
      · refine Iris.BI.sep_comm.mp.trans (sep_pure_elim_l fun hguard => ?_)
        have hts : g.threads tid = some ts := GhostMtState.threads_eq_some_of_lthreads hl
        have ⟨hrip, hfw⟩ := hguard ts hts hrun
        rw [mtStateInterpStop_eq]; simp only [hge, Option.isNone_none, ↓reduceIte]
        have hpull : iprop((codeBytes (Extra := Extra) rip syscallBytes ∗ regsOwnAt tid rb ∗ P) ∗
              ownMtStateAuth g ∗ ownSpawnAuth (mtIsMultiThreaded g) ∗ ⌜MtStateWf cpuPre g⌝ ∗ ⌜always g.ms tr⌝ ∗
              ⌜g.procStatus = .Running ∨ stop g.ms tr⌝ ∗ blockedRegsPool g (g.nextTid - 1)) ⊢
            iprop(⌜MtStateWf cpuPre g ∧ always g.ms tr⌝ ∗ (codeBytes rip syscallBytes ∗ regsOwnAt tid rb ∗ P ∗
              ownMtStateAuth g ∗ ownSpawnAuth (mtIsMultiThreaded g) ∗ blockedRegsPool g (g.nextTid - 1))) :=
          (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_assoc.mpr.trans
            (Iris.BI.sep_mono ((Iris.BI.and_intro Iris.BI.sep_elim_left Iris.BI.sep_elim_right).trans Iris.BI.pure_and.mp)
              Iris.BI.sep_elim_right))))).trans (entails_of_eq (by ac_rfl))
        refine hpull.trans (sep_pure_elim_l fun ⟨hwf, halw⟩ => ?_)
        have hms_ts : g.ms.threads os = some ts := ((mtStateWf_coupled hwf).2.1 tid os ts hl hrun).2.2
        refine pure_have (A := iprop(ownMtStateAuth g ∗ codeBytes rip syscallBytes))
          (R := iprop(regsOwnAt tid rb ∗ P ∗ ownSpawnAuth (mtIsMultiThreaded g) ∗ blockedRegsPool g (g.nextTid - 1)))
          (entails_of_eq (by ac_rfl)) (codeBytes_fetchMem_svc hext (by decide) (by decide) decode_syscallBytes) fun hfetch => ?_
        refine pure_have (A := iprop(ownMtStateAuth g ∗ regsOwnAt tid rb))
          (R := iprop(codeBytes rip syscallBytes ∗ P ∗ ownSpawnAuth (mtIsMultiThreaded g) ∗ blockedRegsPool g (g.nextTid - 1)))
          (entails_of_eq (by ac_rfl)) (regsOwnAt_agree g tid rb) fun ⟨ts0, hts0, hrb, hvec, hkm⟩ => ?_
        rw [hts] at hts0; cases hts0
        have hfetch' : prog.fetchMem g.shared.mem ts.rip = some (.syscall, 2) := hrip ▸ hfetch
        have hdrop : iprop((ownMtStateAuth (Extra := Extra) g ∗ regsOwnAt tid rb) ∗ codeBytes rip syscallBytes ∗ P ∗
            ownSpawnAuth (mtIsMultiThreaded g) ∗ blockedRegsPool g (g.nextTid - 1)) ⊢
            iprop(P ∗ ownMtStateAuth g ∗ regsOwnAt tid rb ∗ ownSpawnAuth (mtIsMultiThreaded g) ∗ blockedRegsPool g (g.nextTid - 1)) :=
          (entails_of_eq (Q := iprop(codeBytes rip syscallBytes ∗
            (P ∗ ownMtStateAuth g ∗ regsOwnAt tid rb ∗ ownSpawnAuth (mtIsMultiThreaded g) ∗ blockedRegsPool g (g.nextTid - 1)))) (by ac_rfl)).trans Iris.BI.sep_elim_right
        have hmask : (iprop(emp) : X86MtIPropFor Extra) ⊢ iprop(|={E, ∅}=> |={∅, E}=> emp) :=
          fupd_mask_subseteq (fun _ hc => False.elim (CoPset.mem_empty hc))
        refine (Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono (hdrop.trans (h g tr os ts hwf halw hge hl hrun hrip hfw hrb hvec hkm hfetch')) hmask)).trans ?_
        refine fupd_frame_l.trans (fupd_mono (Iris.BI.Entails.trans ?_ Iris.BI.or_intro_r))
        refine Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono (Iris.BI.pure_mono fun ⟨ms', hsvc⟩ => by
          rw [threadCanStepOrDone_eq]; exact Or.inr (by simp only [hl]; exact Or.inr ⟨ms', MtStep.exec_svc hge hms_ts hrun hfw hfetch' hsvc⟩)) ?_)
        refine Iris.BI.forall_intro fun os' => Iris.BI.forall_intro fun ms' => Iris.BI.wand_intro ?_
        refine Iris.BI.sep_comm.mp.trans (sep_pure_elim_l fun ⟨⟨ts0, hl0, _, _⟩, hmt⟩ => ?_)
        cases hl0
        have hsvc : MtSvcStep prog g.ms os ts 2 ms' := mtStep_svc_inv hms_ts hfw hfetch' hmt
        refine ((Iris.BI.sep_mono (Iris.BI.forall_elim (PROP := X86MtIPropFor Extra) ms') .rfl).trans ?_)
        refine (Iris.BI.sep_mono (Iris.BI.sep_emp.mpr.trans ((Iris.BI.sep_mono .rfl (Iris.BI.pure_intro hsvc)).trans (Iris.BI.wand_elim .rfl))) .rfl).trans ?_
        refine Iris.BI.later_intro.trans (Iris.BI.later_mono (Iris.BI.wand_intro
          (swap3.trans ((Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans ((Iris.BI.sep_mono bupd_fupd .rfl).trans
            (fupd_frame_r.trans ((fupd_mono (fupd_frame_l.trans (fupd_mono Iris.BI.sep_emp.mp))).trans fupd_trans)))))))
      · refine (Iris.BI.affine.trans ((sep_pure_intro_l (by rw [threadCanStepOrDone_eq]; exact Or.inr (by simp [hl, ThreadState.isRunnable, execStatus_beq_running_false hrun]))
          (Iris.BI.forall_intro fun _ => Iris.BI.forall_intro fun _ => Iris.BI.wand_intro (Iris.BI.sep_comm.mp.trans (sep_pure_elim_l fun ⟨⟨_, hl', hr', _⟩, _⟩ => by
            cases hl'; exact False.elim (hrun hr'))))).trans Iris.BI.or_intro_r)).trans fupd_empty_mask_intro

private theorem finish_running_setThread [AlwaysSyscallPreserved always] {g gBase : GhostMtState} {tr : List X86.Effect}
    {os : Tid} {ts ts' : ThreadState} {Post : ThreadNext → X86MtIPropFor Extra} {Q : X86MtIPropFor Extra}
    (hwfB : MtStateWf cpuPre gBase) (halw : always g.ms tr) (hge : g.shared.groupExit = none)
    (hgeB : gBase.shared.groupExit = none) (hlB : gBase.lthreads = g.lthreads) (hntB : gBase.nextLtid = g.nextLtid)
    (hmsB_th : gBase.ms.threads = g.ms.threads)
    (hl : g.lthreads tid = some (os, ts)) (hrun : ts.status = .Running)
    (hfw : ts.futexWait = none) (hrun' : ts'.status = .Running)
    (hrip' : ts'.rip = rip + 2#64) (hfw' : ts'.futexWait = none)
    (hvec' : ts'.vecHi = VecHiFile.empty ∧ ts'.kmasks = KMaskRegFile.empty)
    (hsig' : (ts'.sigPending &&& ~~~ts'.sigMask) = 0#64 ∧ (ts'.sigPending &&& ~~~SIGABRT_MASK) = 0#64)
    (hcct' : ts'.clearChildTid = ts.clearChildTid) (hpost : Q ⊢ Post (.running (rip + 2#64))) :
    let g1 := gBase.setThread tid ts'
    iprop(ownMtStateAuth (Extra := Extra) g1 ∗ ownSpawnAuth (mtIsMultiThreaded g) ∗ blockedRegsPool g (g.nextTid - 1) ∗ Q) ⊢
      iprop(∃ g' : GhostMtState,
        ⌜g'.ms = gBase.ms.setThread os ts' ∧ GhostStepCompat g g' tid⌝ ∗
        MtStateInterpStop prog stop g' (tr ++ mtStepEffects prog g.ms os (gBase.ms.setThread os ts')) always cpuPre ∗
        Post (threadNext g' tid) ∗ wokenRegsPool g g' tid (g.nextTid - 1) ∗
        (if g'.nextTid > g.nextTid then threadCont childWp g' g.nextTid ⊤ else emp)) := by
  intro g1
  have hl_b : gBase.lthreads tid = some (os, ts) := hlB ▸ hl
  have hts : g.threads tid = some ts := GhostMtState.threads_eq_some_of_lthreads hl
  have hts_b : gBase.threads tid = some ts := GhostMtState.threads_eq_some_of_lthreads hl_b
  have hms_ts : g.ms.threads os = some ts := by
    have h := ((mtStateWf_coupled hwfB).2.1 tid os ts hl_b hrun).2.2
    rw [hmsB_th] at h; exact h
  have hg1_ms : g1.ms = gBase.ms.setThread os ts' := GhostMtState.setThread_ms_of_some hl_b
  have hcompat : GhostStepCompat g g1 tid :=
    ⟨Or.inl (by simp [g1, hntB]), fun t hne _ => Or.inl (by
      rw [GhostMtState.setThread_threads_ne _ _ hne]; unfold GhostMtState.threads; rw [hlB])⟩
  have hwf1 : MtStateWf cpuPre g1 := mtStateWf_setThread hwfB hts_b hrun (fun h => absurd hrun' h) (fun _ => hvec') hsig' (fun _ => Or.inl hrun')
  have halw1 : always g1.ms (tr ++ mtStepEffects prog g.ms os (gBase.ms.setThread os ts')) := by
    rw [hg1_ms]; exact always_setThread_running halw hge hgeB hmsB_th hms_ts hrun' hcct'
  have htn : threadNext g1 tid = .running (rip + 2#64) := by
    rw [threadNext_eq]; simp [g1, hgeB, GhostMtState.setThread_threads_of_some hl_b, hrun', execStatus_beq_running, hfw', hrip']
  have hblk : blockedRegsPool (Extra := Extra) g1 (g1.nextTid - 1) = blockedRegsPool g (g.nextTid - 1) := by
    rw [show g1.nextTid = g.nextTid by simp [g1, GhostMtState.nextTid, hntB]]; refine blockedRegsPool_congr fun t _ _ => ?_
    rw [blockedRegOfThread_eq, blockedRegOfThread_eq, GhostMtState.setThread_threads_of_some hl_b]
    by_cases ht : t = tid
    · subst t; simp [hts, hfw, hfw']
    · simp only [beq_false_of_ne ht, Bool.false_eq_true, ↓reduceIte]; unfold GhostMtState.threads; rw [hlB]
  have hwk : (iprop(emp) : X86MtIPropFor Extra) ⊢ wokenRegsPool g g1 tid (g.nextTid - 1) :=
    wokenRegsPool_same_other fun t _ _ hne => by
      rw [GhostMtState.setThread_threads_ne _ _ hne]; unfold GhostMtState.threads; rw [hlB]
  have hg1_ge : g1.shared.groupExit = none := by rw [GhostMtState.setThread_shared]; exact hgeB
  have hsi := mtStateInterpStop_intro (Extra := Extra) (prog := prog) (stop := stop) (always := always) (cpuPre := cpuPre)
    (tr := tr ++ mtStepEffects prog g.ms os (gBase.ms.setThread os ts')) hwf1 halw1 (Or.inl ((mtStateWf_procStatus_running_iff hwf1).mpr hg1_ge))
  rw [hg1_ge] at hsi; simp only [Option.isNone_none, ↓reduceIte] at hsi
  rw [show mtIsMultiThreaded g1 = mtIsMultiThreaded g by simp [mtIsMultiThreaded, g1, GhostMtState.nextTid, hntB], hblk] at hsi
  refine (entails_of_eq (Q := iprop((ownMtStateAuth g1 ∗ ownSpawnAuth (mtIsMultiThreaded g) ∗ blockedRegsPool g (g.nextTid - 1)) ∗ Q)) (by ac_rfl)).trans ?_
  refine (Iris.BI.sep_mono hsi (hpost.trans (Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono .rfl (Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono hwk .rfl)))))).trans ?_
  have hemp : iprop(if g1.nextTid > g.nextTid then threadCont childWp g1 g.nextTid ⊤ else emp) = iprop(emp) :=
    ite_eq_right (fun hc => absurd hc (by simp [g1, GhostMtState.nextTid, hntB]))
  have hhp : g1.ms = gBase.ms.setThread os ts' ∧ GhostStepCompat g g1 tid := ⟨hg1_ms, hcompat⟩
  refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono (entails_of_eq (congrArg Post htn.symm)) (Iris.BI.sep_mono .rfl (entails_of_eq hemp.symm)))).trans ?_
  exact (sep_pure_intro_l hhp .rfl).trans (Iris.BI.exists_intro (Ψ := fun g' =>
    iprop(⌜g'.ms = gBase.ms.setThread os ts' ∧ GhostStepCompat g g' tid⌝ ∗
      MtStateInterpStop prog stop g' (tr ++ mtStepEffects prog g.ms os (gBase.ms.setThread os ts')) always cpuPre ∗
      Post (threadNext g' tid) ∗ wokenRegsPool g g' tid (g.nextTid - 1) ∗
      (if g'.nextTid > g.nextTid then threadCont childWp g' g.nextTid ⊤ else emp))) g1)

private theorem wpStop_bind_running {rip' : BitVec 64} {P Q R : X86MtIPropFor Extra}
    (hstep : P ⊢ wpOneStepStop prog stop (wpStopCarrier prog stop always cpuPre) tid E rip (fun tn => iprop(⌜tn = .running rip'⌝ ∗ Q)) always cpuPre)
    (hcont : iprop(Q ∗ R) ⊢ wpStop prog stop tid E rip' always cpuPre) :
    iprop(P ∗ R) ⊢ wpStop prog stop tid E rip always cpuPre :=
  ((Iris.BI.sep_mono hstep .rfl).trans wpOneStepStop_frame_r).trans ((Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono .rfl
    (Iris.BI.forall_intro fun tn => Iris.BI.wand_intro (Iris.BI.emp_sep.mp.trans
      ((entails_of_eq (Q := iprop(⌜tn = .running rip'⌝ ∗ (Q ∗ R))) (by ac_rfl)).trans
        (sep_pure_elim_l fun htn => by subst htn; rw [threadContOf_running, ← wpStop_eq_carrier]; exact hcont)))))).trans wpStop_bind_step)

/-! ## 2. `SYS_clone` (`__NR_clone = 56`) -/

private theorem linuxMemRel_congr_shared {m : Memory} {os1 os2 : LinuxOsState} {l : LinuxMemFrag}
    (hsh : SharedLinuxOnly l) (hbrkS : os2.brkStart = os1.brkStart) (hbrk : os2.brk = os1.brk)
    (hphys : os2.physMemAvail = os1.physMemAvail) (hfs : os2.fs = os1.fs) (htr : os2.trace = os1.trace)
    (hsa : os2.sigActions = os1.sigActions) (hstk : os2.isStackByte = os1.isStackByte)
    (hrel : LinuxMemRel x86VaSlotConfig m os1 l) : LinuxMemRel x86VaSlotConfig m os2 l := by
  have hrel' := AtomSep.linuxMemRel_of_os_same (os' := { os2 with sigAltStack := os1.sigAltStack, sigMask := os1.sigMask, sigPending := os1.sigPending })
    hbrkS hbrk hphys hfs (by rw [htr]) (by rw [htr]) (by rw [htr]) hsa rfl rfl rfl hrel hstk
  rcases hrel' with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, _, _, _, h17⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, by rw [hsh.1]; trivial, by rw [hsh.2.1]; trivial, by rw [hsh.2.2]; trivial, h17⟩

private theorem mtStateAuth_update_clone {g : GhostMtState} {os childOsTid : Tid} {ts parentTs childTs : ThreadState} {parentRb childRb : X86Regs}
    (hwf : MtStateWf cpuPre g) (hl : g.lthreads tid = some (os, ts))
    (hprb : x86RegsOfThread parentTs = parentRb) (hpvec : parentTs.vecHi = VecHiFile.empty) (hpkm : parentTs.kmasks = KMaskRegFile.empty)
    (hpfs : parentTs.fsBase = ts.fsBase) (hpgs : parentTs.gsBase = ts.gsBase) (hpsas : parentTs.sigAltStack = ts.sigAltStack)
    (hpsm : parentTs.sigMask = ts.sigMask) (hpsp : parentTs.sigPending = ts.sigPending)
    (hcrb : x86RegsOfThread childTs = childRb) (hcvec : childTs.vecHi = VecHiFile.empty) (hckm : childTs.kmasks = KMaskRegFile.empty)
    (hcsp : childTs.sigPending = 0#64) :
    let g' : GhostMtState := g.spawnChild tid parentTs childOsTid childTs g.shared.mem
    iprop(ownMtStateAuth (Extra := Extra) g ∗ regsOwnAt tid rb) ⊢ |==> iprop(ownMtStateAuth g' ∗ regsOwnAt tid parentRb ∗ regsOwnAt g.nextTid childRb) := by
  intro g'
  have hts : g.threads tid = some ts := GhostMtState.threads_eq_some_of_lthreads hl
  have hne_pc : tid ≠ g.nextTid := Nat.ne_of_lt (mtStateWf_tid_bounds hwf hts).2
  have hnone_c := hwf.2.2.2.1 g.nextTid (Nat.le_refl _)
  have hsig_t := hwf.2.2.2.2.2.2.2.1.2 tid ts hts
  have hg'_sh : g'.shared = g.shared := GhostMtState.spawnChild_shared_of_some hl
  rw [regsOwnAt_eq, regsOwnAt_eq, regsOwnAt_eq, ← ownMtFrag_op]; refine ownMtStateAuth_frag_update fun frame hrel => ?_
  have hfr_c : frame.threads g.nextTid = {} := Classical.byContradiction fun hne => by
    have hne' : (fragRegsAt tid rb • frame).threads g.nextTid ≠ {} := by
      simp only [X86MtMachineFrag.op_threads, fragRegsAt, fragAtTid, hne_pc.symm, ↓reduceIte]; rw [← X86ThreadCpuFrag.unit_eq, UORA.unit_left_id]; exact hne
    obtain ⟨_, hc, _⟩ := hrel.2.2.1 g.nextTid hne'; rw [hnone_c] at hc; cases hc
  have hne_p : (fragRegsAt tid rb • frame).threads tid ≠ {} := fun hab => by
    have hr := congrArg X86ThreadCpuFrag.regs hab
    simp only [X86MtMachineFrag.op_threads, X86ThreadCpuFrag.op_regs, fragRegsAt, fragAtTid, ↓reduceIte] at hr
    cases h : (frame.threads tid).regs <;> rw [h] at hr <;> cases hr
  obtain ⟨ts0, hts0, htr0⟩ := hrel.2.2.1 tid hne_p; rw [hts] at hts0; cases hts0
  have hfr_p_regs := (AtomSep.exclOptRel_op_some_frame_none (by simpa [fragRegsAt, fragAtTid] using htr0.1)).1
  have hsig' : X86MtSigStateInv g' := ⟨by rw [hg'_sh]; exact hrel.2.1.1, fun t t0 ht0 => by
    rw [GhostMtState.spawnChild_threads_of_some hl] at ht0
    by_cases hc : t = g.nextLtid
    · subst t; simp at ht0; subst ht0; rw [hcsp]; exact ⟨BitVec.zero_and, BitVec.zero_and⟩
    · simp [hc] at ht0
      by_cases hp : t = tid
      · subst t; simp at ht0; subst ht0; rw [hpsp, hpsm]; exact hsig_t
      · simp [hp] at ht0; exact hrel.2.1.2 t t0 ht0⟩
  have hshFr : SharedLinuxOnly frame.linux := by simpa [fragRegsAt, fragAtTid] using hrel.2.2.2.1
  have hne_pc' : tid ≠ g.nextLtid := hne_pc
  refine ⟨by rw [hg'_sh]; exact hrel.1, hsig', fun t htne => ?_, by simpa [fragRegsAt, fragAtTid] using hshFr, ?_⟩
  · by_cases hc : t = g.nextTid
    · subst t; refine ⟨childTs, by rw [GhostMtState.spawnChild_threads_of_some hl]; simp [GhostMtState.nextTid], ?_⟩
      have htf : ((fragRegsAt tid parentRb • fragRegsAt g.nextTid childRb) • frame).threads g.nextTid = { regs := some (.excl ⟨childRb⟩) } := by
        simp only [X86MtMachineFrag.op_threads, fragRegsAt, fragAtTid, hne_pc.symm, ↓reduceIte, hfr_c]
        rw [← X86ThreadCpuFrag.unit_eq, UORA.unit_left_id, ORA.comm, UORA.unit_left_id]
      rw [htf]; exact ⟨⟨hcrb, hcvec, hckm⟩, trivial, trivial, trivial, trivial, trivial⟩
    · have hc' : t ≠ g.nextLtid := hc
      by_cases hp : t = tid
      · subst t; refine ⟨parentTs, by rw [GhostMtState.spawnChild_threads_of_some hl]; simp [hne_pc'], ?_⟩
        have htf : ((fragRegsAt tid parentRb • fragRegsAt g.nextTid childRb) • frame).threads tid =
            ({ regs := some (.excl ⟨parentRb⟩) } : X86ThreadCpuFrag) • frame.threads tid := by
          simp only [X86MtMachineFrag.op_threads, fragRegsAt, fragAtTid, hne_pc, ↓reduceIte]
          rw [← X86ThreadCpuFrag.unit_eq, @ORA.comm X86ThreadCpuFrag _ { regs := some (.excl ⟨parentRb⟩) } _, UORA.unit_left_id]
        rw [htf]; have htr_p : X86ThreadCpuRel ts (({ regs := some (.excl ⟨rb⟩) } : X86ThreadCpuFrag) • frame.threads tid) := by simpa [fragRegsAt, fragAtTid] using htr0
        refine ⟨?_, hpfs ▸ htr_p.2.1, hpgs ▸ htr_p.2.2.1, hpsas ▸ htr_p.2.2.2.1, hpsm ▸ htr_p.2.2.2.2.1, hpsp ▸ htr_p.2.2.2.2.2⟩
        change ExclOptRel _ ((some (.excl ⟨parentRb⟩) : Option (Excl (DiscreteVal X86Regs))) • (frame.threads tid).regs); rw [hfr_p_regs]; exact ⟨hprb, hpvec, hpkm⟩
      · have htne' : (fragRegsAt tid rb • frame).threads t ≠ {} := by
          simp only [X86MtMachineFrag.op_threads, fragRegsAt, fragAtTid, hp, hc, ↓reduceIte] at htne ⊢; rw [← X86ThreadCpuFrag.unit_eq, UORA.unit_left_id] at htne ⊢; exact htne
        obtain ⟨t0, ht0, htr⟩ := hrel.2.2.1 t htne'
        refine ⟨t0, by rw [GhostMtState.spawnChild_threads_of_some hl]; simp [hc', hp, ht0], ?_⟩
        simp only [X86MtMachineFrag.op_threads, fragRegsAt, fragAtTid, hp, hc, ↓reduceIte] at htr ⊢; rw [← X86ThreadCpuFrag.unit_eq, UORA.unit_left_id] at htr ⊢; exact htr
  · have hg'_ms_sh : g'.ms.shared = g.ms.shared := hg'_sh
    rw [hg'_sh]
    refine linuxMemRel_congr_shared (os1 := g.toLinuxOsState) (os2 := g'.toLinuxOsState) (by simpa [fragRegsAt, fragAtTid] using hshFr)
      (by simp [GhostMtState.toLinuxOsState, MtState.toLinuxOsState, AsmCore.Process.toLinuxOsState, SharedLinuxState.toLinuxOsState, hg'_ms_sh])
      (by simp [GhostMtState.toLinuxOsState, MtState.toLinuxOsState, AsmCore.Process.toLinuxOsState, SharedLinuxState.toLinuxOsState, hg'_ms_sh])
      (by simp [GhostMtState.toLinuxOsState, MtState.toLinuxOsState, AsmCore.Process.toLinuxOsState, SharedLinuxState.toLinuxOsState, hg'_ms_sh])
      (by simp [GhostMtState.toLinuxOsState, MtState.toLinuxOsState, AsmCore.Process.toLinuxOsState, SharedLinuxState.toLinuxOsState, hg'_ms_sh])
      (by simp [GhostMtState.toLinuxOsState, MtState.toLinuxOsState, AsmCore.Process.toLinuxOsState, SharedLinuxState.toLinuxOsState, hg'_ms_sh])
      (by simp [GhostMtState.toLinuxOsState, MtState.toLinuxOsState, AsmCore.Process.toLinuxOsState, SharedLinuxState.toLinuxOsState, hg'_ms_sh])
      (by simp [GhostMtState.toLinuxOsState, MtState.toLinuxOsState, AsmCore.Process.toLinuxOsState, SharedLinuxState.toLinuxOsState, hg'_ms_sh])
      (by simpa [fragRegsAt, fragAtTid] using hrel.2.2.2.2)

private theorem clone_svc_iff {ms ms' : MtState} {os : Tid} {ts : ThreadState}
    (hthreads : prog.threading = .multiThread) (hrb : x86RegsOfThread ts = rb) (hnr : rb.readReg64 .rax = __NR_clone)
    (hflags : (rb.readReg64 .rdi &&& CLONE_THREAD_REQUIRED) = CLONE_THREAD_REQUIRED)
    (hsupp : (rb.readReg64 .rdi &&& ~~~CLONE_SUPPORTED_MASK) = 0#64)
    (hnoPtid : (rb.readReg64 .rdi &&& CLONE_PARENT_SETTID) = 0#64)
    (hnoTls : (rb.readReg64 .rdi &&& CLONE_SETTLS) = 0#64)
    (hnoClrCtid : (rb.readReg64 .rdi &&& CLONE_CHILD_CLEARTID) = 0#64) :
    MtSvcStep prog ms os ts 2 ms' ↔
      ∃ (rcxP r11P : BitVec 64),
        (∃ err : BitVec 64, (err = -EAGAIN ∨ err = -ENOMEM) ∧ ms' = ms.setThread os (ts.syscallRet err (ts.rip + 2#64) rcxP r11P)) ∨
        (∃ (childOsTid : Tid),
          childOsTid ≠ 0 ∧ childOsTid ≠ mainTid ∧ childOsTid < X86.Process.PID_MAX_LIMIT ∧
          (∀ ts', ms.threads childOsTid = some ts' → ts'.status ≠ .Running) ∧
          ∃ (rcxC r11C : BitVec 64),
            let parentTs := ts.syscallRet (BitVec.ofNat 64 childOsTid) (ts.rip + 2#64) rcxP r11P
            let childRegs0 := if rb.readReg64 .rsi == 0#64 then ts.regs else ts.regs.set .rsp (rb.readReg64 .rsi)
            let childTs : ThreadState := { ts with
              regs := ((childRegs0.set .rax 0#64).set .rcx rcxC).set .r11 r11C,
              rip := ts.rip + 2#64, status := .Running, sigAltStack := {}, sigPending := 0#64, clearChildTid := none, futexWait := none }
            ms' = { shared := ms.shared, threads := fun t => if t == childOsTid then some childTs else if t == os then some parentTs else ms.threads t }) := by
  unfold MtSvcStep MtCloneStep cloneFlagsUnsupported cloneAllocAndPtid
  simp only [hthreads, (readReg64_of_x86Regs hrb .rax).trans hnr, beq_self_eq_true, ↓reduceIte,
    readReg64_of_x86Regs hrb .rdi, readReg64_of_x86Regs hrb .rsi, hflags, hsupp, hnoPtid, hnoTls, hnoClrCtid,
    bne_self_eq_false, Bool.or_self, Bool.false_and, Bool.false_eq_true]

private theorem wpOneStep_clone_core [AlwaysSyscallPreserved always] (isFirst : Bool)
    {R_child : X86MtIPropFor Extra}
    (hthreads : prog.threading = .multiThread) (hext : prog.externAt? rip = none) (hnr : rb.readReg64 .rax = __NR_clone)
    (hflags : (rb.readReg64 .rdi &&& CLONE_THREAD_REQUIRED) = CLONE_THREAD_REQUIRED)
    (hsupp : (rb.readReg64 .rdi &&& ~~~CLONE_SUPPORTED_MASK) = 0#64)
    (hnoPtid : (rb.readReg64 .rdi &&& CLONE_PARENT_SETTID) = 0#64)
    (hnoTls : (rb.readReg64 .rdi &&& CLONE_SETTLS) = 0#64)
    (hnoClrCtid : (rb.readReg64 .rdi &&& CLONE_CHILD_CLEARTID) = 0#64) :
    let tok : X86MtIPropFor Extra := if isFirst then singleThread (.own 1) else multiThreaded
    let childPred : Tid → Prop := fun c => if isFirst then 2 ≤ c else 3 ≤ c
    iprop(codeBytes (Extra := Extra) rip syscallBytes ∗ regsOwnAt tid rb ∗ tok ∗ R_child ∗
          (∀ (childTid : Tid) (rcxC r11C : BitVec 64), ⌜childPred childTid⌝ -∗
            (R_child ∗ multiThreaded ∗ regsOwnAt childTid (cloneChildRegs rb rcxC r11C)) -∗ childWp childTid ⊤ (rip + 2#64))) ⊢
      wpOneStepStop prog stop childWp tid E rip
        (fun tn => iprop(⌜tn = .running (rip + 2#64)⌝ ∗ (£ 1 : X86MtIPropFor Extra) ∗
          ((∃ (retTid : Tid) (rcxP r11P : BitVec 64), ⌜2 ≤ retTid ∧ retTid < X86.Process.PID_MAX_LIMIT⌝ ∗ multiThreaded ∗
              regsOwnAt tid (syscallRetRegs rb (BitVec.ofNat 64 retTid) rcxP r11P)) ∨
           (∃ (err rcxP r11P : BitVec 64), ⌜err = -EAGAIN ∨ err = -ENOMEM⌝ ∗ R_child ∗ tok ∗
              regsOwnAt tid (syscallRetRegs rb err rcxP r11P))))) always cpuPre := by
  intro tok childPred
  refine (entails_of_eq (Q := iprop(codeBytes rip syscallBytes ∗ regsOwnAt tid rb ∗
    (tok ∗ R_child ∗ ∀ (childTid : Tid) (rcxC r11C : BitVec 64), ⌜childPred childTid⌝ -∗
      (R_child ∗ multiThreaded ∗ regsOwnAt childTid (cloneChildRegs rb rcxC r11C)) -∗ childWp childTid ⊤ (rip + 2#64)))) (by ac_rfl)).trans
    (wpOneStep_svc_intro hext fun g tr os ts hwf halw hge hl hrun hrip hfw hrb hvec hkm _ => ?_)
  have hts : g.threads tid = some ts := GhostMtState.threads_eq_some_of_lthreads hl
  have hms_ts : g.ms.threads os = some ts := ((mtStateWf_coupled hwf).2.1 tid os ts hl hrun).2.2
  refine pure_have (A := iprop(ownSpawnAuth (mtIsMultiThreaded g) ∗ tok))
    (R := iprop(R_child ∗ (∀ (childTid : Tid) (rcxC r11C : BitVec 64), ⌜childPred childTid⌝ -∗
      (R_child ∗ multiThreaded ∗ regsOwnAt childTid (cloneChildRegs rb rcxC r11C)) -∗ childWp childTid ⊤ (rip + 2#64)) ∗
      ownMtStateAuth g ∗ regsOwnAt tid rb ∗ blockedRegsPool g (g.nextTid - 1)))
    (entails_of_eq (by ac_rfl)) (φ := mtIsMultiThreaded g = !isFirst)
    (by cases isFirst with | true => exact spawnAuth_eq_of_single | false => exact spawnAuth_eq_of_multi) fun hmt_eq => ?_
  have hsvc_iff := fun ms' => clone_svc_iff (ms := g.ms) (ms' := ms') (os := os) hthreads hrb hnr hflags hsupp hnoPtid hnoTls hnoClrCtid
  refine sep_pure_intro_l ⟨_, (hsvc_iff _).mpr ⟨0#64, 0#64, Or.inl ⟨-EAGAIN, Or.inl rfl, rfl⟩⟩⟩
    (Iris.BI.forall_intro fun ms' => Iris.BI.wand_intro (Iris.BI.sep_comm.mp.trans (sep_pure_elim_l fun hsvc => Iris.BI.wand_intro ?_)))
  have hsig_t := hwf.2.2.2.2.2.2.2.1.2 tid ts hts
  obtain ⟨rcxP, r11P, ⟨err, herr, rfl⟩ | ⟨childOsTid, hne0, hneMain, hltLim, hdead, rcxC, r11C, rfl⟩⟩ := (hsvc_iff ms').mp hsvc
  · let ts' := ts.syscallRet err (ts.rip + 2#64) rcxP r11P
    refine bupd_step (regsOwnAt_update g tid ts ts' rb (syscallRetRegs rb err rcxP r11P) hts (by rw [x86RegsOfThread_syscallRet, hrb]) hvec hkm rfl rfl rfl rfl rfl hsig_t)
      (R := iprop((£ 1 : X86MtIPropFor Extra) ∗ ownSpawnAuth (mtIsMultiThreaded g) ∗ tok ∗ R_child ∗
        (∀ (childTid : Tid) (rcxC r11C : BitVec 64), ⌜childPred childTid⌝ -∗ (R_child ∗ multiThreaded ∗ regsOwnAt childTid (cloneChildRegs rb rcxC r11C)) -∗ childWp childTid ⊤ (rip + 2#64)) ∗
        blockedRegsPool g (g.nextTid - 1))) (entails_of_eq (by ac_rfl)) ?_
    refine Iris.BI.Entails.trans ?_ Iris.BIUpdate.intro
    refine (entails_of_eq (Q := iprop((ownMtStateAuth (g.setThread tid ts') ∗ ownSpawnAuth (mtIsMultiThreaded g) ∗
      blockedRegsPool g (g.nextTid - 1) ∗ ((£ 1 : X86MtIPropFor Extra) ∗ R_child ∗ tok ∗ regsOwnAt tid (syscallRetRegs rb err rcxP r11P))) ∗
      (∀ (childTid : Tid) (rcxC r11C : BitVec 64), ⌜childPred childTid⌝ -∗ (R_child ∗ multiThreaded ∗ regsOwnAt childTid (cloneChildRegs rb rcxC r11C)) -∗ childWp childTid ⊤ (rip + 2#64)))) (by ac_rfl)).trans
      ((Iris.BI.sep_mono .rfl Iris.BI.Affine.affine).trans (Iris.BI.sep_emp.mp.trans ?_))
    refine finish_running_setThread (gBase := g) (ts' := ts') (rip := rip)
      (Post := fun tn => iprop(⌜tn = .running (rip + 2#64)⌝ ∗ (£ 1 : X86MtIPropFor Extra) ∗
        ((∃ (retTid : Tid) (rcxP r11P : BitVec 64), ⌜2 ≤ retTid ∧ retTid < X86.Process.PID_MAX_LIMIT⌝ ∗ multiThreaded ∗ regsOwnAt tid (syscallRetRegs rb (BitVec.ofNat 64 retTid) rcxP r11P)) ∨
         (∃ (err rcxP r11P : BitVec 64), ⌜err = -EAGAIN ∨ err = -ENOMEM⌝ ∗ R_child ∗ tok ∗ regsOwnAt tid (syscallRetRegs rb err rcxP r11P)))))
      hwf halw hge hge rfl rfl rfl hl hrun hfw hrun (by simp [ts', ThreadState.syscallRet, hrip]) hfw ⟨hvec, hkm⟩ hsig_t rfl ?_
    exact sep_pure_intro_l rfl (Iris.BI.sep_mono .rfl ((ex3_intro err rcxP r11P (sep_pure_intro_l herr .rfl)).trans Iris.BI.or_intro_r))
  · let parentTs := ts.syscallRet (BitVec.ofNat 64 childOsTid) (ts.rip + 2#64) rcxP r11P
    let childRegs0 := if rb.readReg64 .rsi == 0#64 then ts.regs else ts.regs.set .rsp (rb.readReg64 .rsi)
    let childTs : ThreadState := { ts with
      regs := ((childRegs0.set .rax 0#64).set .rcx rcxC).set .r11 r11C,
      rip := ts.rip + 2#64, status := .Running, sigAltStack := {}, sigPending := 0#64, clearChildTid := none, futexWait := none }
    let g1 : GhostMtState := g.spawnChild tid parentTs childOsTid childTs g.shared.mem
    have hg1_ms : g1.ms = { shared := g.ms.shared, threads := fun t => if t == childOsTid then some childTs else if t == os then some parentTs else g.ms.threads t } := by
      rw [GhostMtState.spawnChild_ms_of_some hl]; rfl
    have hge2 : mainTid + 1 ≤ g.nextTid := hwf.2.1
    have hpred : childPred g.nextTid := by cases isFirst with
      | true => change 2 ≤ g.nextTid; unfold Tid mainTid at *; omega
      | false => have hgt2 : g.nextTid > mainTid + 1 := by simpa [mtIsMultiThreaded] using hmt_eq
                 change 3 ≤ g.nextTid; unfold Tid mainTid at *; omega
    have hretPred : 2 ≤ childOsTid ∧ childOsTid < X86.Process.PID_MAX_LIMIT :=
      ⟨by unfold Tid mainTid at *; omega, hltLim⟩
    have hwf1 : MtStateWf cpuPre g1 := mtStateWf_spawnChild hwf hl hrun hne0 hneMain hltLim hdead
      hrun ⟨hvec, hkm⟩ hsig_t rfl ⟨hvec, hkm⟩ ⟨BitVec.zero_and, BitVec.zero_and⟩ hwf.2.2.2.2.2.2.1
    have hne_pc : tid ≠ g.nextTid := Nat.ne_of_lt (mtStateWf_tid_bounds hwf hts).2
    have halw1 : always g1.ms (tr ++ mtStepEffects prog g.ms os g1.ms) := by
      refine AlwaysSyscallPreserved.preserved halw
        (fun _ => ⟨hge, fun mts hmts hr => by
          rw [hg1_ms]
          by_cases hm : mainTid = os
          · subst hm; exact ⟨parentTs, by simp [hneMain.symm], hrun⟩
          · exact ⟨mts, by simp [hneMain.symm, hm, hmts], hr⟩⟩)
        (fun t t0 _ ht0 => by
          rw [hg1_ms] at ht0; simp only at ht0
          by_cases hc : t = childOsTid
          · subst t; simp at ht0; subst ht0; exact Or.inl rfl
          · by_cases hp : t = os
            · subst t; simp [hc] at ht0; subst ht0; exact Or.inr ⟨ts, hms_ts, rfl⟩
            · simp [hc, hp] at ht0; exact Or.inr ⟨t0, ht0, rfl⟩)
    have hcrb : x86RegsOfThread childTs = cloneChildRegs rb rcxC r11C := by
      by_cases h : (ts.regs.get .rsi == 0#64) = true <;>
        simp [cloneChildRegs, syscallRetRegs, x86RegsOfThread, X86Regs.readReg64, X86Regs.writeReg64, childTs, childRegs0, ← hrb, h]
    refine bupd_step (mtStateAuth_update_clone (parentTs := parentTs) (childTs := childTs) (childOsTid := childOsTid)
        hwf hl (by rw [x86RegsOfThread_syscallRet, hrb]) hvec hkm rfl rfl rfl rfl rfl hcrb hvec hkm rfl)
      (R := iprop((£ 1 : X86MtIPropFor Extra) ∗ ownSpawnAuth (mtIsMultiThreaded g) ∗ tok ∗ R_child ∗
        (∀ (childTid : Tid) (rcxC r11C : BitVec 64), ⌜childPred childTid⌝ -∗ (R_child ∗ multiThreaded ∗ regsOwnAt childTid (cloneChildRegs rb rcxC r11C)) -∗ childWp childTid ⊤ (rip + 2#64)) ∗
        blockedRegsPool g (g.nextTid - 1))) (entails_of_eq (by ac_rfl)) ?_
    have hspawn_upd : iprop(ownSpawnAuth (Extra := Extra) (mtIsMultiThreaded g) ∗ tok) ⊢
        |==> iprop(ownSpawnAuth true ∗ multiThreaded) := by
      cases isFirst with | true => rw [hmt_eq]; exact spawn_to_multi | false => rw [hmt_eq]; exact Iris.BIUpdate.intro
    refine bupd_step hspawn_upd
      (R := iprop(ownMtStateAuth g1 ∗ regsOwnAt tid (syscallRetRegs rb (BitVec.ofNat 64 childOsTid) rcxP r11P) ∗
        regsOwnAt g.nextTid (cloneChildRegs rb rcxC r11C) ∗ (£ 1 : X86MtIPropFor Extra) ∗ R_child ∗
        (∀ (childTid : Tid) (rcxC r11C : BitVec 64), ⌜childPred childTid⌝ -∗ (R_child ∗ multiThreaded ∗ regsOwnAt childTid (cloneChildRegs rb rcxC r11C)) -∗ childWp childTid ⊤ (rip + 2#64)) ∗
        blockedRegsPool g (g.nextTid - 1))) (entails_of_eq (by ac_rfl)) ?_
    refine Iris.BI.Entails.trans ?_ Iris.BIUpdate.intro
    have hg1_nt : g1.nextTid = g.nextTid + 1 := GhostMtState.spawnChild_nextTid_of_some hl
    have hg1_sh : g1.shared = g.shared := GhostMtState.spawnChild_shared_of_some hl
    have hmt1 : mtIsMultiThreaded g1 = true := by
      simp only [mtIsMultiThreaded, hg1_nt, decide_eq_true_eq]; unfold Tid mainTid at *; omega
    have hblk1 : blockedRegsPool (Extra := Extra) g (g.nextTid - 1) ⊢ blockedRegsPool g1 (g1.nextTid - 1) := by
      rw [show g1.nextTid - 1 = (g.nextTid - 1) + 1 by rw [hg1_nt]; unfold Tid mainTid at *; omega, blockedRegsPool_succ]
      have hpool : blockedRegsPool (Extra := Extra) g1 (g.nextTid - 1) = blockedRegsPool g (g.nextTid - 1) :=
        blockedRegsPool_congr fun t _ hle => by
          have hne_c : t ≠ g.nextLtid := by unfold GhostMtState.nextTid Tid mainTid at *; omega
          rw [blockedRegOfThread_eq, blockedRegOfThread_eq, GhostMtState.spawnChild_threads_of_some hl]
          by_cases hp : t = tid
          · subst t; simp [hne_c, hts, hfw, parentTs, ThreadState.syscallRet]
          · simp [hne_c, hp]
      rw [hpool, show blockedRegOfThread (Extra := Extra) g1 ((g.nextTid - 1) + 1) = iprop(emp) by
        rw [show (g.nextTid - 1) + 1 = g.nextLtid by unfold GhostMtState.nextTid Tid mainTid at *; omega, blockedRegOfThread_eq,
          GhostMtState.spawnChild_threads_of_some hl]; simp [childTs]]
      exact Iris.BI.sep_emp.mpr
    have hwk1 : (iprop(emp) : X86MtIPropFor Extra) ⊢ wokenRegsPool g g1 tid (g.nextTid - 1) :=
      wokenRegsPool_same_other fun t _ hle hne => by
        rw [GhostMtState.spawnChild_threads_of_some hl]; simp [show t ≠ g.nextLtid by unfold GhostMtState.nextTid Tid mainTid at *; omega, hne]
    have htn_p : threadNext g1 tid = .running (rip + 2#64) := by
      have hne_pc' : tid ≠ g.nextLtid := hne_pc
      rw [threadNext_eq, hg1_sh, GhostMtState.spawnChild_threads_of_some hl]
      simp [hne_pc', hge, parentTs, ThreadState.syscallRet, hrip, hrun, hfw, execStatus_beq_running]
    have htc_c : threadCont childWp g1 g.nextTid ⊤ = childWp g.nextTid ⊤ (rip + 2#64) := by
      rw [threadCont_eq, threadNext_eq, hg1_sh, GhostMtState.spawnChild_threads_of_some hl]
      simp [GhostMtState.nextTid, hge, childTs, hrip, execStatus_beq_running, threadContOf_running]
    have hgt : g1.nextTid > g.nextTid := hg1_nt ▸ Nat.lt_succ_self _
    have hsi1 := mtStateInterpStop_intro (Extra := Extra) (prog := prog) (stop := stop) (always := always) (cpuPre := cpuPre)
      (tr := tr ++ mtStepEffects prog g.ms os g1.ms) hwf1 halw1 (Or.inl ((mtStateWf_procStatus_running_iff hwf1).mpr (by rw [hg1_sh]; exact hge)))
    rw [hg1_sh, hge, hmt1] at hsi1; simp only [Option.isNone_none, ↓reduceIte] at hsi1
    have hchild : iprop((∀ (childTid : Tid) (rcxC r11C : BitVec 64), ⌜childPred childTid⌝ -∗
        (R_child ∗ multiThreaded ∗ regsOwnAt childTid (cloneChildRegs rb rcxC r11C)) -∗ childWp childTid ⊤ (rip + 2#64)) ∗
        R_child ∗ multiThreaded ∗ regsOwnAt g.nextTid (cloneChildRegs rb rcxC r11C)) ⊢ childWp g.nextTid ⊤ (rip + 2#64) :=
      (Iris.BI.sep_mono (((Iris.BI.forall_elim g.nextTid).trans ((Iris.BI.forall_elim rcxC).trans (Iris.BI.forall_elim r11C))).trans
        (Iris.BI.sep_emp.mpr.trans ((Iris.BI.sep_mono .rfl (Iris.BI.pure_intro hpred)).trans (Iris.BI.wand_elim .rfl)))) .rfl).trans (Iris.BI.wand_elim .rfl)
    refine ((entails_of_eq (Q := iprop(multiThreaded ∗ (ownMtStateAuth g1 ∗ ownSpawnAuth true ∗ blockedRegsPool g (g.nextTid - 1) ∗
      (£ 1 : X86MtIPropFor Extra) ∗ regsOwnAt tid (syscallRetRegs rb (BitVec.ofNat 64 childOsTid) rcxP r11P) ∗
      R_child ∗ regsOwnAt g.nextTid (cloneChildRegs rb rcxC r11C) ∗
      ∀ (childTid : Tid) (rcxC r11C : BitVec 64), ⌜childPred childTid⌝ -∗ (R_child ∗ multiThreaded ∗ regsOwnAt childTid (cloneChildRegs rb rcxC r11C)) -∗ childWp childTid ⊤ (rip + 2#64))))
      (by ac_rfl)).trans (Iris.BI.sep_mono Iris.BI.persistent_sep_dup.mp .rfl)).trans
      ((entails_of_eq (Q := iprop((ownMtStateAuth g1 ∗ ownSpawnAuth true ∗ blockedRegsPool g (g.nextTid - 1)) ∗
        ((£ 1 : X86MtIPropFor Extra) ∗ multiThreaded ∗ regsOwnAt tid (syscallRetRegs rb (BitVec.ofNat 64 childOsTid) rcxP r11P)) ∗
        ((∀ (childTid : Tid) (rcxC r11C : BitVec 64), ⌜childPred childTid⌝ -∗ (R_child ∗ multiThreaded ∗ regsOwnAt childTid (cloneChildRegs rb rcxC r11C)) -∗ childWp childTid ⊤ (rip + 2#64)) ∗
          R_child ∗ multiThreaded ∗ regsOwnAt g.nextTid (cloneChildRegs rb rcxC r11C)))) (by ac_rfl)).trans ?_)
    have hbody : iprop((ownMtStateAuth (Extra := Extra) g1 ∗ ownSpawnAuth true ∗ blockedRegsPool g (g.nextTid - 1)) ∗
        ((£ 1 : X86MtIPropFor Extra) ∗ multiThreaded ∗ regsOwnAt tid (syscallRetRegs rb (BitVec.ofNat 64 childOsTid) rcxP r11P)) ∗
        ((∀ (childTid : Tid) (rcxC r11C : BitVec 64), ⌜childPred childTid⌝ -∗ (R_child ∗ multiThreaded ∗ regsOwnAt childTid (cloneChildRegs rb rcxC r11C)) -∗ childWp childTid ⊤ (rip + 2#64)) ∗
          R_child ∗ multiThreaded ∗ regsOwnAt g.nextTid (cloneChildRegs rb rcxC r11C))) ⊢
        iprop(MtStateInterpStop prog stop g1 (tr ++ mtStepEffects prog g.ms os g1.ms) always cpuPre ∗
          (⌜threadNext g1 tid = .running (rip + 2#64)⌝ ∗ (£ 1 : X86MtIPropFor Extra) ∗
            ((∃ (retTid : Tid) (rcxP r11P : BitVec 64), ⌜2 ≤ retTid ∧ retTid < X86.Process.PID_MAX_LIMIT⌝ ∗ multiThreaded ∗
                regsOwnAt tid (syscallRetRegs rb (BitVec.ofNat 64 retTid) rcxP r11P)) ∨
             (∃ (err rcxP r11P : BitVec 64), ⌜err = -EAGAIN ∨ err = -ENOMEM⌝ ∗ R_child ∗ tok ∗
                regsOwnAt tid (syscallRetRegs rb err rcxP r11P)))) ∗
          wokenRegsPool g g1 tid (g.nextTid - 1) ∗
          (if g1.nextTid > g.nextTid then threadCont childWp g1 g.nextTid ⊤ else emp)) := by
      rw [htn_p, ite_eq_left_iff.mpr (fun hc => absurd hgt hc), htc_c]
      exact Iris.BI.sep_mono ((Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl hblk1)).trans hsi1)
        (Iris.BI.sep_mono (sep_pure_intro_l rfl (Iris.BI.sep_mono .rfl ((ex3_intro childOsTid rcxP r11P (sep_pure_intro_l hretPred .rfl)).trans Iris.BI.or_intro_l)))
          (Iris.BI.emp_sep.mpr.trans (Iris.BI.sep_mono hwk1 hchild)))
    have hbody' : iprop((ownMtStateAuth (Extra := Extra) g1 ∗ ownSpawnAuth true ∗ blockedRegsPool g (g.nextTid - 1)) ∗
        ((£ 1 : X86MtIPropFor Extra) ∗ multiThreaded ∗ regsOwnAt tid (syscallRetRegs rb (BitVec.ofNat 64 childOsTid) rcxP r11P)) ∗
        ((∀ (childTid : Tid) (rcxC r11C : BitVec 64), ⌜childPred childTid⌝ -∗ (R_child ∗ multiThreaded ∗ regsOwnAt childTid (cloneChildRegs rb rcxC r11C)) -∗ childWp childTid ⊤ (rip + 2#64)) ∗
          R_child ∗ multiThreaded ∗ regsOwnAt g.nextTid (cloneChildRegs rb rcxC r11C))) ⊢
        iprop(MtStateInterpStop prog stop g1 (tr ++ mtStepEffects prog g.ms os { shared := g.ms.shared, threads := fun t => if t == childOsTid then some childTs else if t == os then some parentTs else g.ms.threads t }) always cpuPre ∗
          (⌜threadNext g1 tid = .running (rip + 2#64)⌝ ∗ (£ 1 : X86MtIPropFor Extra) ∗
            ((∃ (retTid : Tid) (rcxP r11P : BitVec 64), ⌜2 ≤ retTid ∧ retTid < X86.Process.PID_MAX_LIMIT⌝ ∗ multiThreaded ∗
                regsOwnAt tid (syscallRetRegs rb (BitVec.ofNat 64 retTid) rcxP r11P)) ∨
             (∃ (err rcxP r11P : BitVec 64), ⌜err = -EAGAIN ∨ err = -ENOMEM⌝ ∗ R_child ∗ tok ∗
                regsOwnAt tid (syscallRetRegs rb err rcxP r11P)))) ∗
          wokenRegsPool g g1 tid (g.nextTid - 1) ∗
          (if g1.nextTid > g.nextTid then threadCont childWp g1 g.nextTid ⊤ else emp)) := by
      rw [← hg1_ms]; exact hbody
    have hp_g1 : g1.ms = { shared := g.ms.shared, threads := fun t => if t == childOsTid then some childTs else if t == os then some parentTs else g.ms.threads t } ∧ GhostStepCompat g g1 tid :=
      ⟨hg1_ms, ghostStepCompat_spawnChild hl⟩
    refine (hbody'.trans (sep_pure_intro_l hp_g1 .rfl)).trans ?_
    exact Iris.BI.exists_intro (Ψ := fun g' =>
      iprop(⌜g'.ms = { shared := g.ms.shared, threads := fun t => if t == childOsTid then some childTs else if t == os then some parentTs else g.ms.threads t } ∧ GhostStepCompat g g' tid⌝ ∗
        MtStateInterpStop prog stop g' (tr ++ mtStepEffects prog g.ms os { shared := g.ms.shared, threads := fun t => if t == childOsTid then some childTs else if t == os then some parentTs else g.ms.threads t }) always cpuPre ∗
        (⌜threadNext g' tid = .running (rip + 2#64)⌝ ∗ (£ 1 : X86MtIPropFor Extra) ∗
          ((∃ (retTid : Tid) (rcxP r11P : BitVec 64), ⌜2 ≤ retTid ∧ retTid < X86.Process.PID_MAX_LIMIT⌝ ∗ multiThreaded ∗
              regsOwnAt tid (syscallRetRegs rb (BitVec.ofNat 64 retTid) rcxP r11P)) ∨
           (∃ (err rcxP r11P : BitVec 64), ⌜err = -EAGAIN ∨ err = -ENOMEM⌝ ∗ R_child ∗ tok ∗
              regsOwnAt tid (syscallRetRegs rb err rcxP r11P)))) ∗
        wokenRegsPool g g' tid (g.nextTid - 1) ∗
        (if g'.nextTid > g.nextTid then threadCont childWp g' g.nextTid ⊤ else emp))) g1

private theorem wpOneStep_clone_core_noChild [AlwaysSyscallPreserved always] (isFirst : Bool)
    (hthreads : prog.threading = .multiThread) (hext : prog.externAt? rip = none) (hnr : rb.readReg64 .rax = __NR_clone)
    (hflags : (rb.readReg64 .rdi &&& CLONE_THREAD_REQUIRED) = CLONE_THREAD_REQUIRED)
    (hsupp : (rb.readReg64 .rdi &&& ~~~CLONE_SUPPORTED_MASK) = 0#64)
    (hnoPtid : (rb.readReg64 .rdi &&& CLONE_PARENT_SETTID) = 0#64)
    (hnoTls : (rb.readReg64 .rdi &&& CLONE_SETTLS) = 0#64)
    (hnoClrCtid : (rb.readReg64 .rdi &&& CLONE_CHILD_CLEARTID) = 0#64) :
    let tok : X86MtIPropFor Extra := if isFirst then singleThread (.own 1) else multiThreaded
    let childPred : Tid → Prop := fun c => if isFirst then 2 ≤ c else 3 ≤ c
    iprop(codeBytes (Extra := Extra) rip syscallBytes ∗ regsOwnAt tid rb ∗ tok ∗
          (∀ (childTid : Tid) (rcxC r11C : BitVec 64), ⌜childPred childTid⌝ -∗
            (multiThreaded ∗ regsOwnAt childTid (cloneChildRegs rb rcxC r11C)) -∗ childWp childTid ⊤ (rip + 2#64))) ⊢
      wpOneStepStop prog stop childWp tid E rip
        (fun tn => iprop(⌜tn = .running (rip + 2#64)⌝ ∗ (£ 1 : X86MtIPropFor Extra) ∗
          ((∃ (retTid : Tid) (rcxP r11P : BitVec 64), ⌜2 ≤ retTid ∧ retTid < X86.Process.PID_MAX_LIMIT⌝ ∗ multiThreaded ∗
              regsOwnAt tid (syscallRetRegs rb (BitVec.ofNat 64 retTid) rcxP r11P)) ∨
           (∃ (err rcxP r11P : BitVec 64), ⌜err = -EAGAIN ∨ err = -ENOMEM⌝ ∗ tok ∗
              regsOwnAt tid (syscallRetRegs rb err rcxP r11P))))) always cpuPre := by
  intro tok childPred
  have hpre : iprop(codeBytes (Extra := Extra) rip syscallBytes ∗ regsOwnAt tid rb ∗ tok ∗
        (∀ (childTid : Tid) (rcxC r11C : BitVec 64), ⌜childPred childTid⌝ -∗
          (multiThreaded ∗ regsOwnAt childTid (cloneChildRegs rb rcxC r11C)) -∗ childWp childTid ⊤ (rip + 2#64))) ⊢
      iprop(codeBytes rip syscallBytes ∗ regsOwnAt tid rb ∗ tok ∗ emp ∗
        (∀ (childTid : Tid) (rcxC r11C : BitVec 64), ⌜childPred childTid⌝ -∗
          (emp ∗ multiThreaded ∗ regsOwnAt childTid (cloneChildRegs rb rcxC r11C)) -∗ childWp childTid ⊤ (rip + 2#64))) := by
    refine (Iris.BI.sep_emp.mpr.trans (entails_of_eq (Q := iprop(codeBytes rip syscallBytes ∗ regsOwnAt tid rb ∗ tok ∗ emp ∗
      (∀ (childTid : Tid) (rcxC r11C : BitVec 64), ⌜childPred childTid⌝ -∗
        (multiThreaded ∗ regsOwnAt childTid (cloneChildRegs rb rcxC r11C)) -∗ childWp childTid ⊤ (rip + 2#64)))) (by ac_rfl))).trans ?_
    refine Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl ?_)))
    refine Iris.BI.forall_intro fun c => Iris.BI.forall_intro fun rcxC => Iris.BI.forall_intro fun r11C =>
      ((Iris.BI.forall_elim c).trans ((Iris.BI.forall_elim rcxC).trans (Iris.BI.forall_elim r11C))).trans
        (Iris.BI.wand_mono .rfl (Iris.BI.wand_mono Iris.BI.emp_sep.mp .rfl))
  exact hpre.trans ((wpOneStep_clone_core (R_child := iprop(emp)) isFirst hthreads hext hnr hflags hsupp hnoPtid hnoTls hnoClrCtid).trans
    (wpOneStepStop_mono (fun _ _ _ => .rfl) fun _ => Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.or_mono .rfl
      (Iris.BI.exists_elim fun err => Iris.BI.exists_elim fun rcxP => Iris.BI.exists_elim fun r11P =>
        ex3_intro err rcxP r11P (Iris.BI.sep_mono .rfl Iris.BI.emp_sep.mp))))))

/-- Atomic `wpOneStepStop` rule for the first `SYS_clone` (`__NR_clone = 56`).
    The child executes under a fresh logical TID (`2 ≤ childTid`), while the parent receives an
    existential OS TID `retTid` (`2 ≤ retTid < PID_MAX_LIMIT`) in `RAX`. -/
theorem wpOneStep_clone_first [AlwaysSyscallPreserved always]
    (hthreads : prog.threading = .multiThread) (hext : prog.externAt? rip = none) (hnr : rb.readReg64 .rax = __NR_clone)
    (hflags : (rb.readReg64 .rdi &&& CLONE_THREAD_REQUIRED) = CLONE_THREAD_REQUIRED)
    (hsupp : (rb.readReg64 .rdi &&& ~~~CLONE_SUPPORTED_MASK) = 0#64)
    (hnoPtid : (rb.readReg64 .rdi &&& CLONE_PARENT_SETTID) = 0#64)
    (hnoTls : (rb.readReg64 .rdi &&& CLONE_SETTLS) = 0#64)
    (hnoClrCtid : (rb.readReg64 .rdi &&& CLONE_CHILD_CLEARTID) = 0#64) :
    iprop(codeBytes (Extra := Extra) rip syscallBytes ∗ regsOwnAt tid rb ∗ singleThread (.own 1) ∗
          (∀ (childTid : Tid) (rcxC r11C : BitVec 64), ⌜2 ≤ childTid⌝ -∗
            (multiThreaded ∗ regsOwnAt childTid (cloneChildRegs rb rcxC r11C)) -∗ childWp childTid ⊤ (rip + 2#64))) ⊢
      wpOneStepStop prog stop childWp tid E rip
        (fun tn => iprop(⌜tn = .running (rip + 2#64)⌝ ∗ (£ 1 : X86MtIPropFor Extra) ∗
          ((∃ (retTid : Tid) (rcxP r11P : BitVec 64), ⌜2 ≤ retTid ∧ retTid < X86.Process.PID_MAX_LIMIT⌝ ∗
              multiThreaded ∗ regsOwnAt tid (syscallRetRegs rb (BitVec.ofNat 64 retTid) rcxP r11P)) ∨
           (∃ (err rcxP r11P : BitVec 64), ⌜err = -EAGAIN ∨ err = -ENOMEM⌝ ∗ singleThread (.own 1) ∗ regsOwnAt tid (syscallRetRegs rb err rcxP r11P))))) always cpuPre :=
  wpOneStep_clone_core_noChild true hthreads hext hnr hflags hsupp hnoPtid hnoTls hnoClrCtid

/-- Atomic `wpOneStepStop` rule for subsequent `SYS_clone` (`__NR_clone = 56`, `3 ≤ childTid`).
    Parent receives an existential OS TID `retTid` (`2 ≤ retTid < PID_MAX_LIMIT`) in `RAX`. -/
theorem wpOneStep_clone_next [AlwaysSyscallPreserved always]
    (hthreads : prog.threading = .multiThread) (hext : prog.externAt? rip = none) (hnr : rb.readReg64 .rax = __NR_clone)
    (hflags : (rb.readReg64 .rdi &&& CLONE_THREAD_REQUIRED) = CLONE_THREAD_REQUIRED)
    (hsupp : (rb.readReg64 .rdi &&& ~~~CLONE_SUPPORTED_MASK) = 0#64)
    (hnoPtid : (rb.readReg64 .rdi &&& CLONE_PARENT_SETTID) = 0#64)
    (hnoTls : (rb.readReg64 .rdi &&& CLONE_SETTLS) = 0#64)
    (hnoClrCtid : (rb.readReg64 .rdi &&& CLONE_CHILD_CLEARTID) = 0#64) :
    iprop(codeBytes (Extra := Extra) rip syscallBytes ∗ regsOwnAt tid rb ∗ multiThreaded ∗
          (∀ (childTid : Tid) (rcxC r11C : BitVec 64), ⌜3 ≤ childTid⌝ -∗
            (multiThreaded ∗ regsOwnAt childTid (cloneChildRegs rb rcxC r11C)) -∗ childWp childTid ⊤ (rip + 2#64))) ⊢
      wpOneStepStop prog stop childWp tid E rip
        (fun tn => iprop(⌜tn = .running (rip + 2#64)⌝ ∗ (£ 1 : X86MtIPropFor Extra) ∗
          ((∃ (retTid : Tid) (rcxP r11P : BitVec 64), ⌜2 ≤ retTid ∧ retTid < X86.Process.PID_MAX_LIMIT⌝ ∗
              multiThreaded ∗ regsOwnAt tid (syscallRetRegs rb (BitVec.ofNat 64 retTid) rcxP r11P)) ∨
           (∃ (err rcxP r11P : BitVec 64), ⌜err = -EAGAIN ∨ err = -ENOMEM⌝ ∗ multiThreaded ∗ regsOwnAt tid (syscallRetRegs rb err rcxP r11P))))) always cpuPre :=
  wpOneStep_clone_core_noChild false hthreads hext hnr hflags hsupp hnoPtid hnoTls hnoClrCtid

/-- Unified atomic `wpOneStepStop` rule for `SYS_clone` accepting `singleThread (.own 1) ∨ multiThreaded`. -/
theorem wpOneStep_clone [AlwaysSyscallPreserved always]
    (hthreads : prog.threading = .multiThread) (hext : prog.externAt? rip = none) (hnr : rb.readReg64 .rax = __NR_clone)
    (hflags : (rb.readReg64 .rdi &&& CLONE_THREAD_REQUIRED) = CLONE_THREAD_REQUIRED)
    (hsupp : (rb.readReg64 .rdi &&& ~~~CLONE_SUPPORTED_MASK) = 0#64)
    (hnoPtid : (rb.readReg64 .rdi &&& CLONE_PARENT_SETTID) = 0#64)
    (hnoTls : (rb.readReg64 .rdi &&& CLONE_SETTLS) = 0#64)
    (hnoClrCtid : (rb.readReg64 .rdi &&& CLONE_CHILD_CLEARTID) = 0#64) :
    iprop(codeBytes (Extra := Extra) rip syscallBytes ∗ regsOwnAt tid rb ∗ (singleThread (.own 1) ∨ multiThreaded) ∗
          (∀ (childTid : Tid) (rcxC r11C : BitVec 64), ⌜2 ≤ childTid⌝ -∗
            (multiThreaded ∗ regsOwnAt childTid (cloneChildRegs rb rcxC r11C)) -∗ childWp childTid ⊤ (rip + 2#64))) ⊢
      wpOneStepStop prog stop childWp tid E rip
        (fun tn => iprop(⌜tn = .running (rip + 2#64)⌝ ∗ (£ 1 : X86MtIPropFor Extra) ∗
          ((∃ (retTid : Tid) (rcxP r11P : BitVec 64), ⌜2 ≤ retTid ∧ retTid < X86.Process.PID_MAX_LIMIT⌝ ∗
              multiThreaded ∗ regsOwnAt tid (syscallRetRegs rb (BitVec.ofNat 64 retTid) rcxP r11P)) ∨
           (∃ (err rcxP r11P : BitVec 64), ⌜err = -EAGAIN ∨ err = -ENOMEM⌝ ∗
              (singleThread (.own 1) ∨ multiThreaded) ∗ regsOwnAt tid (syscallRetRegs rb err rcxP r11P))))) always cpuPre := by
  refine (entails_of_eq (Q := iprop((codeBytes (Extra := Extra) rip syscallBytes ∗ regsOwnAt tid rb ∗
    ∀ (childTid : Tid) (rcxC r11C : BitVec 64), ⌜2 ≤ childTid⌝ -∗
      (multiThreaded ∗ regsOwnAt childTid (cloneChildRegs rb rcxC r11C)) -∗ childWp childTid ⊤ (rip + 2#64)) ∗
    (singleThread (.own 1) ∨ multiThreaded))) (by ac_rfl)).trans (sep_or_distrib_r.trans (Iris.BI.or_elim ?_ ?_))
  · refine (entails_of_eq (Q := iprop(codeBytes (Extra := Extra) rip syscallBytes ∗ regsOwnAt tid rb ∗ singleThread (.own 1) ∗
      ∀ (childTid : Tid) (rcxC r11C : BitVec 64), ⌜2 ≤ childTid⌝ -∗
        (multiThreaded ∗ regsOwnAt childTid (cloneChildRegs rb rcxC r11C)) -∗ childWp childTid ⊤ (rip + 2#64))) (by ac_rfl)).trans
      ((wpOneStep_clone_first hthreads hext hnr hflags hsupp hnoPtid hnoTls hnoClrCtid).trans
        (wpOneStepStop_mono (fun _ _ _ => .rfl) fun _ => Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.or_mono .rfl
          (Iris.BI.exists_elim fun err => Iris.BI.exists_elim fun rcxP => Iris.BI.exists_elim fun r11P =>
            ex3_intro err rcxP r11P (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono Iris.BI.or_intro_l .rfl)))))))
  · refine ((entails_of_eq (Q := iprop(codeBytes (Extra := Extra) rip syscallBytes ∗ regsOwnAt tid rb ∗ multiThreaded ∗
      ∀ (childTid : Tid) (rcxC r11C : BitVec 64), ⌜2 ≤ childTid⌝ -∗
        (multiThreaded ∗ regsOwnAt childTid (cloneChildRegs rb rcxC r11C)) -∗ childWp childTid ⊤ (rip + 2#64))) (by ac_rfl)).trans
      (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.forall_intro fun c => Iris.BI.forall_intro fun rcxC =>
        Iris.BI.forall_intro fun r11C => ((Iris.BI.forall_elim c).trans ((Iris.BI.forall_elim rcxC).trans (Iris.BI.forall_elim r11C))).trans
          (Iris.BI.wand_mono (Iris.BI.pure_mono fun (h : 3 ≤ c) => Nat.le_trans (by decide : 2 ≤ 3) h) .rfl)))))).trans
      ((wpOneStep_clone_next hthreads hext hnr hflags hsupp hnoPtid hnoTls hnoClrCtid).trans
        (wpOneStepStop_mono (fun _ _ _ => .rfl) fun _ => Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.or_mono .rfl
          (Iris.BI.exists_elim fun err => Iris.BI.exists_elim fun rcxP => Iris.BI.exists_elim fun r11P =>
            ex3_intro err rcxP r11P (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono Iris.BI.or_intro_r .rfl)))))))

/-- CPS `wpStop` rule for the first `SYS_clone` (`__NR_clone = 56`). -/
theorem wpStop_clone_first [AlwaysSyscallPreserved always]
    (hthreads : prog.threading = .multiThread) (hext : prog.externAt? rip = none) (hnr : rb.readReg64 .rax = __NR_clone)
    (hflags : (rb.readReg64 .rdi &&& CLONE_THREAD_REQUIRED) = CLONE_THREAD_REQUIRED)
    (hsupp : (rb.readReg64 .rdi &&& ~~~CLONE_SUPPORTED_MASK) = 0#64)
    (hnoPtid : (rb.readReg64 .rdi &&& CLONE_PARENT_SETTID) = 0#64)
    (hnoTls : (rb.readReg64 .rdi &&& CLONE_SETTLS) = 0#64)
    (hnoClrCtid : (rb.readReg64 .rdi &&& CLONE_CHILD_CLEARTID) = 0#64) :
    iprop(codeBytes (Extra := Extra) rip syscallBytes ∗ regsOwnAt tid rb ∗ singleThread (.own 1) ∗
          (∀ (childTid : Tid) (rcxC r11C : BitVec 64), ⌜2 ≤ childTid⌝ -∗
            (multiThreaded ∗ regsOwnAt childTid (cloneChildRegs rb rcxC r11C)) -∗ wpStop prog stop childTid ⊤ (rip + 2#64) always cpuPre) ∗
          (((£ 1 : X86MtIPropFor Extra) ∗
            ((∃ (retTid : Tid) (rcxP r11P : BitVec 64), ⌜2 ≤ retTid ∧ retTid < X86.Process.PID_MAX_LIMIT⌝ ∗
                multiThreaded ∗ regsOwnAt tid (syscallRetRegs rb (BitVec.ofNat 64 retTid) rcxP r11P)) ∨
             (∃ (err rcxP r11P : BitVec 64), ⌜err = -EAGAIN ∨ err = -ENOMEM⌝ ∗ singleThread (.own 1) ∗ regsOwnAt tid (syscallRetRegs rb err rcxP r11P)))) -∗
           wpStop prog stop tid E (rip + 2#64) always cpuPre)) ⊢ wpStop prog stop tid E rip always cpuPre := by
  refine (entails_of_eq (Q := iprop((codeBytes (Extra := Extra) rip syscallBytes ∗ regsOwnAt tid rb ∗ singleThread (.own 1) ∗
    ∀ (childTid : Tid) (rcxC r11C : BitVec 64), ⌜2 ≤ childTid⌝ -∗
      (multiThreaded ∗ regsOwnAt childTid (cloneChildRegs rb rcxC r11C)) -∗ wpStopCarrier prog stop always cpuPre childTid ⊤ (rip + 2#64)) ∗
    (((£ 1 : X86MtIPropFor Extra) ∗ ((∃ (retTid : Tid) (rcxP r11P : BitVec 64), ⌜2 ≤ retTid ∧ retTid < X86.Process.PID_MAX_LIMIT⌝ ∗ multiThreaded ∗ regsOwnAt tid (syscallRetRegs rb (BitVec.ofNat 64 retTid) rcxP r11P)) ∨
      (∃ (err rcxP r11P : BitVec 64), ⌜err = -EAGAIN ∨ err = -ENOMEM⌝ ∗ singleThread (.own 1) ∗ regsOwnAt tid (syscallRetRegs rb err rcxP r11P)))) -∗
     wpStop prog stop tid E (rip + 2#64) always cpuPre)))
    (by simp only [wpStop_eq_carrier]; ac_rfl)).trans ?_
  exact wpStop_bind_running (wpOneStep_clone_first hthreads hext hnr hflags hsupp hnoPtid hnoTls hnoClrCtid) (Iris.BI.sep_comm.mp.trans (Iris.BI.wand_elim .rfl))

/-- CPS `wpStop` rule for subsequent `SYS_clone` (`__NR_clone = 56`, `3 ≤ childTid`). -/
theorem wpStop_clone_next [AlwaysSyscallPreserved always]
    (hthreads : prog.threading = .multiThread) (hext : prog.externAt? rip = none) (hnr : rb.readReg64 .rax = __NR_clone)
    (hflags : (rb.readReg64 .rdi &&& CLONE_THREAD_REQUIRED) = CLONE_THREAD_REQUIRED)
    (hsupp : (rb.readReg64 .rdi &&& ~~~CLONE_SUPPORTED_MASK) = 0#64)
    (hnoPtid : (rb.readReg64 .rdi &&& CLONE_PARENT_SETTID) = 0#64)
    (hnoTls : (rb.readReg64 .rdi &&& CLONE_SETTLS) = 0#64)
    (hnoClrCtid : (rb.readReg64 .rdi &&& CLONE_CHILD_CLEARTID) = 0#64) :
    iprop(codeBytes (Extra := Extra) rip syscallBytes ∗ regsOwnAt tid rb ∗ multiThreaded ∗
          (∀ (childTid : Tid) (rcxC r11C : BitVec 64), ⌜3 ≤ childTid⌝ -∗
            (multiThreaded ∗ regsOwnAt childTid (cloneChildRegs rb rcxC r11C)) -∗ wpStop prog stop childTid ⊤ (rip + 2#64) always cpuPre) ∗
          (((£ 1 : X86MtIPropFor Extra) ∗
            ((∃ (retTid : Tid) (rcxP r11P : BitVec 64), ⌜2 ≤ retTid ∧ retTid < X86.Process.PID_MAX_LIMIT⌝ ∗
                multiThreaded ∗ regsOwnAt tid (syscallRetRegs rb (BitVec.ofNat 64 retTid) rcxP r11P)) ∨
             (∃ (err rcxP r11P : BitVec 64), ⌜err = -EAGAIN ∨ err = -ENOMEM⌝ ∗ multiThreaded ∗ regsOwnAt tid (syscallRetRegs rb err rcxP r11P)))) -∗
           wpStop prog stop tid E (rip + 2#64) always cpuPre)) ⊢ wpStop prog stop tid E rip always cpuPre := by
  refine (entails_of_eq (Q := iprop((codeBytes (Extra := Extra) rip syscallBytes ∗ regsOwnAt tid rb ∗ multiThreaded ∗
    ∀ (childTid : Tid) (rcxC r11C : BitVec 64), ⌜3 ≤ childTid⌝ -∗
      (multiThreaded ∗ regsOwnAt childTid (cloneChildRegs rb rcxC r11C)) -∗ wpStopCarrier prog stop always cpuPre childTid ⊤ (rip + 2#64)) ∗
    (((£ 1 : X86MtIPropFor Extra) ∗ ((∃ (retTid : Tid) (rcxP r11P : BitVec 64), ⌜2 ≤ retTid ∧ retTid < X86.Process.PID_MAX_LIMIT⌝ ∗ multiThreaded ∗ regsOwnAt tid (syscallRetRegs rb (BitVec.ofNat 64 retTid) rcxP r11P)) ∨
      (∃ (err rcxP r11P : BitVec 64), ⌜err = -EAGAIN ∨ err = -ENOMEM⌝ ∗ multiThreaded ∗ regsOwnAt tid (syscallRetRegs rb err rcxP r11P)))) -∗
     wpStop prog stop tid E (rip + 2#64) always cpuPre)))
    (by simp only [wpStop_eq_carrier]; ac_rfl)).trans ?_
  exact wpStop_bind_running (wpOneStep_clone_next hthreads hext hnr hflags hsupp hnoPtid hnoTls hnoClrCtid) (Iris.BI.sep_comm.mp.trans (Iris.BI.wand_elim .rfl))

/-- CPS `wpStop` rule for arbitrary-count `SYS_clone` accepting `singleThread (.own 1) ∨ multiThreaded`. -/
theorem wpStop_clone_any [AlwaysSyscallPreserved always]
    (hthreads : prog.threading = .multiThread) (hext : prog.externAt? rip = none) (hnr : rb.readReg64 .rax = __NR_clone)
    (hflags : (rb.readReg64 .rdi &&& CLONE_THREAD_REQUIRED) = CLONE_THREAD_REQUIRED)
    (hsupp : (rb.readReg64 .rdi &&& ~~~CLONE_SUPPORTED_MASK) = 0#64)
    (hnoPtid : (rb.readReg64 .rdi &&& CLONE_PARENT_SETTID) = 0#64)
    (hnoTls : (rb.readReg64 .rdi &&& CLONE_SETTLS) = 0#64)
    (hnoClrCtid : (rb.readReg64 .rdi &&& CLONE_CHILD_CLEARTID) = 0#64) :
    iprop(codeBytes (Extra := Extra) rip syscallBytes ∗ regsOwnAt tid rb ∗ (singleThread (.own 1) ∨ multiThreaded) ∗
          (∀ (childTid : Tid) (rcxC r11C : BitVec 64), ⌜2 ≤ childTid⌝ -∗
            (multiThreaded ∗ regsOwnAt childTid (cloneChildRegs rb rcxC r11C)) -∗ wpStop prog stop childTid ⊤ (rip + 2#64) always cpuPre) ∗
          (((£ 1 : X86MtIPropFor Extra) ∗
            ((∃ (retTid : Tid) (rcxP r11P : BitVec 64), ⌜2 ≤ retTid ∧ retTid < X86.Process.PID_MAX_LIMIT⌝ ∗
                multiThreaded ∗ regsOwnAt tid (syscallRetRegs rb (BitVec.ofNat 64 retTid) rcxP r11P)) ∨
             (∃ (err rcxP r11P : BitVec 64), ⌜err = -EAGAIN ∨ err = -ENOMEM⌝ ∗
                (singleThread (.own 1) ∨ multiThreaded) ∗ regsOwnAt tid (syscallRetRegs rb err rcxP r11P)))) -∗
           wpStop prog stop tid E (rip + 2#64) always cpuPre)) ⊢ wpStop prog stop tid E rip always cpuPre := by
  refine (entails_of_eq (Q := iprop((codeBytes (Extra := Extra) rip syscallBytes ∗ regsOwnAt tid rb ∗ (singleThread (.own 1) ∨ multiThreaded) ∗
    ∀ (childTid : Tid) (rcxC r11C : BitVec 64), ⌜2 ≤ childTid⌝ -∗
      (multiThreaded ∗ regsOwnAt childTid (cloneChildRegs rb rcxC r11C)) -∗ wpStopCarrier prog stop always cpuPre childTid ⊤ (rip + 2#64)) ∗
    (((£ 1 : X86MtIPropFor Extra) ∗ ((∃ (retTid : Tid) (rcxP r11P : BitVec 64), ⌜2 ≤ retTid ∧ retTid < X86.Process.PID_MAX_LIMIT⌝ ∗ multiThreaded ∗ regsOwnAt tid (syscallRetRegs rb (BitVec.ofNat 64 retTid) rcxP r11P)) ∨
      (∃ (err rcxP r11P : BitVec 64), ⌜err = -EAGAIN ∨ err = -ENOMEM⌝ ∗ (singleThread (.own 1) ∨ multiThreaded) ∗ regsOwnAt tid (syscallRetRegs rb err rcxP r11P)))) -∗
     wpStop prog stop tid E (rip + 2#64) always cpuPre)))
    (by simp only [wpStop_eq_carrier]; ac_rfl)).trans ?_
  exact wpStop_bind_running (wpOneStep_clone hthreads hext hnr hflags hsupp hnoPtid hnoTls hnoClrCtid) (Iris.BI.sep_comm.mp.trans (Iris.BI.wand_elim .rfl))

/-- Convenience `wpStop` rule for `SYS_clone` with flags `0x50f00` (`CLONE_THREAD_REQUIRED ||| CLONE_SYSVSEM`). -/
theorem wpStop_clone_sysvsem [AlwaysSyscallPreserved always]
    (hthreads : prog.threading = .multiThread) (hext : prog.externAt? rip = none)
    (hnr : rb.readReg64 .rax = __NR_clone) (hflags : rb.readReg64 .rdi = 0x50f00#64) :
    iprop(codeBytes (Extra := Extra) rip syscallBytes ∗ regsOwnAt tid rb ∗ (singleThread (.own 1) ∨ multiThreaded) ∗
          (∀ (childTid : Tid) (rcxC r11C : BitVec 64), ⌜2 ≤ childTid⌝ -∗
            (multiThreaded ∗ regsOwnAt childTid (cloneChildRegs rb rcxC r11C)) -∗ wpStop prog stop childTid ⊤ (rip + 2#64) always cpuPre) ∗
          (((£ 1 : X86MtIPropFor Extra) ∗
            ((∃ (retTid : Tid) (rcxP r11P : BitVec 64), ⌜2 ≤ retTid ∧ retTid < X86.Process.PID_MAX_LIMIT⌝ ∗
                multiThreaded ∗ regsOwnAt tid (syscallRetRegs rb (BitVec.ofNat 64 retTid) rcxP r11P)) ∨
             (∃ (err rcxP r11P : BitVec 64), ⌜err = -EAGAIN ∨ err = -ENOMEM⌝ ∗
                (singleThread (.own 1) ∨ multiThreaded) ∗ regsOwnAt tid (syscallRetRegs rb err rcxP r11P)))) -∗
           wpStop prog stop tid E (rip + 2#64) always cpuPre)) ⊢ wpStop prog stop tid E rip always cpuPre :=
  wpStop_clone_any hthreads hext hnr (by rw [hflags]; decide) (by rw [hflags]; decide)
    (by rw [hflags]; decide) (by rw [hflags]; decide) (by rw [hflags]; decide)

/-- CPS `wpStop` rule for `SYS_clone` with flags `0x50f00` that transfers `R_child` to the spawned
    child on success (`2 ≤ childTid`) and returns `R_child` intact to the parent on
    `-EAGAIN`/`-ENOMEM` (for `mt_loeb` retry loops). -/
theorem wpStop_clone_sysvsem_retry [AlwaysSyscallPreserved always] {R_child : X86MtIPropFor Extra}
    (hthreads : prog.threading = .multiThread) (hext : prog.externAt? rip = none)
    (hnr : rb.readReg64 .rax = __NR_clone) (hflags : rb.readReg64 .rdi = 0x50f00#64) :
    iprop(codeBytes (Extra := Extra) rip syscallBytes ∗ regsOwnAt tid rb ∗
          (singleThread (.own 1) ∨ multiThreaded) ∗ R_child ∗
          (∀ (childTid : Tid) (rcxC r11C : BitVec 64),
            ⌜2 ≤ childTid⌝ -∗
            R_child -∗ multiThreaded -∗ regsOwnAt childTid (cloneChildRegs rb rcxC r11C) -∗
            wpStop prog stop childTid ⊤ (rip + 2#64) always cpuPre) ∗
          (((£ 1 : X86MtIPropFor Extra) ∗
            ((∃ (retTid : Tid) (rcxP r11P : BitVec 64),
                ⌜2 ≤ retTid ∧ retTid < X86.Process.PID_MAX_LIMIT⌝ ∗
                multiThreaded ∗ regsOwnAt tid (syscallRetRegs rb (BitVec.ofNat 64 retTid) rcxP r11P)) ∨
             (∃ (err rcxP r11P : BitVec 64), ⌜err = -EAGAIN ∨ err = -ENOMEM⌝ ∗
                R_child ∗ (singleThread (.own 1) ∨ multiThreaded) ∗
                regsOwnAt tid (syscallRetRegs rb err rcxP r11P)))) -∗
           wpStop prog stop tid E (rip + 2#64) always cpuPre)) ⊢
      wpStop prog stop tid E rip always cpuPre := by
  have hf1 : (rb.readReg64 .rdi &&& CLONE_THREAD_REQUIRED) = CLONE_THREAD_REQUIRED := by rw [hflags]; decide
  have hf2 : (rb.readReg64 .rdi &&& ~~~CLONE_SUPPORTED_MASK) = 0#64 := by rw [hflags]; decide
  have hf3 : (rb.readReg64 .rdi &&& CLONE_PARENT_SETTID) = 0#64 := by rw [hflags]; decide
  have hf4 : (rb.readReg64 .rdi &&& CLONE_SETTLS) = 0#64 := by rw [hflags]; decide
  have hf5 : (rb.readReg64 .rdi &&& CLONE_CHILD_CLEARTID) = 0#64 := by rw [hflags]; decide
  have hcase : ∀ (isFirst : Bool),
      iprop(codeBytes (Extra := Extra) rip syscallBytes ∗ regsOwnAt tid rb ∗
            (if isFirst then singleThread (.own 1) else multiThreaded) ∗ R_child ∗
            (∀ (childTid : Tid) (rcxC r11C : BitVec 64),
              ⌜2 ≤ childTid⌝ -∗
              R_child -∗ multiThreaded -∗ regsOwnAt childTid (cloneChildRegs rb rcxC r11C) -∗
              wpStop prog stop childTid ⊤ (rip + 2#64) always cpuPre) ∗
            (((£ 1 : X86MtIPropFor Extra) ∗
              ((∃ (retTid : Tid) (rcxP r11P : BitVec 64),
                  ⌜2 ≤ retTid ∧ retTid < X86.Process.PID_MAX_LIMIT⌝ ∗
                  multiThreaded ∗ regsOwnAt tid (syscallRetRegs rb (BitVec.ofNat 64 retTid) rcxP r11P)) ∨
               (∃ (err rcxP r11P : BitVec 64), ⌜err = -EAGAIN ∨ err = -ENOMEM⌝ ∗
                  R_child ∗ (singleThread (.own 1) ∨ multiThreaded) ∗
                  regsOwnAt tid (syscallRetRegs rb err rcxP r11P)))) -∗
             wpStop prog stop tid E (rip + 2#64) always cpuPre)) ⊢
        wpStop prog stop tid E rip always cpuPre := fun isFirst => by
    let tok : X86MtIPropFor Extra := if isFirst then singleThread (.own 1) else multiThreaded
    let childPred : Tid → Prop := fun c => if isFirst then 2 ≤ c else 3 ≤ c
    have hpred_imp : ∀ c, childPred c → 2 ≤ c := fun c h => by
      cases isFirst with | true => exact h | false => exact Nat.le_trans (by decide : 2 ≤ 3) h
    have htok_or : tok ⊢ iprop(singleThread (Extra := Extra) (.own 1) ∨ multiThreaded) := by
      cases isFirst with | true => exact Iris.BI.or_intro_l | false => exact Iris.BI.or_intro_r
    have hcurry :
        iprop(∀ (childTid : Tid) (rcxC r11C : BitVec 64), ⌜2 ≤ childTid⌝ -∗
          R_child -∗ multiThreaded -∗ regsOwnAt childTid (cloneChildRegs rb rcxC r11C) -∗
          wpStop prog stop childTid ⊤ (rip + 2#64) always cpuPre) ⊢
        iprop(∀ (childTid : Tid) (rcxC r11C : BitVec 64), ⌜childPred childTid⌝ -∗
          (R_child ∗ multiThreaded ∗ regsOwnAt childTid (cloneChildRegs rb rcxC r11C)) -∗
          wpStopCarrier prog stop always cpuPre childTid ⊤ (rip + 2#64)) := by
      refine Iris.BI.forall_intro fun c => Iris.BI.forall_intro fun rcxC => Iris.BI.forall_intro fun r11C => ?_
      refine ((Iris.BI.forall_elim c).trans ((Iris.BI.forall_elim rcxC).trans (Iris.BI.forall_elim r11C))).trans ?_
      refine Iris.BI.wand_mono (Iris.BI.pure_mono (hpred_imp c)) ?_
      rw [← wpStop_eq_carrier]
      refine Iris.BI.wand_intro ?_
      refine ((entails_of_eq (Q := iprop(((R_child -∗ multiThreaded -∗ regsOwnAt c (cloneChildRegs rb rcxC r11C) -∗
        wpStop prog stop c ⊤ (rip + 2#64) always cpuPre) ∗ R_child) ∗ multiThreaded ∗ regsOwnAt c (cloneChildRegs rb rcxC r11C))) (by ac_rfl)).trans
        (Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl)).trans ?_
      refine ((entails_of_eq (Q := iprop(((multiThreaded -∗ regsOwnAt c (cloneChildRegs rb rcxC r11C) -∗
        wpStop prog stop c ⊤ (rip + 2#64) always cpuPre) ∗ multiThreaded) ∗ regsOwnAt c (cloneChildRegs rb rcxC r11C))) (by ac_rfl)).trans
        (Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl)).trans (Iris.BI.wand_elim .rfl)
    have hstep : iprop(codeBytes (Extra := Extra) rip syscallBytes ∗ regsOwnAt tid rb ∗ tok ∗ R_child ∗
          ∀ (childTid : Tid) (rcxC r11C : BitVec 64), ⌜childPred childTid⌝ -∗
            (R_child ∗ multiThreaded ∗ regsOwnAt childTid (cloneChildRegs rb rcxC r11C)) -∗
            wpStopCarrier prog stop always cpuPre childTid ⊤ (rip + 2#64)) ⊢
        wpOneStepStop prog stop (wpStopCarrier prog stop always cpuPre) tid E rip
          (fun tn => iprop(⌜tn = .running (rip + 2#64)⌝ ∗ (£ 1 : X86MtIPropFor Extra) ∗
            ((∃ (retTid : Tid) (rcxP r11P : BitVec 64), ⌜2 ≤ retTid ∧ retTid < X86.Process.PID_MAX_LIMIT⌝ ∗
                multiThreaded ∗ regsOwnAt tid (syscallRetRegs rb (BitVec.ofNat 64 retTid) rcxP r11P)) ∨
             (∃ (err rcxP r11P : BitVec 64), ⌜err = -EAGAIN ∨ err = -ENOMEM⌝ ∗
                R_child ∗ (singleThread (.own 1) ∨ multiThreaded) ∗ regsOwnAt tid (syscallRetRegs rb err rcxP r11P))))) always cpuPre :=
      (wpOneStep_clone_core (always := always) (childWp := wpStopCarrier prog stop always cpuPre) (R_child := R_child) isFirst
        hthreads hext hnr hf1 hf2 hf3 hf4 hf5).trans
      (wpOneStepStop_mono (fun _ _ _ => .rfl) fun _ => Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.or_mono .rfl
        (Iris.BI.exists_elim fun err => Iris.BI.exists_elim fun rcxP => Iris.BI.exists_elim fun r11P =>
          ex3_intro err rcxP r11P (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono htok_or .rfl)))))))
    have hpre : iprop(codeBytes (Extra := Extra) rip syscallBytes ∗ regsOwnAt tid rb ∗ tok ∗ R_child ∗
          (∀ (childTid : Tid) (rcxC r11C : BitVec 64), ⌜2 ≤ childTid⌝ -∗
            R_child -∗ multiThreaded -∗ regsOwnAt childTid (cloneChildRegs rb rcxC r11C) -∗
            wpStop prog stop childTid ⊤ (rip + 2#64) always cpuPre) ∗
          (((£ 1 : X86MtIPropFor Extra) ∗
            ((∃ (retTid : Tid) (rcxP r11P : BitVec 64), ⌜2 ≤ retTid ∧ retTid < X86.Process.PID_MAX_LIMIT⌝ ∗
                multiThreaded ∗ regsOwnAt tid (syscallRetRegs rb (BitVec.ofNat 64 retTid) rcxP r11P)) ∨
             (∃ (err rcxP r11P : BitVec 64), ⌜err = -EAGAIN ∨ err = -ENOMEM⌝ ∗
                R_child ∗ (singleThread (.own 1) ∨ multiThreaded) ∗ regsOwnAt tid (syscallRetRegs rb err rcxP r11P)))) -∗
           wpStop prog stop tid E (rip + 2#64) always cpuPre)) ⊢
        iprop((codeBytes rip syscallBytes ∗ regsOwnAt tid rb ∗ tok ∗ R_child ∗
            ∀ (childTid : Tid) (rcxC r11C : BitVec 64), ⌜childPred childTid⌝ -∗
              (R_child ∗ multiThreaded ∗ regsOwnAt childTid (cloneChildRegs rb rcxC r11C)) -∗
              wpStopCarrier prog stop always cpuPre childTid ⊤ (rip + 2#64)) ∗
          (((£ 1 : X86MtIPropFor Extra) ∗
            ((∃ (retTid : Tid) (rcxP r11P : BitVec 64), ⌜2 ≤ retTid ∧ retTid < X86.Process.PID_MAX_LIMIT⌝ ∗
                multiThreaded ∗ regsOwnAt tid (syscallRetRegs rb (BitVec.ofNat 64 retTid) rcxP r11P)) ∨
             (∃ (err rcxP r11P : BitVec 64), ⌜err = -EAGAIN ∨ err = -ENOMEM⌝ ∗
                R_child ∗ (singleThread (.own 1) ∨ multiThreaded) ∗ regsOwnAt tid (syscallRetRegs rb err rcxP r11P)))) -∗
           wpStop prog stop tid E (rip + 2#64) always cpuPre)) :=
      (entails_of_eq (by ac_rfl)).trans (Iris.BI.sep_mono (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl hcurry)))) .rfl)
    exact hpre.trans (wpStop_bind_running hstep (Iris.BI.sep_comm.mp.trans (Iris.BI.wand_elim .rfl)))
  refine (entails_of_eq (Q := iprop((codeBytes (Extra := Extra) rip syscallBytes ∗ regsOwnAt tid rb ∗ R_child ∗
    (∀ (childTid : Tid) (rcxC r11C : BitVec 64), ⌜2 ≤ childTid⌝ -∗
      R_child -∗ multiThreaded -∗ regsOwnAt childTid (cloneChildRegs rb rcxC r11C) -∗
      wpStop prog stop childTid ⊤ (rip + 2#64) always cpuPre) ∗
    (((£ 1 : X86MtIPropFor Extra) ∗
      ((∃ (retTid : Tid) (rcxP r11P : BitVec 64), ⌜2 ≤ retTid ∧ retTid < X86.Process.PID_MAX_LIMIT⌝ ∗
          multiThreaded ∗ regsOwnAt tid (syscallRetRegs rb (BitVec.ofNat 64 retTid) rcxP r11P)) ∨
       (∃ (err rcxP r11P : BitVec 64), ⌜err = -EAGAIN ∨ err = -ENOMEM⌝ ∗
          R_child ∗ (singleThread (.own 1) ∨ multiThreaded) ∗ regsOwnAt tid (syscallRetRegs rb err rcxP r11P)))) -∗
     wpStop prog stop tid E (rip + 2#64) always cpuPre)) ∗
    (singleThread (.own 1) ∨ multiThreaded))) (by ac_rfl)).trans (sep_or_distrib_r.trans (Iris.BI.or_elim ?_ ?_))
  · exact (entails_of_eq (by simp only [↓reduceIte]; ac_rfl)).trans (hcase true)
  · exact (entails_of_eq (by simp only [Bool.false_eq_true, ↓reduceIte]; ac_rfl)).trans (hcase false)

/-! ## 3. `SYS_futex` (`__NR_futex = 202`) -/

private theorem wpOneStep_futex_wait_core [AlwaysSyscallPreserved always] {uaddr : BitVec 64} {dq : DFrac} {curVal : BitVec 32}
    (hthreads : prog.threading = .multiThread) (hext : prog.externAt? rip = none) (hnr : rb.readReg64 .rax = __NR_futex)
    (hwait : ((rb.readReg32 .rsi &&& 0xffffff7f#32) == FUTEX_WAIT ||
              ((rb.readReg32 .rsi &&& 0xffffff7f#32) &&& 0xfffffeff#32) == FUTEX_WAIT_BITSET) = true)
    (hbitset : (((rb.readReg32 .rsi &&& 0xffffff7f#32) &&& 0xfffffeff#32) == FUTEX_WAIT_BITSET) = true →
               rb.readReg32 .r9 ≠ 0#32)
    (htimeout : rb.readReg64 .r10 = 0#64)
    (huaddr : rb.readReg64 .rdi = uaddr) (huaddr_align : uaddr.toNat % 4 = 0)
    (hprivOrRw : ((rb.readReg32 .rsi &&& FUTEX_PRIVATE_FLAG) != 0#32) = true ∨ dq ≠ .discard) :
    iprop(codeBytes (Extra := Extra) rip syscallBytes ∗ regsOwnAt tid rb ∗ ptsTo32 uaddr dq curVal) ⊢
      wpOneStepStop prog stop childWp tid E rip
        (fun tn => iprop((£ 1 : X86MtIPropFor Extra) ∗ ptsTo32 uaddr dq curVal ∗
          ((⌜curVal ≠ rb.readReg32 .rdx ∧ tn = .running (rip + 2#64)⌝ ∗
              ∃ (rcx' r11' : BitVec 64), regsOwnAt tid (syscallRetRegs rb (-EAGAIN) rcx' r11')) ∨
           ⌜curVal = rb.readReg32 .rdx ∧ tn = .blocked (rip + 2#64) rb⌝))) always cpuPre := by
  refine wpOneStep_svc_intro hext fun g tr os ts hwf halw hge hl hrun hrip hfw hrb hvec hkm _ => ?_
  have hts : g.threads tid = some ts := GhostMtState.threads_eq_some_of_lthreads hl
  have hms_ts : g.ms.threads os = some ts := ((mtStateWf_coupled hwf).2.1 tid os ts hl hrun).2.2
  refine pure_have (A := iprop(ownMtStateAuth g ∗ ptsTo32 uaddr dq curVal))
    (R := iprop(regsOwnAt tid rb ∗ ownSpawnAuth (mtIsMultiThreaded g) ∗ blockedRegsPool g (g.nextTid - 1)))
    (entails_of_eq (by ac_rfl)) (ptsTo32_read32_agree g uaddr dq curVal) fun ⟨hcr, hread32, hva⟩ => ?_
  refine pure_have (A := iprop(ownMtStateAuth g ∗ ptsTo32 uaddr dq curVal))
    (R := iprop(regsOwnAt tid rb ∗ ownSpawnAuth (mtIsMultiThreaded g) ∗ blockedRegsPool g (g.nextTid - 1)))
    (entails_of_eq (by ac_rfl))
    (match hprivOrRw with
     | Or.inl hp => Iris.BI.pure_intro (Or.inl hp)
     | Or.inr hne => (ptsTo32_canWrite_of_ne_discard g uaddr dq curVal hne).trans (Iris.BI.pure_mono Or.inr))
    fun hkey_or => ?_
  have hkey : futexKeyCheck X86_USER_VA_LIMIT.toNat g.ms.shared.mem uaddr
      ((rb.readReg32 .rsi &&& FUTEX_PRIVATE_FLAG) != 0#32) false = .ok () := by
    rcases hkey_or with hp | hcw
    · simp [futexKeyCheck, huaddr_align, hva, hp]
    · have hcw_ms : g.ms.shared.mem.canWrite uaddr 4 = true := hcw
      cases ((rb.readReg32 .rsi &&& FUTEX_PRIVATE_FLAG) != 0#32) <;>
        simp [futexKeyCheck, huaddr_align, hva, hcw_ms]
  have hallPerm : g.shared.mem.allPerm (·.r) uaddr 4 = true := ((Bool.and_eq_true _ _).mp hcr).1
  have hcr_ms : g.ms.shared.mem.canRead uaddr 4 = true := hcr
  have hallPerm_ms : g.ms.shared.mem.allPerm (·.r) uaddr 4 = true := hallPerm
  have hread32_ms : g.ms.shared.mem.read32 uaddr = curVal := hread32
  have hzeroBitset :
      ((((rb.readReg32 .rsi &&& 0xffffff7f#32) &&& 0xfffffeff#32) == FUTEX_WAIT_BITSET) &&
        rb.readReg32 .r9 == 0#32) = false := by
    cases hb : (((rb.readReg32 .rsi &&& 0xffffff7f#32) &&& 0xfffffeff#32) == FUTEX_WAIT_BITSET)
    · rfl
    · simp [beq_false_of_ne (hbitset hb)]
  let waitBitset : BitVec 32 :=
    if (((rb.readReg32 .rsi &&& 0xffffff7f#32) &&& 0xfffffeff#32) == FUTEX_WAIT_BITSET) = true
    then rb.readReg32 .r9 else FUTEX_BITSET_MATCH_ANY
  have hsvc_iff : ∀ ms', MtSvcStep prog g.ms os ts 2 ms' ↔ ∃ rcx' r11' : BitVec 64,
      if curVal != rb.readReg32 .rdx then ms' = g.ms.setThread os (ts.syscallRet (-EAGAIN) (ts.rip + 2#64) rcx' r11')
      else ms' = g.ms.setThread os { ts with rip := ts.rip + 2#64, futexWait := some uaddr, futexBitset := waitBitset, futexPrivate := ((rb.readReg32 .rsi &&& FUTEX_PRIVATE_FLAG) != 0#32) } := fun ms' => by
    unfold MtSvcStep MtFutexStep
    simp only [hthreads, (readReg64_of_x86Regs hrb .rax).trans hnr, (readReg64_of_x86Regs hrb .rdi).trans huaddr,
      (readReg64_of_x86Regs hrb .r10).trans htimeout,
      show ((g.ms.toThreadSingle ts).readReg64 .rsi).truncate 32 = rb.readReg32 .rsi from congrArg (·.truncate 32) (readReg64_of_x86Regs hrb .rsi),
      show ((g.ms.toThreadSingle ts).readReg64 .rdx).truncate 32 = rb.readReg32 .rdx from congrArg (·.truncate 32) (readReg64_of_x86Regs hrb .rdx),
      show ((g.ms.toThreadSingle ts).readReg64 .r9).truncate 32 = rb.readReg32 .r9 from congrArg (·.truncate 32) (readReg64_of_x86Regs hrb .r9),
      show (__NR_futex == __NR_clone) = false from by decide, show (__NR_futex == __NR_exit) = false from by decide,
      show (__NR_futex == __NR_exit_group) = false from by decide, show (__NR_futex == __NR_gettid) = false from by decide,
      show (__NR_futex == __NR_set_tid_address) = false from by decide, show (__NR_futex == __NR_sched_yield) = false from by decide,
      beq_self_eq_true, ↓reduceIte, hwait, hzeroBitset, hkey, hallPerm_ms, hcr_ms, hread32_ms,
      bne_self_eq_false, Bool.not_true, Bool.false_eq_true]; rfl
  have hex : ∃ ms', MtSvcStep prog g.ms os ts 2 ms' := by
    by_cases hne : curVal ≠ rb.readReg32 .rdx
    · exact ⟨g.ms.setThread os (ts.syscallRet (-EAGAIN) (ts.rip + 2#64) 0#64 0#64), (hsvc_iff _).mpr ⟨0#64, 0#64, by simp [bne_iff_ne.mpr hne]⟩⟩
    · exact ⟨g.ms.setThread os { ts with rip := ts.rip + 2#64, futexWait := some uaddr, futexBitset := waitBitset, futexPrivate := ((rb.readReg32 .rsi &&& FUTEX_PRIVATE_FLAG) != 0#32) }, (hsvc_iff _).mpr ⟨0#64, 0#64, by simp [Classical.not_not.mp hne]⟩⟩
  refine sep_pure_intro_l hex (Iris.BI.forall_intro fun ms' => Iris.BI.wand_intro (Iris.BI.sep_comm.mp.trans (sep_pure_elim_l fun hsvc => Iris.BI.wand_intro ?_)))
  obtain ⟨rcx', r11', hms'⟩ := (hsvc_iff ms').mp hsvc; have hsig_t := hwf.2.2.2.2.2.2.2.1.2 tid ts hts
  by_cases hne : curVal ≠ rb.readReg32 .rdx
  · simp only [bne_iff_ne.mpr hne, ↓reduceIte] at hms'; subst hms'
    let ts' := ts.syscallRet (-EAGAIN) (ts.rip + 2#64) rcx' r11'
    refine bupd_step (regsOwnAt_update g tid ts ts' rb (syscallRetRegs rb (-EAGAIN) rcx' r11') hts (by rw [x86RegsOfThread_syscallRet, hrb]) hvec hkm rfl rfl rfl rfl rfl hsig_t)
      (R := iprop((£ 1 : X86MtIPropFor Extra) ∗ ptsTo32 uaddr dq curVal ∗ ownSpawnAuth (mtIsMultiThreaded g) ∗ blockedRegsPool g (g.nextTid - 1))) (entails_of_eq (by ac_rfl)) ?_
    refine Iris.BI.Entails.trans ?_ Iris.BIUpdate.intro
    refine (entails_of_eq (Q := iprop(ownMtStateAuth (g.setThread tid ts') ∗ ownSpawnAuth (mtIsMultiThreaded g) ∗ blockedRegsPool g (g.nextTid - 1) ∗
      ((£ 1 : X86MtIPropFor Extra) ∗ ptsTo32 uaddr dq curVal ∗ regsOwnAt tid (syscallRetRegs rb (-EAGAIN) rcx' r11')))) (by ac_rfl)).trans ?_
    refine finish_running_setThread (gBase := g) (ts' := ts') (rip := rip)
      (Post := fun tn => iprop((£ 1 : X86MtIPropFor Extra) ∗ ptsTo32 uaddr dq curVal ∗
        ((⌜curVal ≠ rb.readReg32 .rdx ∧ tn = .running (rip + 2#64)⌝ ∗ ∃ (rcx' r11' : BitVec 64), regsOwnAt tid (syscallRetRegs rb (-EAGAIN) rcx' r11')) ∨
         ⌜curVal = rb.readReg32 .rdx ∧ tn = .blocked (rip + 2#64) rb⌝)))
      hwf halw hge hge rfl rfl rfl hl hrun hfw hrun (by simp [ts', ThreadState.syscallRet, hrip]) hfw ⟨hvec, hkm⟩ hsig_t rfl ?_
    exact Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl ((sep_pure_intro_l (φ := curVal ≠ rb.readReg32 .rdx ∧ ThreadNext.running (rip + 2#64) = .running (rip + 2#64)) ⟨hne, rfl⟩
      (ex2_intro (Ψ := fun rcx r11 => regsOwnAt tid (syscallRetRegs rb (-EAGAIN) rcx r11)) rcx' r11' .rfl)).trans Iris.BI.or_intro_l))
  · have heq := Classical.not_not.mp hne; simp only [heq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hms'; subst hms'
    let ts' : ThreadState := { ts with rip := ts.rip + 2#64, futexWait := some uaddr, futexBitset := waitBitset, futexPrivate := ((rb.readReg32 .rsi &&& FUTEX_PRIVATE_FLAG) != 0#32) }
    let g1 := g.setThread tid ts'
    have hg1_ms : g1.ms = g.ms.setThread os ts' := GhostMtState.setThread_ms_of_some hl
    have hwf1 : MtStateWf cpuPre g1 := mtStateWf_setThread hwf hts hrun (fun h => absurd hrun h) (fun _ => ⟨hvec, hkm⟩) hsig_t (fun _ => Or.inl hrun)
    have halw1 : always g1.ms (tr ++ mtStepEffects prog g.ms os (g.ms.setThread os ts')) := by
      rw [hg1_ms]; exact always_setThread_running halw hge hge rfl hms_ts hrun rfl
    have htn : threadNext g1 tid = .blocked (rip + 2#64) rb := by
      rw [threadNext_eq]; simp [g1, hge, GhostMtState.setThread_threads_of_some hl, ts', hrip, hrun, execStatus_beq_running]; exact hrb
    refine bupd_step (regsOwnAt_update g tid ts ts' rb rb hts hrb hvec hkm rfl rfl rfl rfl rfl hsig_t)
      (R := iprop((£ 1 : X86MtIPropFor Extra) ∗ ptsTo32 uaddr dq curVal ∗ ownSpawnAuth (mtIsMultiThreaded g) ∗ blockedRegsPool g (g.nextTid - 1))) (entails_of_eq (by ac_rfl)) ?_
    refine Iris.BI.Entails.trans ?_ Iris.BIUpdate.intro
    have ⟨hlo, hlt⟩ := mtStateWf_tid_bounds hwf hts
    have hblk_ins : iprop(blockedRegsPool (Extra := Extra) g (g.nextTid - 1) ∗ regsOwnAt tid rb) ⊢ blockedRegsPool g1 (g1.nextTid - 1) := by
      rw [show g1.nextTid = g.nextTid from GhostMtState.setThread_nextTid g tid ts']
      simpa only [show x86RegsOfThread ts' = rb from hrb] using blockedRegsPool_insert_blocked (Extra := Extra) (g := g) (g' := g1)
        (ts := ts) (ts' := ts') (uaddr := uaddr) hlo (Nat.le_sub_one_of_lt hlt) hts hfw
        (by rw [GhostMtState.setThread_threads_of_some hl]; simp) hrun rfl
        (fun t _ _ hnt => GhostMtState.setThread_threads_ne g ts' hnt)
    have hsi1 := mtStateInterpStop_intro (Extra := Extra) (prog := prog) (stop := stop) (always := always) (cpuPre := cpuPre)
      (tr := tr ++ mtStepEffects prog g.ms os (g.ms.setThread os ts')) hwf1 halw1
      (Or.inl ((mtStateWf_procStatus_running_iff hwf1).mpr (by simp [g1, hge])))
    rw [show g1.shared.groupExit = none by simp [g1, hge], show mtIsMultiThreaded g1 = mtIsMultiThreaded g by simp [mtIsMultiThreaded, g1]] at hsi1
    simp only [Option.isNone_none, ↓reduceIte] at hsi1
    have hbody : iprop((ownMtStateAuth (Extra := Extra) g1 ∗ ownSpawnAuth (mtIsMultiThreaded g) ∗
        (blockedRegsPool g (g.nextTid - 1) ∗ regsOwnAt tid rb)) ∗ ((£ 1 : X86MtIPropFor Extra) ∗ ptsTo32 uaddr dq curVal)) ⊢
        iprop(MtStateInterpStop prog stop g1 (tr ++ mtStepEffects prog g.ms os (g.ms.setThread os ts')) always cpuPre ∗
          ((£ 1 : X86MtIPropFor Extra) ∗ ptsTo32 uaddr dq curVal ∗
            ((⌜curVal ≠ rb.readReg32 .rdx ∧ threadNext g1 tid = .running (rip + 2#64)⌝ ∗ ∃ (rcx' r11' : BitVec 64), regsOwnAt tid (syscallRetRegs rb (-EAGAIN) rcx' r11')) ∨
             ⌜curVal = rb.readReg32 .rdx ∧ threadNext g1 tid = .blocked (rip + 2#64) rb⌝)) ∗
          wokenRegsPool g g1 tid (g.nextTid - 1) ∗
          (if g1.nextTid > g.nextTid then threadCont childWp g1 g.nextTid ⊤ else emp)) := by
      rw [htn, show iprop(if g1.nextTid > g.nextTid then threadCont childWp g1 g.nextTid ⊤ else emp) = iprop(emp) by
        exact ite_eq_right (fun hc => absurd hc (by simp [g1]))]
      exact Iris.BI.sep_mono ((Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl hblk_ins)).trans hsi1)
        ((Iris.BI.sep_mono .rfl (Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono .rfl ((Iris.BI.pure_intro ⟨heq, rfl⟩).trans Iris.BI.or_intro_r)))).trans
          (Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono .rfl (Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono wokenRegsPool_setThread .rfl)))))
    exact (entails_of_eq (Q := iprop((ownMtStateAuth g1 ∗ ownSpawnAuth (mtIsMultiThreaded g) ∗
      (blockedRegsPool g (g.nextTid - 1) ∗ regsOwnAt tid rb)) ∗ ((£ 1 : X86MtIPropFor Extra) ∗ ptsTo32 uaddr dq curVal))) (by ac_rfl)).trans
      ((hbody.trans (sep_pure_intro_l ⟨hg1_ms, ghostStepCompat_setThread g tid ts'⟩ .rfl)).trans
        (Iris.BI.exists_intro (Ψ := fun g' =>
          iprop(⌜g'.ms = g.ms.setThread os ts' ∧ GhostStepCompat g g' tid⌝ ∗
            MtStateInterpStop prog stop g' (tr ++ mtStepEffects prog g.ms os (g.ms.setThread os ts')) always cpuPre ∗
            ((£ 1 : X86MtIPropFor Extra) ∗ ptsTo32 uaddr dq curVal ∗
              ((⌜curVal ≠ rb.readReg32 .rdx ∧ threadNext g' tid = .running (rip + 2#64)⌝ ∗ ∃ (rcx' r11' : BitVec 64), regsOwnAt tid (syscallRetRegs rb (-EAGAIN) rcx' r11')) ∨
               ⌜curVal = rb.readReg32 .rdx ∧ threadNext g' tid = .blocked (rip + 2#64) rb⌝)) ∗
            wokenRegsPool g g' tid (g.nextTid - 1) ∗
            (if g'.nextTid > g.nextTid then threadCont childWp g' g.nextTid ⊤ else emp))) g1))

/-- Atomic `wpOneStepStop` rule for `FUTEX_WAIT[_PRIVATE]` with null timeout (`R10 = 0`). -/
theorem wpOneStep_futex_wait [AlwaysSyscallPreserved always] {uaddr : BitVec 64} {dq : DFrac} {curVal : BitVec 32}
    (hthreads : prog.threading = .multiThread) (hext : prog.externAt? rip = none) (hnr : rb.readReg64 .rax = __NR_futex)
    (hop : (rb.readReg32 .rsi &&& 0xffffff7f#32) = FUTEX_WAIT) (htimeout : rb.readReg64 .r10 = 0#64)
    (huaddr : rb.readReg64 .rdi = uaddr) (huaddr_align : uaddr.toNat % 4 = 0)
    (hprivOrRw : ((rb.readReg32 .rsi &&& FUTEX_PRIVATE_FLAG) != 0#32) = true ∨ dq ≠ .discard := by
      first | exact Or.inl (by decide) | exact Or.inr (by decide)) :
    iprop(codeBytes (Extra := Extra) rip syscallBytes ∗ regsOwnAt tid rb ∗ ptsTo32 uaddr dq curVal) ⊢
      wpOneStepStop prog stop childWp tid E rip
        (fun tn => iprop((£ 1 : X86MtIPropFor Extra) ∗ ptsTo32 uaddr dq curVal ∗
          ((⌜curVal ≠ rb.readReg32 .rdx ∧ tn = .running (rip + 2#64)⌝ ∗
              ∃ (rcx' r11' : BitVec 64), regsOwnAt tid (syscallRetRegs rb (-EAGAIN) rcx' r11')) ∨
           ⌜curVal = rb.readReg32 .rdx ∧ tn = .blocked (rip + 2#64) rb⌝))) always cpuPre :=
  wpOneStep_futex_wait_core hthreads hext hnr
    (by simp [hop]) (fun hb => by rw [hop] at hb; exact absurd hb (by decide))
    htimeout huaddr huaddr_align hprivOrRw

/-- Atomic `wpOneStepStop` rule for `FUTEX_WAIT_BITSET[_PRIVATE]` (with optional
    `FUTEX_CLOCK_REALTIME`, null timeout `R10 = 0`, and any non-zero 32-bit bitset `R9.truncate 32 ≠ 0#32`). -/
theorem wpOneStep_futex_wait_bitset_mask [AlwaysSyscallPreserved always] {uaddr : BitVec 64} {dq : DFrac} {curVal : BitVec 32}
    (hthreads : prog.threading = .multiThread) (hext : prog.externAt? rip = none) (hnr : rb.readReg64 .rax = __NR_futex)
    (hop : ((rb.readReg32 .rsi &&& 0xffffff7f#32) &&& 0xfffffeff#32) = FUTEX_WAIT_BITSET)
    (htimeout : rb.readReg64 .r10 = 0#64) (hval3 : rb.readReg32 .r9 ≠ 0#32)
    (huaddr : rb.readReg64 .rdi = uaddr) (huaddr_align : uaddr.toNat % 4 = 0)
    (hprivOrRw : ((rb.readReg32 .rsi &&& FUTEX_PRIVATE_FLAG) != 0#32) = true ∨ dq ≠ .discard := by
      first | exact Or.inl (by decide) | exact Or.inr (by decide)) :
    iprop(codeBytes (Extra := Extra) rip syscallBytes ∗ regsOwnAt tid rb ∗ ptsTo32 uaddr dq curVal) ⊢
      wpOneStepStop prog stop childWp tid E rip
        (fun tn => iprop((£ 1 : X86MtIPropFor Extra) ∗ ptsTo32 uaddr dq curVal ∗
          ((⌜curVal ≠ rb.readReg32 .rdx ∧ tn = .running (rip + 2#64)⌝ ∗
              ∃ (rcx' r11' : BitVec 64), regsOwnAt tid (syscallRetRegs rb (-EAGAIN) rcx' r11')) ∨
           ⌜curVal = rb.readReg32 .rdx ∧ tn = .blocked (rip + 2#64) rb⌝))) always cpuPre :=
  wpOneStep_futex_wait_core hthreads hext hnr (by simp [hop]) (fun _ => hval3) htimeout huaddr huaddr_align hprivOrRw

/-- Atomic `wpOneStepStop` rule for `FUTEX_WAIT_BITSET[_PRIVATE]` (with optional
    `FUTEX_CLOCK_REALTIME`, null timeout `R10 = 0`, and `R9.truncate 32 = FUTEX_BITSET_MATCH_ANY`). -/
theorem wpOneStep_futex_wait_bitset [AlwaysSyscallPreserved always] {uaddr : BitVec 64} {dq : DFrac} {curVal : BitVec 32}
    (hthreads : prog.threading = .multiThread) (hext : prog.externAt? rip = none) (hnr : rb.readReg64 .rax = __NR_futex)
    (hop : ((rb.readReg32 .rsi &&& 0xffffff7f#32) &&& 0xfffffeff#32) = FUTEX_WAIT_BITSET)
    (htimeout : rb.readReg64 .r10 = 0#64) (hval3 : rb.readReg32 .r9 = FUTEX_BITSET_MATCH_ANY)
    (huaddr : rb.readReg64 .rdi = uaddr) (huaddr_align : uaddr.toNat % 4 = 0)
    (hprivOrRw : ((rb.readReg32 .rsi &&& FUTEX_PRIVATE_FLAG) != 0#32) = true ∨ dq ≠ .discard := by
      first | exact Or.inl (by decide) | exact Or.inr (by decide)) :
    iprop(codeBytes (Extra := Extra) rip syscallBytes ∗ regsOwnAt tid rb ∗ ptsTo32 uaddr dq curVal) ⊢
      wpOneStepStop prog stop childWp tid E rip
        (fun tn => iprop((£ 1 : X86MtIPropFor Extra) ∗ ptsTo32 uaddr dq curVal ∗
          ((⌜curVal ≠ rb.readReg32 .rdx ∧ tn = .running (rip + 2#64)⌝ ∗
              ∃ (rcx' r11' : BitVec 64), regsOwnAt tid (syscallRetRegs rb (-EAGAIN) rcx' r11')) ∨
           ⌜curVal = rb.readReg32 .rdx ∧ tn = .blocked (rip + 2#64) rb⌝))) always cpuPre :=
  wpOneStep_futex_wait_bitset_mask hthreads hext hnr hop htimeout (by rw [hval3]; decide) huaddr huaddr_align hprivOrRw

private theorem wpStop_futex_wait_core [AlwaysSyscallPreserved always] {uaddr : BitVec 64} {dq : DFrac} {curVal : BitVec 32} {R : X86MtIPropFor Extra}
    (hstep : iprop(codeBytes (Extra := Extra) rip syscallBytes ∗ regsOwnAt tid rb ∗ ptsTo32 uaddr dq curVal) ⊢
      wpOneStepStop prog stop (wpStopCarrier prog stop always cpuPre) tid E rip
        (fun tn => iprop((£ 1 : X86MtIPropFor Extra) ∗ ptsTo32 uaddr dq curVal ∗
          ((⌜curVal ≠ rb.readReg32 .rdx ∧ tn = .running (rip + 2#64)⌝ ∗
              ∃ (rcx' r11' : BitVec 64), regsOwnAt tid (syscallRetRegs rb (-EAGAIN) rcx' r11')) ∨
           ⌜curVal = rb.readReg32 .rdx ∧ tn = .blocked (rip + 2#64) rb⌝))) always cpuPre)
    (hmismatch : curVal ≠ rb.readReg32 .rdx → ∀ rcx' r11' : BitVec 64,
      iprop((£ 1 : X86MtIPropFor Extra) ∗ ptsTo32 uaddr dq curVal ∗ regsOwnAt tid (syscallRetRegs rb (-EAGAIN) rcx' r11') ∗ R) ⊢ wpStop prog stop tid E (rip + 2#64) always cpuPre)
    (hmatch : curVal = rb.readReg32 .rdx → ∀ rcx' r11' : BitVec 64,
      iprop((£ 1 : X86MtIPropFor Extra) ∗ ptsTo32 uaddr dq curVal ∗ regsOwnAt tid (wakeRegs rb rcx' r11') ∗ R) ⊢ wpStop prog stop tid E (rip + 2#64) always cpuPre) :
    iprop(codeBytes (Extra := Extra) rip syscallBytes ∗ regsOwnAt tid rb ∗ ptsTo32 uaddr dq curVal ∗ R) ⊢ wpStop prog stop tid E rip always cpuPre := by
  refine ((entails_of_eq (Q := iprop((codeBytes rip syscallBytes ∗ regsOwnAt tid rb ∗ ptsTo32 uaddr dq curVal) ∗ R)) (by ac_rfl)).trans
    ((Iris.BI.sep_mono hstep .rfl).trans wpOneStepStop_frame_r)).trans
    ((Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono .rfl (Iris.BI.forall_intro fun tn => Iris.BI.wand_intro ?_))).trans wpStop_bind_step)
  refine Iris.BI.emp_sep.mp.trans ((entails_of_eq (Q := iprop(((£ 1 : X86MtIPropFor Extra) ∗ ptsTo32 uaddr dq curVal ∗ R) ∗
    ((⌜curVal ≠ rb.readReg32 .rdx ∧ tn = .running (rip + 2#64)⌝ ∗ ∃ (rcx' r11' : BitVec 64), regsOwnAt tid (syscallRetRegs rb (-EAGAIN) rcx' r11')) ∨
     ⌜curVal = rb.readReg32 .rdx ∧ tn = .blocked (rip + 2#64) rb⌝))) (by ac_rfl)).trans
    (sep_or_distrib_r.trans (Iris.BI.or_elim ?_ ?_)))
  · refine (entails_of_eq (Q := iprop(⌜curVal ≠ rb.readReg32 .rdx ∧ tn = .running (rip + 2#64)⌝ ∗
      (((£ 1 : X86MtIPropFor Extra) ∗ ptsTo32 uaddr dq curVal ∗ R) ∗ ∃ (rcx' r11' : BitVec 64), regsOwnAt tid (syscallRetRegs rb (-EAGAIN) rcx' r11')))) (by ac_rfl)).trans
      (sep_pure_elim_l fun ⟨hne, htn⟩ => by subst htn; rw [threadContOf_running, ← wpStop_eq_carrier]; exact ex2_elim_r fun rcx' r11' => (entails_of_eq (by ac_rfl)).trans (hmismatch hne rcx' r11'))
  · refine (entails_of_eq (Q := iprop(⌜curVal = rb.readReg32 .rdx ∧ tn = .blocked (rip + 2#64) rb⌝ ∗ ((£ 1 : X86MtIPropFor Extra) ∗ ptsTo32 uaddr dq curVal ∗ R))) (by ac_rfl)).trans
      (sep_pure_elim_l fun ⟨heq, htn⟩ => by subst htn; rw [threadContOf_blocked, ← wpStop_eq_carrier]; exact Iris.BI.forall_intro fun rcx' => Iris.BI.forall_intro fun r11' => Iris.BI.wand_intro ((entails_of_eq (by ac_rfl)).trans (hmatch heq rcx' r11')))

/-- Direct `wpStop` rule for `FUTEX_WAIT_PRIVATE` splitting mismatch (`-EAGAIN`) vs blocked wake (`0`). -/
theorem wpStop_futex_wait_private [AlwaysSyscallPreserved always] {uaddr : BitVec 64} {dq : DFrac} {curVal : BitVec 32} {R : X86MtIPropFor Extra}
    (hthreads : prog.threading = .multiThread) (hext : prog.externAt? rip = none) (hnr : rb.readReg64 .rax = __NR_futex)
    (hop : rb.readReg32 .rsi = FUTEX_WAIT_PRIVATE) (htimeout : rb.readReg64 .r10 = 0#64)
    (huaddr : rb.readReg64 .rdi = uaddr) (huaddr_align : uaddr.toNat % 4 = 0)
    (hmismatch : curVal ≠ rb.readReg32 .rdx → ∀ rcx' r11' : BitVec 64,
      iprop((£ 1 : X86MtIPropFor Extra) ∗ ptsTo32 uaddr dq curVal ∗ regsOwnAt tid (syscallRetRegs rb (-EAGAIN) rcx' r11') ∗ R) ⊢ wpStop prog stop tid E (rip + 2#64) always cpuPre)
    (hmatch : curVal = rb.readReg32 .rdx → ∀ rcx' r11' : BitVec 64,
      iprop((£ 1 : X86MtIPropFor Extra) ∗ ptsTo32 uaddr dq curVal ∗ regsOwnAt tid (wakeRegs rb rcx' r11') ∗ R) ⊢ wpStop prog stop tid E (rip + 2#64) always cpuPre) :
    iprop(codeBytes (Extra := Extra) rip syscallBytes ∗ regsOwnAt tid rb ∗ ptsTo32 uaddr dq curVal ∗ R) ⊢ wpStop prog stop tid E rip always cpuPre :=
  wpStop_futex_wait_core
    (wpOneStep_futex_wait hthreads hext hnr (by rw [hop]; decide) htimeout huaddr huaddr_align (Or.inl (by rw [hop]; decide)))
    hmismatch hmatch

/-- Direct `wpStop` rule for `FUTEX_WAIT_BITSET_PRIVATE` (`R10 = 0`, arbitrary non-zero `R9.truncate 32 ≠ 0#32`)
    splitting mismatch (`-EAGAIN`) vs blocked wake (`0`). -/
theorem wpStop_futex_wait_bitset_mask_private [AlwaysSyscallPreserved always] {uaddr : BitVec 64} {dq : DFrac} {curVal : BitVec 32} {R : X86MtIPropFor Extra}
    (hthreads : prog.threading = .multiThread) (hext : prog.externAt? rip = none) (hnr : rb.readReg64 .rax = __NR_futex)
    (hop : rb.readReg32 .rsi = FUTEX_WAIT_BITSET_PRIVATE) (htimeout : rb.readReg64 .r10 = 0#64)
    (hval3 : rb.readReg32 .r9 ≠ 0#32)
    (huaddr : rb.readReg64 .rdi = uaddr) (huaddr_align : uaddr.toNat % 4 = 0)
    (hmismatch : curVal ≠ rb.readReg32 .rdx → ∀ rcx' r11' : BitVec 64,
      iprop((£ 1 : X86MtIPropFor Extra) ∗ ptsTo32 uaddr dq curVal ∗ regsOwnAt tid (syscallRetRegs rb (-EAGAIN) rcx' r11') ∗ R) ⊢ wpStop prog stop tid E (rip + 2#64) always cpuPre)
    (hmatch : curVal = rb.readReg32 .rdx → ∀ rcx' r11' : BitVec 64,
      iprop((£ 1 : X86MtIPropFor Extra) ∗ ptsTo32 uaddr dq curVal ∗ regsOwnAt tid (wakeRegs rb rcx' r11') ∗ R) ⊢ wpStop prog stop tid E (rip + 2#64) always cpuPre) :
    iprop(codeBytes (Extra := Extra) rip syscallBytes ∗ regsOwnAt tid rb ∗ ptsTo32 uaddr dq curVal ∗ R) ⊢ wpStop prog stop tid E rip always cpuPre :=
  wpStop_futex_wait_core
    (wpOneStep_futex_wait_bitset_mask hthreads hext hnr (by rw [hop]; decide) htimeout hval3 huaddr huaddr_align (Or.inl (by rw [hop]; decide)))
    hmismatch hmatch

/-- Direct `wpStop` rule for `FUTEX_WAIT_BITSET_PRIVATE` (`R10 = 0`, `R9 = FUTEX_BITSET_MATCH_ANY`)
    splitting mismatch (`-EAGAIN`) vs blocked wake (`0`). -/
theorem wpStop_futex_wait_bitset_private [AlwaysSyscallPreserved always] {uaddr : BitVec 64} {dq : DFrac} {curVal : BitVec 32} {R : X86MtIPropFor Extra}
    (hthreads : prog.threading = .multiThread) (hext : prog.externAt? rip = none) (hnr : rb.readReg64 .rax = __NR_futex)
    (hop : rb.readReg32 .rsi = FUTEX_WAIT_BITSET_PRIVATE) (htimeout : rb.readReg64 .r10 = 0#64)
    (hval3 : rb.readReg32 .r9 = FUTEX_BITSET_MATCH_ANY)
    (huaddr : rb.readReg64 .rdi = uaddr) (huaddr_align : uaddr.toNat % 4 = 0)
    (hmismatch : curVal ≠ rb.readReg32 .rdx → ∀ rcx' r11' : BitVec 64,
      iprop((£ 1 : X86MtIPropFor Extra) ∗ ptsTo32 uaddr dq curVal ∗ regsOwnAt tid (syscallRetRegs rb (-EAGAIN) rcx' r11') ∗ R) ⊢ wpStop prog stop tid E (rip + 2#64) always cpuPre)
    (hmatch : curVal = rb.readReg32 .rdx → ∀ rcx' r11' : BitVec 64,
      iprop((£ 1 : X86MtIPropFor Extra) ∗ ptsTo32 uaddr dq curVal ∗ regsOwnAt tid (wakeRegs rb rcx' r11') ∗ R) ⊢ wpStop prog stop tid E (rip + 2#64) always cpuPre) :
    iprop(codeBytes (Extra := Extra) rip syscallBytes ∗ regsOwnAt tid rb ∗ ptsTo32 uaddr dq curVal ∗ R) ⊢ wpStop prog stop tid E rip always cpuPre :=
  wpStop_futex_wait_bitset_mask_private hthreads hext hnr hop htimeout (by rw [hval3]; decide) huaddr huaddr_align hmismatch hmatch

/-- Unified `wpStop` rule for `FUTEX_WAIT_PRIVATE`: one continuation for both `-EAGAIN` and `0`. -/
theorem wpStop_futex_wait_private_any [AlwaysSyscallPreserved always] {uaddr : BitVec 64} {dq : DFrac} {curVal : BitVec 32} {R : X86MtIPropFor Extra}
    (hthreads : prog.threading = .multiThread) (hext : prog.externAt? rip = none) (hnr : rb.readReg64 .rax = __NR_futex)
    (hop : rb.readReg32 .rsi = FUTEX_WAIT_PRIVATE) (htimeout : rb.readReg64 .r10 = 0#64)
    (huaddr : rb.readReg64 .rdi = uaddr) (huaddr_align : uaddr.toNat % 4 = 0)
    (hcont : ∀ ret rcx' r11' : BitVec 64, (ret = 0#64 ∨ ret = -EAGAIN) →
      iprop((£ 1 : X86MtIPropFor Extra) ∗ ptsTo32 uaddr dq curVal ∗ regsOwnAt tid (syscallRetRegs rb ret rcx' r11') ∗ R) ⊢ wpStop prog stop tid E (rip + 2#64) always cpuPre) :
    iprop(codeBytes (Extra := Extra) rip syscallBytes ∗ regsOwnAt tid rb ∗ ptsTo32 uaddr dq curVal ∗ R) ⊢ wpStop prog stop tid E rip always cpuPre :=
  wpStop_futex_wait_private hthreads hext hnr hop htimeout huaddr huaddr_align
    (fun _ rcx' r11' => hcont (-EAGAIN) rcx' r11' (Or.inr rfl)) (fun _ rcx' r11' => hcont 0#64 rcx' r11' (Or.inl rfl))

/-- Unified `wpStop` rule for `FUTEX_WAIT_BITSET_PRIVATE` (`R10 = 0`, arbitrary non-zero
    `R9.truncate 32 ≠ 0#32`): one continuation for both `-EAGAIN` and `0`. -/
theorem wpStop_futex_wait_bitset_mask_private_any [AlwaysSyscallPreserved always] {uaddr : BitVec 64} {dq : DFrac} {curVal : BitVec 32} {R : X86MtIPropFor Extra}
    (hthreads : prog.threading = .multiThread) (hext : prog.externAt? rip = none) (hnr : rb.readReg64 .rax = __NR_futex)
    (hop : rb.readReg32 .rsi = FUTEX_WAIT_BITSET_PRIVATE) (htimeout : rb.readReg64 .r10 = 0#64)
    (hval3 : rb.readReg32 .r9 ≠ 0#32)
    (huaddr : rb.readReg64 .rdi = uaddr) (huaddr_align : uaddr.toNat % 4 = 0)
    (hcont : ∀ ret rcx' r11' : BitVec 64, (ret = 0#64 ∨ ret = -EAGAIN) →
      iprop((£ 1 : X86MtIPropFor Extra) ∗ ptsTo32 uaddr dq curVal ∗ regsOwnAt tid (syscallRetRegs rb ret rcx' r11') ∗ R) ⊢ wpStop prog stop tid E (rip + 2#64) always cpuPre) :
    iprop(codeBytes (Extra := Extra) rip syscallBytes ∗ regsOwnAt tid rb ∗ ptsTo32 uaddr dq curVal ∗ R) ⊢ wpStop prog stop tid E rip always cpuPre :=
  wpStop_futex_wait_bitset_mask_private hthreads hext hnr hop htimeout hval3 huaddr huaddr_align
    (fun _ rcx' r11' => hcont (-EAGAIN) rcx' r11' (Or.inr rfl)) (fun _ rcx' r11' => hcont 0#64 rcx' r11' (Or.inl rfl))

/-- Unified `wpStop` rule for `FUTEX_WAIT_BITSET_PRIVATE`: one continuation for both `-EAGAIN` and `0`. -/
theorem wpStop_futex_wait_bitset_private_any [AlwaysSyscallPreserved always] {uaddr : BitVec 64} {dq : DFrac} {curVal : BitVec 32} {R : X86MtIPropFor Extra}
    (hthreads : prog.threading = .multiThread) (hext : prog.externAt? rip = none) (hnr : rb.readReg64 .rax = __NR_futex)
    (hop : rb.readReg32 .rsi = FUTEX_WAIT_BITSET_PRIVATE) (htimeout : rb.readReg64 .r10 = 0#64)
    (hval3 : rb.readReg32 .r9 = FUTEX_BITSET_MATCH_ANY)
    (huaddr : rb.readReg64 .rdi = uaddr) (huaddr_align : uaddr.toNat % 4 = 0)
    (hcont : ∀ ret rcx' r11' : BitVec 64, (ret = 0#64 ∨ ret = -EAGAIN) →
      iprop((£ 1 : X86MtIPropFor Extra) ∗ ptsTo32 uaddr dq curVal ∗ regsOwnAt tid (syscallRetRegs rb ret rcx' r11') ∗ R) ⊢ wpStop prog stop tid E (rip + 2#64) always cpuPre) :
    iprop(codeBytes (Extra := Extra) rip syscallBytes ∗ regsOwnAt tid rb ∗ ptsTo32 uaddr dq curVal ∗ R) ⊢ wpStop prog stop tid E rip always cpuPre :=
  wpStop_futex_wait_bitset_mask_private_any hthreads hext hnr hop htimeout (by rw [hval3]; decide) huaddr huaddr_align hcont

private theorem wpOneStep_futex_wait_inv_body_core [AlwaysSyscallPreserved always] {E' : CoPset} {uaddr : BitVec 64} {dq : DFrac} {I R : X86MtIPropFor Extra}
    (hstep : ∀ v : BitVec 32,
      iprop(codeBytes (Extra := Extra) rip syscallBytes ∗ regsOwnAt tid rb ∗ ptsTo32 uaddr dq v) ⊢
        wpOneStepStop prog stop (wpStopCarrier prog stop always cpuPre) tid E' rip
          (fun tn => iprop((£ 1 : X86MtIPropFor Extra) ∗ ptsTo32 uaddr dq v ∗
            ((⌜v ≠ rb.readReg32 .rdx ∧ tn = .running (rip + 2#64)⌝ ∗
                ∃ (rcx' r11' : BitVec 64), regsOwnAt tid (syscallRetRegs rb (-EAGAIN) rcx' r11')) ∨
             ⌜v = rb.readReg32 .rdx ∧ tn = .blocked (rip + 2#64) rb⌝))) always cpuPre)
    (hopen : I ⊢ iprop(∃ v : BitVec 32, ptsTo32 uaddr dq v ∗ (ptsTo32 uaddr dq v -∗ I)))
    (hcont : ∀ ret rcx' r11' : BitVec 64, (ret = 0#64 ∨ ret = -EAGAIN) →
      iprop((£ 1 : X86MtIPropFor Extra) ∗ regsOwnAt tid (syscallRetRegs rb ret rcx' r11') ∗ R) ⊢ wpStop prog stop tid E (rip + 2#64) always cpuPre) :
    iprop((codeBytes (Extra := Extra) rip syscallBytes ∗ regsOwnAt tid rb ∗ R) ∗ I) ⊢
      wpOneStepStop prog stop (wpStopCarrier prog stop always cpuPre) tid E' rip
        (fun tn => iprop(I ∗ threadContOf (wpStopCarrier prog stop always cpuPre) tid E tn)) always cpuPre := by
  refine (Iris.BI.sep_mono .rfl hopen).trans (sep_exists_distrib_r.trans (Iris.BI.exists_elim fun v => ?_))
  refine ((entails_of_eq (Q := iprop((codeBytes rip syscallBytes ∗ regsOwnAt tid rb ∗ ptsTo32 uaddr dq v) ∗ ((ptsTo32 uaddr dq v -∗ I) ∗ R))) (by ac_rfl)).trans
    ((Iris.BI.sep_mono (hstep v) .rfl).trans wpOneStepStop_frame_r)).trans
    (wpOneStepStop_mono (fun _ _ _ => .rfl) fun tn => ?_)
  refine (entails_of_eq (Q := iprop(((ptsTo32 uaddr dq v -∗ I) ∗ ptsTo32 uaddr dq v) ∗ (((£ 1 : X86MtIPropFor Extra) ∗ R) ∗
    ((⌜v ≠ rb.readReg32 .rdx ∧ tn = .running (rip + 2#64)⌝ ∗ ∃ (rcx' r11' : BitVec 64), regsOwnAt tid (syscallRetRegs rb (-EAGAIN) rcx' r11')) ∨
     ⌜v = rb.readReg32 .rdx ∧ tn = .blocked (rip + 2#64) rb⌝)))) (by ac_rfl)).trans
    (Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) (sep_or_distrib_r.trans (Iris.BI.or_elim ?_ ?_)))
  · refine (entails_of_eq (Q := iprop(⌜v ≠ rb.readReg32 .rdx ∧ tn = .running (rip + 2#64)⌝ ∗
      (((£ 1 : X86MtIPropFor Extra) ∗ R) ∗ ∃ (rcx' r11' : BitVec 64), regsOwnAt tid (syscallRetRegs rb (-EAGAIN) rcx' r11')))) (by ac_rfl)).trans
      (sep_pure_elim_l fun ⟨_, htn⟩ => by subst htn; rw [threadContOf_running, ← wpStop_eq_carrier]; exact ex2_elim_r fun rcx' r11' => (entails_of_eq (by ac_rfl)).trans (hcont (-EAGAIN) rcx' r11' (Or.inr rfl)))
  · refine (entails_of_eq (Q := iprop(⌜v = rb.readReg32 .rdx ∧ tn = .blocked (rip + 2#64) rb⌝ ∗ ((£ 1 : X86MtIPropFor Extra) ∗ R))) (by ac_rfl)).trans
      (sep_pure_elim_l fun ⟨_, htn⟩ => by subst htn; rw [threadContOf_blocked, ← wpStop_eq_carrier]; exact Iris.BI.forall_intro fun rcx' => Iris.BI.forall_intro fun r11' => Iris.BI.wand_intro ((entails_of_eq (by ac_rfl)).trans (hcont 0#64 rcx' r11' (Or.inl rfl))))

/-- `FUTEX_WAIT_PRIVATE` opening an arbitrary invariant `inv N I` with `£ 1`. -/
theorem wpStop_futex_wait_private_inv_lc [AlwaysSyscallPreserved always] {N : Namespace} {uaddr : BitVec 64} {dq : DFrac} {I R : X86MtIPropFor Extra}
    (hthreads : prog.threading = .multiThread) (hext : prog.externAt? rip = none) (hnr : rb.readReg64 .rax = __NR_futex)
    (hop : rb.readReg32 .rsi = FUTEX_WAIT_PRIVATE) (htimeout : rb.readReg64 .r10 = 0#64)
    (huaddr : rb.readReg64 .rdi = uaddr) (huaddr_align : uaddr.toNat % 4 = 0) (hsub : N.mask ⊆ E)
    (hopen : I ⊢ iprop(∃ v : BitVec 32, ptsTo32 uaddr dq v ∗ (ptsTo32 uaddr dq v -∗ I)))
    (hcont : ∀ ret rcx' r11' : BitVec 64, (ret = 0#64 ∨ ret = -EAGAIN) →
      iprop((£ 1 : X86MtIPropFor Extra) ∗ regsOwnAt tid (syscallRetRegs rb ret rcx' r11') ∗ R) ⊢ wpStop prog stop tid E (rip + 2#64) always cpuPre) :
    iprop(inv N I ∗ (£ 1 : X86MtIPropFor Extra) ∗ codeBytes rip syscallBytes ∗ regsOwnAt tid rb ∗ R) ⊢ wpStop prog stop tid E rip always cpuPre :=
  (entails_of_eq (by ac_rfl)).trans ((Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.wand_intro
    (wpOneStep_futex_wait_inv_body_core
      (fun v => wpOneStep_futex_wait (curVal := v) hthreads hext hnr (by rw [hop]; decide) htimeout huaddr huaddr_align (Or.inl (by rw [hop]; decide)))
      hopen hcont)))).trans (wpStop_inv_open_lc hsub))

/-- `FUTEX_WAIT_BITSET_PRIVATE` (`R10 = 0`, arbitrary non-zero `R9.truncate 32 ≠ 0#32`) opening an
    arbitrary invariant `inv N I` with `£ 1`. -/
theorem wpStop_futex_wait_bitset_mask_private_inv_lc [AlwaysSyscallPreserved always] {N : Namespace} {uaddr : BitVec 64} {dq : DFrac} {I R : X86MtIPropFor Extra}
    (hthreads : prog.threading = .multiThread) (hext : prog.externAt? rip = none) (hnr : rb.readReg64 .rax = __NR_futex)
    (hop : rb.readReg32 .rsi = FUTEX_WAIT_BITSET_PRIVATE) (htimeout : rb.readReg64 .r10 = 0#64)
    (hval3 : rb.readReg32 .r9 ≠ 0#32)
    (huaddr : rb.readReg64 .rdi = uaddr) (huaddr_align : uaddr.toNat % 4 = 0) (hsub : N.mask ⊆ E)
    (hopen : I ⊢ iprop(∃ v : BitVec 32, ptsTo32 uaddr dq v ∗ (ptsTo32 uaddr dq v -∗ I)))
    (hcont : ∀ ret rcx' r11' : BitVec 64, (ret = 0#64 ∨ ret = -EAGAIN) →
      iprop((£ 1 : X86MtIPropFor Extra) ∗ regsOwnAt tid (syscallRetRegs rb ret rcx' r11') ∗ R) ⊢ wpStop prog stop tid E (rip + 2#64) always cpuPre) :
    iprop(inv N I ∗ (£ 1 : X86MtIPropFor Extra) ∗ codeBytes rip syscallBytes ∗ regsOwnAt tid rb ∗ R) ⊢ wpStop prog stop tid E rip always cpuPre :=
  (entails_of_eq (by ac_rfl)).trans ((Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.wand_intro
    (wpOneStep_futex_wait_inv_body_core
      (fun v => wpOneStep_futex_wait_bitset_mask (curVal := v) hthreads hext hnr (by rw [hop]; decide) htimeout hval3 huaddr huaddr_align (Or.inl (by rw [hop]; decide)))
      hopen hcont)))).trans (wpStop_inv_open_lc hsub))

/-- `FUTEX_WAIT_BITSET_PRIVATE` (`R10 = 0`, `R9 = FUTEX_BITSET_MATCH_ANY`) opening an arbitrary
    invariant `inv N I` with `£ 1`. -/
theorem wpStop_futex_wait_bitset_private_inv_lc [AlwaysSyscallPreserved always] {N : Namespace} {uaddr : BitVec 64} {dq : DFrac} {I R : X86MtIPropFor Extra}
    (hthreads : prog.threading = .multiThread) (hext : prog.externAt? rip = none) (hnr : rb.readReg64 .rax = __NR_futex)
    (hop : rb.readReg32 .rsi = FUTEX_WAIT_BITSET_PRIVATE) (htimeout : rb.readReg64 .r10 = 0#64)
    (hval3 : rb.readReg32 .r9 = FUTEX_BITSET_MATCH_ANY)
    (huaddr : rb.readReg64 .rdi = uaddr) (huaddr_align : uaddr.toNat % 4 = 0) (hsub : N.mask ⊆ E)
    (hopen : I ⊢ iprop(∃ v : BitVec 32, ptsTo32 uaddr dq v ∗ (ptsTo32 uaddr dq v -∗ I)))
    (hcont : ∀ ret rcx' r11' : BitVec 64, (ret = 0#64 ∨ ret = -EAGAIN) →
      iprop((£ 1 : X86MtIPropFor Extra) ∗ regsOwnAt tid (syscallRetRegs rb ret rcx' r11') ∗ R) ⊢ wpStop prog stop tid E (rip + 2#64) always cpuPre) :
    iprop(inv N I ∗ (£ 1 : X86MtIPropFor Extra) ∗ codeBytes rip syscallBytes ∗ regsOwnAt tid rb ∗ R) ⊢ wpStop prog stop tid E rip always cpuPre :=
  wpStop_futex_wait_bitset_mask_private_inv_lc hthreads hext hnr hop htimeout (by rw [hval3]; decide) huaddr huaddr_align hsub hopen hcont

/-- `FUTEX_WAIT_PRIVATE` opening a timeless invariant `inv N I` (no input `£ 1` required). -/
theorem wpStop_futex_wait_private_inv_timeless [AlwaysSyscallPreserved always] {N : Namespace} {uaddr : BitVec 64} {dq : DFrac}
    {I R : X86MtIPropFor Extra} [Iris.BI.Timeless I]
    (hthreads : prog.threading = .multiThread) (hext : prog.externAt? rip = none) (hnr : rb.readReg64 .rax = __NR_futex)
    (hop : rb.readReg32 .rsi = FUTEX_WAIT_PRIVATE) (htimeout : rb.readReg64 .r10 = 0#64)
    (huaddr : rb.readReg64 .rdi = uaddr) (huaddr_align : uaddr.toNat % 4 = 0) (hsub : N.mask ⊆ E)
    (hopen : I ⊢ iprop(∃ v : BitVec 32, ptsTo32 uaddr dq v ∗ (ptsTo32 uaddr dq v -∗ I)))
    (hcont : ∀ ret rcx' r11' : BitVec 64, (ret = 0#64 ∨ ret = -EAGAIN) →
      iprop((£ 1 : X86MtIPropFor Extra) ∗ regsOwnAt tid (syscallRetRegs rb ret rcx' r11') ∗ R) ⊢ wpStop prog stop tid E (rip + 2#64) always cpuPre) :
    iprop(inv N I ∗ codeBytes rip syscallBytes ∗ regsOwnAt tid rb ∗ R) ⊢ wpStop prog stop tid E rip always cpuPre :=
  (entails_of_eq (by ac_rfl)).trans ((Iris.BI.sep_mono .rfl (Iris.BI.wand_intro
    (wpOneStep_futex_wait_inv_body_core
      (fun v => wpOneStep_futex_wait (curVal := v) hthreads hext hnr (by rw [hop]; decide) htimeout huaddr huaddr_align (Or.inl (by rw [hop]; decide)))
      hopen hcont))).trans (wpStop_inv_open_timeless hsub))

/-- `FUTEX_WAIT_BITSET_PRIVATE` (`R10 = 0`, arbitrary non-zero `R9.truncate 32 ≠ 0#32`) opening a
    timeless invariant `inv N I` (no input `£ 1` required). -/
theorem wpStop_futex_wait_bitset_mask_private_inv_timeless [AlwaysSyscallPreserved always] {N : Namespace} {uaddr : BitVec 64} {dq : DFrac}
    {I R : X86MtIPropFor Extra} [Iris.BI.Timeless I]
    (hthreads : prog.threading = .multiThread) (hext : prog.externAt? rip = none) (hnr : rb.readReg64 .rax = __NR_futex)
    (hop : rb.readReg32 .rsi = FUTEX_WAIT_BITSET_PRIVATE) (htimeout : rb.readReg64 .r10 = 0#64)
    (hval3 : rb.readReg32 .r9 ≠ 0#32)
    (huaddr : rb.readReg64 .rdi = uaddr) (huaddr_align : uaddr.toNat % 4 = 0) (hsub : N.mask ⊆ E)
    (hopen : I ⊢ iprop(∃ v : BitVec 32, ptsTo32 uaddr dq v ∗ (ptsTo32 uaddr dq v -∗ I)))
    (hcont : ∀ ret rcx' r11' : BitVec 64, (ret = 0#64 ∨ ret = -EAGAIN) →
      iprop((£ 1 : X86MtIPropFor Extra) ∗ regsOwnAt tid (syscallRetRegs rb ret rcx' r11') ∗ R) ⊢ wpStop prog stop tid E (rip + 2#64) always cpuPre) :
    iprop(inv N I ∗ codeBytes rip syscallBytes ∗ regsOwnAt tid rb ∗ R) ⊢ wpStop prog stop tid E rip always cpuPre :=
  (entails_of_eq (by ac_rfl)).trans ((Iris.BI.sep_mono .rfl (Iris.BI.wand_intro
    (wpOneStep_futex_wait_inv_body_core
      (fun v => wpOneStep_futex_wait_bitset_mask (curVal := v) hthreads hext hnr (by rw [hop]; decide) htimeout hval3 huaddr huaddr_align (Or.inl (by rw [hop]; decide)))
      hopen hcont))).trans (wpStop_inv_open_timeless hsub))

/-- `FUTEX_WAIT_BITSET_PRIVATE` (`R10 = 0`, `R9 = FUTEX_BITSET_MATCH_ANY`) opening a timeless
    invariant `inv N I` (no input `£ 1` required). -/
theorem wpStop_futex_wait_bitset_private_inv_timeless [AlwaysSyscallPreserved always] {N : Namespace} {uaddr : BitVec 64} {dq : DFrac}
    {I R : X86MtIPropFor Extra} [Iris.BI.Timeless I]
    (hthreads : prog.threading = .multiThread) (hext : prog.externAt? rip = none) (hnr : rb.readReg64 .rax = __NR_futex)
    (hop : rb.readReg32 .rsi = FUTEX_WAIT_BITSET_PRIVATE) (htimeout : rb.readReg64 .r10 = 0#64)
    (hval3 : rb.readReg32 .r9 = FUTEX_BITSET_MATCH_ANY)
    (huaddr : rb.readReg64 .rdi = uaddr) (huaddr_align : uaddr.toNat % 4 = 0) (hsub : N.mask ⊆ E)
    (hopen : I ⊢ iprop(∃ v : BitVec 32, ptsTo32 uaddr dq v ∗ (ptsTo32 uaddr dq v -∗ I)))
    (hcont : ∀ ret rcx' r11' : BitVec 64, (ret = 0#64 ∨ ret = -EAGAIN) →
      iprop((£ 1 : X86MtIPropFor Extra) ∗ regsOwnAt tid (syscallRetRegs rb ret rcx' r11') ∗ R) ⊢ wpStop prog stop tid E (rip + 2#64) always cpuPre) :
    iprop(inv N I ∗ codeBytes rip syscallBytes ∗ regsOwnAt tid rb ∗ R) ⊢ wpStop prog stop tid E rip always cpuPre :=
  wpStop_futex_wait_bitset_mask_private_inv_timeless hthreads hext hnr hop htimeout (by rw [hval3]; decide) huaddr huaddr_align hsub hopen hcont

private def wakeThread (wts : ThreadState) (rcx' r11' : BitVec 64) : ThreadState :=
  { (wts.syscallRet 0#64 wts.rip rcx' r11') with futexWait := none }

private def wakePrefix (g : GhostMtState) (woken : List Tid) (wRcx wR11 : Tid → BitVec 64) : Nat → GhostMtState
  | 0 => g
  | k + 1 =>
    let prev := wakePrefix g woken wRcx wR11 k
    match g.lthreads (k + 1) with
    | some (os0, wts) =>
      if wts.status = .Running ∧ os0 ∈ woken then
        prev.setThread (k + 1) (wakeThread wts (wRcx os0) (wR11 os0))
      else prev
    | none => prev

private theorem wakePrefix_shared (g : GhostMtState) (woken : List Tid) (wRcx wR11 : Tid → BitVec 64) :
    ∀ k, (wakePrefix g woken wRcx wR11 k).shared = g.shared
  | 0 => rfl
  | k + 1 => by
    simp only [wakePrefix]
    cases g.lthreads (k + 1) with
    | none => exact wakePrefix_shared ..
    | some p =>
      dsimp only; split
      · rw [GhostMtState.setThread_shared]; exact wakePrefix_shared ..
      · exact wakePrefix_shared ..

private theorem wakePrefix_nextLtid (g : GhostMtState) (woken : List Tid) (wRcx wR11 : Tid → BitVec 64) :
    ∀ k, (wakePrefix g woken wRcx wR11 k).nextLtid = g.nextLtid
  | 0 => rfl
  | k + 1 => by
    simp only [wakePrefix]
    cases g.lthreads (k + 1) with
    | none => exact wakePrefix_nextLtid ..
    | some p =>
      dsimp only; split
      · rw [GhostMtState.setThread_nextLtid]; exact wakePrefix_nextLtid ..
      · exact wakePrefix_nextLtid ..

private theorem wakePrefix_lthreads (g : GhostMtState) (woken : List Tid) (wRcx wR11 : Tid → BitVec 64) :
    ∀ k t, (wakePrefix g woken wRcx wR11 k).lthreads t =
      if 1 ≤ t ∧ t ≤ k then
        match g.lthreads t with
        | some (os0, wts) =>
          if wts.status = .Running ∧ os0 ∈ woken then
            some (os0, wakeThread wts (wRcx os0) (wR11 os0))
          else some (os0, wts)
        | none => none
      else g.lthreads t
  | 0, t => by
    simp only [wakePrefix]
    split
    · rcases ‹_› with ⟨h1, h0⟩; unfold Tid at *; omega
    · rfl
  | k + 1, t => by
    have ih := wakePrefix_lthreads g woken wRcx wR11 k t
    have hprev_k : (wakePrefix g woken wRcx wR11 k).lthreads (k + 1) = g.lthreads (k + 1) := by
      rw [wakePrefix_lthreads]; simp [show ¬ (k + 1 ≤ k) by omega]
    have hle : t ≠ k + 1 → (t ≤ k ↔ t ≤ k + 1) := fun ht => ⟨Nat.le_succ_of_le, fun h => Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h ht)⟩
    simp only [wakePrefix]
    cases htk : g.lthreads (k + 1) with
    | none =>
      rw [ih]; by_cases ht : t = k + 1
      · subst t; simp [htk]
      · simp [hle ht]
    | some p =>
      rcases p with ⟨os0, wts⟩; dsimp only
      by_cases hw : wts.status = .Running ∧ os0 ∈ woken
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hw)]
        rw [GhostMtState.setThread_lthreads_of_some (hprev_k.trans htk)]
        by_cases ht : t = k + 1
        · subst t; simp [htk, hw]
        · simp [ht, ih, hle ht]
      · rw [ite_eq_right (fun hc => absurd hc hw), ih]
        by_cases ht : t = k + 1
        · subst t; simp [htk, hw]
        · simp [hle ht]

private theorem wakePrefix_ms_threads_mem {g : GhostMtState} {woken : List Tid} {wRcx wR11 : Tid → BitVec 64}
    (hc : GhostMtCoupled g) :
    ∀ k os_t, (∃ lt wts, 1 ≤ lt ∧ lt ≤ k ∧ g.lthreads lt = some (os_t, wts) ∧ wts.status = .Running ∧ os_t ∈ woken) →
      (wakePrefix g woken wRcx wR11 k).ms.threads os_t =
        (g.ms.threads os_t).map (fun wts => wakeThread wts (wRcx os_t) (wR11 os_t))
  | 0, _, ⟨_, _, h1, h0, _⟩ => by unfold Tid at *; omega
  | k + 1, os_t, ⟨lt, wts0, h1, hle, hlt, hr0, hm0⟩ => by
    have hprev_k : (wakePrefix g woken wRcx wR11 k).lthreads (k + 1) = g.lthreads (k + 1) := by
      rw [wakePrefix_lthreads]; simp [show ¬ (k + 1 ≤ k) by unfold Tid at *; omega]
    simp only [wakePrefix]
    cases htk : g.lthreads (k + 1) with
    | none =>
      have hne : lt ≠ k + 1 := fun heq => by subst heq; rw [htk] at hlt; cases hlt
      exact wakePrefix_ms_threads_mem hc k os_t ⟨lt, wts0, h1, Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hle hne), hlt, hr0, hm0⟩
    | some p =>
      rcases p with ⟨os0, wts⟩; dsimp only
      by_cases hw : wts.status = .Running ∧ os0 ∈ woken
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hw), GhostMtState.setThread_ms_of_some (hprev_k.trans htk)]
        simp only [MtState.setThread]
        by_cases hos : os_t = os0
        · subst hos
          have hms_os : g.ms.threads os_t = some wts := (hc.2.1 (k + 1) os_t wts htk hw.1).2.2
          simp [hms_os]
        · rw [beq_false_of_ne hos]; simp only [Bool.false_eq_true, ↓reduceIte]
          have hne : lt ≠ k + 1 := fun heq => by subst heq; rw [htk] at hlt; cases hlt; exact hos rfl
          exact wakePrefix_ms_threads_mem hc k os_t ⟨lt, wts0, h1, Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hle hne), hlt, hr0, hm0⟩
      · rw [ite_eq_right (fun hc => absurd hc hw)]
        have hne : lt ≠ k + 1 := fun heq => by subst heq; rw [htk] at hlt; cases hlt; exact hw ⟨hr0, hm0⟩
        exact wakePrefix_ms_threads_mem hc k os_t ⟨lt, wts0, h1, Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hle hne), hlt, hr0, hm0⟩

private theorem wakePrefix_ms_threads_not_mem {g : GhostMtState} {woken : List Tid} {wRcx wR11 : Tid → BitVec 64} :
    ∀ k os_t, (¬ ∃ lt wts, 1 ≤ lt ∧ lt ≤ k ∧ g.lthreads lt = some (os_t, wts) ∧ wts.status = .Running ∧ os_t ∈ woken) →
      (wakePrefix g woken wRcx wR11 k).ms.threads os_t = g.ms.threads os_t
  | 0, _, _ => rfl
  | k + 1, os_t, hno => by
    have hno_k : ¬ ∃ lt wts, 1 ≤ lt ∧ lt ≤ k ∧ g.lthreads lt = some (os_t, wts) ∧ wts.status = .Running ∧ os_t ∈ woken :=
      fun ⟨lt, wts, h1, hle, hlt, hr, hm⟩ => hno ⟨lt, wts, h1, Nat.le_succ_of_le hle, hlt, hr, hm⟩
    have hprev_k : (wakePrefix g woken wRcx wR11 k).lthreads (k + 1) = g.lthreads (k + 1) := by
      rw [wakePrefix_lthreads]; simp [show ¬ (k + 1 ≤ k) by unfold Tid at *; omega]
    simp only [wakePrefix]
    cases htk : g.lthreads (k + 1) with
    | none => exact wakePrefix_ms_threads_not_mem k os_t hno_k
    | some p =>
      rcases p with ⟨os0, wts⟩; dsimp only
      by_cases hw : wts.status = .Running ∧ os0 ∈ woken
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hw), GhostMtState.setThread_ms_of_some (hprev_k.trans htk)]
        simp only [MtState.setThread]
        have hos : os_t ≠ os0 := fun heq => hno ⟨k + 1, wts, by unfold Tid at *; omega, Nat.le_refl _, heq ▸ htk, hw.1, heq ▸ hw.2⟩
        rw [beq_false_of_ne hos]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact wakePrefix_ms_threads_not_mem k os_t hno_k
      · rw [ite_eq_right (fun hc => absurd hc hw)]
        exact wakePrefix_ms_threads_not_mem k os_t hno_k

private theorem wakePrefix_bupd {g : GhostMtState} {os : Tid} {ts parentTs : ThreadState}
    {woken : List Tid} {wRcx wR11 : Tid → BitVec 64} (hwf : MtStateWf cpuPre g) (hl : g.lthreads tid = some (os, ts))
    (haw : ts.futexWait = none) (hpaw : parentTs.futexWait = none)
    (hwoken : ∀ wt ∈ woken, ∃ wts uaddr, g.ms.threads wt = some wts ∧ wts.status = .Running ∧ wts.futexWait = some uaddr) :
    ∀ k, iprop(ownMtStateAuth (Extra := Extra) g ∗ blockedRegsPool g k) ⊢
      |==> iprop(ownMtStateAuth (wakePrefix g woken wRcx wR11 k) ∗
        blockedRegsPool (g.wakeThreads tid parentTs woken wRcx wR11) k ∗
        wokenRegsPool g (g.wakeThreads tid parentTs woken wRcx wR11) tid k)
  | 0 => by simp only [wakePrefix, blockedRegsPool_zero, wokenRegsPool_zero]; exact (Iris.BI.sep_mono .rfl Iris.BI.sep_emp.mpr).trans Iris.BIUpdate.intro
  | k + 1 => by
    let g1 := g.wakeThreads tid parentTs woken wRcx wR11
    rw [blockedRegsPool_succ, blockedRegsPool_succ, wokenRegsPool_succ]
    refine bupd_step (wakePrefix_bupd (wRcx := wRcx) (wR11 := wR11) hwf hl haw hpaw hwoken k) (R := blockedRegOfThread g (k + 1)) (entails_of_eq (by ac_rfl)) ?_
    cases hlk : g.lthreads (k + 1) with
    | none =>
      have htk_none : g.threads (k + 1) = none := GhostMtState.lthreads_eq_none_iff_threads_eq_none.mp hlk
      have hne_tid : k + 1 ≠ tid := fun heq => by rw [heq, hl] at hlk; cases hlk
      have hg1_none : g1.threads (k + 1) = none := by
        unfold GhostMtState.threads; rw [GhostMtState.wakeThreads_lthreads_of_some hl]; simp [hne_tid, hlk]
      rw [show wakePrefix g woken wRcx wR11 (k + 1) = wakePrefix g woken wRcx wR11 k by simp [wakePrefix, hlk],
        show blockedRegOfThread (Extra := Extra) g (k + 1) = iprop(emp) by rw [blockedRegOfThread_eq, htk_none],
        show blockedRegOfThread (Extra := Extra) g1 (k + 1) = iprop(emp) by rw [blockedRegOfThread_eq, hg1_none],
        show wokenRegOfThread (Extra := Extra) g g1 tid (k + 1) = iprop(emp) by rw [wokenRegOfThread_eq, htk_none, hg1_none]; simp [hne_tid]]
      exact (entails_of_eq (by ac_rfl)).trans ((Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl Iris.BI.sep_emp.mpr)).trans Iris.BIUpdate.intro)
    | some p =>
      rcases p with ⟨os0, wts⟩
      have hwts : g.threads (k + 1) = some wts := GhostMtState.threads_eq_some_of_lthreads hlk
      by_cases hmem : wts.status = .Running ∧ os0 ∈ woken
      · have hms_os0 : g.ms.threads os0 = some wts := ((mtStateWf_coupled hwf).2.1 (k + 1) os0 wts hlk hmem.1).2.2
        obtain ⟨wts', _, hwts', _, hwfw'⟩ := hwoken os0 hmem.2
        rw [hms_os0] at hwts'; cases hwts'
        have hne : k + 1 ≠ tid := fun heq => by rw [heq, hl] at hlk; cases hlk; rw [haw] at hwfw'; cases hwfw'
        have hprev : (wakePrefix g woken wRcx wR11 k).threads (k + 1) = some wts := by
          unfold GhostMtState.threads; rw [wakePrefix_lthreads]; simp [show ¬ (k + 1 ≤ k) by omega, hlk]
        have hg1_k : g1.threads (k + 1) = some (wakeThread wts (wRcx os0) (wR11 os0)) := by
          unfold GhostMtState.threads; rw [GhostMtState.wakeThreads_lthreads_of_some hl]
          simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte, hlk, ite_eq_left_of_eq_true _ _ (eq_true hmem)]; rfl
        have hvec := hwf.2.2.2.2.2.1 (k + 1) wts hwts hmem.1; have hsig := hwf.2.2.2.2.2.2.2.1.2 (k + 1) wts hwts
        rw [show blockedRegOfThread (Extra := Extra) g (k + 1) = regsOwnAt (k + 1) (x86RegsOfThread wts) by rw [blockedRegOfThread_eq]; simp [hwts, hmem.1, execStatus_beq_running, hwfw'],
          show blockedRegOfThread (Extra := Extra) g1 (k + 1) = iprop(emp) by rw [blockedRegOfThread_eq, hg1_k]; simp [wakeThread],
          show wokenRegOfThread (Extra := Extra) g g1 tid (k + 1) = regsOwnAt (k + 1) (wakeRegs (x86RegsOfThread wts) (wRcx os0) (wR11 os0)) by
            rw [wokenRegOfThread_eq, hwts, hg1_k]; simp [hne, hmem.1, hwfw', execStatus_beq_running, wakeThread, ThreadState.syscallRet, wakeRegs_eq_syscallRetRegs]; rfl,
          show wakePrefix g woken wRcx wR11 (k + 1) = (wakePrefix g woken wRcx wR11 k).setThread (k + 1) (wakeThread wts (wRcx os0) (wR11 os0)) by
            simp only [wakePrefix, hlk]; exact ite_eq_left_of_eq_true _ _ (eq_true hmem)]
        refine bupd_step (regsOwnAt_update (wakePrefix g woken wRcx wR11 k) (k + 1) wts (wakeThread wts (wRcx os0) (wR11 os0))
            (x86RegsOfThread wts) (wakeRegs (x86RegsOfThread wts) (wRcx os0) (wR11 os0)) hprev rfl hvec.1 hvec.2 rfl rfl rfl rfl rfl hsig)
          (R := iprop(blockedRegsPool g1 k ∗ wokenRegsPool g g1 tid k)) (entails_of_eq (by ac_rfl)) ?_
        exact (entails_of_eq (by ac_rfl)).trans ((Iris.BI.sep_mono .rfl (Iris.BI.sep_mono Iris.BI.sep_emp.mpr .rfl)).trans Iris.BIUpdate.intro)
      · rw [show wakePrefix g woken wRcx wR11 (k + 1) = wakePrefix g woken wRcx wR11 k by
            simp only [wakePrefix, hlk]; exact ite_eq_right (fun hc => absurd hc hmem),
          show blockedRegOfThread (Extra := Extra) g1 (k + 1) = blockedRegOfThread g (k + 1) by
            rw [blockedRegOfThread_eq, blockedRegOfThread_eq]
            by_cases htid : k + 1 = tid
            · have hlk' : g.lthreads tid = some (os0, wts) := htid ▸ hlk
              rw [hl] at hlk'; cases hlk'
              have hg1_t : g1.threads (k + 1) = some parentTs := by unfold GhostMtState.threads; rw [GhostMtState.wakeThreads_lthreads_of_some hl]; simp [htid]
              simp [hwts, hg1_t, haw, hpaw]
            · have hg1_t : g1.threads (k + 1) = some wts := by
                unfold GhostMtState.threads; rw [GhostMtState.wakeThreads_lthreads_of_some hl]
                simp only [beq_false_of_ne htid, Bool.false_eq_true, ↓reduceIte, hlk, ite_eq_right (fun hc => absurd hc hmem)]; rfl
              simp [hwts, hg1_t],
          show wokenRegOfThread (Extra := Extra) g g1 tid (k + 1) = iprop(emp) by
            rw [wokenRegOfThread_eq]; by_cases htid : k + 1 = tid
            · simp [htid]
            · have hg1_t : g1.threads (k + 1) = some wts := by
                unfold GhostMtState.threads; rw [GhostMtState.wakeThreads_lthreads_of_some hl]
                simp only [beq_false_of_ne htid, Bool.false_eq_true, ↓reduceIte, hlk, ite_eq_right (fun hc => absurd hc hmem)]; rfl
              simp only [htid, ↓reduceIte, hwts, hg1_t]; cases hfw0 : wts.futexWait <;> simp]
        exact (entails_of_eq (by ac_rfl)).trans ((Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl Iris.BI.sep_emp.mpr)).trans Iris.BIUpdate.intro)

private theorem futexKeyCheck_private_ok {vaLim : Nat} {mem : Memory} {uaddr : BitVec 64}
    {requireWrite : Bool} (halign : uaddr.toNat % 4 = 0) (hva : uaddr.toNat + 4 ≤ vaLim) :
    futexKeyCheck vaLim mem uaddr true requireWrite = .ok () := by
  simp [futexKeyCheck, halign, hva]

private theorem ptsTo32_write_agree {Extra : ExtraGF} (ms : GhostMtState) (addr : BitVec 64) (v : BitVec 32) :
    iprop(ownMtStateAuth (Extra := Extra) ms ∗ ptsTo32 addr (.own 1) v) ⊢
      ⌜ms.shared.mem.canRead addr 4 = true ∧ ms.shared.mem.canWrite addr 4 = true ∧
       ms.shared.mem.read32 addr = v ∧ addr.toNat + 4 ≤ X86_USER_VA_LIMIT.toNat⌝ := by
  rw [ptsTo32_eq, ptsToBytes_eq]
  refine (ownMtStateAuth_frag_agree ms _).trans (Iris.BI.pure_mono fun hrel => ?_)
  have hcr := AtomSep.linuxMemRel_ptsTo_canRead hrel.2.2.2.2
  have hcw := (AtomSep.linuxMemRel_ptsTo_canWrite_full hrel.2.2.2.2).2
  exact ⟨hcr, hcw, read32_of_readBytes_leBytes32 (AtomSep.linuxMemRel_ptsTo_readBytes hrel.2.2.2.2),
    AtomSep.va_bound_of_canReadCore x86VaSlotConfig.vaLimit_le hrel.1 (by omega) (by decide) hcr⟩

private theorem futexWakeOpCompute_zero_of_some {opCode oldVal oparg newVal : BitVec 32}
    (h : futexWakeOpCompute opCode oldVal oparg = some newVal) :
    ∃ v0, futexWakeOpCompute opCode 0#32 oparg = some v0 := by
  unfold futexWakeOpCompute at h ⊢
  by_cases h0 : opCode == FUTEX_OP_SET
  · simp [h0]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h ⊢
    by_cases h1 : opCode == FUTEX_OP_ADD
    · simp [h1]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h ⊢
      by_cases h2 : opCode == FUTEX_OP_OR
      · simp [h2]
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h ⊢
        by_cases h3 : opCode == FUTEX_OP_ANDN
        · simp [h3]
        · simp only [h3, Bool.false_eq_true, ↓reduceIte] at h ⊢
          by_cases h4 : opCode == FUTEX_OP_XOR
          · simp [h4]
          · simp [h4] at h

private theorem wokenRegsPool_congr_left {g1 g2 g' : GhostMtState} {k : Nat}
    (h : ∀ t, 1 ≤ t → t ≤ k → g1.threads t = g2.threads t) :
    wokenRegsPool (Extra := Extra) g1 g' tid k = wokenRegsPool g2 g' tid k := by
  induction k with
  | zero => simp only [wokenRegsPool_zero]
  | succ k ih =>
    rw [wokenRegsPool_succ, wokenRegsPool_succ, ih fun t h1 hle => h t h1 (Nat.le_succ_of_le hle)]
    congr 1
    rw [wokenRegOfThread_eq, wokenRegOfThread_eq, h (k + 1) (Nat.succ_le_succ (Nat.zero_le _)) (Nat.le_refl _)]

private theorem finish_wake_on_base [AlwaysSyscallPreserved always] {g gBase : GhostMtState} {tr : List X86.Effect}
    {os : Tid} {ts : ThreadState} {woken : List Tid} {wRcx wR11 : Tid → BitVec 64}
    {retVal rcx' r11' : BitVec 64} {ms1 : MtState} {Post : ThreadNext → X86MtIPropFor Extra} {Q : X86MtIPropFor Extra}
    (hwfB : MtStateWf cpuPre gBase)
    (hgeB : gBase.shared.groupExit = none)
    (hntB : gBase.nextLtid = g.nextLtid)
    (hl_b : gBase.lthreads tid = some (os, ts)) (hrun : ts.status = .Running)
    (hrip : ts.rip = rip) (hfw : ts.futexWait = none) (hrb : x86RegsOfThread ts = rb)
    (hvec : ts.vecHi = VecHiFile.empty) (hkm : ts.kmasks = KMaskRegFile.empty)
    (hwokenB : ∀ wt ∈ woken, ∃ wts uaddr, gBase.ms.threads wt = some wts ∧ wts.status = .Running ∧ wts.futexWait = some uaddr)
    (hms1 : { gBase.ms with threads := fun t => if t == os then some (ts.syscallRet retVal (ts.rip + 2#64) rcx' r11')
        else if t ∈ woken then (gBase.ms.threads t).map (fun wts => wakeThread wts (wRcx t) (wR11 t)) else gBase.ms.threads t } = ms1)
    (halw1 : always ms1 (tr ++ mtStepEffects prog g.ms os ms1))
    (hcompat : GhostStepCompat g (gBase.wakeThreads tid (ts.syscallRet retVal (ts.rip + 2#64) rcx' r11') woken wRcx wR11) tid)
    (hblk_eq : blockedRegsPool (Extra := Extra) g (g.nextTid - 1) = blockedRegsPool gBase (gBase.nextTid - 1))
    (hwk_eq : wokenRegsPool (Extra := Extra) gBase (gBase.wakeThreads tid (ts.syscallRet retVal (ts.rip + 2#64) rcx' r11') woken wRcx wR11) tid (gBase.nextTid - 1) =
      wokenRegsPool g (gBase.wakeThreads tid (ts.syscallRet retVal (ts.rip + 2#64) rcx' r11') woken wRcx wR11) tid (g.nextTid - 1))
    (hpost : iprop((£ 1 : X86MtIPropFor Extra) ∗ regsOwnAt tid (syscallRetRegs rb retVal rcx' r11') ∗ Q) ⊢ Post (.running (rip + 2#64))) :
    iprop(ownMtStateAuth (Extra := Extra) gBase ∗ ownSpawnAuth (mtIsMultiThreaded g) ∗
          blockedRegsPool g (g.nextTid - 1) ∗ (£ 1 : X86MtIPropFor Extra) ∗ regsOwnAt tid rb ∗ Q) ⊢
      |==> iprop(∃ g' : GhostMtState,
        ⌜g'.ms = ms1 ∧ GhostStepCompat g g' tid⌝ ∗
        MtStateInterpStop prog stop g' (tr ++ mtStepEffects prog g.ms os ms1) always cpuPre ∗
        Post (threadNext g' tid) ∗ wokenRegsPool g g' tid (g.nextTid - 1) ∗
        (if g'.nextTid > g.nextTid then threadCont childWp g' g.nextTid ⊤ else emp)) := by
  let parentTs := ts.syscallRet retVal (ts.rip + 2#64) rcx' r11'
  have hts_b : gBase.threads tid = some ts := GhostMtState.threads_eq_some_of_lthreads hl_b
  have hcoupledB := mtStateWf_coupled hwfB
  have hmsB_ts : gBase.ms.threads os = some ts := (hcoupledB.2.1 tid os ts hl_b hrun).2.2
  have hos_nw : os ∉ woken := fun h => by
    obtain ⟨wts, _, hwts, _, hwfw⟩ := hwokenB os h; rw [hmsB_ts] at hwts; cases hwts; rw [hfw] at hwfw; cases hwfw
  let g1 : GhostMtState := gBase.wakeThreads tid parentTs woken wRcx wR11
  have htid_wp_lt : (wakePrefix gBase woken wRcx wR11 (gBase.nextTid - 1)).lthreads tid = some (os, ts) := by
    rw [wakePrefix_lthreads]; have ⟨hlo, hlt⟩ := mtStateWf_tid_bounds hwfB hts_b
    have h1 : 1 ≤ tid := hlo
    simp only [h1, Nat.le_sub_one_of_lt hlt, and_self, ↓reduceIte, hl_b]
    exact ite_eq_right (fun hc => absurd hc.2 hos_nw)
  have hg1_ms : g1.ms = ms1 := (GhostMtState.wakeThreads_ms_of_some hl_b).trans hms1
  have hg1_eq : (wakePrefix gBase woken wRcx wR11 (gBase.nextTid - 1)).setThread tid parentTs = g1 := by
    apply GhostMtState.ext
    · rw [GhostMtState.setThread_ms_of_some htid_wp_lt, GhostMtState.wakeThreads_ms_of_some hl_b]
      apply MtState.ext
      · exact wakePrefix_shared ..
      · funext t; simp only [MtState.setThread]
        by_cases ht : t = os
        · simp [ht]
        · rw [beq_false_of_ne ht]; simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hm : t ∈ woken
          · obtain ⟨wts, _, hwts, hwrun, _⟩ := hwokenB t hm
            obtain ⟨lt, hlt_l⟩ := hcoupledB.2.2.2 t wts hwts hwrun
            have ⟨hlo, hlt⟩ := mtStateWf_tid_bounds hwfB (GhostMtState.threads_eq_some_of_lthreads hlt_l)
            rw [wakePrefix_ms_threads_mem hcoupledB (gBase.nextTid - 1) t ⟨lt, wts, hlo, Nat.le_sub_one_of_lt hlt, hlt_l, hwrun, hm⟩,
              ite_eq_left_of_eq_true _ _ (eq_true hm)]; rfl
          · rw [wakePrefix_ms_threads_not_mem (gBase.nextTid - 1) t (fun ⟨_, _, _, _, _, _, hmem⟩ => hm hmem),
              ite_eq_right (fun hmem => hm hmem)]
    · funext t
      rw [GhostMtState.setThread_lthreads_of_some htid_wp_lt, GhostMtState.wakeThreads_lthreads_of_some hl_b]
      by_cases ht : t = tid
      · simp [ht]
      · rw [beq_false_of_ne ht]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [wakePrefix_lthreads]
        cases hlt_t : gBase.lthreads t with
        | none => split <;> simp
        | some p =>
          rcases p with ⟨os0, wts⟩
          have ⟨hlo, hlt⟩ := mtStateWf_tid_bounds hwfB (GhostMtState.threads_eq_some_of_lthreads hlt_t)
          have h1 : 1 ≤ t := hlo
          simp only [h1, Nat.le_sub_one_of_lt hlt, and_self, ↓reduceIte]; rfl
    · rw [GhostMtState.setThread_nextLtid, wakePrefix_nextLtid, GhostMtState.wakeThreads_nextLtid]
  have hwf1 : MtStateWf cpuPre g1 := by
    have ⟨hlo, hlt⟩ := mtStateWf_tid_bounds hwfB hts_b
    have h0_none : gBase.lthreads 0 = none := GhostMtState.lthreads_eq_none_iff_threads_eq_none.mpr hwfB.2.2.1
    have hg1_sh : g1.shared = gBase.shared := GhostMtState.wakeThreads_shared ..
    have hg1_nt : g1.nextTid = gBase.nextTid := GhostMtState.wakeThreads_nextTid ..
    refine ⟨by rw [hg1_sh]; exact hwfB.1, by rw [hg1_nt]; exact hwfB.2.1, ?_, fun t ht => ?_, fun t t0 ht0 hnr' => ?_, fun t t0 ht0 hr => ?_,
      by rw [hg1_sh]; exact hwfB.2.2.2.2.2.2.1, ⟨by rw [hg1_sh]; exact hwfB.2.2.2.2.2.2.2.1.1, fun t t0 ht0 => ?_⟩,
      by rw [hg1_sh]; exact hwfB.2.2.2.2.2.2.2.2.1, fun _ => ⟨tid, parentTs, by unfold GhostMtState.threads; rw [GhostMtState.wakeThreads_lthreads_of_some hl_b]; simp, hrun⟩,
      ghostMtCoupled_wakeThreads hcoupledB hl_b hrun hos_nw⟩
    · unfold GhostMtState.threads; rw [GhostMtState.wakeThreads_lthreads_of_some hl_b]
      simp [Nat.ne_of_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one hlo), h0_none]
    · rw [hg1_nt] at ht
      unfold GhostMtState.threads; rw [GhostMtState.wakeThreads_lthreads_of_some hl_b]
      have ht_none : gBase.lthreads t = none := GhostMtState.lthreads_eq_none_iff_threads_eq_none.mpr (hwfB.2.2.2.1 t ht)
      simp [Nat.ne_of_gt (Nat.lt_of_lt_of_le hlt ht), ht_none]
    · unfold GhostMtState.threads at ht0; rw [GhostMtState.wakeThreads_lthreads_of_some hl_b] at ht0
      by_cases ht : t = tid
      · subst t; simp at ht0; subst ht0; exact absurd hrun hnr'
      · rw [beq_false_of_ne ht] at ht0; simp only [Bool.false_eq_true, ↓reduceIte] at ht0
        cases hlt_t : gBase.lthreads t with
        | none => rw [hlt_t] at ht0; cases ht0
        | some p =>
          rcases p with ⟨os0, wts⟩; simp only [hlt_t] at ht0
          by_cases hw : wts.status = .Running ∧ os0 ∈ woken
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hw)] at ht0; simp only [Option.map_some, Option.some.injEq] at ht0; subst ht0; exact absurd hw.1 hnr'
          · rw [ite_eq_right (fun hc => absurd hc hw)] at ht0; simp only [Option.map_some, Option.some.injEq] at ht0; subst ht0
            exact hwfB.2.2.2.2.1 t wts (GhostMtState.threads_eq_some_of_lthreads hlt_t) hnr'
    · unfold GhostMtState.threads at ht0; rw [GhostMtState.wakeThreads_lthreads_of_some hl_b] at ht0
      by_cases ht : t = tid
      · subst t; simp at ht0; subst ht0; exact ⟨hvec, hkm⟩
      · rw [beq_false_of_ne ht] at ht0; simp only [Bool.false_eq_true, ↓reduceIte] at ht0
        cases hlt_t : gBase.lthreads t with
        | none => rw [hlt_t] at ht0; cases ht0
        | some p =>
          rcases p with ⟨os0, wts⟩; simp only [hlt_t] at ht0
          by_cases hw : wts.status = .Running ∧ os0 ∈ woken
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hw)] at ht0; simp only [Option.map_some, Option.some.injEq] at ht0; subst ht0
            exact hwfB.2.2.2.2.2.1 t wts (GhostMtState.threads_eq_some_of_lthreads hlt_t) hw.1
          · rw [ite_eq_right (fun hc => absurd hc hw)] at ht0; simp only [Option.map_some, Option.some.injEq] at ht0; subst ht0
            exact hwfB.2.2.2.2.2.1 t wts (GhostMtState.threads_eq_some_of_lthreads hlt_t) hr
    · unfold GhostMtState.threads at ht0; rw [GhostMtState.wakeThreads_lthreads_of_some hl_b] at ht0
      by_cases ht : t = tid
      · subst t; simp at ht0; subst ht0; exact hwfB.2.2.2.2.2.2.2.1.2 tid ts hts_b
      · rw [beq_false_of_ne ht] at ht0; simp only [Bool.false_eq_true, ↓reduceIte] at ht0
        cases hlt_t : gBase.lthreads t with
        | none => rw [hlt_t] at ht0; cases ht0
        | some p =>
          rcases p with ⟨os0, wts⟩; simp only [hlt_t] at ht0
          by_cases hw : wts.status = .Running ∧ os0 ∈ woken
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hw)] at ht0; simp only [Option.map_some, Option.some.injEq] at ht0; subst ht0
            exact hwfB.2.2.2.2.2.2.2.1.2 t wts (GhostMtState.threads_eq_some_of_lthreads hlt_t)
          · rw [ite_eq_right (fun hc => absurd hc hw)] at ht0; simp only [Option.map_some, Option.some.injEq] at ht0; subst ht0
            exact hwfB.2.2.2.2.2.2.2.1.2 t wts (GhostMtState.threads_eq_some_of_lthreads hlt_t)
  have hts_wp : (wakePrefix gBase woken wRcx wR11 (gBase.nextTid - 1)).threads tid = some ts :=
    GhostMtState.threads_eq_some_of_lthreads htid_wp_lt
  rw [hblk_eq]
  refine bupd_step (wakePrefix_bupd (parentTs := parentTs) (wRcx := wRcx) (wR11 := wR11) hwfB hl_b hfw hfw hwokenB (gBase.nextTid - 1))
    (R := iprop((£ 1 : X86MtIPropFor Extra) ∗ regsOwnAt tid rb ∗ ownSpawnAuth (mtIsMultiThreaded g) ∗ Q)) (entails_of_eq (by ac_rfl)) ?_
  refine bupd_step (regsOwnAt_update (wakePrefix gBase woken wRcx wR11 (gBase.nextTid - 1)) tid ts parentTs rb
      (syscallRetRegs rb retVal rcx' r11') hts_wp (by rw [x86RegsOfThread_syscallRet, hrb]) hvec hkm rfl rfl rfl rfl rfl (hwfB.2.2.2.2.2.2.2.1.2 tid ts hts_b))
    (R := iprop((£ 1 : X86MtIPropFor Extra) ∗ blockedRegsPool g1 (gBase.nextTid - 1) ∗ wokenRegsPool gBase g1 tid (gBase.nextTid - 1) ∗ ownSpawnAuth (mtIsMultiThreaded g) ∗ Q))
    (entails_of_eq (by ac_rfl)) ?_
  rw [hg1_eq, hwk_eq]; refine Iris.BI.Entails.trans ?_ Iris.BIUpdate.intro
  have hg1_ge : g1.shared.groupExit = none := by rw [GhostMtState.wakeThreads_shared]; exact hgeB
  have halw1' : always g1.ms (tr ++ mtStepEffects prog g.ms os ms1) := hg1_ms.symm ▸ halw1
  have hsi1 := mtStateInterpStop_intro (Extra := Extra) (prog := prog) (stop := stop) (always := always) (cpuPre := cpuPre)
    (tr := tr ++ mtStepEffects prog g.ms os ms1) hwf1 halw1' (Or.inl ((mtStateWf_procStatus_running_iff hwf1).mpr hg1_ge))
  rw [hg1_ge, show mtIsMultiThreaded g1 = mtIsMultiThreaded g by simp [mtIsMultiThreaded, g1, GhostMtState.nextTid, hntB],
    show g1.nextTid = gBase.nextTid from GhostMtState.wakeThreads_nextTid ..] at hsi1
  simp only [Option.isNone_none, ↓reduceIte] at hsi1
  have htn1 : threadNext g1 tid = .running (rip + 2#64) := by
    rw [threadNext_eq]; unfold GhostMtState.threads; rw [GhostMtState.wakeThreads_lthreads_of_some hl_b]
    simp [g1, hgeB, parentTs, ThreadState.syscallRet, hrip, hrun, hfw, execStatus_beq_running]
  have hemp : iprop(if g1.nextTid > g.nextTid then threadCont childWp g1 g.nextTid ⊤ else emp) = iprop(emp) :=
    ite_eq_right (fun hc => absurd hc (by simp [g1, GhostMtState.nextTid, hntB]))
  have hbody : iprop((ownMtStateAuth (Extra := Extra) g1 ∗ ownSpawnAuth (mtIsMultiThreaded g) ∗ blockedRegsPool g1 (gBase.nextTid - 1)) ∗
      ((£ 1 : X86MtIPropFor Extra) ∗ regsOwnAt tid (syscallRetRegs rb retVal rcx' r11') ∗ Q) ∗
      wokenRegsPool g g1 tid (g.nextTid - 1)) ⊢
      iprop(MtStateInterpStop prog stop g1 (tr ++ mtStepEffects prog g.ms os ms1) always cpuPre ∗
        Post (threadNext g1 tid) ∗ wokenRegsPool g g1 tid (g.nextTid - 1) ∗
        (if g1.nextTid > g.nextTid then threadCont childWp g1 g.nextTid ⊤ else emp)) := by
    rw [htn1, hemp]; exact Iris.BI.sep_mono hsi1 (Iris.BI.sep_mono hpost Iris.BI.sep_emp.mpr)
  refine (entails_of_eq (Q := iprop((ownMtStateAuth g1 ∗ ownSpawnAuth (mtIsMultiThreaded g) ∗ blockedRegsPool g1 (gBase.nextTid - 1)) ∗
    ((£ 1 : X86MtIPropFor Extra) ∗ regsOwnAt tid (syscallRetRegs rb retVal rcx' r11') ∗ Q) ∗
    wokenRegsPool g g1 tid (g.nextTid - 1))) (by ac_rfl)).trans ?_
  have hp1 : g1.ms = ms1 ∧ GhostStepCompat g g1 tid := ⟨hg1_ms, hcompat⟩
  exact (hbody.trans (sep_pure_intro_l hp1 .rfl)).trans (Iris.BI.exists_intro (Ψ := fun g' =>
    iprop(⌜g'.ms = ms1 ∧ GhostStepCompat g g' tid⌝ ∗
      MtStateInterpStop prog stop g' (tr ++ mtStepEffects prog g.ms os ms1) always cpuPre ∗
      Post (threadNext g' tid) ∗ wokenRegsPool g g' tid (g.nextTid - 1) ∗
      (if g'.nextTid > g.nextTid then threadCont childWp g' g.nextTid ⊤ else emp))) g1)

private theorem finish_wake_threads [AlwaysSyscallPreserved always] {g gBase : GhostMtState} {tr : List X86.Effect}
    {os : Tid} {ts : ThreadState} {woken : List Tid} {wRcx wR11 : Tid → BitVec 64}
    {retVal rcx' r11' : BitVec 64} {Post : ThreadNext → X86MtIPropFor Extra} {Q : X86MtIPropFor Extra}
    (hwf : MtStateWf cpuPre g) (hwfB : MtStateWf cpuPre gBase) (halw : always g.ms tr)
    (hge : g.shared.groupExit = none) (hgeB : gBase.shared.groupExit = none)
    (hlB : gBase.lthreads = g.lthreads) (hntB : gBase.nextLtid = g.nextLtid)
    (hmsB_th : gBase.ms.threads = g.ms.threads)
    (hl : g.lthreads tid = some (os, ts)) (hrun : ts.status = .Running)
    (hrip : ts.rip = rip) (hfw : ts.futexWait = none) (hrb : x86RegsOfThread ts = rb)
    (hvec : ts.vecHi = VecHiFile.empty) (hkm : ts.kmasks = KMaskRegFile.empty)
    (hwoken : ∀ wt ∈ woken, ∃ wts uaddr, g.ms.threads wt = some wts ∧ wts.status = .Running ∧ wts.futexWait = some uaddr)
    (hpost : iprop((£ 1 : X86MtIPropFor Extra) ∗ regsOwnAt tid (syscallRetRegs rb retVal rcx' r11') ∗ Q) ⊢ Post (.running (rip + 2#64))) :
    let parentTs := ts.syscallRet retVal (ts.rip + 2#64) rcx' r11'
    let ms1 : MtState := { gBase.ms with threads := fun t => if t == os then some parentTs
      else if t ∈ woken then (g.ms.threads t).map (fun wts => wakeThread wts (wRcx t) (wR11 t)) else g.ms.threads t }
    iprop(ownMtStateAuth (Extra := Extra) gBase ∗ ownSpawnAuth (mtIsMultiThreaded g) ∗
          blockedRegsPool g (g.nextTid - 1) ∗ (£ 1 : X86MtIPropFor Extra) ∗ regsOwnAt tid rb ∗ Q) ⊢
      |==> iprop(∃ g' : GhostMtState,
        ⌜g'.ms = ms1 ∧ GhostStepCompat g g' tid⌝ ∗
        MtStateInterpStop prog stop g' (tr ++ mtStepEffects prog g.ms os ms1) always cpuPre ∗
        Post (threadNext g' tid) ∗ wokenRegsPool g g' tid (g.nextTid - 1) ∗
        (if g'.nextTid > g.nextTid then threadCont childWp g' g.nextTid ⊤ else emp)) := by
  intro parentTs ms1
  have hl_b : gBase.lthreads tid = some (os, ts) := hlB ▸ hl
  have hcoupled := mtStateWf_coupled hwf
  have hms_ts : g.ms.threads os = some ts := (hcoupled.2.1 tid os ts hl hrun).2.2
  have hwokenB : ∀ wt ∈ woken, ∃ wts uaddr, gBase.ms.threads wt = some wts ∧ wts.status = .Running ∧ wts.futexWait = some uaddr := by
    rw [hmsB_th]; exact hwoken
  have hms1_eq : ({ gBase.ms with threads := fun t => if t == os then some parentTs
      else if t ∈ woken then (gBase.ms.threads t).map (fun wts => wakeThread wts (wRcx t) (wR11 t)) else gBase.ms.threads t } : MtState) = ms1 := by
    simp only [ms1, hmsB_th]
  have halw1 : always ms1 (tr ++ mtStepEffects prog g.ms os ms1) := AlwaysSyscallPreserved.preserved halw
    (fun _ => ⟨hge, fun mts hmts hr => by
      simp only [ms1]
      by_cases hm : mainTid = os
      · subst hm; exact ⟨parentTs, by simp, hrun⟩
      · by_cases hw : mainTid ∈ woken
        · exact ⟨wakeThread mts (wRcx mainTid) (wR11 mainTid), by simp [hm, hw, hmts], hr⟩
        · exact ⟨mts, by simp [hm, hw, hmts], hr⟩⟩)
    (fun t t0 _ ht0 => by
      simp only [ms1] at ht0
      by_cases ht : t = os
      · subst t; simp at ht0; subst ht0; exact Or.inr ⟨ts, hms_ts, rfl⟩
      · by_cases hw : t ∈ woken
        · obtain ⟨wts, _, hwts, _, _⟩ := hwoken t hw; simp [ht, hw, hwts] at ht0; subst ht0; exact Or.inr ⟨wts, hwts, rfl⟩
        · simp [ht, hw] at ht0; exact Or.inr ⟨t0, ht0, rfl⟩)
  have hcompat : GhostStepCompat g (gBase.wakeThreads tid parentTs woken wRcx wR11) tid := by
    refine ⟨Or.inl (by rw [GhostMtState.wakeThreads_nextLtid, hntB]), fun t hne _ => ?_⟩
    unfold GhostMtState.threads; rw [GhostMtState.wakeThreads_lthreads_of_some hl_b, beq_false_of_ne hne]
    simp only [Bool.false_eq_true, ↓reduceIte, hlB]
    cases hlt : g.lthreads t with
    | none => exact Or.inl rfl
    | some p =>
      rcases p with ⟨os0, wts⟩; dsimp only
      by_cases hw : wts.status = .Running ∧ os0 ∈ woken
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hw)]
        have hms_os0 : g.ms.threads os0 = some wts := (hcoupled.2.1 t os0 wts hlt hw.1).2.2
        obtain ⟨wts', u0, hwts', _, hwfw'⟩ := hwoken os0 hw.2
        rw [hms_os0] at hwts'; cases hwts'
        exact Or.inr (Or.inl ⟨wts, u0, wRcx os0, wR11 os0, rfl, hw.1, hwfw', rfl⟩)
      · rw [ite_eq_right (fun hc => absurd hc hw)]; exact Or.inl rfl
  have hblk_eq : blockedRegsPool (Extra := Extra) g (g.nextTid - 1) = blockedRegsPool gBase (gBase.nextTid - 1) := by
    rw [show gBase.nextTid = g.nextTid from hntB]
    refine blockedRegsPool_congr fun t _ _ => ?_
    rw [blockedRegOfThread_eq, blockedRegOfThread_eq]; unfold GhostMtState.threads; rw [hlB]
  have hwk_eq : wokenRegsPool (Extra := Extra) gBase (gBase.wakeThreads tid parentTs woken wRcx wR11) tid (gBase.nextTid - 1) =
      wokenRegsPool g (gBase.wakeThreads tid parentTs woken wRcx wR11) tid (g.nextTid - 1) := by
    rw [show gBase.nextTid = g.nextTid from hntB]
    refine wokenRegsPool_congr_left fun t _ _ => ?_
    unfold GhostMtState.threads; rw [hlB]
  exact finish_wake_on_base (prog := prog) (stop := stop) (childWp := childWp)
    (g := g) (gBase := gBase) (tr := tr) (woken := woken) (wRcx := wRcx) (wR11 := wR11)
    (retVal := retVal) (rcx' := rcx') (r11' := r11') (ms1 := ms1) (Post := Post) (Q := Q)
    hwfB hgeB hntB hl_b hrun hrip hfw hrb hvec hkm hwokenB hms1_eq halw1 hcompat hblk_eq hwk_eq hpost

private theorem wpOneStep_futex_wake_core [AlwaysSyscallPreserved always] {uaddr : BitVec 64}
    (hthreads : prog.threading = .multiThread) (hext : prog.externAt? rip = none) (hnr : rb.readReg64 .rax = __NR_futex)
    (hop : rb.readReg32 .rsi = FUTEX_WAKE_PRIVATE ∨ rb.readReg32 .rsi = FUTEX_WAKE_BITSET_PRIVATE)
    (hval3 : rb.readReg32 .rsi = FUTEX_WAKE_BITSET_PRIVATE → rb.readReg32 .r9 ≠ 0#32)
    (huaddr : rb.readReg64 .rdi = uaddr)
    (huaddr_align : uaddr.toNat % 4 = 0) (huaddr_va : uaddr.toNat + 4 ≤ X86_USER_VA_LIMIT.toNat) :
    let maxWake : Nat := if (rb.readReg32 .rdx).toInt ≤ 0 then 1 else (rb.readReg32 .rdx).toNat
    iprop(codeBytes (Extra := Extra) rip syscallBytes ∗ regsOwnAt tid rb) ⊢
      wpOneStepStop prog stop childWp tid E rip
        (fun tn => iprop(⌜tn = .running (rip + 2#64)⌝ ∗ (£ 1 : X86MtIPropFor Extra) ∗
          ∃ (n : Nat) (rcx' r11' : BitVec 64), ⌜n ≤ maxWake⌝ ∗ regsOwnAt tid (syscallRetRegs rb (BitVec.ofNat 64 n) rcx' r11'))) always cpuPre := by
  intro maxWake
  refine (Iris.BI.sep_emp.mpr.trans (entails_of_eq (by ac_rfl))).trans
    (wpOneStep_svc_intro (P := iprop(emp)) hext fun g tr os ts hwf halw hge hl hrun hrip hfw hrb hvec hkm _ => ?_)
  let wakeBitset : BitVec 32 :=
    if rb.readReg32 .rsi = FUTEX_WAKE_BITSET_PRIVATE then rb.readReg32 .r9 else FUTEX_BITSET_MATCH_ANY
  have hsvc_iff : ∀ ms', MtSvcStep prog g.ms os ts 2 ms' ↔
      ∃ (rcx' r11' : BitVec 64) (woken : List Tid) (wRcx wR11 : Tid → BitVec 64),
        woken.Nodup ∧ woken.length ≤ maxWake ∧
        (∀ wt ∈ woken, ∃ wts, g.ms.threads wt = some wts ∧ wts.status = .Running ∧
          wts.futexWait = some uaddr ∧ wts.futexPrivate = true ∧ (wts.futexBitset &&& wakeBitset) ≠ 0#32) ∧
        ms' = { g.ms with threads := fun t => if t == os then some (ts.syscallRet (BitVec.ofNat 64 woken.length) (ts.rip + 2#64) rcx' r11')
          else if t ∈ woken then (g.ms.threads t).map (fun wts => wakeThread wts (wRcx t) (wR11 t)) else g.ms.threads t } := fun ms' => by
    unfold MtSvcStep MtFutexStep
    rcases hop with hop | hop
    · have hne_bs : ¬ (rb.readReg32 .rsi = FUTEX_WAKE_BITSET_PRIVATE) := by rw [hop]; decide
      simp only [hthreads, (readReg64_of_x86Regs hrb .rax).trans hnr, (readReg64_of_x86Regs hrb .rdi).trans huaddr,
        show ((g.ms.toThreadSingle ts).readReg64 .rsi).truncate 32 = FUTEX_WAKE_PRIVATE from (congrArg (·.truncate 32) (readReg64_of_x86Regs hrb .rsi)).trans hop,
        show ((g.ms.toThreadSingle ts).readReg64 .rdx).truncate 32 = rb.readReg32 .rdx from congrArg (·.truncate 32) (readReg64_of_x86Regs hrb .rdx),
        show (__NR_futex == __NR_clone) = false from by decide, show (__NR_futex == __NR_exit) = false from by decide,
        show (__NR_futex == __NR_exit_group) = false from by decide, show (__NR_futex == __NR_gettid) = false from by decide,
        show (__NR_futex == __NR_set_tid_address) = false from by decide, show (__NR_futex == __NR_sched_yield) = false from by decide,
        show (FUTEX_WAKE_PRIVATE &&& 0xffffff7f#32 == FUTEX_WAIT) = false from by decide,
        show (((FUTEX_WAKE_PRIVATE &&& 0xffffff7f#32) &&& 0xfffffeff#32) == FUTEX_WAIT_BITSET) = false from by decide,
        show (FUTEX_WAKE_PRIVATE &&& 0xffffff7f#32 == FUTEX_WAKE) = true from by decide,
        show (FUTEX_WAKE_PRIVATE &&& 0xffffff7f#32 == FUTEX_WAKE_BITSET) = false from by decide,
        show (FUTEX_WAKE_PRIVATE &&& FUTEX_PRIVATE_FLAG != 0#32) = true from by decide,
        futexKeyCheck_private_ok huaddr_align huaddr_va, wakeBitset, hne_bs,
        beq_self_eq_true, ↓reduceIte, Bool.true_or, Bool.false_or, Bool.false_and, Bool.false_eq_true]; rfl
    · have hnz : (rb.readReg32 .r9 == 0#32) = false := beq_false_of_ne (hval3 hop)
      simp only [hthreads, (readReg64_of_x86Regs hrb .rax).trans hnr, (readReg64_of_x86Regs hrb .rdi).trans huaddr,
        show ((g.ms.toThreadSingle ts).readReg64 .rsi).truncate 32 = FUTEX_WAKE_BITSET_PRIVATE from (congrArg (·.truncate 32) (readReg64_of_x86Regs hrb .rsi)).trans hop,
        show ((g.ms.toThreadSingle ts).readReg64 .rdx).truncate 32 = rb.readReg32 .rdx from congrArg (·.truncate 32) (readReg64_of_x86Regs hrb .rdx),
        show ((g.ms.toThreadSingle ts).readReg64 .r9).truncate 32 = rb.readReg32 .r9 from congrArg (·.truncate 32) (readReg64_of_x86Regs hrb .r9),
        show (__NR_futex == __NR_clone) = false from by decide, show (__NR_futex == __NR_exit) = false from by decide,
        show (__NR_futex == __NR_exit_group) = false from by decide, show (__NR_futex == __NR_gettid) = false from by decide,
        show (__NR_futex == __NR_set_tid_address) = false from by decide, show (__NR_futex == __NR_sched_yield) = false from by decide,
        show (FUTEX_WAKE_BITSET_PRIVATE &&& 0xffffff7f#32 == FUTEX_WAIT) = false from by decide,
        show (((FUTEX_WAKE_BITSET_PRIVATE &&& 0xffffff7f#32) &&& 0xfffffeff#32) == FUTEX_WAIT_BITSET) = false from by decide,
        show (FUTEX_WAKE_BITSET_PRIVATE &&& 0xffffff7f#32 == FUTEX_WAKE) = false from by decide,
        show (FUTEX_WAKE_BITSET_PRIVATE &&& 0xffffff7f#32 == FUTEX_WAKE_BITSET) = true from by decide,
        show (FUTEX_WAKE_BITSET_PRIVATE &&& FUTEX_PRIVATE_FLAG != 0#32) = true from by decide,
        futexKeyCheck_private_ok huaddr_align huaddr_va, wakeBitset, hop, hnz,
        beq_self_eq_true, ↓reduceIte, Bool.or_true, Bool.false_or, Bool.true_and, Bool.false_eq_true]; rfl
  refine sep_pure_intro_l ⟨_, (hsvc_iff _).mpr ⟨0#64, 0#64, [], fun _ => 0#64, fun _ => 0#64, List.nodup_nil, Nat.zero_le _, (fun _ h => by cases h), rfl⟩⟩
    (Iris.BI.forall_intro fun ms' => Iris.BI.wand_intro (Iris.BI.sep_comm.mp.trans (sep_pure_elim_l fun hsvc => Iris.BI.wand_intro ?_)))
  obtain ⟨rcx', r11', woken, wRcx, wR11, _, hwlen, hwoken, rfl⟩ := (hsvc_iff ms').mp hsvc
  refine (entails_of_eq (Q := iprop(ownMtStateAuth g ∗ ownSpawnAuth (mtIsMultiThreaded g) ∗
    blockedRegsPool g (g.nextTid - 1) ∗ (£ 1 : X86MtIPropFor Extra) ∗ regsOwnAt tid rb ∗ emp)) (by ac_rfl)).trans ?_
  refine finish_wake_threads (prog := prog) (stop := stop) (childWp := childWp)
    (g := g) (gBase := g) (woken := woken) (wRcx := wRcx) (wR11 := wR11)
    (retVal := BitVec.ofNat 64 woken.length) (rcx' := rcx') (r11' := r11') (Q := iprop(emp))
    (Post := fun tn => iprop(⌜tn = .running (rip + 2#64)⌝ ∗ (£ 1 : X86MtIPropFor Extra) ∗
      ∃ (n : Nat) (rcx' r11' : BitVec 64), ⌜n ≤ maxWake⌝ ∗ regsOwnAt tid (syscallRetRegs rb (BitVec.ofNat 64 n) rcx' r11')))
    hwf hwf halw hge hge rfl rfl rfl hl hrun hrip hfw hrb hvec hkm
    (fun wt hm => let ⟨wts, h1, h2, h3, _, _⟩ := hwoken wt hm; ⟨wts, uaddr, h1, h2, h3⟩) ?_
  exact sep_pure_intro_l rfl (Iris.BI.sep_mono .rfl
    (Iris.BI.sep_emp.mp.trans (ex3_intro woken.length rcx' r11' (sep_pure_intro_l hwlen .rfl))))

/-- Atomic `wpOneStepStop` rule for `FUTEX_WAKE_PRIVATE`: requires no memory ownership of `uaddr`. -/
theorem wpOneStep_futex_wake_private [AlwaysSyscallPreserved always] {uaddr : BitVec 64}
    (hthreads : prog.threading = .multiThread) (hext : prog.externAt? rip = none) (hnr : rb.readReg64 .rax = __NR_futex)
    (hop : rb.readReg32 .rsi = FUTEX_WAKE_PRIVATE) (huaddr : rb.readReg64 .rdi = uaddr)
    (huaddr_align : uaddr.toNat % 4 = 0) (huaddr_va : uaddr.toNat + 4 ≤ X86_USER_VA_LIMIT.toNat) :
    let maxWake : Nat := if (rb.readReg32 .rdx).toInt ≤ 0 then 1 else (rb.readReg32 .rdx).toNat
    iprop(codeBytes (Extra := Extra) rip syscallBytes ∗ regsOwnAt tid rb) ⊢
      wpOneStepStop prog stop childWp tid E rip
        (fun tn => iprop(⌜tn = .running (rip + 2#64)⌝ ∗ (£ 1 : X86MtIPropFor Extra) ∗
          ∃ (n : Nat) (rcx' r11' : BitVec 64), ⌜n ≤ maxWake⌝ ∗ regsOwnAt tid (syscallRetRegs rb (BitVec.ofNat 64 n) rcx' r11'))) always cpuPre :=
  wpOneStep_futex_wake_core hthreads hext hnr (Or.inl hop) (fun h => by rw [hop] at h; exact absurd h (by decide))
    huaddr huaddr_align huaddr_va

/-- CPS `wpStop` rule for `FUTEX_WAKE_PRIVATE`. -/
theorem wpStop_futex_wake_private [AlwaysSyscallPreserved always] {uaddr : BitVec 64} {R : X86MtIPropFor Extra}
    (hthreads : prog.threading = .multiThread) (hext : prog.externAt? rip = none) (hnr : rb.readReg64 .rax = __NR_futex)
    (hop : rb.readReg32 .rsi = FUTEX_WAKE_PRIVATE) (huaddr : rb.readReg64 .rdi = uaddr)
    (huaddr_align : uaddr.toNat % 4 = 0) (huaddr_va : uaddr.toNat + 4 ≤ X86_USER_VA_LIMIT.toNat)
    (hcont : ∀ (n : Nat) (rcx' r11' : BitVec 64), n ≤ (if (rb.readReg32 .rdx).toInt ≤ 0 then 1 else (rb.readReg32 .rdx).toNat) →
      iprop((£ 1 : X86MtIPropFor Extra) ∗ regsOwnAt tid (syscallRetRegs rb (BitVec.ofNat 64 n) rcx' r11') ∗ R) ⊢ wpStop prog stop tid E (rip + 2#64) always cpuPre) :
    iprop(codeBytes (Extra := Extra) rip syscallBytes ∗ regsOwnAt tid rb ∗ R) ⊢ wpStop prog stop tid E rip always cpuPre :=
  (entails_of_eq (by ac_rfl)).trans (wpStop_bind_running
    (wpOneStep_futex_wake_private hthreads hext hnr hop huaddr huaddr_align huaddr_va)
    ((entails_of_eq (Q := iprop(((£ 1 : X86MtIPropFor Extra) ∗ R) ∗
      ∃ (n : Nat) (rcx' r11' : BitVec 64), ⌜n ≤ (if (rb.readReg32 .rdx).toInt ≤ 0 then 1 else (rb.readReg32 .rdx).toNat)⌝ ∗
        regsOwnAt tid (syscallRetRegs rb (BitVec.ofNat 64 n) rcx' r11'))) (by ac_rfl)).trans
      (sep_exists_distrib_r.trans (Iris.BI.exists_elim fun n => ex2_elim_r fun rcx' r11' =>
        (entails_of_eq (Q := iprop(⌜n ≤ (if (rb.readReg32 .rdx).toInt ≤ 0 then 1 else (rb.readReg32 .rdx).toNat)⌝ ∗
          ((£ 1 : X86MtIPropFor Extra) ∗ regsOwnAt tid (syscallRetRegs rb (BitVec.ofNat 64 n) rcx' r11') ∗ R))) (by ac_rfl)).trans
          (sep_pure_elim_l fun hle => hcont n rcx' r11' hle)))))

/-- Atomic `wpOneStepStop` rule for `FUTEX_WAKE_BITSET_PRIVATE` with any non-zero 32-bit bitset
    mask (`R9.truncate 32 ≠ 0#32`): requires no memory ownership of `uaddr`. -/
theorem wpOneStep_futex_wake_bitset_private [AlwaysSyscallPreserved always] {uaddr : BitVec 64}
    (hthreads : prog.threading = .multiThread) (hext : prog.externAt? rip = none) (hnr : rb.readReg64 .rax = __NR_futex)
    (hop : rb.readReg32 .rsi = FUTEX_WAKE_BITSET_PRIVATE) (hval3 : rb.readReg32 .r9 ≠ 0#32)
    (huaddr : rb.readReg64 .rdi = uaddr)
    (huaddr_align : uaddr.toNat % 4 = 0) (huaddr_va : uaddr.toNat + 4 ≤ X86_USER_VA_LIMIT.toNat) :
    let maxWake : Nat := if (rb.readReg32 .rdx).toInt ≤ 0 then 1 else (rb.readReg32 .rdx).toNat
    iprop(codeBytes (Extra := Extra) rip syscallBytes ∗ regsOwnAt tid rb) ⊢
      wpOneStepStop prog stop childWp tid E rip
        (fun tn => iprop(⌜tn = .running (rip + 2#64)⌝ ∗ (£ 1 : X86MtIPropFor Extra) ∗
          ∃ (n : Nat) (rcx' r11' : BitVec 64), ⌜n ≤ maxWake⌝ ∗ regsOwnAt tid (syscallRetRegs rb (BitVec.ofNat 64 n) rcx' r11'))) always cpuPre :=
  wpOneStep_futex_wake_core hthreads hext hnr (Or.inr hop) (fun _ => hval3) huaddr huaddr_align huaddr_va

/-- CPS `wpStop` rule for `FUTEX_WAKE_BITSET_PRIVATE` with any non-zero 32-bit bitset mask. -/
theorem wpStop_futex_wake_bitset_private [AlwaysSyscallPreserved always] {uaddr : BitVec 64} {R : X86MtIPropFor Extra}
    (hthreads : prog.threading = .multiThread) (hext : prog.externAt? rip = none) (hnr : rb.readReg64 .rax = __NR_futex)
    (hop : rb.readReg32 .rsi = FUTEX_WAKE_BITSET_PRIVATE) (hval3 : rb.readReg32 .r9 ≠ 0#32)
    (huaddr : rb.readReg64 .rdi = uaddr)
    (huaddr_align : uaddr.toNat % 4 = 0) (huaddr_va : uaddr.toNat + 4 ≤ X86_USER_VA_LIMIT.toNat)
    (hcont : ∀ (n : Nat) (rcx' r11' : BitVec 64), n ≤ (if (rb.readReg32 .rdx).toInt ≤ 0 then 1 else (rb.readReg32 .rdx).toNat) →
      iprop((£ 1 : X86MtIPropFor Extra) ∗ regsOwnAt tid (syscallRetRegs rb (BitVec.ofNat 64 n) rcx' r11') ∗ R) ⊢ wpStop prog stop tid E (rip + 2#64) always cpuPre) :
    iprop(codeBytes (Extra := Extra) rip syscallBytes ∗ regsOwnAt tid rb ∗ R) ⊢ wpStop prog stop tid E rip always cpuPre :=
  (entails_of_eq (by ac_rfl)).trans (wpStop_bind_running
    (wpOneStep_futex_wake_bitset_private hthreads hext hnr hop hval3 huaddr huaddr_align huaddr_va)
    ((entails_of_eq (Q := iprop(((£ 1 : X86MtIPropFor Extra) ∗ R) ∗
      ∃ (n : Nat) (rcx' r11' : BitVec 64), ⌜n ≤ (if (rb.readReg32 .rdx).toInt ≤ 0 then 1 else (rb.readReg32 .rdx).toNat)⌝ ∗
        regsOwnAt tid (syscallRetRegs rb (BitVec.ofNat 64 n) rcx' r11'))) (by ac_rfl)).trans
      (sep_exists_distrib_r.trans (Iris.BI.exists_elim fun n => ex2_elim_r fun rcx' r11' =>
        (entails_of_eq (Q := iprop(⌜n ≤ (if (rb.readReg32 .rdx).toInt ≤ 0 then 1 else (rb.readReg32 .rdx).toNat)⌝ ∗
          ((£ 1 : X86MtIPropFor Extra) ∗ regsOwnAt tid (syscallRetRegs rb (BitVec.ofNat 64 n) rcx' r11') ∗ R))) (by ac_rfl)).trans
          (sep_pure_elim_l fun hle => hcont n rcx' r11' hle)))))

private def requeueThread (rts : ThreadState) (uaddr2 : BitVec 64) : ThreadState :=
  { rts with futexWait := some uaddr2 }

private def requeueThreads (g : GhostMtState) (requeued : List Tid) (uaddr2 : BitVec 64) : GhostMtState where
  ms := { g.ms with threads := fun t =>
    if t ∈ requeued then (g.ms.threads t).map (fun rts => requeueThread rts uaddr2) else g.ms.threads t }
  lthreads := fun t =>
    match g.lthreads t with
    | some (os0, rts) =>
      if rts.status = .Running ∧ os0 ∈ requeued then some (os0, requeueThread rts uaddr2)
      else some (os0, rts)
    | none => none
  nextLtid := g.nextLtid

private theorem mtStateAuth_requeueThreads (g : GhostMtState) (requeued : List Tid) (uaddr2 : BitVec 64) :
    ownMtStateAuth (Extra := Extra) g ⊢ |==> ownMtStateAuth (requeueThreads g requeued uaddr2) := by
  have hupd : iprop(ownMtStateAuth (Extra := Extra) g ∗ ownMtFrag {}) ⊢
      |==> iprop(ownMtStateAuth (requeueThreads g requeued uaddr2) ∗ ownMtFrag {}) := by
    refine ownMtStateAuth_frag_update fun frame hrel => ?_
    have hos_eq : (requeueThreads g requeued uaddr2).toLinuxOsState = g.toLinuxOsState := by
      unfold GhostMtState.toLinuxOsState MtState.toLinuxOsState AsmCore.Process.toLinuxOsState requeueThreads
      dsimp only
      by_cases hm : mainTid ∈ requeued
      · simp only [hm, ↓reduceIte]; cases g.ms.threads mainTid <;> rfl
      · simp [hm]
    refine ⟨hrel.1, ⟨hrel.2.1.1, fun t ts' hts' => ?_⟩, fun t hne => ?_, hrel.2.2.2.1, hos_eq ▸ hrel.2.2.2.2⟩
    · unfold GhostMtState.threads requeueThreads at hts'; dsimp only at hts'
      cases hlt : g.lthreads t with
      | none => rw [hlt] at hts'; cases hts'
      | some p =>
        rcases p with ⟨os0, rts⟩; simp only [hlt] at hts'
        by_cases hr : rts.status = .Running ∧ os0 ∈ requeued
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hr)] at hts'; simp only [Option.map_some, Option.some.injEq] at hts'; subst hts'
          exact hrel.2.1.2 t rts (GhostMtState.threads_eq_some_of_lthreads hlt)
        · rw [ite_eq_right (fun hc => absurd hc hr)] at hts'; simp only [Option.map_some, Option.some.injEq] at hts'; subst hts'
          exact hrel.2.1.2 t rts (GhostMtState.threads_eq_some_of_lthreads hlt)
    · obtain ⟨ts, hts, hcpu⟩ := hrel.2.2.1 t hne
      obtain ⟨os0, hlt⟩ := GhostMtState.threads_eq_some_iff.mp hts
      by_cases hr : ts.status = .Running ∧ os0 ∈ requeued
      · exact ⟨requeueThread ts uaddr2, by unfold GhostMtState.threads requeueThreads; simp [hlt, hr], hcpu⟩
      · exact ⟨ts, by unfold GhostMtState.threads requeueThreads; simp [hlt, hr], hcpu⟩
  rw [ownMtFrag_unit] at hupd
  exact Iris.BI.sep_emp.mpr.trans (hupd.trans (Iris.BIUpdate.mono Iris.BI.sep_emp.mp))

private theorem ghostMtCoupled_requeueThreads {g : GhostMtState} {requeued : List Tid} {uaddr2 : BitVec 64}
    (hc : GhostMtCoupled g) : GhostMtCoupled (requeueThreads g requeued uaddr2) := by
  refine ⟨fun lt os0 ts' h => ?_, fun lt os0 ts' h hr' => ?_, fun lt1 lt2 os0 ts1 ts2 h1 hr1 h2 hr2 => ?_, fun os0 ts' h hr' => ?_⟩
  · unfold requeueThreads at h; dsimp only at h
    cases hlt : g.lthreads lt with
    | none => rw [hlt] at h; cases h
    | some p =>
      rcases p with ⟨os1, rts⟩; simp only [hlt] at h
      by_cases hr : rts.status = .Running ∧ os1 ∈ requeued
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hr)] at h; cases h; exact hc.1 lt os0 rts hlt
      · rw [ite_eq_right (fun hc' => absurd hc' hr)] at h; cases h; exact hc.1 lt os0 ts' hlt
  · unfold requeueThreads at h ⊢; dsimp only at h ⊢
    cases hlt : g.lthreads lt with
    | none => rw [hlt] at h; cases h
    | some p =>
      rcases p with ⟨os1, rts⟩; simp only [hlt] at h
      by_cases hr : rts.status = .Running ∧ os1 ∈ requeued
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hr)] at h; cases h
        obtain ⟨h1, h2, hms⟩ := hc.2.1 lt os0 rts hlt hr.1
        exact ⟨h1, h2, by simp [hr.2, hms]⟩
      · rw [ite_eq_right (fun hc' => absurd hc' hr)] at h; cases h
        have hnr : os0 ∉ requeued := fun hm => hr ⟨hr', hm⟩
        obtain ⟨h1, h2, hms⟩ := hc.2.1 lt os0 ts' hlt hr'
        exact ⟨h1, h2, by simp [hnr, hms]⟩
  · unfold requeueThreads at h1 h2; dsimp only at h1 h2
    have extract : ∀ lt os0 ts', (match g.lthreads lt with
        | some (os1, rts) => if rts.status = .Running ∧ os1 ∈ requeued then some (os1, requeueThread rts uaddr2) else some (os1, rts)
        | none => none) = some (os0, ts') → ts'.status = .Running → ∃ rts, g.lthreads lt = some (os0, rts) ∧ rts.status = .Running := by
      intro lt os0 ts' hm hr'
      cases hlt : g.lthreads lt with
      | none => rw [hlt] at hm; cases hm
      | some p =>
        rcases p with ⟨os1, rts⟩; simp only [hlt] at hm
        by_cases hr : rts.status = .Running ∧ os1 ∈ requeued
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hr)] at hm
          simp only [Option.some.injEq, Prod.mk.injEq] at hm
          exact ⟨rts, by rw [hm.1], hr.1⟩
        · rw [ite_eq_right (fun hc' => absurd hc' hr)] at hm
          simp only [Option.some.injEq, Prod.mk.injEq] at hm
          exact ⟨rts, by rw [hm.1], hm.2 ▸ hr'⟩
    obtain ⟨rts1, hlt1, hrun1⟩ := extract lt1 os0 ts1 h1 hr1
    obtain ⟨rts2, hlt2, hrun2⟩ := extract lt2 os0 ts2 h2 hr2
    exact hc.2.2.1 lt1 lt2 os0 rts1 rts2 hlt1 hrun1 hlt2 hrun2
  · unfold requeueThreads at h ⊢; dsimp only at h ⊢
    by_cases hm : os0 ∈ requeued
    · simp only [hm, ↓reduceIte] at h
      cases hms : g.ms.threads os0 with
      | none => rw [hms] at h; cases h
      | some rts =>
        rw [hms] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
        have hrun : rts.status = .Running := hr'
        obtain ⟨lt, hlt⟩ := hc.2.2.2 os0 rts hms hrun
        exact ⟨lt, by simp [hlt, hrun, hm]⟩
    · simp only [hm, ↓reduceIte] at h
      obtain ⟨lt, hlt⟩ := hc.2.2.2 os0 ts' h hr'
      exact ⟨lt, by simp [hlt, hm]⟩

private theorem mtStateWf_requeueThreads {g : GhostMtState} {requeued : List Tid} {uaddr2 : BitVec 64}
    (hwf : MtStateWf cpuPre g) : MtStateWf cpuPre (requeueThreads g requeued uaddr2) := by
  have h0_none : g.lthreads 0 = none := GhostMtState.lthreads_eq_none_iff_threads_eq_none.mpr hwf.2.2.1
  refine ⟨hwf.1, hwf.2.1, by unfold GhostMtState.threads requeueThreads; simp [h0_none],
    fun t ht => by
      have ht_none : g.lthreads t = none := GhostMtState.lthreads_eq_none_iff_threads_eq_none.mpr (hwf.2.2.2.1 t ht)
      unfold GhostMtState.threads requeueThreads; simp [ht_none],
    fun t t0 ht0 hnr => ?_, fun t t0 ht0 hr => ?_, hwf.2.2.2.2.2.2.1,
    ⟨hwf.2.2.2.2.2.2.2.1.1, fun t t0 ht0 => ?_⟩, hwf.2.2.2.2.2.2.2.2.1, fun hge => ?_,
    ghostMtCoupled_requeueThreads (mtStateWf_coupled hwf)⟩
  · unfold GhostMtState.threads requeueThreads at ht0; dsimp only at ht0
    cases hlt : g.lthreads t with
    | none => rw [hlt] at ht0; cases ht0
    | some p =>
      rcases p with ⟨os0, rts⟩; simp only [hlt] at ht0
      by_cases hreq : rts.status = .Running ∧ os0 ∈ requeued
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hreq)] at ht0; simp only [Option.map_some, Option.some.injEq] at ht0; subst ht0; exact absurd hreq.1 hnr
      · rw [ite_eq_right (fun hc => absurd hc hreq)] at ht0; simp only [Option.map_some, Option.some.injEq] at ht0; subst ht0
        exact hwf.2.2.2.2.1 t rts (GhostMtState.threads_eq_some_of_lthreads hlt) hnr
  · unfold GhostMtState.threads requeueThreads at ht0; dsimp only at ht0
    cases hlt : g.lthreads t with
    | none => rw [hlt] at ht0; cases ht0
    | some p =>
      rcases p with ⟨os0, rts⟩; simp only [hlt] at ht0
      by_cases hreq : rts.status = .Running ∧ os0 ∈ requeued
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hreq)] at ht0; simp only [Option.map_some, Option.some.injEq] at ht0; subst ht0
        exact hwf.2.2.2.2.2.1 t rts (GhostMtState.threads_eq_some_of_lthreads hlt) hreq.1
      · rw [ite_eq_right (fun hc => absurd hc hreq)] at ht0; simp only [Option.map_some, Option.some.injEq] at ht0; subst ht0
        exact hwf.2.2.2.2.2.1 t rts (GhostMtState.threads_eq_some_of_lthreads hlt) hr
  · unfold GhostMtState.threads requeueThreads at ht0; dsimp only at ht0
    cases hlt : g.lthreads t with
    | none => rw [hlt] at ht0; cases ht0
    | some p =>
      rcases p with ⟨os0, rts⟩; simp only [hlt] at ht0
      by_cases hreq : rts.status = .Running ∧ os0 ∈ requeued
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hreq)] at ht0; simp only [Option.map_some, Option.some.injEq] at ht0; subst ht0
        exact hwf.2.2.2.2.2.2.2.1.2 t rts (GhostMtState.threads_eq_some_of_lthreads hlt)
      · rw [ite_eq_right (fun hc => absurd hc hreq)] at ht0; simp only [Option.map_some, Option.some.injEq] at ht0; subst ht0
        exact hwf.2.2.2.2.2.2.2.1.2 t rts (GhostMtState.threads_eq_some_of_lthreads hlt)
  · obtain ⟨t, ts0, hts0, hr0⟩ := hwf.2.2.2.2.2.2.2.2.2.1 hge
    obtain ⟨os0, hlt⟩ := GhostMtState.threads_eq_some_iff.mp hts0
    by_cases hreq : ts0.status = .Running ∧ os0 ∈ requeued
    · exact ⟨t, requeueThread ts0 uaddr2, by unfold GhostMtState.threads requeueThreads; simp [hlt, hreq], hr0⟩
    · exact ⟨t, ts0, by unfold GhostMtState.threads requeueThreads; simp [hlt, hreq], hr0⟩

private theorem finish_wake_requeue [AlwaysSyscallPreserved always] {g : GhostMtState} {tr : List X86.Effect}
    {os : Tid} {ts : ThreadState} {uaddr uaddr2 : BitVec 64} {woken requeued : List Tid}
    {wRcx wR11 : Tid → BitVec 64} {rcx' r11' : BitVec 64}
    {Post : ThreadNext → X86MtIPropFor Extra} {Q : X86MtIPropFor Extra}
    (hwf : MtStateWf cpuPre g) (halw : always g.ms tr) (hge : g.shared.groupExit = none)
    (hl : g.lthreads tid = some (os, ts)) (hrun : ts.status = .Running)
    (hrip : ts.rip = rip) (hfw : ts.futexWait = none) (hrb : x86RegsOfThread ts = rb)
    (hvec : ts.vecHi = VecHiFile.empty) (hkm : ts.kmasks = KMaskRegFile.empty)
    (hdisj : ∀ rt ∈ requeued, rt ∉ woken)
    (hwoken : ∀ wt ∈ woken, ∃ wts, g.ms.threads wt = some wts ∧ wts.status = .Running ∧ wts.futexWait = some uaddr)
    (hrequeued : ∀ rt ∈ requeued, ∃ rts, g.ms.threads rt = some rts ∧ rts.status = .Running ∧ rts.futexWait = some uaddr)
    (hpost : iprop((£ 1 : X86MtIPropFor Extra) ∗ regsOwnAt tid (syscallRetRegs rb (BitVec.ofNat 64 (woken.length + requeued.length)) rcx' r11') ∗ Q) ⊢
      Post (.running (rip + 2#64))) :
    let parentTs := ts.syscallRet (BitVec.ofNat 64 (woken.length + requeued.length)) (ts.rip + 2#64) rcx' r11'
    let ms1 : MtState := { g.ms with threads := fun t => if t == os then some parentTs
      else if t ∈ woken then (g.ms.threads t).map (fun wts => wakeThread wts (wRcx t) (wR11 t))
      else if t ∈ requeued then (g.ms.threads t).map (fun rts => requeueThread rts uaddr2) else g.ms.threads t }
    iprop(ownMtStateAuth (Extra := Extra) g ∗ ownSpawnAuth (mtIsMultiThreaded g) ∗
          blockedRegsPool g (g.nextTid - 1) ∗ (£ 1 : X86MtIPropFor Extra) ∗ regsOwnAt tid rb ∗ Q) ⊢
      |==> iprop(∃ g' : GhostMtState,
        ⌜g'.ms = ms1 ∧ GhostStepCompat g g' tid⌝ ∗
        MtStateInterpStop prog stop g' (tr ++ mtStepEffects prog g.ms os ms1) always cpuPre ∗
        Post (threadNext g' tid) ∗ wokenRegsPool g g' tid (g.nextTid - 1) ∗
        (if g'.nextTid > g.nextTid then threadCont childWp g' g.nextTid ⊤ else emp)) := by
  intro parentTs ms1
  have hcoupled := mtStateWf_coupled hwf
  have hms_ts : g.ms.threads os = some ts := (hcoupled.2.1 tid os ts hl hrun).2.2
  have hos_nr : os ∉ requeued := fun h => by
    obtain ⟨rts, hrts, _, hrfw⟩ := hrequeued os h; rw [hms_ts] at hrts; cases hrts; rw [hfw] at hrfw; cases hrfw
  let gReq : GhostMtState := requeueThreads g requeued uaddr2
  have hwfReq : MtStateWf cpuPre gReq := mtStateWf_requeueThreads hwf
  have hl_req : gReq.lthreads tid = some (os, ts) := by
    unfold gReq requeueThreads; simp [hl, hos_nr]
  have hwokenReq : ∀ wt ∈ woken, ∃ wts u, gReq.ms.threads wt = some wts ∧ wts.status = .Running ∧ wts.futexWait = some u := by
    intro wt hwm
    have hnr : wt ∉ requeued := fun hrm => hdisj wt hrm hwm
    obtain ⟨wts, hwts, hwrun, hwfw⟩ := hwoken wt hwm
    exact ⟨wts, uaddr, by simp [gReq, requeueThreads, hnr, hwts], hwrun, hwfw⟩
  have hms1_eq : ({ gReq.ms with threads := fun t => if t == os then some parentTs
      else if t ∈ woken then (gReq.ms.threads t).map (fun wts => wakeThread wts (wRcx t) (wR11 t)) else gReq.ms.threads t } : MtState) = ms1 := by
    apply MtState.ext
    · rfl
    · funext t; simp only [gReq, requeueThreads, ms1]
      by_cases ht : t = os
      · simp [ht]
      · rw [beq_false_of_ne ht]; simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hw : t ∈ woken
        · have hnr : t ∉ requeued := fun hr => hdisj t hr hw
          simp [hw, hnr]
        · simp [hw]
  have halw1 : always ms1 (tr ++ mtStepEffects prog g.ms os ms1) := AlwaysSyscallPreserved.preserved halw
    (fun _ => ⟨hge, fun mts hmts hr => by
      simp only [ms1]
      by_cases hm : mainTid = os
      · subst hm; exact ⟨parentTs, by simp, hrun⟩
      · by_cases hw : mainTid ∈ woken
        · exact ⟨wakeThread mts (wRcx mainTid) (wR11 mainTid), by simp [hm, hw, hmts], hr⟩
        · by_cases hrm : mainTid ∈ requeued
          · exact ⟨requeueThread mts uaddr2, by simp [hm, hw, hrm, hmts], hr⟩
          · exact ⟨mts, by simp [hm, hw, hrm, hmts], hr⟩⟩)
    (fun t t0 _ ht0 => by
      simp only [ms1] at ht0
      by_cases ht : t = os
      · subst t; simp at ht0; subst ht0; exact Or.inr ⟨ts, hms_ts, rfl⟩
      · by_cases hw : t ∈ woken
        · obtain ⟨wts, hwts, _, _⟩ := hwoken t hw; simp [ht, hw, hwts] at ht0; subst ht0; exact Or.inr ⟨wts, hwts, rfl⟩
        · by_cases hrm : t ∈ requeued
          · obtain ⟨rts, hrts, _, _⟩ := hrequeued t hrm; simp [ht, hw, hrm, hrts] at ht0; subst ht0; exact Or.inr ⟨rts, hrts, rfl⟩
          · simp [ht, hw, hrm] at ht0; exact Or.inr ⟨t0, ht0, rfl⟩)
  let g1 : GhostMtState := gReq.wakeThreads tid parentTs woken wRcx wR11
  have hcompat : GhostStepCompat g g1 tid := by
    refine ⟨Or.inl (by rw [GhostMtState.wakeThreads_nextLtid]; rfl), fun t hne _ => ?_⟩
    unfold g1 GhostMtState.threads; rw [GhostMtState.wakeThreads_lthreads_of_some hl_req, beq_false_of_ne hne]
    simp only [Bool.false_eq_true, ↓reduceIte, gReq, requeueThreads]
    cases hlt : g.lthreads t with
    | none => exact Or.inl rfl
    | some p =>
      rcases p with ⟨os0, wts⟩; dsimp only
      by_cases hreq : wts.status = .Running ∧ os0 ∈ requeued
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hreq)]; dsimp only
        have hnw : os0 ∉ woken := hdisj os0 hreq.2
        have hnw' : ¬ ((requeueThread wts uaddr2).status = .Running ∧ os0 ∈ woken) := fun hc => hnw hc.2
        rw [ite_eq_right (fun hc => absurd hc hnw')]
        have hms_os0 : g.ms.threads os0 = some wts := (hcoupled.2.1 t os0 wts hlt hreq.1).2.2
        obtain ⟨rts', hrts', _, hrfw'⟩ := hrequeued os0 hreq.2
        rw [hms_os0] at hrts'; cases hrts'
        exact Or.inr (Or.inr ⟨wts, uaddr, uaddr2, rfl, hreq.1, hrfw', rfl⟩)
      · rw [ite_eq_right (fun hc => absurd hc hreq)]; dsimp only
        by_cases hw : wts.status = .Running ∧ os0 ∈ woken
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hw)]
          have hms_os0 : g.ms.threads os0 = some wts := (hcoupled.2.1 t os0 wts hlt hw.1).2.2
          obtain ⟨wts', hwts', _, hwfw'⟩ := hwoken os0 hw.2
          rw [hms_os0] at hwts'; cases hwts'
          exact Or.inr (Or.inl ⟨wts, uaddr, wRcx os0, wR11 os0, rfl, hw.1, hwfw', rfl⟩)
        · rw [ite_eq_right (fun hc => absurd hc hw)]; exact Or.inl rfl
  have hblk_eq : blockedRegsPool (Extra := Extra) g (g.nextTid - 1) = blockedRegsPool gReq (gReq.nextTid - 1) := by
    refine blockedRegsPool_congr fun t _ _ => ?_
    rw [blockedRegOfThread_eq, blockedRegOfThread_eq]
    unfold GhostMtState.threads gReq requeueThreads; dsimp only
    cases hlt : g.lthreads t with
    | none => rfl
    | some p =>
      rcases p with ⟨os0, rts⟩; dsimp only
      by_cases hreq : rts.status = .Running ∧ os0 ∈ requeued
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hreq)]
        have hms_os0 : g.ms.threads os0 = some rts := (hcoupled.2.1 t os0 rts hlt hreq.1).2.2
        obtain ⟨rts', hrts', _, hrfw'⟩ := hrequeued os0 hreq.2
        rw [hms_os0] at hrts'; cases hrts'
        simp [requeueThread, hreq.1, execStatus_beq_running, hrfw']; rfl
      · rw [ite_eq_right (fun hc => absurd hc hreq)]
  have hwk_eq : wokenRegsPool (Extra := Extra) gReq g1 tid (gReq.nextTid - 1) = wokenRegsPool g g1 tid (g.nextTid - 1) := by
    have hstep_wk : ∀ k, wokenRegsPool (Extra := Extra) gReq g1 tid k = wokenRegsPool g g1 tid k := by
      intro k; induction k with
      | zero => simp only [wokenRegsPool_zero]
      | succ k ih =>
        rw [wokenRegsPool_succ, wokenRegsPool_succ, ih]; congr 1
        rw [wokenRegOfThread_eq, wokenRegOfThread_eq]
        by_cases htid : k + 1 = tid
        · simp [htid]
        · simp only [htid, ↓reduceIte]
          cases hlt : g.lthreads (k + 1) with
          | none =>
            have h1 : g.threads (k + 1) = none := GhostMtState.lthreads_eq_none_iff_threads_eq_none.mp hlt
            have h2 : gReq.threads (k + 1) = none := by unfold GhostMtState.threads gReq requeueThreads; simp [hlt]
            rw [h1, h2]
          | some p =>
            rcases p with ⟨os0, rts⟩
            have h1 : g.threads (k + 1) = some rts := GhostMtState.threads_eq_some_of_lthreads hlt
            by_cases hreq : rts.status = .Running ∧ os0 ∈ requeued
            · have h2 : gReq.threads (k + 1) = some (requeueThread rts uaddr2) := by
                unfold GhostMtState.threads gReq requeueThreads; simp [hlt, hreq]
              have hnw : os0 ∉ woken := hdisj os0 hreq.2
              have h3 : g1.threads (k + 1) = some (requeueThread rts uaddr2) := by
                unfold g1 GhostMtState.threads; rw [GhostMtState.wakeThreads_lthreads_of_some hl_req]
                simp only [beq_false_of_ne htid, Bool.false_eq_true, ↓reduceIte, gReq, requeueThreads, hlt,
                  ite_eq_left_of_eq_true _ _ (eq_true hreq),
                  ite_eq_right (fun hc : (requeueThread rts uaddr2).status = .Running ∧ os0 ∈ woken => absurd hc.2 hnw)]
                rfl
              rw [h1, h2, h3]; simp [requeueThread]
            · have h2 : gReq.threads (k + 1) = some rts := by
                unfold GhostMtState.threads gReq requeueThreads; simp [hlt, hreq]
              rw [h1, h2]
    exact hstep_wk (g.nextTid - 1)
  refine bupd_step (mtStateAuth_requeueThreads g requeued uaddr2)
    (R := iprop(ownSpawnAuth (mtIsMultiThreaded g) ∗ blockedRegsPool g (g.nextTid - 1) ∗ (£ 1 : X86MtIPropFor Extra) ∗ regsOwnAt tid rb ∗ Q))
    (entails_of_eq (by ac_rfl)) ?_
  refine (entails_of_eq (Q := iprop(ownMtStateAuth gReq ∗ ownSpawnAuth (mtIsMultiThreaded g) ∗
    blockedRegsPool g (g.nextTid - 1) ∗ (£ 1 : X86MtIPropFor Extra) ∗ regsOwnAt tid rb ∗ Q)) (by ac_rfl)).trans ?_
  exact finish_wake_on_base (prog := prog) (stop := stop) (childWp := childWp)
    (g := g) (gBase := gReq) (tr := tr) (woken := woken) (wRcx := wRcx) (wR11 := wR11)
    (retVal := BitVec.ofNat 64 (woken.length + requeued.length)) (rcx' := rcx') (r11' := r11')
    (ms1 := ms1) (Post := Post) (Q := Q) hwfReq hge rfl hl_req hrun hrip hfw hrb hvec hkm hwokenReq
    hms1_eq halw1 hcompat hblk_eq hwk_eq hpost

private theorem slt_zero_false_of_toInt_nonneg {v : BitVec 32} (h : 0 ≤ v.toInt) : v.slt 0#32 = false := by
  cases hlt : v.slt 0#32 with
  | false => rfl
  | true => exfalso; have := BitVec.slt_iff_toInt_lt.mp hlt; simp at this; omega

/-- Atomic `wpOneStepStop` rule for `FUTEX_REQUEUE_PRIVATE`: requires no memory ownership of
    `uaddr` or `uaddr2`, wakes up to `val` (`RDX`) waiters on `uaddr`, requeues up to `val2`
    (`R10`) remaining waiters to `uaddr2`, and returns `n ≤ val.toNat + val2.toNat` in `RAX`. -/
theorem wpOneStep_futex_requeue_private [AlwaysSyscallPreserved always] {uaddr uaddr2 : BitVec 64}
    (hthreads : prog.threading = .multiThread) (hext : prog.externAt? rip = none)
    (hnr : rb.readReg64 .rax = __NR_futex) (hop : rb.readReg32 .rsi = FUTEX_REQUEUE_PRIVATE)
    (huaddr : rb.readReg64 .rdi = uaddr)
    (huaddr_align : uaddr.toNat % 4 = 0) (huaddr_va : uaddr.toNat + 4 ≤ X86_USER_VA_LIMIT.toNat)
    (huaddr2 : rb.readReg64 .r8 = uaddr2)
    (huaddr2_align : uaddr2.toNat % 4 = 0) (huaddr2_va : uaddr2.toNat + 4 ≤ X86_USER_VA_LIMIT.toNat)
    (hval_nonneg : 0 ≤ (rb.readReg32 .rdx).toInt) (hval2_nonneg : 0 ≤ (rb.readReg32 .r10).toInt) :
    iprop(codeBytes (Extra := Extra) rip syscallBytes ∗ regsOwnAt tid rb) ⊢
      wpOneStepStop prog stop childWp tid E rip
        (fun tn => iprop(⌜tn = .running (rip + 2#64)⌝ ∗ (£ 1 : X86MtIPropFor Extra) ∗
          ∃ (n : Nat) (rcx' r11' : BitVec 64),
            ⌜n ≤ (rb.readReg32 .rdx).toNat + (rb.readReg32 .r10).toNat⌝ ∗
            regsOwnAt tid (syscallRetRegs rb (BitVec.ofNat 64 n) rcx' r11'))) always cpuPre := by
  refine (Iris.BI.sep_emp.mpr.trans (entails_of_eq (by ac_rfl))).trans
    (wpOneStep_svc_intro (P := iprop(emp)) hext fun g tr os ts hwf halw hge hl hrun hrip hfw hrb hvec hkm _ => ?_)
  have hslt1 := slt_zero_false_of_toInt_nonneg hval_nonneg
  have hslt2 := slt_zero_false_of_toInt_nonneg hval2_nonneg
  have hsvc_iff : ∀ ms', MtSvcStep prog g.ms os ts 2 ms' ↔
      ∃ (rcx' r11' : BitVec 64) (woken requeued : List Tid) (wRcx wR11 : Tid → BitVec 64),
        woken.Nodup ∧ requeued.Nodup ∧ (∀ rt ∈ requeued, rt ∉ woken) ∧
        woken.length ≤ (rb.readReg32 .rdx).toNat ∧ requeued.length ≤ (rb.readReg32 .r10).toNat ∧
        (requeued = [] ∨ woken.length = (rb.readReg32 .rdx).toNat) ∧
        (∀ wt ∈ woken, ∃ wts, g.ms.threads wt = some wts ∧ wts.status = .Running ∧ wts.futexWait = some uaddr ∧ wts.futexPrivate = true) ∧
        (∀ rt ∈ requeued, ∃ rts, g.ms.threads rt = some rts ∧ rts.status = .Running ∧ rts.futexWait = some uaddr ∧ rts.futexPrivate = true) ∧
        ms' = { g.ms with threads := fun t =>
          if t == os then some (ts.syscallRet (BitVec.ofNat 64 (woken.length + requeued.length)) (ts.rip + 2#64) rcx' r11')
          else if t ∈ woken then (g.ms.threads t).map (fun wts => wakeThread wts (wRcx t) (wR11 t))
          else if t ∈ requeued then (g.ms.threads t).map (fun rts => requeueThread rts uaddr2) else g.ms.threads t } := fun ms' => by
    unfold MtSvcStep MtFutexStep
    simp only [hthreads, (readReg64_of_x86Regs hrb .rax).trans hnr, (readReg64_of_x86Regs hrb .rdi).trans huaddr,
      (readReg64_of_x86Regs hrb .r8).trans huaddr2,
      show ((g.ms.toThreadSingle ts).readReg64 .rsi).truncate 32 = FUTEX_REQUEUE_PRIVATE from (congrArg (·.truncate 32) (readReg64_of_x86Regs hrb .rsi)).trans hop,
      show ((g.ms.toThreadSingle ts).readReg64 .rdx).truncate 32 = rb.readReg32 .rdx from congrArg (·.truncate 32) (readReg64_of_x86Regs hrb .rdx),
      show ((g.ms.toThreadSingle ts).readReg64 .r10).truncate 32 = rb.readReg32 .r10 from congrArg (·.truncate 32) (readReg64_of_x86Regs hrb .r10),
      show (__NR_futex == __NR_clone) = false from by decide, show (__NR_futex == __NR_exit) = false from by decide,
      show (__NR_futex == __NR_exit_group) = false from by decide, show (__NR_futex == __NR_gettid) = false from by decide,
      show (__NR_futex == __NR_set_tid_address) = false from by decide, show (__NR_futex == __NR_sched_yield) = false from by decide,
      show (FUTEX_REQUEUE_PRIVATE &&& 0xffffff7f#32 == FUTEX_WAIT) = false from by decide,
      show (((FUTEX_REQUEUE_PRIVATE &&& 0xffffff7f#32) &&& 0xfffffeff#32) == FUTEX_WAIT_BITSET) = false from by decide,
      show (FUTEX_REQUEUE_PRIVATE &&& 0xffffff7f#32 == FUTEX_WAKE) = false from by decide,
      show (FUTEX_REQUEUE_PRIVATE &&& 0xffffff7f#32 == FUTEX_WAKE_BITSET) = false from by decide,
      show (FUTEX_REQUEUE_PRIVATE &&& 0xffffff7f#32 == FUTEX_REQUEUE) = true from by decide,
      show (FUTEX_REQUEUE_PRIVATE &&& 0xffffff7f#32 == FUTEX_CMP_REQUEUE) = false from by decide,
      show (FUTEX_REQUEUE_PRIVATE &&& FUTEX_PRIVATE_FLAG != 0#32) = true from by decide,
      hslt1, hslt2, futexKeyCheck_private_ok huaddr_align huaddr_va, futexKeyCheck_private_ok huaddr2_align huaddr2_va,
      beq_self_eq_true, ↓reduceIte, Bool.true_or, Bool.false_or, Bool.false_and, Bool.false_eq_true]; rfl
  refine sep_pure_intro_l ⟨_, (hsvc_iff _).mpr ⟨0#64, 0#64, [], [], fun _ => 0#64, fun _ => 0#64,
      List.nodup_nil, List.nodup_nil, (fun _ h => by cases h), Nat.zero_le _, Nat.zero_le _, Or.inl rfl,
      (fun _ h => by cases h), (fun _ h => by cases h), rfl⟩⟩
    (Iris.BI.forall_intro fun ms' => Iris.BI.wand_intro (Iris.BI.sep_comm.mp.trans (sep_pure_elim_l fun hsvc => Iris.BI.wand_intro ?_)))
  obtain ⟨rcx', r11', woken, requeued, wRcx, wR11, _, _, hdisj, hwlen, hrlen, _, hwoken, hrequeued, rfl⟩ := (hsvc_iff ms').mp hsvc
  refine (entails_of_eq (Q := iprop(ownMtStateAuth g ∗ ownSpawnAuth (mtIsMultiThreaded g) ∗
    blockedRegsPool g (g.nextTid - 1) ∗ (£ 1 : X86MtIPropFor Extra) ∗ regsOwnAt tid rb ∗ emp)) (by ac_rfl)).trans ?_
  refine finish_wake_requeue (prog := prog) (stop := stop) (childWp := childWp)
    (g := g) (uaddr := uaddr) (uaddr2 := uaddr2) (woken := woken) (requeued := requeued)
    (wRcx := wRcx) (wR11 := wR11) (rcx' := rcx') (r11' := r11') (Q := iprop(emp))
    (Post := fun tn => iprop(⌜tn = .running (rip + 2#64)⌝ ∗ (£ 1 : X86MtIPropFor Extra) ∗
      ∃ (n : Nat) (rcx' r11' : BitVec 64),
        ⌜n ≤ (rb.readReg32 .rdx).toNat + (rb.readReg32 .r10).toNat⌝ ∗
        regsOwnAt tid (syscallRetRegs rb (BitVec.ofNat 64 n) rcx' r11')))
    hwf halw hge hl hrun hrip hfw hrb hvec hkm hdisj
    (fun wt hm => let ⟨wts, h1, h2, h3, _⟩ := hwoken wt hm; ⟨wts, h1, h2, h3⟩)
    (fun rt hm => let ⟨rts, h1, h2, h3, _⟩ := hrequeued rt hm; ⟨rts, h1, h2, h3⟩) ?_
  exact sep_pure_intro_l rfl (Iris.BI.sep_mono .rfl
    (Iris.BI.sep_emp.mp.trans (ex3_intro (woken.length + requeued.length) rcx' r11'
      (sep_pure_intro_l (Nat.add_le_add hwlen hrlen) .rfl))))

/-- CPS `wpStop` rule for `FUTEX_REQUEUE_PRIVATE`. -/
theorem wpStop_futex_requeue_private [AlwaysSyscallPreserved always] {uaddr uaddr2 : BitVec 64} {R : X86MtIPropFor Extra}
    (hthreads : prog.threading = .multiThread) (hext : prog.externAt? rip = none)
    (hnr : rb.readReg64 .rax = __NR_futex) (hop : rb.readReg32 .rsi = FUTEX_REQUEUE_PRIVATE)
    (huaddr : rb.readReg64 .rdi = uaddr)
    (huaddr_align : uaddr.toNat % 4 = 0) (huaddr_va : uaddr.toNat + 4 ≤ X86_USER_VA_LIMIT.toNat)
    (huaddr2 : rb.readReg64 .r8 = uaddr2)
    (huaddr2_align : uaddr2.toNat % 4 = 0) (huaddr2_va : uaddr2.toNat + 4 ≤ X86_USER_VA_LIMIT.toNat)
    (hval_nonneg : 0 ≤ (rb.readReg32 .rdx).toInt) (hval2_nonneg : 0 ≤ (rb.readReg32 .r10).toInt)
    (hcont : ∀ (n : Nat) (rcx' r11' : BitVec 64),
      n ≤ (rb.readReg32 .rdx).toNat + (rb.readReg32 .r10).toNat →
      iprop((£ 1 : X86MtIPropFor Extra) ∗ regsOwnAt tid (syscallRetRegs rb (BitVec.ofNat 64 n) rcx' r11') ∗ R) ⊢
        wpStop prog stop tid E (rip + 2#64) always cpuPre) :
    iprop(codeBytes (Extra := Extra) rip syscallBytes ∗ regsOwnAt tid rb ∗ R) ⊢
      wpStop prog stop tid E rip always cpuPre :=
  (entails_of_eq (by ac_rfl)).trans (wpStop_bind_running
    (wpOneStep_futex_requeue_private hthreads hext hnr hop huaddr huaddr_align huaddr_va huaddr2 huaddr2_align huaddr2_va hval_nonneg hval2_nonneg)
    ((entails_of_eq (Q := iprop(((£ 1 : X86MtIPropFor Extra) ∗ R) ∗
      ∃ (n : Nat) (rcx' r11' : BitVec 64),
        ⌜n ≤ (rb.readReg32 .rdx).toNat + (rb.readReg32 .r10).toNat⌝ ∗
        regsOwnAt tid (syscallRetRegs rb (BitVec.ofNat 64 n) rcx' r11'))) (by ac_rfl)).trans
      (sep_exists_distrib_r.trans (Iris.BI.exists_elim fun n => ex2_elim_r fun rcx' r11' =>
        (entails_of_eq (Q := iprop(⌜n ≤ (rb.readReg32 .rdx).toNat + (rb.readReg32 .r10).toNat⌝ ∗
          ((£ 1 : X86MtIPropFor Extra) ∗ regsOwnAt tid (syscallRetRegs rb (BitVec.ofNat 64 n) rcx' r11') ∗ R))) (by ac_rfl)).trans
          (sep_pure_elim_l fun hle => hcont n rcx' r11' hle)))))

/-- Atomic `wpOneStepStop` rule for `FUTEX_CMP_REQUEUE_PRIVATE`: reads `ptsTo32 uaddr dq curVal`
    (preserved untouched), returns `-EAGAIN` if `curVal ≠ val3` (`R9.truncate 32`), otherwise wakes
    up to `val` (`RDX`) waiters on `uaddr`, requeues up to `val2` (`R10`) remaining waiters to
    `uaddr2`, and returns `n ≤ val.toNat + val2.toNat` in `RAX`. -/
theorem wpOneStep_futex_cmp_requeue_private [AlwaysSyscallPreserved always] {uaddr uaddr2 : BitVec 64}
    {dq : DFrac} {curVal : BitVec 32}
    (hthreads : prog.threading = .multiThread) (hext : prog.externAt? rip = none)
    (hnr : rb.readReg64 .rax = __NR_futex) (hop : rb.readReg32 .rsi = FUTEX_CMP_REQUEUE_PRIVATE)
    (huaddr : rb.readReg64 .rdi = uaddr) (huaddr_align : uaddr.toNat % 4 = 0)
    (huaddr2 : rb.readReg64 .r8 = uaddr2)
    (huaddr2_align : uaddr2.toNat % 4 = 0) (huaddr2_va : uaddr2.toNat + 4 ≤ X86_USER_VA_LIMIT.toNat)
    (hval_nonneg : 0 ≤ (rb.readReg32 .rdx).toInt) (hval2_nonneg : 0 ≤ (rb.readReg32 .r10).toInt) :
    iprop(codeBytes (Extra := Extra) rip syscallBytes ∗ regsOwnAt tid rb ∗ ptsTo32 uaddr dq curVal) ⊢
      wpOneStepStop prog stop childWp tid E rip
        (fun tn => iprop(⌜tn = .running (rip + 2#64)⌝ ∗ (£ 1 : X86MtIPropFor Extra) ∗
          ptsTo32 uaddr dq curVal ∗
          ((⌜curVal ≠ rb.readReg32 .r9⌝ ∗
              ∃ (rcx' r11' : BitVec 64), regsOwnAt tid (syscallRetRegs rb (-EAGAIN) rcx' r11')) ∨
           (⌜curVal = rb.readReg32 .r9⌝ ∗
              ∃ (n : Nat) (rcx' r11' : BitVec 64),
                ⌜n ≤ (rb.readReg32 .rdx).toNat + (rb.readReg32 .r10).toNat⌝ ∗
                regsOwnAt tid (syscallRetRegs rb (BitVec.ofNat 64 n) rcx' r11'))))) always cpuPre := by
  refine wpOneStep_svc_intro hext fun g tr os ts hwf halw hge hl hrun hrip hfw hrb hvec hkm _ => ?_
  have hts : g.threads tid = some ts := GhostMtState.threads_eq_some_of_lthreads hl
  refine pure_have (A := iprop(ownMtStateAuth g ∗ ptsTo32 uaddr dq curVal))
    (R := iprop(regsOwnAt tid rb ∗ ownSpawnAuth (mtIsMultiThreaded g) ∗ blockedRegsPool g (g.nextTid - 1)))
    (entails_of_eq (by ac_rfl)) (ptsTo32_read32_agree g uaddr dq curVal) fun ⟨hcr, hread32, hva⟩ => ?_
  have hallPerm_ms : g.ms.shared.mem.allPerm (·.r) uaddr 4 = true := ((Bool.and_eq_true _ _).mp hcr).1
  have hcr_ms : g.ms.shared.mem.canRead uaddr 4 = true := hcr
  have hread32_ms : g.ms.shared.mem.read32 uaddr = curVal := hread32
  have hslt1 := slt_zero_false_of_toInt_nonneg hval_nonneg
  have hslt2 := slt_zero_false_of_toInt_nonneg hval2_nonneg
  have hsvc_iff : ∀ ms', MtSvcStep prog g.ms os ts 2 ms' ↔ ∃ (rcx' r11' : BitVec 64),
      if curVal != rb.readReg32 .r9 then
        ms' = g.ms.setThread os (ts.syscallRet (-EAGAIN) (ts.rip + 2#64) rcx' r11')
      else
        ∃ (woken requeued : List Tid) (wRcx wR11 : Tid → BitVec 64),
          woken.Nodup ∧ requeued.Nodup ∧ (∀ rt ∈ requeued, rt ∉ woken) ∧
          woken.length ≤ (rb.readReg32 .rdx).toNat ∧ requeued.length ≤ (rb.readReg32 .r10).toNat ∧
          (requeued = [] ∨ woken.length = (rb.readReg32 .rdx).toNat) ∧
          (∀ wt ∈ woken, ∃ wts, g.ms.threads wt = some wts ∧ wts.status = .Running ∧ wts.futexWait = some uaddr ∧ wts.futexPrivate = true) ∧
          (∀ rt ∈ requeued, ∃ rts, g.ms.threads rt = some rts ∧ rts.status = .Running ∧ rts.futexWait = some uaddr ∧ rts.futexPrivate = true) ∧
          ms' = { g.ms with threads := fun t =>
            if t == os then some (ts.syscallRet (BitVec.ofNat 64 (woken.length + requeued.length)) (ts.rip + 2#64) rcx' r11')
            else if t ∈ woken then (g.ms.threads t).map (fun wts => wakeThread wts (wRcx t) (wR11 t))
            else if t ∈ requeued then (g.ms.threads t).map (fun rts => requeueThread rts uaddr2) else g.ms.threads t } := fun ms' => by
    unfold MtSvcStep MtFutexStep
    simp only [hthreads, (readReg64_of_x86Regs hrb .rax).trans hnr, (readReg64_of_x86Regs hrb .rdi).trans huaddr,
      (readReg64_of_x86Regs hrb .r8).trans huaddr2,
      show ((g.ms.toThreadSingle ts).readReg64 .rsi).truncate 32 = FUTEX_CMP_REQUEUE_PRIVATE from (congrArg (·.truncate 32) (readReg64_of_x86Regs hrb .rsi)).trans hop,
      show ((g.ms.toThreadSingle ts).readReg64 .rdx).truncate 32 = rb.readReg32 .rdx from congrArg (·.truncate 32) (readReg64_of_x86Regs hrb .rdx),
      show ((g.ms.toThreadSingle ts).readReg64 .r10).truncate 32 = rb.readReg32 .r10 from congrArg (·.truncate 32) (readReg64_of_x86Regs hrb .r10),
      show ((g.ms.toThreadSingle ts).readReg64 .r9).truncate 32 = rb.readReg32 .r9 from congrArg (·.truncate 32) (readReg64_of_x86Regs hrb .r9),
      show (__NR_futex == __NR_clone) = false from by decide, show (__NR_futex == __NR_exit) = false from by decide,
      show (__NR_futex == __NR_exit_group) = false from by decide, show (__NR_futex == __NR_gettid) = false from by decide,
      show (__NR_futex == __NR_set_tid_address) = false from by decide, show (__NR_futex == __NR_sched_yield) = false from by decide,
      show (FUTEX_CMP_REQUEUE_PRIVATE &&& 0xffffff7f#32 == FUTEX_WAIT) = false from by decide,
      show (((FUTEX_CMP_REQUEUE_PRIVATE &&& 0xffffff7f#32) &&& 0xfffffeff#32) == FUTEX_WAIT_BITSET) = false from by decide,
      show (FUTEX_CMP_REQUEUE_PRIVATE &&& 0xffffff7f#32 == FUTEX_WAKE) = false from by decide,
      show (FUTEX_CMP_REQUEUE_PRIVATE &&& 0xffffff7f#32 == FUTEX_WAKE_BITSET) = false from by decide,
      show (FUTEX_CMP_REQUEUE_PRIVATE &&& 0xffffff7f#32 == FUTEX_REQUEUE) = false from by decide,
      show (FUTEX_CMP_REQUEUE_PRIVATE &&& 0xffffff7f#32 == FUTEX_CMP_REQUEUE) = true from by decide,
      show (FUTEX_CMP_REQUEUE_PRIVATE &&& FUTEX_PRIVATE_FLAG != 0#32) = true from by decide,
      hslt1, hslt2, futexKeyCheck_private_ok huaddr_align hva, futexKeyCheck_private_ok huaddr2_align huaddr2_va,
      hallPerm_ms, hcr_ms, hread32_ms,
      beq_self_eq_true, ↓reduceIte, Bool.not_true, Bool.or_true, Bool.false_or, Bool.true_and, Bool.and_false, Bool.false_eq_true]; rfl
  have hex : ∃ ms', MtSvcStep prog g.ms os ts 2 ms' := by
    by_cases hne : curVal ≠ rb.readReg32 .r9
    · exact ⟨g.ms.setThread os (ts.syscallRet (-EAGAIN) (ts.rip + 2#64) 0#64 0#64),
        (hsvc_iff _).mpr ⟨0#64, 0#64, by simp [bne_iff_ne.mpr hne]⟩⟩
    · refine ⟨{ g.ms with threads := fun t => if t == os then some (ts.syscallRet (BitVec.ofNat 64 (0 + 0)) (ts.rip + 2#64) 0#64 0#64) else g.ms.threads t }, (hsvc_iff _).mpr ⟨0#64, 0#64, ?_⟩⟩
      simp only [Classical.not_not.mp hne, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨[], [], fun _ => 0#64, fun _ => 0#64, List.nodup_nil, List.nodup_nil, (fun _ h => by cases h),
        Nat.zero_le _, Nat.zero_le _, Or.inl rfl, (fun _ h => by cases h), (fun _ h => by cases h),
        by apply MtState.ext; rfl; funext t; simp⟩
  refine sep_pure_intro_l hex (Iris.BI.forall_intro fun ms' => Iris.BI.wand_intro (Iris.BI.sep_comm.mp.trans (sep_pure_elim_l fun hsvc => Iris.BI.wand_intro ?_)))
  obtain ⟨rcx', r11', hms'⟩ := (hsvc_iff ms').mp hsvc
  by_cases hne : curVal ≠ rb.readReg32 .r9
  · simp only [bne_iff_ne.mpr hne, ↓reduceIte] at hms'; subst hms'
    let ts' := ts.syscallRet (-EAGAIN) (ts.rip + 2#64) rcx' r11'
    have hsig_t := hwf.2.2.2.2.2.2.2.1.2 tid ts hts
    refine bupd_step (regsOwnAt_update g tid ts ts' rb (syscallRetRegs rb (-EAGAIN) rcx' r11') hts (by rw [x86RegsOfThread_syscallRet, hrb]) hvec hkm rfl rfl rfl rfl rfl hsig_t)
      (R := iprop((£ 1 : X86MtIPropFor Extra) ∗ ptsTo32 uaddr dq curVal ∗ ownSpawnAuth (mtIsMultiThreaded g) ∗ blockedRegsPool g (g.nextTid - 1))) (entails_of_eq (by ac_rfl)) ?_
    refine Iris.BI.Entails.trans ?_ Iris.BIUpdate.intro
    refine (entails_of_eq (Q := iprop(ownMtStateAuth (g.setThread tid ts') ∗ ownSpawnAuth (mtIsMultiThreaded g) ∗ blockedRegsPool g (g.nextTid - 1) ∗
      ((£ 1 : X86MtIPropFor Extra) ∗ ptsTo32 uaddr dq curVal ∗ regsOwnAt tid (syscallRetRegs rb (-EAGAIN) rcx' r11')))) (by ac_rfl)).trans ?_
    refine finish_running_setThread (gBase := g) (ts' := ts') (rip := rip)
      (Post := fun tn => iprop(⌜tn = .running (rip + 2#64)⌝ ∗ (£ 1 : X86MtIPropFor Extra) ∗ ptsTo32 uaddr dq curVal ∗
        ((⌜curVal ≠ rb.readReg32 .r9⌝ ∗ ∃ (rcx' r11' : BitVec 64), regsOwnAt tid (syscallRetRegs rb (-EAGAIN) rcx' r11')) ∨
         (⌜curVal = rb.readReg32 .r9⌝ ∗ ∃ (n : Nat) (rcx' r11' : BitVec 64),
           ⌜n ≤ (rb.readReg32 .rdx).toNat + (rb.readReg32 .r10).toNat⌝ ∗
           regsOwnAt tid (syscallRetRegs rb (BitVec.ofNat 64 n) rcx' r11')))))
      hwf halw hge hge rfl rfl rfl hl hrun hfw hrun (by simp [ts', ThreadState.syscallRet, hrip]) hfw ⟨hvec, hkm⟩ hsig_t rfl ?_
    exact sep_pure_intro_l rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
      ((sep_pure_intro_l hne (ex2_intro (Ψ := fun rcx r11 => regsOwnAt tid (syscallRetRegs rb (-EAGAIN) rcx r11)) rcx' r11' .rfl)).trans Iris.BI.or_intro_l)))
  · have heq := Classical.not_not.mp hne
    simp only [heq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hms'
    obtain ⟨woken, requeued, wRcx, wR11, _, _, hdisj, hwlen, hrlen, _, hwoken, hrequeued, rfl⟩ := hms'
    refine (entails_of_eq (Q := iprop(ownMtStateAuth g ∗ ownSpawnAuth (mtIsMultiThreaded g) ∗
      blockedRegsPool g (g.nextTid - 1) ∗ (£ 1 : X86MtIPropFor Extra) ∗ regsOwnAt tid rb ∗ ptsTo32 uaddr dq curVal)) (by ac_rfl)).trans ?_
    refine finish_wake_requeue (prog := prog) (stop := stop) (childWp := childWp)
      (g := g) (uaddr := uaddr) (uaddr2 := uaddr2) (woken := woken) (requeued := requeued)
      (wRcx := wRcx) (wR11 := wR11) (rcx' := rcx') (r11' := r11') (Q := ptsTo32 uaddr dq curVal)
      (Post := fun tn => iprop(⌜tn = .running (rip + 2#64)⌝ ∗ (£ 1 : X86MtIPropFor Extra) ∗ ptsTo32 uaddr dq curVal ∗
        ((⌜curVal ≠ rb.readReg32 .r9⌝ ∗ ∃ (rcx' r11' : BitVec 64), regsOwnAt tid (syscallRetRegs rb (-EAGAIN) rcx' r11')) ∨
         (⌜curVal = rb.readReg32 .r9⌝ ∗ ∃ (n : Nat) (rcx' r11' : BitVec 64),
           ⌜n ≤ (rb.readReg32 .rdx).toNat + (rb.readReg32 .r10).toNat⌝ ∗
           regsOwnAt tid (syscallRetRegs rb (BitVec.ofNat 64 n) rcx' r11')))))
      hwf halw hge hl hrun hrip hfw hrb hvec hkm hdisj
      (fun wt hm => let ⟨wts, h1, h2, h3, _⟩ := hwoken wt hm; ⟨wts, h1, h2, h3⟩)
      (fun rt hm => let ⟨rts, h1, h2, h3, _⟩ := hrequeued rt hm; ⟨rts, h1, h2, h3⟩) ?_
    refine sep_pure_intro_l rfl ((entails_of_eq (Q := iprop((£ 1 : X86MtIPropFor Extra) ∗ ptsTo32 uaddr dq curVal ∗
      regsOwnAt tid (syscallRetRegs rb (BitVec.ofNat 64 (woken.length + requeued.length)) rcx' r11'))) (by ac_rfl)).trans ?_)
    exact Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
      ((sep_pure_intro_l heq (ex3_intro (woken.length + requeued.length) rcx' r11'
        (sep_pure_intro_l (Nat.add_le_add hwlen hrlen) .rfl))).trans Iris.BI.or_intro_r))

/-- CPS `wpStop` rule for `FUTEX_CMP_REQUEUE_PRIVATE` splitting value mismatch (`-EAGAIN`) vs
    successful wake+requeue (`n ≤ val.toNat + val2.toNat`). -/
theorem wpStop_futex_cmp_requeue_private [AlwaysSyscallPreserved always] {uaddr uaddr2 : BitVec 64}
    {dq : DFrac} {curVal : BitVec 32} {R : X86MtIPropFor Extra}
    (hthreads : prog.threading = .multiThread) (hext : prog.externAt? rip = none)
    (hnr : rb.readReg64 .rax = __NR_futex) (hop : rb.readReg32 .rsi = FUTEX_CMP_REQUEUE_PRIVATE)
    (huaddr : rb.readReg64 .rdi = uaddr) (huaddr_align : uaddr.toNat % 4 = 0)
    (huaddr2 : rb.readReg64 .r8 = uaddr2)
    (huaddr2_align : uaddr2.toNat % 4 = 0) (huaddr2_va : uaddr2.toNat + 4 ≤ X86_USER_VA_LIMIT.toNat)
    (hval_nonneg : 0 ≤ (rb.readReg32 .rdx).toInt) (hval2_nonneg : 0 ≤ (rb.readReg32 .r10).toInt)
    (hmismatch : curVal ≠ rb.readReg32 .r9 → ∀ rcx' r11' : BitVec 64,
      iprop((£ 1 : X86MtIPropFor Extra) ∗ ptsTo32 uaddr dq curVal ∗
        regsOwnAt tid (syscallRetRegs rb (-EAGAIN) rcx' r11') ∗ R) ⊢
        wpStop prog stop tid E (rip + 2#64) always cpuPre)
    (hmatch : curVal = rb.readReg32 .r9 → ∀ (n : Nat) (rcx' r11' : BitVec 64),
      n ≤ (rb.readReg32 .rdx).toNat + (rb.readReg32 .r10).toNat →
      iprop((£ 1 : X86MtIPropFor Extra) ∗ ptsTo32 uaddr dq curVal ∗
        regsOwnAt tid (syscallRetRegs rb (BitVec.ofNat 64 n) rcx' r11') ∗ R) ⊢
        wpStop prog stop tid E (rip + 2#64) always cpuPre) :
    iprop(codeBytes (Extra := Extra) rip syscallBytes ∗ regsOwnAt tid rb ∗ ptsTo32 uaddr dq curVal ∗ R) ⊢
      wpStop prog stop tid E rip always cpuPre := by
  refine (entails_of_eq (Q := iprop((codeBytes rip syscallBytes ∗ regsOwnAt tid rb ∗ ptsTo32 uaddr dq curVal) ∗ R)) (by ac_rfl)).trans
    (wpStop_bind_running
      (wpOneStep_futex_cmp_requeue_private hthreads hext hnr hop huaddr huaddr_align huaddr2 huaddr2_align huaddr2_va hval_nonneg hval2_nonneg) ?_)
  refine (entails_of_eq (Q := iprop(((£ 1 : X86MtIPropFor Extra) ∗ ptsTo32 uaddr dq curVal ∗ R) ∗
    ((⌜curVal ≠ rb.readReg32 .r9⌝ ∗ ∃ (rcx' r11' : BitVec 64), regsOwnAt tid (syscallRetRegs rb (-EAGAIN) rcx' r11')) ∨
     (⌜curVal = rb.readReg32 .r9⌝ ∗ ∃ (n : Nat) (rcx' r11' : BitVec 64),
       ⌜n ≤ (rb.readReg32 .rdx).toNat + (rb.readReg32 .r10).toNat⌝ ∗
       regsOwnAt tid (syscallRetRegs rb (BitVec.ofNat 64 n) rcx' r11'))))) (by ac_rfl)).trans
    (sep_or_distrib_r.trans (Iris.BI.or_elim ?_ ?_))
  · refine (entails_of_eq (Q := iprop(⌜curVal ≠ rb.readReg32 .r9⌝ ∗
      (((£ 1 : X86MtIPropFor Extra) ∗ ptsTo32 uaddr dq curVal ∗ R) ∗
        ∃ (rcx' r11' : BitVec 64), regsOwnAt tid (syscallRetRegs rb (-EAGAIN) rcx' r11')))) (by ac_rfl)).trans
      (sep_pure_elim_l fun hne => ex2_elim_r fun rcx' r11' => (entails_of_eq (by ac_rfl)).trans (hmismatch hne rcx' r11'))
  · refine (entails_of_eq (Q := iprop(⌜curVal = rb.readReg32 .r9⌝ ∗
      (((£ 1 : X86MtIPropFor Extra) ∗ ptsTo32 uaddr dq curVal ∗ R) ∗
        ∃ (n : Nat) (rcx' r11' : BitVec 64),
          ⌜n ≤ (rb.readReg32 .rdx).toNat + (rb.readReg32 .r10).toNat⌝ ∗
          regsOwnAt tid (syscallRetRegs rb (BitVec.ofNat 64 n) rcx' r11')))) (by ac_rfl)).trans
      (sep_pure_elim_l fun heq => sep_exists_distrib_r.trans (Iris.BI.exists_elim fun n => ex2_elim_r fun rcx' r11' =>
        (entails_of_eq (Q := iprop(⌜n ≤ (rb.readReg32 .rdx).toNat + (rb.readReg32 .r10).toNat⌝ ∗
          ((£ 1 : X86MtIPropFor Extra) ∗ ptsTo32 uaddr dq curVal ∗
            regsOwnAt tid (syscallRetRegs rb (BitVec.ofNat 64 n) rcx' r11') ∗ R))) (by ac_rfl)).trans
          (sep_pure_elim_l fun hle => hmatch heq n rcx' r11' hle)))

/-- Atomic `wpOneStepStop` rule for `FUTEX_WAKE_OP_PRIVATE`: requires full write ownership
    `ptsTo32 uaddr2 (.own 1) oldVal`, atomically updates `*uaddr2` to `newVal`, wakes up to
    `maxWake1` waiters on `uaddr` and (when `doWake2 = true`) up to `maxWake2` disjoint waiters
    on `uaddr2`, and returns `n ≤ maxWake1 + maxWake2` in `RAX`. -/
theorem wpOneStep_futex_wake_op_private [AlwaysSyscallPreserved always] {uaddr uaddr2 : BitVec 64}
    {oldVal newVal : BitVec 32} {doWake2 : Bool}
    (hthreads : prog.threading = .multiThread) (hext : prog.externAt? rip = none)
    (hnr : rb.readReg64 .rax = __NR_futex) (hop : rb.readReg32 .rsi = FUTEX_WAKE_OP_PRIVATE)
    (huaddr : rb.readReg64 .rdi = uaddr)
    (huaddr_align : uaddr.toNat % 4 = 0) (huaddr_va : uaddr.toNat + 4 ≤ X86_USER_VA_LIMIT.toNat)
    (huaddr2 : rb.readReg64 .r8 = uaddr2) (huaddr2_align : uaddr2.toNat % 4 = 0)
    (hcomp : futexWakeOpCompute (futexWakeOpDecode (rb.readReg32 .r9)).1 oldVal
      (futexWakeOpDecode (rb.readReg32 .r9)).2.2.1 = some newVal)
    (hcmp : futexWakeOpCmp (futexWakeOpDecode (rb.readReg32 .r9)).2.1 oldVal
      (futexWakeOpDecode (rb.readReg32 .r9)).2.2.2 = some doWake2) :
    let maxWake1 : Nat := if (rb.readReg32 .rdx).toInt ≤ 0 then 1 else (rb.readReg32 .rdx).toNat
    let maxWake2 : Nat := if !doWake2 then 0 else if (rb.readReg32 .r10).toInt ≤ 0 then 1 else (rb.readReg32 .r10).toNat
    iprop(codeBytes (Extra := Extra) rip syscallBytes ∗ regsOwnAt tid rb ∗ ptsTo32 uaddr2 (.own 1) oldVal) ⊢
      wpOneStepStop prog stop childWp tid E rip
        (fun tn => iprop(⌜tn = .running (rip + 2#64)⌝ ∗ (£ 1 : X86MtIPropFor Extra) ∗
          ptsTo32 uaddr2 (.own 1) newVal ∗
          ∃ (n : Nat) (rcx' r11' : BitVec 64), ⌜n ≤ maxWake1 + maxWake2⌝ ∗
            regsOwnAt tid (syscallRetRegs rb (BitVec.ofNat 64 n) rcx' r11'))) always cpuPre := by
  intro maxWake1 maxWake2
  refine wpOneStep_svc_intro hext fun g tr os ts hwf halw hge hl hrun hrip hfw hrb hvec hkm _ => ?_
  refine pure_have (A := iprop(ownMtStateAuth g ∗ ptsTo32 uaddr2 (.own 1) oldVal))
    (R := iprop(regsOwnAt tid rb ∗ ownSpawnAuth (mtIsMultiThreaded g) ∗ blockedRegsPool g (g.nextTid - 1)))
    (entails_of_eq (by ac_rfl)) (ptsTo32_write_agree g uaddr2 oldVal) fun ⟨hcr2, hcw2, hread2, hva2⟩ => ?_
  have hallPerm2 : g.ms.shared.mem.allPerm (·.r) uaddr2 4 = true := ((Bool.and_eq_true _ _).mp hcr2).1
  have hcr2_ms : g.ms.shared.mem.canRead uaddr2 4 = true := hcr2
  have hcw2_ms : g.ms.shared.mem.canWrite uaddr2 4 = true := hcw2
  have hread2_ms : g.ms.shared.mem.read32 uaddr2 = oldVal := hread2
  rcases hdec : futexWakeOpDecode (rb.readReg32 .r9) with ⟨opCode, cmpCode, oparg, cmparg⟩
  rw [hdec] at hcomp hcmp
  obtain ⟨v0, hv0⟩ := futexWakeOpCompute_zero_of_some hcomp
  let mem1 : Memory := g.shared.mem.writeBytes uaddr2 (leBytes32 newVal)
  have hsvc_iff : ∀ ms', MtSvcStep prog g.ms os ts 2 ms' ↔
      ∃ (rcx' r11' : BitVec 64) (woken1 woken2 : List Tid) (wRcx wR11 : Tid → BitVec 64),
        woken1.Nodup ∧ woken2.Nodup ∧ (∀ wt ∈ woken2, wt ∉ woken1) ∧
        woken1.length ≤ maxWake1 ∧ woken2.length ≤ maxWake2 ∧
        (∀ wt ∈ woken1, ∃ wts, g.ms.threads wt = some wts ∧ wts.status = .Running ∧ wts.futexWait = some uaddr ∧ wts.futexPrivate = true) ∧
        (∀ wt ∈ woken2, ∃ wts, g.ms.threads wt = some wts ∧ wts.status = .Running ∧ wts.futexWait = some uaddr2 ∧ wts.futexPrivate = true) ∧
        ms' = { shared := { g.ms.shared with mem := mem1 },
                threads := fun t => if t == os then some (ts.syscallRet (BitVec.ofNat 64 (woken1.length + woken2.length)) (ts.rip + 2#64) rcx' r11')
                  else if t ∈ woken1 ∨ t ∈ woken2 then (g.ms.threads t).map (fun wts => wakeThread wts (wRcx t) (wR11 t)) else g.ms.threads t } := fun ms' => by
    unfold MtSvcStep MtFutexStep
    simp only [hthreads, (readReg64_of_x86Regs hrb .rax).trans hnr, (readReg64_of_x86Regs hrb .rdi).trans huaddr,
      (readReg64_of_x86Regs hrb .r8).trans huaddr2,
      show ((g.ms.toThreadSingle ts).readReg64 .rsi).truncate 32 = FUTEX_WAKE_OP_PRIVATE from (congrArg (·.truncate 32) (readReg64_of_x86Regs hrb .rsi)).trans hop,
      show ((g.ms.toThreadSingle ts).readReg64 .rdx).truncate 32 = rb.readReg32 .rdx from congrArg (·.truncate 32) (readReg64_of_x86Regs hrb .rdx),
      show ((g.ms.toThreadSingle ts).readReg64 .r10).truncate 32 = rb.readReg32 .r10 from congrArg (·.truncate 32) (readReg64_of_x86Regs hrb .r10),
      show ((g.ms.toThreadSingle ts).readReg64 .r9).truncate 32 = rb.readReg32 .r9 from congrArg (·.truncate 32) (readReg64_of_x86Regs hrb .r9),
      show (__NR_futex == __NR_clone) = false from by decide, show (__NR_futex == __NR_exit) = false from by decide,
      show (__NR_futex == __NR_exit_group) = false from by decide, show (__NR_futex == __NR_gettid) = false from by decide,
      show (__NR_futex == __NR_set_tid_address) = false from by decide, show (__NR_futex == __NR_sched_yield) = false from by decide,
      show (FUTEX_WAKE_OP_PRIVATE &&& 0xffffff7f#32 == FUTEX_WAIT) = false from by decide,
      show (((FUTEX_WAKE_OP_PRIVATE &&& 0xffffff7f#32) &&& 0xfffffeff#32) == FUTEX_WAIT_BITSET) = false from by decide,
      show (FUTEX_WAKE_OP_PRIVATE &&& 0xffffff7f#32 == FUTEX_WAKE) = false from by decide,
      show (FUTEX_WAKE_OP_PRIVATE &&& 0xffffff7f#32 == FUTEX_WAKE_BITSET) = false from by decide,
      show (FUTEX_WAKE_OP_PRIVATE &&& 0xffffff7f#32 == FUTEX_REQUEUE) = false from by decide,
      show (FUTEX_WAKE_OP_PRIVATE &&& 0xffffff7f#32 == FUTEX_CMP_REQUEUE) = false from by decide,
      show (FUTEX_WAKE_OP_PRIVATE &&& 0xffffff7f#32 == FUTEX_WAKE_OP) = true from by decide,
      show (FUTEX_WAKE_OP_PRIVATE &&& FUTEX_PRIVATE_FLAG != 0#32) = true from by decide,
      futexKeyCheck_private_ok huaddr_align huaddr_va, futexKeyCheck_private_ok huaddr2_align hva2,
      hdec, hv0, hallPerm2, hcw2_ms, hcr2_ms, hread2_ms, hcomp, hcmp, Option.getD_some,
      beq_self_eq_true, ↓reduceIte, Bool.not_true, Bool.or_self, Bool.false_eq_true]; rfl
  refine sep_pure_intro_l ⟨_, (hsvc_iff _).mpr ⟨0#64, 0#64, [], [], fun _ => 0#64, fun _ => 0#64,
      List.nodup_nil, List.nodup_nil, (fun _ h => by cases h), Nat.zero_le _, Nat.zero_le _,
      (fun _ h => by cases h), (fun _ h => by cases h), rfl⟩⟩
    (Iris.BI.forall_intro fun ms' => Iris.BI.wand_intro (Iris.BI.sep_comm.mp.trans (sep_pure_elim_l fun hsvc => Iris.BI.wand_intro ?_)))
  obtain ⟨rcx', r11', woken1, woken2, wRcx, wR11, _, _, _, hw1len, hw2len, hw1, hw2, rfl⟩ := (hsvc_iff ms').mp hsvc
  let gMem : GhostMtState := g.withShared { g.shared with mem := mem1 }
  have hwfMem : MtStateWf cpuPre gMem :=
    ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2.1, hwf.2.2.2.2.2.1,
     AtomSep.LinuxMem.writeBytes_userVaMapped hwf.2.2.2.2.2.2.1 uaddr2 (leBytes32 newVal),
     hwf.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.1,
     ghostMtCoupled_withShared (mtStateWf_coupled hwf) _⟩
  refine bupd_step (ptsTo32_write_update g uaddr2 oldVal newVal)
    (R := iprop((£ 1 : X86MtIPropFor Extra) ∗ regsOwnAt tid rb ∗ ownSpawnAuth (mtIsMultiThreaded g) ∗ blockedRegsPool g (g.nextTid - 1)))
    (entails_of_eq (by ac_rfl)) ?_
  have hwoken_app : ∀ wt ∈ woken1 ++ woken2, ∃ wts u, g.ms.threads wt = some wts ∧ wts.status = .Running ∧ wts.futexWait = some u := by
    intro wt hmem
    rcases List.mem_append.mp hmem with hm1 | hm2
    · let ⟨wts, h1, h2, h3, _⟩ := hw1 wt hm1; exact ⟨wts, uaddr, h1, h2, h3⟩
    · let ⟨wts, h1, h2, h3, _⟩ := hw2 wt hm2; exact ⟨wts, uaddr2, h1, h2, h3⟩
  have hms_eq : { gMem.ms with threads := fun t => if t == os then some (ts.syscallRet (BitVec.ofNat 64 (woken1.length + woken2.length)) (ts.rip + 2#64) rcx' r11')
        else if t ∈ woken1 ++ woken2 then (g.ms.threads t).map (fun wts => wakeThread wts (wRcx t) (wR11 t)) else g.ms.threads t } =
      { shared := { g.ms.shared with mem := mem1 },
        threads := fun t => if t == os then some (ts.syscallRet (BitVec.ofNat 64 (woken1.length + woken2.length)) (ts.rip + 2#64) rcx' r11')
          else if t ∈ woken1 ∨ t ∈ woken2 then (g.ms.threads t).map (fun wts => wakeThread wts (wRcx t) (wR11 t)) else g.ms.threads t } := by
    apply MtState.ext
    · rfl
    · funext t; simp [List.mem_append]
  refine (entails_of_eq (Q := iprop(ownMtStateAuth gMem ∗ ownSpawnAuth (mtIsMultiThreaded g) ∗
    blockedRegsPool g (g.nextTid - 1) ∗ (£ 1 : X86MtIPropFor Extra) ∗ regsOwnAt tid rb ∗ ptsTo32 uaddr2 (.own 1) newVal)) (by ac_rfl)).trans ?_
  have hfin := finish_wake_threads (prog := prog) (stop := stop) (childWp := childWp)
    (g := g) (gBase := gMem) (woken := woken1 ++ woken2) (wRcx := wRcx) (wR11 := wR11)
    (retVal := BitVec.ofNat 64 (woken1.length + woken2.length)) (rcx' := rcx') (r11' := r11')
    (Q := ptsTo32 uaddr2 (.own 1) newVal)
    (Post := fun tn => iprop(⌜tn = .running (rip + 2#64)⌝ ∗ (£ 1 : X86MtIPropFor Extra) ∗
      ptsTo32 uaddr2 (.own 1) newVal ∗
      ∃ (n : Nat) (rcx' r11' : BitVec 64), ⌜n ≤ maxWake1 + maxWake2⌝ ∗
        regsOwnAt tid (syscallRetRegs rb (BitVec.ofNat 64 n) rcx' r11')))
    hwf hwfMem halw hge hge rfl rfl rfl hl hrun hrip hfw hrb hvec hkm hwoken_app
    (sep_pure_intro_l rfl ((entails_of_eq (Q := iprop((£ 1 : X86MtIPropFor Extra) ∗ ptsTo32 uaddr2 (.own 1) newVal ∗
      regsOwnAt tid (syscallRetRegs rb (BitVec.ofNat 64 (woken1.length + woken2.length)) rcx' r11'))) (by ac_rfl)).trans
      (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
        (ex3_intro (woken1.length + woken2.length) rcx' r11' (sep_pure_intro_l (Nat.add_le_add hw1len hw2len) .rfl))))))
  simpa only [hms_eq] using hfin

/-- CPS `wpStop` rule for `FUTEX_WAKE_OP_PRIVATE`. -/
theorem wpStop_futex_wake_op_private [AlwaysSyscallPreserved always] {uaddr uaddr2 : BitVec 64}
    {oldVal newVal : BitVec 32} {doWake2 : Bool} {R : X86MtIPropFor Extra}
    (hthreads : prog.threading = .multiThread) (hext : prog.externAt? rip = none)
    (hnr : rb.readReg64 .rax = __NR_futex) (hop : rb.readReg32 .rsi = FUTEX_WAKE_OP_PRIVATE)
    (huaddr : rb.readReg64 .rdi = uaddr)
    (huaddr_align : uaddr.toNat % 4 = 0) (huaddr_va : uaddr.toNat + 4 ≤ X86_USER_VA_LIMIT.toNat)
    (huaddr2 : rb.readReg64 .r8 = uaddr2) (huaddr2_align : uaddr2.toNat % 4 = 0)
    (hcomp : futexWakeOpCompute (futexWakeOpDecode (rb.readReg32 .r9)).1 oldVal
      (futexWakeOpDecode (rb.readReg32 .r9)).2.2.1 = some newVal)
    (hcmp : futexWakeOpCmp (futexWakeOpDecode (rb.readReg32 .r9)).2.1 oldVal
      (futexWakeOpDecode (rb.readReg32 .r9)).2.2.2 = some doWake2)
    (hcont : ∀ (n : Nat) (rcx' r11' : BitVec 64),
      n ≤ (if (rb.readReg32 .rdx).toInt ≤ 0 then 1 else (rb.readReg32 .rdx).toNat) +
          (if !doWake2 then 0 else if (rb.readReg32 .r10).toInt ≤ 0 then 1 else (rb.readReg32 .r10).toNat) →
      iprop((£ 1 : X86MtIPropFor Extra) ∗ ptsTo32 uaddr2 (.own 1) newVal ∗
        regsOwnAt tid (syscallRetRegs rb (BitVec.ofNat 64 n) rcx' r11') ∗ R) ⊢
        wpStop prog stop tid E (rip + 2#64) always cpuPre) :
    iprop(codeBytes (Extra := Extra) rip syscallBytes ∗ regsOwnAt tid rb ∗ ptsTo32 uaddr2 (.own 1) oldVal ∗ R) ⊢
      wpStop prog stop tid E rip always cpuPre :=
  (entails_of_eq (Q := iprop((codeBytes rip syscallBytes ∗ regsOwnAt tid rb ∗ ptsTo32 uaddr2 (.own 1) oldVal) ∗ R)) (by ac_rfl)).trans
    (wpStop_bind_running
      (wpOneStep_futex_wake_op_private hthreads hext hnr hop huaddr huaddr_align huaddr_va huaddr2 huaddr2_align hcomp hcmp)
      ((entails_of_eq (Q := iprop(((£ 1 : X86MtIPropFor Extra) ∗ ptsTo32 uaddr2 (.own 1) newVal ∗ R) ∗
        ∃ (n : Nat) (rcx' r11' : BitVec 64),
          ⌜n ≤ (if (rb.readReg32 .rdx).toInt ≤ 0 then 1 else (rb.readReg32 .rdx).toNat) +
               (if !doWake2 then 0 else if (rb.readReg32 .r10).toInt ≤ 0 then 1 else (rb.readReg32 .r10).toNat)⌝ ∗
          regsOwnAt tid (syscallRetRegs rb (BitVec.ofNat 64 n) rcx' r11'))) (by ac_rfl)).trans
        (sep_exists_distrib_r.trans (Iris.BI.exists_elim fun n => ex2_elim_r fun rcx' r11' =>
          (entails_of_eq (Q := iprop(
            ⌜n ≤ (if (rb.readReg32 .rdx).toInt ≤ 0 then 1 else (rb.readReg32 .rdx).toNat) +
                 (if !doWake2 then 0 else if (rb.readReg32 .r10).toInt ≤ 0 then 1 else (rb.readReg32 .r10).toNat)⌝ ∗
            ((£ 1 : X86MtIPropFor Extra) ∗ ptsTo32 uaddr2 (.own 1) newVal ∗
              regsOwnAt tid (syscallRetRegs rb (BitVec.ofNat 64 n) rcx' r11') ∗ R))) (by ac_rfl)).trans
            (sep_pure_elim_l fun hle => hcont n rcx' r11' hle)))))

/-! ## 4. `SYS_exit` (`__NR_exit = 60`) & `SYS_exit_group` (`__NR_exit_group = 231`) -/

private theorem mtStateAuth_update_thread_exit {g : GhostMtState} {os : Tid} {ts : ThreadState} {code : BitVec 64}
    {ge' : Option ExecStatus} (hl : g.lthreads tid = some (os, ts)) :
    let g' : GhostMtState := (g.withShared { g.shared with groupExit := ge' }).setThread tid { ts with status := .Exited code, futexWait := none }
    ownMtStateAuth (Extra := Extra) g ⊢ |==> ownMtStateAuth g' := by
  intro g'
  have hts : g.threads tid = some ts := GhostMtState.threads_eq_some_of_lthreads hl
  have hg'_sh : g'.shared = { g.shared with groupExit := ge' } := by simp [g']
  have hunit := ownMtStateAuth_frag_update (Extra := Extra) (g := g) (g' := g') (f1 := {}) (f2 := {}) fun frame hrel => by
    rw [← X86MtMachineFrag.unit_eq, UORA.unit_left_id] at hrel ⊢
    refine ⟨by rw [hg'_sh]; exact hrel.1, ⟨by rw [hg'_sh]; exact hrel.2.1.1, fun t t0 ht0 => ?_⟩, fun t htne => ?_, hrel.2.2.2.1,
      by rw [hg'_sh]; exact linuxMemRel_congr_shared (os1 := g.toLinuxOsState) (os2 := g'.toLinuxOsState) hrel.2.2.2.1
          (by unfold GhostMtState.toLinuxOsState MtState.toLinuxOsState; rw [show g'.ms.shared = g'.shared from rfl, hg'_sh]; rfl)
          (by unfold GhostMtState.toLinuxOsState MtState.toLinuxOsState; rw [show g'.ms.shared = g'.shared from rfl, hg'_sh]; rfl)
          (by unfold GhostMtState.toLinuxOsState MtState.toLinuxOsState; rw [show g'.ms.shared = g'.shared from rfl, hg'_sh]; rfl)
          (by unfold GhostMtState.toLinuxOsState MtState.toLinuxOsState; rw [show g'.ms.shared = g'.shared from rfl, hg'_sh]; rfl)
          (by unfold GhostMtState.toLinuxOsState MtState.toLinuxOsState; rw [show g'.ms.shared = g'.shared from rfl, hg'_sh]; rfl)
          (by unfold GhostMtState.toLinuxOsState MtState.toLinuxOsState; rw [show g'.ms.shared = g'.shared from rfl, hg'_sh]; rfl)
          (by unfold GhostMtState.toLinuxOsState MtState.toLinuxOsState; rw [show g'.ms.shared = g'.shared from rfl, hg'_sh]; rfl)
          hrel.2.2.2.2⟩
    · rw [GhostMtState.setThread_threads_of_some (show (g.withShared { g.shared with groupExit := ge' }).lthreads tid = some (os, ts) from hl)] at ht0
      by_cases ht : t = tid
      · subst t; simp at ht0; subst ht0; exact hrel.2.1.2 tid ts hts
      · simp [ht] at ht0; exact hrel.2.1.2 t t0 ht0
    · obtain ⟨t0, ht0, htr⟩ := hrel.2.2.1 t htne; by_cases ht : t = tid
      · subst t; rw [hts] at ht0; cases ht0
        exact ⟨{ ts with status := .Exited code, futexWait := none },
          by rw [GhostMtState.setThread_threads_of_some (show (g.withShared { g.shared with groupExit := ge' }).lthreads tid = some (os, ts) from hl)]; simp, htr⟩
      · exact ⟨t0, by rw [GhostMtState.setThread_threads_ne _ _ ht]; exact ht0, htr⟩
  exact (Iris.BI.sep_emp.mpr.trans (by simpa only [ownMtFrag_unit] using hunit)).trans (Iris.BIUpdate.mono Iris.BI.sep_emp.mp)

private theorem mtStateWf_thread_exit {g : GhostMtState} {os : Tid} {ts : ThreadState} {code : BitVec 64} {ge' : Option ExecStatus}
    (hwf : MtStateWf cpuPre g) (hl : g.lthreads tid = some (os, ts)) (hrun : ts.status = .Running) (hge_ne : ge' ≠ some .Running)
    (hlive : ge' = none → ∃ t0 ts0, t0 ≠ tid ∧ g.threads t0 = some ts0 ∧ ts0.status = .Running) :
    MtStateWf cpuPre ((g.withShared { g.shared with groupExit := ge' }).setThread tid { ts with status := .Exited code, futexWait := none }) := by
  have hts : g.threads tid = some ts := GhostMtState.threads_eq_some_of_lthreads hl
  have ⟨hlo, hlt⟩ := mtStateWf_tid_bounds hwf hts
  have hl_sh : (g.withShared { g.shared with groupExit := ge' }).lthreads tid = some (os, ts) := hl
  refine ⟨by simp; exact hwf.1, by simp; exact hwf.2.1,
    by rw [GhostMtState.setThread_threads_of_some hl_sh]; simp [Nat.ne_of_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one hlo), hwf.2.2.1],
    fun t ht => by
      simp only [GhostMtState.setThread_nextTid, GhostMtState.withShared_nextTid] at ht
      rw [GhostMtState.setThread_threads_of_some hl_sh]; simp [Nat.ne_of_gt (Nat.lt_of_lt_of_le hlt ht), hwf.2.2.2.1 t ht],
    fun t t0 ht0 hnr => by
      rw [GhostMtState.setThread_threads_of_some hl_sh] at ht0
      by_cases ht : t = tid
      · subst t; simp at ht0; subst ht0; rfl
      · simp [ht] at ht0; exact hwf.2.2.2.2.1 t t0 ht0 hnr,
    fun t t0 ht0 hr => by
      rw [GhostMtState.setThread_threads_of_some hl_sh] at ht0
      by_cases ht : t = tid
      · subst t; simp at ht0; subst ht0; cases hr
      · simp [ht] at ht0; exact hwf.2.2.2.2.2.1 t t0 ht0 hr,
    by simp; exact hwf.2.2.2.2.2.2.1,
    ⟨by simp; exact hwf.2.2.2.2.2.2.2.1.1, fun t t0 ht0 => by
      rw [GhostMtState.setThread_threads_of_some hl_sh] at ht0
      by_cases ht : t = tid
      · subst t; simp at ht0; subst ht0; exact hwf.2.2.2.2.2.2.2.1.2 tid ts hts
      · simp [ht] at ht0; exact hwf.2.2.2.2.2.2.2.1.2 t t0 ht0⟩,
    by simp; exact hge_ne,
    fun hge1 => by
      simp only [GhostMtState.setThread_shared, GhostMtState.withShared_shared] at hge1
      obtain ⟨t0, ts0, hne, ht0, hr0⟩ := hlive hge1
      exact ⟨t0, ts0, by rw [GhostMtState.setThread_threads_of_some hl_sh]; simp [hne, ht0], hr0⟩,
    ghostMtCoupled_setThread (ghostMtCoupled_withShared (mtStateWf_coupled hwf) _) hl_sh hrun⟩

/-- General atomic `wpOneStepStop` rule for `SYS_exit` (`__NR_exit = 60`). -/
theorem wpOneStep_exit_thread (hthreads : prog.threading = .multiThread) (hext : prog.externAt? rip = none)
    (hnr : rb.readReg64 .rax = __NR_exit)
    (hcct : ∀ g tr os ts, MtStateWf cpuPre g → always g.ms tr → g.shared.groupExit = none →
      g.lthreads tid = some (os, ts) → ts.status = .Running → ts.clearChildTid = none)
    (hStopIfLast : ∀ g tr os ts, MtStateWf cpuPre g → always g.ms tr → g.shared.groupExit = none →
      g.lthreads tid = some (os, ts) → ts.status = .Running → g.ms.noOtherLiveThreads os →
      let code := rb.readReg64 .rdi &&& 0xff#64
      let ms' : MtState := { g.ms with
        shared := { g.ms.shared with groupExit := some (.Exited code) },
        threads := fun t => if t == os then some { ts with status := .Exited code, futexWait := none } else g.ms.threads t }
      stop ms' (tr ++ mtStepEffects prog g.ms os ms'))
    (halw : ∀ g tr os ts (isLast : Bool), MtStateWf cpuPre g → always g.ms tr → g.shared.groupExit = none →
      g.lthreads tid = some (os, ts) → ts.status = .Running → (isLast = true ↔ g.ms.noOtherLiveThreads os) →
      let code := rb.readReg64 .rdi &&& 0xff#64
      let ms' : MtState := { g.ms with
        shared := { g.ms.shared with groupExit := if isLast then some (.Exited code) else none },
        threads := fun t => if t == os then some { ts with status := .Exited code, futexWait := none } else g.ms.threads t }
      always ms' (tr ++ mtStepEffects prog g.ms os ms')) :
    iprop(codeBytes (Extra := Extra) rip syscallBytes ∗ regsOwnAt tid rb) ⊢
      wpOneStepStop prog stop childWp tid E rip (fun tn => iprop(⌜tn = .exited⌝)) always cpuPre := by
  refine (Iris.BI.sep_emp.mpr.trans (entails_of_eq (by ac_rfl))).trans
    (wpOneStep_svc_intro (P := iprop(emp)) hext fun g tr os ts hwf halw0 hge hl hrun _ hfw hrb _ _ _ => ?_)
  have hts : g.threads tid = some ts := GhostMtState.threads_eq_some_of_lthreads hl
  have hct := hcct g tr os ts hwf halw0 hge hl hrun; let code := rb.readReg64 .rdi &&& 0xff#64
  have hsvc_iff : ∀ ms', MtSvcStep prog g.ms os ts 2 ms' ↔ ∃ isLast : Bool, (isLast = true ↔ g.ms.noOtherLiveThreads os) ∧
      ms' = { g.ms with
        shared := { g.ms.shared with groupExit := if isLast then some (.Exited code) else none },
        threads := fun t => if t == os then some { ts with status := .Exited code, futexWait := none } else g.ms.threads t } := fun ms' => by
    have hge_ms : g.ms.shared.groupExit = none := hge
    unfold MtSvcStep MtExitThreadStep
    simp only [hthreads, (readReg64_of_x86Regs hrb .rax).trans hnr, readReg64_of_x86Regs hrb .rdi,
      show (__NR_exit == __NR_clone) = false from by decide, beq_self_eq_true, ↓reduceIte, hct, hge_ms, Bool.and_false, Bool.false_eq_true, code]
    exact ⟨fun ⟨b, h, e⟩ => ⟨b, h, by cases b <;> exact e⟩, fun ⟨b, h, e⟩ => ⟨b, h, by cases b <;> exact e⟩⟩
  refine sep_pure_intro_l (by classical exact ⟨_, (hsvc_iff _).mpr ⟨decide (g.ms.noOtherLiveThreads os), decide_eq_true_iff, rfl⟩⟩)
    (Iris.BI.forall_intro fun ms' => Iris.BI.wand_intro (Iris.BI.sep_comm.mp.trans (sep_pure_elim_l fun hsvc => Iris.BI.wand_intro ?_)))
  obtain ⟨isLast, hisLast, rfl⟩ := (hsvc_iff ms').mp hsvc
  let ge' : Option ExecStatus := if isLast then some (.Exited code) else none
  let ts' : ThreadState := { ts with status := .Exited code, futexWait := none }
  let g1 : GhostMtState := (g.withShared { g.shared with groupExit := ge' }).setThread tid ts'
  have hg1_ms : g1.ms = { g.ms with shared := { g.ms.shared with groupExit := ge' }, threads := fun t => if t == os then some ts' else g.ms.threads t } := by
    rw [GhostMtState.setThread_ms_of_some (show (g.withShared { g.shared with groupExit := ge' }).lthreads tid = some (os, ts) from hl)]; rfl
  have hwf1 : MtStateWf cpuPre g1 := mtStateWf_thread_exit hwf hl hrun (by cases isLast <;> simp [ge']) fun hge1 => by
    cases hlast : isLast with
    | true => simp [ge', hlast] at hge1
    | false =>
      have hno_iff := ghostMtCoupled_noOtherLiveThreads_iff (mtStateWf_coupled hwf) hl hrun
      exact Classical.byContradiction fun hnone =>
        (fun h => by have := hisLast.mpr (hno_iff.mpr h); rw [hlast] at this; cases this) fun t ts0 hne ht0 hr0 => hnone ⟨t, ts0, hne, ht0, hr0⟩
  have hstop1 : g1.procStatus = .Running ∨ stop g1.ms (tr ++ mtStepEffects prog g.ms os g1.ms) := by
    cases hlast : isLast with
    | false => exact Or.inl (by unfold GhostMtState.procStatus MtState.procStatus SharedLinuxState.procStatus; rw [hg1_ms]; simp [ge', hlast])
    | true =>
      rw [hg1_ms]
      exact Or.inr (by simpa [ge', hlast, ts', code] using hStopIfLast g tr os ts hwf halw0 hge hl hrun (hisLast.mp hlast))
  have hblk1 : blockedRegsPool (Extra := Extra) g (g.nextTid - 1) ⊢ (if g1.shared.groupExit.isNone then blockedRegsPool g1 (g1.nextTid - 1) else emp) := by
    rw [show g1.nextTid = g.nextTid by simp [g1], show g1.shared.groupExit = ge' by simp [g1]]
    cases isLast with
    | true => simp [ge']; exact Iris.BI.Affine.affine
    | false =>
      simp only [g1, ge', Bool.false_eq_true, ↓reduceIte, Option.isNone_none]
      exact entails_of_eq (blockedRegsPool_congr fun t _ _ => by
        rw [blockedRegOfThread_eq, blockedRegOfThread_eq,
          GhostMtState.setThread_threads_of_some (show (g.withShared { g.shared with groupExit := none }).lthreads tid = some (os, ts) from hl)]
        by_cases ht : t = tid
        · subst t; simp [hts, hfw, ts']
        · simp [ht]).symm
  refine bupd_step (mtStateAuth_update_thread_exit (code := code) (ge' := ge') hl)
    (R := iprop((£ 1 : X86MtIPropFor Extra) ∗ regsOwnAt tid rb ∗ ownSpawnAuth (mtIsMultiThreaded g) ∗ blockedRegsPool g (g.nextTid - 1) ∗ emp)) (entails_of_eq (by ac_rfl)) ?_
  refine Iris.BI.Entails.trans ?_ Iris.BIUpdate.intro
  have halw1 : always g1.ms (tr ++ mtStepEffects prog g.ms os g1.ms) := by
    rw [hg1_ms]; exact halw g tr os ts isLast hwf halw0 hge hl hrun hisLast
  have hsi1 := mtStateInterpStop_intro (Extra := Extra) (prog := prog) (stop := stop) (always := always) (cpuPre := cpuPre)
    (tr := tr ++ mtStepEffects prog g.ms os g1.ms) hwf1 halw1 hstop1
  rw [show mtIsMultiThreaded g1 = mtIsMultiThreaded g by simp [mtIsMultiThreaded, g1]] at hsi1
  have hwk1 : (iprop(emp) : X86MtIPropFor Extra) ⊢ wokenRegsPool g g1 tid (g.nextTid - 1) :=
    wokenRegsPool_same_other fun t _ _ hne => by rw [GhostMtState.setThread_threads_ne _ _ hne]; rfl
  have htn1 : threadNext g1 tid = .exited := by
    have her : (ExecStatus.Exited code == ExecStatus.Running) = false := rfl
    rw [threadNext_eq, show g1.shared.groupExit = ge' by simp [g1],
      GhostMtState.setThread_threads_of_some (show (g.withShared { g.shared with groupExit := ge' }).lthreads tid = some (os, ts) from hl)]
    cases isLast <;> simp [ge', ts', her]
  have hbody : iprop((ownMtStateAuth (Extra := Extra) g1 ∗ ownSpawnAuth (mtIsMultiThreaded g) ∗ blockedRegsPool g (g.nextTid - 1)) ∗
      ((£ 1 : X86MtIPropFor Extra) ∗ regsOwnAt tid rb ∗ emp)) ⊢
      iprop(MtStateInterpStop prog stop g1 (tr ++ mtStepEffects prog g.ms os g1.ms) always cpuPre ∗
        ⌜threadNext g1 tid = .exited⌝ ∗ wokenRegsPool g g1 tid (g.nextTid - 1) ∗
        (if g1.nextTid > g.nextTid then threadCont childWp g1 g.nextTid ⊤ else emp)) := by
    rw [htn1, show iprop(if g1.nextTid > g.nextTid then threadCont childWp g1 g.nextTid ⊤ else emp) = iprop(emp) by
      exact ite_eq_right (fun hc => absurd hc (by simp [g1]))]
    exact (Iris.BI.sep_mono ((Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl hblk1)).trans hsi1) Iris.BI.Affine.affine).trans
      (Iris.BI.sep_mono .rfl (Iris.BI.emp_sep.mpr.trans (Iris.BI.sep_mono (Iris.BI.pure_intro rfl) (Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono hwk1 .rfl)))))
  have hbody' : iprop((ownMtStateAuth (Extra := Extra) g1 ∗ ownSpawnAuth (mtIsMultiThreaded g) ∗ blockedRegsPool g (g.nextTid - 1)) ∗
      ((£ 1 : X86MtIPropFor Extra) ∗ regsOwnAt tid rb ∗ emp)) ⊢
      iprop(MtStateInterpStop prog stop g1 (tr ++ mtStepEffects prog g.ms os { g.ms with shared := { g.ms.shared with groupExit := ge' }, threads := fun t => if t == os then some ts' else g.ms.threads t }) always cpuPre ∗
        ⌜threadNext g1 tid = .exited⌝ ∗ wokenRegsPool g g1 tid (g.nextTid - 1) ∗
        (if g1.nextTid > g.nextTid then threadCont childWp g1 g.nextTid ⊤ else emp)) := by
    rw [← hg1_ms]; exact hbody
  refine (entails_of_eq (Q := iprop((ownMtStateAuth g1 ∗ ownSpawnAuth (mtIsMultiThreaded g) ∗ blockedRegsPool g (g.nextTid - 1)) ∗ ((£ 1 : X86MtIPropFor Extra) ∗ regsOwnAt tid rb ∗ emp))) (by ac_rfl)).trans ?_
  have hp1 : g1.ms = { g.ms with shared := { g.ms.shared with groupExit := ge' }, threads := fun t => if t == os then some ts' else g.ms.threads t } ∧ GhostStepCompat g g1 tid :=
    ⟨hg1_ms, ghostStepCompat_withShared_setThread g _ tid ts'⟩
  refine (hbody'.trans (sep_pure_intro_l hp1 .rfl)).trans ?_
  exact Iris.BI.exists_intro (Ψ := fun g' =>
    iprop(⌜g'.ms = { g.ms with shared := { g.ms.shared with groupExit := ge' }, threads := fun t => if t == os then some ts' else g.ms.threads t } ∧ GhostStepCompat g g' tid⌝ ∗
      MtStateInterpStop prog stop g' (tr ++ mtStepEffects prog g.ms os { g.ms with shared := { g.ms.shared with groupExit := ge' }, threads := fun t => if t == os then some ts' else g.ms.threads t }) always cpuPre ∗
      ⌜threadNext g' tid = .exited⌝ ∗ wokenRegsPool g g' tid (g.nextTid - 1) ∗
      (if g'.nextTid > g.nextTid then threadCont childWp g' g.nextTid ⊤ else emp))) g1

/-- General `wpStop` rule for `SYS_exit` (`__NR_exit = 60`). -/
theorem wpStop_exit_thread (hthreads : prog.threading = .multiThread) (hext : prog.externAt? rip = none)
    (hnr : rb.readReg64 .rax = __NR_exit)
    (hcct : ∀ g tr os ts, MtStateWf cpuPre g → always g.ms tr → g.shared.groupExit = none →
      g.lthreads tid = some (os, ts) → ts.status = .Running → ts.clearChildTid = none)
    (hStopIfLast : ∀ g tr os ts, MtStateWf cpuPre g → always g.ms tr → g.shared.groupExit = none →
      g.lthreads tid = some (os, ts) → ts.status = .Running → g.ms.noOtherLiveThreads os →
      let code := rb.readReg64 .rdi &&& 0xff#64
      let ms' : MtState := { g.ms with
        shared := { g.ms.shared with groupExit := some (.Exited code) },
        threads := fun t => if t == os then some { ts with status := .Exited code, futexWait := none } else g.ms.threads t }
      stop ms' (tr ++ mtStepEffects prog g.ms os ms'))
    (halw : ∀ g tr os ts (isLast : Bool), MtStateWf cpuPre g → always g.ms tr → g.shared.groupExit = none →
      g.lthreads tid = some (os, ts) → ts.status = .Running → (isLast = true ↔ g.ms.noOtherLiveThreads os) →
      let code := rb.readReg64 .rdi &&& 0xff#64
      let ms' : MtState := { g.ms with
        shared := { g.ms.shared with groupExit := if isLast then some (.Exited code) else none },
        threads := fun t => if t == os then some { ts with status := .Exited code, futexWait := none } else g.ms.threads t }
      always ms' (tr ++ mtStepEffects prog g.ms os ms')) :
    iprop(codeBytes (Extra := Extra) rip syscallBytes ∗ regsOwnAt tid rb) ⊢ wpStop prog stop tid E rip always cpuPre :=
  (Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono (wpOneStep_exit_thread hthreads hext hnr hcct hStopIfLast halw)
    (Iris.BI.forall_intro fun tn => Iris.BI.wand_intro (Iris.BI.sep_comm.mp.trans (sep_pure_elim_l fun htn => by subst htn; rw [threadContOf_exited]))))).trans wpStop_bind_step

/-- Worker-thread `SYS_exit` (`__NR_exit = 60`) rule under `WorkerExitAlways`: any non-main thread exits cleanly. -/
theorem wpStop_exit_worker (hthreads : prog.threading = .multiThread) (hext : prog.externAt? rip = none)
    (hne_main : tid ≠ mainTid) (hnr : rb.readReg64 .rax = __NR_exit) :
    iprop(codeBytes (Extra := Extra) rip syscallBytes ∗ regsOwnAt tid rb) ⊢ wpStop prog stop tid E rip WorkerExitAlways cpuPre :=
  wpStop_exit_thread hthreads hext hnr
    (fun g _ os ts hwf halw _ hl hrun =>
      have hos_ne : os ≠ mainTid := fun heq => hne_main (((mtStateWf_coupled hwf).1 tid os ts hl).mp heq)
      (halw : WorkerExitAlways _ _).2 os ts hos_ne ((mtStateWf_coupled hwf).2.1 tid os ts hl hrun).2.2)
    (fun g _ os ts hwf halw hge hl _ hlast =>
      have hos_ne : os ≠ mainTid := fun heq => hne_main (((mtStateWf_coupled hwf).1 tid os ts hl).mp heq)
      let ⟨mts, hmts, hrun⟩ := (halw : WorkerExitAlways _ _).1 hge; absurd hrun (hlast mainTid mts hos_ne.symm hmts))
    fun g _ os ts _ hwf halw hge hl hrun _ =>
      have hos_ne : os ≠ mainTid := fun heq => hne_main (((mtStateWf_coupled hwf).1 tid os ts hl).mp heq)
      have hms_ts : g.ms.threads os = some ts := ((mtStateWf_coupled hwf).2.1 tid os ts hl hrun).2.2
      AlwaysSyscallPreserved.preserved halw
        (fun _ => ⟨hge, fun mts hmts hr => ⟨mts, by simp [hos_ne.symm, hmts], hr⟩⟩)
        (fun t t0 _ ht0 => by
          by_cases ht : t = os
          · subst t; simp at ht0; subst ht0; exact Or.inr ⟨ts, hms_ts, rfl⟩
          · simp [ht] at ht0; exact Or.inr ⟨t0, ht0, rfl⟩)

/-- Atomic `wpOneStepStop` rule for whole-process `SYS_exit_group` (`__NR_exit_group = 231`). -/
theorem wpOneStep_exit_group [AlwaysSyscallPreserved always] {R : X86MtIPropFor Extra}
    (hthreads : prog.threading = .multiThread) (hext : prog.externAt? rip = none) (hnr : rb.readReg64 .rax = __NR_exit_group)
    (hR : ∀ (g : GhostMtState) (tr : List X86.Effect) (os : Tid) (ts : ThreadState),
      MtStateWf cpuPre g → always g.ms tr → g.shared.groupExit = none → g.lthreads tid = some (os, ts) → ts.status = .Running → ts.rip = rip →
      let code := rb.readReg64 .rdi &&& 0xff#64
      let ms' : MtState := { g.ms with
        shared := { g.ms.shared with groupExit := some (.Exited code) },
        threads := fun t => if t == os then some { ts with status := .Exited code, futexWait := none } else g.ms.threads t }
      iprop(ownMtStateAuth (Extra := Extra) g ∗ R) ⊢ ⌜stop ms' (tr ++ mtStepEffects prog g.ms os ms')⌝) :
    iprop(codeBytes (Extra := Extra) rip syscallBytes ∗ regsOwnAt tid rb ∗ R) ⊢
      wpOneStepStop prog stop childWp tid E rip (fun tn => iprop(⌜tn = .exited⌝)) always cpuPre := by
  refine wpOneStep_svc_intro hext fun g tr os ts hwf halw hge hl hrun hrip _ hrb _ _ _ => ?_
  have hms_ts : g.ms.threads os = some ts := ((mtStateWf_coupled hwf).2.1 tid os ts hl hrun).2.2
  refine pure_have (A := iprop(ownMtStateAuth g ∗ R)) (R := iprop(regsOwnAt tid rb ∗ ownSpawnAuth (mtIsMultiThreaded g) ∗ blockedRegsPool g (g.nextTid - 1)))
    (entails_of_eq (by ac_rfl)) (hR g tr os ts hwf halw hge hl hrun hrip) fun hstop' => ?_
  let code := rb.readReg64 .rdi &&& 0xff#64
  let ts' : ThreadState := { ts with status := .Exited code, futexWait := none }
  let g1 : GhostMtState := (g.withShared { g.shared with groupExit := some (.Exited code) }).setThread tid ts'
  let ms1 : MtState := { g.ms with shared := { g.ms.shared with groupExit := some (.Exited code) }, threads := fun t => if t == os then some ts' else g.ms.threads t }
  have hg1_ms : g1.ms = ms1 := by
    rw [GhostMtState.setThread_ms_of_some (show (g.withShared { g.shared with groupExit := some (.Exited code) }).lthreads tid = some (os, ts) from hl)]; rfl
  have hsvc_iff : ∀ ms', MtSvcStep prog g.ms os ts 2 ms' ↔ ms' = ms1 := fun ms' => by
    unfold MtSvcStep MtExitGroupStep
    simp only [hthreads, (readReg64_of_x86Regs hrb .rax).trans hnr, readReg64_of_x86Regs hrb .rdi,
      show (__NR_exit_group == __NR_clone) = false from by decide, show (__NR_exit_group == __NR_exit) = false from by decide, beq_self_eq_true, ↓reduceIte, ms1, ts', code]; rfl
  refine sep_pure_intro_l ⟨ms1, (hsvc_iff ms1).mpr rfl⟩ (Iris.BI.forall_intro fun ms' => Iris.BI.wand_intro
    (Iris.BI.sep_comm.mp.trans (sep_pure_elim_l fun hsvc => Iris.BI.wand_intro ?_)))
  have := (hsvc_iff ms').mp hsvc; subst this
  have hwf1 : MtStateWf cpuPre g1 := mtStateWf_thread_exit hwf hl hrun (by simp) fun h => by cases h
  have halw1 : always g1.ms (tr ++ mtStepEffects prog g.ms os ms1) := by
    rw [hg1_ms]
    exact AlwaysSyscallPreserved.preserved halw (fun h => by simp [ms1] at h) fun t t0 _ ht0 => by
      simp only [ms1] at ht0; by_cases ht : t = os
      · subst t; simp at ht0; subst ht0; exact Or.inr ⟨ts, hms_ts, rfl⟩
      · simp [ht] at ht0; exact Or.inr ⟨t0, ht0, rfl⟩
  have hwk1 : (iprop(emp) : X86MtIPropFor Extra) ⊢ wokenRegsPool g g1 tid (g.nextTid - 1) :=
    wokenRegsPool_same_other fun t _ _ hne => by rw [GhostMtState.setThread_threads_ne _ _ hne]; rfl
  refine bupd_step (mtStateAuth_update_thread_exit (code := code) (ge' := some (.Exited code)) hl)
    (R := iprop((£ 1 : X86MtIPropFor Extra) ∗ R ∗ regsOwnAt tid rb ∗ ownSpawnAuth (mtIsMultiThreaded g) ∗ blockedRegsPool g (g.nextTid - 1))) (entails_of_eq (by ac_rfl)) ?_
  refine Iris.BI.Entails.trans ?_ Iris.BIUpdate.intro
  have hsi1 := mtStateInterpStop_intro (Extra := Extra) (prog := prog) (stop := stop) (always := always) (cpuPre := cpuPre)
    (tr := tr ++ mtStepEffects prog g.ms os ms1) hwf1 halw1 (Or.inr (by rw [hg1_ms]; exact hstop'))
  rw [show g1.shared.groupExit = some (.Exited code) by simp [g1], show mtIsMultiThreaded g1 = mtIsMultiThreaded g by simp [mtIsMultiThreaded, g1]] at hsi1
  simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at hsi1
  have htn1 : threadNext g1 tid = .exited := by rw [threadNext_eq, show g1.shared.groupExit = some (.Exited code) by simp [g1]]; rfl
  have hbody : iprop((ownMtStateAuth (Extra := Extra) g1 ∗ ownSpawnAuth (mtIsMultiThreaded g)) ∗
      ((£ 1 : X86MtIPropFor Extra) ∗ R ∗ regsOwnAt tid rb ∗ blockedRegsPool g (g.nextTid - 1))) ⊢
      iprop(MtStateInterpStop prog stop g1 (tr ++ mtStepEffects prog g.ms os ms1) always cpuPre ∗
        ⌜threadNext g1 tid = .exited⌝ ∗ wokenRegsPool g g1 tid (g.nextTid - 1) ∗
        (if g1.nextTid > g.nextTid then threadCont childWp g1 g.nextTid ⊤ else emp)) := by
    rw [htn1, show iprop(if g1.nextTid > g.nextTid then threadCont childWp g1 g.nextTid ⊤ else emp) = iprop(emp) by
      exact ite_eq_right (fun hc => absurd hc (by simp [g1]))]
    exact (Iris.BI.sep_mono ((Iris.BI.sep_mono .rfl Iris.BI.sep_emp.mpr).trans hsi1) Iris.BI.Affine.affine).trans
      (Iris.BI.sep_mono .rfl (sep_pure_intro_l (φ := ThreadNext.exited = .exited) rfl (Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono hwk1 .rfl))))
  exact (entails_of_eq (Q := iprop((ownMtStateAuth g1 ∗ ownSpawnAuth (mtIsMultiThreaded g)) ∗ ((£ 1 : X86MtIPropFor Extra) ∗ R ∗ regsOwnAt tid rb ∗ blockedRegsPool g (g.nextTid - 1)))) (by ac_rfl)).trans
    ((hbody.trans (sep_pure_intro_l ⟨hg1_ms, ghostStepCompat_withShared_setThread g _ tid ts'⟩ .rfl)).trans
      (Iris.BI.exists_intro (Ψ := fun g' =>
        iprop(⌜g'.ms = ms1 ∧ GhostStepCompat g g' tid⌝ ∗
          MtStateInterpStop prog stop g' (tr ++ mtStepEffects prog g.ms os ms1) always cpuPre ∗
          ⌜threadNext g' tid = .exited⌝ ∗ wokenRegsPool g g' tid (g.nextTid - 1) ∗
          (if g'.nextTid > g.nextTid then threadCont childWp g' g.nextTid ⊤ else emp))) g1))

/-- General `wpStop` rule for whole-process `SYS_exit_group` (`__NR_exit_group = 231`). -/
theorem wpStop_exit_group [AlwaysSyscallPreserved always] {R : X86MtIPropFor Extra}
    (hthreads : prog.threading = .multiThread) (hext : prog.externAt? rip = none) (hnr : rb.readReg64 .rax = __NR_exit_group)
    (hR : ∀ (g : GhostMtState) (tr : List X86.Effect) (os : Tid) (ts : ThreadState),
      MtStateWf cpuPre g → always g.ms tr → g.shared.groupExit = none → g.lthreads tid = some (os, ts) → ts.status = .Running → ts.rip = rip →
      let code := rb.readReg64 .rdi &&& 0xff#64
      let ms' : MtState := { g.ms with
        shared := { g.ms.shared with groupExit := some (.Exited code) },
        threads := fun t => if t == os then some { ts with status := .Exited code, futexWait := none } else g.ms.threads t }
      iprop(ownMtStateAuth (Extra := Extra) g ∗ R) ⊢ ⌜stop ms' (tr ++ mtStepEffects prog g.ms os ms')⌝) :
    iprop(codeBytes (Extra := Extra) rip syscallBytes ∗ regsOwnAt tid rb ∗ R) ⊢ wpStop prog stop tid E rip always cpuPre :=
  (Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono (wpOneStep_exit_group hthreads hext hnr hR)
    (Iris.BI.forall_intro fun tn => Iris.BI.wand_intro (Iris.BI.sep_comm.mp.trans (sep_pure_elim_l fun htn => by subst htn; rw [threadContOf_exited]))))).trans wpStop_bind_step

/-- Convenience `wpStop` rule for `SYS_exit_group` consuming `stderrOwn errBs`. -/
theorem wpStop_exit_group_stderr [AlwaysSyscallPreserved always] {errBs : List (BitVec 8)}
    (hthreads : prog.threading = .multiThread) (hext : prog.externAt? rip = none) (hnr : rb.readReg64 .rax = __NR_exit_group)
    (hstop : ∀ (ms' : MtState) (tr' : List X86.Effect), ms'.shared.groupExit = some (.Exited (rb.readReg64 .rdi &&& 0xff#64)) →
      ProcessOutcome.traceStreamBytes .stderr ms'.shared.trace = errBs → stop ms' tr') :
    iprop(codeBytes (Extra := Extra) rip syscallBytes ∗ regsOwnAt tid rb ∗ stderrOwn errBs) ⊢ wpStop prog stop tid E rip always cpuPre :=
  wpStop_exit_group hthreads hext hnr fun g _ _ _ _ _ _ _ _ _ => (stderrOwn_agree g errBs).trans (Iris.BI.pure_mono fun herr => hstop _ _ rfl herr)

/-- Convenience `wpStop` rule for `SYS_exit_group` consuming `stdoutOwn outBs ∗ stderrOwn errBs`. -/
theorem wpStop_exit_group_stdio [AlwaysSyscallPreserved always] {outBs errBs : List (BitVec 8)}
    (hthreads : prog.threading = .multiThread) (hext : prog.externAt? rip = none) (hnr : rb.readReg64 .rax = __NR_exit_group)
    (hstop : ∀ (ms' : MtState) (tr' : List X86.Effect), ms'.shared.groupExit = some (.Exited (rb.readReg64 .rdi &&& 0xff#64)) →
      ProcessOutcome.traceStreamBytes .stdout ms'.shared.trace = outBs → ProcessOutcome.traceStreamBytes .stderr ms'.shared.trace = errBs → stop ms' tr') :
    iprop(codeBytes (Extra := Extra) rip syscallBytes ∗ regsOwnAt tid rb ∗ stdoutOwn outBs ∗ stderrOwn errBs) ⊢ wpStop prog stop tid E rip always cpuPre :=
  (entails_of_eq (by ac_rfl)).trans (wpStop_exit_group (R := iprop(stdoutOwn outBs ∗ stderrOwn errBs)) hthreads hext hnr fun g _ _ _ _ _ _ _ _ _ =>
    pure_have (A := iprop(ownMtStateAuth g ∗ stdoutOwn outBs)) (R := stderrOwn errBs) (entails_of_eq (by ac_rfl)) (stdoutOwn_agree g outBs) fun hout =>
      (entails_of_eq (Q := iprop(stdoutOwn outBs ∗ (ownMtStateAuth g ∗ stderrOwn errBs))) (by ac_rfl)).trans
        (Iris.BI.sep_elim_right.trans ((stderrOwn_agree g errBs).trans (Iris.BI.pure_mono fun herr => hstop _ _ rfl hout herr))))

/-- Convenience `wpStop` rule for `SYS_exit_group` consuming `stdoutOwn`, `stderrOwn`, and `fsOwn`. -/
theorem wpStop_exit_group_full [AlwaysSyscallPreserved always] {outBs errBs : List (BitVec 8)} {dq : DFrac} {entries : FsPath → Option FsEntry}
    (hthreads : prog.threading = .multiThread) (hext : prog.externAt? rip = none) (hnr : rb.readReg64 .rax = __NR_exit_group)
    (hstop : ∀ (ms' : MtState) (tr' : List X86.Effect), ms'.shared.groupExit = some (.Exited (rb.readReg64 .rdi &&& 0xff#64)) →
      ProcessOutcome.traceStreamBytes .stdout ms'.shared.trace = outBs → ProcessOutcome.traceStreamBytes .stderr ms'.shared.trace = errBs →
      ms'.shared.fs.entries = entries → stop ms' tr') :
    iprop(codeBytes (Extra := Extra) rip syscallBytes ∗ regsOwnAt tid rb ∗ stdoutOwn outBs ∗ stderrOwn errBs ∗ fsOwn dq entries) ⊢ wpStop prog stop tid E rip always cpuPre :=
  (entails_of_eq (by ac_rfl)).trans (wpStop_exit_group (R := iprop(stdoutOwn outBs ∗ stderrOwn errBs ∗ fsOwn dq entries)) hthreads hext hnr fun g _ _ _ _ _ _ _ _ _ =>
    pure_have (A := iprop(ownMtStateAuth g ∗ stdoutOwn outBs)) (R := iprop(stderrOwn errBs ∗ fsOwn dq entries)) (entails_of_eq (by ac_rfl)) (stdoutOwn_agree g outBs) fun hout =>
      pure_have (A := iprop(ownMtStateAuth g ∗ stderrOwn errBs)) (R := iprop(stdoutOwn outBs ∗ fsOwn dq entries)) (entails_of_eq (by ac_rfl)) (stderrOwn_agree g errBs) fun herr =>
        (entails_of_eq (Q := iprop((stdoutOwn outBs ∗ stderrOwn errBs) ∗ (ownMtStateAuth g ∗ fsOwn dq entries))) (by ac_rfl)).trans
          (Iris.BI.sep_elim_right.trans ((fsOwn_agree g dq entries).trans (Iris.BI.pure_mono fun hfs => hstop _ _ rfl hout herr hfs))))

/-! ## 5. `SYS_read` (`__NR_read = 0`, `fd = 0`) & `SYS_write` (`__NR_write = 1`, `fd = 1/2`) -/

private theorem allPerm_prefix {m : Memory} {p : Option Perm → Bool} {addr : BitVec 64} {k n : Nat}
    (hle : k ≤ n) (h : m.allPerm p addr n = true) : m.allPerm p addr k = true := by
  induction k generalizing addr n with
  | zero => rfl
  | succ k' ih => cases n with | zero => omega | succ n' => simp only [Mem.allPerm, Bool.and_eq_true] at h ⊢; exact ⟨h.1, ih (by omega) h.2⟩

private theorem applyThreadSingle_retVal_eq {ms : MtState} {os : Tid} {ts : ThreadState} {m' : Memory} {fs' : FsState}
    {tr' : List TraceEvent} {ret rcx' r11' : BitVec 64} (hrun : ts.status = .Running) (hfw : ts.futexWait = none) :
    let s0 := X86.syscallPreState 2 (ms.toThreadSingle ts)
    let sRaw := X86.applySyscallResult s0 (SyscallResult.retVal m' { s0.os with fs := fs', trace := tr' } ret)
    ms.applyThreadSingle os ts ((sRaw.writeReg64 .rcx rcx').writeReg64 .r11 r11') =
      ({ ms with shared := { ms.shared with mem := m', fs := fs', trace := tr' } }).setThread os
        { ts.syscallRet ret (ts.rip + 2#64) rcx' r11' with futexBitset := 0xffffffff#32, futexPrivate := true } := by
  dsimp only [MtState.applyThreadSingle, MtState.setThread, MtState.toThreadSingle, X86.syscallPreState, X86.applySyscallResult,
    SyscallResult.retVal, ThreadState.syscallRet, CpuState.writeReg64, CpuState.readReg64, CpuState.setRip]
  have hrcx : (((ts.regs.set .rcx (ts.rip + 2#64)).set .r11 ts.rflags.toBitVec64).get .rcx) = ts.rip + 2#64 := by simp [RegFile.get, RegFile.set]
  apply MtState.ext; · rfl
  · funext t; by_cases ht : t = os
    · subst t; simp only [beq_self_eq_true, ↓reduceIte]; congr 1; apply ThreadState.ext <;> simp [hrcx, hfw, hrun, regFile_set_syscall_clobber]
    · simp [ht]

/-- Atomic `wpOneStepStop` rule for `SYS_read` (`__NR_read = 0`, `fd = 0` stdin) into `ptsToBytes`. -/
theorem wpOneStep_read_stdin [AlwaysSyscallPreserved always] {buf : BitVec 64} {rem oldBs : List (BitVec 8)}
    (hthreads : prog.threading = .multiThread) (hsvc : prog.svc = X86.Syscall.standard) (hext : prog.externAt? rip = none)
    (hnr : rb.readReg64 .rax = __NR_read) (hfd : rb.readReg32 .rdi = 0#32) (hbuf : rb.readReg64 .rsi = buf)
    (hcnt_le : (rb.readReg64 .rdx).toNat ≤ oldBs.length) (hzero : oldBs = [] → buf.toNat ≤ X86_USER_VA_LIMIT.toNat) :
    let chunk := rem.take (min (rb.readReg64 .rdx).toNat MAX_RW_COUNT)
    iprop(codeBytes (Extra := Extra) rip syscallBytes ∗ regsOwnAt tid rb ∗ stdinOwn rem ∗ ptsToBytes buf (.own 1) oldBs) ⊢
      wpOneStepStop prog stop childWp tid E rip
        (fun tn => iprop(⌜tn = .running (rip + 2#64)⌝ ∗ (£ 1 : X86MtIPropFor Extra) ∗
          stdinOwn (rem.drop chunk.length) ∗ ptsToBytes buf (.own 1) (chunk ++ oldBs.drop chunk.length) ∗
          ∃ (rcx' r11' : BitVec 64), regsOwnAt tid (syscallRetRegs rb (BitVec.ofNat 64 chunk.length) rcx' r11'))) always cpuPre := by
  intro chunk
  refine (entails_of_eq (Q := iprop(codeBytes rip syscallBytes ∗ regsOwnAt tid rb ∗ (stdinOwn rem ∗ ptsToBytes buf (.own 1) oldBs))) (by ac_rfl)).trans
    (wpOneStep_svc_intro hext fun g tr os ts hwf halw hge hl hrun hrip hfw hrb hvec hkm _ => ?_)
  have hts : g.threads tid = some ts := GhostMtState.threads_eq_some_of_lthreads hl
  refine pure_have (A := iprop(ownMtStateAuth g ∗ stdinOwn rem)) (R := iprop(ptsToBytes buf (.own 1) oldBs ∗ regsOwnAt tid rb ∗
    ownSpawnAuth (mtIsMultiThreaded g) ∗ blockedRegsPool g (g.nextTid - 1))) (entails_of_eq (by ac_rfl)) (stdinOwn_agree g rem) fun ⟨pos, hfd0, hposEq, hq, hdrop⟩ => ?_
  refine pure_have (A := iprop(ownMtStateAuth g ∗ ptsToBytes buf (.own 1) oldBs)) (R := iprop(stdinOwn rem ∗ regsOwnAt tid rb ∗
    ownSpawnAuth (mtIsMultiThreaded g) ∗ blockedRegsPool g (g.nextTid - 1))) (entails_of_eq (by ac_rfl))
    (φ := oldBs.length ≤ 2 ^ 64 ∧ g.shared.mem.canWrite buf oldBs.length = true ∧ g.shared.mem.canRead buf oldBs.length = true)
    (by rw [ptsToBytes_eq]; exact (ownMtStateAuth_frag_agree g _).trans (Iris.BI.pure_mono fun hrel =>
      ⟨AtomSep.linuxMemRel_ptsTo_len_le hrel.2.2.2.2, (AtomSep.linuxMemRel_ptsTo_canWrite_full hrel.2.2.2.2).2, AtomSep.linuxMemRel_ptsTo_canRead hrel.2.2.2.2⟩))
    fun ⟨hlen64, hcwFull, hcrFull⟩ => ?_
  have hvaLe : buf.toNat + oldBs.length ≤ X86_USER_VA_LIMIT.toNat := by cases oldBs with
    | nil => have := hzero rfl; simp; omega
    | cons _ _ => exact AtomSep.va_bound_of_canReadCore x86VaSlotConfig.vaLimit_le hwf.2.2.2.2.2.2.1 (by simp) hlen64 hcrFull
  have hchunkLe : chunk.length ≤ oldBs.length := by simp only [chunk, List.length_take]; omega
  have hcwChunk : g.shared.mem.canWrite buf chunk.length = true := allPerm_prefix hchunkLe hcwFull
  let s0 := X86.syscallPreState 2 (g.ms.toThreadSingle ts)
  have hrax0 : s0.readReg64 .rax = __NR_read := (readReg64_of_x86Regs hrb .rax).trans hnr
  have hargs0 : x86Args s0 = X86.Model.x86ArgsOfRegs rb := by
    unfold x86Args X86.Model.x86ArgsOfRegs s0 X86.syscallPreState
    simp only [CpuState.readReg64, CpuState.writeReg64, RegFile.get, RegFile.set, MtState.toThreadSingle, ← hrb, x86RegsOfThread]
  let isEmpty := rem.isEmpty && decide (min (rb.readReg64 .rdx).toNat MAX_RW_COUNT > 0)
  let fs1 := if isEmpty then g.shared.fs else (g.shared.fs.setStdinPos (pos + chunk.length)).setFd 0#64 (some (AtomSep.stdioStdinFd (pos + chunk.length)))
  let tr1 := if isEmpty then g.shared.trace else g.shared.trace ++ TraceEvent.ofStdinBytes chunk
  let mem1 := g.shared.mem.writeBytes buf chunk
  have hlook0 : s0.os.fs.lookupFd 0#32 = .ok (0#64, AtomSep.stdioStdinFd pos) := by
    have h0eq : (0#32 : BitVec 32).zeroExtend 64 = 0#64 := by decide
    obtain ⟨slot, ofd, hlook, _, _, hdesc⟩ :=
      AtomSep.fs_lookupFdSlot_eq_ok_of_fds (by decide : (0#32 : BitVec 32).slt 0#32 = false)
        (show s0.os.fs.fds ((0#32 : BitVec 32).zeroExtend 64) = some (AtomSep.stdioStdinFd pos) by rw [h0eq]; exact hfd0)
    unfold FsState.lookupFd
    rw [hlook, h0eq, ← hdesc]
  have hres : AsmCore.execRead x86Abi (x86Args s0) s0.mem s0.os = SyscallResult.retVal mem1 { s0.os with fs := fs1, trace := tr1 } (BitVec.ofNat 64 chunk.length) := by
    rw [hargs0]; unfold AsmCore.execRead
    have hnotgt : ¬ buf.toNat + (rb.regs.get .rdx).toNat > X86_USER_VA_LIMIT.toNat := by change ¬ buf.toNat + (rb.readReg64 .rdx).toNat > _; omega
    simp only [X86.Model.x86ArgsOfRegs, show (rb.regs.get .rdi).truncate 32 = 0#32 from hfd, show rb.regs.get .rsi = buf from hbuf, x86Abi,
      hlook0, AtomSep.stdioStdinFd, FdAccessMode.canRead, show (FdKind.stdio == FdKind.oPath) = false from rfl, show (FdKind.stdio == FdKind.localDir) = false from rfl,
      show (FdKind.stdio == FdKind.localFile) = false from rfl, show (FdKind.stdio == FdKind.memfd) = false from rfl, show (FdKind.stdio == FdKind.stdio) = true from rfl,
      Bool.or_true, Bool.or_false, Bool.not_true, hnotgt, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [show s0.os.fs.stdinPos = pos from hposEq, show List.drop pos s0.os.fs.stdin = rem from hdrop]
    by_cases hem : isEmpty = true
    · have hcnil : chunk = [] := by simp [chunk, List.isEmpty_iff.mp ((Bool.and_eq_true _ _).mp hem).1]
      simp only [show (rem.isEmpty && decide (min (rb.regs.get .rdx).toNat MAX_RW_COUNT > 0)) = true from hem,
        ↓reduceIte, show s0.os.fs.stdinQueue = [] from hq, hcnil, fs1, tr1, mem1, isEmpty, hem, Mem.writeBytes, List.length_nil]; rfl
    · simp only [show (rem.isEmpty && decide (min (rb.regs.get .rdx).toNat MAX_RW_COUNT > 0)) = false from Bool.eq_false_iff.mpr hem,
        Bool.false_eq_true, ↓reduceIte, fs1, tr1, mem1, isEmpty, hem,
        show s0.mem.canWrite buf (List.take (min (rb.regs.get .rdx).toNat MAX_RW_COUNT) rem).length = true from hcwChunk]; rfl
  let sRawDet := X86.applySyscallResult s0 (SyscallResult.retVal mem1 { s0.os with fs := fs1, trace := tr1 } (BitVec.ofNat 64 chunk.length))
  have hdet : ∀ t, prog.svc s0 t ↔ t = sRawDet := fun t => by
    rw [hsvc, X86.Model.syscall_standard_read hrax0]; unfold X86.execReadRel X86.liftRel AsmCore.execReadRel; rw [hres, hargs0]
    simp only [X86.Model.x86ArgsOfRegs, show (rb.regs.get .rdi).truncate 32 = 0#32 from hfd, hlook0,
      AtomSep.stdioStdinFd, show (FdKind.stdio == FdKind.devUrandom) = false from rfl, Bool.false_eq_true, ↓reduceIte]; rfl
  have hsvc_iff : ∀ ms', MtSvcStep prog g.ms os ts 2 ms' ↔ ∃ rcx' r11' : BitVec 64,
      ms' = ({ g.ms with shared := { g.ms.shared with mem := mem1, fs := fs1, trace := tr1 } }).setThread os
        { ts.syscallRet (BitVec.ofNat 64 chunk.length) (ts.rip + 2#64) rcx' r11' with futexBitset := 0xffffffff#32, futexPrivate := true } := fun ms' => by
    unfold MtSvcStep
    simp only [hthreads, (readReg64_of_x86Regs hrb .rax).trans hnr, show (__NR_read == __NR_clone) = false from by decide,
      show (__NR_read == __NR_exit) = false from by decide, show (__NR_read == __NR_exit_group) = false from by decide,
      show (__NR_read == __NR_gettid) = false from by decide, show (__NR_read == __NR_set_tid_address) = false from by decide,
      show (__NR_read == __NR_sched_yield) = false from by decide, show (__NR_read == __NR_futex) = false from by decide,
      show (__NR_read == __NR_tkill) = false from by decide, show (__NR_read == __NR_tgkill) = false from by decide,
      show (__NR_read == __NR_rt_sigaction) = false from by decide, Bool.or_self, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have hkf : ∀ a, (s0.mem.perm a).frozen = true → sRawDet.mem.cells a = s0.mem.cells a := AtomSep.LinuxMem.writeBytes_keepsFrozen hcwChunk
    exact ⟨fun ⟨s', hs', e⟩ => let ⟨rcx', r11', h⟩ := (X86.Model.evalSvcRel_iff_of_det hdet hkf).mp hs'; ⟨rcx', r11', e.trans (h ▸ applyThreadSingle_retVal_eq hrun hfw)⟩,
      fun ⟨rcx', r11', e⟩ => ⟨_, (X86.Model.evalSvcRel_iff_of_det hdet hkf).mpr ⟨rcx', r11', rfl⟩, e.trans (applyThreadSingle_retVal_eq hrun hfw).symm⟩⟩
  refine sep_pure_intro_l ⟨_, (hsvc_iff _).mpr ⟨0#64, 0#64, rfl⟩⟩ (Iris.BI.forall_intro fun ms' => Iris.BI.wand_intro
    (Iris.BI.sep_comm.mp.trans (sep_pure_elim_l fun hsvc => Iris.BI.wand_intro ?_)))
  obtain ⟨rcx', r11', rfl⟩ := (hsvc_iff ms').mp hsvc
  let gM : GhostMtState := g.withShared { g.shared with mem := mem1 }
  let gF : GhostMtState := g.withShared { g.shared with mem := mem1, fs := fs1, trace := tr1 }
  let ts' := { ts.syscallRet (BitVec.ofNat 64 chunk.length) (ts.rip + 2#64) rcx' r11' with futexBitset := 0xffffffff#32, futexPrivate := true }
  have hsplitBuf : ptsToBytes (Extra := Extra) buf (.own 1) oldBs = iprop(ptsToBytes buf (.own 1) (oldBs.take chunk.length) ∗ ptsToBytes (buf + BitVec.ofNat 64 chunk.length) (.own 1) (oldBs.drop chunk.length)) := by
    simpa only [List.take_append_drop, List.length_take, Nat.min_eq_left hchunkLe, Nat.min_eq_right hchunkLe] using
      ptsToBytes_append (Extra := Extra) (addr := buf) (dq := .own 1) (bs1 := oldBs.take chunk.length) (bs2 := oldBs.drop chunk.length) (by simp [List.length_take, List.length_drop]; omega)
  have hjoinBuf : ptsToBytes (Extra := Extra) buf (.own 1) (chunk ++ oldBs.drop chunk.length) = iprop(ptsToBytes buf (.own 1) chunk ∗ ptsToBytes (buf + BitVec.ofNat 64 chunk.length) (.own 1) (oldBs.drop chunk.length)) :=
    ptsToBytes_append (by simp [List.length_drop]; omega)
  rw [hsplitBuf]
  refine bupd_step (ptsToBytes_write_update g buf (oldBs := oldBs.take chunk.length) (newBs := chunk) (by simp [List.length_take, Nat.min_eq_left hchunkLe]))
    (R := iprop((£ 1 : X86MtIPropFor Extra) ∗ ptsToBytes (buf + BitVec.ofNat 64 chunk.length) (.own 1) (oldBs.drop chunk.length) ∗ stdinOwn rem ∗ regsOwnAt tid rb ∗ ownSpawnAuth (mtIsMultiThreaded g) ∗ blockedRegsPool g (g.nextTid - 1))) (entails_of_eq (by ac_rfl)) ?_
  have hupd_stdin : iprop(ownMtStateAuth (Extra := Extra) gM ∗ stdinOwn rem) ⊢ |==> iprop(ownMtStateAuth gF ∗ stdinOwn (rem.drop chunk.length)) := by
    by_cases hem : isEmpty = true
    · rw [show gF = gM by simp [gF, gM, fs1, tr1, hem], show chunk = [] by simp [chunk, List.isEmpty_iff.mp ((Bool.and_eq_true _ _).mp hem).1], List.length_nil, List.drop_zero]; exact Iris.BIUpdate.intro
    · rw [show gF = gM.withShared { gM.shared with fs := (gM.shared.fs.setStdinPos (pos + chunk.length)).setFd 0#64 (some (AtomSep.stdioStdinFd (pos + chunk.length))), trace := gM.shared.trace ++ TraceEvent.ofStdinBytes chunk } by
        apply GhostMtState.ext
        · apply MtState.ext <;> simp [gF, gM, GhostMtState.withShared, GhostMtState.shared, fs1, tr1, hem]
        · rfl
        · rfl]
      exact stdinOwn_advance_update gM rem (rem.drop chunk.length) chunk (pos + chunk.length) (by change g.shared.fs.stdin.drop (pos + chunk.length) = _; rw [← List.drop_drop, hdrop])
  refine bupd_step hupd_stdin (R := iprop((£ 1 : X86MtIPropFor Extra) ∗ ptsToBytes buf (.own 1) chunk ∗ ptsToBytes (buf + BitVec.ofNat 64 chunk.length) (.own 1) (oldBs.drop chunk.length) ∗ regsOwnAt tid rb ∗ ownSpawnAuth (mtIsMultiThreaded g) ∗ blockedRegsPool g (g.nextTid - 1))) (entails_of_eq (by ac_rfl)) ?_
  have hsig_t := hwf.2.2.2.2.2.2.2.1.2 tid ts hts
  refine bupd_step (regsOwnAt_update gF tid ts ts' rb (syscallRetRegs rb (BitVec.ofNat 64 chunk.length) rcx' r11') hts (by change x86RegsOfThread (ts.syscallRet (BitVec.ofNat 64 chunk.length) (ts.rip + 2#64) rcx' r11') = _; rw [x86RegsOfThread_syscallRet, hrb]) hvec hkm rfl rfl rfl rfl rfl hsig_t)
    (R := iprop((£ 1 : X86MtIPropFor Extra) ∗ stdinOwn (rem.drop chunk.length) ∗ ptsToBytes buf (.own 1) chunk ∗ ptsToBytes (buf + BitVec.ofNat 64 chunk.length) (.own 1) (oldBs.drop chunk.length) ∗ ownSpawnAuth (mtIsMultiThreaded g) ∗ blockedRegsPool g (g.nextTid - 1))) (entails_of_eq (by ac_rfl)) ?_
  have hwfF : MtStateWf cpuPre gF := ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2.1, hwf.2.2.2.2.2.1,
    AtomSep.LinuxMem.writeBytes_userVaMapped hwf.2.2.2.2.2.2.1 buf chunk, hwf.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2⟩
  refine Iris.BI.Entails.trans ?_ Iris.BIUpdate.intro
  refine (entails_of_eq (Q := iprop(ownMtStateAuth (gF.setThread tid ts') ∗ ownSpawnAuth (mtIsMultiThreaded g) ∗ blockedRegsPool g (g.nextTid - 1) ∗
    ((£ 1 : X86MtIPropFor Extra) ∗ stdinOwn (rem.drop chunk.length) ∗ (ptsToBytes buf (.own 1) chunk ∗ ptsToBytes (buf + BitVec.ofNat 64 chunk.length) (.own 1) (oldBs.drop chunk.length)) ∗
      regsOwnAt tid (syscallRetRegs rb (BitVec.ofNat 64 chunk.length) rcx' r11')))) (by ac_rfl)).trans ?_
  refine finish_running_setThread (gBase := gF) (ts' := ts') (rip := rip)
    (Post := fun tn => iprop(⌜tn = .running (rip + 2#64)⌝ ∗ (£ 1 : X86MtIPropFor Extra) ∗ stdinOwn (rem.drop chunk.length) ∗
      ptsToBytes buf (.own 1) (chunk ++ oldBs.drop chunk.length) ∗ ∃ (rcx' r11' : BitVec 64), regsOwnAt tid (syscallRetRegs rb (BitVec.ofNat 64 chunk.length) rcx' r11')))
    hwfF halw hge hge rfl rfl rfl hl hrun hfw hrun (by simp [ts', ThreadState.syscallRet, hrip]) hfw ⟨hvec, hkm⟩ hsig_t rfl ?_
  refine sep_pure_intro_l rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl ?_)); rw [hjoinBuf]; exact Iris.BI.sep_mono .rfl (ex2_intro rcx' r11' .rfl)

/-- Clamped CPS `wpStop` rule for `SYS_read` (`__NR_read = 0`, `fd = 0` stdin). -/
theorem wpStop_read_stdin_clamped [AlwaysSyscallPreserved always] {buf : BitVec 64} {rem oldBs : List (BitVec 8)} {R : X86MtIPropFor Extra}
    (hthreads : prog.threading = .multiThread) (hsvc : prog.svc = X86.Syscall.standard) (hext : prog.externAt? rip = none)
    (hnr : rb.readReg64 .rax = __NR_read) (hfd : rb.readReg32 .rdi = 0#32) (hbuf : rb.readReg64 .rsi = buf)
    (hcnt_le : (rb.readReg64 .rdx).toNat ≤ oldBs.length) (hzero : oldBs = [] → buf.toNat ≤ X86_USER_VA_LIMIT.toNat)
    (hcont : let chunk := rem.take (min (rb.readReg64 .rdx).toNat MAX_RW_COUNT)
      ∀ rcx' r11' : BitVec 64, iprop((£ 1 : X86MtIPropFor Extra) ∗ regsOwnAt tid (syscallRetRegs rb (BitVec.ofNat 64 chunk.length) rcx' r11') ∗
        stdinOwn (rem.drop chunk.length) ∗ ptsToBytes buf (.own 1) (chunk ++ oldBs.drop chunk.length) ∗ R) ⊢ wpStop prog stop tid E (rip + 2#64) always cpuPre) :
    iprop(codeBytes (Extra := Extra) rip syscallBytes ∗ regsOwnAt tid rb ∗ stdinOwn rem ∗ ptsToBytes buf (.own 1) oldBs ∗ R) ⊢ wpStop prog stop tid E rip always cpuPre :=
  (entails_of_eq (by ac_rfl)).trans (wpStop_bind_running (wpOneStep_read_stdin hthreads hsvc hext hnr hfd hbuf hcnt_le hzero)
    ((entails_of_eq (Q := iprop(((£ 1 : X86MtIPropFor Extra) ∗ stdinOwn (rem.drop (rem.take (min (rb.readReg64 .rdx).toNat MAX_RW_COUNT)).length) ∗
      ptsToBytes buf (.own 1) (rem.take (min (rb.readReg64 .rdx).toNat MAX_RW_COUNT) ++ oldBs.drop (rem.take (min (rb.readReg64 .rdx).toNat MAX_RW_COUNT)).length) ∗ R) ∗
      ∃ (rcx' r11' : BitVec 64), regsOwnAt tid (syscallRetRegs rb (BitVec.ofNat 64 (rem.take (min (rb.readReg64 .rdx).toNat MAX_RW_COUNT)).length) rcx' r11'))) (by ac_rfl)).trans
      (ex2_elim_r fun rcx' r11' => (entails_of_eq (by ac_rfl)).trans (hcont rcx' r11'))))

/-- Unclamped CPS `wpStop` rule for `SYS_read` (`__NR_read = 0`, `fd = 0` stdin) when `count ≤ MAX_RW_COUNT`. -/
theorem wpStop_read_stdin [AlwaysSyscallPreserved always] {buf : BitVec 64} {rem oldBs : List (BitVec 8)} {R : X86MtIPropFor Extra}
    (hthreads : prog.threading = .multiThread) (hsvc : prog.svc = X86.Syscall.standard) (hext : prog.externAt? rip = none)
    (hnr : rb.readReg64 .rax = __NR_read) (hfd : rb.readReg32 .rdi = 0#32) (hbuf : rb.readReg64 .rsi = buf)
    (hcnt_le : (rb.readReg64 .rdx).toNat ≤ oldBs.length) (hmax : (rb.readReg64 .rdx).toNat ≤ MAX_RW_COUNT)
    (hzero : oldBs = [] → buf.toNat ≤ X86_USER_VA_LIMIT.toNat)
    (hcont : let chunk := rem.take (rb.readReg64 .rdx).toNat
      ∀ rcx' r11' : BitVec 64, iprop((£ 1 : X86MtIPropFor Extra) ∗ regsOwnAt tid (syscallRetRegs rb (BitVec.ofNat 64 chunk.length) rcx' r11') ∗
        stdinOwn (rem.drop chunk.length) ∗ ptsToBytes buf (.own 1) (chunk ++ oldBs.drop chunk.length) ∗ R) ⊢ wpStop prog stop tid E (rip + 2#64) always cpuPre) :
    iprop(codeBytes (Extra := Extra) rip syscallBytes ∗ regsOwnAt tid rb ∗ stdinOwn rem ∗ ptsToBytes buf (.own 1) oldBs ∗ R) ⊢ wpStop prog stop tid E rip always cpuPre :=
  wpStop_read_stdin_clamped hthreads hsvc hext hnr hfd hbuf hcnt_le hzero (by simpa only [Nat.min_eq_left hmax] using hcont)

private theorem wpOneStep_write_stdio_aux [AlwaysSyscallPreserved always] {buf : BitVec 64} {dq : DFrac} {bufBs oldOut : List (BitVec 8)} (isErr : Bool)
    (hthreads : prog.threading = .multiThread) (hsvc : prog.svc = X86.Syscall.standard) (hext : prog.externAt? rip = none)
    (hnr : rb.readReg64 .rax = __NR_write) (hfd : rb.readReg32 .rdi = if isErr then 2#32 else 1#32) (hbuf : rb.readReg64 .rsi = buf)
    (hcnt : (rb.readReg64 .rdx).toNat = bufBs.length) (hmax : bufBs.length ≤ MAX_RW_COUNT) (hzero : bufBs = [] → buf.toNat ≤ X86_USER_VA_LIMIT.toNat) :
    let streamOwn : List (BitVec 8) → X86MtIPropFor Extra := if isErr then stderrOwn else stdoutOwn
    iprop(codeBytes (Extra := Extra) rip syscallBytes ∗ regsOwnAt tid rb ∗ ptsToBytes buf dq bufBs ∗ streamOwn oldOut) ⊢
      wpOneStepStop prog stop childWp tid E rip
        (fun tn => iprop(⌜tn = .running (rip + 2#64)⌝ ∗ (£ 1 : X86MtIPropFor Extra) ∗ ptsToBytes buf dq bufBs ∗ streamOwn (oldOut ++ bufBs) ∗
          ∃ (rcx' r11' : BitVec 64), regsOwnAt tid (syscallRetRegs rb (BitVec.ofNat 64 bufBs.length) rcx' r11'))) always cpuPre := by
  intro streamOwn
  refine (entails_of_eq (Q := iprop(codeBytes rip syscallBytes ∗ regsOwnAt tid rb ∗ (ptsToBytes buf dq bufBs ∗ streamOwn oldOut))) (by ac_rfl)).trans
    (wpOneStep_svc_intro hext fun g tr os ts hwf halw hge hl hrun hrip hfw hrb hvec hkm _ => ?_)
  have hts : g.threads tid = some ts := GhostMtState.threads_eq_some_of_lthreads hl
  refine pure_have (A := iprop(ownMtStateAuth g ∗ ptsToBytes buf dq bufBs)) (R := iprop(streamOwn oldOut ∗ regsOwnAt tid rb ∗
    ownSpawnAuth (mtIsMultiThreaded g) ∗ blockedRegsPool g (g.nextTid - 1))) (entails_of_eq (by ac_rfl))
    (φ := bufBs.length ≤ 2 ^ 64 ∧ g.shared.mem.canRead buf bufBs.length = true ∧ g.shared.mem.readBytes buf bufBs.length = bufBs)
    (by rw [ptsToBytes_eq]; exact (ownMtStateAuth_frag_agree g _).trans (Iris.BI.pure_mono fun hrel =>
      ⟨AtomSep.linuxMemRel_ptsTo_len_le hrel.2.2.2.2, AtomSep.linuxMemRel_ptsTo_canRead hrel.2.2.2.2, AtomSep.linuxMemRel_ptsTo_readBytes hrel.2.2.2.2⟩))
    fun ⟨hlen64, hcrFull, hreadFull⟩ => ?_
  refine pure_have (A := iprop(ownMtStateAuth g ∗ streamOwn oldOut)) (R := iprop(ptsToBytes buf dq bufBs ∗ regsOwnAt tid rb ∗
    ownSpawnAuth (mtIsMultiThreaded g) ∗ blockedRegsPool g (g.nextTid - 1))) (entails_of_eq (by ac_rfl))
    (φ := AtomSep.FsOfdInv g.shared.fs ∧
      (if isErr then g.shared.fs.isStdioClosed 2#64 = false else g.shared.fs.isStdioClosed 1#64 = false) ∧
      ∃ d, g.shared.fs.fds (if isErr then 2#64 else 1#64) = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true)
    (by dsimp only [streamOwn]; cases isErr with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; rw [stdoutOwn_eq]; exact (ownMtStateAuth_frag_agree g _).trans (Iris.BI.pure_mono fun hrel => ⟨AtomSep.linuxMemRel_fsOfdInv_of_stdout hrel.2.2.2.2, AtomSep.linuxMemRel_stdout_open hrel.2.2.2.2, AtomSep.linuxMemRel_stdout_fd1 hrel.2.2.2.2⟩)
      | true => simp only [↓reduceIte]; rw [stderrOwn_eq]; exact (ownMtStateAuth_frag_agree g _).trans (Iris.BI.pure_mono fun hrel => ⟨AtomSep.linuxMemRel_fsOfdInv_of_stderr hrel.2.2.2.2, AtomSep.linuxMemRel_stderr_open hrel.2.2.2.2, AtomSep.linuxMemRel_stderr_fd2 hrel.2.2.2.2⟩))
    fun ⟨hinv, hopen, d, hfdD, hkdD, hwrD⟩ => ?_
  have hvaLe : buf.toNat + bufBs.length ≤ X86_USER_VA_LIMIT.toNat := by cases bufBs with
    | nil => have := hzero rfl; simp; omega
    | cons _ _ => exact AtomSep.va_bound_of_canReadCore x86VaSlotConfig.vaLimit_le hwf.2.2.2.2.2.2.1 (by simp) hlen64 hcrFull
  let s0 := X86.syscallPreState 2 (g.ms.toThreadSingle ts)
  have hrax0 : s0.readReg64 .rax = __NR_write := (readReg64_of_x86Regs hrb .rax).trans hnr
  have hargs0 : x86Args s0 = X86.Model.x86ArgsOfRegs rb := by
    unfold x86Args X86.Model.x86ArgsOfRegs s0 X86.syscallPreState
    simp only [CpuState.readReg64, CpuState.writeReg64, RegFile.get, RegFile.set, MtState.toThreadSingle, ← hrb, x86RegsOfThread]
  let strm : OutputStream := if isErr then .stderr else .stdout
  let tr1 : List TraceEvent := g.shared.trace ++ TraceEvent.ofBytes strm bufBs
  have hres : AsmCore.execWrite x86Abi (x86Args s0) s0.mem s0.os = SyscallResult.retVal s0.mem { s0.os with trace := tr1 } (BitVec.ofNat 64 bufBs.length) := by
    rw [hargs0]; unfold AsmCore.execWrite AsmCore.execWriteCommon
    have hnotgt : ¬ buf.toNat + (rb.regs.get .rdx).toNat > X86_USER_VA_LIMIT.toNat := by change ¬ buf.toNat + (rb.readReg64 .rdx).toNat > _; omega
    have hmin := Nat.min_eq_left hmax
    have hcr' : s0.mem.canRead buf bufBs.length = true := hcrFull; have hread' : s0.mem.readBytes buf bufBs.length = bufBs := hreadFull
    cases isErr with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hfd hopen hfdD ⊢
      have h1eq : (1#32 : BitVec 32).zeroExtend 64 = 1#64 := by decide
      obtain ⟨slot, ofd, hlook, hslot, _, hdesc⟩ :=
        AtomSep.fs_lookupFdSlot_eq_ok_of_fds (by decide : (1#32 : BitVec 32).slt 0#32 = false)
          (show s0.os.fs.fds ((1#32 : BitVec 32).zeroExtend 64) = some d by rw [h1eq]; exact hfdD)
      rw [h1eq] at hlook hslot
      have hstream : s0.os.fs.stdioOutputStream? 1#64 slot = some .stdout :=
        AtomSep.fs_stdioOutputStream_one hinv hopen hslot
      simp only [X86.Model.x86ArgsOfRegs, show (rb.regs.get .rdi).truncate 32 = 1#32 from hfd, show rb.regs.get .rsi = buf from hbuf, x86Abi,
        hlook, hdesc, hkdD, hwrD, hstream, show (FdKind.stdio == FdKind.oPath) = false from rfl,
        show (FdKind.stdio == FdKind.stdio) = true from rfl, Bool.false_and, Bool.not_true, hnotgt, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hcz : (rb.regs.get .rdx == 0#64) = true
      · simp [hcz, List.eq_nil_of_length_eq_zero (by rw [← hcnt]; exact congrArg BitVec.toNat (beq_iff_eq.mp hcz)), tr1, strm, TraceEvent.ofBytes, List.append_nil]; rfl
      · simp only [hcz, Bool.false_eq_true, ↓reduceIte, show (rb.regs.get .rdx).toNat = bufBs.length from hcnt, hmin, hcr', hread']; rfl
    | true =>
      simp only [↓reduceIte] at hfd hopen hfdD ⊢
      have h2eq : (2#32 : BitVec 32).zeroExtend 64 = 2#64 := by decide
      obtain ⟨slot, ofd, hlook, hslot, _, hdesc⟩ :=
        AtomSep.fs_lookupFdSlot_eq_ok_of_fds (by decide : (2#32 : BitVec 32).slt 0#32 = false)
          (show s0.os.fs.fds ((2#32 : BitVec 32).zeroExtend 64) = some d by rw [h2eq]; exact hfdD)
      rw [h2eq] at hlook hslot
      have hstream : s0.os.fs.stdioOutputStream? 2#64 slot = some .stderr :=
        AtomSep.fs_stdioOutputStream_two hinv hopen hslot
      simp only [X86.Model.x86ArgsOfRegs, show (rb.regs.get .rdi).truncate 32 = 2#32 from hfd, show rb.regs.get .rsi = buf from hbuf, x86Abi,
        hlook, hdesc, hkdD, hwrD, hstream, show (FdKind.stdio == FdKind.oPath) = false from rfl,
        show (FdKind.stdio == FdKind.stdio) = true from rfl, Bool.false_and, Bool.not_true, hnotgt, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hcz : (rb.regs.get .rdx == 0#64) = true
      · simp [hcz, List.eq_nil_of_length_eq_zero (by rw [← hcnt]; exact congrArg BitVec.toNat (beq_iff_eq.mp hcz)), tr1, strm, TraceEvent.ofBytes, List.append_nil]; rfl
      · simp only [hcz, Bool.false_eq_true, ↓reduceIte, show (rb.regs.get .rdx).toNat = bufBs.length from hcnt, hmin, hcr', hread']; rfl
  let sRawDet := X86.applySyscallResult s0 (SyscallResult.retVal s0.mem { s0.os with trace := tr1 } (BitVec.ofNat 64 bufBs.length))
  have hdet : ∀ t, prog.svc s0 t ↔ t = sRawDet := fun t => by rw [hsvc, X86.Model.syscall_standard_write hrax0]; unfold X86.liftHandler; rw [hres]
  have hsvc_iff : ∀ ms', MtSvcStep prog g.ms os ts 2 ms' ↔ ∃ rcx' r11' : BitVec 64,
      ms' = ({ g.ms with shared := { g.ms.shared with trace := tr1 } }).setThread os
        { ts.syscallRet (BitVec.ofNat 64 bufBs.length) (ts.rip + 2#64) rcx' r11' with futexBitset := 0xffffffff#32, futexPrivate := true } := fun ms' => by
    unfold MtSvcStep
    simp only [hthreads, (readReg64_of_x86Regs hrb .rax).trans hnr, show (__NR_write == __NR_clone) = false from by decide,
      show (__NR_write == __NR_exit) = false from by decide, show (__NR_write == __NR_exit_group) = false from by decide,
      show (__NR_write == __NR_gettid) = false from by decide, show (__NR_write == __NR_set_tid_address) = false from by decide,
      show (__NR_write == __NR_sched_yield) = false from by decide, show (__NR_write == __NR_futex) = false from by decide,
      show (__NR_write == __NR_tkill) = false from by decide, show (__NR_write == __NR_tgkill) = false from by decide,
      show (__NR_write == __NR_rt_sigaction) = false from by decide, Bool.or_self, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact ⟨fun ⟨s', hs', e⟩ => let ⟨rcx', r11', h⟩ := (X86.Model.evalSvcRel_iff_of_det hdet (fun _ _ => rfl)).mp hs'; ⟨rcx', r11', e.trans (h ▸ applyThreadSingle_retVal_eq hrun hfw)⟩,
      fun ⟨rcx', r11', e⟩ => ⟨_, (X86.Model.evalSvcRel_iff_of_det hdet (fun _ _ => rfl)).mpr ⟨rcx', r11', rfl⟩, e.trans (applyThreadSingle_retVal_eq hrun hfw).symm⟩⟩
  refine sep_pure_intro_l ⟨_, (hsvc_iff _).mpr ⟨0#64, 0#64, rfl⟩⟩ (Iris.BI.forall_intro fun ms' => Iris.BI.wand_intro
    (Iris.BI.sep_comm.mp.trans (sep_pure_elim_l fun hsvc => Iris.BI.wand_intro ?_)))
  obtain ⟨rcx', r11', rfl⟩ := (hsvc_iff ms').mp hsvc
  let gT : GhostMtState := g.withShared { g.shared with trace := tr1 }
  let ts' := { ts.syscallRet (BitVec.ofNat 64 bufBs.length) (ts.rip + 2#64) rcx' r11' with futexBitset := 0xffffffff#32, futexPrivate := true }
  have hupd_strm : iprop(ownMtStateAuth (Extra := Extra) g ∗ streamOwn oldOut) ⊢
      |==> iprop(ownMtStateAuth gT ∗ streamOwn (oldOut ++ bufBs)) := by
    cases isErr with | false => exact stdoutOwn_append_update g oldOut bufBs | true => exact stderrOwn_append_update g oldOut bufBs
  refine bupd_step hupd_strm
    (R := iprop((£ 1 : X86MtIPropFor Extra) ∗ regsOwnAt tid rb ∗ ptsToBytes buf dq bufBs ∗ ownSpawnAuth (mtIsMultiThreaded g) ∗ blockedRegsPool g (g.nextTid - 1))) (entails_of_eq (by ac_rfl)) ?_
  have hsig_t := hwf.2.2.2.2.2.2.2.1.2 tid ts hts
  refine bupd_step (regsOwnAt_update gT tid ts ts' rb (syscallRetRegs rb (BitVec.ofNat 64 bufBs.length) rcx' r11') hts (by change x86RegsOfThread (ts.syscallRet (BitVec.ofNat 64 bufBs.length) (ts.rip + 2#64) rcx' r11') = _; rw [x86RegsOfThread_syscallRet, hrb]) hvec hkm rfl rfl rfl rfl rfl hsig_t)
    (R := iprop((£ 1 : X86MtIPropFor Extra) ∗ streamOwn (oldOut ++ bufBs) ∗ ptsToBytes buf dq bufBs ∗ ownSpawnAuth (mtIsMultiThreaded g) ∗ blockedRegsPool g (g.nextTid - 1))) (entails_of_eq (by ac_rfl)) ?_
  refine Iris.BI.Entails.trans ?_ Iris.BIUpdate.intro
  refine (entails_of_eq (Q := iprop(ownMtStateAuth (gT.setThread tid ts') ∗ ownSpawnAuth (mtIsMultiThreaded g) ∗ blockedRegsPool g (g.nextTid - 1) ∗
    ((£ 1 : X86MtIPropFor Extra) ∗ ptsToBytes buf dq bufBs ∗ streamOwn (oldOut ++ bufBs) ∗ regsOwnAt tid (syscallRetRegs rb (BitVec.ofNat 64 bufBs.length) rcx' r11')))) (by ac_rfl)).trans ?_
  have hwfT : MtStateWf cpuPre gT := hwf
  refine finish_running_setThread (gBase := gT) (ts' := ts') (rip := rip)
    (Post := fun tn => iprop(⌜tn = .running (rip + 2#64)⌝ ∗ (£ 1 : X86MtIPropFor Extra) ∗ ptsToBytes buf dq bufBs ∗ streamOwn (oldOut ++ bufBs) ∗
      ∃ (rcx' r11' : BitVec 64), regsOwnAt tid (syscallRetRegs rb (BitVec.ofNat 64 bufBs.length) rcx' r11')))
    hwfT halw hge hge rfl rfl rfl hl hrun hfw hrun (by simp [ts', ThreadState.syscallRet, hrip]) hfw ⟨hvec, hkm⟩ hsig_t rfl ?_
  exact sep_pure_intro_l rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (ex2_intro rcx' r11' .rfl))))

/-- Atomic `wpOneStepStop` rule for `SYS_write` (`__NR_write = 1`, `fd = 1` stdout). -/
theorem wpOneStep_write_stdout [AlwaysSyscallPreserved always] {buf : BitVec 64} {dq : DFrac} {bufBs oldOut : List (BitVec 8)}
    (hthreads : prog.threading = .multiThread) (hsvc : prog.svc = X86.Syscall.standard) (hext : prog.externAt? rip = none)
    (hnr : rb.readReg64 .rax = __NR_write) (hfd : rb.readReg32 .rdi = 1#32) (hbuf : rb.readReg64 .rsi = buf)
    (hcnt : (rb.readReg64 .rdx).toNat = bufBs.length) (hmax : bufBs.length ≤ MAX_RW_COUNT) (hzero : bufBs = [] → buf.toNat ≤ X86_USER_VA_LIMIT.toNat) :
    iprop(codeBytes (Extra := Extra) rip syscallBytes ∗ regsOwnAt tid rb ∗ ptsToBytes buf dq bufBs ∗ stdoutOwn oldOut) ⊢
      wpOneStepStop prog stop childWp tid E rip (fun tn => iprop(⌜tn = .running (rip + 2#64)⌝ ∗ (£ 1 : X86MtIPropFor Extra) ∗
        ptsToBytes buf dq bufBs ∗ stdoutOwn (oldOut ++ bufBs) ∗ ∃ (rcx' r11' : BitVec 64), regsOwnAt tid (syscallRetRegs rb (BitVec.ofNat 64 bufBs.length) rcx' r11'))) always cpuPre :=
  wpOneStep_write_stdio_aux false hthreads hsvc hext hnr hfd hbuf hcnt hmax hzero

/-- CPS `wpStop` rule for `SYS_write` (`__NR_write = 1`, `fd = 1` stdout). -/
theorem wpStop_write_stdout [AlwaysSyscallPreserved always] {buf : BitVec 64} {dq : DFrac} {bufBs oldOut : List (BitVec 8)} {R : X86MtIPropFor Extra}
    (hthreads : prog.threading = .multiThread) (hsvc : prog.svc = X86.Syscall.standard) (hext : prog.externAt? rip = none)
    (hnr : rb.readReg64 .rax = __NR_write) (hfd : rb.readReg32 .rdi = 1#32) (hbuf : rb.readReg64 .rsi = buf)
    (hcnt : (rb.readReg64 .rdx).toNat = bufBs.length) (hmax : bufBs.length ≤ MAX_RW_COUNT) (hzero : bufBs = [] → buf.toNat ≤ X86_USER_VA_LIMIT.toNat)
    (hcont : ∀ rcx' r11' : BitVec 64, iprop((£ 1 : X86MtIPropFor Extra) ∗ regsOwnAt tid (syscallRetRegs rb (BitVec.ofNat 64 bufBs.length) rcx' r11') ∗
      ptsToBytes buf dq bufBs ∗ stdoutOwn (oldOut ++ bufBs) ∗ R) ⊢ wpStop prog stop tid E (rip + 2#64) always cpuPre) :
    iprop(codeBytes (Extra := Extra) rip syscallBytes ∗ regsOwnAt tid rb ∗ ptsToBytes buf dq bufBs ∗ stdoutOwn oldOut ∗ R) ⊢ wpStop prog stop tid E rip always cpuPre :=
  (entails_of_eq (by ac_rfl)).trans (wpStop_bind_running (wpOneStep_write_stdout hthreads hsvc hext hnr hfd hbuf hcnt hmax hzero)
    ((entails_of_eq (Q := iprop(((£ 1 : X86MtIPropFor Extra) ∗ ptsToBytes buf dq bufBs ∗ stdoutOwn (oldOut ++ bufBs) ∗ R) ∗
      ∃ (rcx' r11' : BitVec 64), regsOwnAt tid (syscallRetRegs rb (BitVec.ofNat 64 bufBs.length) rcx' r11'))) (by ac_rfl)).trans
      (ex2_elim_r fun rcx' r11' => (entails_of_eq (by ac_rfl)).trans (hcont rcx' r11'))))

/-- Atomic `wpOneStepStop` rule for `SYS_write` (`__NR_write = 1`, `fd = 2` stderr). -/
theorem wpOneStep_write_stderr [AlwaysSyscallPreserved always] {buf : BitVec 64} {dq : DFrac} {bufBs oldErr : List (BitVec 8)}
    (hthreads : prog.threading = .multiThread) (hsvc : prog.svc = X86.Syscall.standard) (hext : prog.externAt? rip = none)
    (hnr : rb.readReg64 .rax = __NR_write) (hfd : rb.readReg32 .rdi = 2#32) (hbuf : rb.readReg64 .rsi = buf)
    (hcnt : (rb.readReg64 .rdx).toNat = bufBs.length) (hmax : bufBs.length ≤ MAX_RW_COUNT) (hzero : bufBs = [] → buf.toNat ≤ X86_USER_VA_LIMIT.toNat) :
    iprop(codeBytes (Extra := Extra) rip syscallBytes ∗ regsOwnAt tid rb ∗ ptsToBytes buf dq bufBs ∗ stderrOwn oldErr) ⊢
      wpOneStepStop prog stop childWp tid E rip (fun tn => iprop(⌜tn = .running (rip + 2#64)⌝ ∗ (£ 1 : X86MtIPropFor Extra) ∗
        ptsToBytes buf dq bufBs ∗ stderrOwn (oldErr ++ bufBs) ∗ ∃ (rcx' r11' : BitVec 64), regsOwnAt tid (syscallRetRegs rb (BitVec.ofNat 64 bufBs.length) rcx' r11'))) always cpuPre :=
  wpOneStep_write_stdio_aux true hthreads hsvc hext hnr hfd hbuf hcnt hmax hzero

/-- CPS `wpStop` rule for `SYS_write` (`__NR_write = 1`, `fd = 2` stderr). -/
theorem wpStop_write_stderr [AlwaysSyscallPreserved always] {buf : BitVec 64} {dq : DFrac} {bufBs oldErr : List (BitVec 8)} {R : X86MtIPropFor Extra}
    (hthreads : prog.threading = .multiThread) (hsvc : prog.svc = X86.Syscall.standard) (hext : prog.externAt? rip = none)
    (hnr : rb.readReg64 .rax = __NR_write) (hfd : rb.readReg32 .rdi = 2#32) (hbuf : rb.readReg64 .rsi = buf)
    (hcnt : (rb.readReg64 .rdx).toNat = bufBs.length) (hmax : bufBs.length ≤ MAX_RW_COUNT) (hzero : bufBs = [] → buf.toNat ≤ X86_USER_VA_LIMIT.toNat)
    (hcont : ∀ rcx' r11' : BitVec 64, iprop((£ 1 : X86MtIPropFor Extra) ∗ regsOwnAt tid (syscallRetRegs rb (BitVec.ofNat 64 bufBs.length) rcx' r11') ∗
      ptsToBytes buf dq bufBs ∗ stderrOwn (oldErr ++ bufBs) ∗ R) ⊢ wpStop prog stop tid E (rip + 2#64) always cpuPre) :
    iprop(codeBytes (Extra := Extra) rip syscallBytes ∗ regsOwnAt tid rb ∗ ptsToBytes buf dq bufBs ∗ stderrOwn oldErr ∗ R) ⊢ wpStop prog stop tid E rip always cpuPre :=
  (entails_of_eq (by ac_rfl)).trans (wpStop_bind_running (wpOneStep_write_stderr hthreads hsvc hext hnr hfd hbuf hcnt hmax hzero)
    ((entails_of_eq (Q := iprop(((£ 1 : X86MtIPropFor Extra) ∗ ptsToBytes buf dq bufBs ∗ stderrOwn (oldErr ++ bufBs) ∗ R) ∗
      ∃ (rcx' r11' : BitVec 64), regsOwnAt tid (syscallRetRegs rb (BitVec.ofNat 64 bufBs.length) rcx' r11'))) (by ac_rfl)).trans
      (ex2_elim_r fun rcx' r11' => (entails_of_eq (by ac_rfl)).trans (hcont rcx' r11'))))

end CommonVars

end X86.Concurrent
