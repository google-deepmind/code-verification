/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Process

import ProofLib.Arm64.Core.MtRefinement
import ProofLib.Arm64.Core.MtAdequacyUnified
import ProofLib.Arm64.Core.MtWpUnified
import ProofLib.Arm64.Core.MtWorld
import ProofLib.Arm64.Core.MtInvariants
import Iris.BI.DerivedLaws

/-!
# End-to-End AArch64 Relational Refinement Tests (`UnifiedRefinementTests`)
Zero-`sorry`, zero-Iris-in-public-signatures tests closing to `Arm64.Process.ProcessRefines` and `Arm64.Process.ElfRefines`:
1. `processRefines_stutter_example`: mutual refinement (`impl ⊑ spec ∧ spec ⊑ impl`) between 4-insn and 3-insn programs.
2. `elfRefines_two_programs_example` & `elfRefines_two_programs_equiv`: whole-binary `ElfRefines` across all `stdin` inputs. -/

set_option autoImplicit false
open Arm64 Arm64.Process AsmCore AsmCore.Process
namespace ProofLib.Arm64.Testing.Concurrency.UnifiedRefinement

/-! ## 1. Public Programs, Observer, Initial States, & Static ELF64 Binaries -/

@[expose] public def refCodeBase   : BitVec 64 := 0x400080#64
@[expose] public def movzX0_42Word : BitVec 32 := 0xd2800540#32
@[expose] public def movzX0_20Word : BitVec 32 := 0xd2800280#32
@[expose] public def addX0_22Word  : BitVec 32 := 0x91005800#32
@[expose] public def movzX8_94Word : BitVec 32 := 0xd2800bc8#32
@[expose] public def svc0Word      : BitVec 32 := 0xd4000001#32
@[expose] public def specCodeWords : List (BitVec 32) := [movzX0_42Word, movzX8_94Word, svc0Word]
@[expose] public def implCodeWords : List (BitVec 32) := [movzX0_20Word, addX0_22Word, movzX8_94Word, svc0Word]
/-- Standard external observer projecting every `TraceEvent` and observable terminal fields. -/
@[expose] public def stdProcessObserver :
    ProcessObserver TraceEvent (BitVec 64 × Option Nat × List (BitVec 8) × List (BitVec 8) × (FsPath → Option FsEntry)) where
  event? := some
  outcome out := (out.exitCode, out.signal, out.stdout, out.stderr, out.fs.entries)
/-- Any `ProcessObserver` whose outcome depends only on `(exitCode, signal, stdout, stderr, fs.entries)`. -/
@[expose] public def ExternalOutcomeObserver {Ev Out : Type} (obs : ProcessObserver Ev Out) : Prop :=
  ∀ o1 o2 : ProcessOutcome, o1.exitCode = o2.exitCode → o1.signal = o2.signal →
    o1.stdout = o2.stdout → o1.stderr = o2.stderr → o1.fs.entries = o2.fs.entries → obs.outcome o1 = obs.outcome o2
@[expose] public def codeOnlyMem (base : BitVec 64) (words : List (BitVec 32)) : Memory :=
  let bs := words.flatMap AsmCore.leBytes32
  Mem.ofFn (fun a => if h : (a - base).toNat < bs.length then bs[(a - base).toNat]'h else 0#8)
    (fun a => if (a - base).toNat < bs.length then some Perm.rx else none)
@[expose] public def refOutFdEntry : FdEntry :=
  { accMode := .wronly, append := false, cloexec := false, offset := 0, kind := .stdio }
@[expose] public def mkRefInitState (words : List (BitVec 32)) : Arm64.State :=
  { regs := RegFile.empty, vregs := VRegFile.empty, sp := 0x7ffff000#64, pc := refCodeBase,
    pstate := PState.zero, mem := codeOnlyMem refCodeBase words, tpidrEl0 := 0#64,
    fpsr := 0#32, dit := false, exclFails := [], sve := SveState.empty, status := .Running,
    os := { brkStart := 0x401000#64, brk := 0x401000#64, physMemAvail := 0, trace := [],
            fs := initFsState {} } }
@[expose] public def implInitState : Arm64.State := mkRefInitState implCodeWords
@[expose] public def specInitState : Arm64.State := mkRefInitState specCodeWords
@[expose] public def elfU16 (n : Nat) : List (BitVec 8) := [BitVec.ofNat 8 (n % 256), BitVec.ofNat 8 ((n / 256) % 256)]
@[expose] public def elfU32 (n : Nat) : List (BitVec 8) := elfU16 (n % 65536) ++ elfU16 ((n / 65536) % 65536)
@[expose] public def elfU64 (n : Nat) : List (BitVec 8) := elfU32 (n % 4294967296) ++ elfU32 ((n / 4294967296) % 4294967296)
/-- Fixed 128-byte ELF64 header + single `PT_LOAD` `RX` segment (`0x400000`, `filesz = 0x90`, entry `0x400080`). -/
@[expose] public def rxElf144Hdr : List (BitVec 8) :=
  ([0x7f#8, 0x45#8, 0x4c#8, 0x46#8, 2#8, 1#8, 1#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] ++
    elfU16 2 ++ elfU16 183 ++ elfU32 1 ++ elfU64 0x400080 ++ elfU64 64 ++ elfU64 0 ++
    elfU32 0 ++ elfU16 64 ++ elfU16 56 ++ elfU16 1 ++ elfU16 64 ++ elfU16 0 ++ elfU16 0) ++
  (elfU32 1 ++ elfU32 5 ++ elfU64 0 ++ elfU64 0x400000 ++ elfU64 0x400000 ++ elfU64 0x90 ++ elfU64 0x90 ++ elfU64 0x1000) ++ List.replicate 8 0#8
/-- Minimal 144-byte static AArch64 ELF64 binary carrying up to 4 instructions at `0x400080`. -/
@[expose] public def mkSingleRxElf (codeWords : List (BitVec 32)) : List (BitVec 8) :=
  let codeBytes := codeWords.flatMap AsmCore.leBytes32; rxElf144Hdr ++ codeBytes ++ List.replicate (16 - codeBytes.length) 0#8
@[expose] public def elfImpl : List (BitVec 8) := mkSingleRxElf implCodeWords
@[expose] public def elfSpec : List (BitVec 8) := mkSingleRxElf specCodeWords
@[expose] public def elfRefinesPre (inputs : ProcessInputs) : Prop := ∃ bs, inputs = { ({} : ProcessInputs) with stdin := bs }

/-! ## 2. Private Proof Machinery (`wpRef`, Erased Trace Channels, & Spec Stepping) -/

section Proofs
open AtomSep AtomSep.MtIris Iris Iris.BI

private abbrev EmptyExtra : Nat → Iris.GFunctor := fun _ => ⟨Iris.constOF Unit⟩
private abbrev erasedChan : MtIPropFor EmptyExtra := iprop(effIgnored ∗ ctIgnored ∗ syscIgnored ∗ memCred 0)
private def codeBytesAt (m : Memory) (base : BitVec 64) (bs : List (BitVec 8)) : Prop :=
  ∀ i (hi : i < bs.length), m.perm (base + BitVec.ofNat 64 i) = some Perm.rx ∧
    m.isLazyFree (base + BitVec.ofNat 64 i) = false ∧ m.read8 (base + BitVec.ofNat 64 i) = bs[i]'hi
private abbrev PureRegEval (inst : Instr) (pc pc' : BitVec 64) (rb rb' : MachineRegs) : Prop :=
  ∀ s : Arm64.State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
    let s' := execInstPure inst s
    s'.status = .Running ∧ s'.pc = pc' ∧ MachineRegs.ofState s' = rb' ∧
    s'.mem = s.mem ∧ s'.os = s.os ∧ s'.tpidrEl0 = s.tpidrEl0 ∧ s'.exclFails = s.exclFails ∧ s'.dit = s.dit ∧ s'.icache = s.icache ∧ s'.sve = s.sve
private abbrev SpecRunTrace (s0 : Arm64.State) : Prop :=
  ∃ ms1 ms2 ms3, MtStepsPlus Program.pureMem (MtState.ofSingle s0) ms1 ∧ MtStepsPlus Program.pureMem ms1 ms2 ∧
    MtStepsPlus Program.pureMem ms2 ms3 ∧ ms1.toLinuxOsState.trace = [] ∧ ms2.toLinuxOsState.trace = [] ∧
    ms3.toLinuxOsState.trace = [] ∧ ProcessTerminatedOutcome ms3 { exitCode := 42#64, signal := none, stdout := [], stderr := [], fs := s0.os.fs }
private def initMFrag (s0 : Arm64.State) (base : BitVec 64) (words : List (BitVec 32)) : MachineFrag :=
  { codeMem := (fragCodeAt base (words.flatMap AsmCore.leBytes32)).codeMem, regs := some (.excl ⟨MachineRegs.ofState s0⟩),
    exclMon := some (.excl ⟨none⟩), hwMon := { exclMonAddr := some (.excl ⟨none⟩) },
    os := { stdout := some (.excl ⟨.batch []⟩), stderr := some (.excl ⟨.batch []⟩), fsEntries := some (.discard, Iris.toAgree ⟨AtomSep.FsView.plain s0.os.fs.entries⟩) } }
private def initFragOf (s0 : Arm64.State) (base : BitVec 64) (words : List (BitVec 32)) : MtMachineFrag := atTid mainTid (initMFrag s0 base words)
private abbrev WpRefGoal {Ev Out : Type} (obs : ProcessObserver Ev Out) (wordsB wordsA : List (BitVec 32)) (k0 : Nat) : Prop :=
  ∀ sB sA : Arm64.State, sA.status = .Running → sA.pc = refCodeBase → sA.os.trace = [] →
    (∀ a, sA.icache a = .synced) → sA.sve.pendingMovprfx = none →
    codeBytesAt sA.mem refCodeBase (wordsA.flatMap AsmCore.leBytes32) → sB.os.fs.entries = sA.os.fs.entries →
    ∃ stepSpec : RefStepSpec, iprop(singleThread (Extra := EmptyExtra) (.own 1) ∗ ownMtFrag (initFragOf sB refCodeBase wordsB) ∗
        ownSpecStateFrag (MtState.ofSingle sA) k0 ∗ effOwn [] ∗ ctOwn [] ∗ syscOwn [] ∗ memCred 0) ⊢
      |={⊤, ⊤}=> wpRef (Extra := EmptyExtra) Program.pureMem obs stepSpec mainTid ⊤ refCodeBase

private theorem traceChan_step_erasedChan (tr delta : List Arm64.Effect) (rem : Nat) :
    iprop(ownTraceChanAuth (Extra := EmptyExtra) tr rem ∗ erasedChan) ⊢ |==> iprop((∃ rem' : Nat, ownTraceChanAuth (tr ++ delta) rem') ∗ erasedChan) := by
  have hmem : memBudgetAuth (memAccessBytes tr) rem • memBudgetCred 0 ~~> memBudgetAuth (memAccessBytes (tr ++ delta)) rem • memBudgetCred 0 := by
    unfold memBudgetAuth memBudgetCred; simp only [↓reduceIte]
    exact Iris.View.auth_one_op_frag_update fun _ bf hrel => by cases bf <;> simpa [MemBudgetViewRel] using hrel
  have hstep : iprop(ownTraceChanAuth (Extra := EmptyExtra) tr rem ∗ erasedChan) ⊢ |==> iprop(ownTraceChanAuth (tr ++ delta) rem ∗ erasedChan) := by
    unfold erasedChan effIgnored ctIgnored syscIgnored memCred effChanIgnored ctChanIgnored syscChanIgnored memChanCred
    rw [← ownTraceChanRaw_quad (Extra := EmptyExtra) (optOutIgnored (α := List Arm64.Effect))
      (optOutIgnored (α := Option (List Arm64.Effect))) (optOutIgnored (α := List Arm64.SyscallEvent)) (memBudgetCred 0)]
    exact traceChan_step (optOut_update_ignored _ _) (optOut_update_ignored _ _) (optOut_update_ignored _ _) hmem
  exact hstep.trans (Iris.BIUpdate.mono (sep_mono (Iris.BI.exists_intro rem) .rfl))
private theorem mtMachineRelProp_update_regs {ms : GhostMtState} {tid : Tid} {ts : ThreadState} {s' : Arm64.State} {rb rb' : MachineRegs}
    {newMon : Option ExclMonitor} {invOthers : Bool} {f_frame : MtMachineFrag} (hts : ms.threads tid = some ts)
    (hregs' : MachineRegs.ofState s' = rb') (hmem : s'.mem = (ms.toThreadSingle ts).mem) (hos : s'.os = (ms.toThreadSingle ts).os)
    (htp : s'.tpidrEl0 = (ms.toThreadSingle ts).tpidrEl0) (hexcl : s'.exclFails = (ms.toThreadSingle ts).exclFails)
    (hic : s'.icache = (ms.toThreadSingle ts).icache)
    (hrel : MtMachineRelProp ms (atTid tid (fragRegs rb) • f_frame)) :
    MtMachineRelProp (ms.applyThreadSingle tid ts s' newMon invOthers) (atTid tid (fragRegs rb') • f_frame) := by
  have hprev := mtMachineRelProp_mono_left (Iris.ORA.comm (x := atTid tid (fragRegs rb)) (y := f_frame) ▸ hrel)
  have hproj : MachineRelProp (ms.toThreadSingle ts) (fragRegs rb • projectTid tid f_frame) := by
    have h1 := ((mtMachineRelProp_threadSingle_iff hts _).mp hrel).2.1; rwa [projectTid_op, projectTid_atTid] at h1
  have hupd := machineRelProp_upd_linux (s := ms.toThreadSingle ts) (s' := s') (rb := rb) (rb' := rb')
    (fPre := {}) (fPost := {}) hregs' htp hexcl (fun _ hl => by simpa [hmem, hos] using hl)
    (fun a => by rw [hic]) (fun _ _ h => nomatch h) (projectTid tid f_frame)
  have hunit : ofLinux ({} : LinuxMemFrag) = Iris.UORA.unit := rfl
  rw [hunit, Iris.ORA.comm (y := Iris.UORA.unit), Iris.UORA.unit_left_id] at hupd
  exact mtMachineRelProp_applyThreadSingle hts hprev (hupd hproj)
    (by have hm := ((mtMachineRelProp_threadSingle_iff hts _).mp hrel).2.2.2.2.1
        simpa [projectTid, MtMachineFrag.op_threads, atTid, toThreadCpu, ThreadCpuFrag.op_exclMon, fragRegs, fragRegsCore] using hm)
    (by have hhw := ((mtMachineRelProp_threadSingle_iff hts _).mp hrel).2.2.2.2.2.1
        rw [projectTid_op, projectTid_atTid] at hhw; simpa [fragRegs, fragRegsCore] using hhw)
private theorem sep_frame_step {C R A B D W A' B' D' : MtIPropFor EmptyExtra}
    (hcont : iprop(R ∗ A' ∗ B' ∗ D') ⊢ W) : iprop(C ∗ R ∗ A ∗ B ∗ D) ⊢ iprop(C ∗ A ∗ B ∗ D ∗ (A' -∗ B' -∗ D' -∗ W)) :=
  sep_mono .rfl ((sep_comm.mp.trans (sep_assoc.mp.trans (sep_mono .rfl sep_assoc.mp))).trans
    (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl (Iris.BI.wand_intro_left (sep_comm.mp.trans
      (Iris.BI.wand_intro_left (sep_comm.mp.trans (Iris.BI.wand_intro_left (sep_comm.mp.trans (sep_assoc.mp.trans (sep_assoc.mp.trans hcont))))))))))))
private theorem pure_eval_side {inst : Instr} {pc pc' : BitVec 64} {word : BitVec 32} {rb rb' : MachineRegs} (heval : PureRegEval inst pc pc' rb rb')
    {ms : GhostMtState} {ts : ThreadState} (hts : ms.threads mainTid = some ts) (hr : ts.status = .Running) (hp : ts.pc = pc) (hva : UserVaMapped ms.shared.mem)
    (hrel : MtMachineRelProp ms (atTid mainTid (fragCodeAt pc (leBytes32 word)) • atTid mainTid (fragRegs rb))) :
    let s' := execInstPure inst (ms.toThreadSingle ts)
    s'.status = .Running ∧ s'.pc = pc' ∧ UserVaMapped s'.mem ∧ s'.os = (ms.toThreadSingle ts).os ∧
    (∀ nm io ff, UserVaMapped ms.shared.mem → MtSigStateInv ms → MtMachineRelProp ms (atTid mainTid (fragRegs rb) • ff) →
      MtMachineRelProp (ms.applyThreadSingle mainTid ts s' nm io) (atTid mainTid (fragRegs rb') • ff)) ∧
    (∀ _ : MtTpidrDiscardOnly (atTid mainTid (fragRegs rb)), MtTpidrDiscardOnly (atTid mainTid (fragRegs rb'))) ∧
    (∀ nm io ff, MtDitRel ms (atTid mainTid (fragRegs rb) • ff) → MtDitRel (ms.applyThreadSingle mainTid ts s' nm io) (atTid mainTid (fragRegs rb') • ff)) ∧
    (∀ delta tr rem, iprop(ownTraceChanAuth (Extra := EmptyExtra) tr rem ∗ erasedChan) ⊢ |==> iprop((∃ rem', ownTraceChanAuth (tr ++ delta) rem') ∗ erasedChan)) := by
  have hrb : MachineRegs.ofState (ms.toThreadSingle ts) = rb := by
    rw [← atTid_op] at hrel; have hm := ((mtMachineRelProp_threadSingle_iff hts _).mp hrel).2.1
    rw [projectTid_atTid, show MachineRelProp (ms.toThreadSingle ts) _ ↔ MachineRelPropCore arm64LinuxCpuView (ms.toThreadSingle ts) _ from Iff.rfl,
      machineRelPropCore_iff_linux] at hm; exact hm.1
  obtain ⟨hr', hp', hrg', hm', ho', ht', hx', hd', hic', _⟩ := heval (ms.toThreadSingle ts) hr hp hrb
  exact ⟨hr', hp', by rwa [hm'], ho', fun _ _ _ _ _ hrf => mtMachineRelProp_update_regs hts hrg' hm' ho' ht' hx' hic' hrf,
    fun _ => (mtTpidrDiscardOnly_atTid_iff mainTid _).mpr trivial,
    fun _ _ _ hdf => mtDitRel_applyThreadSingle hts hd' (mtDitRel_mono_right hdf), fun d tr rem => traceChan_step_erasedChan tr d rem⟩
private theorem step_reg_lockstep {Ev Out : Type} {obs : ProcessObserver Ev Out} {stepSpec : RefStepSpec}
    {pc pc' : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs} {msA msA' : MtState} {k k' : Nat} {R : MtIPropFor EmptyExtra}
    (halign : pc.toNat % 4 = 0) (hdec : Arm64.decode word = some inst) (hnot_svc : inst ≠ .system false 0#16) (hnot_stxr : isExclStoreInstrU inst = false)
    (hspec : MtStepsPlus Program.pureMem msA msA') (htrA : obs.projectTrace msA'.toLinuxOsState.trace = obs.projectTrace msA.toLinuxOsState.trace)
    (heval : PureRegEval inst pc pc' rb rb') (hspecFn : ∀ ms os ts, ts.status = .Running → ts.pc = pc →
      stepSpec ms os (execThreadPure ms os ts inst) msA k = (msA', k'))
    (hcont : iprop(R ∗ ownMtFrag (atTid mainTid (fragRegs rb')) ∗ erasedChan ∗ ownSpecStateFrag msA' k') ⊢ wpRef Program.pureMem obs stepSpec mainTid ⊤ pc')
    (hnot_ldxr : isExclLoadInstrU inst = false := by decide)
    (h_not_msr_fpcr : ∀ rt, inst ≠ .sysReg false 0x5a20#15 rt := by intro _ h; cases h)
    (hdet : isDetPureInstrU inst = true := by decide)
    (hnm : isMovprfxInstrU inst = false := by decide) :
    iprop(ownMtFrag (atTid mainTid (fragCodeAt pc (leBytes32 word))) ∗ R ∗ ownMtFrag (atTid mainTid (fragRegs rb)) ∗ erasedChan ∗ ownSpecStateFrag msA k) ⊢
      wpRef Program.pureMem obs stepSpec mainTid ⊤ pc :=
  (sep_frame_step hcont).trans (wpRef_step_pure_lockstep halign hdec hnot_svc hnot_stxr hspec htrA
    (fun ms os ts hl hr hp _ hva _ hrel _ => by
      have hts : ms.threads mainTid = some ts := by simp [GhostMtState.threads, hl]
      have hrb : machineRegsOfThread ts = rb := by
        have h1 := ((mtMachineRelProp_threadSingle_iff hts _).mp hrel).2.1
        rw [projectTid_op, projectTid_atTid, projectTid_atTid, machineRelProp_iff_linux] at h1
        rw [machineRegsOfThread_eq_toThreadSingle]; exact h1.1
      have hmem := (heval (ms.toThreadSingle ts) hr hp (by rwa [← machineRegsOfThread_eq_toThreadSingle])).2.2.2.1
      obtain ⟨a, b, c, d, e, f, g, h⟩ := pure_eval_side heval hts hr hp hva hrel; exact ⟨a, b, hmem, c, d, e, f, g, h _⟩)
    (fun ms os ts _ hr hp _ _ _ _ _ => hspecFn ms.ms os ts hr hp) (hnot_ldxr := hnot_ldxr) (h_not_msr_fpcr := h_not_msr_fpcr) (hdet := hdet) (hnm := hnm)
    (hhw_upd := ⟨fun _ => by dsimp only [atTid]; split <;> rfl, fun _ => by dsimp only [atTid]; split <;> rfl, rfl, rfl⟩))
private theorem eval_movz (pc : BitVec 64) (r : BitVec 5) (imm : BitVec 16) (rb : MachineRegs) (hreg : r = 0#5 ∨ r = 8#5) :
    PureRegEval (.moveWide .W64 .MOVZ (.gpr r) imm 0) pc (pc + 4#64) rb (if r == 0#5 then { rb with x0 := imm.zeroExtend 64 } else { rb with x8 := imm.zeroExtend 64 }) := by
  intro s hr hp hrb; subst hp; subst hrb; refine ⟨hr, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rcases hreg with rfl | rfl <;> simp [execInstPure, execMoveWide, CpuState.writeReg64, CpuState.writeReg, CpuState.advancePC, MachineRegs.ofState, RegFile.read, RegFile.write]
private theorem eval_add_x0 (pc : BitVec 64) (imm12 : BitVec 12) (rb : MachineRegs) :
    PureRegEval (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 0#5) imm12 false) pc (pc + 4#64) rb { rb with x0 := rb.x0 + imm12.zeroExtend 64 } := by
  intro s hr hp hrb; subst hp; subst hrb
  rw [show execInstPure (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 0#5) imm12 false) s = (s.writeReg64 (.gpr 0#5) (s.readReg64 (.gpr 0#5) + imm12.zeroExtend 64)).advancePC by
    simp [execInstPure, execAddSubImm, evalAddSub, CpuState.readReg, CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64]]
  refine ⟨hr, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp [CpuState.advancePC, CpuState.writeReg64, CpuState.readReg64, MachineRegs.ofState, RegFile.read, RegFile.write]
private theorem initMFrag_eq_op (s0 : Arm64.State) (base : BitVec 64) (words : List (BitVec 32)) :
    initMFrag s0 base words = fragCodeAt base (words.flatMap AsmCore.leBytes32) •
      (fragRegs (MachineRegs.ofState s0) • (fragStdout [] • (fragStderr [] • fragFsEntries .discard s0.os.fs.entries))) := by
  have hcode : (fragCodeAt base (words.flatMap AsmCore.leBytes32)).codeMem =
      (fragCodeAt base (words.flatMap AsmCore.leBytes32) • (fragRegs (MachineRegs.ofState s0) • (fragStdout [] • (fragStderr [] • fragFsEntries .discard s0.os.fs.entries)))).codeMem := by
    funext a; change (fragCodeAt base _).codeMem a = (fragCodeAt base _).codeMem a • none; cases (fragCodeAt base _).codeMem a <;> rfl
  apply MachineFragCore.ext <;> first | exact hcode | rfl
private theorem initFragOf_rel {s0 : Arm64.State} {base : BitVec 64} {words : List (BitVec 32)}
    (hfd1 : s0.os.fs.fds 1#64 = some refOutFdEntry) (hfd2 : s0.os.fs.fds 2#64 = some refOutFdEntry)
    (hc1 : s0.os.fs.isStdioClosed 1#64 = false) (hc2 : s0.os.fs.isStdioClosed 2#64 = false)
    (hcwd : s0.os.fs.cwd = rootInodeId) (humask : s0.os.fs.umask = 0o022#16) (htr : s0.os.trace = [])
    (hic : ∀ a, s0.icache a = .synced) (hofd : FsOfdInv s0.os.fs)
    (hcode : codeBytesAt s0.mem base (words.flatMap AsmCore.leBytes32)) (hlen : (words.flatMap AsmCore.leBytes32).length ≤ 2 ^ 64) :
    MtMachineRelProp (GhostMtState.ofSingle s0) (initFragOf s0 base words) := by
  unfold initFragOf initMFrag; rw [mtMachineRelProp_ofSingle_iff, machineRelProp_iff_linux]; unfold LinuxMemRel LinuxMemRelOom
  dsimp only [toLinux, toLinuxCore, ExclOptRel, DfracAgreeOptRel, StdoutViewRel, StderrViewRel, VaSlotsRelCore]
  refine ⟨⟨rfl, trivial, (fun _ h => nomatch h),
    ⟨fun a _ _ => by simp [arm64LinuxCpuView, hic a, ICacheState.rank], fun _ _ h => nomatch h⟩,
    (fun _ _ h => nomatch h), ?_, (fun _ _ h => nomatch h), trivial, Nat.zero_le _,
    ⟨fun _ => hofd, fun _ _ h => nomatch h⟩, Nat.zero_le _, trivial, ⟨hc1, ⟨refOutFdEntry, hfd1, rfl, rfl⟩, by simp [htr, ProcessOutcome.traceStreamBytes]⟩,
    ⟨hc2, ⟨refOutFdEntry, hfd2, rfl, rfl⟩, by simp [htr, ProcessOutcome.traceStreamBytes]⟩, ⟨Iris.DFrac.valid_discard, ⟨.plain s0.os.fs.entries, rfl, ⟨rfl, hcwd, humask⟩⟩⟩,
    ⟨.gib64, (fun g' _ => by cases g' <;> exact VaPool.empty_unit), Or.inl VaPool.empty_unit⟩,
    trivial, trivial, trivial, trivial, (fun _ h => nomatch h), (fun _ => trivial)⟩, trivial, ⟨trivial, trivial, trivial, trivial⟩⟩
  intro a ag hag
  change (if (words.flatMap AsmCore.leBytes32).length ≤ 2 ^ 64 then
    if h : (a - base).toNat < (words.flatMap AsmCore.leBytes32).length then some (Iris.toAgree ⟨(words.flatMap AsmCore.leBytes32)[(a - base).toNat]'h⟩) else none
    else if a == 0#64 then some badAgreeByte else none) = some ag at hag
  simp only [hlen, ↓reduceIte] at hag; split at hag
  · rename_i hlt; cases hag; have h1 := hcode (a - base).toNat hlt; rw [show base + BitVec.ofNat 64 (a - base).toNat = a by bv_omega] at h1; exact ⟨_, rfl, h1.1, h1.2.1, h1.2.2⟩
  · cases hag
private theorem fetchMem_of_codeBytesAt {m : Memory} {base : BitVec 64} {bs : List (BitVec 8)} {idx : Nat} {w : BitVec 32} {inst : Instr}
    (hcode : codeBytesAt m base bs) (halign : base.toNat % 4 = 0) (hdec : Arm64.decode w = some inst)
    (hbytes : ∀ j : Fin 4, bs[4 * idx + j.val]? = some ((AsmCore.leBytes32 w)[j.val]'(by simp [AsmCore.leBytes32])))
    (hpack : ((AsmCore.leBytes32 w)[3]'(by simp [AsmCore.leBytes32])) ++ ((AsmCore.leBytes32 w)[2]'(by simp [AsmCore.leBytes32])) ++
             ((AsmCore.leBytes32 w)[1]'(by simp [AsmCore.leBytes32])) ++ ((AsmCore.leBytes32 w)[0]'(by simp [AsmCore.leBytes32])) = w) :
    Program.pureMem.fetchMem m (base + BitVec.ofNat 64 (4 * idx)) = some inst := by
  have hb : ∀ j : Fin 4, m.perm (base + BitVec.ofNat 64 (4 * idx) + BitVec.ofNat 64 j.val) = some Perm.rx ∧
      m.read8 (base + BitVec.ofNat 64 (4 * idx) + BitVec.ofNat 64 j.val) = (AsmCore.leBytes32 w)[j.val]'(by simp [AsmCore.leBytes32]) := fun j => by
    have ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp (hbytes j); have hc := hcode (4 * idx + j.val) hlt
    rw [show base + BitVec.ofNat 64 (4 * idx) + BitVec.ofNat 64 j.val = base + BitVec.ofNat 64 (4 * idx + j.val) by bv_omega]; exact ⟨hc.1, hc.2.2.trans heq⟩
  have hcan : m.canExec (base + BitVec.ofNat 64 (4 * idx)) 4 = true := by
    have p0 : m.perm (base + BitVec.ofNat 64 (4 * idx)) = some Perm.rx := by simpa using (hb ⟨0, by omega⟩).1
    have p2 : m.perm (base + BitVec.ofNat 64 (4 * idx) + 1#64 + 1#64) = some Perm.rx := by rw [show base + BitVec.ofNat 64 (4 * idx) + 1#64 + 1#64 = base + BitVec.ofNat 64 (4 * idx) + 2#64 by bv_omega]; exact (hb ⟨2, by omega⟩).1
    have p3 : m.perm (base + BitVec.ofNat 64 (4 * idx) + 1#64 + 1#64 + 1#64) = some Perm.rx := by rw [show base + BitVec.ofNat 64 (4 * idx) + 1#64 + 1#64 + 1#64 = base + BitVec.ofNat 64 (4 * idx) + 3#64 by bv_omega]; exact (hb ⟨3, by omega⟩).1
    simp only [Mem.canExec, Mem.allPerm, p0, (hb ⟨1, by omega⟩).1, p2, p3, Perm.rx, Option.x, Bool.and_true]
  have hread : m.read32 (base + BitVec.ofNat 64 (4 * idx)) = w := by unfold Mem.read32; rw [(hb ⟨0, by omega⟩).2, (hb ⟨1, by omega⟩).2, (hb ⟨2, by omega⟩).2, (hb ⟨3, by omega⟩).2]; exact hpack
  unfold CpuProgram.fetchMem; simp [halign, hcan, hread, hdec]

/-! ### Spec-Side Stepping & Shared `wpRef` Combinators -/

private theorem fetchState_eq_fetchMem_of_synced {s : Arm64.State} (hic : ∀ a, s.icache a = .synced) :
    Program.pureMem.fetchState s = Program.pureMem.fetchMem s.mem s.pc := by
  have h : ∀ a n, s.allIcacheSynced a n = true := fun a n => by
    induction n generalizing a with
    | zero => rfl
    | succ n ih => simp only [CpuState.allIcacheSynced, hic a, beq_self_eq_true, Bool.true_and]; exact ih _
  simp [CpuProgram.fetchState, h]
private theorem mtStep_pure_eval {ms : MtState} {ts : ThreadState} {inst : Instr} {pc' : BitVec 64} {rb' : MachineRegs}
    (hge : ms.shared.groupExit = none) (hts : ms.threads mainTid = some ts) (hrun : ts.status = .Running) (hfw : ts.futexWait = none)
    (hic : ∀ a, ms.shared.icache a = .synced) (hmov : ts.sve.pendingMovprfx = none)
    (hfetch : Program.pureMem.fetchMem ms.shared.mem ts.pc = some inst) (hnot_svc : inst ≠ .system false 0#16)
    (hdet : execInst inst (ms.toThreadSingle ts) = .det (execInstPure inst (ms.toThreadSingle ts)))
    (hplain : execThreadPure ms mainTid ts inst = ms.applyThreadSingle mainTid ts (execInstPure inst (ms.toThreadSingle ts)) ts.exclMon false)
    (heval : PureRegEval inst ts.pc pc' (MachineRegs.ofState (ms.toThreadSingle ts)) rb') :
    let ms' := execThreadPure ms mainTid ts inst
    MtStepsPlus Program.pureMem ms ms' ∧ ms'.shared.groupExit = none ∧ ms'.shared.mem = ms.shared.mem ∧
    ms'.shared.fs = ms.shared.fs ∧ ms'.shared.icache = ms.shared.icache ∧ ms'.toLinuxOsState.trace = ms.toLinuxOsState.trace ∧
    ∃ ts', ms'.threads mainTid = some ts' ∧ ts'.status = .Running ∧ ts'.futexWait = none ∧ ts'.pc = pc' ∧ ts'.regs.read 0#5 = rb'.x0 ∧ ts'.regs.read 8#5 = rb'.x8 ∧ ts'.sve.pendingMovprfx = none := by
  obtain ⟨hr', hp', hrg', hm', ho', _, _, _, hic', hsve'⟩ := heval (ms.toThreadSingle ts) hrun rfl rfl
  have hfs : Program.pureMem.fetchState (ms.toThreadSingle ts) = some inst := by
    rw [fetchState_eq_fetchMem_of_synced (fun a => by simpa [MtState.toThreadSingle] using hic a)]; exact hfetch
  refine ⟨mtStepsPlus_single ⟨mainTid, MtStep.exec hge hts hrun hfw hfs hnot_svc (by rw [hdet]; rfl)⟩, ?_⟩; rw [hplain]
  let s' := execInstPure inst (ms.toThreadSingle ts)
  let ts' := ThreadState.mk s'.regs s'.vregs s'.sp s'.pc s'.pstate s'.tpidrEl0 s'.fpsr s'.fpcr s'.tbi0 s'.dit s'.exclFails s'.sve ts.exclMon s'.status s'.os.sigAltStack s'.os.sigMask s'.os.sigPending ts.clearChildTid none 0xffffffff#32 true ts.sigTrampolineDepth
  exact ⟨by simp [MtState.applyThreadSingle, hr', hge], hm', congrArg LinuxOsState.fs ho', hic',
    by simp only [MtState.applyThreadSingle, MtState.toLinuxOsState]; exact congrArg LinuxOsState.trace ho', ts', by simp [MtState.applyThreadSingle, ts', s'], hr', rfl, hp',
    by simpa [MachineRegs.ofState, ts', s'] using congrArg MachineRegs.x0 hrg', by simpa [MachineRegs.ofState, ts', s'] using congrArg MachineRegs.x8 hrg',
    by change s'.sve.pendingMovprfx = none; rw [hsve']; exact hmov⟩
private theorem mtRun_exit42_tail {ms : MtState} {ts : ThreadState} (hge : ms.shared.groupExit = none) (hts : ms.threads mainTid = some ts)
    (hrun : ts.status = .Running) (hfw : ts.futexWait = none) (htr : ms.toLinuxOsState.trace = []) (hx0 : ts.regs.read 0#5 = 42#64)
    (hic : ∀ a, ms.shared.icache a = .synced) (hmov : ts.sve.pendingMovprfx = none)
    (hf1 : Program.pureMem.fetchMem ms.shared.mem ts.pc = some (.moveWide .W64 .MOVZ (.gpr 8#5) 94#16 0))
    (hf2 : Program.pureMem.fetchMem ms.shared.mem (ts.pc + 4#64) = some (.system false 0#16)) :
    ∃ ms2 ms3, MtStepsPlus Program.pureMem ms ms2 ∧ MtStepsPlus Program.pureMem ms2 ms3 ∧ ms2.toLinuxOsState.trace = [] ∧
      ms3.toLinuxOsState.trace = [] ∧ ProcessTerminatedOutcome ms3 { exitCode := 42#64, signal := none, stdout := [], stderr := [], fs := ms.shared.fs } := by
  obtain ⟨h12, hge2, hm2, hfs2, hic2, htr2, ts2, hts2, hr2, hfw2, hpc2, hx0_2, hx8_2, hmov2⟩ :=
    mtStep_pure_eval hge hts hrun hfw hic hmov hf1 (by decide) (by simp [execInst, execInstCore, MtState.toThreadSingle, hmov]) rfl (eval_movz ts.pc 8#5 94#16 _ (Or.inr rfl))
  let ms2 := execThreadPure ms mainTid ts (.moveWide .W64 .MOVZ (.gpr 8#5) 94#16 0)
  let ts3 : ThreadState := { ts2 with status := .Exited 42#64, exclMon := none, futexWait := none }
  let ms3 : MtState := { ms2 with shared := { ms2.shared with groupExit := some (.Exited 42#64) }, threads := fun t => if t == mainTid then some ts3 else ms2.threads t }
  have hx0' : ts2.regs.read 0#5 &&& 0xff#64 = 42#64 := by rw [show ts2.regs.read 0#5 = 42#64 by simpa [MachineRegs.ofState, MtState.toThreadSingle, hx0] using hx0_2]; decide
  have hsvc : MtSvcStep Program.pureMem ms2 mainTid ts2 ms3 := by
    simp only [MtSvcStep, Program.pureMem, MtState.toThreadSingle, CpuState.readReg64, show ts2.regs.read 8#5 = SYS_EXIT_GROUP by simpa [SYS_EXIT_GROUP] using hx8_2, SYS_CLONE, SYS_EXIT, SYS_EXIT_GROUP]
    exact ⟨ts2.sve, rfl, hmov2, by simp [ms3, ts3, MtState.toThreadSingle, CpuState.readReg64, hx0']⟩
  have htr3' : ms3.toLinuxOsState.trace = [] := by simpa [ms3, MtState.toLinuxOsState] using htr2.trans htr
  have hfs2_s : Program.pureMem.fetchState (ms2.toThreadSingle ts2) = some (.system false 0#16) := by
    rw [fetchState_eq_fetchMem_of_synced (fun a => by change ms2.shared.icache a = _; dsimp only [ms2]; rw [hic2]; exact hic a)]
    change Program.pureMem.fetchMem ms2.shared.mem ts2.pc = _; rw [hm2, hpc2]; exact hf2
  refine ⟨ms2, ms3, h12, mtStepsPlus_single ⟨mainTid, MtStep.exec_svc hge2 hts2 hr2 hfw2 hfs2_s hmov2 hsvc⟩,
    htr2.trans htr, htr3', Or.inl ⟨42#64, by simp [MtState.procStatus, ms3], ?_⟩⟩
  change _ = ProcessOutcome.ofOsState 42#64 ms3.toLinuxOsState; simp only [ProcessOutcome.ofOsState, ProcessOutcome.traceStreamBytes, htr3', List.filterMap_nil]
  exact congrArg (fun f : FsState => ({ exitCode := 42#64, signal := none, stdout := [], stderr := [], fs := f } : ProcessOutcome)) hfs2.symm
private theorem specRun_steps (s0 : Arm64.State) (hrun : s0.status = .Running) (hpc : s0.pc = refCodeBase)
    (htr : s0.os.trace = []) (hic : ∀ a, s0.icache a = .synced) (hmov : s0.sve.pendingMovprfx = none) (hcode : codeBytesAt s0.mem refCodeBase (specCodeWords.flatMap AsmCore.leBytes32)) : SpecRunTrace s0 := by
  let ms0 := MtState.ofSingle s0; let ts0 := ThreadState.ofSingle s0
  obtain ⟨h01, hge1, hm1, hfs1, hic1, htr1, ts1, hts1, hr1, hfw1, hpc1, hx0_1, _, hmov1⟩ :=
    mtStep_pure_eval (ms := ms0) (ts := ts0) (by dsimp only [ms0, MtState.ofSingle, SharedState.ofSingle]; rw [hrun])
      (by simp [ms0, ts0, MtState.ofSingle]) hrun rfl hic hmov
      (by change Program.pureMem.fetchMem s0.mem s0.pc = _; rw [hpc]; exact fetchMem_of_codeBytesAt (idx := 0) (w := movzX0_42Word) hcode (by decide) (by decide) (by decide) (by decide))
      (by decide) (by simp [execInst, execInstCore, MtState.toThreadSingle, ms0, ts0, ThreadState.ofSingle, hmov]) rfl (eval_movz ts0.pc 0#5 42#16 _ (Or.inl rfl))
  have hpc1' : ts1.pc = refCodeBase + 4#64 := by rw [hpc1]; exact congrArg (· + 4#64) hpc
  obtain ⟨ms2, ms3, h12, h23, htr2, htr3, hterm3⟩ := mtRun_exit42_tail hge1 hts1 hr1 hfw1 (htr1.trans htr) hx0_1 (fun a => by rw [hic1]; exact hic a) hmov1
    (by rw [hm1, hpc1']; exact fetchMem_of_codeBytesAt (idx := 1) (w := movzX8_94Word) hcode (by decide) (by decide) (by decide) (by decide))
    (by rw [hm1, hpc1', show (refCodeBase + 4#64) + 4#64 = refCodeBase + 8#64 by decide]; exact fetchMem_of_codeBytesAt (idx := 2) (w := svc0Word) hcode (by decide) decode_svc0WordU (by decide) (by decide))
  exact ⟨_, ms2, ms3, h01, h12, h23, htr1.trans htr, htr2, htr3, by rw [hfs1] at hterm3; exact hterm3⟩
private theorem implRun_steps (s0 : Arm64.State) (hrun : s0.status = .Running) (hpc : s0.pc = refCodeBase)
    (htr : s0.os.trace = []) (hic : ∀ a, s0.icache a = .synced) (hmov : s0.sve.pendingMovprfx = none) (hcode : codeBytesAt s0.mem refCodeBase (implCodeWords.flatMap AsmCore.leBytes32)) : SpecRunTrace s0 := by
  let ms0 := MtState.ofSingle s0; let ts0 := ThreadState.ofSingle s0
  obtain ⟨h01, hge1, hm1, hfs1, hic1, htr1, ts1, hts1, hr1, hfw1, hpc1, hx0_1, _, hmov1⟩ :=
    mtStep_pure_eval (ms := ms0) (ts := ts0) (by dsimp only [ms0, MtState.ofSingle, SharedState.ofSingle]; rw [hrun])
      (by simp [ms0, ts0, MtState.ofSingle]) hrun rfl hic hmov
      (by change Program.pureMem.fetchMem s0.mem s0.pc = _; rw [hpc]; exact fetchMem_of_codeBytesAt (idx := 0) (w := movzX0_20Word) hcode (by decide) (by decide) (by decide) (by decide))
      (by decide) (by simp [execInst, execInstCore, MtState.toThreadSingle, ms0, ts0, ThreadState.ofSingle, hmov]) rfl (eval_movz ts0.pc 0#5 20#16 _ (Or.inl rfl))
  have hpc1' : ts1.pc = refCodeBase + 4#64 := by rw [hpc1]; exact congrArg (· + 4#64) hpc
  obtain ⟨h12, hge2, hm2, hfs2, hic2, htr2, ts2, hts2, hr2, hfw2, hpc2, hx0_2, _, hmov2⟩ :=
    mtStep_pure_eval hge1 hts1 hr1 hfw1 (fun a => by rw [hic1]; exact hic a) hmov1 (by rw [hm1, hpc1']; exact fetchMem_of_codeBytesAt (idx := 1) (w := addX0_22Word) hcode (by decide) (by decide) (by decide) (by decide))
      (by decide) (by simp [execInst, execInstCore, MtState.toThreadSingle, hmov1]) rfl (eval_add_x0 ts1.pc 22#12 _)
  have hpc2' : ts2.pc = refCodeBase + 8#64 := by rw [hpc2, hpc1']; decide
  obtain ⟨ms3, ms4, h23, h34, htr3, htr4, hterm4⟩ := mtRun_exit42_tail hge2 hts2 hr2 hfw2 (htr2.trans (htr1.trans htr))
    (by rw [show ts2.regs.read 0#5 = 20#64 + BitVec.zeroExtend 64 22#12 by simpa [MachineRegs.ofState, MtState.toThreadSingle, hx0_1] using hx0_2]; decide)
    (fun a => by rw [hic2, hic1]; exact hic a) hmov2
    (by rw [hm2, hm1, hpc2']; exact fetchMem_of_codeBytesAt (idx := 2) (w := movzX8_94Word) hcode (by decide) (by decide) (by decide) (by decide))
    (by rw [hm2, hm1, hpc2', show (refCodeBase + 8#64) + 4#64 = refCodeBase + 12#64 by decide]; exact fetchMem_of_codeBytesAt (idx := 3) (w := svc0Word) hcode (by decide) decode_svc0WordU (by decide) (by decide))
  exact ⟨_, ms3, ms4, mtStepsPlus_trans h01 h12, h23, h34, htr2.trans (htr1.trans htr), htr3, htr4, by rw [hfs2, hfs1] at hterm4; exact hterm4⟩
private def mkPcStepSpec (onRun : BitVec 64 → MtState → MtState × Nat) (onExit : MtState) : RefStepSpec :=
  fun _ tid msB' msA k => match msB'.threads tid with
    | some ts' => match ts'.status with | .Running => onRun ts'.pc msA | _ => (onExit, 0)
    | none => (msA, k)
private theorem mkPcStepSpec_running {onRun : BitVec 64 → MtState → MtState × Nat} {onExit ms msA : MtState} {os : Tid} {ts : ThreadState}
    {inst : Instr} {pc' : BitVec 64} {rb' : MachineRegs} {k : Nat} (hr : ts.status = .Running)
    (hplain : execThreadPure ms os ts inst = ms.applyThreadSingle os ts (execInstPure inst (ms.toThreadSingle ts)) ts.exclMon false)
    (heval : PureRegEval inst ts.pc pc' (MachineRegs.ofState (ms.toThreadSingle ts)) rb') :
    mkPcStepSpec onRun onExit ms os (execThreadPure ms os ts inst) msA k = onRun pc' msA := by
  have ⟨hr', hpc', _⟩ := heval (ms.toThreadSingle ts) hr rfl rfl
  rw [hplain]; simp [mkPcStepSpec, MtState.applyThreadSingle, hr', hpc']
private theorem mkPcStepSpec_exit {onRun : BitVec 64 → MtState → MtState × Nat} {onExit ms ms' msA : MtState} {os : Tid} {ts : ThreadState} {k : Nat}
    (hex : MtExitGroupStep ms os ts ms') : mkPcStepSpec onRun onExit ms os ms' msA k = (onExit, 0) := by
  rcases hex with ⟨_, _, _, hms'⟩; dsimp only at hms'; rw [hms']; simp [mkPcStepSpec]
private theorem init_to_erased_wp {P_code R_io Reg Sp W : MtIPropFor EmptyExtra} (hstep : iprop(P_code ∗ R_io ∗ Reg ∗ erasedChan ∗ Sp) ⊢ W) :
    iprop(singleThread (Extra := EmptyExtra) (.own 1) ∗ (P_code ∗ Reg ∗ R_io) ∗ Sp ∗ effOwn [] ∗ ctOwn [] ∗ syscOwn [] ∗ memCred 0) ⊢ |={⊤, ⊤}=> W := by
  have bp : ∀ {P Q P' Q' : MtIPropFor EmptyExtra}, (P ⊢ |==> P') → (Q ⊢ |==> Q') → (iprop(P ∗ Q) ⊢ |==> iprop(P' ∗ Q')) := fun h1 h2 =>
    (sep_mono h1 h2).trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono (sep_comm.mp.trans Iris.BIUpdate.frame_right |>.trans (Iris.BIUpdate.mono sep_comm.mp)))) |>.trans Iris.BIUpdate.trans
  have hdisc : iprop(effOwn (Extra := EmptyExtra) [] ∗ ctOwn [] ∗ syscOwn [] ∗ memCred 0) ⊢ |==> erasedChan :=
    bp (effOwn_discard []) (bp (ctOwn_discard []) (bp (syscOwn_discard []) Iris.BIUpdate.intro))
  have hperm : iprop(singleThread (Extra := EmptyExtra) (.own 1) ∗ (P_code ∗ Reg ∗ R_io) ∗ Sp ∗ effOwn [] ∗ ctOwn [] ∗ syscOwn [] ∗ memCred 0) ⊢
      iprop((effOwn [] ∗ ctOwn [] ∗ syscOwn [] ∗ memCred 0) ∗ ((P_code ∗ Reg ∗ R_io) ∗ Sp)) := Iris.BI.sep_elim_right.trans (sep_assoc.mpr.trans sep_comm.mp)
  exact ((hperm.trans ((sep_mono hdisc .rfl).trans Iris.BIUpdate.frame_right)).trans (Iris.BIUpdate.mono ((sep_comm.mp.trans
    (sep_assoc.mp.trans (sep_assoc.mp.trans (sep_mono .rfl ((sep_mono sep_comm.mp sep_comm.mp).trans sep_assoc.mp))))).trans hstep))).trans bupd_fupd
private theorem fragCode_cons (pc : BitVec 64) (w : BitVec 32) (bs : List (BitVec 8)) (hlen : (leBytes32 w).length + bs.length ≤ 2 ^ 64) :
    ownMtFrag (Extra := EmptyExtra) (atTid mainTid (fragCodeAt pc (leBytes32 w ++ bs))) =
      iprop(ownMtFrag (atTid mainTid (fragCodeAt pc (leBytes32 w))) ∗ ownMtFrag (atTid mainTid (fragCodeAt (pc + 4#64) bs))) := by
  rw [fragCodeAt_append hlen, atTid_op, ownMtFrag_op]; rfl
private theorem wpRef_exit42_tail {Ev Out : Type} (obs : ProcessObserver Ev Out) (hobs : ExternalOutcomeObserver obs)
    {stepSpec : RefStepSpec} {pc : BitVec 64} {rb : MachineRegs} {entriesA entriesB : FsPath → Option FsEntry} {msA1 msA2 msA3 : MtState} {fsA : FsState}
    (halign : pc.toNat % 4 = 0) (halign' : (pc + 4#64).toNat % 4 = 0) (hx0 : rb.x0 = 42#64) (hfsA : fsA.entries = entriesA) (hfsEq : entriesB = entriesA)
    (hst12 : MtStepsPlus Program.pureMem msA1 msA2) (hst23 : MtStepsPlus Program.pureMem msA2 msA3)
    (htr12 : obs.projectTrace msA2.toLinuxOsState.trace = obs.projectTrace msA1.toLinuxOsState.trace) (htr23 : obs.projectTrace msA3.toLinuxOsState.trace = obs.projectTrace msA2.toLinuxOsState.trace)
    (hterm : ProcessTerminatedOutcome msA3 { exitCode := 42#64, signal := none, stdout := [], stderr := [], fs := fsA })
    (hfn1 : ∀ ms os ts, ts.status = .Running → ts.pc = pc → stepSpec ms os (execThreadPure ms os ts (.moveWide .W64 .MOVZ (.gpr 8#5) 94#16 0)) msA1 0 = (msA2, 0))
    (hfn2 : ∀ ms os ts ms', MtExitGroupStep ms os ts ms' → stepSpec ms os ms' msA2 0 = (msA3, 0)) :
    iprop(ownMtFrag (Extra := EmptyExtra) (atTid mainTid (fragCodeAt pc (leBytes32 movzX8_94Word))) ∗
          (ownMtFrag (atTid mainTid (fragCodeAt (pc + 4#64) (leBytes32 svc0WordU))) ∗ ownMtFrag (atTid mainTid (fragStdout [])) ∗
           ownMtFrag (atTid mainTid (fragStderr [])) ∗ ownMtFrag (atTid mainTid (fragFsEntries .discard entriesB))) ∗
          ownMtFrag (atTid mainTid (fragRegs rb)) ∗ erasedChan ∗ ownSpecStateFrag msA1 0) ⊢ wpRef Program.pureMem obs stepSpec mainTid ⊤ pc := by
  let rb' := { rb with x8 := SYS_EXIT_GROUP }
  exact step_reg_lockstep (obs := obs) (stepSpec := stepSpec) (pc := pc) (pc' := pc + 4#64) (word := movzX8_94Word) (inst := .moveWide .W64 .MOVZ (.gpr 8#5) 94#16 0)
    (rb := rb) (rb' := rb') (msA := msA1) (msA' := msA2) (k := 0) (k' := 0) halign (by decide) (by decide) rfl hst12 htr12
    (by simpa [rb', SYS_EXIT_GROUP] using eval_movz pc 8#5 94#16 rb (Or.inr rfl)) hfn1
    ((sep_assoc.mp.trans (sep_mono .rfl (sep_assoc.mpr.trans ((sep_mono sep_comm.mp .rfl).trans (sep_assoc.mp.trans (sep_mono .rfl (sep_assoc.mp.trans (sep_mono .rfl (sep_assoc.mp.trans .rfl))))))))).trans
      (wpRef_step_exit_group_lockstep (Extra := EmptyExtra) (obs := obs) (stepSpec := stepSpec) (tid := mainTid) (E := ⊤) (pc := pc + 4#64) (rb := rb') (outBytes := []) (errBytes := []) (dq := .discard)
        (entries := entriesB) (P_tc := erasedChan) (msA := msA2) (msA' := msA3) (k := 0) (k' := 0) rfl halign' rfl hst23 hterm htr23
        (fun _ _ _ _ tr rem _ _ _ => (traceChan_step_erasedChan tr _ rem).trans (Iris.BIUpdate.mono Iris.BI.sep_elim_left))
        (fun _ _ _ _ _ hex hent => ⟨hfn2 _ _ _ _ hex, hobs _ _ (show 42#64 = rb'.x0 &&& 0xff#64 by dsimp only [rb']; rw [hx0]; decide) rfl rfl rfl (by rw [hfsA, hent, hfsEq])⟩)))
private theorem wpRef_impl_refines_spec {Ev Out : Type} (obs : ProcessObserver Ev Out) (hobs : ExternalOutcomeObserver obs) :
    WpRefGoal obs implCodeWords specCodeWords 1 := by
  intro sImpl sSpec hrunA hpcA htrA hicA hmovA hcodeA hfsEntEq
  obtain ⟨msA1, msA2, msA3, hst01, hst12, hst23, htr1, htr2, htr3, hterm3⟩ := specRun_steps sSpec hrunA hpcA htrA hicA hmovA hcodeA
  let msA0 := MtState.ofSingle sSpec; let stepSpec := mkPcStepSpec (fun pc' msA => if pc' == refCodeBase + 4#64 then (msA, 0) else if pc' == refCodeBase + 8#64 then (msA1, 0) else (msA2, 0)) msA3
  refine ⟨stepSpec, ?_⟩
  let rb0 := MachineRegs.ofState sImpl; let rb1 := { rb0 with x0 := 20#64 }; let rb2 := { rb1 with x0 := 42#64 }; have htr0 : msA0.toLinuxOsState.trace = [] := htrA
  have h3 := wpRef_exit42_tail obs hobs (stepSpec := stepSpec) (pc := refCodeBase + 8#64) (rb := rb2) (by decide) (by decide) rfl rfl hfsEntEq hst12 hst23
    (by rw [htr2, htr1]) (by rw [htr3, htr2]) hterm3
    (fun ms os ts hr hp => by dsimp only [stepSpec]; rw [mkPcStepSpec_running hr rfl (eval_movz ts.pc 8#5 94#16 _ (Or.inr rfl)), hp]; simp [refCodeBase]) (fun _ _ _ _ hex => mkPcStepSpec_exit hex)
  have h2 := step_reg_lockstep (obs := obs) (stepSpec := stepSpec) (pc := refCodeBase + 4#64) (pc' := refCodeBase + 8#64) (word := addX0_22Word)
    (inst := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 0#5) 22#12 false) (rb := rb1) (rb' := rb2) (msA := msA0) (msA' := msA1) (k := 0) (k' := 0)
    (by decide) (by decide) (by decide) rfl hst01 (by rw [htr1, htr0])
    (by simpa [rb2, rb1, show (refCodeBase + 4#64) + 4#64 = refCodeBase + 8#64 by decide, show (20#64 + BitVec.zeroExtend 64 22#12) = 42#64 by decide] using eval_add_x0 (refCodeBase + 4#64) 22#12 rb1)
    (fun ms os ts hr hp => by dsimp only [stepSpec]; rw [mkPcStepSpec_running hr rfl (eval_add_x0 ts.pc 22#12 _), hp]; simp [refCodeBase])
    (sep_assoc.mp.trans (by simpa [show (refCodeBase + 8#64) + 4#64 = refCodeBase + 12#64 by decide] using h3))
  have hev1 : PureRegEval (.moveWide .W64 .MOVZ (.gpr 0#5) 20#16 0) refCodeBase (refCodeBase + 4#64) rb0 rb1 := by simpa [rb1] using eval_movz refCodeBase 0#5 20#16 rb0 (Or.inl rfl)
  have h1 := (sep_frame_step (sep_assoc.mp.trans h2)).trans (wpRef_step_pure_stutter (obs := obs) (stepSpec := stepSpec) (pc := refCodeBase) (pc' := refCodeBase + 4#64)
    (word := movzX0_20Word) (inst := .moveWide .W64 .MOVZ (.gpr 0#5) 20#16 0) (f := atTid mainTid (fragRegs rb0)) (f' := atTid mainTid (fragRegs rb1))
    (msA := msA0) (k := 0) (by decide) (by decide) (by decide) rfl
    (fun ms os ts hl hr hp _ hva _ hrel _ => by
      have hts : ms.threads mainTid = some ts := by simp [GhostMtState.threads, hl]
      have hrb : machineRegsOfThread ts = rb0 := by
        have h1 := ((mtMachineRelProp_threadSingle_iff hts _).mp hrel).2.1
        rw [projectTid_op, projectTid_atTid, projectTid_atTid, machineRelProp_iff_linux] at h1
        rw [machineRegsOfThread_eq_toThreadSingle]; exact h1.1
      have hmem := (hev1 (ms.toThreadSingle ts) hr hp (by rwa [← machineRegsOfThread_eq_toThreadSingle])).2.2.2.1
      obtain ⟨a, b, c, d, e, f, g, h⟩ := pure_eval_side hev1 hts hr hp hva hrel; exact ⟨a, b, hmem, c, d, e, f, g, h _⟩)
    (fun ms os ts _ hr hp _ _ _ _ _ => by dsimp only [stepSpec]; rw [mkPcStepSpec_running hr rfl (eval_movz ts.pc 0#5 20#16 _ (Or.inl rfl)), hp]; simp)
    (hhw_upd := ⟨fun _ => by dsimp only [atTid]; split <;> rfl, fun _ => by dsimp only [atTid]; split <;> rfl, rfl, rfl⟩))
  have hcat : implCodeWords.flatMap AsmCore.leBytes32 = leBytes32 movzX0_20Word ++ (leBytes32 addX0_22Word ++ (leBytes32 movzX8_94Word ++ leBytes32 svc0WordU)) := rfl
  unfold initFragOf; rw [initMFrag_eq_op, hcat, atTid_op, atTid_op, atTid_op, atTid_op, ownMtFrag_op, ownMtFrag_op, ownMtFrag_op, ownMtFrag_op,
    fragCode_cons _ _ _ (by decide), fragCode_cons _ _ _ (by decide), fragCode_cons _ _ _ (by decide),
    show (refCodeBase + 4#64) + 4#64 = refCodeBase + 8#64 by decide, show (refCodeBase + 8#64) + 4#64 = refCodeBase + 12#64 by decide]
  exact init_to_erased_wp ((sep_assoc.mp.trans (sep_mono .rfl (sep_assoc.mpr.trans (sep_mono (sep_assoc.mp.trans (sep_mono .rfl (sep_assoc.mp.trans .rfl))) .rfl)))).trans h1)
private theorem wpRef_spec_refines_impl {Ev Out : Type} (obs : ProcessObserver Ev Out) (hobs : ExternalOutcomeObserver obs) :
    WpRefGoal obs specCodeWords implCodeWords 0 := by
  intro sSpec sImpl hrunA hpcA htrA hicA hmovA hcodeA hfsEntEq
  obtain ⟨msA2, msA3, msA4, hst02, hst23, hst34, htr2, htr3, htr4, hterm4⟩ := implRun_steps sImpl hrunA hpcA htrA hicA hmovA hcodeA
  let msA0 := MtState.ofSingle sImpl; let stepSpec := mkPcStepSpec (fun pc' _ => if pc' == refCodeBase + 4#64 then (msA2, 0) else (msA3, 0)) msA4
  refine ⟨stepSpec, ?_⟩
  let rb0 := MachineRegs.ofState sSpec; let rb1 := { rb0 with x0 := 42#64 }; have htr0 : msA0.toLinuxOsState.trace = [] := htrA
  have h2 := wpRef_exit42_tail obs hobs (stepSpec := stepSpec) (pc := refCodeBase + 4#64) (rb := rb1) (by decide) (by decide) rfl rfl hfsEntEq hst23 hst34
    (by rw [htr3, htr2]) (by rw [htr4, htr3]) hterm4
    (fun ms os ts hr hp => by dsimp only [stepSpec]; rw [mkPcStepSpec_running hr rfl (eval_movz ts.pc 8#5 94#16 _ (Or.inr rfl)), hp]; simp [refCodeBase]) (fun _ _ _ _ hex => mkPcStepSpec_exit hex)
  have h1 := step_reg_lockstep (obs := obs) (stepSpec := stepSpec) (pc := refCodeBase) (pc' := refCodeBase + 4#64) (word := movzX0_42Word)
    (inst := .moveWide .W64 .MOVZ (.gpr 0#5) 42#16 0) (rb := rb0) (rb' := rb1) (msA := msA0) (msA' := msA2) (k := 0) (k' := 0)
    (by decide) (by decide) (by decide) rfl hst02 (by rw [htr2, htr0]) (by simpa [rb1] using eval_movz refCodeBase 0#5 42#16 rb0 (Or.inl rfl))
    (fun ms os ts hr hp => by dsimp only [stepSpec]; rw [mkPcStepSpec_running hr rfl (eval_movz ts.pc 0#5 42#16 _ (Or.inl rfl)), hp]; simp)
    (sep_assoc.mp.trans (by simpa [show (refCodeBase + 4#64) + 4#64 = refCodeBase + 8#64 by decide] using h2))
  have hcat : specCodeWords.flatMap AsmCore.leBytes32 = leBytes32 movzX0_42Word ++ (leBytes32 movzX8_94Word ++ leBytes32 svc0WordU) := rfl
  unfold initFragOf; rw [initMFrag_eq_op, hcat, atTid_op, atTid_op, atTid_op, atTid_op, ownMtFrag_op, ownMtFrag_op, ownMtFrag_op, ownMtFrag_op,
    fragCode_cons _ _ _ (by decide), fragCode_cons _ _ _ (by decide), show (refCodeBase + 4#64) + 4#64 = refCodeBase + 8#64 by decide]
  exact init_to_erased_wp ((sep_assoc.mp.trans (sep_mono .rfl (sep_assoc.mpr.trans (sep_mono (sep_assoc.mp.trans .rfl) .rfl)))).trans h1)

/-! ### State-Level & ELF64 Helpers -/

private theorem codeOnlyMem_codeBytesAt (words : List (BitVec 32)) (hlen : (words.flatMap AsmCore.leBytes32).length ≤ 16) :
    codeBytesAt (codeOnlyMem refCodeBase words) refCodeBase (words.flatMap AsmCore.leBytes32) := by
  intro i hi; have hsub : (refCodeBase + BitVec.ofNat 64 i - refCodeBase).toNat = i := by change (0x400080#64 + BitVec.ofNat 64 i - 0x400080#64).toNat = i; bv_omega
  simp only [codeOnlyMem, Mem.ofFn, Mem.perm, Mem.isLazyFree, Mem.read8, VmMeta.defaultMeta, hsub, hi, ↓reduceIte, ↓reduceDIte]; exact ⟨rfl, rfl, trivial⟩
private theorem codeOnlyMem_userVaMapped (words : List (BitVec 32)) (hlen : (words.flatMap AsmCore.leBytes32).length ≤ 16) : UserVaMapped (codeOnlyMem refCodeBase words) := by
  intro a hne; by_cases h : (a - refCodeBase).toNat < (words.flatMap AsmCore.leBytes32).length
  · change (a - 0x400080#64).toNat < _ at h; have : USER_VA_LIMIT = 0x1000000000000 := rfl; bv_omega
  · simp only [codeOnlyMem, Mem.ofFn, Mem.perm, h, ↓reduceIte, Option.map_none, Option.mapped] at hne; cases hne
private def expectedSeg (words : List (BitVec 32)) : Snapshot.Region := { start := 0x400000#64, bytes := mkSingleRxElf words ++ List.replicate (0x1000 - 0x90) 0#8, perm := Perm.rx, nonAnonLen := 0x1000 }
private def expectedImg (words : List (BitVec 32)) : ElfImage := { entry := 0x400080#64, phdrVaddr := 0x400040#64, phent := 56, phnum := 1, segments := [expectedSeg words], brkStart := 0x401000#64, symbols := [] }
private def stackHeaderImg : ElfImage := { entry := 0x400080#64, phdrVaddr := 0x400040#64, phent := 56, phnum := 1, segments := [], brkStart := 0x401000#64, symbols := [] }
private theorem rxElf144Hdr_len : rxElf144Hdr.length = 0x80 := by simp [rxElf144Hdr, elfU16, elfU32, elfU64]
private theorem mkSingleRxElf_len {words : List (BitVec 32)} (hlen : (words.flatMap AsmCore.leBytes32).length ≤ 16) : (mkSingleRxElf words).length = 0x90 := by
  simp only [mkSingleRxElf, List.length_append, List.length_replicate, rxElf144Hdr_len]; omega
private theorem expectedImg_wellFormed {words : List (BitVec 32)} (hlen : (words.flatMap AsmCore.leBytes32).length ≤ 16) : (expectedImg words).WellFormed = true := by
  have hsegLen : (expectedSeg words).bytes.length = 0x1000 := by simp only [expectedSeg, List.length_append, List.length_replicate, mkSingleRxElf_len hlen]
  simp only [ElfImage.WellFormed, ElfImage.WellFormedFor, expectedImg, regionsDisjointAndAlignedFor, regionAlignedValidFor, entryInExecRegionFor,
    arm64ElfCfg, hsegLen, Obj.pageSize, List.isEmpty_cons, show (expectedSeg words).start = 0x400000#64 from rfl,
    show (expectedSeg words).perm = Perm.rx from rfl, List.all_cons, List.all_nil, List.any_cons, List.any_nil]; decide

private theorem parse_mkSingleRxElf {words : List (BitVec 32)} (hlen : (words.flatMap AsmCore.leBytes32).length ≤ 16) :
    ElfImage.parse (mkSingleRxElf words) = .ok (expectedImg words) := by
  have hwf := expectedImg_wellFormed hlen; have hlenE := mkSingleRxElf_len hlen
  have hhdr : listGetByte (mkSingleRxElf words) 0 = 0x7f ∧ listGetByte (mkSingleRxElf words) 1 = 0x45 ∧ listGetByte (mkSingleRxElf words) 2 = 0x4c ∧
      listGetByte (mkSingleRxElf words) 3 = 0x46 ∧ listGetByte (mkSingleRxElf words) 4 = 2 ∧ listGetByte (mkSingleRxElf words) 5 = 1 ∧
      listGetByte (mkSingleRxElf words) 6 = 1 ∧ listReadU16LE (mkSingleRxElf words) 16 = 2 ∧ listReadU16LE (mkSingleRxElf words) 18 = 183 ∧
      listReadU32LE (mkSingleRxElf words) 20 = 1 ∧ listReadU64LE (mkSingleRxElf words) 24 = 0x400080 ∧ listReadU64LE (mkSingleRxElf words) 32 = 64 ∧
      listReadU64LE (mkSingleRxElf words) 40 = 0 ∧ listReadU16LE (mkSingleRxElf words) 54 = 56 ∧ listReadU16LE (mkSingleRxElf words) 56 = 1 ∧
      listReadU16LE (mkSingleRxElf words) 58 = 64 ∧ listReadU16LE (mkSingleRxElf words) 60 = 0 ∧ listReadU32LE ((mkSingleRxElf words).drop 64) 0 = 1 ∧
      listReadU32LE ((mkSingleRxElf words).drop 64) 4 = 5 ∧ listReadU64LE ((mkSingleRxElf words).drop 64) 8 = 0 ∧ listReadU64LE ((mkSingleRxElf words).drop 64) 16 = 0x400000 ∧
      listReadU64LE ((mkSingleRxElf words).drop 64) 32 = 0x90 ∧ listReadU64LE ((mkSingleRxElf words).drop 64) 40 = 0x90 ∧ listReadU64LE ((mkSingleRxElf words).drop 64) 48 = 0x1000 := by
    simp [mkSingleRxElf, rxElf144Hdr, elfU16, elfU32, elfU64, listGetByte, listReadU16LE, listReadU32LE, listReadU64LE]
  unfold ElfImage.parse ElfImage.parseFor
  simp [-List.reduceReplicate, hlenE, arm64ElfCfg, hhdr, parseProgramHeadersFor, parseProgramHeaderFor, AsmCore.Process.pageAlignDown, AsmCore.Process.pageAlignUp,
    Obj.pageSize, List.take_of_length_le (show (mkSingleRxElf words).length ≤ 0x90 by omega), insertRegionSorted, parseSymtab, Bind.bind, Except.bind, Pure.pure, Except.pure]
  have heq : ElfImage.mk 0x400080#64 0x400040#64 56 1 [Snapshot.Region.mk 0x400000#64 (Perm.mk true false true) (mkSingleRxElf words ++ List.replicate (0x1000 - 0x90) 0#8) 0x1000] 0x401000#64 [] = expectedImg words := rfl
  rw [heq]; dsimp only [ElfImage.WellFormed, arm64ElfCfg] at hwf; rw [hwf]; simp
private theorem loadState_expectedImg_of_stdin {words : List (BitVec 32)} (hlen : (words.flatMap AsmCore.leBytes32).length ≤ 16) (bs : List (BitVec 8)) (cpu : CpuProfile) :
    ∃ s0, (expectedImg words).loadState { ({} : ProcessInputs) with stdin := bs } cpu = .ok s0 ∧ s0.status = .Running ∧ s0.pc = refCodeBase ∧
      s0.os.trace = [] ∧ s0.os.fs = initFsState { ({} : ProcessInputs) with stdin := bs } ∧ (∀ a, s0.icache a = .synced) ∧ s0.sve.pendingMovprfx = none ∧
      codeBytesAt s0.mem refCodeBase (words.flatMap AsmCore.leBytes32) := by
  have hwf := expectedImg_wellFormed hlen
  obtain ⟨sp, stackReg, hstk⟩ : ∃ sp stackReg, buildInitialStack (expectedImg words) { ({} : ProcessInputs) with stdin := bs } = .ok (sp, stackReg) := by
    rw [show buildInitialStack (expectedImg words) { ({} : ProcessInputs) with stdin := bs } = buildInitialStack stackHeaderImg {} by simp [buildInitialStack, buildInitialStackFor, expectedImg, stackHeaderImg]]
    have hok : (buildInitialStack stackHeaderImg {}).isOk = true := by decide +kernel
    cases h : buildInitialStack stackHeaderImg {} with | error _ => rw [h] at hok; cases hok | ok p => exact ⟨p.1, p.2, rfl⟩
  unfold ElfImage.loadState; rw [hwf, hstk]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.isSome_none, Bind.bind, Except.bind, Pure.pure, Except.pure, expectedImg, List.cons_append, List.nil_append]
  refine ⟨_, rfl, rfl, rfl, rfl, rfl, (fun _ => rfl), rfl, fun i hi => ?_⟩; let a := refCodeBase + BitVec.ofNat 64 i
  have hsegLen : (expectedSeg words).bytes.length = 0x1000 := by simp only [expectedSeg, List.length_append, List.length_replicate, mkSingleRxElf_len hlen]
  have hbyteEq : (expectedSeg words).bytes[0x80 + i]'(by omega) = (words.flatMap AsmCore.leBytes32)[i]'hi := by
    simp only [expectedSeg]; rw [List.getElem_append_left (by rw [mkSingleRxElf_len hlen]; omega)]
    simp only [mkSingleRxElf]; rw [List.getElem_append_left (by rw [List.length_append, rxElf144Hdr_len]; omega),
      List.getElem_append_right (by rw [rxElf144Hdr_len]; omega)]; simp only [rxElf144Hdr_len, Nat.add_sub_cancel_left]
  have hcell : Snapshot.loadCellAt [expectedSeg words, stackReg] a = some (some (Perm.rx, ({ anon := false } : LinuxVmMeta)), (words.flatMap AsmCore.leBytes32)[i]'hi) := by
    simp only [Snapshot.loadCellAt, List.findSome?_cons, show (expectedSeg words).start = 0x400000#64 from rfl, show (expectedSeg words).perm = Perm.rx from rfl,
      show (expectedSeg words).nonAnonLen = 0x1000 from rfl, show (a - 0x400000#64).toNat = 0x80 + i by change (0x400080#64 + BitVec.ofNat 64 i - 0x400000#64).toNat = 0x80 + i; bv_omega,
      hsegLen, show 0x80 + i < 0x1000 by omega, ↓reduceDIte, ↓reduceIte]
    exact congrArg (fun b => some (some (Perm.rx, ({ anon := false } : LinuxVmMeta)), b)) hbyteEq
  simp [Mem.mapZero, Mem.perm, Mem.isLazyFree, Mem.read8, a, hcell]
private theorem initFragOf_hwMon (s0 : Arm64.State) (base : BitVec 64) (words : List (BitVec 32)) :
    MtHwMonRel .conc (GhostMtState.ofSingle s0) (initFragOf s0 base words) :=
  ⟨⟨(mtExclMonAddrUnknownOnly_atTid_iff mainTid _).mpr trivial,
    fun _ _ _ => by dsimp only [initFragOf, atTid, toThreadCpu]; split <;> trivial,
    fun _ => by dsimp only [initFragOf, atTid, toThreadCpu]; split <;> trivial,
    fun _ ⟨_, hc⟩ => by dsimp only [initFragOf, atTid, toThreadCpu] at hc; split at hc <;> cases hc⟩,
    ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩⟩
private theorem elfRefines_of_wpRef {Ev Out : Type} (obs : ProcessObserver Ev Out) {wordsB wordsA : List (BitVec 32)} {k0 : Nat}
    (hlenB : (wordsB.flatMap AsmCore.leBytes32).length ≤ 16) (hlenA : (wordsA.flatMap AsmCore.leBytes32).length ≤ 16) (hwpGen : WpRefGoal obs wordsB wordsA k0) :
    Arm64.Process.ElfRefines (mkSingleRxElf wordsB) (mkSingleRxElf wordsA) elfRefinesPre obs Program.pureMem := by
  refine AtomSep.MtIris.elfRefines_adequacy_pureMem (Extra := EmptyExtra) (parse_mkSingleRxElf hlenB) (parse_mkSingleRxElf hlenA) fun cpu _hcpu inputs ⟨bs, hbs⟩ _haux => ?_
  subst hbs; obtain ⟨s0B, hloadB, _, _, htrB, hfsB, hicB, _, hcodeB⟩ := loadState_expectedImg_of_stdin hlenB bs cpu
  obtain ⟨s0A, hloadA, hrunA, hpcA, htrA, hfsA, hicA, hmovA, hcodeA⟩ := loadState_expectedImg_of_stdin hlenA bs cpu
  obtain ⟨stepSpec, hwp⟩ := hwpGen s0B s0A hrunA hpcA htrA hicA hmovA hcodeA (by rw [hfsB, hfsA])
  refine ⟨by dsimp; decide, rfl, s0B, s0A, initFragOf s0B refCodeBase wordsB, k0, 0, stepSpec, hloadB, hloadA, ?_,
    (mtTpidrDiscardOnly_atTid_iff mainTid _).mpr trivial, mtDitRel_atTid _ mainTid _,
    (mtExclMonUnknownOnly_atTid_iff mainTid _).mpr trivial, initFragOf_hwMon s0B refCodeBase wordsB, hwp⟩
  have hfsProps : s0B.os.fs.fds 1#64 = some refOutFdEntry ∧ s0B.os.fs.fds 2#64 = some refOutFdEntry ∧
      s0B.os.fs.isStdioClosed 1#64 = false ∧ s0B.os.fs.isStdioClosed 2#64 = false ∧
      s0B.os.fs.cwd = rootInodeId ∧ s0B.os.fs.umask = 0o022#16 := by
    rw [hfsB]; exact ⟨rfl, rfl,
      by dsimp only [initFsState, FsState.isStdioClosed, ProcFsState.isStdioClosed, ProcFsState.initStdio]; decide,
      by dsimp only [initFsState, FsState.isStdioClosed, ProcFsState.isStdioClosed, ProcFsState.initStdio]; decide,
      rfl, rfl⟩
  exact initFragOf_rel hfsProps.1 hfsProps.2.1 hfsProps.2.2.1 hfsProps.2.2.2.1 hfsProps.2.2.2.2.1 hfsProps.2.2.2.2.2 htrB hicB (hfsB ▸ fsOfdInv_initFsState _) hcodeB (by omega)
private theorem processRefines_of_wpRef {Ev Out : Type} (obs : ProcessObserver Ev Out) {wordsB wordsA : List (BitVec 32)} {k0 : Nat}
    (hlenB : (wordsB.flatMap AsmCore.leBytes32).length ≤ 16) (hlenA : (wordsA.flatMap AsmCore.leBytes32).length ≤ 16) (hwpGen : WpRefGoal obs wordsB wordsA k0) :
    Arm64.Process.ProcessRefines Program.pureMem obs (MtState.ofSingle (mkRefInitState wordsB)) (MtState.ofSingle (mkRefInitState wordsA)) := by
  obtain ⟨stepSpec, hwp⟩ := hwpGen (mkRefInitState wordsB) (mkRefInitState wordsA) rfl rfl rfl (fun _ => rfl) rfl (codeOnlyMem_codeBytesAt wordsA hlenA) rfl
  exact AtomSep.MtIris.refines_adequacy_pureMem (Extra := EmptyExtra) (stepSpec := stepSpec) (f0 := initFragOf (mkRefInitState wordsB) refCodeBase wordsB)
    (k0 := k0) (rem := 0) rfl (codeOnlyMem_userVaMapped wordsB hlenB) ⟨by simp [mkRefInitState], by simp [mkRefInitState], rfl⟩
    (initFragOf_rel rfl rfl (by dsimp only [mkRefInitState]; decide) (by dsimp only [mkRefInitState]; decide) rfl rfl rfl (fun _ => rfl) (fsOfdInv_initFsState {}) (codeOnlyMem_codeBytesAt wordsB hlenB) (by omega))
    ((mtTpidrDiscardOnly_atTid_iff mainTid _).mpr trivial) (mtDitRel_atTid _ mainTid _) rfl hwp
    ((mtExclMonUnknownOnly_atTid_iff mainTid _).mpr trivial) (hhw := initFragOf_hwMon _ _ _)

end Proofs

/-! ## 3. Public End-to-End Theorems (Zero Iris in Public Signatures) -/

public theorem stdProcessObserver_external : ExternalOutcomeObserver stdProcessObserver :=
  fun _ _ h1 h2 h3 h4 h5 => by simp [stdProcessObserver, h1, h2, h3, h4, h5]
/-- Example 1: Mutual 5-case refinement (`impl ⊑ spec ∧ spec ⊑ impl`) between 4-insn and 3-insn programs. -/
public theorem processRefines_stutter_example {Ev Out : Type} (obs : ProcessObserver Ev Out) (hobs : ExternalOutcomeObserver obs) :
    Arm64.Process.ProcessRefines Program.pureMem obs (MtState.ofSingle implInitState) (MtState.ofSingle specInitState) ∧
    Arm64.Process.ProcessRefines Program.pureMem obs (MtState.ofSingle specInitState) (MtState.ofSingle implInitState) :=
  ⟨processRefines_of_wpRef obs (k0 := 1) (by decide) (by decide) (wpRef_impl_refines_spec obs hobs),
   processRefines_of_wpRef obs (k0 := 0) (by decide) (by decide) (wpRef_spec_refines_impl obs hobs)⟩
/-- Example 2: Whole-binary 5-case `ElfRefines` between `elfImpl` and `elfSpec` across all `stdin` inputs. -/
public theorem elfRefines_two_programs_example {Ev Out : Type} (obs : ProcessObserver Ev Out) (hobs : ExternalOutcomeObserver obs) :
    Arm64.Process.ElfRefines elfImpl elfSpec elfRefinesPre obs Program.pureMem :=
  elfRefines_of_wpRef obs (k0 := 1) (by decide) (by decide) (wpRef_impl_refines_spec obs hobs)
/-- Mutual whole-binary behavioral equivalence (`elfImpl ⊑ elfSpec ∧ elfSpec ⊑ elfImpl`) for `stdProcessObserver`. -/
public theorem elfRefines_two_programs_equiv :
    Arm64.Process.ElfRefines elfImpl elfSpec elfRefinesPre stdProcessObserver Program.pureMem ∧
    Arm64.Process.ElfRefines elfSpec elfImpl elfRefinesPre stdProcessObserver Program.pureMem :=
  ⟨elfRefines_two_programs_example stdProcessObserver stdProcessObserver_external,
   elfRefines_of_wpRef stdProcessObserver (k0 := 0) (by decide) (by decide) (wpRef_spec_refines_impl stdProcessObserver stdProcessObserver_external)⟩

end ProofLib.Arm64.Testing.Concurrency.UnifiedRefinement
