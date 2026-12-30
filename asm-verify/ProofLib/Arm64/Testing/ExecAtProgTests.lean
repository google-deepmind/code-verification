/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic
public import ProofLib.Arm64.Process.ElfInit

/-!
# Generic `Arm64.Program` (`ExecAtProg`, `ReachesProg`, `AbiCallOkProg`) Regression Tests

- **Layer / Role**: Regression test suite (`ProofLib:Testing`, imports only `ProofLib.Logic` and
  `ProofLib.Process.ElfInit` — zero `Iris` imports).
- **Purpose**: Exercises:
  1. Negative sealing checks (`#guard_msgs`) confirming `SepProp`, `ExecAtProg`, and `ReachesProg`
     remain sealed against external unfolding.
  2. A synthetic `mprotect(RW → RX)` custom `Program` (`dynloadTestProg`) extending
     `Program.pureMem` only on states where `Program.pureMem` traps with `.Exception`.
  3. `ReachesProg.{refl, bind, frame, conseq, mono_exit}`, `AbiCallOkProg.{of_abiCallOk, frame,
     mono_exit, step_bl}`, `reaches_lift_prog`, and `execAt_lift_prog`.
  4. `reachesProg_of_stepReaches_bupd` (with ghost `|==>` update), `ReachesProg.step_mprotect_rw_to_rx`,
     `execAtProg_step_mprotect_rw_to_rx`, `ReachesProg.of_pure_stepReaches`, and
     `execAtProg_of_pure_stepReaches` (including dynamic codegen → `mprotect(RW → RX)` →
     executing the newly-frozen `codeAt` buffer → clean `SYS_exit`).
  5. `execAtProg_pureMem_to_execAt`, `ReachesProg.to_reaches_pureMem`, and
     `Reaches.of_pure_stepReaches` lifting a multi-step `MonStepReachesTrace Program.pureMem` SVE trace
     (`PTRUE p0.b, VL16`; `CNTP x0, p0, p0.b`; `RET`, carrying `s.sve` across arbitrary `vlLen`)
     into `Reaches` and `AbiCallOk` under `singleThreadMode`.
  6. `stateBaseWorld_adequacy_prog`, `elf_loadState_adequacy_prog`,
     `elf_loadState_adequacy_prog_fsTree` (+ `loadState_world_init_fsTree` +
     `step_sys_openat_rdonly` + `ExecAt.step_sys_exit_tree`), and
     `elfRunsTo_of_loadState_reaches_prog{,_fsTree}` producing trusted `ProcessRunsTo` / `ElfRunsTo`.
-/

set_option autoImplicit false

public section

namespace AtomSep.Testing.ExecAtProg

open Arm64 Arm64.Process AsmCore

/-! ## 1. Negative Sealing Checks (`#guard_msgs`) -/

/--
error: Tactic `unfold` failed to unfold `ExecAtProg` in
  ExecAtProg prog hstep onExit pc = ExecAtProg prog hstep onExit pc
-/
#guard_msgs in
example (prog : Program) (hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s')
    (onExit : ProcessOutcome → Prop) (pc : BitVec 64) :
    ExecAtProg prog hstep onExit pc = ExecAtProg prog hstep onExit pc := by
  unfold ExecAtProg

/--
error: Tactic `unfold` failed to unfold `ReachesProg` in
  ReachesProg prog hstep onExit pc P post
-/
#guard_msgs in
example (prog : Program) (hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s')
    (onExit : ProcessOutcome → Prop) (pc : BitVec 64)
    (P : SepProp) (post : BitVec 64 → SepProp)
    (h : ReachesProg prog hstep onExit pc P post) :
    ReachesProg prog hstep onExit pc P post := by
  unfold ReachesProg
  exact h

/--
error: Unknown constant `AtomSep.SepProp.mk`
-/
#guard_msgs in
#check SepProp.mk

/-! ## 2. Synthetic Custom `Program` Supporting `mprotect(RW → RX)` -/

/-- Mark every byte in `[base, base + len)` as `Perm.rx` while preserving bytes, `isLazyFree`,
    `isAnon`, and all addresses outside `[base, base + len)`. -/
def markRangeRx (m : Memory) (base : BitVec 64) (len : Nat) : Memory where
  cells a :=
    if (a - base).toNat < len then
      match m.cells a with
      | some (some (_, v), b) => some (some (Perm.rx, v), b)
      | other => other
    else
      m.cells a

/-- Predicate for a custom `SYS_mprotect(base, len, PROT_READ | PROT_EXEC)` call on a state where
    `Syscall.standard` traps with `.Exception` and `[addr, addr + size)` is mapped `Perm.rw`. -/
def isMprotectRwToRx (s : State) : Prop :=
  (∀ s1, Syscall.standard s s1 → ∃ msg, s1.status = .Exception msg) ∧
  let addr := s.readReg64 .x0
  let len := (s.readReg64 .x1).toNat
  let size := AsmCore.pageAlignUp len
  s.readReg64 .x8 = SYS_MPROTECT ∧
  s.readReg64 .x2 = MMAP_PROT_RX ∧
  addr.toNat % PAGE_SIZE = 0 ∧
  0 < len ∧
  addr.toNat + size ≤ USER_VA_LIMIT ∧
  (∀ i, i < size →
    let a := addr + BitVec.ofNat 64 i
    s.mem.perm a = some Perm.rw ∧ s.mem.isLazyFree a = false)

/-- Next state produced by `mprotect(RW → RX)`: updates `[addr, addr + size)` to `Perm.rx`, sets
    `x0 := 0`, and advances `pc` by `4`. -/
def execMprotectRwToRxState (s : State) : State :=
  let addr := s.readReg64 .x0
  let size := AsmCore.pageAlignUp (s.readReg64 .x1).toNat
  let s1 := s.setMem (markRangeRx s.mem addr size)
  let s2 := s1.writeReg64 .x0 0#64
  { s2 with pc := s.pc + 4#64 }

/-- Custom `SyscallRel` that handles `mprotect(RW → RX)` on trapped RW ranges and otherwise
    delegates to `Syscall.standard`. -/
def dynloadTestSvc : Syscall.SyscallRel := fun s s' =>
  (isMprotectRwToRx s ∧ s' = execMprotectRwToRxState s) ∨
  (¬ isMprotectRwToRx s ∧ Syscall.standard s s')

/-- Custom `Arm64.Program` extending `Program.pureMem` with `mprotect(RW → RX)`. -/
def dynloadTestProg : Program := Program.pureWithSvc dynloadTestSvc

/-- `dynloadTestProg` can step from every `.Running` state. -/
theorem dynloadTestProg_total :
    ∀ s : State, s.status = .Running → ∃ s', Step dynloadTestProg s s' := by
  intro s hrun
  cases hfetch : dynloadTestProg.fetchState s with
  | none => exact ⟨_, Step.halt_unmapped hrun hfetch⟩
  | some inst =>
    by_cases hsvc : inst = .system false 0#16
    · subst hsvc
      cases hmp : s.sve.pendingMovprfx with
      | some _ =>
        exact ⟨_, Step.exec_svc_movprfx hrun hfetch (by simp [hmp])⟩
      | none =>
        by_cases hm : isMprotectRwToRx s
        · refine ⟨{ wrapSvcState s (execMprotectRwToRxState s) with sve := s.sve },
            Step.exec_svc hrun hfetch hmp
              ⟨execMprotectRwToRxState s, s.sve, Or.inl ⟨hm, rfl⟩, rfl, hmp, rfl⟩⟩
        · obtain ⟨sRaw, hstd⟩ := syscall_standard_exists s
          exact ⟨{ wrapSvcState s sRaw with sve := s.sve },
            Step.exec_svc hrun hfetch hmp
              ⟨sRaw, s.sve, Or.inr ⟨hm, hstd⟩, rfl, hmp, rfl⟩⟩
    · have hpm : Program.pureMem.fetchState s = some inst := hfetch
      obtain ⟨s', hstep⟩ := step_pureMem_total hrun
      cases hstep with
      | exec _ hf _ hrel =>
        rw [hpm] at hf; cases hf
        exact ⟨s', Step.exec hrun hfetch hsvc hrel⟩
      | exec_svc _ hf _ _ => rw [hpm] at hf; cases hf; exact absurd rfl hsvc
      | exec_svc_movprfx _ hf _ => rw [hpm] at hf; cases hf; exact absurd rfl hsvc
      | halt_unmapped _ hf => rw [hpm] at hf; cases hf

/-- `Step dynloadTestProg` agrees with `Step Program.pureMem` on all states whose
    `Program.pureMem`-successors are non-`.Exception`. -/
theorem dynloadTestProg_agree_nonExc :
    ∀ s : State,
      (∀ s1, Step Program.pureMem s s1 → ∀ msg, s1.status ≠ .Exception msg) →
      ∀ s', Step dynloadTestProg s s' → Step Program.pureMem s s' := by
  intro s hnoexc s' hs'
  cases hs' with
  | exec hrun hfetch hnot hrel => exact Step.exec hrun hfetch hnot hrel
  | halt_unmapped hrun hfetch => exact Step.halt_unmapped hrun hfetch
  | exec_svc_movprfx hrun hfetch hmp => exact Step.exec_svc_movprfx hrun hfetch hmp
  | exec_svc hrun hfetch hnoMp hsvc =>
    rcases hsvc with ⟨sRaw, sve, hrel, heq1, heq2, heq3⟩
    rcases hrel with ⟨hm, _⟩ | ⟨_, hstd⟩
    · obtain ⟨sStd, hstd⟩ := syscall_standard_exists s
      obtain ⟨msg, hmsg⟩ := hm.1 sStd hstd
      have hstep_std : Step Program.pureMem s { wrapSvcState s sStd with sve := s.sve } :=
        Step.exec_svc hrun hfetch hnoMp ⟨sStd, s.sve, hstd, rfl, hnoMp, rfl⟩
      have hne := hnoexc _ hstep_std msg
      exact False.elim (hne (by simpa [wrapSvcState] using hmsg))
    · exact Step.exec_svc hrun hfetch hnoMp ⟨sRaw, sve, hstd, heq1, heq2, heq3⟩

/-! ## 3. Core Combinators & `Reaches`/`AbiCallOk` Lifting Tests -/

/-- `ReachesProg.{refl, bind, frame, conseq, mono_exit}` compose cleanly over any `prog`. -/
theorem reachesProg_combinators_test (prog : Program)
    (hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s')
    (pc : BitVec 64) (P R : SepProp) [SepNoStop P] [SepNoStop R] :
    ReachesProg prog hstep (fun _ => True) pc (P ∗ R) (fun pc' => ⌜pc' = pc⌝ ∗ P ∗ R) := by
  have h1 : ReachesProg prog hstep (fun _ => False) pc P (fun pc' => ⌜pc' = pc⌝ ∗ P) :=
    ReachesProg.refl (fun _ => False) pc P
  have h2 := ReachesProg.frame R h1
  have h3 : ReachesProg prog hstep (fun _ => False) pc (P ∗ R) (fun pc' => ⌜pc' = pc⌝ ∗ P ∗ R) :=
    ReachesProg.bind h2 fun pc1 =>
      ReachesProg.conseq (P' := (⌜pc1 = pc⌝ ∗ P) ∗ R)
        (post' := fun pc' => ⌜pc' = pc1⌝ ∗ ((⌜pc1 = pc⌝ ∗ P) ∗ R))
        (post := fun pc' => ⌜pc' = pc⌝ ∗ P ∗ R)
        Entails.rfl
        (fun pc' => by
          refine pure_sepConj_elim_left fun hpc' => ?_
          rw [sepConj_assoc]
          refine pure_sepConj_elim_left fun hpc1 => ?_
          subst hpc'; subst hpc1
          exact pure_sepConj_intro_left rfl Entails.rfl)
        (ReachesProg.refl (fun _ => False) pc1 ((⌜pc1 = pc⌝ ∗ P) ∗ R))
  exact ReachesProg.mono_exit (fun _ hf => False.elim hf) h3

/-- `ADD x0, x0, #1` (`0x91000400`) + `RET` (`0xd65f03c0`) proved in `Reaches` under
    `Program.pureMem`, lifted to `AbiCallOkProg` for `dynloadTestProg`. -/
@[expose] def add1Word : BitVec 32 := 0x91000400#32
@[expose] def retWord  : BitVec 32 := 0xd65f03c0#32

private theorem decode_add1Word :
    Arm64.decode add1Word = some (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 0#5) 1#12 false) := by
  decide

private theorem decode_retWord :
    Arm64.decode retWord = some (.ret (.gpr 30#5)) := by
  decide

@[expose] def add1Spec : AbiSpec where
  stackNeed := 0
  pre := fun _ => emp
  post := fun rb rb' => ⌜rb'.x0 = rb.x0 + 1#64 ∧ rb'.x8 = rb.x8⌝

instance (rb : MachineRegs) : SepNoStop (add1Spec.pre rb) := by
  dsimp only [add1Spec]; infer_instance

instance (rb rb' : MachineRegs) : SepNoStop (add1Spec.post rb rb') := by
  dsimp only [add1Spec]; infer_instance

private theorem add1_abiCallOk (entry : BitVec 64) (halign : entry.toNat % 4 = 0) :
    AbiCallOk (fun _ => False) entry
      (codeAt entry (leBytes32 add1Word) ∗ codeAt (entry + 4#64) (leBytes32 retWord))
      add1Spec .sysv := by
  refine AbiCallOk.of_exact_stack fun rb _ => ?_
  dsimp only [add1Spec]
  rw [stackBelow_zero, sepConj_emp, sepConj_emp]
  have hcode1 :
      (codeAt entry (leBytes32 add1Word) ∗ codeAt (entry + 4#64) (leBytes32 retWord)) ⊢
        codeAt entry (leBytes32 add1Word) := sepConj_elim_left _ _
  have hcode2 :
      (codeAt entry (leBytes32 add1Word) ∗ codeAt (entry + 4#64) (leBytes32 retWord)) ⊢
        codeAt (entry + 4#64) (leBytes32 retWord) := sepConj_elim_right _ _
  have hev1 : evalPureInstr? entry (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 0#5) 1#12 false) rb =
      some (entry + 4#64, { rb with x0 := rb.x0 + 1#64 }) := rfl
  have halign4 : (entry + 4#64).toNat % 4 = 0 := by
    have : entry.toNat % 4 = 0 := halign
    bv_omega
  have hev2 : evalPureInstr? (entry + 4#64) (.ret (.gpr 30#5)) { rb with x0 := rb.x0 + 1#64 } =
      some (rb.x30, { rb with x0 := rb.x0 + 1#64 }) := rfl
  have hstep1 := Reaches.step_pure_in_ctx (R := emp) hcode1 halign decode_add1Word hev1
    (Reaches.step_pure_in_ctx (R := emp) hcode2 halign4 decode_retWord hev2
      (Reaches.refl (fun _ => False) rb.x30 _))
  refine Reaches.conseq (Entails.of_eq (by simp only [sepConj_emp])) (fun pc' => ?_) hstep1
  refine pure_sepConj_elim_left fun hpc' => pure_sepConj_intro_left hpc' ?_
  have hdrop :
      ((codeAt entry (leBytes32 add1Word) ∗ codeAt (entry + 4#64) (leBytes32 retWord)) ∗
        regsOwn { rb with x0 := rb.x0 + 1#64 } ∗ emp) ⊢
      regsOwn { rb with x0 := rb.x0 + 1#64 } := by
    simp only [sepConj_emp]; exact sepConj_elim_right _ _
  refine Entails.trans hdrop ?_
  let rb' : MachineRegs := { rb with x0 := rb.x0 + 1#64 }
  refine Entails.trans
    (pure_sepConj_intro_left (φ := CalleeSavedPreservedFor .sysv rb rb')
      (by simp only [CalleeSavedPreservedFor]; constructor <;> rfl) ?_)
    (sepExists_intro (fun r => ⌜CalleeSavedPreservedFor .sysv rb r⌝ ∗ regsOwn r ∗ emp ∗
      ⌜r.x0 = rb.x0 + 1#64 ∧ r.x8 = rb.x8⌝) rb')
  have hpost :
      regsOwn rb' ⊢ (regsOwn rb' ∗ emp ∗ ⌜rb'.x0 = rb.x0 + 1#64 ∧ rb'.x8 = rb.x8⌝) := by
    simp only [emp_sepConj]
    exact Entails.trans (pure_sepConj_intro_left ⟨rfl, rfl⟩ Entails.rfl) (Entails.of_eq (sepConj_comm _ _))
  exact hpost

/-- Lifting an `AbiCallOk` (`Program.pureMem`) leaf to `AbiCallOkProg` for `dynloadTestProg`,
    framing an invariant, and weakening `onExit`. -/
theorem add1_abiCallOkProg_lift (entry : BitVec 64) (halign : entry.toNat % 4 = 0)
    (onExit : ProcessOutcome → Prop) (R : SepProp) :
    AbiCallOkProg dynloadTestProg dynloadTestProg_total onExit entry
      (codeAt entry (leBytes32 add1Word) ∗ codeAt (entry + 4#64) (leBytes32 retWord))
      (add1Spec.frame R) .sysv := by
  have h1 : AbiCallOkProg dynloadTestProg dynloadTestProg_total (fun _ => False) entry _ add1Spec .sysv :=
    AbiCallOkProg.of_abiCallOk dynloadTestProg dynloadTestProg_total dynloadTestProg_agree_nonExc
      (add1_abiCallOk entry halign)
  have h2 := AbiCallOkProg.mono_exit (onExit2 := onExit) (fun _ hf => False.elim hf) h1
  exact AbiCallOkProg.frame R h2

/-! ## 4. End-to-End `mprotect(RW → RX)` + Pure `StepReaches` + Ghost `bupd` + Adequacy Tests -/

/-- Test exercising `reachesProg_of_stepReaches_bupd` with a ghost-state `|==>` allocation,
    chaining a `StepReaches` transition with dynamic ghost-state updates. -/
theorem reachesProg_of_stepReaches_bupd_ghost_test (prog : Program)
    (hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s')
    (onExit : ProcessOutcome → Prop) (pc : BitVec 64) (rb : MachineRegs) :
    ReachesProg prog hstep onExit pc (regsOwn rb)
      (fun pc' => ⌜pc' = pc⌝ ∗ regsOwn rb ∗ ∃ₛ γ, ghostExclNat γ 42) := by
  have hmain := reachesProg_of_stepReaches_bupd (prog := prog) (hstep := hstep)
    (onExit := onExit) (pc := pc) (rb := rb)
    (codes := []) (ros := []) (rws := []) (freezeRws := [])
    (done := fun s' => s'.pc = pc ∧ MachineRegs.ofState s' = rb)
    (post := fun pc' => ⌜pc' = pc⌝ ∗ regsOwn rb ∗ ∃ₛ γ, ghostExclNat γ 42)
    (fun _ s hrun hpc hrb _ _ _ _ _ _ _ _ =>
      MonStepReachesTrace.here ⟨⟨hpc, hrb⟩, hrun, rfl, rfl, rfl, rfl, rfl,
        (fun _ h => by rcases h with ⟨_, hm, _⟩; exact nomatch hm),
        (fun _ h => by rcases h with ⟨_, hm, _⟩; exact nomatch hm),
        (fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩),
        fun _ => Nat.le_refl _⟩)
    (fun s' ⟨hpc', hrb'⟩ => by
      simp only [codeRangesSep_nil, roRangesSep_nil, rwRangesSep_nil, frozenCodeRangesSep_nil, List.map]
      rw [hpc', hrb']
      simp only [emp_sepConj, sepConj_emp]
      have halloc : regsOwn rb ⊢ |==> (regsOwn rb ∗ ∃ₛ γ, ghostExclNat γ 42) :=
        (Entails.of_eq (sepConj_emp (regsOwn rb)).symm).trans
          ((sepConj_mono_right (regsOwn rb) (ghostExclNat_alloc 42)).trans (bupd_frame_l _ _))
      exact halloc.trans (bupd_mono (pure_sepConj_intro_left trivial Entails.rfl)))
  refine ReachesProg.mono_pre ?_ hmain
  simp only [codeRangesSep_nil, roRangesSep_nil, rwRangesSep_nil, emp_sepConj, sepConj_emp]
  exact Entails.rfl

/-- End-to-end test chaining:
    1. Pure zero-syscall `StepReaches dynloadTestProg` (`execAtProg_of_pure_stepReaches`) writing
       `add1Word ++ retWord` into a writable buffer while framing a disjoint resource `Rframe`,
    2. `mprotect(RW → RX)` (`execAtProg_step_mprotect_rw_to_rx`) freezing `ptsTo jitBase .full jitBytes`
       into persistent `codeAt jitBase jitBytes ∗ ptsTo jitBase .discarded jitBytes`,
    3. Executing the freshly frozen `codeAt jitBase jitBytes` via `AbiCallOkProg.of_abiCallOk`,
    4. Clean `SYS_exit` (`ExecAt.step_sys_exit`) lifted via `execAt_lift_prog`. -/
theorem dynload_codegen_mprotect_exec_exit_test
    (codegenPc mprotPc jitBase exitPc : BitVec 64)
    (hjit_align : jitBase.toNat % 4 = 0)
    (hexit_align : exitPc.toNat % 4 = 0)
    (rb0 rbAfterCodegen rbAfterMprot : MachineRegs)
    (oldJitBuf : List (BitVec 8))
    (hold_len : oldJitBuf.length = 8)
    (hcg_x0 : rbAfterMprot.x0 = 41#64)
    (hcg_x30 : rbAfterMprot.x30 = exitPc)
    (hcg_x8 : rbAfterMprot.x8 = SYS_EXIT)
    (hcg_sp : rbAfterMprot.sp.toNat % 16 = 0)
    (outBytes errBytes : List (BitVec 8))
    (entries : FsPath → Option FsEntry)
    (hcodegen : ∀ (mon : Bool) (s : State),
      s.status = .Running →
      s.pc = codegenPc →
      MachineRegs.ofState s = rb0 →
      UserVaMappedMem s.mem →
      SigStateInvState s →
      s.sve.pendingMovprfx = none →
      memMatchesCodeRanges s.mem [] →
      icacheMatchesCodeRanges s.icache [] →
      memMatchesRoRanges s.mem [] →
      memMatchesRwRanges s.mem [(jitBase, oldJitBuf)] →
      MonStepReachesTrace dynloadTestProg (fun _ s' _ =>
        (s'.pc = mprotPc ∧ MachineRegs.ofState s' = rbAfterCodegen ∧
         s'.mem.readBytes jitBase 8 = leBytes32 add1Word ++ leBytes32 retWord) ∧
        s'.status = .Running ∧
        s'.tpidrEl0 = s.tpidrEl0 ∧
        s'.os = s.os ∧
        s'.exclFails = s.exclFails ∧
        s'.fpcr = s.fpcr ∧
        s'.sve.pendingMovprfx = s.sve.pendingMovprfx ∧
        (∀ a, inByteRanges [(jitBase, oldJitBuf)] a →
          s'.mem.perm a = some Perm.rw ∧ s'.mem.isLazyFree a = false ∧ s'.mem.isAnon a = s.mem.isAnon a) ∧
        (∀ a, ¬ inByteRanges [(jitBase, oldJitBuf)] a →
          s'.mem.perm a = s.mem.perm a ∧ s'.mem.isLazyFree a = s.mem.isLazyFree a ∧
          s'.mem.read8 a = s.mem.read8 a ∧ s'.mem.isAnon a = s.mem.isAnon a) ∧
        (∀ a, (s.icache a).rank ≤ (s'.icache a).rank)) mon s [])
    (hmprot : ∀ s s' : State,
      s.status = .Running →
      s.pc = mprotPc →
      MachineRegs.ofState s = rbAfterCodegen →
      UserVaMappedMem s.mem →
      SigStateInvState s →
      s.sve.pendingMovprfx = none →
      (∀ i (hi : i < 4),
        let a := mprotPc + BitVec.ofNat 64 i
        s.mem.perm a = some Perm.rx ∧ s.mem.isLazyFree a = false ∧
        s.mem.read8 a = (leBytes32 svc0InstrWord)[i]'(by simp [leBytes32]; omega)) →
      (∀ i (hi : i < (leBytes32 add1Word ++ leBytes32 retWord).length),
        let a := jitBase + BitVec.ofNat 64 i
        s.mem.perm a = some Perm.rw ∧ s.mem.isLazyFree a = false ∧
        s.mem.read8 a = (leBytes32 add1Word ++ leBytes32 retWord)[i]) →
      Step dynloadTestProg s s' →
      s'.status = .Running ∧
      s'.pc = jitBase ∧
      MachineRegs.ofState s' = rbAfterMprot ∧
      s'.tpidrEl0 = s.tpidrEl0 ∧
      s'.os = s.os ∧
      s'.exclFails = s.exclFails ∧
      s'.fpcr = s.fpcr ∧
      s'.sve.pendingMovprfx = s.sve.pendingMovprfx ∧
      (∀ a, (a - jitBase).toNat < (leBytes32 add1Word ++ leBytes32 retWord).length →
        s'.mem.perm a = some Perm.rx ∧ s'.mem.isLazyFree a = false ∧
        s'.mem.read8 a = s.mem.read8 a ∧ s'.mem.isAnon a = s.mem.isAnon a ∧
        5 ≤ (s'.icache a).rank) ∧
      (∀ a, ¬ (a - jitBase).toNat < (leBytes32 add1Word ++ leBytes32 retWord).length →
        s'.mem.perm a = s.mem.perm a ∧ s'.mem.isLazyFree a = s.mem.isLazyFree a ∧
        s'.mem.read8 a = s.mem.read8 a ∧ s'.mem.isAnon a = s.mem.isAnon a) ∧
      (∀ a, (s.icache a).rank ≤ (s'.icache a).rank))
    (Rframe : SepProp) :
    (singleThreadMode ∗
     codeAt mprotPc (leBytes32 svc0InstrWord) ∗
     codeAt exitPc (leBytes32 svc0InstrWord) ∗
     regsOwn rb0 ∗
     ptsTo jitBase .full oldJitBuf ∗
     stdoutStream outBytes ∗
     stderrStream errBytes ∗
     fsEntries .discarded entries ∗
     Rframe) ⊢
      ExecAtProg dynloadTestProg dynloadTestProg_total (fun out => out.exitCode = 42#64) codegenPc := by
  let jitBytes : List (BitVec 8) := leBytes32 add1Word ++ leBytes32 retWord
  let R1 := singleThreadMode ∗ codeAt mprotPc (leBytes32 svc0InstrWord) ∗ codeAt exitPc (leBytes32 svc0InstrWord) ∗
    stdoutStream outBytes ∗ stderrStream errBytes ∗ fsEntries .discarded entries ∗ Rframe
  -- Step 1: Pure `StepReaches` codegen writing `jitBytes` into `jitBase`
  have hpre1 :
      (singleThreadMode ∗ codeAt mprotPc (leBytes32 svc0InstrWord) ∗ codeAt exitPc (leBytes32 svc0InstrWord) ∗
       regsOwn rb0 ∗ ptsTo jitBase .full oldJitBuf ∗
       stdoutStream outBytes ∗ stderrStream errBytes ∗ fsEntries .discarded entries ∗ Rframe) =
      (codeRangesSep [] ∗ roRangesSep [] ∗ regsOwn rb0 ∗ rwRangesSep [(jitBase, oldJitBuf)] ∗ R1) := by
    dsimp only [R1]
    simp only [codeRangesSep_nil, roRangesSep_nil, rwRangesSep_cons, rwRangesSep_nil,
      emp_sepConj, sepConj_emp]
    ac_rfl
  rw [hpre1]
  refine execAtProg_of_pure_stepReaches (hstep := dynloadTestProg_total) hcodegen fun s1 ⟨hpc1, hrb1, hbytes1⟩ => ?_
  rw [hpc1, hrb1]
  simp only [codeRangesSep_nil, roRangesSep_nil, rwRangesSep_cons, rwRangesSep_nil, List.map]
  rw [hold_len, hbytes1]
  -- Step 2: `mprotect(RW → RX)` freezing `ptsTo jitBase .full jitBytes`
  let R2 := singleThreadMode ∗ codeAt exitPc (leBytes32 svc0InstrWord) ∗ stdoutStream outBytes ∗
    stderrStream errBytes ∗ fsEntries .discarded entries ∗ Rframe
  have hpre2 :
      (emp ∗ emp ∗ regsOwn rbAfterCodegen ∗ (ptsTo jitBase .full jitBytes ∗ emp) ∗ R1) =
      (codeAt mprotPc (leBytes32 svc0InstrWord) ∗ regsOwn rbAfterCodegen ∗
       ptsTo jitBase .full jitBytes ∗ R2) := by
    dsimp only [R1, R2, jitBytes]
    simp only [emp_sepConj, sepConj_emp]; ac_rfl
  rw [hpre2]
  refine execAtProg_step_mprotect_rw_to_rx (hstep := dynloadTestProg_total) hmprot ?_
  -- Step 3: Execute newly frozen `codeAt jitBase jitBytes` via `AbiCallOkProg.of_abiCallOk`
  have hsplit_code : codeAt jitBase jitBytes =
      (codeAt jitBase (leBytes32 add1Word) ∗ codeAt (jitBase + 4#64) (leBytes32 retWord)) := by
    dsimp only [jitBytes]
    rw [codeAt_append (by decide)]
    rfl
  rw [hsplit_code]
  have hadd1 := AbiCallOkProg.of_abiCallOk dynloadTestProg dynloadTestProg_total
    dynloadTestProg_agree_nonExc (add1_abiCallOk jitBase hjit_align)
  have hadd1_run := AbiCallOkProg.def_iff.mp
    (AbiCallOkProg.mono_exit (onExit2 := fun out => out.exitCode = 42#64)
      (fun _ hf => False.elim hf) hadd1)
    rbAfterMprot 0 hcg_sp (Nat.le_refl 0)
  dsimp only [add1Spec] at hadd1_run
  rw [stackBelow_zero, sepConj_emp, sepConj_emp] at hadd1_run
  let R3 := codeAt mprotPc (leBytes32 svc0InstrWord) ∗ ptsTo jitBase .discarded jitBytes ∗ R2
  have hpre3 :
      (codeAt mprotPc (leBytes32 svc0InstrWord) ∗ regsOwn rbAfterMprot ∗
       (codeAt jitBase (leBytes32 add1Word) ∗ codeAt (jitBase + 4#64) (leBytes32 retWord)) ∗
       ptsTo jitBase .discarded jitBytes ∗ R2) =
      (((codeAt jitBase (leBytes32 add1Word) ∗ codeAt (jitBase + 4#64) (leBytes32 retWord)) ∗
        regsOwn rbAfterMprot) ∗ R3) := by
    dsimp only [R3]; ac_rfl
  rw [hpre3]
  refine (ReachesProg.frame R3 hadd1_run).to_execAt fun pc' => ?_
  rw [sepConj_assoc]
  refine ExecAtProg.pure_left fun hpc' => ?_
  rw [hpc', hcg_x30, sepExists_sepConj_left]
  refine ExecAtProg.exists_left fun rbFin => ?_
  rw [sepConj_assoc]
  refine ExecAtProg.pure_left fun _ => ?_
  have hre4 :
      ((regsOwn rbFin ∗ emp ∗ ⌜rbFin.x0 = rbAfterMprot.x0 + 1#64 ∧ rbFin.x8 = rbAfterMprot.x8⌝) ∗ R3) =
      (⌜rbFin.x0 = rbAfterMprot.x0 + 1#64 ∧ rbFin.x8 = rbAfterMprot.x8⌝ ∗ (regsOwn rbFin ∗ R3)) := by
    simp only [emp_sepConj]; ac_rfl
  rw [hre4]
  refine ExecAtProg.pure_left fun ⟨hx0, hx8⟩ => ?_
  -- Step 4: Clean `SYS_exit` lifted via `execAt_lift_prog`
  let Rdrop := codeAt mprotPc (leBytes32 svc0InstrWord) ∗ ptsTo jitBase .discarded jitBytes ∗ Rframe
  have hpre4 :
      (regsOwn rbFin ∗ R3) =
      ((singleThreadMode ∗ codeAt exitPc (leBytes32 svc0InstrWord) ∗ regsOwn rbFin ∗
        stdoutStream outBytes ∗ stderrStream errBytes ∗ fsEntries .discarded entries) ∗ Rdrop) := by
    dsimp only [R3, R2, Rdrop]; ac_rfl
  rw [hpre4]
  refine ExecAtProg.frame_drop Rdrop ?_
  refine Entails.trans ?_ (execAt_lift_prog dynloadTestProg dynloadTestProg_total dynloadTestProg_agree_nonExc _ _)
  exact ExecAt.step_sys_exit hexit_align (Or.inl (hx8.trans hcg_x8)) fun fs _ => by
    show (rbFin.x0 &&& 0xff#64) = 42#64
    rw [hx0, hcg_x0]; decide

/-- Adequacy tests: `stateBaseWorld_adequacy_prog`, `elf_loadState_adequacy_prog`, and
    `elfRunsTo_of_loadState_reaches_prog` connect `ExecAtProg` / `ReachesProg` to trusted
    `ProcessRunsTo` and `ElfRunsTo`. -/
theorem stateBaseWorld_adequacy_prog_test
    {onExit : ProcessOutcome → Prop} {oom : MtState → Prop} {s0 : State} {entryPc : BitVec 64}
    (hrun : s0.status = .Running) (hpc : s0.pc = entryPc) (hva : UserVaMappedMem s0.mem)
    (hexec : stateBaseWorld s0 ⊢ ExecAtProg dynloadTestProg dynloadTestProg_total onExit entryPc)
    (hsig : SigStateInvState s0)
    (hstd : s0.fs.stdioClosed = 0#3)
    (hfd1 : ∃ d : FdEntry, s0.fs.fds 1#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true)
    (hfd2 : ∃ d : FdEntry, s0.fs.fds 2#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true)
    (hcwd : s0.fs.cwd = rootInodeId := by rfl)
    (humask : s0.fs.umask = 0o022#16 := by rfl)
    (hicache : ∀ a, s0.icache a = .synced := by intro _; rfl)
    (hfpcr : s0.fpcr = 0#32 := by rfl)
    (hmov : s0.sve.pendingMovprfx = none := by rfl)
    (hofd : FsOfdValid s0.fs := by exact fsOfdValid_empty) :
    ProcessRunsTo dynloadTestProg (MtState.ofSingle s0) onExit oom :=
  stateBaseWorld_adequacy_prog dynloadTestProg dynloadTestProg_total hrun hpc hva hexec hsig hstd hfd1 hfd2
    hcwd humask (hicache := hicache) (hfpcr := hfpcr) (hmov := hmov) (hofd := hofd)

theorem elf_loadState_adequacy_prog_test
    {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    {onExit : ProcessOutcome → Prop} {oom : MtState → Prop}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hrlim : inputs.init.rlimits = {})
    (hload : img.loadState inputs = .ok s0)
    (hexec : fullStateWorld s0 ⊢ ExecAtProg dynloadTestProg dynloadTestProg_total onExit img.entry) :
    ProcessRunsTo dynloadTestProg (MtState.ofSingle s0) onExit oom :=
  elf_loadState_adequacy_prog dynloadTestProg dynloadTestProg_total htop hrlim hload hexec

theorem elfRunsTo_of_loadState_reaches_prog_test
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → MtState → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hrun : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      ReachesProg dynloadTestProg dynloadTestProg_total (post inputs) img.entry
        (fullStateWorld s0) (fun _ => ⌜False⌝)) :
    ElfRunsTo elfBytes pre post oom dynloadTestProg :=
  AtomSep.Process.elfRunsTo_of_loadState_reaches_prog dynloadTestProg dynloadTestProg_total
    hparse hbrk hvalid hrun

/-- Batch `fsTreeOwn` adequacy test: `elf_loadState_adequacy_prog_fsTree` +
    `loadState_world_init_fsTree` discharges `fsTreeOwn` from `ElfImage.loadState`, persists it,
    executes `Reaches.step_sys_openat_rdonly` under `dynloadTestProg`, and exits cleanly via
    `ExecAt.step_sys_exit_tree`. -/
theorem elf_loadState_adequacy_prog_fsTree_openat_test
    {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    {openPc exitPc : BitVec 64} {rbOpen rbExit : MachineRegs}
    {pathBytes content : List (BitVec 8)}
    {onExit : ProcessOutcome → Prop} {oom : MtState → Prop}
    (hvalid : inputs.Valid)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hload : img.loadState inputs = .ok s0)
    (hopen_align : openPc.toNat % 4 = 0)
    (hexit_align : exitPc.toNat % 4 = 0)
    (hnr_open : rbOpen.x8 = SYS_OPENAT)
    (hdfd : rbOpen.x0.truncate 32 = AT_FDCWD_W32)
    (hflags : rbOpen.x2.truncate 32 &&& ~~~OPEN_AUX_MASK = 0#32)
    (hnul : 0#8 ∉ pathBytes)
    (hplen : pathBytes.length < PATH_MAX)
    (hpath : ValidRelFilePath (cStringOfBytes pathBytes))
    (hfile : (initFsState inputs).tree.entries (normalizePath (cStringOfBytes pathBytes)) =
      some (.file content))
    (hres : fsResolveTargetIno? (resolveAtPath (({} : FsState).setTree (initFsState inputs).tree)
      AT_FDCWD_W32 (cStringOfBytes pathBytes)
      (followLast := !((rbOpen.x2.truncate 32 &&& Arm64.arm64Abi.oNofollow.truncate 32) != 0#32))) =
      some ((initFsState inputs).tree.lookupName (normalizePath (cStringOfBytes pathBytes))))
    (hperm : fsTreePathHasMode (initFsState inputs).tree
      (normalizePath (cStringOfBytes pathBytes)) S_IRUSR = true)
    (hnr_exit : rbExit.x8 = SYS_EXIT ∨ rbExit.x8 = SYS_EXIT_GROUP)
    (hprep : ReachesProg dynloadTestProg dynloadTestProg_total onExit img.entry
      (regsOwn (AtomSep.Process.initMachineRegs s0.sp) ∗
       memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)))
      (fun pc' => ⌜pc' = openPc⌝ ∗
        codeAt openPc (leBytes32 svc0InstrWord) ∗
        codeAt exitPc (leBytes32 svc0InstrWord) ∗
        regsOwn rbOpen ∗
        ptsTo rbOpen.x1 .discarded (pathBytes ++ [0#8])))
    (htoExit : ∀ fd : Nat, 3 ≤ fd ∧ fd < FsState.maxOpenFds →
      ReachesProg dynloadTestProg dynloadTestProg_total onExit (openPc + 4#64)
        (regsOwn { rbOpen with x0 := BitVec.ofNat 64 fd })
        (fun pc' => ⌜pc' = exitPc⌝ ∗ regsOwn rbExit))
    (hexit : ∀ fs : FsState, fs.tree = (initFsState inputs).tree →
      onExit { exitCode := rbExit.x0 &&& 0xff#64, signal := none,
               stdout := [], stderr := [], fs := fs }) :
    ProcessRunsTo dynloadTestProg (MtState.ofSingle s0) onExit oom := by
  refine elf_loadState_adequacy_prog_fsTree dynloadTestProg dynloadTestProg_total
    hvalid.2.1.2.1.top_aligned.2 (AtomSep.Process.rlimits_eq_default_of_valid hvalid) hload ?_
  refine ExecAtProg.bupd_left (AtomSep.Process.loadState_world_init_fsTree hvalid hbrk hload) ?_
  have hfdc : fdCredit (FsState.maxOpenFds - 3) =
      (fdCredit 1 ∗ fdCredit (FsState.maxOpenFds - 4)) := by
    rw [← fdCredit_add]; rfl
  rw [hfdc]
  let Rrest : SepProp :=
    fdOwn 1#64 .full stdioOutFdEntry ∗
    fdOwn 2#64 .full stdioOutFdEntry ∗
    tpidrOwn .full 0#64 ∗
    brkOwn img.brkStart img.brkStart ∗
    physMem inputs.init.physMemAvail ∗
    fdCredit (FsState.maxOpenFds - 4) ∗
    vaSlots 3998 ∗
    sigAltStackOwn {} ∗
    StackBelow s0.sp (s0.sp.toNat - AtomSep.Process.execveStackBaseNat inputs) ∗
    AtomSep.Process.ExecveStackLayout s0.sp inputs img.phdrVaddr img.phent img.phnum img.entry
  let Rshared : SepProp :=
    stdinStream inputs.stdin ∗
    fdCredit 1 ∗
    stdoutStream [] ∗
    stderrStream [] ∗
    fsTreeOwn .full (initFsState inputs).tree ∗
    Rrest
  have hre0 :
      (stdinStream inputs.stdin ∗
       fdOwn 1#64 .full stdioOutFdEntry ∗
       fdOwn 2#64 .full stdioOutFdEntry ∗
       regsOwn (AtomSep.Process.initMachineRegs s0.sp) ∗
       tpidrOwn .full 0#64 ∗
       brkOwn img.brkStart img.brkStart ∗
       physMem inputs.init.physMemAvail ∗
       (fdCredit 1 ∗ fdCredit (FsState.maxOpenFds - 4)) ∗
       vaSlots 3998 ∗
       sigAltStackOwn {} ∗
       stdoutStream [] ∗
       stderrStream [] ∗
       fsTreeOwn .full (initFsState inputs).tree ∗
       memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ∗
       StackBelow s0.sp (s0.sp.toNat - AtomSep.Process.execveStackBaseNat inputs) ∗
       AtomSep.Process.ExecveStackLayout s0.sp inputs img.phdrVaddr img.phent img.phnum img.entry) =
      ((regsOwn (AtomSep.Process.initMachineRegs s0.sp) ∗
        memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN))) ∗ Rshared) := by
    dsimp only [Rshared, Rrest]; ac_rfl
  rw [hre0]
  refine (ReachesProg.frame Rshared hprep).to_execAt fun pc1 => ?_
  rw [sepConj_assoc]
  refine ExecAtProg.pure_left fun hpc1 => ?_
  rw [hpc1]
  have hpersist :
      (codeAt openPc (leBytes32 svc0InstrWord) ∗
       codeAt exitPc (leBytes32 svc0InstrWord) ∗
       regsOwn rbOpen ∗
       ptsTo rbOpen.x1 .discarded (pathBytes ++ [0#8])) ∗ Rshared ⊢
      |==> ((codeAt openPc (leBytes32 svc0InstrWord) ∗
             (regsOwn rbOpen ∗ stdinStream inputs.stdin ∗ fdCredit 1 ∗
              fsTreeOwn .discarded (initFsState inputs).tree ∗
              ptsTo rbOpen.x1 .discarded (pathBytes ++ [0#8]))) ∗
            (codeAt exitPc (leBytes32 svc0InstrWord) ∗
             stdoutStream [] ∗ stderrStream [] ∗ Rrest)) := by
    have hsplit :
        ((codeAt openPc (leBytes32 svc0InstrWord) ∗
          codeAt exitPc (leBytes32 svc0InstrWord) ∗
          regsOwn rbOpen ∗
          ptsTo rbOpen.x1 .discarded (pathBytes ++ [0#8])) ∗ Rshared) =
        (fsTreeOwn .full (initFsState inputs).tree ∗
          (codeAt openPc (leBytes32 svc0InstrWord) ∗
           codeAt exitPc (leBytes32 svc0InstrWord) ∗
           regsOwn rbOpen ∗
           stdinStream inputs.stdin ∗
           fdCredit 1 ∗
           ptsTo rbOpen.x1 .discarded (pathBytes ++ [0#8]) ∗
           stdoutStream [] ∗
           stderrStream [] ∗
           Rrest)) := by
      dsimp only [Rshared]; ac_rfl
    rw [hsplit]
    refine Entails.trans (sepConj_mono_left _ (fsTreeOwn_persist .full _)) ?_
    refine Entails.trans (bupd_frame_r _ _) (bupd_mono (Entails.of_eq ?_))
    ac_rfl
  refine ExecAtProg.bupd_left hpersist ?_
  have hopen := reaches_lift_prog dynloadTestProg dynloadTestProg_total
    dynloadTestProg_agree_nonExc
    (Reaches.step_sys_openat_rdonly (onExit := onExit) (dqFs := .discarded) (dqPath := .discarded)
      (rem := inputs.stdin) hopen_align hnr_open hdfd hflags hnul hplen hpath hfile hres hperm)
  refine (ReachesProg.frame _ hopen).to_execAt fun pc2 => ?_
  rw [sepConj_assoc]
  refine ExecAtProg.pure_left fun hpc2 => ?_
  rw [hpc2, sepExists_sepConj_left]
  refine ExecAtProg.exists_left fun fd => ?_
  rw [sepConj_assoc]
  refine ExecAtProg.pure_left fun hfd => ?_
  let RafterOpen : SepProp :=
    stdinStream inputs.stdin ∗
    fdOwn (BitVec.ofNat 64 fd) .full
      { ino := ((initFsState inputs).tree.lookupName (normalizePath (cStringOfBytes pathBytes))).getD 0
        accMode := .rdonly
        append := false
        cloexec := (rbOpen.x2.truncate 32 &&& O_CLOEXEC_W32) != 0#32
        nonblock := (rbOpen.x2.truncate 32 &&& O_NONBLOCK_W32) != 0#32
        offset := 0 } ∗
    ptsTo rbOpen.x1 .discarded (pathBytes ++ [0#8]) ∗
    Rrest
  have hre2 :
      ((regsOwn { rbOpen with x0 := BitVec.ofNat 64 fd } ∗
        stdinStream inputs.stdin ∗
        fdOwn (BitVec.ofNat 64 fd) .full
          { ino := ((initFsState inputs).tree.lookupName (normalizePath (cStringOfBytes pathBytes))).getD 0
            accMode := .rdonly
            append := false
            cloexec := (rbOpen.x2.truncate 32 &&& O_CLOEXEC_W32) != 0#32
            nonblock := (rbOpen.x2.truncate 32 &&& O_NONBLOCK_W32) != 0#32
            offset := 0 } ∗
        fsTreeOwn .discarded (initFsState inputs).tree ∗
        ptsTo rbOpen.x1 .discarded (pathBytes ++ [0#8])) ∗
       (codeAt exitPc (leBytes32 svc0InstrWord) ∗
        stdoutStream [] ∗ stderrStream [] ∗ Rrest)) =
      (regsOwn { rbOpen with x0 := BitVec.ofNat 64 fd } ∗
       (codeAt exitPc (leBytes32 svc0InstrWord) ∗
        stdoutStream [] ∗ stderrStream [] ∗
        fsTreeOwn .discarded (initFsState inputs).tree ∗
        RafterOpen)) := by
    dsimp only [RafterOpen]; ac_rfl
  rw [hre2]
  refine (ReachesProg.frame _ (htoExit fd hfd)).to_execAt fun pc3 => ?_
  rw [sepConj_assoc]
  refine ExecAtProg.pure_left fun hpc3 => ?_
  rw [hpc3]
  have hre3 :
      (regsOwn rbExit ∗
       (codeAt exitPc (leBytes32 svc0InstrWord) ∗
        stdoutStream [] ∗ stderrStream [] ∗
        fsTreeOwn .discarded (initFsState inputs).tree ∗
        RafterOpen)) =
      ((codeAt exitPc (leBytes32 svc0InstrWord) ∗
        regsOwn rbExit ∗
        stdoutStream [] ∗
        stderrStream [] ∗
        fsTreeOwn .discarded (initFsState inputs).tree) ∗ RafterOpen) := by
    ac_rfl
  rw [hre3]
  refine ExecAtProg.frame_drop RafterOpen ?_
  refine ExecAtProg.intro_singleThreadMode ?_
  refine Entails.trans ?_
    (execAt_lift_prog dynloadTestProg dynloadTestProg_total dynloadTestProg_agree_nonExc _ _)
  exact ExecAt.step_sys_exit_tree hexit_align hnr_exit hexit

theorem elfRunsTo_of_loadState_reaches_prog_fsTree_test
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → MtState → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hrun : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      ReachesProg dynloadTestProg dynloadTestProg_total (post inputs) img.entry
        (fullStateWorldTree s0) (fun _ => ⌜False⌝)) :
    ElfRunsTo elfBytes pre post oom dynloadTestProg :=
  AtomSep.Process.elfRunsTo_of_loadState_reaches_prog_fsTree dynloadTestProg dynloadTestProg_total
    hparse hbrk hvalid hrun

/-! ## `Program.pureMem` Round-Trip & SVE `Reaches.of_pure_stepReaches` Tests -/

/-- Direct conversion from `ExecAtProg Program.pureMem` back to `ExecAt` under `singleThreadMode`. -/
theorem execAtProg_pureMem_roundtrip_test (onExit : ProcessOutcome → Prop) (pc : BitVec 64) :
    (singleThreadMode ∗ ExecAtProg Program.pureMem (fun _ h => step_pureMem_total h) onExit pc) ⊢
      ExecAt onExit pc :=
  execAtProg_pureMem_to_execAt

/-- Direct conversion from `ReachesProg Program.pureMem` back to `Reaches` under `singleThreadMode`
    without `[SepNoStop]`. -/
theorem reachesProg_to_reaches_pureMem_test
    (onExit : ProcessOutcome → Prop) (pc : BitVec 64)
    (P : SepProp) (post : BitVec 64 → SepProp)
    (h : ReachesProg Program.pureMem (fun _ h => step_pureMem_total h) onExit pc P post) :
    Reaches onExit pc (singleThreadMode ∗ P) post :=
  h.to_reaches_pureMem

/-- `PTRUE p0.b, VL16` (`0x2518e120`) and `CNTP x0, p0, p0.b` (`0x25208000`). -/
@[expose] def ptrueP0BVl16Word : BitVec 32 := 0x2518e120#32
@[expose] def cntpX0P0BWord    : BitVec 32 := 0x25208000#32

private theorem decode_ptrueP0BVl16Word :
    Arm64.decode ptrueP0BVl16Word = some (.sve (.ptrue .B8 false 9#5 0#4)) := by
  decide

private theorem decode_cntpX0P0BWord :
    Arm64.decode cntpX0P0BWord = some (.sve (.cntp .B8 0#4 0#4 0#5)) := by
  decide

private theorem fetchMem_of_codeWord {m : Memory} {addr : BitVec 64} {word : BitVec 32}
    {inst : Instr}
    (halign : addr.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hmem : ∀ i (hi : i < 4),
      let a := addr + BitVec.ofNat 64 i
      m.perm a = some Perm.rx ∧ m.isLazyFree a = false ∧
      m.read8 a = (leBytes32 word)[i]'(by simp [leBytes32]; omega)) :
    Program.pureMem.fetchMem m addr = some inst := by
  have h0 := hmem 0 (by omega)
  have h1 := hmem 1 (by omega)
  have h2 := hmem 2 (by omega)
  have h3 := hmem 3 (by omega)
  dsimp only at h0 h1 h2 h3
  rw [BitVec.add_zero] at h0
  have hcan : m.canExec addr 4 = true := by
    have h2' : addr + 1#64 + 1#64 = addr + 2#64 := by rw [BitVec.add_assoc]; rfl
    have h3' : addr + 2#64 + 1#64 = addr + 3#64 := by rw [BitVec.add_assoc]; rfl
    simp only [Arm64.Mem.canExec, Arm64.Mem.allPerm, h2', h3', h0.1, h1.1, h2.1, h3.1]
    rfl
  have hread32 : m.read32 addr = word := by
    simp only [Arm64.Mem.read32, BitVec.add_zero, h0.2.2, h1.2.2, h2.2.2, h3.2.2]
    simp only [leBytes32, List.getElem_cons_zero, List.getElem_cons_succ]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    by_cases h1 : i < 8
    · simp [h1]
    · by_cases h2 : i - 8 < 8
      · simp [h1, h2, show 8 + (i - 8) = i by omega]
      · by_cases h3 : i - 8 - 8 < 8
        · simp [h1, h2, h3, show 16 + (i - 8 - 8) = i by omega]
        · simp [h1, h2, h3, show i - 8 - 8 - 8 < 8 by omega,
            show 24 + (i - 8 - 8 - 8) = i by omega]
  simp only [CpuProgram.fetchMem, halign, ne_eq, not_true_eq_false, ↓reduceIte, hcan,
    Bool.not_true, Bool.false_eq_true, hread32, hdec]

private theorem sve_ptrue_cntp_count (vlLen : BitVec 4) :
    let sve0 : Arm64.SveState := { vlLen := vlLen }
    let lanes := Arm64.SveElemSize.B8.lanes sve0.vlBytes
    let p0 := Arm64.Sve.evalPtrue .B8 lanes (Arm64.Sve.decodePredCount 9#5 lanes)
    let p0' := p0 &&& sve0.pMask
    Arm64.Sve.countActivePredBoth p0' p0' lanes Arm64.SveElemSize.B8.bytes = 16 := by
  revert vlLen; decide +kernel

private theorem monStepReachesTrace_of_pure_inst {P : Bool → State → List Effect → Prop}
    {mon : Bool} {s : State} {tr : List Effect} {inst : Instr}
    (hrun : s.status = .Running)
    (hfetch : Program.pureMem.fetchState s = some inst)
    (hnotSvc : inst ≠ .system false 0#16)
    (hmov : s.sve.pendingMovprfx = none)
    (hdet : execInstCore inst s = .det (execInstPure inst s))
    (hstxr : ∀ sz rel rs rn rt, inst ≠ .stxr sz rel rs rn rt)
    (hstxp : ∀ sz rel rs rn rt rt2, inst ≠ .stxp sz rel rs rn rt rt2)
    (hnext : ∀ mon' tr', MonStepReachesTrace Program.pureMem P mon' (execInstPure inst s) tr') :
    MonStepReachesTrace Program.pureMem P mon s tr := by
  have hfetchMem : Program.pureMem.fetchMem s.mem s.pc = some inst := by
    unfold CpuProgram.fetchState at hfetch
    split at hfetch
    · cases hfetch
    · exact hfetch
  have hexec : execInst inst s = .det (execInstPure inst s) := by
    unfold execInst
    rw [hmov]
    exact hdet
  refine MonStepReachesTrace.step hrun (arm64ExclMonReady_of_not_stx hfetchMem hstxr hstxp)
    ⟨execInstPure inst s, Step.exec hrun hfetch hnotSvc (by rw [hexec]; rfl)⟩ ?_
  intro s' hstep
  cases hstep with
  | exec _ hf _ hrel =>
    rw [hfetch] at hf
    cases hf
    rw [hexec] at hrel
    cases hrel
    exact hnext _ _
  | exec_svc _ hf _ _ =>
    rw [hfetch] at hf
    cases hf
    exact absurd rfl hnotSvc
  | exec_svc_movprfx _ hf _ =>
    rw [hfetch] at hf
    cases hf
    exact absurd rfl hnotSvc
  | halt_unmapped _ hf =>
    rw [hfetch] at hf
    cases hf

/-- SVE leaf kernel (`PTRUE p0.b, VL16`; `CNTP x0, p0, p0.b`; `RET`) specification: returns
    `x0 = 16` for every architectural SVE vector length `vlLen`, preserving all AAPCS64
    callee-saved registers and stack pointer. -/
@[expose] def sveCount16Spec : AbiSpec where
  stackNeed := 0
  pre := fun _ => emp
  post := fun _ rb' => ⌜rb'.x0 = 16#64⌝

/-- Lift a multi-step `MonStepReachesTrace Program.pureMem` SVE trace (carrying `s.sve` from `PTRUE`
    into `CNTP` across arbitrary `s.sve.vlLen`) directly into `Reaches` via
    `Reaches.of_pure_stepReaches_cpu`, and discharge `AbiCallOk` under `singleThreadMode` +
    `cpuProp (fun c => c.sve = true)`. -/
theorem sve_ptrue_cntp_ret_abiCallOk (entry : BitVec 64) (halign : entry.toNat % 4 = 0) :
    AbiCallOk (fun _ => False) entry
      (singleThreadMode ∗ cpuProp (fun c => c.sve = true) ∗
       codeAt entry (leBytes32 ptrueP0BVl16Word) ∗
       codeAt (entry + 4#64) (leBytes32 cntpX0P0BWord) ∗
       codeAt (entry + 8#64) (leBytes32 retWord))
      sveCount16Spec .sysv := by
  refine AbiCallOk.of_exact_stack fun rb _ => ?_
  dsimp only [sveCount16Spec]
  rw [stackBelow_zero, sepConj_emp, sepConj_emp]
  let codes : List (BitVec 64 × List (BitVec 8)) :=
    [(entry, leBytes32 ptrueP0BVl16Word),
     (entry + 4#64, leBytes32 cntpX0P0BWord),
     (entry + 8#64, leBytes32 retWord)]
  have hpre :
      ((singleThreadMode ∗ cpuProp (fun c => c.sve = true) ∗
        codeAt entry (leBytes32 ptrueP0BVl16Word) ∗
        codeAt (entry + 4#64) (leBytes32 cntpX0P0BWord) ∗
        codeAt (entry + 8#64) (leBytes32 retWord)) ∗ regsOwn rb) =
      (singleThreadMode ∗ cpuProp (fun c => c.sve = true) ∗
        (codeRangesSep codes ∗ roRangesSep [] ∗ regsOwn rb ∗ rwRangesSep [])) := by
    dsimp only [codes]
    simp only [codeRangesSep_cons, codeRangesSep_nil, roRangesSep_nil, rwRangesSep_nil,
      sepConj_emp, emp_sepConj, sepConj_assoc]
  rw [hpre]
  have halign4 : (entry + 4#64).toNat % 4 = 0 := by
    rw [BitVec.toNat_add]; change (entry.toNat + 4) % 2 ^ 64 % 4 = 0; omega
  have halign8 : (entry + 8#64).toNat % 4 = 0 := by
    rw [BitVec.toNat_add]; change (entry.toNat + 8) % 2 ^ 64 % 4 = 0; omega
  refine Reaches.of_pure_stepReaches_cpu (Pcpu := fun c => c.sve = true)
    (done := fun s' => s'.pc = rb.x30 ∧
      (MachineRegs.ofState s').x0 = 16#64 ∧
      CalleeSavedPreservedFor .sysv rb (MachineRegs.ofState s'))
    ?_ ?_
  · intro _ s hrun hpc hrb _ _ hmov0 hsve hcodes hicCodes _ _
    have hc0 := hcodes (entry, leBytes32 ptrueP0BVl16Word) (by simp [codes])
    have hc1 := hcodes (entry + 4#64, leBytes32 cntpX0P0BWord) (by simp [codes])
    have hc2 := hcodes (entry + 8#64, leBytes32 retWord) (by simp [codes])
    have hic0 := hicCodes (entry, leBytes32 ptrueP0BVl16Word) (by simp [codes])
    have hic1 := hicCodes (entry + 4#64, leBytes32 cntpX0P0BWord) (by simp [codes])
    have hic2 := hicCodes (entry + 8#64, leBytes32 retWord) (by simp [codes])
    have hsync_of : ∀ (st : State) (addr : BitVec 64) (w : BitVec 32),
        (∀ i (_ : i < (leBytes32 w).length), st.icache (addr + BitVec.ofNat 64 i) = .synced) →
        st.allIcacheSynced addr 4 = true := fun st addr w h => by
      have h0 := h 0 (by simp [leBytes32])
      have h1 := h 1 (by simp [leBytes32])
      have h2 := h 2 (by simp [leBytes32])
      have h3 := h 3 (by simp [leBytes32])
      simp only [CpuState.allIcacheSynced]
      have ha0 : addr + 0#64 = addr := BitVec.add_zero addr
      have ha1 : addr + 1#64 + 1#64 = addr + 2#64 := by bv_omega
      have ha2 : addr + 2#64 + 1#64 = addr + 3#64 := by bv_omega
      rw [ha0] at h0
      simp only [h0, h1, ha1, h2, ha2, h3, beq_self_eq_true, Bool.and_true]
    have hf0 : Program.pureMem.fetchState s = some (.sve (.ptrue .B8 false 9#5 0#4)) := by
      unfold CpuProgram.fetchState
      rw [hpc, hsync_of s entry ptrueP0BVl16Word hic0]
      exact fetchMem_of_codeWord halign decode_ptrueP0BVl16Word hc0
    refine monStepReachesTrace_of_pure_inst hrun hf0 (by decide) hmov0 rfl
      (fun _ _ _ _ _ h => nomatch h) (fun _ _ _ _ _ _ h => nomatch h) fun _ _ => ?_
    have hs1_eq : execInstPure (.sve (.ptrue .B8 false 9#5 0#4)) s =
        (s.writePReg 0#4
          (Arm64.Sve.evalPtrue .B8 (Arm64.SveElemSize.B8.lanes s.sve.vlBytes)
            (Arm64.Sve.decodePredCount 9#5 (Arm64.SveElemSize.B8.lanes s.sve.vlBytes)))).advancePC := by
      simp only [execInstPure, hsve, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Arm64.execSveInst, Arm64.SveInstr.isSve2, Bool.false_and, Arm64.Sve.execMemOrCtrl?]
    rw [hs1_eq]
    generalize hs1_def :
      (s.writePReg 0#4
        (Arm64.Sve.evalPtrue .B8 (Arm64.SveElemSize.B8.lanes s.sve.vlBytes)
          (Arm64.Sve.decodePredCount 9#5 (Arm64.SveElemSize.B8.lanes s.sve.vlBytes)))).advancePC = s1
    have hs1_sve : s1.cpu.sve = true := by rw [← hs1_def]; exact hsve
    have hs1_run : s1.status = .Running := by rw [← hs1_def]; exact hrun
    have hs1_mem : s1.mem = s.mem := by rw [← hs1_def]; rfl
    have hs1_ic : s1.icache = s.icache := by rw [← hs1_def]; rfl
    have hs1_mov : s1.sve.pendingMovprfx = none := by rw [← hs1_def]; exact hmov0
    have hs1_pc : s1.pc = entry + 4#64 := by rw [← hs1_def, CpuState.advancePC]; exact congrArg (· + 4#64) hpc
    have hf1 : Program.pureMem.fetchState s1 = some (.sve (.cntp .B8 0#4 0#4 0#5)) := by
      unfold CpuProgram.fetchState
      rw [hs1_pc, hsync_of s1 (entry + 4#64) cntpX0P0BWord (by rw [hs1_ic]; exact hic1), hs1_mem]
      exact fetchMem_of_codeWord halign4 decode_cntpX0P0BWord hc1
    refine monStepReachesTrace_of_pure_inst hs1_run hf1 (by decide) hs1_mov rfl
      (fun _ _ _ _ _ h => nomatch h) (fun _ _ _ _ _ _ h => nomatch h) fun _ _ => ?_
    have hcnt :
        Arm64.Sve.countActivePredBoth (s1.readPReg 0#4) (s1.readPReg 0#4)
          (Arm64.SveElemSize.B8.lanes s1.sve.vlBytes) Arm64.SveElemSize.B8.bytes = 16 := by
      have hread : s1.readPReg 0#4 =
          (Arm64.Sve.evalPtrue .B8 (Arm64.SveElemSize.B8.lanes s.sve.vlBytes)
            (Arm64.Sve.decodePredCount 9#5 (Arm64.SveElemSize.B8.lanes s.sve.vlBytes))) &&&
            s.sve.pMask := by
        rw [← hs1_def]
        simp only [CpuState.advancePC, CpuState.writePReg, CpuState.readPReg,
          Arm64.SveState.writePReg, Arm64.SveState.readPReg,
          Arm64.PRegFile.read, Arm64.PRegFile.write, ↓reduceIte, BitVec.and_assoc]
        change _ &&& (s.sve.pMask &&& s.sve.pMask) = _
        rw [BitVec.and_self]
      have hvl : s1.sve.vlBytes = s.sve.vlBytes := by rw [← hs1_def]; rfl
      rw [hread, hvl]
      exact sve_ptrue_cntp_count s.sve.vlLen
    have hs2_eq : execInstPure (.sve (.cntp .B8 0#4 0#4 0#5)) s1 =
        (s1.writeReg64 (Reg.fromZRBits 0#5) 16#64).advancePC := by
      simp only [execInstPure, hs1_sve, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Arm64.execSveInst, Arm64.SveInstr.isSve2, Bool.false_and, Arm64.Sve.execMemOrCtrl?, hcnt]
    rw [hs2_eq]
    generalize hs2_def : (s1.writeReg64 (Reg.fromZRBits 0#5) 16#64).advancePC = s2
    have hs2_run : s2.status = .Running := by rw [← hs2_def]; exact hs1_run
    have hs2_mem : s2.mem = s.mem := by rw [← hs2_def]; exact hs1_mem
    have hs2_ic : s2.icache = s.icache := by rw [← hs2_def]; exact hs1_ic
    have hs2_mov : s2.sve.pendingMovprfx = none := by rw [← hs2_def]; exact hs1_mov
    have hs2_pc : s2.pc = entry + 8#64 := by
      rw [← hs2_def, CpuState.advancePC]
      change s1.pc + 4#64 = entry + 8#64
      rw [hs1_pc]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add]
      change ((entry.toNat + 4) % 2 ^ 64 + 4) % 2 ^ 64 = (entry.toNat + 8) % 2 ^ 64
      omega
    have hf2 : Program.pureMem.fetchState s2 = some (.ret (.gpr 30#5)) := by
      unfold CpuProgram.fetchState
      rw [hs2_pc, hsync_of s2 (entry + 8#64) retWord (by rw [hs2_ic]; exact hic2), hs2_mem]
      exact fetchMem_of_codeWord halign8 decode_retWord hc2
    refine monStepReachesTrace_of_pure_inst hs2_run hf2 (by decide) hs2_mov rfl
      (fun _ _ _ _ _ h => nomatch h) (fun _ _ _ _ _ _ h => nomatch h) fun _ _ => ?_
    have hs3_eq : execInstPure (.ret (.gpr 30#5)) s2 = s2.setPC (s2.readReg64 (.gpr 30#5)) := rfl
    rw [hs3_eq]
    refine MonStepReachesTrace.here ?_
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · rw [← hs2_def, ← hs1_def, ← hrb]; rfl
      · rw [← hs2_def, ← hs1_def]; rfl
      · rw [← hs2_def, ← hs1_def, ← hrb]
        simp only [CalleeSavedPreservedFor, MachineRegs.ofState,
          CpuState.setPC, CpuState.advancePC, CpuState.writeReg64, CpuState.writePReg,
          Reg.fromZRBits]
        constructor <;> rfl
    · exact hs2_run
    · rw [← hs2_def, ← hs1_def]; rfl
    · rw [← hs2_def, ← hs1_def]; rfl
    · rw [← hs2_def, ← hs1_def]; rfl
    · rw [← hs2_def, ← hs1_def]; rfl
    · rw [← hs2_def, ← hs1_def]; rfl
    · intro a ha; simp [inByteRanges] at ha
    · intro a _
      change s2.mem.perm a = s.mem.perm a ∧ s2.mem.isLazyFree a = s.mem.isLazyFree a ∧
        s2.mem.read8 a = s.mem.read8 a ∧ s2.mem.isAnon a = s.mem.isAnon a
      rw [hs2_mem]
      exact ⟨rfl, rfl, rfl, rfl⟩
    · intro a
      rw [← hs2_def, ← hs1_def]
      exact Nat.le_refl _
  · intro s' ⟨hpc', hx0', hpres⟩
    simp only [List.map_nil, roRangesSep_nil, rwRangesSep_nil, emp_sepConj, sepConj_emp]
    refine Entails.trans ?_ (bupd_intro _)
    refine Entails.trans (sepConj_elim_right _ _) ?_
    refine Entails.trans (pure_sepConj_intro_left hpc' Entails.rfl) ?_
    refine sepConj_mono Entails.rfl ?_
    refine Entails.trans ?_ (sepExists_intro _ (MachineRegs.ofState s'))
    refine Entails.trans (pure_sepConj_intro_left hpres Entails.rfl) ?_
    refine sepConj_mono Entails.rfl ?_
    exact pure_sepConj_intro_right hx0' Entails.rfl

end AtomSep.Testing.ExecAtProg
