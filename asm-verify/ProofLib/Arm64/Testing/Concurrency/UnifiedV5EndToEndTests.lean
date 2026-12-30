/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Process

import ProofLib.Arm64.V5.Arm64Concurrent
import ProofLib.Arm64.V4.MtConcLogic
import ProofLib.Arm64.Logic.Unified
import ProofLib.Arm64.Core.MtAdequacyUnified
import ProofLib.Arm64.Core.MtWpUnified
import ProofLib.Arm64.Core.MtWorld
import ProofLib.Arm64.Core.MtInvariants
import ProofLib.Arm64.Core.MtCameras
import ProofLib.Arm64.IPM.Concurrent
import ProofLib.Arm64.Sep.Tactics
import ProofLib.Arm64.BV.EvalPure
import ProofLib.Arm64.BV.MemEval
import Iris.BI.DerivedLaws

/-!
# End-to-End Unified Iris + ProofLib V5 Tests (`ProofLib.Arm64.Testing.Concurrency.UnifiedV5EndToEndTests`)

Untrusted regression suite (`Role::Test`, `0` TCB edits, `public import Arm64.Trusted.Process` only,
zero `Iris` in public signatures):
1. Sequential V5 → unified `ProcessRunsTo` / `ProcessRunsToOutcome` (`_init_tp` + `Tpidr-Discard` + `St-Discard`).
2. Concurrent V5 → unified `ProcessPartialRunsTo` (`Arm64ProgLinkedConc`, `prog_link_sound_conc`,
   Iris invariants, ghost cameras, `£ 1` later credits, and custom `Extra` camera).
3. Commuting square (`wpProgCall_to_wpProgCallConc_arm64`, `concFnSpecAt_of_wpProgCall_via_conc`)
   and Tier-1 concurrent lifters (`concFnSpecAt_of_funcIR_buf_conc`, `concFnSpecAt_of_funcIR_promoted_conc`).
-/

set_option autoImplicit false
local stepindex Nat

namespace ProofLib.Arm64.Testing.Concurrency.UnifiedV5EndToEndTests

open _root_.Arm64 _root_.Arm64.Process AsmCore.Process
open AtomSep AtomSep.ObjLink AtomSep.ABI.V2 AtomSep.IPM AtomSep.Unified
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5

/-! ## Section 0: Shared Machine Words, State Builder, & V5 `MidProg` (`addOne`) -/

private abbrev codeBase : BitVec 64 := 0x10000#64
private abbrev dataBase : BitVec 64 := 0x20000#64
private abbrev childSp  : BitVec 64 := 0x30000#64
private abbrev mainSp   : BitVec 64 := 0x40000#64
private abbrev wAddX0One    : BitVec 32 := 0x91000400#32 -- ADD X0, X0, #1
private abbrev wRet         : BitVec 32 := 0xd65f03c0#32 -- RET
private abbrev wBlP12       : BitVec 32 := 0x94000003#32 -- BL +12
private abbrev wMovzX8ExitG : BitVec 32 := 0xd2800bc8#32 -- MOVZ X8, #94

private def wordsToBytes (ws : List (BitVec 32)) : List (BitVec 8) := ws.flatMap leBytes32
private theorem length_wordsToBytes (ws : List (BitVec 32)) : (wordsToBytes ws).length = 4 * ws.length := by
  induction ws with
  | nil => rfl
  | cons _ _ ih => simp only [wordsToBytes, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, leBytes32] at ih ⊢; omega

/-- Construct a running AArch64 machine state hosting RX `words` at `0x10000` and RW `data` at `0x20000`. -/
public def mkV5TestState (words : List (BitVec 32)) (data : List (BitVec 8)) (regs0 : RegFile) : Arm64.State :=
  let bs := words.flatMap leBytes32
  { regs := regs0, vregs := VRegFile.empty, sp := mainSp, pc := codeBase, pstate := PState.zero,
    mem := Mem.ofFn
      (fun a => if h1 : (a - codeBase).toNat < bs.length then bs[(a - codeBase).toNat]'h1 else if h2 : (a - dataBase).toNat < data.length then data[(a - dataBase).toNat]'h2 else 0#8)
      (fun a => if (a - codeBase).toNat < bs.length then some Perm.rx else if (a - dataBase).toNat < data.length then some Perm.rw else none),
    tpidrEl0 := 0#64, fpsr := 0#32, dit := false, exclFails := [], sve := SveState.empty, status := .Running,
    os := { fs := (AsmCore.Process.initFsState {}).setTree { names := [] } } }

private theorem mkV5TestState_valid (words : List (BitVec 32)) (data : List (BitVec 8)) (hw : words.length ≤ 64) (hd : data.length ≤ 64) (regs0 : RegFile) :
    let s0 := mkV5TestState words data regs0
    s0.status = .Running ∧ UserVaMappedMem s0.mem ∧ SigStateInvState s0 ∧ s0.fs.fds 0#64 = some (stdinFdEntry 0) ∧ s0.fs.fds 1#64 = some stdioOutFdEntry ∧ s0.fs.fds 2#64 = some stdioOutFdEntry := by
  have hbl : (wordsToBytes words).length ≤ 256 := by rw [length_wordsToBytes]; omega
  refine ⟨rfl, ?_, ⟨by show (0#64 &&& ~~~0#64) = 0#64; decide, by show (0#64 &&& _) = 0#64; decide, rfl⟩, rfl, rfl, rfl⟩
  intro a hm; dsimp only [mkV5TestState, Mem.ofFn, Mem.perm] at hm; change a.toNat < USER_VA_LIMIT
  by_cases h1 : (a - codeBase).toNat < (wordsToBytes words).length
  · dsimp only [USER_VA_LIMIT] at h1 ⊢; bv_omega
  · by_cases h2 : (a - dataBase).toNat < data.length
    · dsimp only [USER_VA_LIMIT] at h2 ⊢; bv_omega
    · simp only [wordsToBytes] at h1; simp only [h1, h2, ↓reduceIte, Option.map_none] at hm; cases hm

private theorem mkV5TestState_carve (words : List (BitVec 32)) (data : List (BitVec 8)) (hw : words.length ≤ 64) (hd : data.length ≤ 64) (regs0 : RegFile) :
    memPool (mkV5TestState words data regs0).mem (fun _ => true) ⊢ (codeAt codeBase (wordsToBytes words) ∗ ptsTo dataBase .full data) := by
  have hbl : (wordsToBytes words).length ≤ 256 := by rw [length_wordsToBytes]; omega
  rw [memPool_carve _ (sub := addrRangeDom codeBase (wordsToBytes words).length) (fun _ _ => rfl)]
  refine Entails.trans (sepConj_mono_left _ (Entails.of_eq (memPool_range_rx _ codeBase (wordsToBytes words) (by omega) fun i hi => by
    have hsub : (codeBase + BitVec.ofNat 64 i - codeBase).toNat = i := by bv_omega
    exact ⟨by dsimp only [mkV5TestState, Mem.ofFn, Mem.perm, wordsToBytes] at hi ⊢; simp only [hsub, hi, ↓reduceIte, Option.map_some], by dsimp only [mkV5TestState, Mem.ofFn, Mem.isLazyFree, Mem.vmMeta, wordsToBytes] at hi ⊢; simp only [hsub, hi, ↓reduceIte, Option.map_some]; rfl, by dsimp only [mkV5TestState, Mem.ofFn, Mem.read8, wordsToBytes] at hi ⊢; simp only [hsub, hi, ↓reduceDIte]⟩))) ?_
  have hdisj : ∀ a, addrRangeDom dataBase data.length a = true → (true && !addrRangeDom codeBase (wordsToBytes words).length a) = true := fun a ha => by simp only [addrRangeDom, decide_eq_true_eq, Bool.true_and, Bool.not_eq_true', decide_eq_false_iff_not] at ha ⊢; bv_omega
  rw [memPool_carve _ (sub := addrRangeDom dataBase data.length) hdisj]
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ (Entails.of_eq (memPool_range_rw _ dataBase data (by omega) fun i hi => by
    have hge : ¬ ((dataBase + BitVec.ofNat 64 i - codeBase).toNat < (wordsToBytes words).length) := by bv_omega
    have hsub : (dataBase + BitVec.ofNat 64 i - dataBase).toNat = i := by bv_omega
    exact ⟨by dsimp only [mkV5TestState, Mem.ofFn, Mem.perm, wordsToBytes] at hge ⊢; simp only [hge, hsub, hi, ↓reduceIte, Option.map_some], by dsimp only [mkV5TestState, Mem.ofFn, Mem.isLazyFree, Mem.vmMeta, wordsToBytes] at hge ⊢; simp only [hge, hsub, hi, ↓reduceIte, Option.map_some]; rfl, by dsimp only [mkV5TestState, Mem.ofFn, Mem.read8, wordsToBytes] at hge ⊢; simp only [hge, hsub, hi, ↓reduceDIte]⟩)))) (by sep_cancel)

private theorem codeAt_words_split (pc : BitVec 64) (w : BitVec 32) (ws : List (BitVec 32)) (h : ws.length ≤ 64) :
    codeAt pc (wordsToBytes (w :: ws)) = (codeAt pc (leBytes32 w) ∗ codeAt (pc + 4#64) (wordsToBytes ws)) := by
  change codeAt pc (leBytes32 w ++ wordsToBytes ws) = _; rw [codeAt_append (by rw [length_wordsToBytes]; simp only [leBytes32, List.length_cons, List.length_nil]; omega)]; rfl
private theorem codeAt_words_append (pc : BitVec 64) (ws1 ws2 : List (BitVec 32)) (h1 : ws1.length ≤ 64) (h2 : ws2.length ≤ 64) :
    codeAt pc (wordsToBytes (ws1 ++ ws2)) = (codeAt pc (wordsToBytes ws1) ∗ codeAt (pc + BitVec.ofNat 64 (4 * ws1.length)) (wordsToBytes ws2)) := by
  have h : wordsToBytes (ws1 ++ ws2) = wordsToBytes ws1 ++ wordsToBytes ws2 := by simp [wordsToBytes]
  rw [h, codeAt_append (by rw [length_wordsToBytes, length_wordsToBytes]; omega), length_wordsToBytes]
private theorem codeAt_words_get (base : BitVec 64) (ws : List (BitVec 32)) (h : ws.length ≤ 64) (i : Nat) (hi : i < ws.length) :
    codeAt base (wordsToBytes ws) ⊢ codeAt (base + BitVec.ofNat 64 (4 * i)) (leBytes32 ws[i]) := by
  induction ws generalizing base i with
  | nil => exact absurd hi (Nat.not_lt_zero _)
  | cons w rest ih =>
    rw [codeAt_words_split base w rest (by simp at h; omega)]
    cases i with
    | zero => simpa using sepConj_elim_left (codeAt base (leBytes32 w)) _
    | succ j => exact (sepConj_elim_right _ _).trans ((by bv_omega : base + 4#64 + BitVec.ofNat 64 (4 * j) = base + BitVec.ofNat 64 (4 * (j + 1))) ▸ ih (base + 4#64) (by simp at h; omega) j (by simpa using hi))

private theorem mtWp_exit_group_seq {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {rb : MachineRegs} {outB errB : List (BitVec 8)} {entries : FsPath → Option FsEntry}
    (hpc : pc.toNat % 4 = 0) (hpost : ∀ fs : FsState, fs.entries = entries → onExit { exitCode := rb.x0 &&& 0xff#64, signal := none, stdout := outB, stderr := errB, fs := fs }) :
    (codeAt pc (leBytes32 wMovzX8ExitG) ∗ codeAt (pc + 4#64) (leBytes32 svc0InstrWord) ∗ regsOwn rb ∗ stdoutStream outB ∗ stderrStream errB ∗ fsEntries .full entries) ⊢ MtWp onExit Mask.top pc := by
  have hMov := wpOneStep_of_evalPure (onExit := onExit) (E := Mask.top) hpc (by decide : Arm64.decode wMovzX8ExitG = some (.moveWide .W64 .MOVZ .x8 94#16 0)) (show evalPureInstr? pc (.moveWide .W64 .MOVZ .x8 94#16 0) rb = some (pc + 4#64, { rb with x8 := SYS_EXIT_GROUP }) from rfl)
  refine (by sep_perm : _ ⊢ (codeAt pc (leBytes32 wMovzX8ExitG) ∗ regsOwn rb) ∗ _).trans (wpOneStep_bind_some_mtWp hMov ?_)
  refine ((by sep_cancel : _ ⊢ codeAt (pc + 4#64) (leBytes32 svc0InstrWord) ∗ regsOwn { rb with x8 := SYS_EXIT_GROUP } ∗ _).trans (WpOneStep.step_exit_group (by bv_omega) rfl hpost)).trans ((WpOneStep.mono fun opc => by cases opc with | none => exact pure_elim fun _ => Entails.refl _ | some _ => exact pure_elim fun h => nomatch h).trans WpOneStep.to_mtWp)

private theorem step_ldar_w0_x20 {onExit : ProcessOutcome → Prop} {E : Mask} {pc : BitVec 64} {rb : MachineRegs} {v : BitVec 32} (hpc : pc.toNat % 4 = 0) (hx20 : rb.x20 = dataBase) :
    (codeAt pc (leBytes32 0x88dffe80#32) ∗ regsOwn rb ∗ ptsTo dataBase .full (leBytes32 v)) ⊢ WpOneStep onExit E pc (fun opc => ⌜opc = some (pc + 4#64)⌝ ∗ regsOwn { rb with x0 := v.zeroExtend 64 } ∗ ptsTo dataBase .full (leBytes32 v)) := by
  refine WpOneStep.step_mem_read hpc (by decide : Arm64.decode 0x88dffe80#32 = some (.ldarStlr .W32 true .x20 .x0)) fun s hrun hpcEq hrb hcr _ hb => ?_
  have hea : s.readReg64 .x20 = dataBase := by rw [← MachineRegs.readReg64_ofState, hrb]; exact hx20
  have huntag : s.untagDataAddr dataBase = dataBase := untagDataAddr_eq_of_lt_2_48 s (by decide)
  have hval : s.mem.readSized .W32 false dataBase = v.zeroExtend 64 := by rw [mem_readSized_zero s.mem dataBase (leBytes32 v) (fun i hi => hb i (by simpa [leBytes32] using hi)) .W32 false (by simp [leBytes32, MemWidth.bytes])]; simp [decodeMemSizedPure, word32OfBytesLE_leBytes32]
  simp only [execInstPure, hea, huntag, show checkRegSPAligned s .x20 = true from rfl, show MemWidth.isAligned .W32 dataBase = true by decide, (by simpa [leBytes32] using hcr : s.mem.canRead dataBase 4 = true), hval, MemWidth.bytes, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  refine ⟨by simpa [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64] using hrun, by simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, hpcEq], ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hof : MachineRegs.ofState (s.writeReg .W32 .x0 (v.zeroExtend 64)).advancePC = (MachineRegs.ofState s).writeReg64 .x0 (((v.zeroExtend 64).truncate 32).zeroExtend 64) := MachineRegs.ofState_writeReg64 s .x0 _
  rw [hof, hrb]; change { rb with x0 := ((v.zeroExtend 64).truncate 32).zeroExtend 64 } = _; congr 1; bv_omega

private theorem step_stlr_w0_x20 {onExit : ProcessOutcome → Prop} {E : Mask} {pc : BitVec 64} {rb : MachineRegs} {oldBs : List (BitVec 8)} (hpc : pc.toNat % 4 = 0) (hx20 : rb.x20 = dataBase) (hx0 : rb.x0 = 42#64) (hlen : oldBs.length = 4) :
    (codeAt pc (leBytes32 0x889ffe80#32) ∗ regsOwn rb ∗ ptsTo dataBase .full oldBs) ⊢ WpOneStep onExit E pc (fun opc => ⌜opc = some (pc + 4#64)⌝ ∗ regsOwn rb ∗ ptsTo dataBase .full (leBytes32 42#32)) := by
  refine WpOneStep.step_mem_write_ptsTo hpc (by decide : Arm64.decode 0x889ffe80#32 = some (.ldarStlr .W32 false .x20 .x0)) (by simp [leBytes32, hlen]) fun s hrun hpcEq hrb hcw => ?_
  have hea : s.readReg64 .x20 = dataBase := by rw [← MachineRegs.readReg64_ofState, hrb]; exact hx20
  have huntag : s.untagDataAddr dataBase = dataBase := untagDataAddr_eq_of_lt_2_48 s (by decide)
  have hval : s.readReg64 .x0 = 42#64 := by rw [← MachineRegs.readReg64_ofState, hrb]; exact hx0
  have hw : s.mem.writeSized .W32 dataBase 42#64 = s.mem.writeBytes dataBase (leBytes32 42#32) := by simpa [encodeMemSizedPure, leBytes32] using mem_writeSized_eq_writeBytes s.mem dataBase .W32 42#64
  simp only [execInstPure, hea, huntag, hval, show checkRegSPAligned s .x20 = true from rfl, show MemWidth.isAligned .W32 dataBase = true by decide, (by simpa [leBytes32] using hcw : s.mem.canWrite dataBase 4 = true), hw, MemWidth.bytes, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  exact ⟨by simpa [CpuState.advancePC, CpuState.storeMem] using hrun, by simp [CpuState.advancePC, CpuState.storeMem, hpcEq], hrb, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem add_stackBelow0 (sp : BitVec 64) (P : SepProp) : P ⊢ (P ∗ StackBelow sp 0) :=
  (Entails.of_eq (sepConj_emp P).symm).trans (sepConj_mono_right P (by unfold StackBelow; exact pure_sepConj_intro_left (Nat.zero_le _) (by rw [ptsToUninit_zero]; exact Entails.refl _)))

private theorem mtWp_bl_concFnSpecAt {onExit : ProcessOutcome → Prop} {pc target : BitVec 64} {word : BitVec 32} {offset : BitVec 64} {spec : CallSpec} (rb : MachineRegs) (cap : Nat) (R : SepProp)
    (hpc : pc.toNat % 4 = 0) (hdec : Arm64.decode word = some (.bl offset)) (htarget : pc + offset = target) (hsp : rb.sp.toNat % 16 = 0) (hcap : spec.sig.stackNeed ≤ cap)
    (hcont : (concMode ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor spec.sig.flavor { rb with x30 := pc + 4#64 } rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗ spec.post (spec.sig.readArgs { rb with x30 := pc + 4#64 }) (spec.sig.readRets rb') ∗ R) ⊢ MtWp onExit Mask.top (pc + 4#64)) :
    (concMode ∗ codeAt pc (leBytes32 word) ∗ ConcFnSpecAt onExit target spec ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre (spec.sig.readArgs { rb with x30 := pc + 4#64 }) ∗ R) ⊢ MtWp onExit Mask.top pc := by
  refine (by sep_perm : _ ⊢ (codeAt pc (leBytes32 word) ∗ regsOwn rb) ∗ _).trans (wpOneStep_bind_some_mtWp (wpOneStep_bl hpc hdec htarget) ?_)
  let rb1 := { rb with x30 := pc + 4#64 }; let K : SepProp := (∃ₛ rb', ⌜CalleeSavedPreservedFor spec.sig.flavor rb1 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb1.sp cap ∗ spec.post (spec.sig.readArgs rb1) (spec.sig.readRets rb') ∗ (concMode ∗ R)) -∗ MtWp onExit Mask.top rb1.x30
  have hElim : ConcFnSpecAt onExit target spec ⊢ (concMode -∗ regsOwn rb1 -∗ StackBelow rb1.sp cap -∗ spec.pre (spec.sig.readArgs rb1) -∗ (concMode ∗ R) -∗ K -∗ MtWp onExit Mask.top target) := by
    unfold ConcFnSpecAt
    have h0 := (pers_elim _).trans ((sepForall_elim (fun rb' : MachineRegs => ∀ₛ (cap' : Nat) (R' : SepProp), ⌜rb'.sp.toNat % 16 = 0 ∧ spec.sig.stackNeed ≤ cap'⌝ -∗ concMode -∗ regsOwn rb' -∗ StackBelow rb'.sp cap' -∗ spec.pre (spec.sig.readArgs rb') -∗ R' -∗ ((∃ₛ rb'', ⌜CalleeSavedPreservedFor spec.sig.flavor rb' rb''⌝ ∗ regsOwn rb'' ∗ StackBelow rb'.sp cap' ∗ spec.post (spec.sig.readArgs rb') (spec.sig.readRets rb'') ∗ R') -∗ MtWp onExit Mask.top rb'.x30) -∗ MtWp onExit Mask.top target) rb1).trans ((sepForall_elim _ cap).trans (sepForall_elim _ (concMode ∗ R))))
    have h1 := (sepConj_mono h0 (pure_intro (P := emp) ⟨hsp, hcap⟩)).trans (sepImp_elim (Entails.refl _)); rwa [sepConj_emp] at h1
  have hK : emp ⊢ K := sepImp_intro (by rw [emp_sepConj]; exact (sepExists_elim fun rb' => Entails.trans (by dsimp only [rb1]; sep_perm) (sepConj_mono_right concMode (sepExists_intro _ rb'))).trans hcont)
  have hdup : concMode ⊢ (concMode ∗ concMode) := by rw [← pers_dup concMode]; exact Entails.refl _
  refine ((by dsimp only [rb1]; rw [emp_sepConj]; sep_cancel : _ ⊢ (ConcFnSpecAt onExit target spec ∗ concMode) ∗ emp ∗ regsOwn rb1 ∗ StackBelow rb1.sp cap ∗ spec.pre (spec.sig.readArgs rb1) ∗ R).trans (sepConj_mono (sepConj_mono hElim hdup) (sepConj_mono_left _ hK))).trans ?_
  refine (by sep_perm : _ ⊢ ((((((concMode -∗ regsOwn rb1 -∗ StackBelow rb1.sp cap -∗ spec.pre (spec.sig.readArgs rb1) -∗ (concMode ∗ R) -∗ K -∗ MtWp onExit Mask.top target) ∗ concMode) ∗ regsOwn rb1) ∗ StackBelow rb1.sp cap) ∗ spec.pre (spec.sig.readArgs rb1)) ∗ (concMode ∗ R)) ∗ K).trans ?_
  exact (sepConj_mono_left _ (sepConj_mono_left _ (sepConj_mono_left _ (sepConj_mono_left _ (sepConj_mono_left _ (sepImp_elim (Entails.refl _))))))).trans <| (sepConj_mono_left _ (sepConj_mono_left _ (sepConj_mono_left _ (sepConj_mono_left _ (sepImp_elim (Entails.refl _)))))).trans <| (sepConj_mono_left _ (sepConj_mono_left _ (sepConj_mono_left _ (sepImp_elim (Entails.refl _))))).trans <| (sepConj_mono_left _ (sepConj_mono_left _ (sepImp_elim (Entails.refl _)))).trans <| (sepConj_mono_left _ (sepImp_elim (Entails.refl _))).trans (sepImp_elim (Entails.refl _))

-- Shared V5 `MidProg`: `addOne(x0) = x0 + 1` (`sym 0` internal, `sym 1` external via `extSound`).
private def addOneWords : List (BitVec 32) := [wAddX0One, wRet]
private def cc11 : CallConv Arm64Loc := aapcs64CallConv 1 1 0 0 false
private def ccTable11 : CallConvTable Arm64Loc := arm64CallConvTableOf [(0, cc11)]
private def sig11 : CallSig := CallSig.c 1 1 0 .sysv
private theorem callConvToCallSig?_cc11 : callConvToCallSig? cc11 0 .sysv = some sig11 := rfl
private theorem ccTable11_lookup0 : ccTable11.lookup 0 = some cc11 := by decide
private def addOneFn : V4Fn := { cc := 0, entry := 0, allocas := [], blocks := [{ params := [.int .w64], ops := [.pure (.const .w64 1#64) [], .pure (.bin .add .w64) [1, 0]], term := .ret [0] }] }
private def addOnePlan : Mem2RegPlan := { fields := [], kept := [], retArities := [], entryAbs := inferEntryAbs addOneFn [] }
private theorem addOne_plan_ok : checkMem2Reg addOneFn addOnePlan = true := by decide
private def addOneSpec : V4CallSpec SepProp := { cc := 0, pre := fun | [.int .w64 _] => emp | _ => ⌜False⌝, post := fun | [.int .w64 x], [.int .w64 r] => ⌜r = x + 1#64⌝ | _, _ => ⌜False⌝ }
private def v5DemoProg : MidProg := { fns := fun s => if s == 0 then some { fn := addOneFn, cc := 0, abPred := fun _ => True } else none }
private def v5DemoExt (a : BitVec 64) : Arm64EnvCtx := { symAddr := fun _ => a, calls := fun s c sp => s = 1 ∧ c = 0 ∧ sp = addOneSpec, callsInd := fun _ _ _ => False, callConvs := ccTable11 }
private theorem addOne_pre_emp (rb : MachineRegs) : (V4CallSpec.toCallSpec sig11 addOneSpec).pre ((V4CallSpec.toCallSpec sig11 addOneSpec).sig.readArgs rb) = emp := rfl
private theorem addOne_pre_cc_emp (rb : MachineRegs) : addOneSpec.pre (readCallConvArgs cc11 rb) = emp := rfl
private theorem addOne_post_eq (rb rb' : MachineRegs) : (V4CallSpec.toCallSpec sig11 addOneSpec).post ((V4CallSpec.toCallSpec sig11 addOneSpec).sig.readArgs rb) ((V4CallSpec.toCallSpec sig11 addOneSpec).sig.readRets rb') = ⌜rb'.x0 = rb.x0 + 1#64⌝ := rfl
private theorem addOne_post_cc_eq (rb rb' : MachineRegs) : addOneSpec.post (readCallConvArgs cc11 rb) (readCallConvRets cc11 rb') = ⌜rb'.x0 = rb.x0 + 1#64⌝ := rfl

private theorem addOne_bufReaches (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tp x : BitVec 64) :
    BufReaches (promoteFn addOneFn addOnePlan) symAddr ab tp (fun out m' => (∃ nrs, out = .ret [.int .w64 (x + 1#64)] nrs) ∧ m' = []) 0 [.int .w64 x] (initRegs addOnePlan) [] := by
  buf_enter; buf_pure 2; buf_ret; exact ⟨⟨[], rfl⟩, rfl⟩

private theorem addOne_bufWitness (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tp : BitVec 64) (args : List Val) :
    addOneSpec.pre args ⊢ BufWitness (promoteFn addOneFn addOnePlan) symAddr ab tp addOneFn.entry args (initRegs addOnePlan) (addOneSpec.post args) := by
  match args with
  | [.int .w64 x] => exact bufWitness_intro (addOne_bufReaches _ ab tp x) (F := emp) (by simp [sepConj_emp]; exact Entails.refl _) (by simp only [interpBufMem_arm64_nil, sepConj_emp, addOneSpec]; exact pure_intro trivial)
  | [] | .int .w8 _ :: _ | .int .w16 _ :: _ | .int .w32 _ :: _ | .v128 _ :: _ | .bool _ :: _ | .int .w64 _ :: _ :: _ => exact pure_elim False.elim

private theorem addOne_lowerConc {onExit : ProcessOutcome → Prop} (entry : BitVec 64) (halign : entry.toNat % 4 = 0) (envCtx : Arm64EnvCtx) :
    Arm64AbiLowerSoundConc onExit entry (codeAt entry (wordsToBytes addOneWords)) envCtx cc11 0 .sysv addOneFn := by
  intro tp rb cap post tailPost _ _; refine ⟨fun _ => 0#64, trivial, ?_⟩
  have hUnf : (allocaRes addOneFn.allocas (fun _ => 0#64) -∗ uninitBupd arm64V4Arch.logic (wpFnConc arm64V4Arch arm64V4ConcLogic .erased envCtx { tlsBase := tp } addOneFn (fun _ => 0#64) (fun r => |={Mask.top,Mask.top}=> (allocaRes addOneFn.allocas (fun _ => 0#64) ∗ post r)) (fun r => |={Mask.top,Mask.top}=> (allocaRes addOneFn.allocas (fun _ => 0#64) ∗ tailPost r)) (fun o _ => onExit o) (readCallConvArgs cc11 rb))) ⊢ uninitBupd arm64V4Arch.logic (|={Mask.top,Mask.top}=> post [.int .w64 (rb.x0 + 1#64)]) := by
    have h0 : (allocaRes addOneFn.allocas (fun _ => 0#64) -∗ uninitBupd arm64V4Arch.logic (wpFnConc arm64V4Arch arm64V4ConcLogic .erased envCtx { tlsBase := tp } addOneFn (fun _ => 0#64) (fun r => |={Mask.top,Mask.top}=> (allocaRes addOneFn.allocas (fun _ => 0#64) ∗ post r)) (fun r => |={Mask.top,Mask.top}=> (allocaRes addOneFn.allocas (fun _ => 0#64) ∗ tailPost r)) (fun o _ => onExit o) (readCallConvArgs cc11 rb))) ⊢
        uninitBupd arm64V4Arch.logic (wpBlockConc arm64V4Arch arm64V4ConcLogic .erased envCtx { tlsBase := tp } addOneFn (fun _ => 0#64) (fun r => |={Mask.top,Mask.top}=> (emp ∗ post r)) (fun r => |={Mask.top,Mask.top}=> (emp ∗ tailPost r)) (fun o _ => onExit o) 0 [.int .w64 rb.x0]) := (Entails.of_eq (sepConj_emp _).symm).trans (sepImp_elim (Entails.refl _))
    refine h0.trans (uninitBupd_mono arm64V4Arch.logic ((wpBlockConc_unfold arm64V4Arch arm64V4ConcLogic .erased envCtx { tlsBase := tp } addOneFn (fun _ => 0#64) _ _ _ 0 _).trans ?_))
    simp only [wpBlockConcStep, addOneFn, arm64V4Arch, arm64V4ConcLogic, wpOpsConc, wpOpConc, wpOp, Op.isAtomic, wpTerm, evalCorePureOp, evalBinOp, BinOp.isDiv, argAt, envGetList, envGet, List.reverse, List.reverseAux, List.map, List.getElem?_cons_zero, List.getElem?_cons_succ, List.getD, Option.getD_some, Val.asInt, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, emp_sepConj]
    have hft : ∀ {P : SepProp}, (|={Mask.top,Mask.top}=> |={Mask.top,Mask.top}=> P) ⊢ |={Mask.top,Mask.top}=> P := fun {P} => fupd_trans P
    change (|={Mask.top,Mask.top}=> (emp ∗ |={Mask.top,Mask.top}=> |={Mask.top,Mask.top}=> |={Mask.top,Mask.top}=> |={Mask.top,Mask.top}=> |={Mask.top,Mask.top}=> |={Mask.top,Mask.top}=> post [.int .w64 (rb.x0 + 1#64)])) ⊢ _
    rw [emp_sepConj]; exact (fupd_mono ((fupd_mono ((fupd_mono ((fupd_mono ((fupd_mono hft).trans hft)).trans hft)).trans hft)).trans hft)).trans hft
  rw [show codeAt entry (wordsToBytes addOneWords) = (codeAt entry (leBytes32 wAddX0One) ∗ codeAt (entry + 4#64) (leBytes32 wRet)) by dsimp only [addOneWords]; rw [codeAt_words_split entry wAddX0One [wRet] (by decide), codeAt_words_split (entry + 4#64) wRet [] (by decide)]; simp only [wordsToBytes, List.flatMap_nil, codeAt_nil, sepConj_emp]]
  refine (Entails.trans (by sep_perm) (sepConj_mono_right concMode (sepConj_mono_left _ hUnf))).trans (mtWp_uninitBupd_elim ?_)
  refine (Entails.trans (by sep_perm) (fupd_frame_r Mask.top Mask.top (post [.int .w64 (rb.x0 + 1#64)]) _)).trans ((fupd_mono ?_).trans MtWp.fupd_left)
  have hAdd := wpOneStep_of_evalPure (onExit := onExit) (E := Mask.top) halign (by decide : Arm64.decode wAddX0One = some (.addSubImm .W64 .ADD .x0 .x0 1#12 false)) (show evalPureInstr? entry (.addSubImm .W64 .ADD .x0 .x0 1#12 false) rb = some (entry + 4#64, { rb with x0 := rb.x0 + 1#64 }) from by dsimp only [evalPureInstr?, evalAddSubImmPure, evalAddSubNoCarry, applyOptPState, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]; simp only [Bool.false_eq_true, ↓reduceIte]; rfl)
  have hRet := wpOneStep_of_evalPure (onExit := onExit) (E := Mask.top) (by bv_omega : (entry + 4#64).toNat % 4 = 0) (by decide : Arm64.decode wRet = some (.ret .x30)) (show evalPureInstr? (entry + 4#64) (.ret .x30) { rb with x0 := rb.x0 + 1#64 } = some (rb.x30, { rb with x0 := rb.x0 + 1#64 }) from rfl)
  refine (by sep_perm : _ ⊢ (codeAt entry (leBytes32 wAddX0One) ∗ regsOwn rb) ∗ _).trans (wpOneStep_bind_some_mtWp hAdd ?_)
  refine (by sep_perm : _ ⊢ (codeAt (entry + 4#64) (leBytes32 wRet) ∗ regsOwn { rb with x0 := rb.x0 + 1#64 }) ∗ _).trans (wpOneStep_bind_some_mtWp hRet ?_)
  have hPres : CalleeSavedPreservedFor .sysv rb { rb with x0 := rb.x0 + 1#64 } := by simp only [CalleeSavedPreservedFor]; repeat first | rfl | constructor
  have hEx : (regsOwn { rb with x0 := rb.x0 + 1#64 } ∗ StackBelow rb.sp cap ∗ post [.int .w64 (rb.x0 + 1#64)]) ⊢ (∃ₛ rb'', ⌜CalleeSavedPreservedFor .sysv rb rb''⌝ ∗ regsOwn rb'' ∗ StackBelow rb.sp cap ∗ (post (readCallConvRets cc11 rb'') ∨ₛ tailPost (readCallConvRets cc11 rb''))) :=
    (pure_sepConj_intro_left hPres (sepConj_mono_right _ (sepConj_mono_right _ (sepOr_intro_left _ _)))).trans (sepExists_intro (fun rb'' => ⌜CalleeSavedPreservedFor .sysv rb rb''⌝ ∗ regsOwn rb'' ∗ StackBelow rb.sp cap ∗ (post (readCallConvRets cc11 rb'') ∨ₛ tailPost (readCallConvRets cc11 rb''))) { rb with x0 := rb.x0 + 1#64 })
  exact (Entails.trans (by sep_perm) (sepConj_mono_right _ hEx)).trans (sepImp_elim (Entails.refl _))

private theorem addOne_concFnSpecAt_buf {onExit : ProcessOutcome → Prop} (entry : BitVec 64) (halign : entry.toNat % 4 = 0) :
    codeAt entry (wordsToBytes addOneWords) ⊢ ConcFnSpecAt onExit entry (V4CallSpec.toCallSpec sig11 addOneSpec) :=
  concFnSpecAt_of_funcIR_buf_conc addOne_plan_ok rfl callConvToCallSig?_cc11 (addOne_lowerConc entry halign (v5DemoExt entry)) addOneSpec fun args ab => addOne_bufWitness _ ab 0#64 args

private theorem v5DemoProg_linkedConc {onExit : ProcessOutcome → Prop} {a : BitVec 64} (ha : a.toNat % 4 = 0) :
    Arm64ProgLinkedConc onExit (codeAt a (wordsToBytes addOneWords)) v5DemoProg (v5DemoExt a) (fun _ => 0) .sysv where
  extSound := fun _ _ cc sig _ _ hExt hCc hSig => by obtain ⟨rfl, rfl, rfl⟩ := hExt; have hCc' : cc = cc11 := Option.some.inj (hCc.symm.trans ccTable11_lookup0); subst hCc'; have hSig' : sig = sig11 := Option.some.inj (hSig.symm.trans callConvToCallSig?_cc11); subst hSig'; exact addOne_concFnSpecAt_buf a ha
  fnLower := fun sym mf cc ctx' _ envCtx hCtx hF hCc _ _ _ _ tp rb cap post tailPost hsp hcap => by
    by_cases hs0 : sym = 0
    · subst hs0; simp only [v5DemoProg, BEq.rfl, ↓reduceIte, Option.some.injEq] at hF; subst hF; have hCc' : cc = cc11 := Option.some.inj (hCc.symm.trans ccTable11_lookup0); subst hCc'
      obtain ⟨ab, hab, hMt⟩ := addOne_lowerConc (onExit := onExit) a ha envCtx tp rb cap post tailPost hsp hcap; exact ⟨ab, hab, (sepConj_mono_right _ (sepConj_mono_left _ hCtx)).trans hMt⟩
    · simp [v5DemoProg, hs0] at hF

private theorem addOne_concFnSpecAt_linked {onExit : ProcessOutcome → Prop} {a : BitVec 64} (ha : a.toNat % 4 = 0) :
    codeAt a (wordsToBytes addOneWords) ⊢ ConcFnSpecAt onExit a (V4CallSpec.toCallSpec sig11 addOneSpec) :=
  concFnSpecAt_of_wpProgCallConc (sym := 0) (tp := 0#64) (v5DemoProg_linkedConc ha) ccTable11_lookup0 callConvToCallSig?_cc11 fun args => by
    match args with
    | [.int .w64 x] => exact wpProgCallConc_of_pureReaches (Pre := addOneSpec.pre [.int .w64 x]) (k := addOneSpec.post [.int .w64 x]) (rets := [.int .w64 (x + 1#64)]) (mf := { fn := addOneFn, cc := 0, abPred := fun _ => True }) addOnePlan rfl rfl addOne_plan_ok rfl (fun ab _ => addOne_bufReaches _ ab 0#64 x) (by change emp ⊢ ⌜x + 1#64 = x + 1#64⌝; exact pure_intro rfl)
    | [] | .int .w8 _ :: _ | .int .w16 _ :: _ | .int .w32 _ :: _ | .v128 _ :: _ | .bool _ :: _ | .int .w64 _ :: _ :: _ => exact pure_elim False.elim

/-! ## Section 1: Sequential V5 → Unified `ProcessRunsTo` (`_init_tp` + `Tpidr-Discard`) -/

private abbrev seqAddOneAddr : BitVec 64 := codeBase + 16#64
private def seqInitTpWords : List (BitVec 32) := [0xd51bd053#32, wBlP12, wMovzX8ExitG, svc0InstrWord] ++ addOneWords
/-- Initial state for Test 1a: `_init_tp` (`MSR TPIDR_EL0, X19`) + `BL addOne` (`X0 = 41`) + `SYS_exit_group`. -/
public def seqInitTpState : Arm64.State := mkV5TestState seqInitTpWords [] ((RegFile.empty.write 0#5 41#64).write 19#5 dataBase)

private def addOneAtom : CodeAtom := { id := { unit := "v5_e2e", idx := 0 }, debugName := "add_one", align := 4, bytes := wordsToBytes addOneWords, relocs := [] }
private def addOneHints : Arm64AtomHints := { frameSize := 0, maxCalleeStack := 0, chunks := [], spills := [], callees := [], blocks := [{ off := 0, insnsLen := 2, entryLocs := [(.x0, 0)], spOff := 0, saved := (cc11.preservedLocs.filter (· != .sp)).map (·, .inReg), retState := .inReg, freeSlots := [] }] }
private theorem addOne_cert1 : checkArm64Atom addOneAtom ccTable11 addOneHints addOneFn = true := by decide +kernel
private def seqAddOnePl : LinkPlacement := { atomAddr := fun _ => seqAddOneAddr }

private theorem addOne_seq_abiCallOk {onExit : ProcessOutcome → Prop} (tp : BitVec 64) :
    AbiCallOk onExit seqAddOneAddr (codeAt seqAddOneAddr (wordsToBytes addOneWords)) { stackNeed := 0, pre := fun rb => tpidrOwn .discarded tp ∗ addOneSpec.pre (readCallConvArgs cc11 rb), post := fun rb rb' => tpidrOwn .discarded tp ∗ addOneSpec.post (readCallConvArgs cc11 rb) (readCallConvRets cc11 rb') } .sysv := by
  have hCode : codeAt seqAddOneAddr (wordsToBytes addOneWords) ⊢ CodeAtomLoaded addOneAtom seqAddOnePl := by
    unfold CodeAtomLoaded; exact (pure_sepConj_intro_left (by decide : codeAtomRealizesSlice addOneAtom seqAddOnePl (wordsToBytes addOneWords) = true) (Entails.refl _)).trans (sepExists_intro (fun bs => ⌜codeAtomRealizesSlice addOneAtom seqAddOnePl bs = true⌝ ∗ codeAt (seqAddOnePl.atomAddr addOneAtom.id) bs) (wordsToBytes addOneWords))
  have hVen : codeAt seqAddOneAddr (wordsToBytes addOneWords) ⊢ AtomVeneersLoaded addOneAtom seqAddOnePl := (sepConj_emp _ ▸ sepConj_elim_right _ emp).trans atomVeneersLoaded_of_noCallRelocs
  have hLow := arm64AtomBridge_abiLowerSoundTermTpidr_syms onExit addOneAtom seqAddOnePl _ ccTable11 cc11 addOneHints addOneFn (v5DemoExt seqAddOneAddr) ccTable11_lookup0 (fun _ h => h) hCode hVen addOne_cert1 (fun _ _ _ _ h => nomatch h) (fun _ h => nomatch h)
  exact abiCallOk_of_abiLowerSoundTermTpidr_withTpidr tp addOneSpec hLow fun args ab => (by sep_cancel : _ ⊢ addOneSpec.pre args ∗ allocaRes addOneFn.allocas ab).trans (wpFnTerm_of_bufWitness addOne_plan_ok rfl (addOne_bufWitness _ ab tp args))

/-- Test 1a (Sequential V5 + `_init_tp` + `Tpidr-Discard`): executes `MSR TPIDR_EL0, X19`, freezes
    `tpidrOwn .full → .discarded`, invokes Cert-1 + Tier-1 V5 `addOne`, and closes to `ProcessRunsTo`. -/
public theorem seq_v5_init_tp_tpidr_discard_processRunsTo :
    ProcessRunsTo Program.pureMem (MtState.ofSingle seqInitTpState) (fun out => out.exitCode = 42#64) (fun _ => False) := by
  have ⟨hrun, hva, hsig, _, hfd1, hfd2⟩ := mkV5TestState_valid seqInitTpWords [] (by decide) (by decide) ((RegFile.empty.write 0#5 41#64).write 19#5 dataBase)
  refine stateBaseWorld_adequacy_single (entryPc := codeBase) hrun rfl hva ?_ hsig rfl ⟨stdioOutFdEntry, hfd1, rfl, rfl⟩ ⟨stdioOutFdEntry, hfd2, rfl, rfl⟩ (hofd := AtomSep.fsOfdValid_setTree (AtomSep.fsOfdValid_initFsState {}) _)
  have hCarve := mkV5TestState_carve seqInitTpWords [] (by decide) (by decide) ((RegFile.empty.write 0#5 41#64).write 19#5 dataBase)
  have hSplit : codeAt codeBase (wordsToBytes seqInitTpWords) ⊢ (codeAt codeBase (leBytes32 0xd51bd053#32) ∗ codeAt (codeBase + 4#64) (leBytes32 wBlP12) ∗ codeAt (codeBase + 8#64) (leBytes32 wMovzX8ExitG) ∗ codeAt (codeBase + 12#64) (leBytes32 svc0InstrWord) ∗ codeAt seqAddOneAddr (wordsToBytes addOneWords)) := by
    dsimp only [seqInitTpWords]; rw [codeAt_words_append codeBase [0xd51bd053#32, wBlP12, wMovzX8ExitG, svc0InstrWord] addOneWords (by decide) (by decide), codeAt_words_split codeBase 0xd51bd053#32 _ (by decide), codeAt_words_split (codeBase + 4#64) wBlP12 _ (by decide), show codeBase + 4#64 + 4#64 = codeBase + 8#64 by decide, codeAt_words_split (codeBase + 8#64) wMovzX8ExitG _ (by decide), show codeBase + 8#64 + 4#64 = codeBase + 12#64 by decide, codeAt_words_split (codeBase + 12#64) svc0InstrWord [] (by decide)]; sep_cancel
  let rb0 := MachineRegs.ofState seqInitTpState
  have hrb0_x0 : rb0.x0 = 41#64 := by decide
  have hrb0_x19 : rb0.readReg64 .x19 = dataBase := by decide
  let ioR : SepProp := stdoutStream (ProcessOutcome.traceStreamBytes .stdout seqInitTpState.trace) ∗ stderrStream (ProcessOutcome.traceStreamBytes .stderr seqInitTpState.trace) ∗ fsEntries .full seqInitTpState.fs.entries
  have hPrep : (singleThreadMode ∗ stateBaseWorld seqInitTpState) ⊢ ((codeAt codeBase (leBytes32 0xd51bd053#32) ∗ regsOwn rb0 ∗ tpidrOwn .full 0#64) ∗ (singleThreadMode ∗ codeAt (codeBase + 4#64) (leBytes32 wBlP12) ∗ codeAt (codeBase + 8#64) (leBytes32 wMovzX8ExitG) ∗ codeAt (codeBase + 12#64) (leBytes32 svc0InstrWord) ∗ codeAt seqAddOneAddr (wordsToBytes addOneWords) ∗ ioR)) := by
    rw [stateBaseWorld_eq]; refine (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hCarve.trans ((sepConj_elim_left _ _).trans hSplit)))))))))))))))).trans (by dsimp only [rb0, ioR]; sep_cancel)
  refine hPrep.trans ((Reaches.frame _ (Reaches.step_msr_tpidr (onExit := fun out => out.exitCode = 42#64) (pc := codeBase) (rb := rb0) (oldTp := 0#64) (rt := .x19) (by decide) (by decide))).to_execAt fun pc1 => ?_)
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hpc1 => ?_; subst hpc1; rw [hrb0_x19]
  refine ExecAt.bupd_left ((Entails.trans (by sep_perm) ((sepConj_mono_left _ (tpidrOwn_persist .full dataBase)).trans (bupd_frame_r _ _))).trans (bupd_mono (by sep_perm))) ?_
  let rb1 := { rb0 with x30 := codeBase + 8#64 }
  refine (by sep_perm : _ ⊢ (codeAt (codeBase + 4#64) (leBytes32 wBlP12) ∗ regsOwn rb0) ∗ _).trans ((Reaches.frame _ (Reaches.step_evalPureInstr (onExit := fun out => out.exitCode = 42#64) (by decide) (by decide : Arm64.decode wBlP12 = some (.bl 12#64)) (show evalPureInstr? (codeBase + 4#64) (.bl 12#64) rb0 = some (seqAddOneAddr, rb1) from by dsimp [evalPureInstr?, rb1, MachineRegs.writeReg64, MachineRegs.writeGpr]; rfl))).to_execAt fun pc2 => ?_)
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hpc2 => ?_; subst hpc2
  have hCall := (AbiCallOk.def_iff.mp (addOne_seq_abiCallOk (onExit := fun out => out.exitCode = 42#64) dataBase)) rb1 0 (by dsimp [rb1, rb0, seqInitTpState, mkV5TestState, MachineRegs.ofState]; decide) (Nat.le_refl 0)
  refine (add_stackBelow0 rb1.sp _).trans (Entails.trans (by dsimp only; rw [addOne_pre_cc_emp, sepConj_emp]; sep_cancel) ((Reaches.frame (singleThreadMode ∗ codeAt (codeBase + 8#64) (leBytes32 wMovzX8ExitG) ∗ codeAt (codeBase + 12#64) (leBytes32 svc0InstrWord) ∗ ioR) hCall).to_execAt fun pc3 => ?_))
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hpc3 => ?_; subst hpc3; rw [sepExists_sepConj_left]; refine sepExists_elim fun rb2 => ?_; rw [sepConj_assoc]; refine pure_sepConj_elim_left fun _ => ?_; dsimp only; rw [addOne_post_cc_eq]
  refine Entails.trans (Q := ⌜rb2.x0 = 42#64⌝ ∗ (codeAt (codeBase + 8#64) (leBytes32 wMovzX8ExitG) ∗ regsOwn rb2) ∗ (singleThreadMode ∗ codeAt (codeBase + 12#64) (leBytes32 svc0InstrWord) ∗ ioR)) (by rw [show rb1.x0 + 1#64 = 42#64 by dsimp only [rb1]; rw [hrb0_x0]; decide]; sep_cancel) (pure_sepConj_elim_left fun hrb2_x0 => ?_)
  let rb3 := { rb2 with x8 := SYS_EXIT_GROUP }
  refine (Reaches.frame _ (Reaches.step_evalPureInstr (onExit := fun out => out.exitCode = 42#64) (by decide) (by decide : Arm64.decode wMovzX8ExitG = some (.moveWide .W64 .MOVZ .x8 94#16 0)) (show evalPureInstr? (codeBase + 8#64) (.moveWide .W64 .MOVZ .x8 94#16 0) rb2 = some (codeBase + 12#64, rb3) from by dsimp [evalPureInstr?, evalMoveWidePure, rb3, SYS_EXIT_GROUP, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]; rfl))).to_execAt fun pc4 => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hpc4 => ?_; subst hpc4
  exact Entails.trans (by dsimp only [ioR]; sep_cancel) (ExecAt.step_sys_exit (by decide) (Or.inr rfl) fun _ _ => by dsimp only [rb3]; rw [hrb2_x0]; decide)

/-! ## Section 2: Concurrent V5 → Unified `ProcessPartialRunsTo` (`Arm64ProgLinkedConc`, `inv`, Cameras) -/

private abbrev concChildPc : BitVec 64 := codeBase + 0x1c#64
private abbrev concAdd1Pc  : BitVec 64 := codeBase + 0x30#64
private def concTwoThreadWords : List (BitVec 32) := [svc0InstrWord, 0xb40000c0#32, 0xb7f80060#32, 0x88dffe80#32, 0x34ffffe0#32, wMovzX8ExitG, svc0InstrWord, 0xd2800520#32, 0x94000004#32, 0x889ffe80#32, 0xd2800ba8#32, svc0InstrWord] ++ addOneWords
private def concTwoThreadRegs : RegFile := ((((RegFile.empty.write 0#5 CLONE_THREAD_REQUIRED).write 1#5 childSp).write 8#5 SYS_CLONE).write 20#5 dataBase)
/-- Initial state for Test 2a: 2-thread `SYS_clone` + V5 `Arm64ProgLinkedConc` (`addOne`) + Iris `inv` + ghost camera. -/
public def concTwoThreadInitState : Arm64.State := mkV5TestState concTwoThreadWords (leBytes32 0#32) concTwoThreadRegs

private def slotInv (γ : GName) : SepProp := ptsTo dataBase .full (leBytes32 0#32) ∨ₛ (ptsTo dataBase .full (leBytes32 42#32) ∗ ghostExclFragNat γ 42)
private instance (γ : GName) : Objective (slotInv γ) := by unfold slotInv; infer_instance
private instance (γ : GName) : SepTimeless (slotInv γ) := by unfold slotInv; infer_instance

/-- Test 2a (End-to-end 2-thread Concurrent V5): spawns a worker thread via `SYS_clone`, invokes
    `addOne` verified through `Arm64ProgLinkedConc` / `prog_link_sound_conc` /
    `concFnSpecAt_of_wpProgCallConc`, synchronizes through `slotInv` + `ghostExclAuthNat` +
    `MtWp.loeb_at`, and closes to unified `ProcessPartialRunsTo`. -/
public theorem conc_v5_prog_link_two_thread_partialRunsTo {oom : MtState → Prop} :
    ProcessPartialRunsTo Program.pureMem (MtState.ofSingle concTwoThreadInitState) (fun out => out.exitCode = 42#64 ∨ out.exitCode = (-Arm64.EAGAIN &&& 0xff#64) ∨ out.exitCode = (-ENOMEM &&& 0xff#64)) oom := by
  let post : ProcessOutcome → Prop := fun out => out.exitCode = 42#64 ∨ out.exitCode = (-Arm64.EAGAIN &&& 0xff#64) ∨ out.exitCode = (-ENOMEM &&& 0xff#64)
  have ⟨hrun, hva, hsig, _, hfd1, hfd2⟩ := mkV5TestState_valid concTwoThreadWords (leBytes32 0#32) (by decide) (by decide) concTwoThreadRegs
  refine mt_adequacy_stateBase (onExit := post) (oom := oom) hrun hva hsig ?_ rfl ⟨stdioOutFdEntry, hfd1, rfl, rfl⟩ ⟨stdioOutFdEntry, hfd2, rfl, rfl⟩ (hofd := AtomSep.fsOfdValid_setTree (AtomSep.fsOfdValid_initFsState {}) _)
  rw [stateBaseWorldConc_eq]; have hCarve := mkV5TestState_carve concTwoThreadWords (leBytes32 0#32) (by decide) (by decide) concTwoThreadRegs
  let nsSlot := Namespace.left Namespace.root; let cAll := codeAt codeBase (wordsToBytes concTwoThreadWords)
  have hDupC : cAll ⊢ (cAll ∗ cAll) := by rw [← pers_dup cAll]; exact Entails.refl _
  have hAt : ∀ (i : Nat) (hi : i < concTwoThreadWords.length) (pc : BitVec 64) (w : BitVec 32), codeBase + BitVec.ofNat 64 (4 * i) = pc → concTwoThreadWords[i]'hi = w → cAll ⊢ codeAt pc (leBytes32 w) := by intro i hi pc w hpc hw; subst hpc; subst hw; exact codeAt_words_get codeBase concTwoThreadWords (by decide) i hi
  have hStepC : ∀ (i : Nat) (hi : i < concTwoThreadWords.length) (pc nextPc : BitVec 64) (w : BitVec 32) (rb rb' : MachineRegs) (F : SepProp), codeBase + BitVec.ofNat 64 (4 * i) = pc → concTwoThreadWords[i]'hi = w → ((codeAt pc (leBytes32 w) ∗ regsOwn rb) ⊢ WpOneStep post Mask.top pc (fun opc => ⌜opc = some nextPc⌝ ∗ regsOwn rb')) → ((regsOwn rb' ∗ cAll ∗ F) ⊢ MtWp post Mask.top nextPc) → ((cAll ∗ regsOwn rb ∗ F) ⊢ MtWp post Mask.top pc) :=
    fun i hi pc nextPc w rb rb' F hpc hw hs hc => (Entails.trans (by sep_perm : (cAll ∗ regsOwn rb ∗ F) ⊢ (cAll ∗ (regsOwn rb ∗ F))) (sepConj_mono_left _ (hDupC.trans (sepConj_mono_left _ (hAt i hi pc w hpc hw))))).trans ((by sep_perm : ((codeAt pc (leBytes32 w) ∗ cAll) ∗ (regsOwn rb ∗ F)) ⊢ (codeAt pc (leBytes32 w) ∗ regsOwn rb) ∗ (cAll ∗ F)).trans (wpOneStep_bind_some_mtWp hs ((by sep_perm : (regsOwn rb' ∗ (cAll ∗ F)) ⊢ (regsOwn rb' ∗ cAll ∗ F)).trans hc)))
  have hAdd1Spec : cAll ⊢ ConcFnSpecAt post concAdd1Pc (V4CallSpec.toCallSpec sig11 addOneSpec) := by
    rw [show cAll = (codeAt codeBase (wordsToBytes (concTwoThreadWords.take 12)) ∗ codeAt concAdd1Pc (wordsToBytes addOneWords)) by dsimp only [cAll, concTwoThreadWords]; rw [codeAt_words_append codeBase _ addOneWords (by decide) (by decide)]; rfl]
    exact (sepConj_elim_right _ _).trans (addOne_concFnSpecAt_linked (by decide))
  let rb0 := MachineRegs.ofState concTwoThreadInitState
  have hrb0_x0 : rb0.x0 = CLONE_THREAD_REQUIRED := by decide
  have hrb0_x1 : rb0.x1 = childSp := by decide
  have hrb0_x8 : rb0.x8 = SYS_CLONE := by decide
  have hrb0_x20 : rb0.x20 = dataBase := by decide
  let childRb : MachineRegs := { rb0 with x0 := 0#64, sp := if rb0.x1 == 0#64 then rb0.sp else rb0.x1 }
  have hChildSp : childRb.sp = childSp := by dsimp only [childRb]; rw [hrb0_x1]; decide
  let ioR := stdoutStream (ProcessOutcome.traceStreamBytes .stdout concTwoThreadInitState.trace) ∗ stderrStream (ProcessOutcome.traceStreamBytes .stderr concTwoThreadInitState.trace) ∗ fsEntries .full concTwoThreadInitState.fs.entries
  ipm enter as [pers hconc, hst, pers _hmain, hreg, pers htp, _hbrk, _hphys, _hfdc, _hva, _hsiga, hsas, hsm, _hsp, hout, herr, hfs, hpool]
  ipm have [pers hcAll, hslot] consuming hpool by hCarve
  ipm update exists γ, [hauth, hfrag] by ghostExclAuthNat_alloc 0
  ipm have hs0 consuming hslot by sepOr_intro_left (ptsTo dataBase .full (leBytes32 0#32)) (ptsTo dataBase .full (leBytes32 42#32) ∗ ghostExclFragNat γ 42)
  ipm have mod pers hinv consuming hs0 by ipm_inv_alloc_now nsSlot (slotInv γ)
  ipm goal apply by fupd_intro Mask.top _
  have hChildWp : (concMode ∗ (isMainThread -∗ ⌜False⌝) ∗ inv nsSlot.mask (slotInv γ) ∗ cAll ∗ regsOwn childRb ∗ ghostExclAuthNat γ 0 ∗ ghostExclFragNat γ 0) ⊢ MtWp post Mask.top (codeBase + 4#64) := by
    refine (by sep_perm : _ ⊢ cAll ∗ regsOwn childRb ∗ _).trans (hStepC 1 (by decide) (codeBase + 4#64) concChildPc 0xb40000c0#32 childRb childRb _ (by decide) (by decide) (wpOneStep_of_evalPure (by decide) (by decide : Arm64.decode 0xb40000c0#32 = some (.cbz .W64 false .x0 24#64)) (by dsimp [evalPureInstr?, childRb, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr]; rfl)) ?_)
    let rbC1 := { childRb with x0 := 41#64 }
    refine (by sep_perm : _ ⊢ cAll ∗ regsOwn childRb ∗ _).trans (hStepC 7 (by decide) concChildPc (concChildPc + 4#64) 0xd2800520#32 childRb rbC1 _ (by decide) (by decide) (wpOneStep_of_evalPure (by decide) (by decide : Arm64.decode 0xd2800520#32 = some (.moveWide .W64 .MOVZ .x0 41#16 0)) (by dsimp [evalPureInstr?, evalMoveWidePure, rbC1, childRb, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]; rfl)) ?_)
    refine (Entails.trans (by sep_perm) (sepConj_mono_left _ (hDupC.trans (sepConj_mono (hAt 8 (by decide) (concChildPc + 4#64) 0x94000004#32 (by decide) (by decide)) (hDupC.trans (sepConj_mono_left _ hAdd1Spec)))))).trans ?_
    refine (add_stackBelow0 rbC1.sp _).trans (Entails.trans (by rw [addOne_pre_emp, emp_sepConj]; sep_cancel) (mtWp_bl_concFnSpecAt (target := concAdd1Pc) (spec := V4CallSpec.toCallSpec sig11 addOneSpec) rbC1 0 ((isMainThread -∗ ⌜False⌝) ∗ inv nsSlot.mask (slotInv γ) ∗ cAll ∗ ghostExclAuthNat γ 0 ∗ ghostExclFragNat γ 0) (by decide) (by decide : Arm64.decode 0x94000004#32 = some (.bl 16#64)) (by decide) (by dsimp [rbC1]; rw [hChildSp]; decide) (Nat.le_refl 0) ?_))
    rw [show concChildPc + 4#64 + 4#64 = concChildPc + 8#64 by decide, sepExists_sepConj_right]; refine sepExists_elim fun rbC2 => ?_; rw [addOne_post_eq]; dsimp only [rbC1]; rw [show (41#64 : BitVec 64) + 1#64 = 42#64 by decide]
    refine Entails.trans (Q := ⌜CalleeSavedPreservedFor .sysv { rbC1 with x30 := concChildPc + 8#64 } rbC2 ∧ rbC2.x0 = 42#64⌝ ∗ inv nsSlot.mask (slotInv γ) ∗ regsOwn rbC2 ∗ cAll ∗ ghostExclAuthNat γ 0 ∗ ghostExclFragNat γ 0 ∗ (isMainThread -∗ ⌜False⌝)) (by rw [← pure_sepConj_pure]; dsimp only [rbC1]; sep_cancel) (pure_sepConj_elim_left fun ⟨hPres, hx0⟩ => ?_)
    have hC2_x20 : rbC2.x20 = dataBase := hPres.x20_eq.trans hrb0_x20
    refine (Entails.trans (by sep_perm : _ ⊢ (ghostExclAuthNat γ 0 ∗ ghostExclFragNat γ 0) ∗ (inv nsSlot.mask (slotInv γ) ∗ regsOwn rbC2 ∗ cAll ∗ (isMainThread -∗ ⌜False⌝))) ((sepConj_mono_left _ (ghostExclAuthNat_update γ 0 0 42)).trans (bupd_frame_r _ _))).trans ((bupd_mono ?_).trans MtWp.bupd_left)
    refine (Entails.trans (by sep_perm) (sepConj_mono_left _ (hDupC.trans (sepConj_mono_left _ (hAt 9 (by decide) (concChildPc + 8#64) 0x889ffe80#32 (by decide) (by decide)))))).trans ?_
    have hStlr : (slotInv γ ∗ (codeAt (concChildPc + 8#64) (leBytes32 0x889ffe80#32) ∗ regsOwn rbC2 ∗ ghostExclFragNat γ 42 ∗ cAll ∗ (isMainThread -∗ ⌜False⌝))) ⊢ WpOneStep post (Mask.diff Mask.top nsSlot.mask) (concChildPc + 8#64) (fun opc => slotInv γ ∗ (⌜opc = some (concChildPc + 12#64)⌝ ∗ regsOwn rbC2 ∗ cAll ∗ (isMainThread -∗ ⌜False⌝))) := by
      unfold slotInv; rw [sepOr_sepConj_left]
      have hBr : ∀ (oldBs : List (BitVec 8)) (F : SepProp), oldBs.length = 4 → (codeAt (concChildPc + 8#64) (leBytes32 0x889ffe80#32) ∗ regsOwn rbC2 ∗ ptsTo dataBase .full oldBs ∗ ghostExclFragNat γ 42 ∗ cAll ∗ (isMainThread -∗ ⌜False⌝) ∗ F) ⊢ WpOneStep post (Mask.diff Mask.top nsSlot.mask) (concChildPc + 8#64) (fun opc => (ptsTo dataBase .full (leBytes32 0#32) ∨ₛ (ptsTo dataBase .full (leBytes32 42#32) ∗ ghostExclFragNat γ 42)) ∗ (⌜opc = some (concChildPc + 12#64)⌝ ∗ regsOwn rbC2 ∗ cAll ∗ (isMainThread -∗ ⌜False⌝))) :=
        fun oldBs F hlen => ((by sep_perm : _ ⊢ (codeAt (concChildPc + 8#64) (leBytes32 0x889ffe80#32) ∗ regsOwn rbC2 ∗ ptsTo dataBase .full oldBs) ∗ (ghostExclFragNat γ 42 ∗ cAll ∗ (isMainThread -∗ ⌜False⌝) ∗ F)).trans ((sepConj_mono_left _ (step_stlr_w0_x20 (pc := concChildPc + 8#64) (by decide) hC2_x20 hx0 hlen)).trans (WpOneStep.frame_r _))).trans (WpOneStep.mono fun opc => by rw [show concChildPc + 8#64 + 4#64 = concChildPc + 12#64 by decide]; exact (by sep_cancel : _ ⊢ (ptsTo dataBase .full (leBytes32 42#32) ∗ ghostExclFragNat γ 42) ∗ _).trans (sepConj_mono_left _ (sepOr_intro_right _ _)))
      refine sepOr_elim ?_ ?_
      · refine Entails.trans ?_ (hBr (leBytes32 0#32) emp (by simp [leBytes32])); rw [← sepConj_emp (ptsTo dataBase .full (leBytes32 0#32))]; sep_perm
      · exact Entails.trans (by sep_perm) (hBr (leBytes32 42#32) (ghostExclFragNat γ 42) (by simp [leBytes32]))
    refine (by sep_cancel : _ ⊢ inv nsSlot.mask (slotInv γ) ∗ _).trans (mtWp_inv_open_timeless nsSlot.sub_top hStlr fun opc => pure_sepConj_elim_left fun hopc => ?_); subst hopc
    refine (by sep_perm : _ ⊢ cAll ∗ regsOwn rbC2 ∗ _).trans (hStepC 10 (by decide) (concChildPc + 12#64) (concChildPc + 16#64) 0xd2800ba8#32 rbC2 { rbC2 with x8 := SYS_EXIT } _ (by decide) (by decide) (wpOneStep_of_evalPure (by decide) (by decide : Arm64.decode 0xd2800ba8#32 = some (.moveWide .W64 .MOVZ .x8 93#16 0)) (by dsimp [evalPureInstr?, evalMoveWidePure, SYS_EXIT]; rfl)) ?_)
    exact (Entails.trans (by sep_perm) (sepConj_mono_left _ (hAt 11 (by decide) (concChildPc + 16#64) svc0InstrWord (by decide) (by decide)))).trans (((by sep_perm : _ ⊢ (isMainThread -∗ ⌜False⌝) ∗ codeAt (concChildPc + 16#64) (leBytes32 svc0InstrWord) ∗ regsOwn { rbC2 with x8 := SYS_EXIT }).trans (WpOneStep.step_exit_thread (by decide) rfl)).trans ((WpOneStep.mono fun opc => by cases opc with | none => exact pure_elim fun _ => Entails.refl _ | some _ => exact pure_elim fun h => nomatch h).trans WpOneStep.to_mtWp))
  ipm goal apply by ipm_mtWp_step_some (nextPc := codeBase + 4#64) (P' := tpidrOwn .discarded 0#64 ∗ sigAltStackOwn {} ∗ sigMaskOwn 0#64 ∗ ((∃ₛ childTid : Tid, ⌜2 ≤ childTid ∧ childTid < Arm64.Process.PID_MAX_LIMIT⌝ ∗ multiThreaded ∗ regsOwn { rb0 with x0 := BitVec.ofNat 64 childTid }) ∨ₛ (∃ₛ err : BitVec 64, ⌜err = -Arm64.EAGAIN ∨ err = -ENOMEM⌝ ∗ spawnGate ∗ regsOwn { rb0 with x0 := err })))
  ipm goal split left [hst, hreg, hsas, hsm, hauth, hfrag]
  · ipm goal apply by WpOneStep.step_clone (onExit := post) (E := Mask.top) (pc := codeBase) (rb := rb0) (dq := .discarded) (tp := 0#64) (sas := {}) (sm := 0#64) (by decide) hrb0_x8 (by rw [hrb0_x0]; decide) (by rw [hrb0_x0]; decide) (by rw [hrb0_x0]; decide) (by rw [hrb0_x0]; decide)
    ipm goal split left []; · ipm goal apply by hAt 0 (by decide) codeBase svc0InstrWord (by decide) (by decide); ipm goal exact hcAll
    ipm goal split left [hreg]; · ipm goal exact hreg
    ipm goal split left []; · ipm goal exact htp
    ipm goal split left [hsas]; · ipm goal exact hsas
    ipm goal split left [hsm]; · ipm goal exact hsm
    ipm goal split left [hst]; · ipm goal apply by singleThread_to_spawnGate; ipm goal exact hst
    ipm intro childTid; ipm intro [pure hlo, _hneq]
    have hNotMain : emp ⊢ atThread childTid (isMainThread -∗ ⌜False⌝) := by rw [atThread_sepImp, atThread_isMainThread, atThread_pure]; exact sepImp_intro (pure_sepConj_elim_right fun heq => by dsimp [Arm64.Process.Tid, mainTid] at hlo heq; omega)
    have hWorkerAt : (concMode ∗ atThread childTid (isMainThread -∗ ⌜False⌝) ∗ inv nsSlot.mask (slotInv γ) ∗ cAll ∗ ghostExclAuthNat γ 0 ∗ ghostExclFragNat γ 0) ⊢ atThread childTid ((multiThreaded ∗ regsOwn childRb ∗ tpidrOwn .discarded (if (rb0.x0 &&& CLONE_SETTLS) != 0#64 then rb0.x3 else 0#64) ∗ sigAltStackOwn {} ∗ sigMaskOwn 0#64 ∗ sigPendingOwn 0#64) -∗ MtWp post Mask.top (codeBase + 4#64)) := by simpa only [atThread_sepConj, Objective.atThread_eq] using atThread_mono (t := childTid) (sepImp_intro ((by sep_cancel : ((concMode ∗ (isMainThread -∗ ⌜False⌝) ∗ inv nsSlot.mask (slotInv γ) ∗ cAll ∗ ghostExclAuthNat γ 0 ∗ ghostExclFragNat γ 0) ∗ _) ⊢ _).trans hChildWp))
    ipm have hnm by hNotMain; ipm goal apply by hWorkerAt; ipm frame
  refine EnvsEntails.later_intro_env ?_; ipm intro [_htp, _hsas, _hsm, hres]
  ipm have (exists childTid, [pure hB, pers _hmt, hreg] | exists err, [pure herr, _hsg, hreg]) from hyp hres
  · obtain ⟨hlo, hhi⟩ := hB; dsimp only [Arm64.Process.Tid, Arm64.Process.PID_MAX_LIMIT] at hlo hhi; let rbP := { rb0 with x0 := BitVec.ofNat 64 childTid }
    have hne0 : (rbP.readReg .W64 .x0 == 0#64) = false := by change (BitVec.ofNat 64 childTid == 0#64) = false; rw [beq_eq_false_iff_ne]; intro h; have h0 := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hhi (by decide))] at h0; dsimp [Arm64.Process.Tid] at h0; omega
    have hbit63 : (rbP.readReg64 .x0).getLsbD 63 = false := by change (BitVec.ofNat 64 childTid).getLsbD 63 = false; rw [BitVec.getLsbD_ofNat]; exact Nat.testBit_lt_two_pow (Nat.lt_trans hhi (by decide))
    have hParentRest : (inv nsSlot.mask (slotInv γ) ∗ cAll ∗ regsOwn rbP ∗ ioR) ⊢ MtWp post Mask.top (codeBase + 4#64) := by
      refine (by sep_perm : _ ⊢ cAll ∗ regsOwn rbP ∗ _).trans (hStepC 1 (by decide) (codeBase + 4#64) (codeBase + 8#64) 0xb40000c0#32 rbP rbP _ (by decide) (by decide) (wpOneStep_of_evalPure (by decide) (by decide : Arm64.decode 0xb40000c0#32 = some (.cbz .W64 false .x0 24#64)) (by dsimp [evalPureInstr?]; rw [hne0]; rfl)) ?_)
      refine (by sep_perm : _ ⊢ cAll ∗ regsOwn rbP ∗ _).trans (hStepC 2 (by decide) (codeBase + 8#64) (codeBase + 12#64) 0xb7f80060#32 rbP rbP _ (by decide) (by decide) (wpOneStep_of_evalPure (by decide) (by decide : Arm64.decode 0xb7f80060#32 = some (.tbz .W64 true .x0 63 12#64)) (by dsimp [evalPureInstr?]; rw [hbit63]; rfl)) ?_)
      let loopP : SepProp := inv nsSlot.mask (slotInv γ) ∗ cAll ∗ ioR ∗ ∃ₛ v0 : BitVec 64, regsOwn { rbP with x0 := v0 }
      have hLoop : loopP ⊢ MtWp post Mask.top (codeBase + 12#64) := by
        refine MtWp.loeb_at (sepImp_intro ?_); dsimp only [loopP]
        refine (by sep_perm : _ ⊢ ((▷ (loopP -∗ MtWp post Mask.top (codeBase + 12#64))) ∗ inv nsSlot.mask (slotInv γ) ∗ cAll ∗ ioR ∗ ∃ₛ v0 : BitVec 64, regsOwn { rbP with x0 := v0 })).trans ?_
        rw [sepExists_sepConj_right, sepExists_sepConj_right, sepExists_sepConj_right, sepExists_sepConj_right]; refine sepExists_elim fun v0 => ?_; let rbL := { rbP with x0 := v0 }
        have hLdar : (slotInv γ ∗ (codeAt (codeBase + 12#64) (leBytes32 0x88dffe80#32) ∗ regsOwn rbL ∗ (▷ (loopP -∗ MtWp post Mask.top (codeBase + 12#64))) ∗ inv nsSlot.mask (slotInv γ) ∗ cAll ∗ ioR)) ⊢ WpOneStep post (Mask.diff Mask.top nsSlot.mask) (codeBase + 12#64) (fun opc => slotInv γ ∗ (⌜opc = some (codeBase + 16#64)⌝ ∗ (regsOwn { rbL with x0 := 0#64 } ∨ₛ regsOwn { rbL with x0 := 42#64 }) ∗ (loopP -∗ MtWp post Mask.top (codeBase + 12#64)) ∗ inv nsSlot.mask (slotInv γ) ∗ cAll ∗ ioR)) := by
          change ((ptsTo dataBase .full (leBytes32 0#32) ∨ₛ (ptsTo dataBase .full (leBytes32 42#32) ∗ ghostExclFragNat γ 42)) ∗ _) ⊢ _; rw [sepOr_sepConj_left]; refine sepOr_elim ?_ ?_
          · exact ((by sep_perm : _ ⊢ ((codeAt (codeBase + 12#64) (leBytes32 0x88dffe80#32) ∗ regsOwn rbL ∗ ptsTo dataBase .full (leBytes32 0#32)) ∗ (inv nsSlot.mask (slotInv γ) ∗ cAll ∗ ioR)) ∗ (▷ (loopP -∗ MtWp post Mask.top (codeBase + 12#64)))).trans ((sepConj_mono_left _ ((sepConj_mono_left _ (step_ldar_w0_x20 (pc := codeBase + 12#64) (rb := rbL) (by decide) hrb0_x20)).trans (WpOneStep.frame_r _))).trans (WpOneStep.later_frame _))).trans (WpOneStep.mono fun opc => by rw [show codeBase + 12#64 + 4#64 = codeBase + 16#64 by decide, show (0#32 : BitVec 32).zeroExtend 64 = 0#64 by decide]; exact Entails.trans (by sep_perm) (sepConj_mono (sepOr_intro_left _ _) (sepConj_mono_right _ (sepConj_mono_left _ (sepOr_intro_left _ _)))))
          · exact ((by sep_perm : _ ⊢ ((codeAt (codeBase + 12#64) (leBytes32 0x88dffe80#32) ∗ regsOwn rbL ∗ ptsTo dataBase .full (leBytes32 42#32)) ∗ (ghostExclFragNat γ 42 ∗ inv nsSlot.mask (slotInv γ) ∗ cAll ∗ ioR)) ∗ (▷ (loopP -∗ MtWp post Mask.top (codeBase + 12#64)))).trans ((sepConj_mono_left _ ((sepConj_mono_left _ (step_ldar_w0_x20 (pc := codeBase + 12#64) (rb := rbL) (by decide) hrb0_x20)).trans (WpOneStep.frame_r _))).trans (WpOneStep.later_frame _))).trans (WpOneStep.mono fun opc => by rw [show codeBase + 12#64 + 4#64 = codeBase + 16#64 by decide, show (42#32 : BitVec 32).zeroExtend 64 = 42#64 by decide]; exact Entails.trans (by sep_perm) (sepConj_mono (sepOr_intro_right _ _) (sepConj_mono_right _ (sepConj_mono_left _ (sepOr_intro_right _ _)))))
        have hDupI : inv nsSlot.mask (slotInv γ) ⊢ (inv nsSlot.mask (slotInv γ) ∗ inv nsSlot.mask (slotInv γ)) := by rw [← pers_dup _]; exact Entails.refl _
        refine (Entails.trans (by sep_perm : _ ⊢ (inv nsSlot.mask (slotInv γ) ∗ cAll) ∗ ((▷ (loopP -∗ MtWp post Mask.top (codeBase + 12#64))) ∗ regsOwn rbL ∗ ioR)) (sepConj_mono_left _ (sepConj_mono hDupI (hDupC.trans (sepConj_mono_left _ (hAt 3 (by decide) (codeBase + 12#64) 0x88dffe80#32 (by decide) (by decide))))))).trans ?_
        refine (by sep_perm : _ ⊢ inv nsSlot.mask (slotInv γ) ∗ (codeAt (codeBase + 12#64) (leBytes32 0x88dffe80#32) ∗ regsOwn rbL ∗ (▷ (loopP -∗ MtWp post Mask.top (codeBase + 12#64))) ∗ inv nsSlot.mask (slotInv γ) ∗ cAll ∗ ioR)).trans (mtWp_inv_open_timeless nsSlot.sub_top hLdar fun opc => pure_sepConj_elim_left fun hopc => ?_); subst hopc
        refine (by sep_perm : _ ⊢ (regsOwn { rbL with x0 := 0#64 } ∨ₛ regsOwn { rbL with x0 := 42#64 }) ∗ _).trans ?_; rw [sepOr_sepConj_left]; refine sepOr_elim ?_ ?_
        · refine (by sep_perm : _ ⊢ cAll ∗ regsOwn { rbL with x0 := 0#64 } ∗ _).trans (hStepC 4 (by decide) (codeBase + 16#64) (codeBase + 12#64) 0x34ffffe0#32 { rbL with x0 := 0#64 } { rbL with x0 := 0#64 } _ (by decide) (by decide) (wpOneStep_of_evalPure (by decide) (by decide : Arm64.decode 0x34ffffe0#32 = some (.cbz .W32 false .x0 (-4#64))) (by dsimp [evalPureInstr?, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr]; rfl)) ?_)
          exact Entails.trans (Q := (loopP -∗ MtWp post Mask.top (codeBase + 12#64)) ∗ loopP) (by dsimp only [loopP]; exact Entails.trans (by sep_perm : _ ⊢ (loopP -∗ MtWp post Mask.top (codeBase + 12#64)) ∗ inv nsSlot.mask (slotInv γ) ∗ cAll ∗ ioR ∗ regsOwn { rbP with x0 := 0#64 }) (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepExists_intro (fun v0 => regsOwn { rbP with x0 := v0 }) 0#64)))))) (sepImp_elim (Entails.refl _))
        · refine (by sep_perm : _ ⊢ cAll ∗ regsOwn { rbL with x0 := 42#64 } ∗ _).trans (hStepC 4 (by decide) (codeBase + 16#64) (codeBase + 20#64) 0x34ffffe0#32 { rbL with x0 := 42#64 } { rbL with x0 := 42#64 } _ (by decide) (by decide) (wpOneStep_of_evalPure (by decide) (by decide : Arm64.decode 0x34ffffe0#32 = some (.cbz .W32 false .x0 (-4#64))) (by dsimp [evalPureInstr?, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr]; rfl)) ?_)
          exact (Entails.trans (by sep_perm) (sepConj_mono_left _ (hDupC.trans (sepConj_mono (hAt 5 (by decide) (codeBase + 20#64) wMovzX8ExitG (by decide) (by decide)) (hAt 6 (by decide) (codeBase + 24#64) svc0InstrWord (by decide) (by decide)))))).trans (Entails.trans (by dsimp only [ioR]; rw [show codeBase + 24#64 = codeBase + 20#64 + 4#64 by decide]; sep_cancel) (mtWp_exit_group_seq (pc := codeBase + 20#64) (by decide) fun _ _ => Or.inl (by dsimp only; decide)))
      exact (Entails.trans (by dsimp only [loopP, ioR]; sep_perm) (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepExists_intro _ rbP.x0))))).trans hLoop
    ipm goal apply by hParentRest; dsimp only [ioR]; ipm frame
  · let rbE := { rb0 with x0 := err }
    have hne0 : (rbE.readReg .W64 .x0 == 0#64) = false := by rcases herr with rfl | rfl <;> decide
    have hbit63 : (rbE.readReg64 .x0).getLsbD 63 = true := by rcases herr with rfl | rfl <;> decide
    have hOom : (cAll ∗ regsOwn rbE ∗ ioR) ⊢ MtWp post Mask.top (codeBase + 4#64) := by
      refine (by sep_perm : _ ⊢ cAll ∗ regsOwn rbE ∗ _).trans (hStepC 1 (by decide) (codeBase + 4#64) (codeBase + 8#64) 0xb40000c0#32 rbE rbE _ (by decide) (by decide) (wpOneStep_of_evalPure (by decide) (by decide : Arm64.decode 0xb40000c0#32 = some (.cbz .W64 false .x0 24#64)) (by dsimp [evalPureInstr?]; rw [hne0]; rfl)) ?_)
      refine (by sep_perm : _ ⊢ cAll ∗ regsOwn rbE ∗ _).trans (hStepC 2 (by decide) (codeBase + 8#64) (codeBase + 20#64) 0xb7f80060#32 rbE rbE _ (by decide) (by decide) (wpOneStep_of_evalPure (by decide) (by decide : Arm64.decode 0xb7f80060#32 = some (.tbz .W64 true .x0 63 12#64)) (by dsimp [evalPureInstr?]; rw [hbit63]; rfl)) ?_)
      exact (Entails.trans (by sep_perm) (sepConj_mono_left _ (hDupC.trans (sepConj_mono (hAt 5 (by decide) (codeBase + 20#64) wMovzX8ExitG (by decide) (by decide)) (hAt 6 (by decide) (codeBase + 24#64) svc0InstrWord (by decide) (by decide)))))).trans (Entails.trans (by dsimp only [ioR]; rw [show codeBase + 24#64 = codeBase + 20#64 + 4#64 by decide]; sep_cancel) (mtWp_exit_group_seq (pc := codeBase + 20#64) (by decide) fun _ _ => by rcases herr with rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)))
    ipm goal apply by hOom; dsimp only [ioR]; ipm frame

/-! ## Section 3: Commuting Square & Tier-1 Concurrent Lifting -/

/-- Initial state for Tests 3a–3c (`BL addOne; MOVZ X8, #94; SVC #0` with `X0 = 41`). -/
public def callAddOneInitState : Arm64.State := mkV5TestState ([wBlP12, wMovzX8ExitG, svc0InstrWord] ++ addOneWords) [] (RegFile.empty.write 0#5 41#64)

private theorem call_concFnSpecAt_exit_partialRunsTo {oom : MtState → Prop} (hSpec : codeAt (codeBase + 12#64) (wordsToBytes addOneWords) ⊢ ConcFnSpecAt (fun out => out.exitCode = 42#64) (codeBase + 12#64) (V4CallSpec.toCallSpec sig11 addOneSpec)) :
    ProcessPartialRunsTo Program.pureMem (MtState.ofSingle callAddOneInitState) (fun out => out.exitCode = 42#64) oom := by
  let allWs := [wBlP12, wMovzX8ExitG, svc0InstrWord] ++ addOneWords
  have ⟨hrun, hva, hsig, _, hfd1, hfd2⟩ := mkV5TestState_valid allWs [] (by decide) (by decide) (RegFile.empty.write 0#5 41#64)
  refine mt_adequacy_stateBase (onExit := fun out => out.exitCode = 42#64) (oom := oom) hrun hva hsig ?_ rfl ⟨stdioOutFdEntry, hfd1, rfl, rfl⟩ ⟨stdioOutFdEntry, hfd2, rfl, rfl⟩ (hofd := AtomSep.fsOfdValid_setTree (AtomSep.fsOfdValid_initFsState {}) _)
  change _ ⊢ |={Mask.top,Mask.top}=> MtWp _ _ codeBase; have hCarve := mkV5TestState_carve allWs [] (by decide) (by decide) (RegFile.empty.write 0#5 41#64)
  have hCode : codeAt codeBase (wordsToBytes allWs) ⊢ (codeAt codeBase (leBytes32 wBlP12) ∗ codeAt (codeBase + 4#64) (leBytes32 wMovzX8ExitG) ∗ codeAt (codeBase + 8#64) (leBytes32 svc0InstrWord) ∗ ConcFnSpecAt (fun out => out.exitCode = 42#64) (codeBase + 12#64) (V4CallSpec.toCallSpec sig11 addOneSpec)) := by
    dsimp only [allWs]; rw [codeAt_words_append codeBase [wBlP12, wMovzX8ExitG, svc0InstrWord] addOneWords (by decide) (by decide), codeAt_words_split codeBase wBlP12 _ (by decide), codeAt_words_split (codeBase + 4#64) wMovzX8ExitG _ (by decide), show codeBase + 4#64 + 4#64 = codeBase + 8#64 by decide, codeAt_words_split (codeBase + 8#64) svc0InstrWord [] (by decide)]
    exact Entails.trans (by sep_cancel) (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hSpec)))
  let rb0 := MachineRegs.ofState callAddOneInitState; have hrb0_x0 : rb0.x0 = 41#64 := by decide
  let ioR : SepProp := stdoutStream (ProcessOutcome.traceStreamBytes .stdout callAddOneInitState.trace) ∗ stderrStream (ProcessOutcome.traceStreamBytes .stderr callAddOneInitState.trace) ∗ fsEntries .full callAddOneInitState.fs.entries
  refine Entails.trans ?_ (fupd_intro Mask.top _)
  have hPrep : (concMode ∗ singleThread .full ∗ isMainThread ∗ stateBaseWorldConc callAddOneInitState) ⊢ (concMode ∗ codeAt codeBase (leBytes32 wBlP12) ∗ ConcFnSpecAt (fun out => out.exitCode = 42#64) (codeBase + 12#64) (V4CallSpec.toCallSpec sig11 addOneSpec) ∗ regsOwn rb0 ∗ StackBelow rb0.sp 0 ∗ (V4CallSpec.toCallSpec sig11 addOneSpec).pre ((V4CallSpec.toCallSpec sig11 addOneSpec).sig.readArgs { rb0 with x30 := codeBase + 4#64 }) ∗ (codeAt (codeBase + 4#64) (leBytes32 wMovzX8ExitG) ∗ codeAt (codeBase + 8#64) (leBytes32 svc0InstrWord) ∗ ioR)) := by
    rw [stateBaseWorldConc_eq]; refine (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hCarve.trans ((sepConj_elim_left _ _).trans hCode)))))))))))))))))).trans ((add_stackBelow0 rb0.sp _).trans (by rw [addOne_pre_emp, emp_sepConj]; dsimp only [rb0, ioR]; sep_cancel))
  refine hPrep.trans (mtWp_bl_concFnSpecAt rb0 0 _ (by decide) (by decide : Arm64.decode wBlP12 = some (.bl 12#64)) rfl (by dsimp [rb0, callAddOneInitState, mkV5TestState, MachineRegs.ofState]; decide) (Nat.le_refl 0) ?_)
  rw [sepExists_sepConj_right]; refine sepExists_elim fun rb1 => ?_; rw [addOne_post_eq]; dsimp only; rw [hrb0_x0, show (41#64 : BitVec 64) + 1#64 = 42#64 by decide]
  refine Entails.trans (Q := ⌜rb1.x0 = 42#64⌝ ∗ codeAt (codeBase + 4#64) (leBytes32 wMovzX8ExitG) ∗ codeAt (codeBase + 8#64) (leBytes32 svc0InstrWord) ∗ regsOwn rb1 ∗ ioR) (by sep_cancel) (pure_sepConj_elim_left fun hrb1_x0 => ?_)
  dsimp only [ioR]; rw [show codeBase + 8#64 = codeBase + 4#64 + 4#64 by decide]; exact mtWp_exit_group_seq (by decide) fun _ _ => by dsimp only; rw [hrb1_x0]; decide

/-- Test 3a (Commuting square): exercises `wpProgCall_to_wpProgCallConc_arm64` and `concFnSpecAt_of_wpProgCall_via_conc`. -/
public theorem commuting_square_wpProgCall_via_conc_partialRunsTo {oom : MtState → Prop} :
    ProcessPartialRunsTo Program.pureMem (MtState.ofSingle callAddOneInitState) (fun out => out.exitCode = 42#64) oom := by
  let a1 := codeBase + 12#64
  have hSeq : ∀ args, addOneSpec.pre args ⊢ wpProgCall arm64V4Arch .erased v5DemoProg (v5DemoExt a1) { tlsBase := 0#64 } (fun o _ => o.exitCode = 42#64) 0 0 args (addOneSpec.post args) := fun args => by
    match args with
    | [.int .w64 x] => exact wpProgCall_of_pureReaches (A := arm64V4Arch) (Pre := addOneSpec.pre [.int .w64 x]) (k := addOneSpec.post [.int .w64 x]) (rets := [.int .w64 (x + 1#64)]) (mf := { fn := addOneFn, cc := 0, abPred := fun _ => True }) addOnePlan rfl rfl addOne_plan_ok rfl (fun ab _ => addOne_bufReaches _ ab 0#64 x) (by change emp ⊢ ⌜x + 1#64 = x + 1#64⌝; exact pure_intro rfl)
    | [] | .int .w8 _ :: _ | .int .w16 _ :: _ | .int .w32 _ :: _ | .v128 _ :: _ | .bool _ :: _ | .int .w64 _ :: _ :: _ => exact pure_elim False.elim
  have _hTopArrow := fun args => (hSeq args).trans (wpProgCall_to_wpProgCallConc_arm64 { tlsBase := 0#64 } _ 0 0 args _)
  exact call_concFnSpecAt_exit_partialRunsTo (concFnSpecAt_of_wpProgCall_via_conc (tp := 0#64) (v5DemoProg_linkedConc (by decide)) ccTable11_lookup0 callConvToCallSig?_cc11 hSeq)
/-- Test 3b (Tier-1 `BufWitness` concurrent lifter): exercises `concFnSpecAt_of_funcIR_buf_conc`. -/
public theorem tier1_buf_conc_partialRunsTo {oom : MtState → Prop} :
    ProcessPartialRunsTo Program.pureMem (MtState.ofSingle callAddOneInitState) (fun out => out.exitCode = 42#64) oom :=
  call_concFnSpecAt_exit_partialRunsTo (addOne_concFnSpecAt_buf (codeBase + 12#64) (by decide))
/-- Test 3c (Tier-1 `arm64WpPromotedBlock` concurrent lifter): exercises `concFnSpecAt_of_funcIR_promoted_conc`. -/
public theorem tier1_promoted_conc_partialRunsTo {oom : MtState → Prop} :
    ProcessPartialRunsTo Program.pureMem (MtState.ofSingle callAddOneInitState) (fun out => out.exitCode = 42#64) oom := by
  let a1 := codeBase + 12#64
  refine call_concFnSpecAt_exit_partialRunsTo (concFnSpecAt_of_funcIR_promoted_conc addOne_plan_ok callConvToCallSig?_cc11 (addOne_lowerConc a1 (by decide) (v5DemoExt a1)) addOneSpec fun args ab _ => ?_)
  match args with
  | [.int .w64 x] =>
    exact (show (addOneSpec.pre [.int .w64 x] ∗ planKeptRes arm64V4Arch.logic addOneFn.allocas addOnePlan ab) ⊢ (interpBufMem arm64V4Arch.logic [] ∗ emp) by simp only [interpBufMem_arm64_nil, planKeptRes, addOnePlan, addOneSpec]; exact Entails.refl _).trans (arm64WpPromotedBlock_of_bufReaches (envCtx := v5DemoExt a1) (cfg := { tlsBase := 0#64 }) (ab := ab) (onExit := fun out => out.exitCode = 42#64) (fn := addOneFn) (plan := addOnePlan) (post := addOneSpec.post [.int .w64 x]) (tailPost := addOneSpec.post [.int .w64 x]) addOne_plan_ok (F := emp) (addOne_bufReaches _ ab 0#64 x) (fun _ _ _ _ h => by obtain ⟨⟨_, h1⟩, _⟩ := h; cases h1) (fun _ _ _ h => by obtain ⟨⟨_, h1⟩, rfl⟩ := h; cases h1; exact (show (interpBufMem arm64V4Arch.logic [] ∗ emp) ⊢ (planKeptRes arm64V4Arch.logic addOneFn.allocas addOnePlan ab ∗ addOneSpec.post [.int .w64 x] [.int .w64 (x + 1#64)]) by change (emp ∗ emp) ⊢ (emp ∗ ⌜x + 1#64 = x + 1#64⌝); rw [emp_sepConj, emp_sepConj]; exact pure_intro rfl).trans (bupd_intro _)))
  | [] | .int .w8 _ :: _ | .int .w16 _ :: _ | .int .w32 _ :: _ | .v128 _ :: _ | .bool _ :: _ | .int .w64 _ :: _ :: _ => exact (sepConj_elim_left _ _).trans (pure_elim False.elim)
end ProofLib.Arm64.Testing.Concurrency.UnifiedV5EndToEndTests

/-! ## Section 4: Unified `St-Discard` + Later Credits (`£ 1`) + Custom Camera (`Extra`) Tests -/

namespace ProofLib.Arm64.Testing.Concurrency.UnifiedV5EndToEndTests

open AsmCore AsmCore.Process _root_.Arm64 _root_.Arm64.Process AtomSep AtomSep.MtIris Iris Iris.OFE Iris.ORA Iris.UORA Iris.BI

local infixr:65 " ∗ᵢ " => Iris.BI.BIBase.sep
local infixr:25 " -∗ᵢ " => Iris.BI.BIBase.wand
local infix:50 " ⊢ᵢ " => Iris.BI.Entails
local prefix:75 "|==>ᵢ " => Iris.BUpd.bupd
local notation "|={ " E1 ", " E2 " }ᵢ=> " P:75 => AtomSep.MtIris.fupd E1 E2 P
local notation "⌜" P "⌝ᵢ" => Iris.BI.BIBase.pure P
local prefix:75 "▷ᵢ " => Iris.BI.BIBase.later
local prefix:75 "□ᵢ " => Iris.BI.BIBase.intuitionistically
local instance {Extra : Nat → Iris.GFunctor} : Std.Associative (α := MtIPropFor Extra) BIBase.sep := ⟨fun _ _ _ => BiEntails.to_eq sep_assoc⟩
local instance {Extra : Nat → Iris.GFunctor} : Std.Commutative (α := MtIPropFor Extra) BIBase.sep := ⟨fun _ _ => BiEntails.to_eq sep_comm⟩
private theorem uEq {Extra : Nat → Iris.GFunctor} {P Q : MtIPropFor Extra} (h : P = Q) : P ⊢ᵢ Q := h ▸ .rfl
private abbrev uCode {Extra : Nat → Iris.GFunctor} (pc : BitVec 64) (w : BitVec 32) : MtIPropFor Extra := ownMtFrag (atTid mainTid (AtomSep.fragCodeAt pc (leBytes32 w)))
private abbrev uErased {Extra : Nat → Iris.GFunctor} : MtIPropFor Extra := effIgnored ∗ᵢ ctIgnored ∗ᵢ syscIgnored
private abbrev uExitIo {Extra : Nat → Iris.GFunctor} : MtIPropFor Extra := ownMtFrag (atTid mainTid (AtomSep.fragStdout [])) ∗ᵢ ownMtFrag (atTid mainTid (AtomSep.fragStderr [])) ∗ᵢ ownMtFrag (atTid mainTid (AtomSep.fragFsEntries (.own 1) (fun _ => none)))
private def uInitFrag (ws : List (BitVec 32)) (regs0 : RegFile) : AtomSep.MachineFrag := AtomSep.fragCodeAt codeBase (wordsToBytes ws) • (AtomSep.fragRegs (AtomSep.MachineRegs.ofState (mkV5TestState ws [] regs0)) • (AtomSep.fragTpidr .discard 0#64 • (AtomSep.fragStdout [] • (AtomSep.fragStderr [] • AtomSep.fragFsEntries (.own 1) (fun _ => none)))))

private theorem uInitFrag_valid (ws : List (BitVec 32)) (hw : ws.length ≤ 16) (regs0 : RegFile) :
    let s0 := mkV5TestState ws [] regs0; let f0 := atTid mainTid (uInitFrag ws regs0)
    s0.status = .Running ∧ AtomSep.UserVaMapped s0.mem ∧ AtomSep.SigStateInvCore s0.os ∧ MtMachineRelProp (GhostMtState.ofSingle s0) f0 ∧ MtTpidrDiscardOnly f0 ∧ MtDitRel (GhostMtState.ofSingle s0) f0 ∧ MtExclMonUnknownOnly f0 ∧ MtHwMonRel .conc (GhostMtState.ofSingle s0) f0 := by
  have ⟨hrun, hva, hsig, _, _, _⟩ := mkV5TestState_valid ws [] (by omega) (by decide) regs0
  have hbl : (wordsToBytes ws).length ≤ 64 := by rw [length_wordsToBytes]; omega
  refine ⟨hrun, hva, hsig, ?_, (mtTpidrDiscardOnly_atTid_iff _ _).mpr (tpidrDiscardOnly_discard _), mtDitRel_atTid _ _ _, (mtExclMonUnknownOnly_atTid_iff _ _).mpr trivial, ⟨⟨(mtExclMonAddrUnknownOnly_atTid_iff mainTid _).mpr trivial, fun _ _ _ => by dsimp only [atTid, toThreadCpu]; split <;> trivial, fun _ => by dsimp only [atTid, toThreadCpu]; split <;> trivial, fun _ ⟨_, hc⟩ => by dsimp only [atTid, toThreadCpu] at hc; split at hc <;> cases hc⟩, ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩⟩⟩
  rw [mtMachineRelProp_ofSingle_iff, AtomSep.machineRelProp_iff_cpu_linux _ _ (fun _ => rfl)]
  refine ⟨⟨⟨rfl, ⟨trivial, rfl⟩, ?_, ?_, fun _ hk => (by cases hk), fun _ _ _ => Nat.le_refl _, fun _ _ hr => by change none = some _ at hr; cases hr⟩, ?_⟩, trivial, trivial, trivial, trivial, trivial⟩
  · intro _ _ hc; simp only [uInitFrag, AtomSep.fragCodeAt, AtomSep.fragRegs, AtomSep.fragRegsCore, AtomSep.fragTpidr, AtomSep.fragStdout, AtomSep.fragStderr, AtomSep.fragFsEntries] at hc; cases hc
  · intro a ag ha
    have ha' : (AtomSep.fragCodeAt codeBase (wordsToBytes ws)).codeMem a = some ag := by
      have hnil : ((AtomSep.fragCodeAt codeBase (wordsToBytes ws)).codeMem a • (none : Option AtomSep.CodeCellUR)) = (AtomSep.fragCodeAt codeBase (wordsToBytes ws)).codeMem a := by cases (AtomSep.fragCodeAt codeBase (wordsToBytes ws)).codeMem a <;> rfl
      exact hnil ▸ ha
    have hle : (wordsToBytes ws).length ≤ 2 ^ 64 := by omega
    simp only [AtomSep.fragCodeAt, hle, ↓reduceIte] at ha'
    by_cases hIdx : (a - 0x10000#64).toNat < (wordsToBytes ws).length
    · simp only [hIdx, ↓reduceDIte] at ha'; have hIdx' : (a - 0x10000#64).toNat < (ws.flatMap leBytes32).length := hIdx
      exact ⟨(wordsToBytes ws)[(a - 0x10000#64).toNat]'hIdx, (Option.some.inj ha').symm, by simp only [AtomSep.linuxCpuView, mkV5TestState, Mem.ofFn, Mem.perm, hIdx', ↓reduceIte]; rfl, by simp only [AtomSep.linuxCpuView, mkV5TestState, Mem.ofFn, Mem.metaReadable, hIdx', ↓reduceIte]; rfl, by simp only [AtomSep.linuxCpuView, mkV5TestState, Mem.ofFn, Mem.read8, hIdx', ↓reduceDIte]; rfl⟩
    · simp only [hIdx, ↓reduceDIte] at ha'; cases ha'
  · exact ⟨fun _ _ h => (by cases h), trivial, Nat.zero_le _, ⟨fun _ => AtomSep.fsOfdInv_setTree (AtomSep.fsOfdInv_initFsState {}) _, fun _ _ h => (by cases h)⟩, Nat.zero_le _, trivial, ⟨by dsimp only [mkV5TestState]; decide, ⟨AtomSep.stdioOutFdEntry, rfl, rfl, rfl⟩, rfl⟩, ⟨by dsimp only [mkV5TestState]; decide, ⟨AtomSep.stdioOutFdEntry, rfl, rfl, rfl⟩, rfl⟩, ⟨Iris.DFrac.valid_own_one, ⟨.plain (fun _ => none), rfl, ⟨rfl, rfl, rfl⟩⟩⟩, AtomSep.vaSlotsRel_unit _, trivial, trivial, trivial, trivial, fun _ h => (by cases h), fun _ => trivial⟩
private theorem uTraceStep {Extra : Nat → Iris.GFunctor} (delta : List Arm64.Effect) : TraceChanStep (Extra := Extra) delta uErased uErased :=
  (traceChanStep_iff _ _ _).mpr fun tr rem => by
    have hQ : ownTraceChanRaw (Extra := Extra) (optOutIgnored, optOutIgnored, optOutIgnored, memBudgetCred 0) = uErased := by
      rw [ownTraceChanRaw_quad]; change (ownTraceChanRaw effChanIgnored ∗ᵢ ownTraceChanRaw ctChanIgnored ∗ᵢ ownTraceChanRaw syscChanIgnored ∗ᵢ ownTraceChanRaw (memChanCred 0)) = uErased; rw [← effIgnored_eq, ← ctIgnored_eq, ← syscIgnored_eq, ← memCred_eq, memCred_zero]; exact congrArg (fun X => effIgnored ∗ᵢ ctIgnored ∗ᵢ X) (BiEntails.to_eq sep_emp)
    have hMem : memBudgetAuth (Arm64.memAccessBytes tr) rem • memBudgetCred 0 ~~> memBudgetAuth (Arm64.memAccessBytes (tr ++ delta)) rem • memBudgetCred 0 := by unfold memBudgetAuth memBudgetCred; simp only [↓reduceIte]; exact Iris.View.auth_one_op_frag_update fun _ bf hrel => by cases bf <;> first | trivial | exact hrel
    rw [← hQ]; exact (traceChan_step (optOut_update_ignored tr (tr ++ delta)) (optOut_update_ignored (Arm64.ctTrace? tr) (Arm64.ctTrace? (tr ++ delta))) (optOut_update_ignored (Arm64.syscallTrace tr) (Arm64.syscallTrace (tr ++ delta))) hMem).trans (BIUpdate.mono (sep_mono (exists_intro_trans rem .rfl) .rfl))
private theorem uUnpackInit {Extra : Nat → Iris.GFunctor} (ws : List (BitVec 32)) (regs0 : RegFile) :
    (ownMtFrag (Extra := Extra) (atTid mainTid (uInitFrag ws regs0)) ∗ᵢ effOwn [] ∗ᵢ ctOwn [] ∗ᵢ syscOwn [] ∗ᵢ memCred 0) ⊢ᵢ |==>ᵢ (ownMtFrag (atTid mainTid (AtomSep.fragCodeAt codeBase (wordsToBytes ws))) ∗ᵢ regsOwnAt mainTid (AtomSep.MachineRegs.ofState (mkV5TestState ws [] regs0)) ∗ᵢ uExitIo ∗ᵢ uErased) := by
  unfold uInitFrag; rw [memCred_zero]; simp only [atTid_op, ownMtFrag_op, ← regsOwnAt_eq]
  have hJ : ∀ P P' Q Q' : MtIPropFor Extra, (P ⊢ᵢ |==>ᵢ P') → (Q ⊢ᵢ |==>ᵢ Q') → ((P ∗ᵢ Q) ⊢ᵢ |==>ᵢ (P' ∗ᵢ Q')) := fun _ _ _ _ h1 h2 => (sep_mono h1 h2).trans (BIUpdate.frame_right.trans ((BIUpdate.mono (sep_comm.mp.trans (BIUpdate.frame_right.trans (BIUpdate.mono sep_comm.mp)))).trans BIUpdate.trans))
  exact (sep_mono (sep_mono .rfl (sep_mono .rfl sep_elim_right)) (hJ _ _ _ _ (effOwn_discard []) (hJ _ _ _ _ (ctOwn_discard []) (sep_emp.mp.trans (syscOwn_discard []))))).trans ((sep_comm.mp.trans (BIUpdate.frame_right.trans (BIUpdate.mono sep_comm.mp))).trans (BIUpdate.mono (uEq (by dsimp only [uExitIo, uErased]; ac_rfl))))
private theorem uCodeCons {Extra : Nat → Iris.GFunctor} (pc : BitVec 64) (w : BitVec 32) (ws : List (BitVec 32)) (h : ws.length ≤ 16) :
    ownMtFrag (Extra := Extra) (atTid mainTid (AtomSep.fragCodeAt pc (wordsToBytes (w :: ws)))) = (uCode pc w ∗ᵢ ownMtFrag (atTid mainTid (AtomSep.fragCodeAt (pc + 4#64) (wordsToBytes ws)))) := by
  change ownMtFrag (atTid mainTid (AtomSep.fragCodeAt pc (leBytes32 w ++ wordsToBytes ws))) = _; rw [AtomSep.fragCodeAt_append (by rw [length_wordsToBytes]; simp only [leBytes32, List.length_cons, List.length_nil]; omega), atTid_op, ownMtFrag_op]; rfl
private theorem uStepAdd {Extra : Nat → Iris.GFunctor} {m : WpMode} {Φ : MtState → TermOutcome → List Arm64.Effect → Prop} {pc : BitVec 64} {rb : AtomSep.MachineRegs} (W : WpCarrier Extra) (hal : pc.toNat % 4 = 0) :
    (uCode pc wAddX0One ∗ᵢ regsOwnAt mainTid rb ∗ᵢ uErased ∗ᵢ (regsOwnAt mainTid { rb with x0 := rb.x0 + 1#64 } -∗ᵢ uErased -∗ᵢ W mainTid ⊤ (pc + 4#64))) ⊢ᵢ wpStepMode m Program.pureMem Φ mainTid ⊤ pc W := by
  rw [regsOwnAt_eq, regsOwnAt_eq]; refine wpStepMode_pure_gen hal (by decide : Arm64.decode wAddX0One = some (.addSubImm .W64 .ADD .x0 .x0 1#12 false)) (by simp) rfl (hhw_upd := ⟨fun _ => by dsimp only [atTid, toThreadCpu]; split <;> rfl, fun _ => by dsimp only [atTid, toThreadCpu]; split <;> rfl, rfl, rfl⟩) fun ms ts hts hrun hpc _ hva _ hrel _ => ?_
  have hrb : machineRegsOfThread ts = rb := by have hregs := ((mtMachineRelProp_threadSingle_iff hts _).mp hrel).2.1; rw [projectTid_op, projectTid_atTid, projectTid_atTid] at hregs; rw [machineRegsOfThread_eq_toThreadSingle]; exact ((AtomSep.machineRelPropCore_iff_cpu_linux AtomSep.arm64LinuxCpuView _ _).mp hregs).1.1
  have hexec : execInstPure (.addSubImm .W64 .ADD .x0 .x0 1#12 false) (ms.toThreadSingle ts) =
      (({ rb with x0 := rb.x0 + 1#64 }).applyToState (ms.toThreadSingle ts)).setPC (pc + 4#64) := by
    have hx0 : (ms.toThreadSingle ts).readReg64 .x0 = rb.x0 := by
      rw [← AtomSep.MachineRegs.readReg64_ofState, ← machineRegsOfThread_eq_toThreadSingle, hrb]; rfl
    have h1 : execInstPure (.addSubImm .W64 .ADD .x0 .x0 1#12 false) (ms.toThreadSingle ts) =
        ((ms.toThreadSingle ts).writeReg64 .x0 (rb.x0 + 1#64)).advancePC := by
      simp [execInstPure, execAddSubImm, evalAddSub, CpuState.readReg, CpuState.writeReg, hx0]
    have hwr : ({ rb with x0 := rb.x0 + 1#64 } : AtomSep.MachineRegs) =
        (AtomSep.MachineRegs.ofState (ms.toThreadSingle ts)).writeReg64 .x0 (rb.x0 + 1#64) := by
      rw [← machineRegsOfThread_eq_toThreadSingle, hrb]; rfl
    rw [h1, hwr, ← AtomSep.MachineRegs.advancePC_applyToState _ _ hpc,
      AtomSep.MachineRegs.applyToState_writeReg64, AtomSep.MachineRegs.applyToState_ofState]
  rw [hexec]
  refine ⟨hrun, rfl, rfl, hva, rfl, fun _ _ ff _ _ hrf => ?_, fun _ => (mtTpidrDiscardOnly_atTid_iff mainTid _).mpr tpidrDiscardOnly_none, fun _ _ _ hdit => mtDitRel_applyThreadSingle hts rfl (mtDitRel_mono_right hdit), fun _ _ => uTraceStep _⟩
  refine mtMachineRelProp_applyThreadSingle hts (mtMachineRelProp_mono_left (Iris.ORA.comm (x := ff) ▸ hrf)) ?_
    (by simpa [MtMachineFrag.op_threads, atTid, toThreadCpu, projectTid, ThreadCpuFrag.op_exclMon, AtomSep.fragRegs, AtomSep.fragRegsCore] using ((mtMachineRelProp_threadSingle_iff hts _).mp hrf).2.2.2.2.1)
    (by simpa [projectTid_op, projectTid_atTid, AtomSep.fragRegs, AtomSep.fragRegsCore] using ((mtMachineRelProp_threadSingle_iff hts _).mp hrf).2.2.2.2.2.1)
  have hts_s := ((mtMachineRelProp_threadSingle_iff hts _).mp hrf).2.1
  dsimp only [AtomSep.MachineRelProp] at hts_s ⊢
  rw [projectTid_op, projectTid_atTid, AtomSep.machineRelPropCore_iff_cpu_linux AtomSep.arm64LinuxCpuView] at hts_s
  rw [AtomSep.machineRelPropCore_iff_cpu_linux AtomSep.arm64LinuxCpuView]
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, hlin⟩ := hts_s; have hfr_none : (projectTid mainTid ff).regs = none := (AtomSep.exclOptRel_op_some_frame_none h1).1
  exact ⟨⟨by change AtomSep.ExclOptRel _ (some (Iris.Excl.excl ⟨{ rb with x0 := rb.x0 + 1#64 }⟩) • (projectTid mainTid ff).regs); rw [hfr_none]; exact AtomSep.MachineRegs.ofState_applyToState _ _, h2, h3, h4, h5, h6, h7⟩, hlin⟩
private theorem uStepAddLc {Extra : Nat → Iris.GFunctor} {Φ : MtState → TermOutcome → List Arm64.Effect → Prop} {pc : BitVec 64} {rb : AtomSep.MachineRegs} {F : MtIPropFor Extra} (hal : pc.toNat % 4 = 0)
    (hcont : ((£ 1 : MtIPropFor Extra) ∗ᵢ regsOwnAt mainTid { rb with x0 := rb.x0 + 1#64 } ∗ᵢ uErased ∗ᵢ F) ⊢ᵢ wpMode .div Program.pureMem Φ mainTid ⊤ (pc + 4#64)) :
    (uCode pc wAddX0One ∗ᵢ regsOwnAt mainTid rb ∗ᵢ uErased ∗ᵢ F) ⊢ᵢ wpMode .div Program.pureMem Φ mainTid ⊤ pc := by
  let W' : WpCarrier Extra := fun t e p => if t == mainTid then ((£ 1 : MtIPropFor Extra) -∗ᵢ wpMode .div Program.pureMem Φ t e p) else wpMode .div Program.pureMem Φ t e p
  have hTotToDiv : wpStepMode .tot Program.pureMem Φ mainTid ⊤ pc W' ⊢ᵢ wpStepMode .div Program.pureMem Φ mainTid ⊤ pc (wpMode .div Program.pureMem Φ) := by
    rw [wpStepMode_eq, wpPreMode_eq, wpPreModeStop_eq, wpStepMode_eq, wpPreMode_eq, wpPreModeStop_eq]
    refine Entails.trans ?_ wpOneStepModeStop_tot_to_div_lc; rw [wpOneStepModeStop_eq, wpOneStepModeStop_eq]
    refine forall_intro fun ms => (forall_elim ms).trans (forall_intro fun tr => (forall_elim tr).trans (wand_intro ?_))
    have hwf : MtStateInterpStop (Extra := Extra) Program.pureMem (termStop Φ) ms tr ⊢ᵢ (⌜MtStateWfU ms⌝ᵢ ∗ᵢ MtStateInterpStop Program.pureMem (termStop Φ) ms tr) := (and_intro (by rw [mtStateInterpStop_eq]; exact sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans sep_elim_left))) .rfl).trans persistent_and_sep.mp
    refine (sep_mono .rfl hwf).trans ((sep_comm.mp.trans (sep_assoc.mp.trans (sep_mono .rfl sep_comm.mp))).trans (mtU_sep_pure_elim_l fun hwfMs => (wand_elim .rfl).trans (wand_intro ((wand_elim .rfl).trans (AtomSep.MtIris.fupd_mono (or_mono .rfl (sep_mono .rfl (forall_intro fun os => (forall_elim os).trans (forall_intro fun ms'_raw => (forall_elim ms'_raw).trans (wand_intro ?_))))))))))
    refine (sep_mono .rfl (persistent_sep_dup (P := (⌜liveOsTid ms mainTid = some os ∧ MtStep Program.pureMem ms.ms os ms'_raw⌝ᵢ : MtIPropFor Extra))).mp).trans ((sep_comm.mp.trans (sep_assoc.mp.trans (sep_mono .rfl sep_comm.mp))).trans (mtU_sep_pure_elim_l fun ⟨hlive, _⟩ => (wand_elim .rfl).trans (laterMode_mono (wand_mono .rfl (AtomSep.MtIris.fupd_mono (exists_mono fun ms' => ?_))))))
    have hne : ms.nextTid ≠ mainTid := by
      obtain ⟨ts, hl, _⟩ := (liveOsTid_eq_some_iff ms mainTid os).mp hlive
      have hts : ms.threads mainTid = some ts := by simp [GhostMtState.threads, hl]
      exact Nat.ne_of_gt (mtStateWfU_tid_bounds hwfMs hts).2
    refine sep_mono .rfl (sep_mono .rfl (sep_mono ?_ (sep_mono .rfl ?_)))
    · cases threadNextU ms' mainTid with | done => rw [threadContOf_done, threadContOf_done]; exact wand_intro sep_elim_left | runnable _ => rw [threadContOf_runnable, threadContOf_runnable]; simp [W'] | blocked _ _ => rw [threadContOf_blocked_tot]; exact pure_elim' False.elim
    · split
      · rw [threadContU_eq, threadContU_eq]; cases threadNextU ms' ms.nextTid with | done => rw [threadContOf_done, threadContOf_done] | runnable _ => rw [threadContOf_runnable, threadContOf_runnable]; dsimp only [W']; simp only [beq_eq_false_iff_ne.mpr hne]; exact .rfl | blocked _ _ => rw [threadContOf_blocked_tot, threadContOf_blocked_tot]
      · exact .rfl
  refine (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl (wand_intro (wand_intro ?_))))).trans ((uStepAdd W' hal).trans (hTotToDiv.trans wpStepMode_to_wpMode))
  dsimp only [W']; simp only [BEq.rfl, ↓reduceIte]; refine wand_intro ((uEq ?_).trans hcont); ac_rfl
private theorem uStepExit {Extra : Nat → Iris.GFunctor} {m : WpMode} {Φ : MtState → TermOutcome → List Arm64.Effect → Prop} {E : CoPset} {pc : BitVec 64} {rb : AtomSep.MachineRegs} {W : WpCarrier Extra}
    (hal : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_EXIT_GROUP) (hpost : ∀ ms' tr' fs', Φ ms' (.exited { exitCode := rb.x0 &&& 0xff#64, signal := none, stdout := [], stderr := [], fs := fs' }) tr') :
    (uCode (Extra := Extra) pc AtomSep.svc0InstrWord ∗ᵢ regsOwnAt mainTid rb ∗ᵢ uErased ∗ᵢ uExitIo) ⊢ᵢ wpStepMode m Program.pureMem Φ mainTid E pc W :=
  (uEq (by dsimp only [uCode, uExitIo, uErased]; ac_rfl)).trans (wpStepMode_exit_group_gen rfl hal hnr fun _ ms ms' _ tr rem _ _ _ => ((traceChanStep_iff _ _ _).mp (uTraceStep _) tr rem).trans (BIUpdate.mono (sep_elim_left.trans (mtU_sep_pure_intro_l (hpost ms' _ _) .rfl))))

/-- Initial state for Test 1b (`ADD X0, X0, #1; SVC #0` with `X0 = 41`, `X8 = SYS_exit_group`). -/
public def unifiedStDiscardState : Arm64.State := mkV5TestState [wAddX0One, AtomSep.svc0InstrWord] [] ((RegFile.empty.write 0#5 41#64).write 8#5 SYS_EXIT_GROUP)

/-- Test 1b (`St-Discard` + `twp_to_wp` + `ProofLib.Logic.Unified` combinators): closes one `twp`
    proof to both total `ProcessRunsToOutcome` and lifted `ProcessPartialRunsToOutcome`. -/
public theorem seq_unified_st_discard_runsTo_and_partial :
    let Φ : TermOutcome → List Arm64.Effect → Prop := fun term _ => match term with | .exited out => out.exitCode = 42#64 | .oom _ => False
    ProcessRunsToOutcome Program.pureMem (MtState.ofSingle unifiedStDiscardState) Φ ∧ ProcessPartialRunsToOutcome Program.pureMem (MtState.ofSingle unifiedStDiscardState) Φ := by
  intro Φ; let ws := [wAddX0One, AtomSep.svc0InstrWord]; let r0 := (RegFile.empty.write 0#5 41#64).write 8#5 SYS_EXIT_GROUP
  have _hSealed := AtomSep.singleThread_discard; have ⟨hrun, hva, hsig, hrel, hdisc, hdit, hmon, hhw⟩ := uInitFrag_valid ws (by decide) r0
  have hTwp : (singleThread (Extra := DefaultExtra) .discard ∗ᵢ ownMtFrag (atTid mainTid (uInitFrag ws r0)) ∗ᵢ effOwn [] ∗ᵢ ctOwn [] ∗ᵢ syscOwn [] ∗ᵢ memCred 0) ⊢ᵢ |={ ⊤, ⊤ }ᵢ=> twp (Extra := DefaultExtra) Program.pureMem Φ mainTid ⊤ codeBase := by
    rw [twp_eq, ← wpMode_tot]; refine Entails.trans ?_ (bupd_fupd (E := ⊤)); refine sep_elim_right.trans ((uUnpackInit ws r0).trans (BIUpdate.mono ?_))
    rw [uCodeCons _ _ _ (by decide), uCodeCons _ _ _ (by decide)]; let rb0 := AtomSep.MachineRegs.ofState unifiedStDiscardState; let rb1 := { rb0 with x0 := rb0.x0 + 1#64 }
    refine (uEq (Q := (uCode codeBase wAddX0One ∗ᵢ regsOwnAt mainTid rb0 ∗ᵢ uErased ∗ᵢ (uCode (codeBase + 4#64) AtomSep.svc0InstrWord ∗ᵢ uExitIo ∗ᵢ ownMtFrag (atTid mainTid (AtomSep.fragCodeAt (codeBase + 4#64 + 4#64) (wordsToBytes [])))))) (by dsimp only [rb0, unifiedStDiscardState]; ac_rfl)).trans ((sep_mono .rfl (sep_mono .rfl (sep_mono .rfl (wand_intro (wand_intro ?_))))).trans ((uStepAdd (pc := codeBase) _ (by decide)).trans wpStepMode_to_wpMode))
    exact (uEq (Q := (ownMtFrag (atTid mainTid (AtomSep.fragCodeAt (codeBase + 4#64 + 4#64) (wordsToBytes []))) ∗ᵢ (uCode (codeBase + 4#64) AtomSep.svc0InstrWord ∗ᵢ regsOwnAt mainTid rb1 ∗ᵢ uErased ∗ᵢ uExitIo))) (by ac_rfl)).trans (sep_elim_right.trans ((uStepExit (by decide) (by dsimp [rb1, rb0, unifiedStDiscardState, mkV5TestState, AtomSep.MachineRegs.ofState]; decide) fun _ _ _ => by dsimp [Φ, rb1, rb0, unifiedStDiscardState, mkV5TestState, AtomSep.MachineRegs.ofState]; decide).trans wpStepMode_to_wpMode))
  refine ⟨single_twp_outcome_adequacy (Extra := DefaultExtra) (rem := 0) hrun hva hsig hrel hdisc hdit hTwp hmon (hhw := hhw), mt_wp_adequacy_outcome (Extra := DefaultExtra) (rem := 0) hrun hva hsig hrel hdisc hdit ?_ hmon (hhw := hhw)⟩
  exact (((sep_mono (singleThread_discard 1) .rfl).trans BIUpdate.frame_right).trans bupd_fupd).trans ((AtomSep.MtIris.fupd_mono (hTwp.trans (AtomSep.MtIris.fupd_mono twp_to_wp))).trans AtomSep.MtIris.fupd_trans)

private abbrev MyValUR := Iris.ExclAuth.ExclAuthUR (A := AtomSep.DiscreteVal (BitVec 64))
private def myAuth (v : BitVec 64) : MyValUR := Iris.ExclAuth.auth ⟨v⟩
private def myFrag (v : BitVec 64) : MyValUR := Iris.ExclAuth.frag ⟨v⟩

/-- Initial state for Test 2b (`ADD X0, X0, #1; ADD X0, X0, #1; SVC #0` with `X0 = 40`, `X8 = SYS_exit_group`). -/
public def lcCustomCameraInitState : Arm64.State := mkV5TestState [wAddX0One, wAddX0One, AtomSep.svc0InstrWord] [] ((RegFile.empty.write 0#5 40#64).write 8#5 SYS_EXIT_GROUP)

/-- Test 2b (Later credits `£ 1` + non-timeless invariant + custom camera `Extra := singleExtra MyValUR`):
    mints `£ 1` across `ADD` steps, updates `ExclAuthUR (DiscreteVal (BitVec 64))` (`40 → 42`), opens
    `inv N (▷ ...)` via `wpStepMode_inv_lc` + `Iris.lc_fupd_elim_later`, and closes to `ProcessPartialRunsTo`. -/
public theorem conc_v5_lc_custom_camera_partialRunsTo {oom : MtState → Prop} :
    ProcessPartialRunsTo Program.pureMem (MtState.ofSingle lcCustomCameraInitState) (fun out => out.exitCode = 42#64) oom := by
  let ws := [wAddX0One, wAddX0One, AtomSep.svc0InstrWord]; let r0 := (RegFile.empty.write 0#5 40#64).write 8#5 SYS_EXIT_GROUP
  have ⟨hrun, hva, hsig, hrel, hdisc, hdit, hmon, hhw⟩ := uInitFrag_valid ws (by decide) r0
  refine mt_wp_adequacy_processPartialRunsTo (Extra := singleExtra MyValUR) (rem := 0) hrun hva hsig hrel hdisc hdit ?_ hmon (hhw := hhw)
  rw [← wpMode_div]; let Φ : MtState → TermOutcome → List Arm64.Effect → Prop := fun ms term _ => match term with | .exited out => out.exitCode = 42#64 ∧ True | .oom _ => oom ms
  change _ ⊢ᵢ |={ ⊤, ⊤ }ᵢ=> wpMode .div Program.pureMem Φ mainTid ⊤ codeBase
  let rb0 := AtomSep.MachineRegs.ofState lcCustomCameraInitState; let rb1 := { rb0 with x0 := rb0.x0 + 1#64 }; let rb2 := { rb1 with x0 := rb1.x0 + 1#64 }; let N := nsLeft nsRoot; let E1 : CoPset := ⊤ \ N.mask
  refine sep_elim_right.trans (((uUnpackInit ws r0).trans bupd_fupd).trans ((AtomSep.MtIris.fupd_mono ?_).trans AtomSep.MtIris.fupd_trans))
  rw [uCodeCons _ _ _ (by decide), uCodeCons _ _ _ (by decide), show codeBase + 4#64 + 4#64 = codeBase + 8#64 by decide, uCodeCons _ _ _ (by decide)]
  refine (emp_sep.mpr.trans (sep_mono ((ownInG_alloc (Extra := singleExtra MyValUR) (Iris.ExclAuth.valid (a := AtomSep.DiscreteVal.mk 40#64))).trans (bupd_fupd (E := ⊤))) .rfl)).trans ((AtomSep.MtIris.fupd_frame_r.trans (AtomSep.MtIris.fupd_mono (sep_exists_right.mp.trans (exists_elim fun γ => ?_)))).trans AtomSep.MtIris.fupd_trans)
  have hUpd : ownInG (Extra := singleExtra MyValUR) γ (myAuth 40#64 • myFrag 40#64) ⊢ᵢ |={ ⊤, ⊤ }ᵢ=> (ownInG (Extra := singleExtra MyValUR) γ (myAuth 42#64) ∗ᵢ ownInG (Extra := singleExtra MyValUR) γ (myFrag 42#64)) := by rw [← ownInG_op]; exact (ownInG_update γ (Iris.ExclAuth.update (a' := AtomSep.DiscreteVal.mk 42#64))).trans bupd_fupd
  refine (sep_mono hUpd .rfl).trans ((AtomSep.MtIris.fupd_frame_r.trans (AtomSep.MtIris.fupd_mono ?_)).trans AtomSep.MtIris.fupd_trans)
  let I : MtIPropFor (singleExtra MyValUR) := ▷ᵢ (ownInG (Extra := singleExtra MyValUR) γ (myFrag 42#64) ∗ᵢ uCode (codeBase + 8#64) AtomSep.svc0InstrWord)
  let tail : MtIPropFor (singleExtra MyValUR) := ownInG (Extra := singleExtra MyValUR) γ (myAuth 42#64) ∗ᵢ uExitIo ∗ᵢ ownMtFrag (atTid mainTid (AtomSep.fragCodeAt (codeBase + 8#64 + 4#64) (wordsToBytes [])))
  refine (uEq (Q := ((ownInG (Extra := singleExtra MyValUR) γ (myFrag 42#64) ∗ᵢ uCode (codeBase + 8#64) AtomSep.svc0InstrWord) ∗ᵢ (uCode codeBase wAddX0One ∗ᵢ regsOwnAt mainTid rb0 ∗ᵢ uErased ∗ᵢ uCode (codeBase + 4#64) wAddX0One ∗ᵢ tail))) (by dsimp only [rb0, lcCustomCameraInitState, tail]; ac_rfl)).trans ((sep_mono (later_intro.trans (later_intro.trans (inv_alloc_ns N ⊤ I))) .rfl).trans (AtomSep.MtIris.fupd_frame_r.trans (AtomSep.MtIris.fupd_mono ?_)))
  refine (uEq (Q := (uCode codeBase wAddX0One ∗ᵢ regsOwnAt mainTid rb0 ∗ᵢ uErased ∗ᵢ (inv N.mask I ∗ᵢ uCode (codeBase + 4#64) wAddX0One ∗ᵢ tail))) (by ac_rfl)).trans (uStepAddLc (by decide) ?_)
  refine (uEq (Q := (uCode (codeBase + 4#64) wAddX0One ∗ᵢ regsOwnAt mainTid rb1 ∗ᵢ uErased ∗ᵢ ((£ 1 : MtIPropFor (singleExtra MyValUR)) ∗ᵢ inv N.mask I ∗ᵢ tail))) (by ac_rfl)).trans (uStepAddLc (by decide) ?_)
  rw [show codeBase + 4#64 + 4#64 = codeBase + 8#64 by decide]
  refine Entails.trans ?_ ((wpStepMode_inv_lc (N := N.mask) (E := ⊤) (I := I) N.sub_top).trans wpStepMode_to_wpMode)
  refine (uEq (Q := (inv N.mask I ∗ᵢ (£ 1 : MtIPropFor (singleExtra MyValUR)) ∗ᵢ ((£ 1 : MtIPropFor (singleExtra MyValUR)) ∗ᵢ regsOwnAt mainTid rb2 ∗ᵢ uErased ∗ᵢ tail))) (by ac_rfl)).trans (sep_mono .rfl (sep_mono .rfl (wand_intro (Entails.trans ?_ fupd_wpOneStepMode))))
  refine (uEq (Q := (((£ 1 : MtIPropFor (singleExtra MyValUR)) ∗ᵢ I) ∗ᵢ (regsOwnAt mainTid rb2 ∗ᵢ uErased ∗ᵢ tail))) (by ac_rfl)).trans ((sep_mono (wand_elim (wand_entails (Iris.lc_fupd_elim_later (E := E1)))) .rfl).trans (AtomSep.MtIris.fupd_frame_r.trans (AtomSep.MtIris.fupd_mono ?_)))
  have hAgree : (ownInG (Extra := singleExtra MyValUR) γ (myAuth 42#64) ∗ᵢ ownInG (Extra := singleExtra MyValUR) γ (myFrag 42#64)) ⊢ᵢ (⌜(42#64 : BitVec 64) = 42#64⌝ᵢ ∗ᵢ ownInG (Extra := singleExtra MyValUR) γ (myFrag 42#64)) := (and_intro (by rw [← ownInG_op]; exact (ownInG_valid γ _).trans (pure_mono fun hv => congrArg AtomSep.DiscreteVal.val (Iris.ExclAuth.agree hv))) sep_elim_right).trans persistent_and_sep.mp
  have hStepExit : (uCode (Extra := singleExtra MyValUR) (codeBase + 8#64) AtomSep.svc0InstrWord ∗ᵢ regsOwnAt mainTid rb2 ∗ᵢ uErased ∗ᵢ uExitIo) ⊢ᵢ wpOneStepMode .div Program.pureMem Φ (wpMode .div Program.pureMem Φ) mainTid E1 (codeBase + 8#64) (threadContOf .div (wpMode .div Program.pureMem Φ) mainTid ⊤) := by
    have h1 := uStepExit (Extra := singleExtra MyValUR) (m := .div) (Φ := Φ) (E := E1) (pc := codeBase + 8#64) (rb := rb2) (W := wpMode .div Program.pureMem Φ) (by decide) (by dsimp [rb2, rb1, rb0, lcCustomCameraInitState, mkV5TestState, AtomSep.MachineRegs.ofState]; decide) fun _ _ _ => ⟨by dsimp [rb2, rb1, rb0, lcCustomCameraInitState, mkV5TestState, AtomSep.MachineRegs.ofState]; decide, trivial⟩
    rw [wpStepMode_eq, wpPreMode_eq, wpPreModeStop_eq, ← wpOneStepMode_eq] at h1; refine h1.trans (wpOneStepMode_mono (fun _ _ _ => .rfl) fun tn => ?_); have hSub : E1 ⊆ (⊤ : CoPset) := fun _ _ => CoPset.mem_full
    cases tn with | done => rw [threadContOf_done, threadContOf_done] | runnable _ => rw [threadContOf_runnable, threadContOf_runnable]; exact wpMode_mask_mono hSub | blocked _ _ => rw [threadContOf_blocked_div, threadContOf_blocked_div]; exact wand_mono .rfl (wpMode_mask_mono hSub)
  have hCodeDup : uCode (Extra := singleExtra MyValUR) (codeBase + 8#64) AtomSep.svc0InstrWord ⊢ᵢ (uCode (codeBase + 8#64) AtomSep.svc0InstrWord ∗ᵢ uCode (codeBase + 8#64) AtomSep.svc0InstrWord) := by
    have hcore : Iris.ORA.core (AtomSep.fragCodeAt (codeBase + 8#64) (leBytes32 AtomSep.svc0InstrWord)) = AtomSep.fragCodeAt (codeBase + 8#64) (leBytes32 AtomSep.svc0InstrWord) := by
      apply AtomSep.MachineFragCore.ext <;> first | rfl | (funext a; change Iris.ORA.core ((AtomSep.fragCodeAt (codeBase + 8#64) (leBytes32 AtomSep.svc0InstrWord)).codeMem a) = _; cases (AtomSep.fragCodeAt (codeBase + 8#64) (leBytes32 AtomSep.svc0InstrWord)).codeMem a <;> rfl)
    haveI : Iris.ORA.CoreId (atTid mainTid (AtomSep.fragCodeAt (codeBase + 8#64) (leBytes32 AtomSep.svc0InstrWord))) := ⟨by change some (Iris.ORA.core (atTid mainTid (AtomSep.fragCodeAt (codeBase + 8#64) (leBytes32 AtomSep.svc0InstrWord)))) = some _; rw [← atTid_core, hcore]⟩
    exact (ownMtFrag_coreId_pers _).trans ((persistent_sep_dup (P := □ᵢ _)).mp.trans (sep_mono intuitionistically_elim intuitionistically_elim))
  refine (uEq (Q := ((ownInG (Extra := singleExtra MyValUR) γ (myAuth 42#64) ∗ᵢ ownInG (Extra := singleExtra MyValUR) γ (myFrag 42#64)) ∗ᵢ uCode (codeBase + 8#64) AtomSep.svc0InstrWord ∗ᵢ regsOwnAt mainTid rb2 ∗ᵢ uErased ∗ᵢ uExitIo ∗ᵢ ownMtFrag (atTid mainTid (AtomSep.fragCodeAt (codeBase + 8#64 + 4#64) (wordsToBytes []))))) (by dsimp only [tail]; ac_rfl)).trans ((sep_mono hAgree (sep_mono hCodeDup .rfl)).trans ?_)
  exact (uEq (Q := ((⌜(42#64 : BitVec 64) = 42#64⌝ᵢ ∗ᵢ ownMtFrag (atTid mainTid (AtomSep.fragCodeAt (codeBase + 8#64 + 4#64) (wordsToBytes [])))) ∗ᵢ ((uCode (codeBase + 8#64) AtomSep.svc0InstrWord ∗ᵢ regsOwnAt mainTid rb2 ∗ᵢ uErased ∗ᵢ uExitIo) ∗ᵢ (ownInG (Extra := singleExtra MyValUR) γ (myFrag 42#64) ∗ᵢ uCode (codeBase + 8#64) AtomSep.svc0InstrWord)))) (by ac_rfl)).trans (sep_elim_right.trans ((sep_mono hStepExit later_intro).trans (wpOneStepMode_frame_r.trans (wpOneStepMode_mono (fun _ _ _ => .rfl) fun _ => sep_comm.mp))))

/-! ## Section 4: Unified Sealed `SepProp` Later Credits + `{Extra}`-Polymorphic `mtV4ConcLogic` -/

/-- Test 4: Sealed `AtomSep.SepProp` now mints `lc 1` via `WpOneStep.step_pure_instr_lc` and opens
    arbitrary non-timeless invariants `inv N I` without `▷` via `WpOneStep.inv_open_lc` and
    `AtomSep.Unified.mtWp_inv_open_lc`, while keeping zero public `Iris` imports. -/
private theorem sealed_sepProp_lc_non_timeless_inv
    (onExit : ProcessOutcome → Prop) (N : AtomSep.Namespace) (pc : BitVec 64)
    (rb : AtomSep.MachineRegs) (I : AtomSep.SepProp) [AtomSep.Objective I]
    (halign : pc.toNat % 4 = 0)
    (hstep2 : (I ∗ AtomSep.regsOwn { rb with x0 := rb.x0 + 1#64 }) ⊢
      AtomSep.WpOneStep onExit (AtomSep.Mask.diff AtomSep.Mask.top N.mask) (pc + 4#64)
        (fun opc => I ∗ ⌜opc = none⌝)) :
    (AtomSep.inv N.mask I ∗ AtomSep.codeAt pc (leBytes32 wAddX0One) ∗ AtomSep.regsOwn rb) ⊢
      AtomSep.MtWp onExit AtomSep.Mask.top pc := by
  have hdec : Arm64.decode wAddX0One = some (.addSubImm .W64 .ADD .x0 .x0 1#12 false) := by decide
  have hstep1 : (AtomSep.codeAt pc (leBytes32 wAddX0One) ∗ AtomSep.regsOwn rb) ⊢
      AtomSep.WpOneStep onExit AtomSep.Mask.top pc
        (fun opc => AtomSep.lc 1 ∗ ⌜opc = some (pc + 4#64)⌝ ∗ AtomSep.regsOwn { rb with x0 := rb.x0 + 1#64 }) :=
    AtomSep.WpOneStep.step_pure_instr_inv_lc (rb := rb) (nextPc := pc + 4#64)
      (rb' := { rb with x0 := rb.x0 + 1#64 }) halign hdec (fun s hrun hpc hrb hfpcr => by
      have hev := evalPureInstr?_sound (s := s) (pc := pc) (inst := .addSubImm .W64 .ADD .x0 .x0 1#12 false)
        (nextPc := pc + 4#64) (rb' := { rb with x0 := rb.x0 + 1#64 }) hpc hfpcr
        (by
          rw [hrb]
          rfl)
      rw [hev]
      exact ⟨by simpa using hrun, rfl, AtomSep.MachineRegs.ofState_applyToState _ s,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  have hrearr : (AtomSep.inv N.mask I ∗ AtomSep.codeAt pc (leBytes32 wAddX0One) ∗ AtomSep.regsOwn rb) ⊢
      ((AtomSep.codeAt pc (leBytes32 wAddX0One) ∗ AtomSep.regsOwn rb) ∗ AtomSep.inv N.mask I) := by
    sep_perm
  refine (hrearr.trans (AtomSep.sepConj_mono_left (AtomSep.inv N.mask I) hstep1)).trans ?_
  refine (AtomSep.WpOneStep.frame_r (AtomSep.inv N.mask I)).trans
    ((AtomSep.WpOneStep.mono fun opc => ?_).trans AtomSep.WpOneStep.to_mtWp)
  refine (by sep_perm : ((AtomSep.lc 1 ∗ ⌜opc = some (pc + 4#64)⌝ ∗ AtomSep.regsOwn { rb with x0 := rb.x0 + 1#64 }) ∗
      AtomSep.inv N.mask I) ⊢
    (⌜opc = some (pc + 4#64)⌝ ∗ AtomSep.inv N.mask I ∗ AtomSep.lc 1 ∗ AtomSep.regsOwn { rb with x0 := rb.x0 + 1#64 })).trans ?_
  refine AtomSep.pure_sepConj_elim_left fun hopc => ?_
  subst hopc
  exact AtomSep.Unified.mtWp_inv_open_lc N.sub_top hstep2 fun opc' => by
    cases opc' with
    | none => exact AtomSep.pure_elim fun _ => AtomSep.Entails.refl _
    | some _ => exact AtomSep.pure_elim fun h => nomatch h

/-- Test 5: `{Extra}`-polymorphic `ProofLib.Arm64.V4.mtV4ConcLogic (singleExtra MyValUR)` opens a
    non-timeless custom-camera invariant directly through `mtV4ConcLogic_inv_acc_lc`. -/
private theorem extra_polymorphic_mtV4ConcLogic_smoke (N : AtomSep.MtIris.Namespace) (γ : Iris.GName) :
    let E := singleExtra MyValUR
    let L := ProofLib.Arm64.V4.mtIpmLogic E
    let C := ProofLib.Arm64.V4.mtV4ConcLogic E
    let I : MtIPropFor E := ▷ᵢ ownInG (Extra := E) γ (myFrag 42#64)
    L.Entails (L.sepConj (C.inv N.mask I) (Iris.LaterCredits.lc 1))
      (C.fupd C.maskTop (C.maskDiff C.maskTop N.mask)
        (L.sepConj I (L.sepImp I (C.fupd (C.maskDiff C.maskTop N.mask) C.maskTop L.emp)))) :=
  ProofLib.Arm64.V4.mtV4ConcLogic_inv_acc_lc (Extra := singleExtra MyValUR) N.mask ⊤ N.sub_top _

end ProofLib.Arm64.Testing.Concurrency.UnifiedV5EndToEndTests
