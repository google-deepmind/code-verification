/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Upper
public import ProofLib.Arm64.Effects.Process
public import ProofLib.Arm64.Process.ElfInit
import ProofLib.Core.V4.Tactics
import ProofLib.Arm64.Effects.Tactics

/-!
# V4 Traced Constant-Time Soundness Witnesses & Negative Regressions (`Arm64CtSoundnessTests`)

Kernel-verified soundness witnesses and negative regression tests for the CPS-traced AArch64 V4
constant-time bridge (`arm64EmitLeakTraced` and `Arm64FnLowerSoundEff`):

1. **Concrete Non-Vacuity Witnesses (constructive inhabitants of `Arm64FnLowerSoundEff`):**
   - `retV4Fn_lowerSoundEff`: real lowered 1-instruction AArch64 `RET` (`0xD65F03C0`) at any
     4-byte-aligned code address `entry` (instantiated at `0x10010`), mapping IR trace `[.pc 0]`
     to machine trace `[.pc entry]`.
   - `retV4Fn_elf_adequacy_ct_unbounded`: full 5-instruction valid 1-segment `ElfImage` at
     `0x10000` (`MSR DIT, #1; BL +12; MOVZ X8, #93; SVC #0; RET`) plugged into
     `elf_adequacy_ct_unbounded` via `retV4Fn_lowerSoundEff` + `fnSpecEffAt_of_wpFn_traced`,
     deriving the exact 7-event CT exit trace including `.pc 0x10010`.
   - `add1V4Fn_lowerSoundEff`: real lowered 2-instruction ALU function (`ADD X0, X0, #1; RET`)
     preserving callee-saved registers and mapping `[.pc 0]` to `[.pc entry, .pc (entry + 4)]`.
   - `ldr64V4Fn_lowerSoundEff`: real lowered 2-instruction memory-load function (`LDR X0, [X0]; RET`)
     handling both initialized `ptsTo` and uninitialized `ptsToUninit` inputs, faithfully flowing
     the loaded address `a` from IR `[.pc 0, .memRead a 8]` to machine
     `[.pc entry, .memRead a 8, .pc (entry + 4)]`.

2. **Concrete Negative Regression Proofs & `.erased` Baselines (rejecting leaky programs & fail-closed traced syscalls):**
   - `leakyBranchDivFn_rejects_secret_independent_traced_wp` + `leakyBranchDivFn_rejects_reproA_pre`
     + `leakyBranchDivFn_accepts_erased`: proves that `if secret == 0 then udiv64(secret, 7) else 1`
     is functionally valid in `.erased` mode yet has **no** secret-independent traced WP proof
     (secret `0` forces `[.pc 0, .pc 0, .pc 1, .pc 1, .divOp .W64 false 0 7]` while secret `1`
     forces `[.pc 0, .pc 0, .pc 0, .pc 2]`).
   - `secretLoadFn_rejects_secret_independent_traced_wp` + `secretLoadFn_accepts_guarded_erased`:
     proves on the guarded domain `sec = 0#64 ∨ sec = 8#64` that `load .w64 (0x10000 + secret)` is
     accepted in `.erased` mode yet has **no** secret-independent traced WP proof (secret `0` forces
     `[.pc 0, .memRead 0x10000 8]` while secret `8` forces `[.pc 0, .memRead 0x10008 8]`).
   - `leakySyscallExitFn_rejects_traced_wp`, `leakyBranchThenGetpidFn_rejects_traced_wp`,
     `getpid0Fn_rejects_traced_wp`: proves that V4 IR `Op.syscall` fails closed in `.traced` mode
     (preventing the double-`ctTraceOwn` collision that would otherwise accept leaky syscall programs
     vacuously).
   - `pureDivFn_rejects_secret_independent_traced_wp` &
     `leakySwitchFn_rejects_secret_independent_traced_wp`: proves standalone `.divOp` (without
     `condBr`) and same-target `.switch` leak their secret operands/arms in `.traced` mode.
-/

set_option autoImplicit false

open _root_.Arm64 _root_.Arm64.Process AtomSep AtomSep.ABI.V2 AtomSep.Effects AtomSep.Process
open ProofLib.V4 ProofLib.Arm64.V4

namespace ProofLib.Arm64.Testing.V4.Soundness

/-! ## 0. Machine Instruction Words & Decode Lemmas -/

public section

/-- `MSR DIT, #1` (`0xd503415f`). -/
@[expose] def msrDit1Word : BitVec 32 := 0xd503415f#32

/-- `BL +12` (`0x94000003`, jumping from `0x10004` to `0x10010`). -/
@[expose] def bl12Word : BitVec 32 := 0x94000003#32

/-- `MOVZ X8, #93` (`0xD2800BA8`, Linux `SYS_exit`). -/
@[expose] def movzX8ExitWord : BitVec 32 := 0xD2800BA8#32

/-- `SVC #0` (`0xD4000001`). -/
@[expose] def svc0Word : BitVec 32 := 0xD4000001#32

/-- `RET` (`0xD65F03C0`, returns to `X30`). -/
@[expose] def retWord : BitVec 32 := 0xD65F03C0#32

/-- `ADD X0, X0, #1` (`0x91000400`). -/
@[expose] def addX0Imm1Word : BitVec 32 := 0x91000400#32

/-- `LDR X0, [X0]` (`0xF9400000`). -/
@[expose] def ldrX0X0Word : BitVec 32 := 0xF9400000#32

end

private theorem decode_msrDit1Word :
    Arm64.decode msrDit1Word = some (.msrDitImm 1#4) := by decide

private theorem decode_bl12Word :
    Arm64.decode bl12Word = some (.bl 12#64) := by decide

private theorem decode_movzX8ExitWord :
    Arm64.decode movzX8ExitWord = some (.moveWide .W64 .MOVZ (.gpr 8#5) 93#16 0) := by decide

private theorem decode_retWord :
    Arm64.decode retWord = some (.ret (.gpr 30#5)) := by decide

private theorem decode_addX0Imm1Word :
    Arm64.decode addX0Imm1Word =
      some (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 0#5) 1#12 false) := by decide

private theorem decode_ldrX0X0Word :
    Arm64.decode ldrX0X0Word =
      some (.ldr .W64 .X64 false (.gpr 0#5) (.Offset (.gpr 0#5) 0#64)) := by decide

private theorem calleeSavedPreservedFor_refl (flavor : AbiFlavor) (rb : MachineRegs) :
    CalleeSavedPreservedFor flavor rb rb := by
  cases flavor with
  | sysv => constructor <;> rfl
  | fixedX18 => exact ⟨by constructor <;> rfl, rfl⟩
  | goInternal => exact ⟨rfl, rfl, rfl⟩

private theorem calleeSavedPreservedFor_writeX0 (flavor : AbiFlavor) (rb : MachineRegs) (v : BitVec 64) :
    CalleeSavedPreservedFor flavor rb { rb with x0 := v } := by
  cases flavor with
  | sysv => constructor <;> rfl
  | fixedX18 => exact ⟨by constructor <;> rfl, rfl⟩
  | goInternal => exact ⟨rfl, rfl, rfl⟩

private theorem ctTrace?_pc (a : BitVec 64) :
    ctTrace? ([Effect.pc a] : List Effect) = some [Effect.pc a] := rfl

private theorem ctTrace?_pc_memRead (a b : BitVec 64) (n : Nat) :
    ctTrace? ([Effect.pc a, Effect.memRead b n] : List Effect) =
      some [Effect.pc a, Effect.memRead b n] := rfl

private theorem memAccessBytes_pc_memRead (a b : BitVec 64) (n : Nat) :
    memAccessBytes ([Effect.pc a, Effect.memRead b n] : List Effect) = n := by
  rw [memAccessBytes_cons, memAccessBytes_pc, memAccessBytes_memRead, Nat.zero_add]

private theorem wand_supply {A B C : SepProp} :
    (B ∗ (A -∗ (B -∗ C))) ⊢ (A -∗ C) := by
  refine sepImp_intro ?_
  refine Entails.trans (by sep_perm : ((B ∗ (A -∗ (B -∗ C))) ∗ A) ⊢ (B ∗ ((A -∗ (B -∗ C)) ∗ A))) ?_
  refine Entails.trans (sepConj_mono_right B (sepImp_mp A (B -∗ C))) ?_
  rw [sepConj_comm B (B -∗ C)]
  exact sepImp_mp B C

private theorem wand_mono_rhs {A B C : SepProp} (h : B ⊢ C) :
    (A -∗ B) ⊢ (A -∗ C) :=
  sepImp_intro (Entails.trans (sepImp_mp A B) h)

/-! ## 1. Witness 1: Concrete `Arm64FnLowerSoundEff` Inhabitant for 1-Instruction `RET` -/

public section

/-- Minimal 0-argument, 0-return V4 function returning immediately. -/
@[expose] def retV4Fn : V4Fn where
  cc := 0
  entry := 0
  allocas := []
  blocks := [{ params := [], ops := [], term := .ret [] }]

/-- **Non-vacuity Witness 1**: constructive inhabitant of `Arm64FnLowerSoundEff` for `retV4Fn`
    lowered to `RET` (`0xD65F03C0`) at any 4-byte-aligned address `entry`, mapping IR trace
    `[.pc 0]` to machine trace `[.pc entry]`. -/
theorem retV4Fn_lowerSoundEff (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (entry : BitVec 64) (halign : entry.toNat % 4 = 0) :
    Arm64FnLowerSoundEff
      (codeAt entry (leBytes32 retWord) ∗ ctModeCtx)
      envCtx cfg entry (CallSig.c 0 0 0 .sysv) (fun _ => [.pc entry]) retV4Fn := by
  intro onExit rb cap ct0 P post tailPost _hsp _hcap hWp
  let ctx : SepProp := codeAt entry (leBytes32 retWord) ∗ ctModeCtx
  let retPost : BitVec 64 → SepProp := fun pc' =>
    ⌜pc' = rb.x30⌝ ∗
    ∃ₛ rb' : MachineRegs,
      ⌜CalleeSavedPreservedFor (CallSig.c 0 0 0 .sysv).flavor rb rb'⌝ ∗
      regsOwn rb' ∗ StackBelow rb.sp cap ∗
      ∃ₛ irDelta : List Effect,
        ctTraceOwn (ct0 ++ [.pc entry]) ∗
        (post (((CallSig.c 0 0 0 .sysv).readRets rb').map ctAbiValToV4Val) irDelta ∨ₛ
          tailPost (((CallSig.c 0 0 0 .sysv).readRets rb').map ctAbiValToV4Val) irDelta)
  rw [ReachesEff.iff_execAtEff]
  have hWp1 :
      (ctx ∗ P) ⊢
        (ctTraceOwn (ct0 ++ []) -∗
          ((ditOwn .discarded true ∗ memCredits 0) ∗
            (∃ₛ ct : List Effect, ctTraceOwn ct ∗
              (ctTraceOwn (ct ++ [.pc 0#64]) -∗
                (∃ₛ d : List Effect, ctTraceOwn (ct0 ++ d) ∗ post [] d))))) := by
    refine sepImp_intro ?_
    rw [List.append_nil]
    have h0 := hWp (fun _ => 0#64)
    have h1 := Entails.trans h0 (sepForall_elim _ 1)
    have hArgs : ((CallSig.c 0 0 0 .sysv).readArgs rb).map ctAbiValToV4Val = [] := rfl
    rw [hArgs] at h1
    change ((ctx ∗ P) ∗ ctTraceOwn ct0) ⊢ _
    refine Entails.trans (by sep_perm : ((ctx ∗ P) ∗ ctTraceOwn ct0) ⊢ (ctx ∗ P ∗ ctTraceOwn ct0)) ?_
    refine Entails.trans h1 ?_
    dsimp only [wpBlockFuel, retV4Fn, List.getElem?_cons_zero, wpOps, wpTerm, envGetList, List.map,
      arm64V4Arch, arm64EmitLeakTraced, arm64LeakToEffects?, arm64LeakMemBytes]
    rw [sepConj_assoc]
    exact Entails.rfl
  have hDup : ctx ⊢ (ctx ∗ ctx) := by
    rw [← pers_dup ctx]; exact Entails.rfl
  refine Entails.trans
    (sepConj_mono_left _ (sepConj_mono_left _ hDup)) ?_
  refine Entails.trans (by
    change (((ctx ∗ ctx) ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ P ∗ ctTraceOwn ct0) ∗
        (∀ₛ pc', retPost pc' -∗ ExecAtEff onExit pc')) ⊢ _
    sep_perm :
      (((ctx ∗ ctx) ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ P ∗ ctTraceOwn ct0) ∗
        (∀ₛ pc', retPost pc' -∗ ExecAtEff onExit pc')) ⊢
      ((ctx ∗ P) ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ctTraceOwn ct0 ∗
        (∀ₛ pc', retPost pc' -∗ ExecAtEff onExit pc')))) ?_
  refine Entails.trans (sepConj_mono_left _ hWp1) ?_
  refine Entails.trans (by
    dsimp only [ctx, ctModeCtx]
    simp only [List.append_nil, memCredits_zero]
    sep_perm :
      _ ⊢
      ((effectsIgnored ∗ syscallTraceIgnored ∗ ctTraceOwn (ct0 ++ []) ∗ memCredits 0) ∗
        (ctTraceOwn (ct0 ++ []) -∗
          ((ditOwn .discarded true ∗ memCredits 0) ∗
            (∃ₛ ct : List Effect, ctTraceOwn ct ∗
              (ctTraceOwn (ct ++ [.pc 0#64]) -∗
                (∃ₛ d : List Effect, ctTraceOwn (ct0 ++ d) ∗ post [] d))))) ∗
        (codeAt entry (leBytes32 retWord) ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          (∀ₛ pc', retPost pc' -∗ ExecAtEff onExit pc')))) ?_
  refine ExecAtEff.ct_virtual_peel ct0 [] [] 0 rfl rfl ?_
  refine Entails.trans (by sep_perm :
      _ ⊢
      ((effectsIgnored ∗ syscallTraceIgnored ∗ ctTraceOwn (ct0 ++ []) ∗ memCredits 0) ∗
        (ctTraceOwn (ct0 ++ []) -∗
          (∃ₛ ct : List Effect, ctTraceOwn ct ∗
            (ctTraceOwn (ct ++ [.pc 0#64]) -∗
              (∃ₛ d : List Effect, ctTraceOwn (ct0 ++ d) ∗ post [] d)))) ∗
        (codeAt entry (leBytes32 retWord) ∗ ditOwn .discarded true ∗ memCredits 0 ∗
          regsOwn rb ∗ StackBelow rb.sp cap ∗
          (∀ₛ pc', retPost pc' -∗ ExecAtEff onExit pc')))) ?_
  refine ExecAtEff.ct_virtual_step_ct ct0 [] [] [.pc 0#64] 0 rfl rfl ?_
  rw [List.nil_append]
  have hRet := step_ret_ct (onExit := onExit) (pc := entry) (word := retWord)
    (rn := .gpr 30#5) (rb := rb) (dq := .discarded) (ct0 := ct0) halign decode_retWord
  have hRetFr := ReachesEffAt.frame
    (syscallTraceIgnored ∗ memCredits 0 ∗ memCredits 0 ∗ StackBelow rb.sp cap ∗
      (ctTraceOwn (ct0 ++ [.pc 0#64]) -∗ (∃ₛ d : List Effect, ctTraceOwn (ct0 ++ d) ∗ post [] d)) ∗
      (∀ₛ pc', retPost pc' -∗ ExecAtEff onExit pc'))
    hRet
  refine ReachesEffAt.to_exec
    (ReachesEffAt.conseq (by rw [List.append_nil]; sep_perm) hRetFr Entails.rfl) ?_
  have hReadLr : rb.readReg64 (.gpr 30#5) = rb.x30 := rfl
  rw [hReadLr]
  refine Entails.trans (by sep_perm :
      _ ⊢
      ((effectsIgnored ∗ syscallTraceIgnored ∗ ctTraceOwn (ct0 ++ [.pc entry]) ∗ memCredits 0) ∗
        (ctTraceOwn (ct0 ++ [.pc 0#64]) -∗ (∃ₛ d : List Effect, ctTraceOwn (ct0 ++ d) ∗ post [] d)) ∗
        (ditOwn .discarded true ∗ memCredits 0 ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          (∀ₛ pc', retPost pc' -∗ ExecAtEff onExit pc')))) ?_
  refine ExecAtEff.ct_virtual_extract ct0 [.pc entry] [.pc 0#64] 0 rfl rfl ?_
  have hCont :
      (∀ₛ pc', retPost pc' -∗ ExecAtEff onExit pc') ⊢
        (retPost rb.x30 -∗ ExecAtEff onExit rb.x30) :=
    sepForall_elim _ rb.x30
  have hMkPost :
      (regsOwn rb ∗ StackBelow rb.sp cap ∗ ctTraceOwn (ct0 ++ [.pc entry]) ∗ post [] [.pc 0#64]) ⊢
        retPost rb.x30 := by
    dsimp only [retPost]
    refine pure_sepConj_intro_left rfl ?_
    refine Entails.trans ?_ (sepExists_intro _ rb)
    refine pure_sepConj_intro_left (calleeSavedPreservedFor_refl .sysv rb) ?_
    refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
    refine Entails.trans ?_ (sepExists_intro _ [.pc 0#64])
    refine sepConj_mono_right _ ?_
    exact sepOr_intro_left _ _
  refine Entails.trans (by sep_perm :
      _ ⊢
      (((∀ₛ pc', retPost pc' -∗ ExecAtEff onExit pc') ∗
          (regsOwn rb ∗ StackBelow rb.sp cap ∗ ctTraceOwn (ct0 ++ [.pc entry]) ∗ post [] [.pc 0#64])) ∗
        (effectsIgnored ∗ syscallTraceIgnored ∗ memCredits 0 ∗ ditOwn .discarded true ∗ memCredits 0))) ?_
  refine ExecAtEff.frame_drop _ ?_
  exact Entails.trans (sepConj_mono hCont hMkPost) (sepImp_mp _ _)

/-! ## 2. Witness 2: End-to-End 5-Instruction ELF Adequacy (`elf_adequacy_ct_unbounded`) -/

/-- Base address of the 5-instruction witness binary (`0x10000`). -/
@[expose] def retElfProgBase : BitVec 64 := 0x10000#64

/-- Address of the lowered `retV4Fn` subroutine (`0x10010`: `RET`). -/
@[expose] def retElfSubEntry : BitVec 64 := 0x10010#64

/-- 5-instruction binary: `MSR DIT, #1; BL +12; MOVZ X8, #93; SVC #0; RET`. -/
@[expose] def retElfProgBytes : List (BitVec 8) :=
  leBytes32 msrDit1Word ++ leBytes32 bl12Word ++ leBytes32 movzX8ExitWord ++
    leBytes32 svc0Word ++ leBytes32 retWord

/-- Single page-aligned RX segment containing `retElfProgBytes`. -/
@[expose] def retElfSeg : Snapshot.Region where
  start := retElfProgBase
  perm := Perm.rx
  bytes := retElfProgBytes ++ List.replicate (4096 - 20) 0#8
  nonAnonLen := 4096

/-- Valid 1-segment static ELF64 image executing `MSR DIT, #1; BL +12; MOVZ X8, #93; SVC #0`
    calling `retV4Fn` at `0x10010`. -/
@[expose] def retElfImg : ElfImage where
  entry := retElfProgBase
  phdrVaddr := retElfProgBase
  phent := 56
  phnum := 1
  segments := [retElfSeg]
  brkStart := 0x11000#64

end

private theorem retElfProgBytes_len : retElfProgBytes.length = 20 := by decide

private theorem retElfSeg_len : retElfSeg.bytes.length = 4096 := by
  dsimp only [retElfSeg]
  rw [List.length_append, retElfProgBytes_len, List.length_replicate]

private theorem retElfImg_wellFormed : retElfImg.WellFormed = true := by
  have hstart : retElfSeg.start = 0x10000#64 := rfl
  have hperm : retElfSeg.perm = Perm.rx := rfl
  dsimp only [ElfImage.WellFormed, ElfImage.WellFormedFor, retElfImg,
    regionsDisjointAndAlignedFor, regionAlignedValidFor, entryInExecRegionFor,
    arm64ElfCfg, retElfProgBase, AsmCore.Obj.pageSize, List.isEmpty, List.all, List.any]
  rw [retElfSeg_len, hstart, hperm]
  decide

private theorem retElfImg_brk_le : retElfImg.brkStart.toNat ≤ STACK_BASE_MIN := by decide

private theorem loadState_mem_eq {img : ElfImage} {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : State}
    (hvalid : inputs.Valid) (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hload : img.loadState inputs cpu = .ok s0) :
    s0.mem = (⟨Snapshot.loadCellAt (img.segments ++ [{
      start := execveInitialSp inputs
      perm  := Perm.rw
      bytes := execveFrameBytes inputs img.phdrVaddr img.phent img.phnum img.entry }])⟩ : Memory).mapZero
      (execveStackBase inputs) inputs.init.stackSize := by
  have hb := execve_nat_bounds hvalid
  have hbld_ok := buildInitialStack_eq_ok (img := img) hvalid (by omega)
  have hrlim := rlimits_eq_default_of_valid hvalid
  unfold ElfImage.loadState at hload
  dsimp only at hload
  obtain ⟨_, hload⟩ := ElfInitCore.except_ite_err_ok hload
  obtain ⟨_, hload⟩ := ElfInitCore.except_ite_err_ok hload
  obtain ⟨_, hload⟩ := ElfInitCore.except_ite_err_ok hload
  obtain ⟨⟨sp, stackRegion⟩, hbld, hok⟩ := ElfInitCore.except_bind_ok hload
  rw [hbld_ok] at hbld
  injection hbld with hpair
  injection hpair with hsp hreg
  subst hsp hreg
  simp only [hrlim, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hok
  injection hok with hs0
  subst hs0
  rfl

private theorem retElfImg_carve_world {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : State}
    (hvalid : inputs.Valid)
    (hload : retElfImg.loadState inputs cpu = .ok s0) :
    fullStateWorld s0 ⊢
      |==> (codeAt retElfProgBase retElfProgBytes ∗
            regsOwn (initMachineRegs s0.sp) ∗
            StackBelow s0.sp (s0.sp.toNat - execveStackBaseNat inputs) ∗
            stdoutStream [] ∗
            stderrStream [] ∗
            fsEntries .full (initFsState inputs).entries) := by
  have hprops := loadState_state_props hvalid retElfImg_brk_le hload
  have hregs := hprops.2.2.2.2.2.2.2.1
  have hfs := hprops.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have htr := hprops.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hb := execve_nat_bounds hvalid
  have hmem := loadState_mem_eq hvalid retElfImg_brk_le hload
  have hsplit_mem :
      memPool s0.mem (fun _ => true) =
        (memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ∗
         memPool s0.mem (fun a => decide (STACK_BASE_MIN ≤ a.toNat))) :=
    memPool_split_at_bound s0.mem STACK_BASE_MIN
  have htext_sub : ∀ a, addrRangeDom retElfProgBase retElfProgBytes.length a = true →
      decide (a.toNat < STACK_BASE_MIN) = true := by
    intro a ha
    rw [retElfProgBytes_len] at ha
    have hlt : (a - retElfProgBase).toNat < 20 := by simpa [addrRangeDom] using ha
    have hbase : retElfProgBase.toNat = 0x10000 := rfl
    have hmin_gt : 0x10000 + 20 ≤ STACK_BASE_MIN := by decide
    have hstk_lt : STACK_BASE_MIN < 2 ^ 64 := by decide
    have ha_lt : a.toNat < STACK_BASE_MIN := by
      by_cases hge : retElfProgBase.toNat ≤ a.toNat
      · have hsub : (a - retElfProgBase).toNat = a.toNat - retElfProgBase.toNat := by
          rw [BitVec.toNat_sub]; omega
        omega
      · have hsub : (a - retElfProgBase).toNat = 2 ^ 64 - retElfProgBase.toNat + a.toNat := by
          rw [BitVec.toNat_sub]; omega
        omega
    exact decide_eq_true ha_lt
  have hrx : ∀ i (hi : i < retElfProgBytes.length),
      s0.mem.perm (retElfProgBase + BitVec.ofNat 64 i) = some Perm.rx ∧
      s0.mem.isLazyFree (retElfProgBase + BitVec.ofNat 64 i) = false ∧
      s0.mem.read8 (retElfProgBase + BitVec.ofNat 64 i) = retElfProgBytes[i]'hi := by
    intro i hi
    have hi20 : i < 20 := retElfProgBytes_len ▸ hi
    have haddr_lt_stk : (retElfProgBase + BitVec.ofNat 64 i).toNat < execveStackBaseNat inputs := by
      have hbase : retElfProgBase.toNat = 0x10000 := rfl
      have hmin_gt : 0x10000 + 20 ≤ STACK_BASE_MIN := by decide
      have hadd : (retElfProgBase + BitVec.ofNat 64 i).toNat = 0x10000 + i := by
        rw [BitVec.toNat_add]; simp [hbase]; omega
      omega
    have hnotZero : ((retElfProgBase + BitVec.ofNat 64 i) - execveStackBase inputs).toNat <
        inputs.init.stackSize → False := by
      intro hlt
      have hsub : ((retElfProgBase + BitVec.ofNat 64 i) - execveStackBase inputs).toNat =
          2 ^ 64 - (execveStackBase inputs).toNat + (retElfProgBase + BitVec.ofNat 64 i).toNat := by
        rw [BitVec.toNat_sub]
        have hsb : (execveStackBase inputs).toNat = execveStackBaseNat inputs := by
          simp [execveStackBase, execveStackBaseNat, ElfInitCore.execveStackBase,
            ElfInitCore.execveStackBaseNat]
          omega
        omega
      have hsb : (execveStackBase inputs).toNat = execveStackBaseNat inputs := by
        simp [execveStackBase, execveStackBaseNat, ElfInitCore.execveStackBase,
          ElfInitCore.execveStackBaseNat]
        omega
      have hlim : TASK_SIZE = 2 ^ 48 := rfl
      omega
    have hdiff : ((retElfProgBase + BitVec.ofNat 64 i) - retElfProgBase).toNat = i := by
      have : (retElfProgBase + BitVec.ofNat 64 i) - retElfProgBase = BitVec.ofNat 64 i := by bv_omega
      rw [this]; simp; omega
    have hcell :
        s0.mem.cells (retElfProgBase + BitVec.ofNat 64 i) =
          some (some (Perm.rx, { anon := false, lazyFree := false }), retElfProgBytes[i]'hi) := by
      rw [hmem]
      simp only [Mem.mapZero]
      have hcond : decide (((retElfProgBase + BitVec.ofNat 64 i) - execveStackBase inputs).toNat <
          inputs.init.stackSize) = false := decide_eq_false hnotZero
      rw [hcond, Bool.false_and]
      simp only [Bool.false_eq_true, ↓reduceIte]
      change Snapshot.loadCellAt (retElfSeg :: _) (retElfProgBase + BitVec.ofNat 64 i) = _
      unfold Snapshot.loadCellAt
      have hlt_seg : ((retElfProgBase + BitVec.ofNat 64 i) - retElfSeg.start).toNat <
          retElfSeg.bytes.length := by
        change ((retElfProgBase + BitVec.ofNat 64 i) - retElfProgBase).toNat < _
        rw [hdiff, retElfSeg_len]; omega
      have hlt_na : ((retElfProgBase + BitVec.ofNat 64 i) - retElfSeg.start).toNat <
          retElfSeg.nonAnonLen := by
        change ((retElfProgBase + BitVec.ofNat 64 i) - retElfProgBase).toNat < 4096
        rw [hdiff]; omega
      simp only [List.findSome?, hlt_seg, hlt_na, ↓reduceDIte, ↓reduceIte]
      have hget : retElfSeg.bytes[
            ((retElfProgBase + BitVec.ofNat 64 i) - retElfSeg.start).toNat]'hlt_seg =
          retElfProgBytes[i]'hi := by
        simp only [retElfSeg, hdiff]
        exact List.getElem_append_left hi
      rw [hget]
      rfl
    exact ⟨by simp [Mem.perm, hcell], by simp [Mem.isLazyFree, hcell], by simp [Mem.read8, hcell]⟩
  have hcarve_text :
      memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
        codeAt retElfProgBase retElfProgBytes := by
    rw [memPool_carve s0.mem htext_sub]
    rw [memPool_range_rx s0.mem retElfProgBase retElfProgBytes (by rw [retElfProgBytes_len]; decide) hrx]
    exact Entails.trans (sepConj_elim_left _ _) (sepConj_elim_left _ _)
  have hstack_carve :
      memPool s0.mem (fun a => decide (STACK_BASE_MIN ≤ a.toNat)) ⊢
        |==> StackBelow s0.sp (s0.sp.toNat - execveStackBaseNat inputs) :=
    Entails.trans (loadState_stack_extract hvalid retElfImg_brk_le hload)
      (bupd_mono (sepConj_elim_left _ _))
  have hmem_upd :
      memPool s0.mem (fun _ => true) ⊢
        |==> (codeAt retElfProgBase retElfProgBytes ∗
              StackBelow s0.sp (s0.sp.toNat - execveStackBaseNat inputs)) := by
    rw [hsplit_mem]
    exact Entails.trans (sepConj_mono hcarve_text hstack_carve) (bupd_frame_l _ _)
  rw [fullStateWorld_eq, stateBaseWorld_eq, hregs, hfs, htr]
  have hstdout_eq : ProcessOutcome.traceStreamBytes .stdout [] = [] := rfl
  have hstderr_eq : ProcessOutcome.traceStreamBytes .stderr [] = [] := rfl
  rw [hstdout_eq, hstderr_eq]
  refine Entails.trans (by
    sep_cancel :
      (stdinStream (initFsState inputs).stdin ∗ fdOwn 1#64 .full stdioOutFdEntry ∗ fdOwn 2#64 .full stdioOutFdEntry ∗
          (regsOwn (initMachineRegs s0.sp) ∗ tpidrOwn .full s0.tpidrEl0 ∗
           brkOwn s0.brkStart s0.brk ∗ physMem s0.physMemAvail ∗
           fdCredit (countFreeDynamicFds (initFsState inputs)) ∗
           vaSlots (countFreeVaSlots s0.mem) ∗ sigActionsOwn s0.sigActions ∗
           sigAltStackOwn s0.sigAltStack ∗ sigMaskOwn s0.sigMask ∗ sigPendingOwn s0.sigPending ∗
           stdoutStream [] ∗ stderrStream [] ∗ fsEntries .full (initFsState inputs).entries ∗
           memPool s0.mem (fun _ => true))) ⊢
      (memPool s0.mem (fun _ => true) ∗
        (regsOwn (initMachineRegs s0.sp) ∗ stdoutStream [] ∗ stderrStream [] ∗
          fsEntries .full (initFsState inputs).entries))) ?_
  refine Entails.trans (sepConj_mono_left _ hmem_upd) ?_
  refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
  sep_perm

private theorem retElfProgBytes_split :
    codeAt retElfProgBase retElfProgBytes =
      (codeAt 0x10000#64 (leBytes32 msrDit1Word) ∗
       codeAt 0x10004#64 (leBytes32 bl12Word) ∗
       codeAt 0x10008#64 (leBytes32 movzX8ExitWord) ∗
       codeAt 0x1000c#64 (leBytes32 svc0Word) ∗
       codeAt 0x10010#64 (leBytes32 retWord)) := by
  dsimp only [retElfProgBytes, retElfProgBase]
  rw [List.append_assoc, List.append_assoc, List.append_assoc,
    codeAt_append (by decide),
    show (0x10000#64 : BitVec 64) + BitVec.ofNat 64 (leBytes32 msrDit1Word).length = 0x10004#64 by decide,
    codeAt_append (by decide),
    show (0x10004#64 : BitVec 64) + BitVec.ofNat 64 (leBytes32 bl12Word).length = 0x10008#64 by decide,
    codeAt_append (by decide),
    show (0x10008#64 : BitVec 64) + BitVec.ofNat 64 (leBytes32 movzX8ExitWord).length = 0x1000c#64 by decide,
    codeAt_append (by decide),
    show (0x1000c#64 : BitVec 64) + BitVec.ofNat 64 (leBytes32 svc0Word).length = 0x10010#64 by decide]

public section

/-- **Non-vacuity Witness 2 (End-to-End Whole-ELF Adequacy)**:
    Plugs the concrete `retV4Fn_lowerSoundEff` witness through `fnSpecEffAt_of_wpFn_traced` and
    `elf_adequacy_ct_unbounded` on the exact 5-instruction binary
    (`MSR DIT, #1; BL +12; MOVZ X8, #93; SVC #0; RET`), proving that every valid run terminates
    with a 7-event projected CT trace containing `.pc 0x10010` — directly demonstrating complete
    end-to-end consistency (refuting the vacuity of the broken pre-fix contract). -/
theorem retV4Fn_elf_adequacy_ct_unbounded
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (inputs : ProcessInputs) (hvalid : inputs.Valid)
    (cpu : CpuProfile) (hdit : cpu.dit = true) :
    ∃ s0 : State,
      retElfImg.loadState inputs cpu = .ok s0 ∧
      ProcessRunsTo Program.pureMem (MtState.ofSingle s0)
        (fun out => out.signal = none ∧ out.stdout = [] ∧ out.stderr = [] ∧
          out.fs.entries = (initFsState inputs).entries)
        (fun _ => False)
        (fun _ tr =>
          ∃ x0 : BitVec 64,
            ctTrace? tr = some
              [.pc 0x10000#64, .pc 0x10004#64, .pc 0x10010#64, .pc 0x10008#64, .pc 0x1000c#64,
               .svcObs 93#64 [x0], .syscall (.exit (x0 &&& 0xff#64))] ∧
            (ctTrace? tr).map List.length = some 7) := by
  obtain ⟨s0, hload⟩ := loadState_ok_of_valid retElfImg_wellFormed retElfImg_brk_le hvalid cpu
  refine ⟨s0, hload, ?_⟩
  have htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT := by
    have hb := execve_nat_bounds hvalid
    have : TASK_SIZE ≤ USER_VA_LIMIT := by decide
    omega
  refine elf_loadState_adequacy_eff_unbounded_at_cpu .gib64 htop
    (rlimits_eq_default_of_valid hvalid) hload ?_
  rw [fullStateWorldAt_gib64]
  have hcpuDit : cpuProfileOwn s0.cpu ⊢ cpuDit :=
    cpuDit_of_profile ((loadState_cpu_eq hload).symm ▸ hdit)
  have hprops := loadState_state_props hvalid retElfImg_brk_le hload
  have hspAlign : s0.sp.toNat % 16 = 0 := hprops.2.2.2.2.1
  let cap := s0.sp.toNat - execveStackBaseNat inputs
  let onExit : ProcessOutcome → List Effect → Prop := fun out tr =>
    (out.signal = none ∧ out.stdout = [] ∧ out.stderr = [] ∧
      out.fs.entries = (initFsState inputs).entries) ∧
    (∃ x0 : BitVec 64,
      ctTrace? tr = some
        [.pc 0x10000#64, .pc 0x10004#64, .pc 0x10010#64, .pc 0x10008#64, .pc 0x1000c#64,
         .svcObs 93#64 [x0], .syscall (.exit (x0 &&& 0xff#64))] ∧
      (ctTrace? tr).map List.length = some 7)
  have hInit :
      ((fullStateWorld s0 ∗ cpuProfileOwn s0.cpu) ∗
        (effectsOwn [] ∗ ctTraceOwn [] ∗ syscallTraceOwn [] ∗ ditOwn .full false ∗
          memCreditsUnbounded)) ⊢
        |==> ((codeAt retElfProgBase retElfProgBytes ∗
                regsOwn (initMachineRegs s0.sp) ∗
                StackBelow s0.sp (s0.sp.toNat - execveStackBaseNat inputs) ∗
                stdoutStream [] ∗ stderrStream [] ∗
                fsEntries .full (initFsState inputs).entries) ∗
              cpuDit ∗
              (ctUnboundedCtx ∗ ctTraceOwn [] ∗ ditOwn .full false)) := by
    refine Entails.trans (sepConj_mono (sepConj_mono (retElfImg_carve_world hvalid hload) hcpuDit)
      enter_ctUnboundedCtx) ?_
    refine Entails.trans (sepConj_mono_left _ (bupd_frame_r _ _)) ?_
    refine Entails.trans (bupd_frame_r _ _) ?_
    refine Entails.trans (bupd_mono (bupd_frame_l _ _)) ?_
    rw [bupd_trans]
    exact bupd_mono (by sep_perm)
  refine ExecAtEff.bupd_left hInit ?_
  change _ ⊢ ExecAtEff onExit 0x10000#64
  rw [retElfProgBytes_split]
  -- Step 1: `0x10000: MSR DIT, #1`
  have hStep1 := ReachesEffAt.frame
    (codeAt 0x10004#64 (leBytes32 bl12Word) ∗ codeAt 0x10008#64 (leBytes32 movzX8ExitWord) ∗
      codeAt 0x1000c#64 (leBytes32 svc0Word) ∗ codeAt 0x10010#64 (leBytes32 retWord) ∗
      syscallTraceIgnored ∗ memCreditsUnbounded ∗ regsOwn (initMachineRegs s0.sp) ∗
      StackBelow s0.sp cap ∗ stdoutStream [] ∗ stderrStream [] ∗
      fsEntries .full (initFsState inputs).entries)
    (step_msr_dit_ct (onExit := onExit) (pc := 0x10000#64) (word := msrDit1Word)
      (imm4 := 1#4) (oldDit := false) (ct0 := []) (by decide) decode_msrDit1Word)
  refine ReachesEffAt.to_exec
    (ReachesEffAt.conseq (by unfold ctUnboundedCtx; sep_perm) hStep1 Entails.rfl) ?_
  change _ ⊢ ExecAtEff onExit 0x10004#64
  -- Freeze `ditOwn .full true` into persistent `ditOwn .discarded true`
  refine ExecAtEff.bupd_left
    (Entails.trans (by sep_perm :
        _ ⊢
        (ditOwn .full true ∗
          (codeAt 0x10004#64 (leBytes32 bl12Word) ∗ codeAt 0x10008#64 (leBytes32 movzX8ExitWord) ∗
           codeAt 0x1000c#64 (leBytes32 svc0Word) ∗ codeAt 0x10010#64 (leBytes32 retWord) ∗
           effectsIgnored ∗ syscallTraceIgnored ∗ memCreditsUnbounded ∗
           ctTraceOwn [.pc 0x10000#64] ∗ regsOwn (initMachineRegs s0.sp) ∗
           StackBelow s0.sp cap ∗ stdoutStream [] ∗ stderrStream [] ∗
           fsEntries .full (initFsState inputs).entries)))
      (Entails.trans (sepConj_mono_left _ (ditOwn_persist .full true)) (bupd_frame_r _ _))) ?_
  -- Lift `retV4Fn_lowerSoundEff` via `fnSpecEffAt_of_wpFn_traced`
  let retSpec : CallSpec :=
    { sig := CallSig.c 0 0 0 .sysv, pre := fun _ => emp, post := fun _ _ => emp }
  let subCtx : SepProp := codeAt retElfSubEntry (leBytes32 retWord) ∗ ctModeCtx
  have hSubWp :
      ∀ (args : List AbiVal) (ab : AllocaId → BitVec 64),
        args.length = retSpec.sig.argLocs.length →
        (subCtx ∗ retSpec.pre args ∗ ctTraceOwn [.pc 0x10000#64, .pc 0x10004#64] ∗
          ditOwn .discarded true) ⊢
          wpFn arm64V4Arch .traced envCtx cfg retV4Fn ab
            (fun rets => retSpec.post args (rets.map ctV4ValToAbiVal) ∗
              ctTraceOwn ([.pc 0x10000#64, .pc 0x10004#64] ++ [.pc 0#64]) ∗
              ditOwn .discarded true)
            (fun rets => retSpec.post args (rets.map ctV4ValToAbiVal) ∗
              ctTraceOwn ([.pc 0x10000#64, .pc 0x10004#64] ++ [.pc 0#64]) ∗
              ditOwn .discarded true)
            onExit (args.map ctAbiValToV4Val) := by
    intro args ab hlen
    have hnil : args = [] := List.eq_nil_of_length_eq_zero hlen
    subst hnil
    refine sepForall_intro fun fuel => ?_
    cases fuel with
    | zero =>
      dsimp only [wpBlockFuel, arm64V4Arch, AtomSep.IPM.instIpmLogicAtomSep]
      exact affine_elim _
    | succ f =>
      dsimp only [wpBlockFuel, retV4Fn, List.getElem?_cons_zero, wpOps, wpTerm, envGetList, List.map,
        retSpec, arm64V4Arch]
      refine Entails.trans (by sep_perm :
          (subCtx ∗ emp ∗ ctTraceOwn [.pc 0x10000#64, .pc 0x10004#64] ∗ ditOwn .discarded true) ⊢
          (ditOwn .discarded true ∗ ctTraceOwn [.pc 0x10000#64, .pc 0x10004#64] ∗ subCtx)) ?_
      refine arm64EmitLeakTraced_intro_zero (ev := .blockEntry 0) rfl rfl ?_
      refine Entails.trans (by sep_perm :
          (ditOwn .discarded true ∗ ctTraceOwn ([.pc 0x10000#64, .pc 0x10004#64] ++ [.pc 0#64]) ∗ subCtx) ⊢
          (subCtx ∗ (emp ∗ ctTraceOwn ([.pc 0x10000#64, .pc 0x10004#64] ++ [.pc 0#64]) ∗ ditOwn .discarded true))) ?_
      exact sepConj_elim_right _ _
  have hFnSpec :
      subCtx ⊢ FnSpecEffAt onExit retElfSubEntry
        (CallSpec.withCt retSpec ([.pc 0x10000#64] ++ [.pc 0x10004#64]) [.pc 0x10010#64]) :=
    fnSpecEffAt_of_wpFn_traced (lowerCt := fun _ => [.pc retElfSubEntry]) (irDelta := [.pc 0#64])
      (retV4Fn_lowerSoundEff envCtx cfg retElfSubEntry (by decide)) hSubWp
  have hSubCtxDup : subCtx ⊢ (subCtx ∗ subCtx) := by
    rw [← pers_dup subCtx]; exact Entails.rfl
  -- Step 2: `0x10004: BL +12` (calls `0x10010` via `step_bl_fnSpecEffAt_ct`)
  let rb0 := initMachineRegs s0.sp
  let rbCall := rb0.writeReg64 Reg.lr (0x10004#64 + 4#64)
  have hStep2 := step_bl_fnSpecEffAt_ct (onExit := onExit) (pc := 0x10004#64) (offset := 12#64)
    (word := bl12Word) (rb := rb0) (cap := cap) (dq := .discarded)
    (ct0 := [.pc 0x10000#64]) (ctDelta := [.pc 0x10010#64]) (spec := retSpec)
    (by decide) decode_bl12Word hspAlign (Nat.zero_le cap)
  have hStep2Fr := ReachesEffAt.frame
    (codeAt 0x10008#64 (leBytes32 movzX8ExitWord) ∗ codeAt 0x1000c#64 (leBytes32 svc0Word) ∗
      subCtx ∗ memCreditsUnbounded ∗ stdoutStream [] ∗ stderrStream [] ∗
      fsEntries .full (initFsState inputs).entries)
    hStep2
  refine Entails.trans (by
    dsimp only [subCtx, ctModeCtx, retElfSubEntry]
    sep_perm :
      _ ⊢
      (subCtx ∗
        (codeAt 0x10004#64 (leBytes32 bl12Word) ∗ codeAt 0x10008#64 (leBytes32 movzX8ExitWord) ∗
         codeAt 0x1000c#64 (leBytes32 svc0Word) ∗ memCreditsUnbounded ∗
         ctTraceOwn [.pc 0x10000#64] ∗ ditOwn .discarded true ∗ regsOwn rb0 ∗
         StackBelow s0.sp cap ∗ stdoutStream [] ∗ stderrStream [] ∗
         fsEntries .full (initFsState inputs).entries))) ?_
  refine Entails.trans (sepConj_mono_left _ (Entails.trans hSubCtxDup (sepConj_mono_left _ hFnSpec))) ?_
  refine ReachesEffAt.to_exec
    (ReachesEffAt.conseq (by
      dsimp only [subCtx, ctModeCtx, retElfSubEntry, retSpec]
      have hTgt : (0x10004#64 : BitVec 64) + 12#64 = 0x10010#64 := by decide
      rw [hTgt]
      sep_perm) hStep2Fr Entails.rfl) ?_
  change _ ⊢ ExecAtEff onExit 0x10008#64
  refine Entails.trans (by
    sep_perm :
      _ ⊢
      ((∃ₛ rb' : MachineRegs,
          ⌜CalleeSavedPreservedFor retSpec.sig.flavor rbCall rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp cap ∗ retSpec.post (retSpec.sig.readArgs rbCall) (retSpec.sig.readRets rb')) ∗
        ((effectsIgnored ∗ ctTraceOwn ([.pc 0x10000#64] ++ (.pc 0x10004#64 :: [.pc 0x10010#64])) ∗
            ditOwn .discarded true) ∗
          codeAt 0x10008#64 (leBytes32 movzX8ExitWord) ∗ codeAt 0x1000c#64 (leBytes32 svc0Word) ∗
          subCtx ∗ memCreditsUnbounded ∗ stdoutStream [] ∗ stderrStream [] ∗
          fsEntries .full (initFsState inputs).entries))) ?_
  rw [sepExists_sepConj_left]
  refine ExecAtEff.exists_left fun rb1 => ?_
  rw [sepConj_assoc]
  refine ExecAtEff.pure_left fun _hcs => ?_
  -- Step 3: `0x10008: MOVZ X8, #93`
  let rb2 : MachineRegs := { rb1 with x8 := 93#64 }
  have hStep3 := ReachesEffAt.frame
    (codeAt 0x1000c#64 (leBytes32 svc0Word) ∗ StackBelow rb0.sp cap ∗
      retSpec.post (retSpec.sig.readArgs rbCall) (retSpec.sig.readRets rb1) ∗
      subCtx ∗ memCreditsUnbounded ∗ stdoutStream [] ∗ stderrStream [] ∗
      fsEntries .full (initFsState inputs).entries)
    (step_pure_ct (onExit := onExit) (pc := 0x10008#64) (nextPc := 0x1000c#64)
      (word := movzX8ExitWord) (inst := .moveWide .W64 .MOVZ (.gpr 8#5) 93#16 0)
      (rb := rb1) (rb' := rb2) (dq := .discarded)
      (ct0 := [.pc 0x10000#64, .pc 0x10004#64, .pc 0x10010#64])
      (by decide) decode_movzX8ExitWord
      (by eff_eval; dsimp only [rb2]; rfl))
  refine ReachesEffAt.to_exec
    (ReachesEffAt.conseq (by
      simp only [List.cons_append, List.nil_append]
      sep_perm) hStep3 Entails.rfl) ?_
  -- Step 4: `0x1000c: SVC #0` (`SYS_exit`)
  refine Entails.trans (by
    sep_perm :
      _ ⊢
      ((codeAt 0x1000c#64 (leBytes32 svc0Word) ∗
        ctTraceOwn ([.pc 0x10000#64, .pc 0x10004#64, .pc 0x10010#64] ++ [.pc 0x10008#64]) ∗
        regsOwn rb2 ∗ stdoutStream [] ∗ stderrStream [] ∗
        fsEntries .full (initFsState inputs).entries) ∗
       (effectsIgnored ∗ ditOwn .discarded true ∗ StackBelow rb0.sp cap ∗
        retSpec.post (retSpec.sig.readArgs rbCall) (retSpec.sig.readRets rb1) ∗
        subCtx ∗ memCreditsUnbounded))) ?_
  refine ExecAtEff.frame_drop _ ?_
  have hSvcEq : svc0Word = svc0InstrWord := rfl
  rw [hSvcEq]
  refine Entails.trans (by sep_perm :
      _ ⊢ ctTraceOwn ([.pc 0x10000#64, .pc 0x10004#64, .pc 0x10010#64] ++ [.pc 0x10008#64]) ∗
        (codeAt 0x1000c#64 (leBytes32 svc0InstrWord) ∗ regsOwn rb2 ∗
         stdoutStream [] ∗ stderrStream [] ∗ fsEntries .full (initFsState inputs).entries)) ?_
  refine ExecAtEff.intro_singleThread_of_ctTraceOwn ?_
  have hex := ExecAtEff.step_sys_exit_obs (onExit := onExit) (pc := 0x1000c#64)
    (outBytes := []) (errBytes := []) (dq := .full) (entries := (initFsState inputs).entries)
    (by decide) (Or.inl (show rb2.x8 = SYS_EXIT from rfl))
    (EffExitObs.ct ([.pc 0x10000#64, .pc 0x10004#64, .pc 0x10010#64] ++ [.pc 0x10008#64]))
    fun eff fs hct hfs => by
      refine ⟨⟨rfl, rfl, rfl, hfs⟩, rb2.x0, ?_, ?_⟩
      · rw [ctTrace?_append, hct]
        change some (([Effect.pc 0x10000#64, Effect.pc 0x10004#64, Effect.pc 0x10010#64, Effect.pc 0x10008#64] : List Effect) ++
            [Effect.pc 0x1000c#64, Effect.svcObs 93#64 [rb2.x0], Effect.syscall (.exit (rb2.x0 &&& 0xff#64))]) = _
        rfl
      · rw [ctTrace?_append, hct]
        rfl
  exact Entails.trans (by sep_perm) hex

end

/-! ## 3. Witness 3: Concrete `Arm64FnLowerSoundEff` Inhabitant for `ADD X0, X0, #1; RET` -/

public section

/-- 1-argument, 1-return V4 ALU function returning `x + 1`. -/
@[expose] def add1V4Fn : V4Fn where
  cc := 0
  entry := 0
  allocas := []
  blocks := [{
    params := [.int .w64]
    ops := [.pure (.const .w64 1#64) [], .pure (.bin .add .w64) [1, 0]]
    term := .ret [0]
  }]

/-- **Non-vacuity Witness 3**: constructive inhabitant of `Arm64FnLowerSoundEff` for `add1V4Fn`
    lowered to `ADD X0, X0, #1; RET`, mapping IR trace `[.pc 0]` to
    `[.pc entry, .pc (entry + 4)]` and verifying return value `x0 + 1`. -/
theorem add1V4Fn_lowerSoundEff (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (entry : BitVec 64) (halign : entry.toNat % 4 = 0) :
    Arm64FnLowerSoundEff
      (codeAt entry (leBytes32 addX0Imm1Word ++ leBytes32 retWord) ∗ ctModeCtx)
      envCtx cfg entry (CallSig.c 1 1 0 .sysv) (fun _ => [.pc entry, .pc (entry + 4#64)])
      add1V4Fn := by
  intro onExit rb cap ct0 P post tailPost _hsp _hcap hWp
  let ctx : SepProp := codeAt entry (leBytes32 addX0Imm1Word ++ leBytes32 retWord) ∗ ctModeCtx
  let rb1 : MachineRegs := { rb with x0 := rb.x0 + 1#64 }
  let retPost : BitVec 64 → SepProp := fun pc' =>
    ⌜pc' = rb.x30⌝ ∗
    ∃ₛ rb' : MachineRegs,
      ⌜CalleeSavedPreservedFor (CallSig.c 1 1 0 .sysv).flavor rb rb'⌝ ∗
      regsOwn rb' ∗ StackBelow rb.sp cap ∗
      ∃ₛ irDelta : List Effect,
        ctTraceOwn (ct0 ++ [.pc entry, .pc (entry + 4#64)]) ∗
        (post (((CallSig.c 1 1 0 .sysv).readRets rb').map ctAbiValToV4Val) irDelta ∨ₛ
          tailPost (((CallSig.c 1 1 0 .sysv).readRets rb').map ctAbiValToV4Val) irDelta)
  rw [ReachesEff.iff_execAtEff]
  have hWp1 :
      (ctx ∗ P) ⊢
        (ctTraceOwn (ct0 ++ []) -∗
          ((ditOwn .discarded true ∗ memCredits 0) ∗
            (∃ₛ ct : List Effect, ctTraceOwn ct ∗
              (ctTraceOwn (ct ++ [.pc 0#64]) -∗
                (∃ₛ d : List Effect, ctTraceOwn (ct0 ++ d) ∗ post [.int .w64 (rb.x0 + 1#64)] d))))) := by
    refine sepImp_intro ?_
    rw [List.append_nil]
    have h1 := Entails.trans (hWp (fun _ => 0#64)) (sepForall_elim _ 1)
    have hArgs : ((CallSig.c 1 1 0 .sysv).readArgs rb).map ctAbiValToV4Val = [.int .w64 rb.x0] := rfl
    rw [hArgs] at h1
    refine Entails.trans (by sep_perm : ((ctx ∗ P) ∗ ctTraceOwn ct0) ⊢ (ctx ∗ P ∗ ctTraceOwn ct0)) ?_
    refine Entails.trans h1 ?_
    dsimp only [wpBlockFuel, add1V4Fn, List.getElem?_cons_zero, List.reverse_cons, List.reverse_nil,
      List.nil_append, wpOps, wpOp, wpTerm, envGetList, envGet, List.map, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      evalCorePureOp, evalBinOp, argAt, Val.asInt, BinOp.isDiv,
      arm64V4Arch, arm64EmitLeakTraced, arm64LeakToEffects?, arm64LeakMemBytes]
    rw [sepConj_assoc]
    exact Entails.rfl
  have hDup : ctx ⊢ (ctx ∗ ctx) := by rw [← pers_dup ctx]; exact Entails.rfl
  refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ hDup)) ?_
  refine Entails.trans (by
    change (((ctx ∗ ctx) ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ P ∗ ctTraceOwn ct0) ∗
        (∀ₛ pc', retPost pc' -∗ ExecAtEff onExit pc')) ⊢ _
    sep_perm :
      (((ctx ∗ ctx) ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ P ∗ ctTraceOwn ct0) ∗
        (∀ₛ pc', retPost pc' -∗ ExecAtEff onExit pc')) ⊢
      ((ctx ∗ P) ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ctTraceOwn ct0 ∗
        (∀ₛ pc', retPost pc' -∗ ExecAtEff onExit pc')))) ?_
  refine Entails.trans (sepConj_mono_left _ hWp1) ?_
  have hCodeSplit :
      codeAt entry (leBytes32 addX0Imm1Word ++ leBytes32 retWord) =
        (codeAt entry (leBytes32 addX0Imm1Word) ∗ codeAt (entry + 4#64) (leBytes32 retWord)) := by
    rw [codeAt_append (by decide)]
    rfl
  refine Entails.trans (by
    dsimp only [ctx, ctModeCtx]
    rw [hCodeSplit]
    simp only [List.append_nil, memCredits_zero]
    sep_perm :
      _ ⊢
      ((effectsIgnored ∗ syscallTraceIgnored ∗ ctTraceOwn (ct0 ++ []) ∗ memCredits 0) ∗
        (ctTraceOwn (ct0 ++ []) -∗
          ((ditOwn .discarded true ∗ memCredits 0) ∗
            (∃ₛ ct : List Effect, ctTraceOwn ct ∗
              (ctTraceOwn (ct ++ [.pc 0#64]) -∗
                (∃ₛ d : List Effect, ctTraceOwn (ct0 ++ d) ∗ post [.int .w64 (rb.x0 + 1#64)] d))))) ∗
        (codeAt entry (leBytes32 addX0Imm1Word) ∗ codeAt (entry + 4#64) (leBytes32 retWord) ∗
          regsOwn rb ∗ StackBelow rb.sp cap ∗
          (∀ₛ pc', retPost pc' -∗ ExecAtEff onExit pc')))) ?_
  refine ExecAtEff.ct_virtual_peel ct0 [] [] 0 rfl rfl ?_
  refine Entails.trans (by sep_perm :
      _ ⊢
      ((effectsIgnored ∗ syscallTraceIgnored ∗ ctTraceOwn (ct0 ++ []) ∗ memCredits 0) ∗
        (ctTraceOwn (ct0 ++ []) -∗
          (∃ₛ ct : List Effect, ctTraceOwn ct ∗
            (ctTraceOwn (ct ++ [.pc 0#64]) -∗
              (∃ₛ d : List Effect, ctTraceOwn (ct0 ++ d) ∗ post [.int .w64 (rb.x0 + 1#64)] d)))) ∗
        (codeAt entry (leBytes32 addX0Imm1Word) ∗ codeAt (entry + 4#64) (leBytes32 retWord) ∗
          ditOwn .discarded true ∗ memCredits 0 ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          (∀ₛ pc', retPost pc' -∗ ExecAtEff onExit pc')))) ?_
  refine ExecAtEff.ct_virtual_step_ct ct0 [] [] [.pc 0#64] 0 rfl rfl ?_
  rw [List.nil_append]
  -- Machine step 1: `entry: ADD X0, X0, #1`
  have hAdd := step_pure_ct (onExit := onExit) (pc := entry) (nextPc := entry + 4#64)
    (word := addX0Imm1Word)
    (inst := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 0#5) 1#12 false)
    (rb := rb) (rb' := rb1) (dq := .discarded) (ct0 := ct0)
    halign decode_addX0Imm1Word (by eff_eval; dsimp only [rb1]; rfl)
  -- Machine step 2: `entry + 4: RET`
  have hAlign4 : (entry + 4#64).toNat % 4 = 0 := by
    rw [BitVec.toNat_add]
    have h4 : (4#64 : BitVec 64).toNat = 4 := rfl
    rw [h4]
    have hpow : (2 ^ 64 : Nat) % 4 = 0 := by decide
    omega
  have hRet := step_ret_ct (onExit := onExit) (pc := entry + 4#64) (word := retWord)
    (rn := .gpr 30#5) (rb := rb1) (dq := .discarded) (ct0 := ct0 ++ [.pc entry])
    hAlign4 decode_retWord
  have hSteps :=
    (ReachesEffAt.frame (codeAt (entry + 4#64) (leBytes32 retWord)) hAdd).bind
      (ReachesEffAt.conseq (by sep_perm) hRet (by sep_perm))
  have hStepsFr := ReachesEffAt.frame
    (syscallTraceIgnored ∗ memCredits 0 ∗ memCredits 0 ∗ StackBelow rb.sp cap ∗
      (ctTraceOwn (ct0 ++ [.pc 0#64]) -∗
        (∃ₛ d : List Effect, ctTraceOwn (ct0 ++ d) ∗ post [.int .w64 (rb.x0 + 1#64)] d)) ∗
      (∀ₛ pc', retPost pc' -∗ ExecAtEff onExit pc'))
    hSteps
  refine ReachesEffAt.to_exec
    (ReachesEffAt.conseq (by rw [List.append_nil]; sep_perm) hStepsFr Entails.rfl) ?_
  have hReadLr : rb1.readReg64 (.gpr 30#5) = rb.x30 := rfl
  rw [hReadLr]
  refine Entails.trans (by
    rw [List.append_assoc]
    sep_perm :
      _ ⊢
      ((effectsIgnored ∗ syscallTraceIgnored ∗ ctTraceOwn (ct0 ++ [.pc entry, .pc (entry + 4#64)]) ∗ memCredits 0) ∗
        (ctTraceOwn (ct0 ++ [.pc 0#64]) -∗
          (∃ₛ d : List Effect, ctTraceOwn (ct0 ++ d) ∗ post [.int .w64 (rb.x0 + 1#64)] d)) ∗
        (ditOwn .discarded true ∗ memCredits 0 ∗ regsOwn rb1 ∗ StackBelow rb.sp cap ∗
          (∀ₛ pc', retPost pc' -∗ ExecAtEff onExit pc')))) ?_
  refine ExecAtEff.ct_virtual_extract ct0 [.pc entry, .pc (entry + 4#64)] [.pc 0#64] 0 rfl rfl ?_
  have hCont :
      (∀ₛ pc', retPost pc' -∗ ExecAtEff onExit pc') ⊢
        (retPost rb.x30 -∗ ExecAtEff onExit rb.x30) :=
    sepForall_elim _ rb.x30
  have hMkPost :
      (regsOwn rb1 ∗ StackBelow rb.sp cap ∗
        ctTraceOwn (ct0 ++ [.pc entry, .pc (entry + 4#64)]) ∗
        post [.int .w64 (rb.x0 + 1#64)] [.pc 0#64]) ⊢
        retPost rb.x30 := by
    dsimp only [retPost]
    refine pure_sepConj_intro_left rfl ?_
    refine Entails.trans ?_ (sepExists_intro _ rb1)
    refine pure_sepConj_intro_left (calleeSavedPreservedFor_writeX0 .sysv rb (rb.x0 + 1#64)) ?_
    refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
    refine Entails.trans ?_ (sepExists_intro _ [.pc 0#64])
    refine sepConj_mono_right _ ?_
    exact sepOr_intro_left _ _
  refine Entails.trans (by sep_perm :
      _ ⊢
      (((∀ₛ pc', retPost pc' -∗ ExecAtEff onExit pc') ∗
          (regsOwn rb1 ∗ StackBelow rb.sp cap ∗
            ctTraceOwn (ct0 ++ [.pc entry, .pc (entry + 4#64)]) ∗
            post [.int .w64 (rb.x0 + 1#64)] [.pc 0#64])) ∗
        (effectsIgnored ∗ syscallTraceIgnored ∗ memCredits 0 ∗ ditOwn .discarded true ∗ memCredits 0))) ?_
  refine ExecAtEff.frame_drop _ ?_
  exact Entails.trans (sepConj_mono hCont hMkPost) (sepImp_mp _ _)

end

/-! ## 4. Witness 4: Concrete `Arm64FnLowerSoundEff` Inhabitant for `LDR X0, [X0]; RET` -/

public section

/-- 1-argument, 1-return V4 memory-load function reading a 64-bit word from `[x0]`. -/
@[expose] def ldr64V4Fn : V4Fn where
  cc := 0
  entry := 0
  allocas := []
  blocks := [{
    params := [.int .w64]
    ops := [.load .w64 0]
    term := .ret [0]
  }]

/-- Pure trace-lowering map for `LDR X0, [X0]; RET`: preserves the exact memory-read address `a`
    from IR `[.pc 0, .memRead a 8]` into machine `[.pc entry, .memRead a 8, .pc (entry + 4)]`. -/
@[expose] def ldr64LowerCt (entry : BitVec 64) : List Effect → List Effect
  | [.pc _, .memRead a 8] => [.pc entry, .memRead a 8, .pc (entry + 4#64)]
  | _ => []

end

private theorem ldr64_finish_after_ptsTo
    {onExit : ProcessOutcome → List Effect → Prop}
    {entry : BitVec 64} (halign : entry.toNat % 4 = 0)
    {rb : MachineRegs} {cap : Nat} {ct0 : List Effect}
    {post tailPost : List Val → List Effect → SepProp}
    {dq : Dfrac} {bs : List (BitVec 8)} (hlen : bs.length = 8) :
    let irDelta : List Effect := [.pc 0#64, .memRead rb.x0 8]
    let retPost : BitVec 64 → SepProp := fun pc' =>
      ⌜pc' = rb.x30⌝ ∗
      ∃ₛ rb' : MachineRegs,
        ⌜CalleeSavedPreservedFor (CallSig.c 1 1 0 .sysv).flavor rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp cap ∗
        ∃ₛ d : List Effect,
          ctTraceOwn (ct0 ++ ldr64LowerCt entry d) ∗
          (post (((CallSig.c 1 1 0 .sysv).readRets rb').map ctAbiValToV4Val) d ∨ₛ
            tailPost (((CallSig.c 1 1 0 .sysv).readRets rb').map ctAbiValToV4Val) d)
    ((effectsIgnored ∗ syscallTraceIgnored ∗ ctTraceOwn (ct0 ++ []) ∗ memCredits 8) ∗
      (ctTraceOwn (ct0 ++ irDelta) -∗
        (ptsTo rb.x0 dq bs -∗
          (∃ₛ d : List Effect, ctTraceOwn (ct0 ++ d) ∗ post [Val.decodeLE .w64 bs] d))) ∗
      ptsTo rb.x0 dq bs ∗ codeAt entry (leBytes32 ldrX0X0Word) ∗
      codeAt (entry + 4#64) (leBytes32 retWord) ∗ ditOwn .discarded true ∗
      regsOwn rb ∗ StackBelow rb.sp cap ∗ (∀ₛ pc', retPost pc' -∗ ExecAtEff onExit pc')) ⊢
      ExecAtEff onExit entry := by
  intro irDelta retPost
  let v := AsmCore.word64OfBytesLE bs 0
  let rb1 : MachineRegs := { rb with x0 := v }
  -- Machine step 1: `entry: LDR X0, [X0]` (spends `memCredits 8`, appends `[.pc entry, .memRead rb.x0 8]`)
  have hLdr := step_mem_read_ct_spend (onExit := onExit)
    (pc := entry) (nextPc := entry + 4#64) (ea := rb.x0)
    (word := ldrX0X0Word)
    (inst := .ldr .W64 .X64 false (.gpr 0#5) (.Offset (.gpr 0#5) 0#64))
    (rb := rb) (rb' := rb1) (dq := dq) (dqDit := .discarded)
    (width := 8) (bs := bs) (ct0 := ct0) (effs := [.memRead rb.x0 8])
    halign decode_ldrX0X0Word
    (by eff_eval; rfl)
    (by eff_eval; rw [BitVec.add_zero]; rfl)
    hlen
    (by eff_eval; dsimp only [decodeMemSizedPure, rb1, v]; rfl)
    (by eff_eval; rw [BitVec.add_zero]; rfl)
  have hLdrFr := ReachesEffAt.frame
    (syscallTraceIgnored ∗
      (ctTraceOwn (ct0 ++ irDelta) -∗
        (ptsTo rb.x0 dq bs -∗
          (∃ₛ d : List Effect, ctTraceOwn (ct0 ++ d) ∗ post [Val.decodeLE .w64 bs] d))) ∗
      codeAt (entry + 4#64) (leBytes32 retWord) ∗ StackBelow rb.sp cap ∗
      (∀ₛ pc', retPost pc' -∗ ExecAtEff onExit pc'))
    hLdr
  refine ReachesEffAt.to_exec
    (ReachesEffAt.conseq (by rw [List.append_nil]; sep_perm) hLdrFr Entails.rfl) ?_
  -- Return `ptsTo rb.x0 dq bs` into the virtual-IR wand via `wand_supply`
  refine Entails.trans (by
    sep_perm :
      _ ⊢
      ((ptsTo rb.x0 dq bs ∗
          (ctTraceOwn (ct0 ++ irDelta) -∗
            (ptsTo rb.x0 dq bs -∗
              (∃ₛ d : List Effect, ctTraceOwn (ct0 ++ d) ∗ post [Val.decodeLE .w64 bs] d)))) ∗
        (effectsIgnored ∗ syscallTraceIgnored ∗
          ctTraceOwn (ct0 ++ [.pc entry, .memRead rb.x0 8]) ∗
          ditOwn .discarded true ∗ memSpent 8 ∗ regsOwn rb1 ∗
          codeAt (entry + 4#64) (leBytes32 retWord) ∗ StackBelow rb.sp cap ∗
          (∀ₛ pc', retPost pc' -∗ ExecAtEff onExit pc')))) ?_
  refine Entails.trans (sepConj_mono_left _ wand_supply) ?_
  -- Extract `post [Val.decodeLE .w64 bs] [.pc 0, .memRead rb.x0 8]` (8 = 8 + 0 bytes balanced!)
  refine Entails.trans (by
    rw [memCredits_zero]
    sep_perm :
      _ ⊢
      ((effectsIgnored ∗ syscallTraceIgnored ∗
          ctTraceOwn (ct0 ++ [.pc entry, .memRead rb.x0 8]) ∗ memCredits 0) ∗
        (ctTraceOwn (ct0 ++ irDelta) -∗
          (∃ₛ d : List Effect, ctTraceOwn (ct0 ++ d) ∗ post [Val.decodeLE .w64 bs] d)) ∗
        (ditOwn .discarded true ∗ memSpent 8 ∗ regsOwn rb1 ∗
          codeAt (entry + 4#64) (leBytes32 retWord) ∗ StackBelow rb.sp cap ∗
          (∀ₛ pc', retPost pc' -∗ ExecAtEff onExit pc')))) ?_
  refine ExecAtEff.ct_virtual_extract ct0 [.pc entry, .memRead rb.x0 8] irDelta 0
    (ctTrace?_pc_memRead 0#64 rb.x0 8)
    (by rw [memAccessBytes_pc_memRead, memAccessBytes_pc_memRead, Nat.add_zero]) ?_
  -- Machine step 2: `entry + 4: RET`
  have hAlign4 : (entry + 4#64).toNat % 4 = 0 := by
    rw [BitVec.toNat_add]
    have h4 : (4#64 : BitVec 64).toNat = 4 := rfl
    rw [h4]
    have hpow : (2 ^ 64 : Nat) % 4 = 0 := by decide
    omega
  have hRet := step_ret_ct (onExit := onExit) (pc := entry + 4#64) (word := retWord)
    (rn := .gpr 30#5) (rb := rb1) (dq := .discarded)
    (ct0 := ct0 ++ [.pc entry, .memRead rb.x0 8]) hAlign4 decode_retWord
  have hRetFr := ReachesEffAt.frame
    (syscallTraceIgnored ∗ memCredits 0 ∗ memSpent 8 ∗ post [Val.decodeLE .w64 bs] irDelta ∗
      StackBelow rb.sp cap ∗ (∀ₛ pc', retPost pc' -∗ ExecAtEff onExit pc'))
    hRet
  refine ReachesEffAt.to_exec
    (ReachesEffAt.conseq (by sep_perm) hRetFr Entails.rfl) ?_
  have hReadLr : rb1.readReg64 (.gpr 30#5) = rb.x30 := rfl
  rw [hReadLr]
  have hCont :
      (∀ₛ pc', retPost pc' -∗ ExecAtEff onExit pc') ⊢
        (retPost rb.x30 -∗ ExecAtEff onExit rb.x30) :=
    sepForall_elim _ rb.x30
  have hTraceEq :
      (ct0 ++ [.pc entry, .memRead rb.x0 8]) ++ [.pc (entry + 4#64)] =
        ct0 ++ ldr64LowerCt entry irDelta := by
    rw [List.append_assoc]; rfl
  have hMkPost :
      (regsOwn rb1 ∗ StackBelow rb.sp cap ∗
        ctTraceOwn (ct0 ++ ldr64LowerCt entry irDelta) ∗
        post [Val.decodeLE .w64 bs] irDelta) ⊢
        retPost rb.x30 := by
    dsimp only [retPost]
    refine pure_sepConj_intro_left rfl ?_
    refine Entails.trans ?_ (sepExists_intro _ rb1)
    refine pure_sepConj_intro_left (calleeSavedPreservedFor_writeX0 .sysv rb v) ?_
    refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
    refine Entails.trans ?_ (sepExists_intro _ irDelta)
    refine sepConj_mono_right _ ?_
    exact sepOr_intro_left _ _
  refine Entails.trans (by
    rw [hTraceEq]
    sep_perm :
      _ ⊢
      (((∀ₛ pc', retPost pc' -∗ ExecAtEff onExit pc') ∗
          (regsOwn rb1 ∗ StackBelow rb.sp cap ∗
            ctTraceOwn (ct0 ++ ldr64LowerCt entry irDelta) ∗
            post [Val.decodeLE .w64 bs] irDelta)) ∗
        (effectsIgnored ∗ syscallTraceIgnored ∗ ditOwn .discarded true ∗ memCredits 0 ∗ memSpent 8))) ?_
  refine ExecAtEff.frame_drop _ ?_
  exact Entails.trans (sepConj_mono hCont hMkPost) (sepImp_mp _ _)

public section

/-- **Non-vacuity Witness 4**: constructive inhabitant of `Arm64FnLowerSoundEff` for `ldr64V4Fn`
    lowered to `LDR X0, [X0]; RET`, faithfully transporting the memory-read address `rb.x0` from
    IR `[.pc 0, .memRead rb.x0 8]` to machine `[.pc entry, .memRead rb.x0 8, .pc (entry + 4)]`
    across both initialized (`ptsTo`) and uninitialized (`ptsToUninit`) memory inputs. -/
theorem ldr64V4Fn_lowerSoundEff (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (entry : BitVec 64) (halign : entry.toNat % 4 = 0) :
    Arm64FnLowerSoundEff
      (codeAt entry (leBytes32 ldrX0X0Word ++ leBytes32 retWord) ∗ ctModeCtx)
      envCtx cfg entry (CallSig.c 1 1 0 .sysv) (ldr64LowerCt entry) ldr64V4Fn := by
  intro onExit rb cap ct0 P post tailPost _hsp _hcap hWp
  let ctx : SepProp := codeAt entry (leBytes32 ldrX0X0Word ++ leBytes32 retWord) ∗ ctModeCtx
  let irDelta : List Effect := [.pc 0#64, .memRead rb.x0 8]
  let loadBody : SepProp :=
    (∃ₛ dq : Dfrac, ∃ₛ bs : List (BitVec 8),
      ⌜bs.length = 8⌝ ∗ ptsTo rb.x0 dq bs ∗
      (ptsTo rb.x0 dq bs -∗ (∃ₛ d : List Effect, ctTraceOwn (ct0 ++ d) ∗ post [Val.decodeLE .w64 bs] d))) ∨ₛ
    (ptsToUninit rb.x0 8 ∗
      ∀ₛ bs : List (BitVec 8), ⌜bs.length = 8⌝ -∗ ptsTo rb.x0 .full bs -∗
        (∃ₛ d : List Effect, ctTraceOwn (ct0 ++ d) ∗ post [Val.decodeLE .w64 bs] d))
  let retPost : BitVec 64 → SepProp := fun pc' =>
    ⌜pc' = rb.x30⌝ ∗
    ∃ₛ rb' : MachineRegs,
      ⌜CalleeSavedPreservedFor (CallSig.c 1 1 0 .sysv).flavor rb rb'⌝ ∗
      regsOwn rb' ∗ StackBelow rb.sp cap ∗
      ∃ₛ d : List Effect,
        ctTraceOwn (ct0 ++ ldr64LowerCt entry d) ∗
        (post (((CallSig.c 1 1 0 .sysv).readRets rb').map ctAbiValToV4Val) d ∨ₛ
          tailPost (((CallSig.c 1 1 0 .sysv).readRets rb').map ctAbiValToV4Val) d)
  rw [ReachesEff.iff_execAtEff]
  have hWp1 :
      (ctx ∗ P) ⊢
        (ctTraceOwn (ct0 ++ []) -∗
          ((ditOwn .discarded true ∗ memCredits 0) ∗
            (∃ₛ ct : List Effect, ctTraceOwn ct ∗
              (ctTraceOwn (ct ++ [.pc 0#64]) -∗
                ((ditOwn .discarded true ∗ memCredits 8) ∗
                  (∃ₛ ct' : List Effect, ctTraceOwn ct' ∗
                    (ctTraceOwn (ct' ++ [.memRead rb.x0 8]) -∗ loadBody))))))) := by
    refine sepImp_intro ?_
    rw [List.append_nil]
    have h1 := Entails.trans (hWp (fun _ => 0#64)) (sepForall_elim _ 1)
    have hArgs : ((CallSig.c 1 1 0 .sysv).readArgs rb).map ctAbiValToV4Val = [.int .w64 rb.x0] := rfl
    rw [hArgs] at h1
    refine Entails.trans (by sep_perm : ((ctx ∗ P) ∗ ctTraceOwn ct0) ⊢ (ctx ∗ P ∗ ctTraceOwn ct0)) ?_
    refine Entails.trans h1 ?_
    dsimp only [wpBlockFuel, ldr64V4Fn, List.getElem?_cons_zero, wpOps, wpOp, wpTerm,
      envGetList, envGet, List.map, List.getD, Option.getD_some, Val.as64, MemW.bytes,
      arm64V4Arch, AtomSep.IPM.instIpmLogicAtomSep, arm64EmitLeakTraced, arm64LeakToEffects?,
      arm64LeakMemBytes, loadBody]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append,
      List.getElem?_cons_zero, Option.getD_some]
    rw [← sepConj_assoc]
    refine sepConj_mono_right _ ?_
    refine sepExists_elim fun ct => ?_
    refine Entails.trans ?_ (sepExists_intro _ ct)
    refine sepConj_mono_right _ (wand_mono_rhs ?_)
    rw [← sepConj_assoc]
    exact Entails.rfl
  have hDup : ctx ⊢ (ctx ∗ ctx) := by rw [← pers_dup ctx]; exact Entails.rfl
  refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ hDup)) ?_
  refine Entails.trans (by
    change (((ctx ∗ ctx) ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ P ∗ ctTraceOwn ct0) ∗
        (∀ₛ pc', retPost pc' -∗ ExecAtEff onExit pc')) ⊢ _
    sep_perm :
      (((ctx ∗ ctx) ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ P ∗ ctTraceOwn ct0) ∗
        (∀ₛ pc', retPost pc' -∗ ExecAtEff onExit pc')) ⊢
      ((ctx ∗ P) ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ctTraceOwn ct0 ∗
        (∀ₛ pc', retPost pc' -∗ ExecAtEff onExit pc')))) ?_
  refine Entails.trans (sepConj_mono_left _ hWp1) ?_
  have hCodeSplit :
      codeAt entry (leBytes32 ldrX0X0Word ++ leBytes32 retWord) =
        (codeAt entry (leBytes32 ldrX0X0Word) ∗ codeAt (entry + 4#64) (leBytes32 retWord)) := by
    rw [codeAt_append (by decide)]; rfl
  refine Entails.trans (by
    dsimp only [ctx, ctModeCtx]
    rw [hCodeSplit]
    simp only [List.append_nil, memCredits_zero]
    sep_perm :
      _ ⊢
      ((effectsIgnored ∗ syscallTraceIgnored ∗ ctTraceOwn (ct0 ++ []) ∗ memCredits 0) ∗
        (ctTraceOwn (ct0 ++ []) -∗
          ((ditOwn .discarded true ∗ memCredits 0) ∗
            (∃ₛ ct : List Effect, ctTraceOwn ct ∗
              (ctTraceOwn (ct ++ [.pc 0#64]) -∗
                ((ditOwn .discarded true ∗ memCredits 8) ∗
                  (∃ₛ ct' : List Effect, ctTraceOwn ct' ∗
                    (ctTraceOwn (ct' ++ [.memRead rb.x0 8]) -∗ loadBody))))))) ∗
        (codeAt entry (leBytes32 ldrX0X0Word) ∗ codeAt (entry + 4#64) (leBytes32 retWord) ∗
          regsOwn rb ∗ StackBelow rb.sp cap ∗
          (∀ₛ pc', retPost pc' -∗ ExecAtEff onExit pc')))) ?_
  -- Step 1: peel & step `.blockEntry 0`
  refine ExecAtEff.ct_virtual_peel ct0 [] [] 0 rfl rfl ?_
  refine Entails.trans (by sep_perm :
      _ ⊢
      ((effectsIgnored ∗ syscallTraceIgnored ∗ ctTraceOwn (ct0 ++ []) ∗ memCredits 0) ∗
        (ctTraceOwn (ct0 ++ []) -∗
          (∃ₛ ct : List Effect, ctTraceOwn ct ∗
            (ctTraceOwn (ct ++ [.pc 0#64]) -∗
              ((ditOwn .discarded true ∗ memCredits 8) ∗
                (∃ₛ ct' : List Effect, ctTraceOwn ct' ∗
                  (ctTraceOwn (ct' ++ [.memRead rb.x0 8]) -∗ loadBody)))))) ∗
        (ditOwn .discarded true ∗ memCredits 0 ∗ codeAt entry (leBytes32 ldrX0X0Word) ∗
          codeAt (entry + 4#64) (leBytes32 retWord) ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          (∀ₛ pc', retPost pc' -∗ ExecAtEff onExit pc')))) ?_
  refine ExecAtEff.ct_virtual_step_ct ct0 [] [] [.pc 0#64] 0 rfl rfl ?_
  rw [List.nil_append]
  -- Step 2: peel `ditOwn ∗ memCredits 8` & step `.memRead rb.x0 8`
  refine ExecAtEff.ct_virtual_peel ct0 [] [.pc 0#64] 0 rfl rfl ?_
  refine Entails.trans (by sep_perm :
      _ ⊢
      ((effectsIgnored ∗ syscallTraceIgnored ∗ ctTraceOwn (ct0 ++ []) ∗ memCredits 0) ∗
        (ctTraceOwn (ct0 ++ [.pc 0#64]) -∗
          (∃ₛ ct' : List Effect, ctTraceOwn ct' ∗
            (ctTraceOwn (ct' ++ [.memRead rb.x0 8]) -∗ loadBody))) ∗
        (memCredits 8 ∗ ditOwn .discarded true ∗ ditOwn .discarded true ∗ memCredits 0 ∗
          codeAt entry (leBytes32 ldrX0X0Word) ∗ codeAt (entry + 4#64) (leBytes32 retWord) ∗
          regsOwn rb ∗ StackBelow rb.sp cap ∗
          (∀ₛ pc', retPost pc' -∗ ExecAtEff onExit pc')))) ?_
  refine ExecAtEff.ct_virtual_step_ct ct0 [] [.pc 0#64] [.memRead rb.x0 8] 0 rfl rfl ?_
  change _ ⊢ ExecAtEff onExit entry
  -- Place peeled `memCredits 8` into `ctVirtCtx` (`deltaMem = 8` balances `memAccessBytes irDelta = 8`)
  refine Entails.trans (by
    rw [memCredits_zero]
    sep_perm :
      _ ⊢
      ((effectsIgnored ∗ syscallTraceIgnored ∗ ctTraceOwn (ct0 ++ []) ∗ memCredits 8) ∗
        (ctTraceOwn (ct0 ++ irDelta) -∗ loadBody) ∗
        (ditOwn .discarded true ∗ ditOwn .discarded true ∗
          codeAt entry (leBytes32 ldrX0X0Word) ∗ codeAt (entry + 4#64) (leBytes32 retWord) ∗
          regsOwn rb ∗ StackBelow rb.sp cap ∗
          (∀ₛ pc', retPost pc' -∗ ExecAtEff onExit pc')))) ?_
  -- Step 3: split `loadBody` into initialized (`ptsTo`) vs uninitialized (`ptsToUninit`) branches
  refine ExecAtEff.ct_virtual_or ct0 [] irDelta 8
    (ctTrace?_pc_memRead 0#64 rb.x0 8)
    (by rw [memAccessBytes_pc_memRead]; rfl) ?_ ?_
  · -- Branch A: initialized `ptsTo rb.x0 dq bs`
    refine ExecAtEff.ct_virtual_exists ct0 [] irDelta 8
      (ctTrace?_pc_memRead 0#64 rb.x0 8) (by rw [memAccessBytes_pc_memRead]; rfl) fun dq => ?_
    refine ExecAtEff.ct_virtual_exists ct0 [] irDelta 8
      (ctTrace?_pc_memRead 0#64 rb.x0 8) (by rw [memAccessBytes_pc_memRead]; rfl) fun bs => ?_
    let kPts : SepProp :=
      ptsTo rb.x0 dq bs -∗ (∃ₛ d : List Effect, ctTraceOwn (ct0 ++ d) ∗ post [Val.decodeLE .w64 bs] d)
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _
      (wand_mono_rhs (Entails.of_eq (sepConj_assoc ⌜bs.length = 8⌝ (ptsTo rb.x0 dq bs) kPts).symm)))) ?_
    refine ExecAtEff.ct_virtual_peel ct0 [] irDelta 8
      (ctTrace?_pc_memRead 0#64 rb.x0 8) (by rw [memAccessBytes_pc_memRead]; rfl) ?_
    refine Entails.trans (by sep_perm :
        _ ⊢
        (⌜bs.length = 8⌝ ∗
          (((effectsIgnored ∗ syscallTraceIgnored ∗ ctTraceOwn (ct0 ++ []) ∗ memCredits 8) ∗
            (ctTraceOwn (ct0 ++ irDelta) -∗
              (ptsTo rb.x0 dq bs -∗
                (∃ₛ d : List Effect, ctTraceOwn (ct0 ++ d) ∗ post [Val.decodeLE .w64 bs] d))) ∗
            ptsTo rb.x0 dq bs ∗ codeAt entry (leBytes32 ldrX0X0Word) ∗
            codeAt (entry + 4#64) (leBytes32 retWord) ∗ ditOwn .discarded true ∗
            regsOwn rb ∗ StackBelow rb.sp cap ∗
            (∀ₛ pc', retPost pc' -∗ ExecAtEff onExit pc')) ∗
          ditOwn .discarded true))) ?_
    refine ExecAtEff.pure_left fun hlen => ?_
    exact ExecAtEff.frame_drop _ (ldr64_finish_after_ptsTo halign hlen)
  · -- Branch B: uninitialized `ptsToUninit rb.x0 8`
    refine ExecAtEff.ct_virtual_peel ct0 [] irDelta 8
      (ctTrace?_pc_memRead 0#64 rb.x0 8) (by rw [memAccessBytes_pc_memRead]; rfl) ?_
    refine Entails.trans (by sep_perm :
        _ ⊢
        (ptsToUninit rb.x0 8 ∗
          ((effectsIgnored ∗ syscallTraceIgnored ∗ ctTraceOwn (ct0 ++ []) ∗ memCredits 8) ∗
            (ctTraceOwn (ct0 ++ irDelta) -∗
              (∀ₛ bs : List (BitVec 8), ⌜bs.length = 8⌝ -∗ ptsTo rb.x0 .full bs -∗
                (∃ₛ d : List Effect, ctTraceOwn (ct0 ++ d) ∗ post [Val.decodeLE .w64 bs] d))) ∗
            ditOwn .discarded true ∗ ditOwn .discarded true ∗
            codeAt entry (leBytes32 ldrX0X0Word) ∗ codeAt (entry + 4#64) (leBytes32 retWord) ∗
            regsOwn rb ∗ StackBelow rb.sp cap ∗
            (∀ₛ pc', retPost pc' -∗ ExecAtEff onExit pc')))) ?_
    refine ExecAtEff.materialize_uninit rb.x0 8 fun bs hlen => ?_
    have hSpec :
        (∀ₛ bs' : List (BitVec 8), ⌜bs'.length = 8⌝ -∗ ptsTo rb.x0 .full bs' -∗
            (∃ₛ d : List Effect, ctTraceOwn (ct0 ++ d) ∗ post [Val.decodeLE .w64 bs'] d)) ⊢
          (ptsTo rb.x0 .full bs -∗
            (∃ₛ d : List Effect, ctTraceOwn (ct0 ++ d) ∗ post [Val.decodeLE .w64 bs] d)) := by
      refine Entails.trans (sepForall_elim _ bs) ?_
      rw [← emp_sepConj (⌜bs.length = 8⌝ -∗ _)]
      exact Entails.trans (sepConj_mono_left _ (pure_intro hlen)) (sepImp_mp_symm _ _)
    refine Entails.trans (by sep_perm :
        _ ⊢
        ((ctTraceOwn (ct0 ++ irDelta) -∗
            (∀ₛ bs' : List (BitVec 8), ⌜bs'.length = 8⌝ -∗ ptsTo rb.x0 .full bs' -∗
              (∃ₛ d : List Effect, ctTraceOwn (ct0 ++ d) ∗ post [Val.decodeLE .w64 bs'] d))) ∗
          ((effectsIgnored ∗ syscallTraceIgnored ∗ ctTraceOwn (ct0 ++ []) ∗ memCredits 8) ∗
            ptsTo rb.x0 .full bs ∗ codeAt entry (leBytes32 ldrX0X0Word) ∗
            codeAt (entry + 4#64) (leBytes32 retWord) ∗ ditOwn .discarded true ∗
            regsOwn rb ∗ StackBelow rb.sp cap ∗
            (∀ₛ pc', retPost pc' -∗ ExecAtEff onExit pc') ∗
            ditOwn .discarded true))) ?_
    refine Entails.trans (sepConj_mono_left _ (wand_mono_rhs hSpec)) ?_
    refine Entails.trans (by sep_perm :
        _ ⊢
        (((effectsIgnored ∗ syscallTraceIgnored ∗ ctTraceOwn (ct0 ++ []) ∗ memCredits 8) ∗
          (ctTraceOwn (ct0 ++ irDelta) -∗
            (ptsTo rb.x0 .full bs -∗
              (∃ₛ d : List Effect, ctTraceOwn (ct0 ++ d) ∗ post [Val.decodeLE .w64 bs] d))) ∗
          ptsTo rb.x0 .full bs ∗ codeAt entry (leBytes32 ldrX0X0Word) ∗
          codeAt (entry + 4#64) (leBytes32 retWord) ∗ ditOwn .discarded true ∗
          regsOwn rb ∗ StackBelow rb.sp cap ∗
          (∀ₛ pc', retPost pc' -∗ ExecAtEff onExit pc')) ∗
         ditOwn .discarded true)) ?_
    exact ExecAtEff.frame_drop _ (ldr64_finish_after_ptsTo halign hlen)

end

/-! ## 5. Negative Regression 1: Secret Branch + Secret Division (`leakyBranchDivFn`) -/

public section

/-- Blatantly leaky V4 function (`if secret == 0 then udiv64(secret, 7) else 1`) — identical to
    Red-Team `H4-1` Reproducer A. -/
@[expose] def leakyBranchDivFn : V4Fn where
  cc := 0
  entry := 0
  allocas := []
  blocks := [
    { params := [.int .w64]
      ops := [.pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0]]
      term := .condBr 0 1 [2] 2 [2] },
    { params := [.int .w64]
      ops := [.pure (.const .w64 7#64) [], .pure (.bin .udiv .w64) [1, 0]]
      term := .ret [0] },
    { params := [.int .w64]
      ops := [.pure (.const .w64 1#64) []]
      term := .ret [0] }
  ]

/-- **Negative Regression 1**: `leakyBranchDivFn` has **NO** secret-independent traced WP proof
    (even with `memCreditsUnbounded` and arbitrary postconditions):
    `sec = 0` forces IR delta `[.pc 0, .pc 0, .pc 1, .pc 1, .divOp .W64 false 0 7]` while
    `sec = 1` forces `[.pc 0, .pc 0, .pc 0, .pc 2]`. -/
theorem leakyBranchDivFn_rejects_secret_independent_traced_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : ProcessOutcome → List Effect → Prop)
    (post tailPost : BitVec 64 → List Val → SepProp) :
    ¬ ∃ irDelta : List Effect,
      ∀ (sec : BitVec 64) (ct0 : List Effect),
        (ctTraceOwn ct0 ∗ ditOwn .discarded true ∗ memCreditsUnbounded) ⊢
          wpFn arm64V4Arch .traced envCtx cfg leakyBranchDivFn ab
            (fun rets => ctTraceOwn (ct0 ++ irDelta) ∗ post sec rets)
            (fun rets => ctTraceOwn (ct0 ++ irDelta) ∗ tailPost sec rets)
            onExit [.int .w64 sec] := by
  rintro ⟨irDelta, h⟩
  -- Run 1: `sec = 0#64` (branch taken → block 1 → `udiv64(0, 7)`)
  have h0 : CtModelHolds false []
      (wpFn arm64V4Arch .traced envCtx cfg leakyBranchDivFn ab
        (fun rets => ctTraceOwn ([] ++ irDelta) ∗ post 0#64 rets)
        (fun rets => ctTraceOwn ([] ++ irDelta) ∗ tailPost 0#64 rets)
        onExit [.int .w64 0#64]) :=
    CtModelHolds.of_entails_empty rfl (h 0#64 [])
  have h0_f2 := h0.forall_elim 2
  dsimp only [wpBlockFuel, leakyBranchDivFn, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.reverse_cons, List.reverse_nil, List.nil_append, wpOps, wpOp, wpTerm,
    envGetList, envGet, List.map, List.getD, Option.getD_some,
    evalCorePureOp, evalCmpPred, evalBinOp, argAt, Val.asInt, Val.asBool,
    BinOp.isDiv, BinOp.isSignedDiv, arm64V4Arch, arm64EmitLeakTraced, arm64LeakToEffects?,
    arm64LeakMemBytes, List.nil_append] at h0_f2
  have h0_1 := h0_f2.emit_step (effs := [.pc 0#64]) rfl
  have h0_2 := h0_1.emit_step (effs := [.pc 0#64, .pc 1#64]) rfl
  have h0_3 := h0_2.emit_step (effs := [.pc 1#64]) rfl
  have h0_4 := h0_3.emit_step (effs := [.divOp .W64 false 0#64 7#64]) rfl
  have hEq0 : irDelta = [.pc 0#64, .pc 0#64, .pc 1#64, .pc 1#64, .divOp .W64 false 0#64 7#64] :=
    h0_4.ctTraceOwn_eq
  -- Run 2: `sec = 1#64` (branch not taken → block 2 → return `1`)
  have h1 : CtModelHolds false []
      (wpFn arm64V4Arch .traced envCtx cfg leakyBranchDivFn ab
        (fun rets => ctTraceOwn ([] ++ irDelta) ∗ post 1#64 rets)
        (fun rets => ctTraceOwn ([] ++ irDelta) ∗ tailPost 1#64 rets)
        onExit [.int .w64 1#64]) :=
    CtModelHolds.of_entails_empty rfl (h 1#64 [])
  have h1_f2 := h1.forall_elim 2
  dsimp only [wpBlockFuel, leakyBranchDivFn, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.reverse_cons, List.reverse_nil, List.nil_append, wpOps, wpOp, wpTerm,
    envGetList, envGet, List.map, List.getD, Option.getD_some,
    evalCorePureOp, evalCmpPred, evalBinOp, argAt, Val.asInt, Val.asBool,
    BinOp.isDiv, BinOp.isSignedDiv, arm64V4Arch, arm64EmitLeakTraced, arm64LeakToEffects?,
    arm64LeakMemBytes, List.nil_append] at h1_f2
  have h1_1 := h1_f2.emit_step (effs := [.pc 0#64]) rfl
  have h1_2 := h1_1.emit_step (effs := [.pc 0#64, .pc 0#64]) rfl
  have h1_3 := h1_2.emit_step (effs := [.pc 2#64]) rfl
  have hEq1 : irDelta = [.pc 0#64, .pc 0#64, .pc 0#64, .pc 2#64] :=
    h1_3.ctTraceOwn_eq
  have hContra := hEq0.symm.trans hEq1
  simp at hContra

/-- Direct corollary matching the exact H4-1 Reproducer A precondition
    `ctTraceOwn ct0 ∗ ditOwn .discarded true` (without `memCreditsUnbounded`). -/
theorem leakyBranchDivFn_rejects_reproA_pre
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : ProcessOutcome → List Effect → Prop)
    (post tailPost : BitVec 64 → List Val → SepProp) :
    ¬ ∃ irDelta : List Effect,
      ∀ (sec : BitVec 64) (ct0 : List Effect),
        (ctTraceOwn ct0 ∗ ditOwn .discarded true) ⊢
          wpFn arm64V4Arch .traced envCtx cfg leakyBranchDivFn ab
            (fun rets => ctTraceOwn (ct0 ++ irDelta) ∗ post sec rets)
            (fun rets => ctTraceOwn (ct0 ++ irDelta) ∗ tailPost sec rets)
            onExit [.int .w64 sec] := by
  rintro ⟨irDelta, h⟩
  refine leakyBranchDivFn_rejects_secret_independent_traced_wp envCtx cfg ab onExit post tailPost
    ⟨irDelta, fun sec ct0 => ?_⟩
  refine Entails.trans (by sep_perm :
      (ctTraceOwn ct0 ∗ ditOwn .discarded true ∗ memCreditsUnbounded) ⊢
      ((ctTraceOwn ct0 ∗ ditOwn .discarded true) ∗ memCreditsUnbounded)) ?_
  exact Entails.trans (sepConj_elim_left _ _) (h sec ct0)

/-- Companion `.erased` baseline for `leakyBranchDivFn`: accepted for every `sec : BitVec 64`,
    confirming that traced rejection is strictly due to CT leakage rather than safety failure. -/
theorem leakyBranchDivFn_accepts_erased
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : ProcessOutcome → List Effect → Prop) (sec : BitVec 64) :
    emp ⊢
      wpFn arm64V4Arch .erased envCtx cfg leakyBranchDivFn ab
        (fun rets => ⌜rets = [.int .w64 (if sec = 0#64 then 0#64 else 1#64)]⌝)
        (fun _ => ⌜False⌝)
        onExit [.int .w64 sec] := by
  refine sepForall_intro fun fuel => ?_
  cases fuel with
  | zero => exact Entails.rfl
  | succ fuel =>
      cases fuel with
      | zero =>
          simp only [wpBlockFuel, leakyBranchDivFn, List.getElem?_cons_zero, List.getElem?_cons_succ,
            List.reverse_cons, List.reverse_nil, List.nil_append, wpOps, wpOp, wpTerm,
            envGetList, envGet, List.map, List.getD, Option.getD_some,
            evalCorePureOp, evalCmpPred, argAt, Val.asInt, Val.asBool, ↓reduceDIte,
            arm64V4Arch, arm64EmitLeak, ite_self]
          change emp ⊢ (emp ∗ emp ∗ emp)
          rw [emp_sepConj, emp_sepConj]
          exact Entails.rfl
      | succ _ =>
          by_cases hsec : sec = 0#64
          · subst hsec
            simp only [wpBlockFuel, leakyBranchDivFn, List.getElem?_cons_zero, List.getElem?_cons_succ,
              List.reverse_cons, List.reverse_nil, List.nil_append, wpOps, wpOp, wpTerm,
              envGetList, envGet, List.map, List.getD, Option.getD_some,
              evalCorePureOp, evalCmpPred, evalBinOp, argAt, Val.asInt, Val.asBool,
              BinOp.isDiv, BinOp.isSignedDiv, ↓reduceDIte, beq_self_eq_true, ↓reduceIte,
              arm64V4Arch, arm64EmitLeak]
            change emp ⊢ (emp ∗ emp ∗ emp ∗ emp ∗ ⌜[Val.int W.w64 (0#64 / 7#64)] = [Val.int W.w64 (if (0#64 : BitVec 64) = 0#64 then 0#64 else 1#64)]⌝)
            rw [emp_sepConj, emp_sepConj, emp_sepConj, emp_sepConj]
            exact pure_intro (by decide)
          · have hne : (sec == 0#64) = false := beq_false_of_ne hsec
            simp only [wpBlockFuel, leakyBranchDivFn, List.getElem?_cons_zero, List.getElem?_cons_succ,
              List.reverse_cons, List.reverse_nil, List.nil_append, wpOps, wpOp, wpTerm,
              envGetList, envGet, List.map, List.getD, Option.getD_some,
              evalCorePureOp, evalCmpPred, argAt, Val.asInt, Val.asBool,
              ↓reduceDIte, hne, Bool.false_eq_true, ↓reduceIte,
              arm64V4Arch, arm64EmitLeak]
            change emp ⊢ (emp ∗ emp ∗ emp ∗ ⌜[Val.int W.w64 1#64] = [Val.int W.w64 (if sec = 0#64 then 0#64 else 1#64)]⌝)
            rw [emp_sepConj, emp_sepConj, emp_sepConj]
            exact pure_intro (by simp [hsec])

/-! ## 6. Negative Regression 2: Secret-Indexed Memory Load (`secretLoadFn`) -/

/-- V4 function performing a secret-indexed 64-bit load `load .w64 (0x10000 + secret)`. -/
@[expose] def secretLoadFn : V4Fn where
  cc := 0
  entry := 0
  allocas := []
  blocks := [{
    params := [.int .w64]
    ops := [.pure (.const .w64 0x10000#64) [], .pure (.bin .add .w64) [0, 1], .load .w64 0]
    term := .ret [0]
  }]

/-- **Negative Regression 2**: on the owned domain `sec = 0#64 ∨ sec = 8#64`, `secretLoadFn` has
    **NO** secret-independent traced WP proof (proving `.memRead` addresses are faithfully enforced
    by `arm64EmitLeakTraced` and can no longer be dropped): `sec = 0` forces
    `[.pc 0, .memRead 0x10000 8]` while `sec = 8` forces `[.pc 0, .memRead 0x10008 8]`. -/
theorem secretLoadFn_rejects_secret_independent_traced_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : ProcessOutcome → List Effect → Prop)
    (post tailPost : BitVec 64 → List Val → SepProp) :
    ¬ ∃ irDelta : List Effect,
      ∀ (sec : BitVec 64) (ct0 : List Effect),
        (sec = 0#64 ∨ sec = 8#64) →
        (ptsTo 0x10000#64 .full (List.replicate 8 0#8) ∗
          ptsTo 0x10008#64 .full (List.replicate 8 0#8) ∗
          ctTraceOwn ct0 ∗ ditOwn .discarded true ∗ memCreditsUnbounded) ⊢
          wpFn arm64V4Arch .traced envCtx cfg secretLoadFn ab
            (fun rets => ctTraceOwn (ct0 ++ irDelta) ∗ post sec rets)
            (fun rets => ctTraceOwn (ct0 ++ irDelta) ∗ tailPost sec rets)
            onExit [.int .w64 sec] := by
  rintro ⟨irDelta, h⟩
  -- Run 1: `sec = 0#64` → loads `0x10000#64`
  have h0 : CtModelHolds true []
      (wpFn arm64V4Arch .traced envCtx cfg secretLoadFn ab
        (fun rets => ctTraceOwn ([] ++ irDelta) ∗ post 0#64 rets)
        (fun rets => ctTraceOwn ([] ++ irDelta) ∗ tailPost 0#64 rets)
        onExit [.int .w64 0#64]) :=
    CtModelHolds.of_entails_twoSlots rfl (h 0#64 [] (Or.inl rfl))
  have h0_f1 := h0.forall_elim 1
  dsimp only [wpBlockFuel, secretLoadFn, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.reverse_cons, List.reverse_nil, List.nil_append, wpOps, wpOp, wpTerm,
    envGetList, envGet, List.map, List.getD, Option.getD_some,
    evalCorePureOp, evalBinOp, argAt, Val.asInt, Val.as64, MemW.bytes,
    BinOp.isDiv, arm64V4Arch, arm64EmitLeakTraced, arm64LeakToEffects?, arm64LeakMemBytes] at h0_f1
  have h0_1 := h0_f1.emit_step (effs := [.pc 0#64]) rfl
  have h0_2 := h0_1.emit_step (effs := [.memRead 0x10000#64 8]) rfl
  obtain ⟨bs0, _, h0_3⟩ := h0_2.load_step_twoSlots (Or.inl rfl)
  have hEq0 : irDelta = [.pc 0#64, .memRead 0x10000#64 8] := h0_3.ctTraceOwn_eq
  -- Run 2: `sec = 8#64` → loads `0x10008#64`
  have h1 : CtModelHolds true []
      (wpFn arm64V4Arch .traced envCtx cfg secretLoadFn ab
        (fun rets => ctTraceOwn ([] ++ irDelta) ∗ post 8#64 rets)
        (fun rets => ctTraceOwn ([] ++ irDelta) ∗ tailPost 8#64 rets)
        onExit [.int .w64 8#64]) :=
    CtModelHolds.of_entails_twoSlots rfl (h 8#64 [] (Or.inr rfl))
  have h1_f1 := h1.forall_elim 1
  dsimp only [wpBlockFuel, secretLoadFn, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.reverse_cons, List.reverse_nil, List.nil_append, wpOps, wpOp, wpTerm,
    envGetList, envGet, List.map, List.getD, Option.getD_some,
    evalCorePureOp, evalBinOp, argAt, Val.asInt, Val.as64, MemW.bytes,
    BinOp.isDiv, arm64V4Arch, arm64EmitLeakTraced, arm64LeakToEffects?, arm64LeakMemBytes] at h1_f1
  have h1_1 := h1_f1.emit_step (effs := [.pc 0#64]) rfl
  have h1_2 := h1_1.emit_step (effs := [.memRead 0x10008#64 8]) rfl
  obtain ⟨bs1, _, h1_3⟩ := h1_2.load_step_twoSlots (Or.inr rfl)
  have hEq1 : irDelta = [.pc 0#64, .memRead 0x10008#64 8] := h1_3.ctTraceOwn_eq
  have hContra := hEq0.symm.trans hEq1
  simp at hContra

/-- Companion `.erased` baseline for `secretLoadFn`: on the exact same guarded domain
    `sec = 0#64 ∨ sec = 8#64` and two-slot memory ownership, `secretLoadFn` IS accepted in
    `LeakModel.erased`, proving that `secretLoadFn_rejects_secret_independent_traced_wp` tests
    pure CT leakage (not missing memory ownership). -/
theorem secretLoadFn_accepts_guarded_erased
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : ProcessOutcome → List Effect → Prop)
    (sec : BitVec 64) (hsec : sec = 0#64 ∨ sec = 8#64) :
    (ptsTo 0x10000#64 .full (List.replicate 8 0#8) ∗
      ptsTo 0x10008#64 .full (List.replicate 8 0#8)) ⊢
      wpFn arm64V4Arch .erased envCtx cfg secretLoadFn ab
        (fun rets =>
          ⌜rets = [Val.decodeLE .w64 (List.replicate 8 0#8)]⌝ ∗
          ptsTo 0x10000#64 .full (List.replicate 8 0#8) ∗
          ptsTo 0x10008#64 .full (List.replicate 8 0#8))
        (fun _ => ⌜False⌝)
        onExit [.int .w64 sec] := by
  refine sepForall_intro fun fuel => ?_
  cases fuel with
  | zero =>
      rw [← emp_sepConj (ptsTo 0x10000#64 .full (List.replicate 8 0#8) ∗ _)]
      exact sepConj_elim_left _ _
  | succ _ =>
      rcases hsec with rfl | rfl
      · simp only [wpBlockFuel, secretLoadFn, List.getElem?_cons_zero, List.getElem?_cons_succ,
          List.reverse_cons, List.reverse_nil, List.nil_append, wpOps, wpOp, wpTerm,
          envGetList, envGet, List.map, List.getD, Option.getD_some,
          evalCorePureOp, evalBinOp, argAt, Val.asInt, Val.as64, MemW.bytes,
          BinOp.isDiv, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte,
          arm64V4Arch, arm64EmitLeak]
        change _ ⊢ (emp ∗ emp ∗
          uninitBupd AtomSep.IPM.instIpmLogicAtomSep
            ((∃ₛ dq : Dfrac, ∃ₛ bs : List (BitVec 8),
                ⌜bs.length = 8⌝ ∗ ptsTo 0x10000#64 dq bs ∗
                (ptsTo 0x10000#64 dq bs -∗
                  (⌜[Val.decodeLE .w64 bs] = [Val.decodeLE .w64 (List.replicate 8 0#8)]⌝ ∗
                    ptsTo 0x10000#64 .full (List.replicate 8 0#8) ∗
                    ptsTo 0x10008#64 .full (List.replicate 8 0#8)))) ∨ₛ _))
        rw [emp_sepConj, emp_sepConj]
        refine Entails.trans ?_ (uninitBupd_intro AtomSep.IPM.instIpmLogicAtomSep _)
        refine Entails.trans ?_ (sepOr_intro_left _ _)
        refine Entails.trans ?_ (sepExists_intro _ Dfrac.full)
        refine Entails.trans ?_ (sepExists_intro _ (List.replicate 8 0#8))
        refine pure_sepConj_intro_left (by rfl) ?_
        refine sepConj_mono_right _ ?_
        refine sepImp_intro ?_
        refine pure_sepConj_intro_left rfl ?_
        sep_perm
      · simp only [wpBlockFuel, secretLoadFn, List.getElem?_cons_zero, List.getElem?_cons_succ,
          List.reverse_cons, List.reverse_nil, List.nil_append, wpOps, wpOp, wpTerm,
          envGetList, envGet, List.map, List.getD, Option.getD_some,
          evalCorePureOp, evalBinOp, argAt, Val.asInt, Val.as64, MemW.bytes,
          BinOp.isDiv, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte,
          arm64V4Arch, arm64EmitLeak]
        change _ ⊢ (emp ∗ emp ∗
          uninitBupd AtomSep.IPM.instIpmLogicAtomSep
            ((∃ₛ dq : Dfrac, ∃ₛ bs : List (BitVec 8),
                ⌜bs.length = 8⌝ ∗ ptsTo 0x10008#64 dq bs ∗
                (ptsTo 0x10008#64 dq bs -∗
                  (⌜[Val.decodeLE .w64 bs] = [Val.decodeLE .w64 (List.replicate 8 0#8)]⌝ ∗
                    ptsTo 0x10000#64 .full (List.replicate 8 0#8) ∗
                    ptsTo 0x10008#64 .full (List.replicate 8 0#8)))) ∨ₛ _))
        rw [emp_sepConj, emp_sepConj]
        refine Entails.trans (by sep_perm :
          (ptsTo 0x10000#64 .full (List.replicate 8 0#8) ∗
            ptsTo 0x10008#64 .full (List.replicate 8 0#8)) ⊢
          (ptsTo 0x10008#64 .full (List.replicate 8 0#8) ∗
            ptsTo 0x10000#64 .full (List.replicate 8 0#8))) ?_
        refine Entails.trans ?_ (uninitBupd_intro AtomSep.IPM.instIpmLogicAtomSep _)
        refine Entails.trans ?_ (sepOr_intro_left _ _)
        refine Entails.trans ?_ (sepExists_intro _ Dfrac.full)
        refine Entails.trans ?_ (sepExists_intro _ (List.replicate 8 0#8))
        refine pure_sepConj_intro_left (by rfl) ?_
        refine sepConj_mono_right _ ?_
        refine sepImp_intro ?_
        refine pure_sepConj_intro_left rfl ?_
        sep_perm

/-! ## 7. Negative Regressions 3–5: Fail-Closed Traced `Op.syscall` (`F-01`) -/

/-- Leaky syscall function: invokes `SYS_exit(secret)`. -/
@[expose] def leakySyscallExitFn : V4Fn where
  cc := 0
  entry := 0
  allocas := []
  blocks := [{
    params := [.int .w64]
    ops := [.pure (.const .w64 93#64) [], .syscall 0 [1]]
    term := .ret []
  }]

/-- **Negative Regression 3 (`F-01`)**: `leakySyscallExitFn` fails closed in `wpFn .traced` for
    any secret, initial clean trace, postconditions, and exit predicate (preventing any vacuous
    discharge via double-`ctTraceOwn` collision). -/
theorem leakySyscallExitFn_rejects_traced_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : ProcessOutcome → List Effect → Prop)
    (post tailPost : List Val → SepProp)
    (sec : BitVec 64) (ct0 : List Effect) (hct0 : ctTrace? ct0 = some ct0) :
    ¬ ((ctTraceOwn ct0 ∗ ditOwn .discarded true ∗ memCreditsUnbounded) ⊢
      wpFn arm64V4Arch .traced envCtx cfg leakySyscallExitFn ab
        post tailPost onExit [.int .w64 sec]) := by
  intro h
  have hm := (CtModelHolds.of_entails_empty hct0 h).forall_elim 1
  dsimp only [wpBlockFuel, leakySyscallExitFn, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.reverse_cons, List.reverse_nil, List.nil_append, wpOps, wpOp, wpTerm,
    envGetList, envGet, List.map, List.getD, Option.getD_some,
    evalCorePureOp, argAt, Val.as64,
    arm64V4Arch, arm64EmitLeakTraced, arm64LeakToEffects?, arm64LeakMemBytes,
    arm64WpSyscall] at hm
  have hm1 := hm.emit_step (effs := [.pc 0#64]) rfl
  have hm2 := hm1.emit_step (effs := [.svcObs 93#64 [sec]]) rfl
  exact hm2.not_false

/-- Leaky branch + division followed by a returning syscall (`SYS_getpid`):
    `if sec == 0 then udiv64(sec, 7); getpid(); 0 else getpid(); 0`. -/
@[expose] def leakyBranchThenGetpidFn : V4Fn where
  cc := 0
  entry := 0
  allocas := []
  blocks := [
    { params := [.int .w64]
      ops := [.pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0]]
      term := .condBr 0 1 [2] 2 [2] },
    { params := [.int .w64]
      ops := [.pure (.const .w64 7#64) [], .pure (.bin .udiv .w64) [1, 0],
              .pure (.const .w64 172#64) [], .syscall 0 [], .pure (.const .w64 0#64) []]
      term := .ret [0] },
    { params := [.int .w64]
      ops := [.pure (.const .w64 172#64) [], .syscall 0 [], .pure (.const .w64 0#64) []]
      term := .ret [0] }
  ]

/-- **Negative Regression 4 (`F-01`)**: `leakyBranchThenGetpidFn` fails closed in `wpFn .traced`
    on every execution path, so a subsequent whitelisted syscall can never erase a preceding
    secret branch or division. -/
theorem leakyBranchThenGetpidFn_rejects_traced_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : ProcessOutcome → List Effect → Prop)
    (post tailPost : List Val → SepProp)
    (sec : BitVec 64) (ct0 : List Effect) (hct0 : ctTrace? ct0 = some ct0) :
    ¬ ((ctTraceOwn ct0 ∗ ditOwn .discarded true ∗ memCreditsUnbounded) ⊢
      wpFn arm64V4Arch .traced envCtx cfg leakyBranchThenGetpidFn ab
        post tailPost onExit [.int .w64 sec]) := by
  intro h
  have hm := (CtModelHolds.of_entails_empty hct0 h).forall_elim 2
  by_cases hsec : sec = 0#64
  · subst hsec
    dsimp only [wpBlockFuel, leakyBranchThenGetpidFn, List.getElem?_cons_zero, List.getElem?_cons_succ,
      List.reverse_cons, List.reverse_nil, List.nil_append, wpOps, wpOp, wpTerm,
      envGetList, envGet, List.map, List.getD, Option.getD_some,
      evalCorePureOp, evalCmpPred, evalBinOp, argAt, Val.asInt, Val.asBool, Val.as64,
      BinOp.isDiv, BinOp.isSignedDiv,
      arm64V4Arch, arm64EmitLeakTraced, arm64LeakToEffects?, arm64LeakMemBytes,
      arm64WpSyscall] at hm
    have hm1 := hm.emit_step (effs := [.pc 0#64]) rfl
    have hm2 := hm1.emit_step (effs := [.pc 0#64, .pc 1#64]) rfl
    have hm3 := hm2.emit_step (effs := [.pc 1#64]) rfl
    have hm4 := hm3.emit_step (effs := [.divOp .W64 false 0#64 7#64]) rfl
    have hm5 := hm4.emit_step (effs := [.svcObs 172#64 []]) rfl
    exact hm5.not_false
  · have hne : (sec == 0#64) = false := beq_false_of_ne hsec
    simp only [wpBlockFuel, leakyBranchThenGetpidFn, List.getElem?_cons_zero, List.getElem?_cons_succ,
      List.reverse_cons, List.reverse_nil, List.nil_append, wpOps, wpOp, wpTerm,
      envGetList, envGet, List.map, List.getD, Option.getD_some,
      evalCorePureOp, evalCmpPred, argAt, Val.asInt, Val.asBool, Val.as64,
      ↓reduceDIte, hne, Bool.false_eq_true, ↓reduceIte,
      arm64V4Arch, arm64EmitLeakTraced, arm64LeakToEffects?, arm64LeakMemBytes,
      arm64WpSyscall] at hm
    have hm1 := hm.emit_step (effs := [.pc 0#64]) rfl
    have hm2 := hm1.emit_step (effs := [.pc 0#64, .pc 0#64]) rfl
    have hm3 := hm2.emit_step (effs := [.pc 2#64]) rfl
    have hm4 := hm3.emit_step (effs := [.svcObs 172#64 []]) rfl
    exact hm4.not_false

/-- Minimal returning syscall function: invokes `SYS_getpid()` and returns `0`. -/
@[expose] def getpid0Fn : V4Fn where
  cc := 0
  entry := 0
  allocas := []
  blocks := [{
    params := []
    ops := [.pure (.const .w64 172#64) [], .syscall 0 [], .pure (.const .w64 0#64) []]
    term := .ret [0]
  }]

/-- **Negative Regression 5 (`F-01`)**: `getpid0Fn` fails closed in `wpFn .traced`, confirming
    that traced V4 IR syscalls can neither be discharged vacuously nor trigger a `→ False`
    contradiction on `Arm64FnLowerSoundEff`. -/
theorem getpid0Fn_rejects_traced_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : ProcessOutcome → List Effect → Prop)
    (post tailPost : List Val → SepProp)
    (ct0 : List Effect) (hct0 : ctTrace? ct0 = some ct0) :
    ¬ ((ctTraceOwn ct0 ∗ ditOwn .discarded true ∗ memCreditsUnbounded) ⊢
      wpFn arm64V4Arch .traced envCtx cfg getpid0Fn ab
        post tailPost onExit []) := by
  intro h
  have hm := (CtModelHolds.of_entails_empty hct0 h).forall_elim 1
  dsimp only [wpBlockFuel, getpid0Fn, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.reverse_cons, List.reverse_nil, List.nil_append, wpOps, wpOp, wpTerm,
    envGetList, envGet, List.map, List.getD, Option.getD_some,
    evalCorePureOp, argAt, Val.as64,
    arm64V4Arch, arm64EmitLeakTraced, arm64LeakToEffects?, arm64LeakMemBytes,
    arm64WpSyscall] at hm
  have hm1 := hm.emit_step (effs := [.pc 0#64]) rfl
  have hm2 := hm1.emit_step (effs := [.svcObs 172#64 []]) rfl
  exact hm2.not_false

/-! ## 8. Negative Regressions 6–7: Standalone `.divOp` and Same-Target `.switch` -/

/-- Branchless V4 function performing a standalone secret division `udiv64(secret, 7)`. -/
@[expose] def pureDivFn : V4Fn where
  cc := 0
  entry := 0
  allocas := []
  blocks := [{
    params := [.int .w64]
    ops := [.pure (.const .w64 7#64) [], .pure (.bin .udiv .w64) [1, 0]]
    term := .ret [0]
  }]

/-- **Negative Regression 6**: standalone `udiv64(secret, 7)` (without `condBr`) has **NO**
    secret-independent traced WP proof on `sec = 0#64 ∨ sec = 1#64`: `sec = 0` forces
    `[.pc 0, .divOp .W64 false 0 7]` while `sec = 1` forces `[.pc 0, .divOp .W64 false 1 7]`. -/
theorem pureDivFn_rejects_secret_independent_traced_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : ProcessOutcome → List Effect → Prop)
    (post tailPost : BitVec 64 → List Val → SepProp) :
    ¬ ∃ irDelta : List Effect,
      ∀ (sec : BitVec 64) (ct0 : List Effect),
        (sec = 0#64 ∨ sec = 1#64) →
        (ctTraceOwn ct0 ∗ ditOwn .discarded true ∗ memCreditsUnbounded) ⊢
          wpFn arm64V4Arch .traced envCtx cfg pureDivFn ab
            (fun rets => ctTraceOwn (ct0 ++ irDelta) ∗ post sec rets)
            (fun rets => ctTraceOwn (ct0 ++ irDelta) ∗ tailPost sec rets)
            onExit [.int .w64 sec] := by
  rintro ⟨irDelta, h⟩
  have h0 : CtModelHolds false []
      (wpFn arm64V4Arch .traced envCtx cfg pureDivFn ab
        (fun rets => ctTraceOwn ([] ++ irDelta) ∗ post 0#64 rets)
        (fun rets => ctTraceOwn ([] ++ irDelta) ∗ tailPost 0#64 rets)
        onExit [.int .w64 0#64]) :=
    CtModelHolds.of_entails_empty rfl (h 0#64 [] (Or.inl rfl))
  have h0_f1 := h0.forall_elim 1
  dsimp only [wpBlockFuel, pureDivFn, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.reverse_cons, List.reverse_nil, List.nil_append, wpOps, wpOp, wpTerm,
    envGetList, envGet, List.map, List.getD, Option.getD_some,
    evalCorePureOp, evalBinOp, argAt, Val.asInt, BinOp.isDiv, BinOp.isSignedDiv,
    arm64V4Arch, arm64EmitLeakTraced, arm64LeakToEffects?, arm64LeakMemBytes] at h0_f1
  have h0_1 := h0_f1.emit_step (effs := [.pc 0#64]) rfl
  have h0_2 := h0_1.emit_step (effs := [.divOp .W64 false 0#64 7#64]) rfl
  have hEq0 : irDelta = [.pc 0#64, .divOp .W64 false 0#64 7#64] := h0_2.ctTraceOwn_eq
  have h1 : CtModelHolds false []
      (wpFn arm64V4Arch .traced envCtx cfg pureDivFn ab
        (fun rets => ctTraceOwn ([] ++ irDelta) ∗ post 1#64 rets)
        (fun rets => ctTraceOwn ([] ++ irDelta) ∗ tailPost 1#64 rets)
        onExit [.int .w64 1#64]) :=
    CtModelHolds.of_entails_empty rfl (h 1#64 [] (Or.inr rfl))
  have h1_f1 := h1.forall_elim 1
  dsimp only [wpBlockFuel, pureDivFn, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.reverse_cons, List.reverse_nil, List.nil_append, wpOps, wpOp, wpTerm,
    envGetList, envGet, List.map, List.getD, Option.getD_some,
    evalCorePureOp, evalBinOp, argAt, Val.asInt, BinOp.isDiv, BinOp.isSignedDiv,
    arm64V4Arch, arm64EmitLeakTraced, arm64LeakToEffects?, arm64LeakMemBytes] at h1_f1
  have h1_1 := h1_f1.emit_step (effs := [.pc 0#64]) rfl
  have h1_2 := h1_1.emit_step (effs := [.divOp .W64 false 1#64 7#64]) rfl
  have hEq1 : irDelta = [.pc 0#64, .divOp .W64 false 1#64 7#64] := h1_2.ctTraceOwn_eq
  have hContra := hEq0.symm.trans hEq1
  simp at hContra

/-- V4 function with a secret-scrutinized `.switch` whose arms all target the same block 1. -/
@[expose] def leakySwitchFn : V4Fn where
  cc := 0
  entry := 0
  allocas := []
  blocks := [
    { params := [.int .w64]
      ops := []
      term := .switch 0 [(1, []), (1, [])] (some (1, [])) },
    { params := []
      ops := [.pure (.const .w64 0#64) []]
      term := .ret [0] }
  ]

/-- **Negative Regression 7**: `leakySwitchFn` (both switch arms jumping to the same target block)
    has **NO** secret-independent traced WP proof on `sec = 0#64 ∨ sec = 1#64`: `sec = 0` forces
    `[.pc 0, .pc 0, .pc 0, .pc 1]` while `sec = 1` forces `[.pc 0, .pc 0, .pc 1, .pc 1]`. -/
theorem leakySwitchFn_rejects_secret_independent_traced_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : ProcessOutcome → List Effect → Prop)
    (post tailPost : BitVec 64 → List Val → SepProp) :
    ¬ ∃ irDelta : List Effect,
      ∀ (sec : BitVec 64) (ct0 : List Effect),
        (sec = 0#64 ∨ sec = 1#64) →
        (ctTraceOwn ct0 ∗ ditOwn .discarded true ∗ memCreditsUnbounded) ⊢
          wpFn arm64V4Arch .traced envCtx cfg leakySwitchFn ab
            (fun rets => ctTraceOwn (ct0 ++ irDelta) ∗ post sec rets)
            (fun rets => ctTraceOwn (ct0 ++ irDelta) ∗ tailPost sec rets)
            onExit [.int .w64 sec] := by
  rintro ⟨irDelta, h⟩
  have h0 : CtModelHolds false []
      (wpFn arm64V4Arch .traced envCtx cfg leakySwitchFn ab
        (fun rets => ctTraceOwn ([] ++ irDelta) ∗ post 0#64 rets)
        (fun rets => ctTraceOwn ([] ++ irDelta) ∗ tailPost 0#64 rets)
        onExit [.int .w64 0#64]) :=
    CtModelHolds.of_entails_empty rfl (h 0#64 [] (Or.inl rfl))
  have h0_f2 := h0.forall_elim 2
  dsimp only [wpBlockFuel, leakySwitchFn, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.reverse_cons, List.reverse_nil, List.nil_append, wpOps, wpOp, wpTerm,
    envGetList, envGet, List.map, List.getD, Option.getD_some,
    evalCorePureOp, argAt, Val.asNat,
    arm64V4Arch, arm64EmitLeakTraced, arm64LeakToEffects?, arm64LeakMemBytes] at h0_f2
  have h0_1 := h0_f2.emit_step (effs := [.pc 0#64]) rfl
  have h0_2 := h0_1.emit_step (effs := [.pc 0#64, .pc 0#64]) rfl
  have h0_3 := h0_2.emit_step (effs := [.pc 1#64]) rfl
  have hEq0 : irDelta = [.pc 0#64, .pc 0#64, .pc 0#64, .pc 1#64] := h0_3.ctTraceOwn_eq
  have h1 : CtModelHolds false []
      (wpFn arm64V4Arch .traced envCtx cfg leakySwitchFn ab
        (fun rets => ctTraceOwn ([] ++ irDelta) ∗ post 1#64 rets)
        (fun rets => ctTraceOwn ([] ++ irDelta) ∗ tailPost 1#64 rets)
        onExit [.int .w64 1#64]) :=
    CtModelHolds.of_entails_empty rfl (h 1#64 [] (Or.inr rfl))
  have h1_f2 := h1.forall_elim 2
  dsimp only [wpBlockFuel, leakySwitchFn, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.reverse_cons, List.reverse_nil, List.nil_append, wpOps, wpOp, wpTerm,
    envGetList, envGet, List.map, List.getD, Option.getD_some,
    evalCorePureOp, argAt, Val.asNat,
    arm64V4Arch, arm64EmitLeakTraced, arm64LeakToEffects?, arm64LeakMemBytes] at h1_f2
  have h1_1 := h1_f2.emit_step (effs := [.pc 0#64]) rfl
  have h1_2 := h1_1.emit_step (effs := [.pc 0#64, .pc 1#64]) rfl
  have h1_3 := h1_2.emit_step (effs := [.pc 1#64]) rfl
  have hEq1 : irDelta = [.pc 0#64, .pc 0#64, .pc 1#64, .pc 1#64] := h1_3.ctTraceOwn_eq
  have hContra := hEq0.symm.trans hEq1
  simp at hContra

end

end ProofLib.Arm64.Testing.V4.Soundness
