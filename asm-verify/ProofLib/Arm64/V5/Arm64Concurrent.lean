/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5.Arm64Bridge
public import ProofLib.Arm64.V5.Arm64ConcLower
public import ProofLib.Arm64.V4.Arm64Concurrent

import ProofLib.Arm64.Sep.Tactics
import ProofLib.Arm64.BV.MemEval
import ProofLib.Arm64.BV.EvalPure
import ProofLib.Arm64.IPM.Concurrent

/-!
# ProofLib V5 Concurrent Iris Bridge & 3-State Blocking Futex Mutex (`ProofLib.Arm64.V5.Arm64Concurrent`)

- **Layer / Role**: Untrusted AArch64 ProofLib V5 concurrency layer (`prooflib-arm64`,
  `Role::Proof`, `0` TCB edits).
- **Exports**:
  1. **Zero-cost V5 → Concurrent Iris (`ConcFnSpecAt` / `MtWp`) bridges** (re-exporting
     `ProofLib.Arm64.V5.Arm64ConcLower`: `machCallWpConc`, `Arm64AbiLowerSoundConc[With]`,
     `Arm64ProgLinkedConc`, `prog_link_sound_conc`, `concFnSpecAt_of_wpProgCallConc*`,
     commuting square, and Tier-1 `Mem2Reg`/`BufReaches` concurrent lifters):
     - `wpOneStep_of_evalPure`: 1-line lift of any `evalPureInstr?` pure AArch64 step directly into
       `WpOneStep onExit E pc` at arbitrary mask `E`.
     - `concFnSpecAt_of_wpProgCall[_ctx|_tpidr]` (Tier 0 `MidProg` → `ConcFnSpecAt`).
     - `concFnSpecAt_of_callSpec_funcIR_buf_tpidr` (Tier 1 `Mem2Reg` + `BufWitness` → `ConcFnSpecAt`).
     - `mtWp_bl_fnSpecAt` / `mtWp_bl_abiCallOk`: step a real AArch64 `BL target` instruction inside
       a concurrent `MtWp onExit Mask.top pc` thread, invoke any sequential/V2/V4/V5 `FnSpecAt` or
       `AbiCallOk` leaf, preserve callee-saved registers and arbitrary Iris invariants/frames, and
       resume at `pc + 4#64`.
  2. **Verified 3-State Blocking Futex Mutex** (`0 = unlocked`, `1 = locked-uncontended`,
     `2 = locked-contended`, matching standard Linux/Go `runtime.lock2`/`unlock2` futex protocols):
     - `futexMutexInv`, `futexMutex_alloc`
     - `futexMutexAcquireCode` (14 AArch64 instructions: `ADD`, `MOVZ`, `CASAL` fast path, `SWPAL`
       + blocking `SYS_futex(FUTEX_WAIT_PRIVATE)` slow-path loop) and `futexMutex_acquire`
     - `futexMutexReleaseCode` (8 AArch64 instructions: `MOVZ`, `SWPAL`, `SUB`, `CBZ` fast path,
       `SYS_futex(FUTEX_WAKE_PRIVATE)` slow path) and `futexMutex_release`
-/

set_option autoImplicit false

namespace ProofLib.Arm64.V5

open _root_.Arm64 _root_.Arm64.Process
open AsmCore.Process
open AtomSep AtomSep.ObjLink AtomSep.ABI.V2 AtomSep.IPM
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open ProofLib.Core.V5

public section

/-! ## 1. ProofLib V5 → Concurrent Iris (`ConcFnSpecAt` / `MtWp`) Bridges -/

/-- Lift any pure AArch64 instruction step evaluated by `evalPureInstr?` into `WpOneStep` at
    arbitrary mask `E`. -/
theorem wpOneStep_of_evalPure {onExit : ProcessOutcome → Prop} {E : Mask}
    {pc nextPc : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heval : evalPureInstr? pc inst rb = some (nextPc, rb'))
    (hcpu : AtomSep.instrSupportedBy .baseline inst = true := by rfl) :
    (codeAt pc (leBytes32 word) ∗ regsOwn rb) ⊢
      WpOneStep onExit E pc (fun opc => ⌜opc = some nextPc⌝ ∗ regsOwn rb') := by
  have hns : inst ≠ .system false 0#16 := fun h => by
    rw [h] at heval; dsimp only [evalPureInstr?] at heval; cases heval
  refine WpOneStep.step_pure_instr_inv halign hdec (h_not_svc := hns) (h_not_dit := by
      cases inst with
      | msrDitImm _ => dsimp only [evalPureInstr?] at heval; cases heval
      | sysReg isRead _ _ =>
          cases isRead
          · dsimp only [evalPureInstr?] at heval; cases heval
          · rfl
      | _ => rfl) (h_not_msr_fpcr := by
      intro rt h; rw [h] at heval; dsimp only [evalPureInstr?] at heval; cases heval)
    (hdet := by
      cases inst with
      | sve _ => dsimp only [evalPureInstr?] at heval; cases heval
      | sysReg isRead _ _ =>
          cases isRead
          · dsimp only [evalPureInstr?] at heval; cases heval
          · rfl
      | _ => rfl)
    (hnm := by
      cases inst with
      | sve _ => dsimp only [evalPureInstr?] at heval; cases heval
      | _ => rfl) fun s hrun hpc_s hrb_s hfpcr_s => ?_
  have hsound := evalPureInstr?_sound (s := s) hpc_s hfpcr_s (hrb_s ▸ heval)
    (AtomSep.instrSupportedBy_of_baseline hcpu s.cpu)
  rw [hsound]
  refine ⟨by simpa using hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact MachineRegs.ofState_applyToState rb' s

theorem wpOneStep_movz {onExit : ProcessOutcome → Prop} {E : Mask}
    {pc nextPc : BitVec 64} {word : BitVec 32} {w : Width} {rd : Reg} {imm16 : BitVec 16} {hw : Nat}
    {rb rb' : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.moveWide w .MOVZ rd imm16 hw))
    (hnext : pc + 4#64 = nextPc)
    (hrb : rb.writeReg w rd ((imm16.zeroExtend 64) <<< hw) = rb') :
    (codeAt pc (leBytes32 word) ∗ regsOwn rb) ⊢
      WpOneStep onExit E pc (fun opc => ⌜opc = some nextPc⌝ ∗ regsOwn rb') :=
  wpOneStep_of_evalPure halign hdec (by
    dsimp only [evalPureInstr?, evalMoveWidePure]
    rw [hnext, hrb])

theorem wpOneStep_add_x64_zero {onExit : ProcessOutcome → Prop} {E : Mask}
    {pc nextPc : BitVec 64} {word : BitVec 32} {rd rn : Reg} {rb rb' : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.addSubImm .W64 .ADD rd rn 0#12 false))
    (hnext : pc + 4#64 = nextPc)
    (hrb : rb.writeReg64 rd (rb.readReg64 rn) = rb') :
    (codeAt pc (leBytes32 word) ∗ regsOwn rb) ⊢
      WpOneStep onExit E pc (fun opc => ⌜opc = some nextPc⌝ ∗ regsOwn rb') :=
  wpOneStep_of_evalPure halign hdec (by
    dsimp only [evalPureInstr?, evalAddSubImmPure, evalAddSubNoCarry, applyOptPState,
      MachineRegs.readReg, MachineRegs.writeReg]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have h0 : (0#12 : BitVec 12).zeroExtend 64 = 0#64 := by decide
    rw [h0, BitVec.add_zero, hnext, hrb])

theorem wpOneStep_sub_w32_imm {onExit : ProcessOutcome → Prop} {E : Mask}
    {pc nextPc : BitVec 64} {word : BitVec 32} {rd rn : Reg} {imm12 : BitVec 12}
    {rb rb' : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.addSubImm .W32 .SUB rd rn imm12 false))
    (hnext : pc + 4#64 = nextPc)
    (hrb : rb.writeReg .W32 rd ((((rb.readReg .W32 rn).truncate 32) - (imm12.zeroExtend 32)).zeroExtend 64) = rb') :
    (codeAt pc (leBytes32 word) ∗ regsOwn rb) ⊢
      WpOneStep onExit E pc (fun opc => ⌜opc = some nextPc⌝ ∗ regsOwn rb') :=
  wpOneStep_of_evalPure halign hdec (by
    dsimp only [evalPureInstr?, evalAddSubImmPure, evalAddSubNoCarry, applyOptPState]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have himm : (imm12.zeroExtend 64).truncate 32 = imm12.zeroExtend 32 := by bv_omega
    rw [himm, hnext, hrb])

theorem wpOneStep_cbz_w32 {onExit : ProcessOutcome → Prop} {E : Mask}
    {pc nextPc : BitVec 64} {word : BitVec 32} {rt : Reg} {off : BitVec 64} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.cbz .W32 false rt off))
    (hnext : (if rb.readReg .W32 rt == 0#64 then pc + off else pc + 4#64) = nextPc) :
    (codeAt pc (leBytes32 word) ∗ regsOwn rb) ⊢
      WpOneStep onExit E pc (fun opc => ⌜opc = some nextPc⌝ ∗ regsOwn rb) :=
  wpOneStep_of_evalPure halign hdec (by
    dsimp only [evalPureInstr?]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hnext])

theorem wpOneStep_b {onExit : ProcessOutcome → Prop} {E : Mask}
    {pc nextPc : BitVec 64} {word : BitVec 32} {off : BitVec 64} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.b off))
    (hnext : pc + off = nextPc) :
    (codeAt pc (leBytes32 word) ∗ regsOwn rb) ⊢
      WpOneStep onExit E pc (fun opc => ⌜opc = some nextPc⌝ ∗ regsOwn rb) :=
  wpOneStep_of_evalPure halign hdec (by
    dsimp only [evalPureInstr?]
    rw [hnext])

private theorem writeReg64_lr (rb : MachineRegs) (v : BitVec 64) :
    rb.writeReg64 Reg.lr v = { rb with x30 := v } := rfl

private theorem writeReg64_x4_read_x0 (rb : MachineRegs) :
    rb.writeReg64 .x4 (rb.readReg64 .x0) = { rb with x4 := rb.x0 } := rfl

private theorem writeReg_w32_x1_zext (rb : MachineRegs) (v : BitVec 32) :
    rb.writeReg .W32 .x1 (v.zeroExtend 64) = { rb with x1 := v.zeroExtend 64 } := by
  change { rb with x1 := ((v.zeroExtend 64).truncate 32).zeroExtend 64 } = { rb with x1 := v.zeroExtend 64 }
  congr 1; bv_omega

private theorem isAligned_w32_of_mod4 {a : BitVec 64} (h : a.toNat % 4 = 0) :
    MemWidth.isAligned .W32 a = true := by
  simp only [MemWidth.isAligned, beq_iff_eq]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (3#64 : BitVec 64).toNat = 2 ^ 2 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod]
  simpa using h

private theorem evalAtomicOp_swp_w32 (oldVal : BitVec 64) (v : BitVec 32) :
    (evalAtomicOp .SWP .W32 oldVal (v.zeroExtend 64)).truncate 32 = v := by
  simp only [evalAtomicOp, MemWidth.bytes]
  have hmask : (if 4 * 8 ≥ 64 then BitVec.allOnes 64 else 1#64 <<< (4 * 8) - 1#64) = 0xffffffff#64 := by decide
  rw [hmask]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_and,
    show (0xffffffff#64 : BitVec 64).toNat = 2 ^ 32 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
  simpa using Nat.mod_eq_of_lt v.isLt

theorem wpOneStep_bl {onExit : ProcessOutcome → Prop} {E : Mask}
    {pc nextPc : BitVec 64} {word : BitVec 32} {off : BitVec 64} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.bl off))
    (hnext : pc + off = nextPc) :
    (codeAt pc (leBytes32 word) ∗ regsOwn rb) ⊢
      WpOneStep onExit E pc (fun opc => ⌜opc = some nextPc⌝ ∗ regsOwn { rb with x30 := pc + 4#64 }) :=
  wpOneStep_of_evalPure halign hdec (by
    dsimp only [evalPureInstr?]
    rw [hnext, writeReg64_lr])

/-- Lift any Tier 0 `MidProg` (`wpProgCall`, no-`tpidr`) proof directly into `ConcFnSpecAt`. -/
theorem concFnSpecAt_of_wpProgCall {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    {P : MidProg} {ext : Arm64EnvCtx} {stackOf : SymId → Nat} {flavor : AbiFlavor}
    {sym : SymId} {ccId : CallConvId} {cc : CallConv Arm64Loc} {sig : CallSig}
    {spec : V4CallSpec SepProp} {tp : BitVec 64}
    (hLinked : Arm64ProgLinked onExit ctx P ext stackOf flavor)
    (hLookup : ext.callConvs.lookup ccId = some cc)
    (hSig : callConvToCallSig? cc (stackOf sym) flavor = some sig)
    (hWp : ∀ args, spec.pre args ⊢
      wpProgCall arm64V4Arch .erased P ext { tlsBase := tp } (fun o _ => onExit o) sym ccId args
        (spec.post args)) :
    ctx ⊢ ConcFnSpecAt onExit (ext.symAddr sym) (V4CallSpec.toCallSpec sig spec) :=
  (fnSpecAt_of_wpProgCall hLinked hLookup hSig hWp).trans fnSpecAt_to_concFnSpecAt

/-- Lift any Tier 0 `MidProg` (`wpProgCall`, context-carrying) proof directly into `ConcFnSpecAt`. -/
theorem concFnSpecAt_of_wpProgCall_ctx {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    {P : MidProg} {ext : Arm64EnvCtx} {stackOf : SymId → Nat} {flavor : AbiFlavor}
    {sym : SymId} {ccId : CallConvId} {cc : CallConv Arm64Loc} {sig : CallSig}
    {spec : V4CallSpec SepProp} {tp : BitVec 64}
    (hLinked : Arm64ProgLinked onExit ctx P ext stackOf flavor)
    (hLookup : ext.callConvs.lookup ccId = some cc)
    (hSig : callConvToCallSig? cc (stackOf sym) flavor = some sig)
    (hWp : ∀ args, (ctx ∗ spec.pre args) ⊢
      wpProgCall arm64V4Arch .erased P ext { tlsBase := tp } (fun o _ => onExit o) sym ccId args
        (spec.post args)) :
    ctx ⊢ ConcFnSpecAt onExit (ext.symAddr sym) (V4CallSpec.toCallSpec sig spec) :=
  (fnSpecAt_of_wpProgCall_ctx hLinked hLookup hSig hWp).trans fnSpecAt_to_concFnSpecAt

/-- Lift any Tier 0 `MidProg` (`wpProgCall`, `tpidr`-parametric) proof directly into `ConcFnSpecAt`. -/
theorem concFnSpecAt_of_wpProgCall_tpidr {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    {P : MidProg} {ext : Arm64EnvCtx} {stackOf : SymId → Nat} {flavor : AbiFlavor}
    {sym : SymId} {ccId : CallConvId} {cc : CallConv Arm64Loc} {sig : CallSig}
    {spec : V4CallSpec SepProp}
    [∀ args, SepNoTpidr (spec.pre args)] [∀ args rets, SepNoTpidr (spec.post args rets)]
    (hLinked : Arm64ProgLinkedTpidr onExit ctx P ext stackOf flavor)
    (hLookup : ext.callConvs.lookup ccId = some cc)
    (hSig : callConvToCallSig? cc (stackOf sym) flavor = some sig)
    (hWp : ∀ (tp : BitVec 64) (args : List Val), spec.pre args ⊢
      wpProgCall arm64V4Arch .erased P ext { tlsBase := tp } (fun o _ => onExit o) sym ccId args
        (spec.post args)) :
    ctx ⊢ ConcFnSpecAt onExit (ext.symAddr sym) (V4CallSpec.toCallSpec sig spec) :=
  (fnSpecAt_of_wpProgCall_tpidr hLinked hLookup hSig hWp).trans fnSpecAt_to_concFnSpecAt

/-- Lift any Tier 1 (`Mem2Reg` + `BufWitness`) proof directly into `ConcFnSpecAt`. -/
theorem concFnSpecAt_of_callSpec_funcIR_buf_tpidr {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {envCtx : Arm64EnvCtx} {ccId : CallConvId} {nArgs nRets sn stackNeed : Nat}
    {flavor : AbiFlavor} {fn : V4Fn} {plan : Mem2RegPlan} {spec : CallSpec}
    [∀ xs, SepNoTpidr (spec.pre xs)] [∀ xs rs, SepNoTpidr (spec.post xs rs)]
    (hValid : checkMem2Reg fn plan = true)
    (hNil : plan.kept = [])
    (hSigEq : spec.sig = CallSig.c nArgs nRets sn flavor)
    (hStack : stackNeed ≤ sn)
    (hLower : Arm64AbiLowerSoundTermTpidr onExit entry ctx envCtx
      (aapcs64CallConv nArgs nRets 0 0 false) stackNeed flavor fn)
    (hProof : ∀ tp args ab,
      (V4CallSpec.ofCallSpecExact ccId nArgs nRets spec).pre args ⊢
        BufWitness (promoteFn fn plan) envCtx.symAddr ab tp fn.entry args (initRegs plan)
          ((V4CallSpec.ofCallSpecExact ccId nArgs nRets spec).post args))
    (hA : nArgs ≤ 8 := by decide) (hR : nRets ≤ 8 := by decide) :
    ctx ⊢ ConcFnSpecAt onExit entry spec :=
  (fnSpecAt_of_callSpec_funcIR_buf_tpidr hValid hNil hSigEq hStack hLower hProof hA hR).trans
    fnSpecAt_to_concFnSpecAt

/-- Step an AArch64 `BL target` instruction inside a concurrent `MtWp onExit Mask.top pc` thread,
    calling any sequential/V2/V4/V5 `FnSpecAt onExit target spec` leaf function, preserving
    callee-saved registers and arbitrary Iris invariants/concurrent frame `R`, and resuming at
    `pc + 4#64`. -/
theorem mtWp_bl_fnSpecAt {onExit : ProcessOutcome → Prop} {pc target : BitVec 64}
    {word : BitVec 32} {offset : BitVec 64}
    {spec : CallSpec} (rb : MachineRegs) (cap : Nat) (R : SepProp)
    (hpc : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.bl offset))
    (htarget : pc + offset = target)
    (hsp : rb.sp.toNat % 16 = 0)
    (hcap : spec.sig.stackNeed ≤ cap)
    (hcont : (concMode ∗
      (∃ₛ rb', ⌜CalleeSavedPreservedFor spec.sig.flavor { rb with x30 := pc + 4#64 } rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp cap ∗
        spec.post (spec.sig.readArgs { rb with x30 := pc + 4#64 }) (spec.sig.readRets rb') ∗ R)) ⊢
      MtWp onExit Mask.top (pc + 4#64)) :
    (concMode ∗ codeAt pc (leBytes32 word) ∗ FnSpecAt onExit target spec ∗
     regsOwn rb ∗ StackBelow rb.sp cap ∗
     spec.pre (spec.sig.readArgs { rb with x30 := pc + 4#64 }) ∗ R) ⊢
      MtWp onExit Mask.top pc := by
  have hbl :
      (codeAt pc (leBytes32 word) ∗ regsOwn rb) ⊢
        WpOneStep onExit Mask.top pc (fun opc =>
          ⌜opc = some target⌝ ∗ regsOwn { rb with x30 := pc + 4#64 }) :=
    wpOneStep_bl hpc hdec htarget
  have hre :
      (concMode ∗ codeAt pc (leBytes32 word) ∗ FnSpecAt onExit target spec ∗
       regsOwn rb ∗ StackBelow rb.sp cap ∗
       spec.pre (spec.sig.readArgs { rb with x30 := pc + 4#64 }) ∗ R) ⊢
      ((codeAt pc (leBytes32 word) ∗ regsOwn rb) ∗
       (concMode ∗ FnSpecAt onExit target spec ∗ StackBelow rb.sp cap ∗
        spec.pre (spec.sig.readArgs { rb with x30 := pc + 4#64 }) ∗ R)) := by
    sep_perm
  refine hre.trans (wpOneStep_bind_some_mtWp hbl ?_)
  have hcont' :
      emp ⊢ ((∃ₛ rb', ⌜CalleeSavedPreservedFor spec.sig.flavor { rb with x30 := pc + 4#64 } rb'⌝ ∗
        regsOwn rb' ∗ StackBelow ({ rb with x30 := pc + 4#64 }).sp cap ∗
        spec.post (spec.sig.readArgs { rb with x30 := pc + 4#64 }) (spec.sig.readRets rb') ∗
        (concMode ∗ R)) -∗ MtWp onExit Mask.top ({ rb with x30 := pc + 4#64 }).x30) := by
    refine sepImp_intro ?_
    rw [emp_sepConj]
    refine (sepExists_elim fun rb' => ?_).trans hcont
    refine Entails.trans ?_ (sepConj_mono_right concMode (sepExists_intro _ rb'))
    sep_perm
  have hcall :
      (regsOwn { rb with x30 := pc + 4#64 } ∗
       concMode ∗ FnSpecAt onExit target spec ∗ StackBelow rb.sp cap ∗
       spec.pre (spec.sig.readArgs { rb with x30 := pc + 4#64 }) ∗ R) ⊢
      (concMode ∗ FnSpecAt onExit target spec ∗
       regsOwn { rb with x30 := pc + 4#64 } ∗ StackBelow ({ rb with x30 := pc + 4#64 }).sp cap ∗
       spec.pre (spec.sig.readArgs { rb with x30 := pc + 4#64 }) ∗ (concMode ∗ R) ∗
       ((∃ₛ rb', ⌜CalleeSavedPreservedFor spec.sig.flavor { rb with x30 := pc + 4#64 } rb'⌝ ∗
          regsOwn rb' ∗ StackBelow ({ rb with x30 := pc + 4#64 }).sp cap ∗
          spec.post (spec.sig.readArgs { rb with x30 := pc + 4#64 }) (spec.sig.readRets rb') ∗
          (concMode ∗ R)) -∗ MtWp onExit Mask.top ({ rb with x30 := pc + 4#64 }).x30)) := by
    have hdup : concMode ⊢ (concMode ∗ concMode) := by rw [← pers_dup concMode]; exact Entails.refl _
    have hemp : ∀ P : SepProp, P ⊢ (P ∗ emp) := fun P => by rw [sepConj_emp]; exact Entails.refl P
    refine (sepConj_mono_right _ (sepConj_mono_left _ hdup)).trans ?_
    refine (hemp _).trans ?_
    refine (sepConj_mono_right _ hcont').trans ?_
    sep_perm
  exact hcall.trans (fnSpecAt_to_mtWp { rb with x30 := pc + 4#64 } cap (concMode ∗ R) hsp hcap)

/-- Step an AArch64 `BL target` instruction inside a concurrent `MtWp onExit Mask.top pc` thread,
    calling any `AbiCallOk onExit target ctx spec flavor` leaf function and resuming at `pc + 4#64`. -/
theorem mtWp_bl_abiCallOk {onExit : ProcessOutcome → Prop} {pc target : BitVec 64}
    {word : BitVec 32} {offset : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec} {flavor : AbiFlavor}
    (hok : AbiCallOk onExit target ctx spec flavor)
    (rb : MachineRegs) (cap : Nat) (R : SepProp)
    (hpc : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.bl offset))
    (htarget : pc + offset = target)
    (hsp : rb.sp.toNat % 16 = 0)
    (hcap : spec.stackNeed ≤ cap)
    (hcont : (concMode ∗
      (∃ₛ rb', ⌜CalleeSavedPreservedFor flavor { rb with x30 := pc + 4#64 } rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp cap ∗
        spec.post { rb with x30 := pc + 4#64 } rb' ∗ R)) ⊢
      MtWp onExit Mask.top (pc + 4#64)) :
    (concMode ∗ codeAt pc (leBytes32 word) ∗ ctx ∗
     regsOwn rb ∗ StackBelow rb.sp cap ∗
     spec.pre { rb with x30 := pc + 4#64 } ∗ R) ⊢
      MtWp onExit Mask.top pc := by
  have hbl :
      (codeAt pc (leBytes32 word) ∗ regsOwn rb) ⊢
        WpOneStep onExit Mask.top pc (fun opc =>
          ⌜opc = some target⌝ ∗ regsOwn { rb with x30 := pc + 4#64 }) :=
    wpOneStep_bl hpc hdec htarget
  have hre :
      (concMode ∗ codeAt pc (leBytes32 word) ∗ ctx ∗
       regsOwn rb ∗ StackBelow rb.sp cap ∗
       spec.pre { rb with x30 := pc + 4#64 } ∗ R) ⊢
      ((codeAt pc (leBytes32 word) ∗ regsOwn rb) ∗
       (concMode ∗ ctx ∗ StackBelow rb.sp cap ∗
        spec.pre { rb with x30 := pc + 4#64 } ∗ R)) := by
    sep_perm
  refine hre.trans (wpOneStep_bind_some_mtWp hbl ?_)
  have hcont' :
      emp ⊢ ((∃ₛ rb', ⌜CalleeSavedPreservedFor flavor { rb with x30 := pc + 4#64 } rb'⌝ ∗
        regsOwn rb' ∗ StackBelow ({ rb with x30 := pc + 4#64 }).sp cap ∗
        spec.post { rb with x30 := pc + 4#64 } rb' ∗ (concMode ∗ R)) -∗
        MtWp onExit Mask.top ({ rb with x30 := pc + 4#64 }).x30) := by
    refine sepImp_intro ?_
    rw [emp_sepConj]
    refine (sepExists_elim fun rb' => ?_).trans hcont
    refine Entails.trans ?_ (sepConj_mono_right concMode (sepExists_intro _ rb'))
    sep_perm
  have hcall :
      (regsOwn { rb with x30 := pc + 4#64 } ∗
       concMode ∗ ctx ∗ StackBelow rb.sp cap ∗
       spec.pre { rb with x30 := pc + 4#64 } ∗ R) ⊢
      (concMode ∗ ctx ∗ regsOwn { rb with x30 := pc + 4#64 } ∗
       StackBelow ({ rb with x30 := pc + 4#64 }).sp cap ∗
       spec.pre { rb with x30 := pc + 4#64 } ∗ (concMode ∗ R) ∗
       ((∃ₛ rb', ⌜CalleeSavedPreservedFor flavor { rb with x30 := pc + 4#64 } rb'⌝ ∗
          regsOwn rb' ∗ StackBelow ({ rb with x30 := pc + 4#64 }).sp cap ∗
          spec.post { rb with x30 := pc + 4#64 } rb' ∗ (concMode ∗ R)) -∗
         MtWp onExit Mask.top ({ rb with x30 := pc + 4#64 }).x30)) := by
    have hdup : concMode ⊢ (concMode ∗ concMode) := by rw [← pers_dup concMode]; exact Entails.refl _
    have hemp : ∀ P : SepProp, P ⊢ (P ∗ emp) := fun P => by rw [sepConj_emp]; exact Entails.refl P
    refine (sepConj_mono_right _ (sepConj_mono_left _ hdup)).trans ?_
    refine (hemp _).trans ?_
    refine (sepConj_mono_right _ hcont').trans ?_
    sep_perm
  exact hcall.trans (abiCallOk_to_mtWp hok { rb with x30 := pc + 4#64 } cap (concMode ∗ R) hsp hcap)

/-! ## 2. Verified 3-State Blocking Futex Mutex (`CASAL` + `SWPAL` + `FUTEX_WAIT`/`FUTEX_WAKE`) -/

/-- Shared Iris invariant for a 3-state futex-backed mutex at `lockAddr` protecting `R`:
    - `0#32` (`unlocked`): lock word is `0` and the invariant holds `R`.
    - `1#32` (`locked`, uncontended) or `2#32` (`locked`, sleeping waiters) or any non-zero value:
      the invariant holds `emp` while the current lock holder owns `R`. -/
@[expose] def futexMutexInv (lockAddr : BitVec 64) (R : SepProp) : SepProp :=
  ∃ₛ v : BitVec 32, ptsTo lockAddr .full (leBytes32 v) ∗ (if v == 0#32 then R else emp)

instance objective_futexMutexInv (lockAddr : BitVec 64) (R : SepProp) [Objective R] :
    Objective (futexMutexInv lockAddr R) := by
  unfold futexMutexInv
  refine @objective_sepExists (BitVec 32) _ fun v => ?_
  cases hv : (v == 0#32) <;> simp only [↓reduceIte, Bool.false_eq_true] <;> infer_instance

instance sepTimeless_futexMutexInv (lockAddr : BitVec 64) (R : SepProp) [SepTimeless R] :
    SepTimeless (futexMutexInv lockAddr R) := by
  unfold futexMutexInv
  refine @sepTimeless_sepExists (BitVec 32) _ fun v => ?_
  cases hv : (v == 0#32) <;> simp only [↓reduceIte, Bool.false_eq_true] <;> infer_instance

/-- Allocate a fresh 3-state futex mutex invariant in namespace `N` from an initially unlocked
    32-bit word (`0`) and protected resource `R`. -/
theorem futexMutex_alloc (N : Namespace) (E : Mask) (lockAddr : BitVec 64) (R : SepProp)
    [Objective R] :
    (ptsTo lockAddr .full (leBytes32 0#32) ∗ R) ⊢ |={E,E}=> inv N.mask (futexMutexInv lockAddr R) := by
  have h0 : (ptsTo lockAddr .full (leBytes32 0#32) ∗ R) ⊢ futexMutexInv lockAddr R := by
    unfold futexMutexInv
    exact sepExists_intro (fun v : BitVec 32 => ptsTo lockAddr .full (leBytes32 v) ∗ if v == 0#32 then R else emp) 0#32
  exact h0.trans (inv_alloc_now N E (futexMutexInv lockAddr R))

-- Machine encodings for the 3-state blocking futex mutex (`acquire`: 14 insns / 56 B; `release`: 8 insns / 32 B)
@[expose] def fmAddX4X0Word     : BitVec 32 := 0x91000004#32 -- ADD X4, X0, #0
@[expose] def fmMovzW1ZeroWord  : BitVec 32 := 0x52800001#32 -- MOVZ W1, #0
@[expose] def fmMovzW2OneWord   : BitVec 32 := 0x52800022#32 -- MOVZ W2, #1
@[expose] def fmCasalW1W2X4Word : BitVec 32 := 0x88e1fc82#32 -- CASAL W1, W2, [X4]
@[expose] def fmCbzW1P40Word    : BitVec 32 := 0x34000141#32 -- CBZ W1, #+40
@[expose] def fmMovzW2TwoWord   : BitVec 32 := 0x52800042#32 -- MOVZ W2, #2
@[expose] def fmSwpalW2W1X4Word : BitVec 32 := 0xb8e28081#32 -- SWPAL W2, W1, [X4]
@[expose] def fmCbzW1P28Word    : BitVec 32 := 0x340000e1#32 -- CBZ W1, #+28
@[expose] def fmAddX0X4Word     : BitVec 32 := 0x91000080#32 -- ADD X0, X4, #0
@[expose] def fmMovzX8FutexWord : BitVec 32 := 0xd2800c48#32 -- MOVZ X8, #98 (SYS_futex)
@[expose] def fmMovzW1WaitWord  : BitVec 32 := 0x52801001#32 -- MOVZ W1, #128 (FUTEX_WAIT_PRIVATE)
@[expose] def fmMovzX3ZeroWord  : BitVec 32 := 0xd2800003#32 -- MOVZ X3, #0 (timeout = NULL)
@[expose] def fmSvc0Word        : BitVec 32 := 0xd4000001#32 -- SVC #0
@[expose] def fmBM32Word        : BitVec 32 := 0x17fffff8#32 -- B #-32
@[expose] def fmMovzW2ZeroWord  : BitVec 32 := 0x52800002#32 -- MOVZ W2, #0
@[expose] def fmSwpalW2W1X0Word : BitVec 32 := 0xb8e28001#32 -- SWPAL W2, W1, [X0]
@[expose] def fmSubW1OneWord    : BitVec 32 := 0x51000421#32 -- SUB W1, W1, #1
@[expose] def fmCbzW1P20Word    : BitVec 32 := 0x340000a1#32 -- CBZ W1, #+20
@[expose] def fmMovzW1WakeWord  : BitVec 32 := 0x52801021#32 -- MOVZ W1, #129 (FUTEX_WAKE_PRIVATE)

/-- Persistent code footprint of the 14-instruction 3-state blocking futex-mutex acquire routine
    (`pc .. pc + 52`, exiting at `pc + 56`). -/
@[expose] def futexMutexAcquireCode (pc : BitVec 64) : SepProp :=
  codeAt pc            (leBytes32 fmAddX4X0Word) ∗
  codeAt (pc + 4#64)   (leBytes32 fmMovzW1ZeroWord) ∗
  codeAt (pc + 8#64)   (leBytes32 fmMovzW2OneWord) ∗
  codeAt (pc + 12#64)  (leBytes32 fmCasalW1W2X4Word) ∗
  codeAt (pc + 16#64)  (leBytes32 fmCbzW1P40Word) ∗
  codeAt (pc + 20#64)  (leBytes32 fmMovzW2TwoWord) ∗
  codeAt (pc + 24#64)  (leBytes32 fmSwpalW2W1X4Word) ∗
  codeAt (pc + 28#64)  (leBytes32 fmCbzW1P28Word) ∗
  codeAt (pc + 32#64)  (leBytes32 fmAddX0X4Word) ∗
  codeAt (pc + 36#64)  (leBytes32 fmMovzX8FutexWord) ∗
  codeAt (pc + 40#64)  (leBytes32 fmMovzW1WaitWord) ∗
  codeAt (pc + 44#64)  (leBytes32 fmMovzX3ZeroWord) ∗
  codeAt (pc + 48#64)  (leBytes32 fmSvc0Word) ∗
  codeAt (pc + 52#64)  (leBytes32 fmBM32Word)

instance instSepPersistentFutexMutexAcquireCode (pc : BitVec 64) :
    SepPersistent (futexMutexAcquireCode pc) := by
  unfold futexMutexAcquireCode; infer_instance

/-- Persistent code footprint of the 8-instruction 3-state blocking futex-mutex release routine
    (`pc .. pc + 28`, exiting at `pc + 32`). -/
@[expose] def futexMutexReleaseCode (pc : BitVec 64) : SepProp :=
  codeAt pc            (leBytes32 fmMovzW2ZeroWord) ∗
  codeAt (pc + 4#64)   (leBytes32 fmSwpalW2W1X0Word) ∗
  codeAt (pc + 8#64)   (leBytes32 fmSubW1OneWord) ∗
  codeAt (pc + 12#64)  (leBytes32 fmCbzW1P20Word) ∗
  codeAt (pc + 16#64)  (leBytes32 fmMovzX8FutexWord) ∗
  codeAt (pc + 20#64)  (leBytes32 fmMovzW1WakeWord) ∗
  codeAt (pc + 24#64)  (leBytes32 fmMovzW2OneWord) ∗
  codeAt (pc + 28#64)  (leBytes32 fmSvc0Word)

instance instSepPersistentFutexMutexReleaseCode (pc : BitVec 64) :
    SepPersistent (futexMutexReleaseCode pc) := by
  unfold futexMutexReleaseCode; infer_instance

private theorem decode_fmAddX4X0 :
    Arm64.decode fmAddX4X0Word = some (.addSubImm .W64 .ADD .x4 .x0 0#12 false) := by decide
private theorem decode_fmMovzW1Zero :
    Arm64.decode fmMovzW1ZeroWord = some (.moveWide .W32 .MOVZ .x1 0#16 0) := by decide
private theorem decode_fmMovzW2One :
    Arm64.decode fmMovzW2OneWord = some (.moveWide .W32 .MOVZ .x2 1#16 0) := by decide
private theorem decode_fmCasalW1W2X4 :
    Arm64.decode fmCasalW1W2X4Word = some (.cas .W32 true true .x1 .x4 .x2) := by decide
private theorem decode_fmCbzW1P40 :
    Arm64.decode fmCbzW1P40Word = some (.cbz .W32 false .x1 40#64) := by decide
private theorem decode_fmMovzW2Two :
    Arm64.decode fmMovzW2TwoWord = some (.moveWide .W32 .MOVZ .x2 2#16 0) := by decide
private theorem decode_fmSwpalW2W1X4 :
    Arm64.decode fmSwpalW2W1X4Word = some (.atomicRmw .SWP .W32 true true .x2 .x4 .x1) := by decide
private theorem decode_fmCbzW1P28 :
    Arm64.decode fmCbzW1P28Word = some (.cbz .W32 false .x1 28#64) := by decide
private theorem decode_fmAddX0X4 :
    Arm64.decode fmAddX0X4Word = some (.addSubImm .W64 .ADD .x0 .x4 0#12 false) := by decide
private theorem decode_fmMovzX8Futex :
    Arm64.decode fmMovzX8FutexWord = some (.moveWide .W64 .MOVZ .x8 98#16 0) := by decide
private theorem decode_fmMovzW1Wait :
    Arm64.decode fmMovzW1WaitWord = some (.moveWide .W32 .MOVZ .x1 128#16 0) := by decide
private theorem decode_fmMovzX3Zero :
    Arm64.decode fmMovzX3ZeroWord = some (.moveWide .W64 .MOVZ .x3 0#16 0) := by decide
private theorem decode_fmBM32 :
    Arm64.decode fmBM32Word = some (.b (-32#64)) := by decide
private theorem decode_fmMovzW2Zero :
    Arm64.decode fmMovzW2ZeroWord = some (.moveWide .W32 .MOVZ .x2 0#16 0) := by decide
private theorem decode_fmSwpalW2W1X0 :
    Arm64.decode fmSwpalW2W1X0Word = some (.atomicRmw .SWP .W32 true true .x2 .x0 .x1) := by decide
private theorem decode_fmSubW1One :
    Arm64.decode fmSubW1OneWord = some (.addSubImm .W32 .SUB .x1 .x1 1#12 false) := by decide
private theorem decode_fmCbzW1P20 :
    Arm64.decode fmCbzW1P20Word = some (.cbz .W32 false .x1 20#64) := by decide
private theorem decode_fmMovzW1Wake :
    Arm64.decode fmMovzW1WakeWord = some (.moveWide .W32 .MOVZ .x1 129#16 0) := by decide

private theorem fm_read32_leBytes32 (m : Memory) (addr : BitVec 64) (v : BitVec 32)
    (hlen : (leBytes32 v).length = MemWidth.W32.bytes)
    (hb : ∀ (i : Nat) (hi : i < MemWidth.W32.bytes),
      m.read8 (addr + BitVec.ofNat 64 i) = (leBytes32 v)[i]'(hlen.symm ▸ hi)) :
    m.readSized .W32 false addr = v.zeroExtend 64 := by
  have h0 : m.read8 (addr + 0#64) = v.extractLsb' 0 8 := by simpa [leBytes32] using hb 0 (by decide)
  have h1 : m.read8 (addr + 1#64) = v.extractLsb' 8 8 := by simpa [leBytes32] using hb 1 (by decide)
  have h2 : m.read8 (addr + 2#64) = v.extractLsb' 16 8 := by simpa [leBytes32] using hb 2 (by decide)
  have h3 : m.read8 (addr + 3#64) = v.extractLsb' 24 8 := by simpa [leBytes32] using hb 3 (by decide)
  have hr : m.read32 addr = v := by
    simp only [Mem.read32, h0, h1, h2, h3]
    ext i hi
    simp only [BitVec.getElem_append, BitVec.getElem_extractLsb']
    by_cases h8 : i < 8
    · simp [h8, BitVec.getLsbD_eq_getElem, show i < 32 by omega]
    · by_cases h16 : i < 16
      · simp only [h8, ↓reduceDIte, show i - 8 < 8 by omega, BitVec.getLsbD_eq_getElem, show 8 + (i - 8) < 32 by omega]
        congr 1; omega
      · by_cases h24 : i < 24
        · simp only [h8, ↓reduceDIte, show ¬(i - 8 < 8) by omega, show i - 8 - 8 < 8 by omega,
            BitVec.getLsbD_eq_getElem, show 16 + (i - 8 - 8) < 32 by omega]
          congr 1; omega
        · simp only [h8, ↓reduceDIte, show ¬(i - 8 < 8) by omega, show ¬(i - 8 - 8 < 8) by omega,
            BitVec.getLsbD_eq_getElem, show 24 + (i - 8 - 8 - 8) < 32 by omega]
          congr 1; omega
  simp [Mem.readSized, hr]

private theorem fm_write32_leBytes32 (m : Memory) (addr : BitVec 64) (v : BitVec 32) :
    m.write32 addr v = m.writeBytes addr (leBytes32 v) := by
  have h := mem_writeSized_eq_writeBytes m addr .W32 (v.zeroExtend 64)
  have htr : (v.zeroExtend 64).truncate 32 = v := by bv_omega
  simpa [Mem.writeSized, encodeMemSizedPure, leBytes32, htr] using h

/-- Verified 3-state blocking futex-mutex acquire (`futexMutexAcquireCode pc`):
    - Fast path: `CASAL W1, W2, [X4]` (`0 -> 1`) acquires the lock and transfers `R` with 0 syscalls.
    - Slow path: Löb-inductive loop setting state to `2` via `SWPAL W2, W1, [X4]` (acquiring `R`
      immediately if `SWPAL` observes `0`) and otherwise blocking via
      `SYS_futex(FUTEX_WAIT_PRIVATE, lockAddr, 2, NULL)` under `inv N (futexMutexInv lockAddr R)`,
      handling both `-EAGAIN` and woken `0` (including spurious wakes) by re-looping.
    - Returns at `pc + 56#64` owning `R` with only scratch registers `x0..x4, x8` modified (all
      callee-saved registers and `x5..x7, x9..x30, sp, pstate, fpsr, simd` preserved verbatim). -/
theorem futexMutex_acquire {onExit : ProcessOutcome → Prop} {N E : Mask}
    {pc lockAddr : BitVec 64} {R F : SepProp} [Objective R] [SepTimeless R]
    {rb : MachineRegs}
    (hsub : Mask.sub N E)
    (hpc : pc.toNat % 4 = 0)
    (hlock_align : lockAddr.toNat % 4 = 0)
    (hlock_va : lockAddr.toNat + 4 ≤ USER_VA_LIMIT)
    (hx0 : rb.x0 = lockAddr)
    (hcont : ∀ x0' x1' x2' x3' x8' : BitVec 64,
      (cpuLse ∗ inv N (futexMutexInv lockAddr R) ∗ futexMutexAcquireCode pc ∗
       regsOwn { rb with x0 := x0', x1 := x1', x2 := x2', x3 := x3', x4 := lockAddr, x8 := x8' } ∗
       R ∗ F) ⊢ MtWp onExit E (pc + 56#64)) :
    (cpuLse ∗ inv N (futexMutexInv lockAddr R) ∗ futexMutexAcquireCode pc ∗ regsOwn rb ∗ F) ⊢
      MtWp onExit E pc := by
  let ctx : SepProp := (inv N (futexMutexInv lockAddr R) ∗ futexMutexAcquireCode pc) ∗ cpuLse
  haveI : SepPersistent ctx := by unfold ctx; infer_instance
  have hdup_ctx : ctx ⊢ (ctx ∗ ctx) := by rw [← pers_dup ctx]; exact Entails.refl _
  have h_lse : ctx ⊢ cpuLse := sepConj_elim_right _ _
  have h_inv : ctx ⊢ inv N (futexMutexInv lockAddr R) := (sepConj_elim_left _ _).trans (sepConj_elim_left _ _)
  have h_code : ctx ⊢ futexMutexAcquireCode pc := (sepConj_elim_left _ _).trans (sepConj_elim_right _ _)
  have h_c0  : ctx ⊢ codeAt pc           (leBytes32 fmAddX4X0Word)     := h_code.trans (by unfold futexMutexAcquireCode; sep_cancel)
  have h_c4  : ctx ⊢ codeAt (pc + 4#64)  (leBytes32 fmMovzW1ZeroWord)  := h_code.trans (by unfold futexMutexAcquireCode; sep_cancel)
  have h_c8  : ctx ⊢ codeAt (pc + 8#64)  (leBytes32 fmMovzW2OneWord)   := h_code.trans (by unfold futexMutexAcquireCode; sep_cancel)
  have h_c12 : ctx ⊢ codeAt (pc + 12#64) (leBytes32 fmCasalW1W2X4Word) := h_code.trans (by unfold futexMutexAcquireCode; sep_cancel)
  have h_c16 : ctx ⊢ codeAt (pc + 16#64) (leBytes32 fmCbzW1P40Word)    := h_code.trans (by unfold futexMutexAcquireCode; sep_cancel)
  have h_c20 : ctx ⊢ codeAt (pc + 20#64) (leBytes32 fmMovzW2TwoWord)   := h_code.trans (by unfold futexMutexAcquireCode; sep_cancel)
  have h_c24 : ctx ⊢ codeAt (pc + 24#64) (leBytes32 fmSwpalW2W1X4Word) := h_code.trans (by unfold futexMutexAcquireCode; sep_cancel)
  have h_c28 : ctx ⊢ codeAt (pc + 28#64) (leBytes32 fmCbzW1P28Word)    := h_code.trans (by unfold futexMutexAcquireCode; sep_cancel)
  have h_c32 : ctx ⊢ codeAt (pc + 32#64) (leBytes32 fmAddX0X4Word)     := h_code.trans (by unfold futexMutexAcquireCode; sep_cancel)
  have h_c36 : ctx ⊢ codeAt (pc + 36#64) (leBytes32 fmMovzX8FutexWord) := h_code.trans (by unfold futexMutexAcquireCode; sep_cancel)
  have h_c40 : ctx ⊢ codeAt (pc + 40#64) (leBytes32 fmMovzW1WaitWord)  := h_code.trans (by unfold futexMutexAcquireCode; sep_cancel)
  have h_c44 : ctx ⊢ codeAt (pc + 44#64) (leBytes32 fmMovzX3ZeroWord)  := h_code.trans (by unfold futexMutexAcquireCode; sep_cancel)
  have h_c48 : ctx ⊢ codeAt (pc + 48#64) (leBytes32 fmSvc0Word)        := h_code.trans (by unfold futexMutexAcquireCode; sep_cancel)
  have h_c52 : ctx ⊢ codeAt (pc + 52#64) (leBytes32 fmBM32Word)        := h_code.trans (by unfold futexMutexAcquireCode; sep_cancel)
  have hal : ∀ k : Nat, (pc + BitVec.ofNat 64 (4 * k)).toNat % 4 = 0 := fun k => by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hlock_isAligned : MemWidth.isAligned .W32 lockAddr = true :=
    isAligned_w32_of_mod4 hlock_align
  -- 1. Slow-path loop at `pc + 20#64` by Löb induction over arbitrary `(x0, x1, x2, x3, x8)`.
  let loopState (x0v x1v x2v x3v x8v : BitVec 64) : SepProp :=
    regsOwn { rb with x0 := x0v, x1 := x1v, x2 := x2v, x3 := x3v, x4 := lockAddr, x8 := x8v } ∗ F
  let loopP : SepProp := ctx ∗ ∃ₛ x0v x1v x2v x3v x8v : BitVec 64, loopState x0v x1v x2v x3v x8v
  have hLoop : ∀ (x0v x1v x2v x3v x8v : BitVec 64),
      (ctx ∗ loopState x0v x1v x2v x3v x8v) ⊢ MtWp onExit E (pc + 20#64) := by
    have hL : loopP ⊢ MtWp onExit E (pc + 20#64) :=
      MtWp.loeb_at (onExit := onExit) (E := E) (pc := pc + 20#64) (P := loopP) (sepImp_intro ?_)
    · intro x0v x1v x2v x3v x8v
      refine (sepConj_mono_right ctx ?_).trans hL
      refine Entails.trans ?_ (sepExists_intro _ x0v)
      refine Entails.trans ?_ (sepExists_intro _ x1v)
      refine Entails.trans ?_ (sepExists_intro _ x2v)
      refine Entails.trans ?_ (sepExists_intro _ x3v)
      exact sepExists_intro _ x8v
    · let ihP : SepProp := loopP -∗ MtWp onExit E (pc + 20#64)
      have hreL : ((▷ ihP) ∗ loopP) ⊢
          ((▷ ihP) ∗ ctx ∗ ∃ₛ x0v x1v x2v x3v x8v : BitVec 64, loopState x0v x1v x2v x3v x8v) := by
        dsimp only [loopP]; sep_perm
      refine hreL.trans ?_
      rw [sepExists_sepConj_right, sepExists_sepConj_right]; refine sepExists_elim fun x0v => ?_
      rw [sepExists_sepConj_right, sepExists_sepConj_right]; refine sepExists_elim fun x1v => ?_
      rw [sepExists_sepConj_right, sepExists_sepConj_right]; refine sepExists_elim fun x2v => ?_
      rw [sepExists_sepConj_right, sepExists_sepConj_right]; refine sepExists_elim fun x3v => ?_
      rw [sepExists_sepConj_right, sepExists_sepConj_right]; refine sepExists_elim fun x8v => ?_
      let rb20 : MachineRegs := { rb with x0 := x0v, x1 := x1v, x2 := x2v, x3 := x3v, x4 := lockAddr, x8 := x8v }
      let rb24 : MachineRegs := { rb20 with x2 := 2#64 }
      -- Step +20: `MOVZ W2, #2` (strips `▷` off `ihP`).
      have h20 : (codeAt (pc + 20#64) (leBytes32 fmMovzW2TwoWord) ∗ regsOwn rb20) ⊢
          WpOneStep onExit E (pc + 20#64) (fun opc => ⌜opc = some (pc + 24#64)⌝ ∗ regsOwn rb24) :=
        wpOneStep_movz (hal 5) decode_fmMovzW2Two (by bv_omega) (by rfl)
      have hpre20 : ((▷ ihP) ∗ ctx ∗ loopState x0v x1v x2v x3v x8v) ⊢
          ((codeAt (pc + 20#64) (leBytes32 fmMovzW2TwoWord) ∗ regsOwn rb20) ∗ (▷ ihP) ∗ (ctx ∗ F)) := by
        refine (sepConj_mono_right _ (sepConj_mono_left _ (hdup_ctx.trans (sepConj_mono_left ctx h_c20)))).trans ?_
        dsimp only [loopState, rb20]; sep_perm
      refine hpre20.trans (wpOneStep_later_bind_some_mtWp h20 ?_)
      -- Step +24: `SWPAL W2, W1, [X4]` opening `inv N (futexMutexInv lockAddr R)`.
      have h24_step :
          (inv N (futexMutexInv lockAddr R) ∗ codeAt (pc + 24#64) (leBytes32 fmSwpalW2W1X4Word) ∗ cpuLse ∗ regsOwn rb24) ⊢
            WpOneStep onExit E (pc + 24#64) (fun opc =>
              ⌜opc = some (pc + 28#64)⌝ ∗
              ∃ₛ oldV : BitVec 32,
                regsOwn { rb24 with x1 := oldV.zeroExtend 64 } ∗
                (if oldV == 0#32 then R else emp)) := by
        refine (sepConj_mono_right _ (sepImp_intro ?_)).trans (WpOneStep.inv_open_timeless hsub)
        have hopen :
            ((codeAt (pc + 24#64) (leBytes32 fmSwpalW2W1X4Word) ∗ cpuLse ∗ regsOwn rb24) ∗ futexMutexInv lockAddr R) ⊢
              ∃ₛ oldV : BitVec 32,
                (codeAt (pc + 24#64) (leBytes32 fmSwpalW2W1X4Word) ∗ cpuLse ∗ regsOwn rb24 ∗
                 ptsTo lockAddr .full (leBytes32 oldV)) ∗
                (if oldV == 0#32 then R else emp) := by
          unfold futexMutexInv
          rw [sepExists_sepConj_right]
          refine sepExists_mono fun oldV => ?_
          sep_perm
        refine hopen.trans (sepExists_elim fun oldV => ?_)
        have hswp :
            (codeAt (pc + 24#64) (leBytes32 fmSwpalW2W1X4Word) ∗ cpuLse ∗ regsOwn rb24 ∗
             ptsTo lockAddr .full (leBytes32 oldV)) ⊢
              WpOneStep onExit (Mask.diff E N) (pc + 24#64) (fun opc =>
                ⌜opc = some (pc + 28#64)⌝ ∗
                regsOwn { rb24 with x1 := oldV.zeroExtend 64 } ∗
                ptsTo lockAddr .full (leBytes32 2#32)) := by
          have h1 := WpOneStep.step_swp_ptsTo (onExit := onExit) (E := Mask.diff E N)
            (pc := pc + 24#64) (ea := lockAddr) (word := fmSwpalW2W1X4Word)
            (sz := .W32) (acq := true) (rel := true) (rs := .x2) (rn := .x4) (rt := .x1)
            (rb := rb24) (oldBs := leBytes32 oldV) (newBs := leBytes32 2#32)
            (oldVal := oldV.zeroExtend 64)
            (hal 6) decode_fmSwpalW2W1X4 (by rfl) (by rfl)
            hlock_isAligned (by rfl) (by rfl)
            (fun m _ hb => fm_read32_leBytes32 m lockAddr oldV (by rfl) hb)
            (fun m => by
              change m.write32 lockAddr ((evalAtomicOp .SWP .W32 (oldV.zeroExtend 64) ((2#32 : BitVec 32).zeroExtend 64)).truncate 32) =
                m.writeBytes lockAddr (leBytes32 2#32)
              rw [evalAtomicOp_swp_w32]
              exact fm_write32_leBytes32 m lockAddr 2#32)
          have hpc28 : pc + 24#64 + 4#64 = pc + 28#64 := by bv_omega
          have hrb_swp : rb24.writeReg .W32 .x1 (oldV.zeroExtend 64) = { rb24 with x1 := oldV.zeroExtend 64 } :=
            writeReg_w32_x1_zext rb24 oldV
          simpa only [hpc28, hrb_swp] using h1
        refine ((sepConj_mono_left _ hswp).trans (WpOneStep.frame_r _)).trans (WpOneStep.mono fun opc => ?_)
        have hclose : ptsTo lockAddr .full (leBytes32 2#32) ⊢ futexMutexInv lockAddr R := by
          unfold futexMutexInv
          refine Entails.trans ?_
            (sepExists_intro (fun v : BitVec 32 => ptsTo lockAddr .full (leBytes32 v) ∗ if v == 0#32 then R else emp) 2#32)
          simp only [show (2#32 == 0#32) = false by decide, Bool.false_eq_true, ↓reduceIte, sepConj_emp]
          exact Entails.refl _
        refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepExists_intro _ oldV)))
        refine Entails.trans ?_ (sepConj_mono_left _ hclose)
        sep_perm
      have hpre24 : (regsOwn rb24 ∗ ihP ∗ ctx ∗ F) ⊢
          ((inv N (futexMutexInv lockAddr R) ∗ codeAt (pc + 24#64) (leBytes32 fmSwpalW2W1X4Word) ∗ cpuLse ∗ regsOwn rb24) ∗
           (ihP ∗ ctx ∗ F)) := by
        refine (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ (hdup_ctx.trans
          (sepConj_mono_left _ (hdup_ctx.trans (sepConj_mono h_inv (hdup_ctx.trans (sepConj_mono h_c24 h_lse))))))))).trans ?_
        sep_perm
      refine hpre24.trans (wpOneStep_bind_some_mtWp h24_step ?_)
      rw [sepExists_sepConj_left]
      refine sepExists_elim fun oldV => ?_
      let rb28 : MachineRegs := { rb24 with x1 := oldV.zeroExtend 64 }
      -- Step +28: `CBZ W1, #+28` (branch to `pc + 56#64` if `oldV == 0#32`, else `pc + 32#64`).
      cases hzero : (oldV == 0#32) with
      | true =>
        have hv0 : oldV = 0#32 := beq_iff_eq.mp hzero
        simp only [↓reduceIte]
        have h28_done : (codeAt (pc + 28#64) (leBytes32 fmCbzW1P28Word) ∗ regsOwn rb28) ⊢
            WpOneStep onExit E (pc + 28#64) (fun opc => ⌜opc = some (pc + 56#64)⌝ ∗ regsOwn rb28) :=
          wpOneStep_cbz_w32 (hal 7) decode_fmCbzW1P28 (by
            have hcond : (rb28.readReg .W32 .x1 == 0#64) = true := by
              change (((oldV.zeroExtend 64).truncate 32).zeroExtend 64 == 0#64) = true
              rw [hv0]; decide
            rw [hcond]; simp only [↓reduceIte]; bv_omega)
        have hpre28 : ((regsOwn rb28 ∗ R) ∗ ihP ∗ ctx ∗ F) ⊢
            ((codeAt (pc + 28#64) (leBytes32 fmCbzW1P28Word) ∗ regsOwn rb28) ∗ (ctx ∗ R ∗ F)) := by
          refine (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ (hdup_ctx.trans (sepConj_mono_left _ h_c28))))).trans ?_
          refine (sepConj_mono_right _ (sepConj_elim_right ihP _)).trans ?_
          sep_perm
        refine hpre28.trans (wpOneStep_bind_some_mtWp h28_done ?_)
        have hfin : (regsOwn rb28 ∗ ctx ∗ R ∗ F) ⊢
            (cpuLse ∗ inv N (futexMutexInv lockAddr R) ∗ futexMutexAcquireCode pc ∗
             regsOwn { rb with x0 := x0v, x1 := oldV.zeroExtend 64, x2 := 2#64, x3 := x3v, x4 := lockAddr, x8 := x8v } ∗
             R ∗ F) := by
          dsimp only [ctx, rb28, rb24, rb20]; sep_perm
        exact hfin.trans (hcont x0v (oldV.zeroExtend 64) 2#64 x3v x8v)
      | false =>
        have hvne : oldV ≠ 0#32 := fun h => by rw [h] at hzero; cases hzero
        simp only [Bool.false_eq_true, ↓reduceIte, sepConj_emp]
        have h28_cont : (codeAt (pc + 28#64) (leBytes32 fmCbzW1P28Word) ∗ regsOwn rb28) ⊢
            WpOneStep onExit E (pc + 28#64) (fun opc => ⌜opc = some (pc + 32#64)⌝ ∗ regsOwn rb28) :=
          wpOneStep_cbz_w32 (hal 7) decode_fmCbzW1P28 (by
            have hcond : (rb28.readReg .W32 .x1 == 0#64) = false := by
              change (((oldV.zeroExtend 64).truncate 32).zeroExtend 64 == 0#64) = false
              exact beq_false_of_ne (fun h0 => hvne (by bv_omega))
            rw [hcond]; simp only [Bool.false_eq_true, ↓reduceIte]; bv_omega)
        have hpre28 : (regsOwn rb28 ∗ ihP ∗ ctx ∗ F) ⊢
            ((codeAt (pc + 28#64) (leBytes32 fmCbzW1P28Word) ∗ regsOwn rb28) ∗ (ihP ∗ ctx ∗ F)) := by
          refine (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ (hdup_ctx.trans (sepConj_mono_left _ h_c28))))).trans ?_
          sep_perm
        refine hpre28.trans (wpOneStep_bind_some_mtWp h28_cont ?_)
        -- Step +32: `ADD X0, X4, #0` -> `x0 := lockAddr`
        let rb36 : MachineRegs := { rb28 with x0 := lockAddr }
        have h32 : (codeAt (pc + 32#64) (leBytes32 fmAddX0X4Word) ∗ regsOwn rb28) ⊢
            WpOneStep onExit E (pc + 32#64) (fun opc => ⌜opc = some (pc + 36#64)⌝ ∗ regsOwn rb36) :=
          wpOneStep_add_x64_zero (hal 8) decode_fmAddX0X4 (by bv_omega) (by rfl)
        have hpre32 : (regsOwn rb28 ∗ ihP ∗ ctx ∗ F) ⊢
            ((codeAt (pc + 32#64) (leBytes32 fmAddX0X4Word) ∗ regsOwn rb28) ∗ (ihP ∗ ctx ∗ F)) := by
          refine (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ (hdup_ctx.trans (sepConj_mono_left _ h_c32))))).trans ?_
          sep_perm
        refine hpre32.trans (wpOneStep_bind_some_mtWp h32 ?_)
        -- Step +36: `MOVZ X8, #98`
        let rb40 : MachineRegs := { rb36 with x8 := SYS_FUTEX }
        have h36 : (codeAt (pc + 36#64) (leBytes32 fmMovzX8FutexWord) ∗ regsOwn rb36) ⊢
            WpOneStep onExit E (pc + 36#64) (fun opc => ⌜opc = some (pc + 40#64)⌝ ∗ regsOwn rb40) :=
          wpOneStep_movz (hal 9) decode_fmMovzX8Futex (by bv_omega) (by rfl)
        have hpre36 : (regsOwn rb36 ∗ ihP ∗ ctx ∗ F) ⊢
            ((codeAt (pc + 36#64) (leBytes32 fmMovzX8FutexWord) ∗ regsOwn rb36) ∗ (ihP ∗ ctx ∗ F)) := by
          refine (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ (hdup_ctx.trans (sepConj_mono_left _ h_c36))))).trans ?_
          sep_perm
        refine hpre36.trans (wpOneStep_bind_some_mtWp h36 ?_)
        -- Step +40: `MOVZ W1, #128` (`FUTEX_WAIT_PRIVATE`)
        let rb44 : MachineRegs := { rb40 with x1 := 128#64 }
        have h40 : (codeAt (pc + 40#64) (leBytes32 fmMovzW1WaitWord) ∗ regsOwn rb40) ⊢
            WpOneStep onExit E (pc + 40#64) (fun opc => ⌜opc = some (pc + 44#64)⌝ ∗ regsOwn rb44) :=
          wpOneStep_movz (hal 10) decode_fmMovzW1Wait (by bv_omega) (by rfl)
        have hpre40 : (regsOwn rb40 ∗ ihP ∗ ctx ∗ F) ⊢
            ((codeAt (pc + 40#64) (leBytes32 fmMovzW1WaitWord) ∗ regsOwn rb40) ∗ (ihP ∗ ctx ∗ F)) := by
          refine (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ (hdup_ctx.trans (sepConj_mono_left _ h_c40))))).trans ?_
          sep_perm
        refine hpre40.trans (wpOneStep_bind_some_mtWp h40 ?_)
        -- Step +44: `MOVZ X3, #0` (`timeout = NULL`)
        let rb48 : MachineRegs := { rb44 with x3 := 0#64 }
        have h44 : (codeAt (pc + 44#64) (leBytes32 fmMovzX3ZeroWord) ∗ regsOwn rb44) ⊢
            WpOneStep onExit E (pc + 44#64) (fun opc => ⌜opc = some (pc + 48#64)⌝ ∗ regsOwn rb48) :=
          wpOneStep_movz (hal 11) decode_fmMovzX3Zero (by bv_omega) (by rfl)
        have hpre44 : (regsOwn rb44 ∗ ihP ∗ ctx ∗ F) ⊢
            ((codeAt (pc + 44#64) (leBytes32 fmMovzX3ZeroWord) ∗ regsOwn rb44) ∗ (ihP ∗ ctx ∗ F)) := by
          refine (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ (hdup_ctx.trans (sepConj_mono_left _ h_c44))))).trans ?_
          sep_perm
        refine hpre44.trans (wpOneStep_bind_some_mtWp h44 ?_)
        -- Step +48: blocking `SVC #0` (`FUTEX_WAIT_PRIVATE(lockAddr, 2, NULL)`) via `MtWp.step_futex_wait_inv_simple`!
        have hreadInv : futexMutexInv lockAddr R ⊢
            ∃ₛ v : BitVec 32, ptsTo lockAddr .full (leBytes32 v) ∗
              (ptsTo lockAddr .full (leBytes32 v) -∗ futexMutexInv lockAddr R) := by
          unfold futexMutexInv
          refine sepExists_mono fun v => ?_
          refine sepConj_mono_right _ (sepImp_intro ?_)
          refine Entails.trans ?_ (sepExists_intro _ v)
          sep_perm
        have h52_loop : ∀ retX0 : BitVec 64,
            (regsOwn { rb48 with x0 := retX0 } ∗ (ihP ∗ ctx ∗ F)) ⊢ MtWp onExit E (pc + 48#64 + 4#64) := by
          intro retX0
          have hpc52 : pc + 48#64 + 4#64 = pc + 52#64 := by bv_omega
          rw [hpc52]
          have h52 : (codeAt (pc + 52#64) (leBytes32 fmBM32Word) ∗ regsOwn { rb48 with x0 := retX0 }) ⊢
              WpOneStep onExit E (pc + 52#64) (fun opc =>
                ⌜opc = some (pc + 20#64)⌝ ∗ regsOwn { rb48 with x0 := retX0 }) :=
            wpOneStep_b (hal 13) decode_fmBM32 (by bv_omega)
          have hpre52 : (regsOwn { rb48 with x0 := retX0 } ∗ ihP ∗ ctx ∗ F) ⊢
              ((codeAt (pc + 52#64) (leBytes32 fmBM32Word) ∗ regsOwn { rb48 with x0 := retX0 }) ∗ (ihP ∗ ctx ∗ F)) := by
            refine (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ (hdup_ctx.trans (sepConj_mono_left _ h_c52))))).trans ?_
            sep_perm
          refine hpre52.trans (wpOneStep_bind_some_mtWp h52 ?_)
          have happly :
              (regsOwn { rb48 with x0 := retX0 } ∗ ihP ∗ ctx ∗ F) ⊢
                (ihP ∗ loopP) := by
            dsimp only [loopP]
            have hpackL : (regsOwn { rb48 with x0 := retX0 } ∗ F) ⊢
                (∃ₛ x0' x1' x2' x3' x8' : BitVec 64, loopState x0' x1' x2' x3' x8') := by
              refine Entails.trans ?_ (sepExists_intro _ retX0)
              refine Entails.trans ?_ (sepExists_intro _ 128#64)
              refine Entails.trans ?_ (sepExists_intro _ 2#64)
              refine Entails.trans ?_ (sepExists_intro _ 0#64)
              refine Entails.trans ?_ (sepExists_intro _ SYS_FUTEX)
              dsimp only [loopState, rb48, rb44, rb40, rb36, rb28, rb24, rb20]
              exact Entails.refl _
            have hre1 : (regsOwn { rb48 with x0 := retX0 } ∗ ihP ∗ ctx ∗ F) ⊢
                (ihP ∗ ctx ∗ (regsOwn { rb48 with x0 := retX0 } ∗ F)) := by sep_perm
            exact hre1.trans (sepConj_mono_right ihP (sepConj_mono_right ctx hpackL))
          exact happly.trans (sepImp_elim (Entails.refl _))
        have hpre48 : (regsOwn rb48 ∗ ihP ∗ ctx ∗ F) ⊢
            (inv N (futexMutexInv lockAddr R) ∗ codeAt (pc + 48#64) (leBytes32 svc0InstrWord) ∗
             regsOwn rb48 ∗ (ihP ∗ ctx ∗ F)) := by
          refine (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ (hdup_ctx.trans
            (sepConj_mono_left _ (hdup_ctx.trans (sepConj_mono h_inv h_c48))))))).trans ?_
          change _ ⊢ (inv N (futexMutexInv lockAddr R) ∗ codeAt (pc + 48#64) (leBytes32 fmSvc0Word) ∗
             regsOwn rb48 ∗ (ihP ∗ ctx ∗ F))
          sep_perm
        refine hpre48.trans ?_
        exact MtWp.step_futex_wait_inv_simple hsub (hal 12) (by rfl)
          (by dsimp only [rb48, rb44, rb40]; decide) (by rfl)
          hlock_align hlock_va hreadInv (fun _ _ => h52_loop (-Arm64.EAGAIN)) (h52_loop 0#64)
          (hprivOrRw := Or.inr (by intro h; cases h))
  -- 2. Fast path (`pc + 0 .. pc + 16`): `ADD X4, X0, #0; MOVZ W1, #0; MOVZ W2, #1; CASAL W1, W2, [X4]; CBZ W1, #+40`.
  let rb4  : MachineRegs := { rb with x4 := lockAddr }
  let rb8  : MachineRegs := { rb4 with x1 := 0#64 }
  let rb12 : MachineRegs := { rb8 with x2 := 1#64 }
  have h0 : (codeAt pc (leBytes32 fmAddX4X0Word) ∗ regsOwn rb) ⊢
      WpOneStep onExit E pc (fun opc => ⌜opc = some (pc + 4#64)⌝ ∗ regsOwn rb4) :=
    wpOneStep_add_x64_zero hpc decode_fmAddX4X0 (by rfl) (by
      rw [writeReg64_x4_read_x0]
      dsimp only [rb4]
      congr 1)
  have hpre0 : (cpuLse ∗ inv N (futexMutexInv lockAddr R) ∗ futexMutexAcquireCode pc ∗ regsOwn rb ∗ F) ⊢
      ((codeAt pc (leBytes32 fmAddX4X0Word) ∗ regsOwn rb) ∗ (ctx ∗ F)) := by
    have hpack : (cpuLse ∗ inv N (futexMutexInv lockAddr R) ∗ futexMutexAcquireCode pc ∗ regsOwn rb ∗ F) ⊢
        (ctx ∗ regsOwn rb ∗ F) := by dsimp only [ctx]; sep_perm
    refine hpack.trans ?_
    refine (sepConj_mono_left _ (hdup_ctx.trans (sepConj_mono_left ctx h_c0))).trans ?_
    sep_perm
  refine hpre0.trans (wpOneStep_bind_some_mtWp h0 ?_)
  have h4 : (codeAt (pc + 4#64) (leBytes32 fmMovzW1ZeroWord) ∗ regsOwn rb4) ⊢
      WpOneStep onExit E (pc + 4#64) (fun opc => ⌜opc = some (pc + 8#64)⌝ ∗ regsOwn rb8) :=
    wpOneStep_movz (hal 1) decode_fmMovzW1Zero (by bv_omega) (by rfl)
  have hpre4 : (regsOwn rb4 ∗ ctx ∗ F) ⊢
      ((codeAt (pc + 4#64) (leBytes32 fmMovzW1ZeroWord) ∗ regsOwn rb4) ∗ (ctx ∗ F)) := by
    refine (sepConj_mono_right _ (sepConj_mono_left _ (hdup_ctx.trans (sepConj_mono_left ctx h_c4)))).trans ?_
    sep_perm
  refine hpre4.trans (wpOneStep_bind_some_mtWp h4 ?_)
  have h8 : (codeAt (pc + 8#64) (leBytes32 fmMovzW2OneWord) ∗ regsOwn rb8) ⊢
      WpOneStep onExit E (pc + 8#64) (fun opc => ⌜opc = some (pc + 12#64)⌝ ∗ regsOwn rb12) :=
    wpOneStep_movz (hal 2) decode_fmMovzW2One (by bv_omega) (by rfl)
  have hpre8 : (regsOwn rb8 ∗ ctx ∗ F) ⊢
      ((codeAt (pc + 8#64) (leBytes32 fmMovzW2OneWord) ∗ regsOwn rb8) ∗ (ctx ∗ F)) := by
    refine (sepConj_mono_right _ (sepConj_mono_left _ (hdup_ctx.trans (sepConj_mono_left ctx h_c8)))).trans ?_
    sep_perm
  refine hpre8.trans (wpOneStep_bind_some_mtWp h8 ?_)
  -- Step +12: `CASAL W1, W2, [X4]` opening `inv N (futexMutexInv lockAddr R)`.
  have h12_step :
      (inv N (futexMutexInv lockAddr R) ∗ codeAt (pc + 12#64) (leBytes32 fmCasalW1W2X4Word) ∗ cpuLse ∗ regsOwn rb12) ⊢
        WpOneStep onExit E (pc + 12#64) (fun opc =>
          ⌜opc = some (pc + 16#64)⌝ ∗
          ∃ₛ oldV : BitVec 32,
            regsOwn { rb12 with x1 := oldV.zeroExtend 64 } ∗
            (if oldV == 0#32 then R else emp)) := by
    refine (sepConj_mono_right _ (sepImp_intro ?_)).trans (WpOneStep.inv_open_timeless hsub)
    have hopen :
        ((codeAt (pc + 12#64) (leBytes32 fmCasalW1W2X4Word) ∗ cpuLse ∗ regsOwn rb12) ∗ futexMutexInv lockAddr R) ⊢
          ∃ₛ oldV : BitVec 32,
            (codeAt (pc + 12#64) (leBytes32 fmCasalW1W2X4Word) ∗ cpuLse ∗ regsOwn rb12 ∗
             ptsTo lockAddr .full (leBytes32 oldV)) ∗
            (if oldV == 0#32 then R else emp) := by
      unfold futexMutexInv
      rw [sepExists_sepConj_right]
      refine sepExists_mono fun oldV => ?_
      sep_perm
    refine hopen.trans (sepExists_elim fun oldV => ?_)
    let newV : BitVec 32 := if oldV == 0#32 then 1#32 else oldV
    have hcas :
        (codeAt (pc + 12#64) (leBytes32 fmCasalW1W2X4Word) ∗ cpuLse ∗ regsOwn rb12 ∗
         ptsTo lockAddr .full (leBytes32 oldV)) ⊢
          WpOneStep onExit (Mask.diff E N) (pc + 12#64) (fun opc =>
            ⌜opc = some (pc + 16#64)⌝ ∗
            regsOwn { rb12 with x1 := oldV.zeroExtend 64 } ∗
            ptsTo lockAddr .full (leBytes32 newV)) := by
      have h1 := WpOneStep.step_cas_ptsTo (onExit := onExit) (E := Mask.diff E N)
        (pc := pc + 12#64) (ea := lockAddr) (word := fmCasalW1W2X4Word)
        (sz := .W32) (acq := true) (rel := true) (rs := .x1) (rn := .x4) (rt := .x2)
        (rb := rb12) (oldBs := leBytes32 oldV) (newBs := leBytes32 newV)
        (oldVal := oldV.zeroExtend 64)
        (hal 3) decode_fmCasalW1W2X4 (by rfl) (by rfl)
        hlock_isAligned (by rfl) (by rfl)
        (fun m _ hb => fm_read32_leBytes32 m lockAddr oldV (by rfl) hb)
        (by
          have heq_cond : (oldV.zeroExtend 64 == 0#64) = (oldV == 0#32) := by
            cases h : (oldV == 0#32) with
            | true => have h0 := beq_iff_eq.mp h; subst h0; rfl
            | false =>
              have hne : oldV ≠ 0#32 := fun h0 => by rw [h0] at h; cases h
              have hne64 : oldV.zeroExtend 64 ≠ 0#64 := fun h0 => hne (by bv_omega)
              exact beq_false_of_ne hne64
          change (if (oldV.zeroExtend 64 == ((0#64 : BitVec 64).truncate 32).zeroExtend 64) then
            ∀ m : Memory, m.writeSized .W32 lockAddr 1#64 = m.writeBytes lockAddr (leBytes32 newV)
            else leBytes32 newV = leBytes32 oldV)
          have h0_eq : ((0#64 : BitVec 64).truncate 32).zeroExtend 64 = 0#64 := by decide
          rw [h0_eq, heq_cond]
          cases h : (oldV == 0#32) with
          | true =>
            simp only [newV, h, ↓reduceIte]
            intro m
            change m.write32 lockAddr ((1#64 : BitVec 64).truncate 32) = m.writeBytes lockAddr (leBytes32 1#32)
            exact fm_write32_leBytes32 m lockAddr 1#32
          | false =>
            simp only [newV, h, Bool.false_eq_true, ↓reduceIte])
      have hpc16 : pc + 12#64 + 4#64 = pc + 16#64 := by bv_omega
      have hrb_cas : rb12.writeReg .W32 .x1 (oldV.zeroExtend 64) = { rb12 with x1 := oldV.zeroExtend 64 } :=
        writeReg_w32_x1_zext rb12 oldV
      simpa only [hpc16, hrb_cas] using h1
    refine ((sepConj_mono_left _ hcas).trans (WpOneStep.frame_r _)).trans (WpOneStep.mono fun opc => ?_)
    have hclose : ptsTo lockAddr .full (leBytes32 newV) ⊢ futexMutexInv lockAddr R := by
      unfold futexMutexInv
      refine Entails.trans ?_
        (sepExists_intro (fun v : BitVec 32 => ptsTo lockAddr .full (leBytes32 v) ∗ if v == 0#32 then R else emp) newV)
      have hne0 : (newV == 0#32) = false := by
        dsimp only [newV]
        cases h : (oldV == 0#32) with
        | true => simp
        | false => simpa using h
      simp only [hne0, Bool.false_eq_true, ↓reduceIte, sepConj_emp]
      exact Entails.refl _
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepExists_intro _ oldV)))
    refine Entails.trans ?_ (sepConj_mono_left _ hclose)
    sep_perm
  have hpre12 : (regsOwn rb12 ∗ ctx ∗ F) ⊢
      ((inv N (futexMutexInv lockAddr R) ∗ codeAt (pc + 12#64) (leBytes32 fmCasalW1W2X4Word) ∗ cpuLse ∗ regsOwn rb12) ∗
       (ctx ∗ F)) := by
    refine (sepConj_mono_right _ (sepConj_mono_left _ (hdup_ctx.trans
      (sepConj_mono_left _ (hdup_ctx.trans (sepConj_mono h_inv (hdup_ctx.trans (sepConj_mono h_c12 h_lse)))))))).trans ?_
    sep_perm
  refine hpre12.trans (wpOneStep_bind_some_mtWp h12_step ?_)
  rw [sepExists_sepConj_left]
  refine sepExists_elim fun oldV => ?_
  let rb16 : MachineRegs := { rb12 with x1 := oldV.zeroExtend 64 }
  cases hzero : (oldV == 0#32) with
  | true =>
    have hv0 : oldV = 0#32 := beq_iff_eq.mp hzero
    simp only [↓reduceIte]
    have h16_done : (codeAt (pc + 16#64) (leBytes32 fmCbzW1P40Word) ∗ regsOwn rb16) ⊢
        WpOneStep onExit E (pc + 16#64) (fun opc => ⌜opc = some (pc + 56#64)⌝ ∗ regsOwn rb16) :=
      wpOneStep_cbz_w32 (hal 4) decode_fmCbzW1P40 (by
        have hcond : (rb16.readReg .W32 .x1 == 0#64) = true := by
          change (((oldV.zeroExtend 64).truncate 32).zeroExtend 64 == 0#64) = true
          rw [hv0]; decide
        rw [hcond]; simp only [↓reduceIte]; bv_omega)
    have hpre16 : ((regsOwn rb16 ∗ R) ∗ ctx ∗ F) ⊢
        ((codeAt (pc + 16#64) (leBytes32 fmCbzW1P40Word) ∗ regsOwn rb16) ∗ (ctx ∗ R ∗ F)) := by
      refine (sepConj_mono_right _ (sepConj_mono_left _ (hdup_ctx.trans (sepConj_mono_left _ h_c16)))).trans ?_
      sep_perm
    refine hpre16.trans (wpOneStep_bind_some_mtWp h16_done ?_)
    have hfin : (regsOwn rb16 ∗ ctx ∗ R ∗ F) ⊢
        (cpuLse ∗ inv N (futexMutexInv lockAddr R) ∗ futexMutexAcquireCode pc ∗
         regsOwn { rb with x0 := rb.x0, x1 := oldV.zeroExtend 64, x2 := 1#64, x3 := rb.x3, x4 := lockAddr, x8 := rb.x8 } ∗
         R ∗ F) := by
      dsimp only [ctx, rb16, rb12, rb8, rb4]; sep_perm
    exact hfin.trans (hcont rb.x0 (oldV.zeroExtend 64) 1#64 rb.x3 rb.x8)
  | false =>
    have hvne : oldV ≠ 0#32 := fun h => by rw [h] at hzero; cases hzero
    simp only [Bool.false_eq_true, ↓reduceIte, sepConj_emp]
    have h16_slow : (codeAt (pc + 16#64) (leBytes32 fmCbzW1P40Word) ∗ regsOwn rb16) ⊢
        WpOneStep onExit E (pc + 16#64) (fun opc => ⌜opc = some (pc + 20#64)⌝ ∗ regsOwn rb16) :=
      wpOneStep_cbz_w32 (hal 4) decode_fmCbzW1P40 (by
        have hcond : (rb16.readReg .W32 .x1 == 0#64) = false := by
          change (((oldV.zeroExtend 64).truncate 32).zeroExtend 64 == 0#64) = false
          exact beq_false_of_ne (fun h0 => hvne (by bv_omega))
        rw [hcond]; simp only [Bool.false_eq_true, ↓reduceIte]; bv_omega)
    have hpre16 : (regsOwn rb16 ∗ ctx ∗ F) ⊢
        ((codeAt (pc + 16#64) (leBytes32 fmCbzW1P40Word) ∗ regsOwn rb16) ∗ (ctx ∗ F)) := by
      refine (sepConj_mono_right _ (sepConj_mono_left _ (hdup_ctx.trans (sepConj_mono_left _ h_c16)))).trans ?_
      sep_perm
    refine hpre16.trans (wpOneStep_bind_some_mtWp h16_slow ?_)
    have hgo : (regsOwn rb16 ∗ ctx ∗ F) ⊢
        (ctx ∗ loopState rb.x0 (oldV.zeroExtend 64) 1#64 rb.x3 rb.x8) := by
      dsimp only [loopState, rb16, rb12, rb8, rb4]; sep_perm
    exact hgo.trans (hLoop rb.x0 (oldV.zeroExtend 64) 1#64 rb.x3 rb.x8)

/-- Verified 3-state blocking futex-mutex release (`futexMutexReleaseCode pc`):
    - Atomically sets `*lockAddr := 0` via `SWPAL W2, W1, [X0]`, returning protected resource `R`
      into `inv N (futexMutexInv lockAddr R)` and reading previous state `oldV` into `W1`.
    - Fast path (`oldV = 1`, uncontended): `SUB W1, W1, #1; CBZ W1, #+20` exits at `pc + 32#64`
      with 0 syscalls.
    - Slow path (`oldV ≠ 1`, e.g. `2` = sleepers): executes `SYS_futex(FUTEX_WAKE_PRIVATE,
      lockAddr, 1)` to wake up to 1 sleeping waiter and exits at `pc + 32#64`. -/
theorem futexMutex_release {onExit : ProcessOutcome → Prop} {N E : Mask}
    {pc lockAddr : BitVec 64} {R F : SepProp} [Objective R] [SepTimeless R]
    {rb : MachineRegs}
    (hsub : Mask.sub N E)
    (hpc : pc.toNat % 4 = 0)
    (hlock_align : lockAddr.toNat % 4 = 0)
    (hlock_va : lockAddr.toNat + 4 ≤ USER_VA_LIMIT)
    (hx0 : rb.x0 = lockAddr)
    (hcont : ∀ x0' x1' x2' x8' : BitVec 64,
      (cpuLse ∗ inv N (futexMutexInv lockAddr R) ∗ futexMutexReleaseCode pc ∗
       regsOwn { rb with x0 := x0', x1 := x1', x2 := x2', x8 := x8' } ∗ F) ⊢
      MtWp onExit E (pc + 32#64)) :
    (cpuLse ∗ inv N (futexMutexInv lockAddr R) ∗ futexMutexReleaseCode pc ∗ regsOwn rb ∗ R ∗ F) ⊢
      MtWp onExit E pc := by
  let ctx : SepProp := (inv N (futexMutexInv lockAddr R) ∗ futexMutexReleaseCode pc) ∗ cpuLse
  haveI : SepPersistent ctx := by unfold ctx; infer_instance
  have hdup_ctx : ctx ⊢ (ctx ∗ ctx) := by rw [← pers_dup ctx]; exact Entails.refl _
  have h_lse : ctx ⊢ cpuLse := sepConj_elim_right _ _
  have h_inv : ctx ⊢ inv N (futexMutexInv lockAddr R) := (sepConj_elim_left _ _).trans (sepConj_elim_left _ _)
  have h_code : ctx ⊢ futexMutexReleaseCode pc := (sepConj_elim_left _ _).trans (sepConj_elim_right _ _)
  have h_c0  : ctx ⊢ codeAt pc           (leBytes32 fmMovzW2ZeroWord)  := h_code.trans (by unfold futexMutexReleaseCode; sep_cancel)
  have h_c4  : ctx ⊢ codeAt (pc + 4#64)  (leBytes32 fmSwpalW2W1X0Word) := h_code.trans (by unfold futexMutexReleaseCode; sep_cancel)
  have h_c8  : ctx ⊢ codeAt (pc + 8#64)  (leBytes32 fmSubW1OneWord)    := h_code.trans (by unfold futexMutexReleaseCode; sep_cancel)
  have h_c12 : ctx ⊢ codeAt (pc + 12#64) (leBytes32 fmCbzW1P20Word)    := h_code.trans (by unfold futexMutexReleaseCode; sep_cancel)
  have h_c16 : ctx ⊢ codeAt (pc + 16#64) (leBytes32 fmMovzX8FutexWord) := h_code.trans (by unfold futexMutexReleaseCode; sep_cancel)
  have h_c20 : ctx ⊢ codeAt (pc + 20#64) (leBytes32 fmMovzW1WakeWord)  := h_code.trans (by unfold futexMutexReleaseCode; sep_cancel)
  have h_c24 : ctx ⊢ codeAt (pc + 24#64) (leBytes32 fmMovzW2OneWord)   := h_code.trans (by unfold futexMutexReleaseCode; sep_cancel)
  have h_c28 : ctx ⊢ codeAt (pc + 28#64) (leBytes32 fmSvc0Word)        := h_code.trans (by unfold futexMutexReleaseCode; sep_cancel)
  have hal : ∀ k : Nat, (pc + BitVec.ofNat 64 (4 * k)).toNat % 4 = 0 := fun k => by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hlock_isAligned : MemWidth.isAligned .W32 lockAddr = true :=
    isAligned_w32_of_mod4 hlock_align
  -- Step +0: `MOVZ W2, #0`
  let rb4 : MachineRegs := { rb with x2 := 0#64 }
  have h0 : (codeAt pc (leBytes32 fmMovzW2ZeroWord) ∗ regsOwn rb) ⊢
      WpOneStep onExit E pc (fun opc => ⌜opc = some (pc + 4#64)⌝ ∗ regsOwn rb4) :=
    wpOneStep_movz hpc decode_fmMovzW2Zero (by rfl) (by rfl)
  have hpre0 : (cpuLse ∗ inv N (futexMutexInv lockAddr R) ∗ futexMutexReleaseCode pc ∗ regsOwn rb ∗ R ∗ F) ⊢
      ((codeAt pc (leBytes32 fmMovzW2ZeroWord) ∗ regsOwn rb) ∗ (ctx ∗ R ∗ F)) := by
    have hpack : (cpuLse ∗ inv N (futexMutexInv lockAddr R) ∗ futexMutexReleaseCode pc ∗ regsOwn rb ∗ R ∗ F) ⊢
        (ctx ∗ regsOwn rb ∗ R ∗ F) := by dsimp only [ctx]; sep_perm
    refine hpack.trans ?_
    refine (sepConj_mono_left _ (hdup_ctx.trans (sepConj_mono_left ctx h_c0))).trans ?_
    sep_perm
  refine hpre0.trans (wpOneStep_bind_some_mtWp h0 ?_)
  -- Step +4: `SWPAL W2, W1, [X0]` returning `R` into `inv N (futexMutexInv lockAddr R)`.
  have h4_step :
      (inv N (futexMutexInv lockAddr R) ∗ codeAt (pc + 4#64) (leBytes32 fmSwpalW2W1X0Word) ∗ cpuLse ∗ regsOwn rb4 ∗ R) ⊢
        WpOneStep onExit E (pc + 4#64) (fun opc =>
          ⌜opc = some (pc + 8#64)⌝ ∗
          ∃ₛ oldV : BitVec 32, regsOwn { rb4 with x1 := oldV.zeroExtend 64 }) := by
    refine (sepConj_mono_right _ (sepImp_intro ?_)).trans (WpOneStep.inv_open_timeless hsub)
    have hopen :
        ((codeAt (pc + 4#64) (leBytes32 fmSwpalW2W1X0Word) ∗ cpuLse ∗ regsOwn rb4 ∗ R) ∗ futexMutexInv lockAddr R) ⊢
          ∃ₛ oldV : BitVec 32,
            (codeAt (pc + 4#64) (leBytes32 fmSwpalW2W1X0Word) ∗ cpuLse ∗ regsOwn rb4 ∗
             ptsTo lockAddr .full (leBytes32 oldV)) ∗ R := by
      unfold futexMutexInv
      rw [sepExists_sepConj_right]
      refine sepExists_mono fun oldV => ?_
      have hre : ((codeAt (pc + 4#64) (leBytes32 fmSwpalW2W1X0Word) ∗ cpuLse ∗ regsOwn rb4 ∗ R) ∗
          ptsTo lockAddr .full (leBytes32 oldV) ∗ (if oldV == 0#32 then R else emp)) ⊢
          (((codeAt (pc + 4#64) (leBytes32 fmSwpalW2W1X0Word) ∗ cpuLse ∗ regsOwn rb4 ∗
            ptsTo lockAddr .full (leBytes32 oldV)) ∗ R) ∗ (if oldV == 0#32 then R else emp)) := by
        sep_perm
      exact hre.trans (sepConj_elim_left _ _)
    refine hopen.trans (sepExists_elim fun oldV => ?_)
    have hswp :
        (codeAt (pc + 4#64) (leBytes32 fmSwpalW2W1X0Word) ∗ cpuLse ∗ regsOwn rb4 ∗
         ptsTo lockAddr .full (leBytes32 oldV)) ⊢
          WpOneStep onExit (Mask.diff E N) (pc + 4#64) (fun opc =>
            ⌜opc = some (pc + 8#64)⌝ ∗
            regsOwn { rb4 with x1 := oldV.zeroExtend 64 } ∗
            ptsTo lockAddr .full (leBytes32 0#32)) := by
      have h1 := WpOneStep.step_swp_ptsTo (onExit := onExit) (E := Mask.diff E N)
        (pc := pc + 4#64) (ea := lockAddr) (word := fmSwpalW2W1X0Word)
        (sz := .W32) (acq := true) (rel := true) (rs := .x2) (rn := .x0) (rt := .x1)
        (rb := rb4) (oldBs := leBytes32 oldV) (newBs := leBytes32 0#32)
        (oldVal := oldV.zeroExtend 64)
        (hal 1) decode_fmSwpalW2W1X0 (by simpa [MachineRegs.readReg64, MachineRegs.readGpr, rb4] using hx0) (by rfl)
        hlock_isAligned (by rfl) (by rfl)
        (fun m _ hb => fm_read32_leBytes32 m lockAddr oldV (by rfl) hb)
        (fun m => by
          change m.write32 lockAddr ((evalAtomicOp .SWP .W32 (oldV.zeroExtend 64) ((0#32 : BitVec 32).zeroExtend 64)).truncate 32) =
            m.writeBytes lockAddr (leBytes32 0#32)
          rw [evalAtomicOp_swp_w32]
          exact fm_write32_leBytes32 m lockAddr 0#32)
      have hpc8 : pc + 4#64 + 4#64 = pc + 8#64 := by bv_omega
      have hrb_swp : rb4.writeReg .W32 .x1 (oldV.zeroExtend 64) = { rb4 with x1 := oldV.zeroExtend 64 } :=
        writeReg_w32_x1_zext rb4 oldV
      simpa only [hpc8, hrb_swp] using h1
    refine ((sepConj_mono_left _ hswp).trans (WpOneStep.frame_r _)).trans (WpOneStep.mono fun opc => ?_)
    have hclose : (ptsTo lockAddr .full (leBytes32 0#32) ∗ R) ⊢ futexMutexInv lockAddr R := by
      unfold futexMutexInv
      exact sepExists_intro (fun v : BitVec 32 => ptsTo lockAddr .full (leBytes32 v) ∗ if v == 0#32 then R else emp) 0#32
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepExists_intro _ oldV)))
    refine Entails.trans ?_ (sepConj_mono_left _ hclose)
    sep_perm
  have hpre4 : (regsOwn rb4 ∗ ctx ∗ R ∗ F) ⊢
      ((inv N (futexMutexInv lockAddr R) ∗ codeAt (pc + 4#64) (leBytes32 fmSwpalW2W1X0Word) ∗ cpuLse ∗ regsOwn rb4 ∗ R) ∗
       (ctx ∗ F)) := by
    refine (sepConj_mono_right _ (sepConj_mono_left _ (hdup_ctx.trans
      (sepConj_mono_left _ (hdup_ctx.trans (sepConj_mono h_inv (hdup_ctx.trans (sepConj_mono h_c4 h_lse)))))))).trans ?_
    sep_perm
  refine hpre4.trans (wpOneStep_bind_some_mtWp h4_step ?_)
  rw [sepExists_sepConj_left]
  refine sepExists_elim fun oldV => ?_
  let rb8  : MachineRegs := { rb4 with x1 := oldV.zeroExtend 64 }
  let rb12 : MachineRegs := { rb8 with x1 := (oldV - 1#32).zeroExtend 64 }
  -- Step +8: `SUB W1, W1, #1`
  have h8 : (codeAt (pc + 8#64) (leBytes32 fmSubW1OneWord) ∗ regsOwn rb8) ⊢
      WpOneStep onExit E (pc + 8#64) (fun opc => ⌜opc = some (pc + 12#64)⌝ ∗ regsOwn rb12) :=
    wpOneStep_sub_w32_imm (hal 2) decode_fmSubW1One (by bv_omega) (by
      have hsub1 : ((((rb8.readReg .W32 .x1).truncate 32) - ((1#12 : BitVec 12).zeroExtend 32)).zeroExtend 64) =
          (oldV - 1#32).zeroExtend 64 := by
        change ((((oldV.zeroExtend 64).truncate 32).zeroExtend 64).truncate 32 - ((1#12 : BitVec 12).zeroExtend 32)).zeroExtend 64 =
          (oldV - 1#32).zeroExtend 64
        congr 1; bv_omega
      rw [hsub1]
      exact writeReg_w32_x1_zext rb8 (oldV - 1#32))
  have hpre8 : (regsOwn rb8 ∗ ctx ∗ F) ⊢
      ((codeAt (pc + 8#64) (leBytes32 fmSubW1OneWord) ∗ regsOwn rb8) ∗ (ctx ∗ F)) := by
    refine (sepConj_mono_right _ (sepConj_mono_left _ (hdup_ctx.trans (sepConj_mono_left _ h_c8)))).trans ?_
    sep_perm
  refine hpre8.trans (wpOneStep_bind_some_mtWp h8 ?_)
  -- Step +12: `CBZ W1, #+20` (fast path if `oldV == 1#32`, else `FUTEX_WAKE_PRIVATE`).
  cases hone : (oldV == 1#32) with
  | true =>
    have hv1 : oldV = 1#32 := beq_iff_eq.mp hone
    have h12_fast : (codeAt (pc + 12#64) (leBytes32 fmCbzW1P20Word) ∗ regsOwn rb12) ⊢
        WpOneStep onExit E (pc + 12#64) (fun opc => ⌜opc = some (pc + 32#64)⌝ ∗ regsOwn rb12) :=
      wpOneStep_cbz_w32 (hal 3) decode_fmCbzW1P20 (by
        have hcond : (rb12.readReg .W32 .x1 == 0#64) = true := by
          change ((((oldV - 1#32).zeroExtend 64).truncate 32).zeroExtend 64 == 0#64) = true
          rw [hv1]; decide
        rw [hcond]; simp only [↓reduceIte]; bv_omega)
    have hpre12 : (regsOwn rb12 ∗ ctx ∗ F) ⊢
        ((codeAt (pc + 12#64) (leBytes32 fmCbzW1P20Word) ∗ regsOwn rb12) ∗ (ctx ∗ F)) := by
      refine (sepConj_mono_right _ (sepConj_mono_left _ (hdup_ctx.trans (sepConj_mono_left _ h_c12)))).trans ?_
      sep_perm
    refine hpre12.trans (wpOneStep_bind_some_mtWp h12_fast ?_)
    have hfin : (regsOwn rb12 ∗ ctx ∗ F) ⊢
        (cpuLse ∗ inv N (futexMutexInv lockAddr R) ∗ futexMutexReleaseCode pc ∗
         regsOwn { rb with x0 := rb.x0, x1 := (oldV - 1#32).zeroExtend 64, x2 := 0#64, x8 := rb.x8 } ∗ F) := by
      dsimp only [ctx, rb12, rb8, rb4]; sep_perm
    exact hfin.trans (hcont rb.x0 ((oldV - 1#32).zeroExtend 64) 0#64 rb.x8)
  | false =>
    have hvne : oldV ≠ 1#32 := fun h => by rw [h] at hone; cases hone
    have h12_wake : (codeAt (pc + 12#64) (leBytes32 fmCbzW1P20Word) ∗ regsOwn rb12) ⊢
        WpOneStep onExit E (pc + 12#64) (fun opc => ⌜opc = some (pc + 16#64)⌝ ∗ regsOwn rb12) :=
      wpOneStep_cbz_w32 (hal 3) decode_fmCbzW1P20 (by
        have hcond : (rb12.readReg .W32 .x1 == 0#64) = false := by
          change ((((oldV - 1#32).zeroExtend 64).truncate 32).zeroExtend 64 == 0#64) = false
          exact beq_false_of_ne (fun h0 => hvne (by bv_omega))
        rw [hcond]; simp only [Bool.false_eq_true, ↓reduceIte]; bv_omega)
    have hpre12 : (regsOwn rb12 ∗ ctx ∗ F) ⊢
        ((codeAt (pc + 12#64) (leBytes32 fmCbzW1P20Word) ∗ regsOwn rb12) ∗ (ctx ∗ F)) := by
      refine (sepConj_mono_right _ (sepConj_mono_left _ (hdup_ctx.trans (sepConj_mono_left _ h_c12)))).trans ?_
      sep_perm
    refine hpre12.trans (wpOneStep_bind_some_mtWp h12_wake ?_)
    -- Step +16: `MOVZ X8, #98`
    let rb20 : MachineRegs := { rb12 with x8 := SYS_FUTEX }
    have h16 : (codeAt (pc + 16#64) (leBytes32 fmMovzX8FutexWord) ∗ regsOwn rb12) ⊢
        WpOneStep onExit E (pc + 16#64) (fun opc => ⌜opc = some (pc + 20#64)⌝ ∗ regsOwn rb20) :=
      wpOneStep_movz (hal 4) decode_fmMovzX8Futex (by bv_omega) (by rfl)
    have hpre16 : (regsOwn rb12 ∗ ctx ∗ F) ⊢
        ((codeAt (pc + 16#64) (leBytes32 fmMovzX8FutexWord) ∗ regsOwn rb12) ∗ (ctx ∗ F)) := by
      refine (sepConj_mono_right _ (sepConj_mono_left _ (hdup_ctx.trans (sepConj_mono_left _ h_c16)))).trans ?_
      sep_perm
    refine hpre16.trans (wpOneStep_bind_some_mtWp h16 ?_)
    -- Step +20: `MOVZ W1, #129` (`FUTEX_WAKE_PRIVATE`)
    let rb24 : MachineRegs := { rb20 with x1 := 129#64 }
    have h20 : (codeAt (pc + 20#64) (leBytes32 fmMovzW1WakeWord) ∗ regsOwn rb20) ⊢
        WpOneStep onExit E (pc + 20#64) (fun opc => ⌜opc = some (pc + 24#64)⌝ ∗ regsOwn rb24) :=
      wpOneStep_movz (hal 5) decode_fmMovzW1Wake (by bv_omega) (by rfl)
    have hpre20 : (regsOwn rb20 ∗ ctx ∗ F) ⊢
        ((codeAt (pc + 20#64) (leBytes32 fmMovzW1WakeWord) ∗ regsOwn rb20) ∗ (ctx ∗ F)) := by
      refine (sepConj_mono_right _ (sepConj_mono_left _ (hdup_ctx.trans (sepConj_mono_left _ h_c20)))).trans ?_
      sep_perm
    refine hpre20.trans (wpOneStep_bind_some_mtWp h20 ?_)
    -- Step +24: `MOVZ W2, #1` (`val = 1`, wake up to 1 waiter)
    let rb28 : MachineRegs := { rb24 with x2 := 1#64 }
    have h24 : (codeAt (pc + 24#64) (leBytes32 fmMovzW2OneWord) ∗ regsOwn rb24) ⊢
        WpOneStep onExit E (pc + 24#64) (fun opc => ⌜opc = some (pc + 28#64)⌝ ∗ regsOwn rb28) :=
      wpOneStep_movz (hal 6) decode_fmMovzW2One (by bv_omega) (by rfl)
    have hpre24 : (regsOwn rb24 ∗ ctx ∗ F) ⊢
        ((codeAt (pc + 24#64) (leBytes32 fmMovzW2OneWord) ∗ regsOwn rb24) ∗ (ctx ∗ F)) := by
      refine (sepConj_mono_right _ (sepConj_mono_left _ (hdup_ctx.trans (sepConj_mono_left _ h_c24)))).trans ?_
      sep_perm
    refine hpre24.trans (wpOneStep_bind_some_mtWp h24 ?_)
    -- Step +28: `SVC #0` (`FUTEX_WAKE_PRIVATE(lockAddr, 1)`) -> exits at `pc + 32#64`.
    have h28 : (codeAt (pc + 28#64) (leBytes32 svc0InstrWord) ∗ regsOwn rb28) ⊢
        WpOneStep onExit E (pc + 28#64) (fun opc =>
          ⌜opc = some (pc + 32#64)⌝ ∗
          ∃ₛ woke : Nat, ⌜woke ≤ 1⌝ ∗ regsOwn { rb28 with x0 := BitVec.ofNat 64 woke }) := by
      have h1 := WpOneStep.step_futex_wake (onExit := onExit) (E := E) (pc := pc + 28#64) (rb := rb28)
        (hal 7) (by rfl) (by dsimp only [rb28, rb24]; decide) (by dsimp only [rb28, rb24]; decide)
        (by simpa [rb28, rb24, rb20, rb12, rb8, rb4, hx0] using hlock_align)
        (by simpa [rb28, rb24, rb20, rb12, rb8, rb4, hx0] using hlock_va)
      have hpc32 : pc + 28#64 + 4#64 = pc + 32#64 := by bv_omega
      have hx2_1 : (rb28.x2.truncate 32).toNat = 1 := by dsimp only [rb28]; decide
      simpa only [hpc32, hx2_1, Nat.max_self] using h1
    have hpre28 : (regsOwn rb28 ∗ ctx ∗ F) ⊢
        ((codeAt (pc + 28#64) (leBytes32 svc0InstrWord) ∗ regsOwn rb28) ∗ (ctx ∗ F)) := by
      refine (sepConj_mono_right _ (sepConj_mono_left _ (hdup_ctx.trans (sepConj_mono_left _ h_c28)))).trans ?_
      change _ ⊢ ((codeAt (pc + 28#64) (leBytes32 fmSvc0Word) ∗ regsOwn rb28) ∗ (ctx ∗ F))
      sep_perm
    refine hpre28.trans (wpOneStep_bind_some_mtWp h28 ?_)
    rw [sepExists_sepConj_left]
    refine sepExists_elim fun woke => ?_
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun _ => ?_
    have hfin : (regsOwn { rb28 with x0 := BitVec.ofNat 64 woke } ∗ ctx ∗ F) ⊢
        (cpuLse ∗ inv N (futexMutexInv lockAddr R) ∗ futexMutexReleaseCode pc ∗
         regsOwn { rb with x0 := BitVec.ofNat 64 woke, x1 := 129#64, x2 := 1#64, x8 := SYS_FUTEX } ∗ F) := by
      dsimp only [ctx, rb28, rb24, rb20, rb12, rb8, rb4]; sep_perm
    exact hfin.trans (hcont (BitVec.ofNat 64 woke) 129#64 1#64 SYS_FUTEX)

end

end ProofLib.Arm64.V5
