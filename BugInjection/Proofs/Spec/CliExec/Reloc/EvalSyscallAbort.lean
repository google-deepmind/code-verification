/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Syscalls.Kernel.Signal
public import BugInjection.Proofs.Spec.CliExec.RadixMemAux
public import BugInjection.Proofs.Spec.CliExec.Reloc.Types
public import BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallAux

import BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallBuf
import BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallMmapFixed

set_option autoImplicit false

namespace BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallAbort

open Arm64 (State Mem Reg EINVAL ESRCH EFAULT_RET LINUX_SIGABRT SIGABRT_MASK SIG_DFL SIG_IGN
  SIG_UNBLOCKABLE_MASK PID_MAX_LIMIT SigAction leBytes64
  execSendSpecific execTkill execTgkill execRtSigprocmask)
open Symbolic.BugInjection.Proofs.CliExec.RadixMemAux (withForcedBV withForcedBV_eq)
open Symbolic.BugInjection.Proofs.CliExec.RadixMem (FastMem)
open BugInjection.Proofs.Spec.CliExec.Reloc.Types (BASE_VA_LIMIT RelocState getGprTag
  setGprTag allConcreteMemTags clearMemTagsLoop RelocAgrees)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallAux (fmToMemory fmToMemory_agrees
  CellsHavePerm TagsBounded regTagBounded_concrete tagsBounded_setGprTag
  tagsBounded_clearMemTagsLoop readReg64_concrete readReg32_concrete
  relocAgrees_advancePC relocAgrees_writeX0_concrete relocAgrees_setStatus
  perm_eq_of_cellAgrees cellAgrees_of_all_dead)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallBuf (allPerm_eq_of_range
  cellsHavePerm_writeBytes canRead_base_of_fast read64_base_eq relocAgrees_writeBytes_base)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallMmapFixed (keepsFrozen_refl_mem
  writeReg64_mem advancePC_mem setStatus_mem setMem_mem)

public section

/-- `RelocState` paired with per-thread `sigMask` and `sigPending` words for stepping native
`abort()` / `raise(SIGABRT)` chains under default signal dispositions (`SIG_DFL`). -/
structure RelocAbortSigState where
  st         : RelocState
  sigMask    : BitVec 64 := 0#64
  sigPending : BitVec 64 := 0#64

/-- Relational agreement of `RelocAbortSigState` with `Arm64.State` under default signal
dispositions (`sigActions = fun _ => {}`). -/
@[expose] def RelocAbortSigState.Agrees (st : RelocAbortSigState) (env : Nat → BitVec 64)
    (s : State) : Prop :=
  RelocAgrees st.st env s ∧
  st.sigMask = s.sigMask ∧
  st.sigPending = s.sigPending ∧
  s.sigActions = fun _ => {}

/-- Shared `tkill` / `tgkill` evaluator on `RelocAbortSigState` under default dispositions. -/
@[expose] def relocExecSendSpecific (ast : RelocAbortSigState) (tgid? : Option (BitVec 32))
    (tid sig : BitVec 32) : Option RelocAbortSigState :=
  let fs := ast.st.fs
  let rm := ast.st.rm
  let retX0 (v : BitVec 64) : Option RelocAbortSigState :=
    some { ast with st := { fs := (fs.writeReg64 Reg.x0 v).advancePC, rm := setGprTag rm Reg.x0 .concrete } }
  if tid.sle 0#32 || (match tgid? with | some tgid => tgid.sle 0#32 | none => false) then
    retX0 (-EINVAL)
  else if tid != 1#32 then
    if tid.toNat > PID_MAX_LIMIT then retX0 (-ESRCH) else none
  else if (match tgid? with | some tgid => tgid != 1#32 | none => false) then
    retX0 (-ESRCH)
  else if sig.slt 0#32 || sig.toNat > 64 then
    retX0 (-EINVAL)
  else if sig == 0#32 then
    retX0 0#64
  else if sig == LINUX_SIGABRT then
    if (ast.sigMask &&& SIGABRT_MASK) != 0#64 then
      withForcedBV (ast.sigPending ||| SIGABRT_MASK) fun pend' =>
        some {
          st := { fs := (fs.writeReg64 Reg.x0 0#64).advancePC, rm := setGprTag rm Reg.x0 .concrete }
          sigMask := ast.sigMask
          sigPending := pend'
        }
    else
      some { ast with st := { ast.st with fs := fs.setStatus (.Signaled 6#7) } }
  else
    none

/-- `SYS_tkill` (`130`) evaluator on `RelocAbortSigState`. -/
@[expose] def relocExecTkill (st : RelocAbortSigState) : Option RelocAbortSigState :=
  if getGprTag st.st.rm Reg.x0 != .concrete || getGprTag st.st.rm Reg.x1 != .concrete then
    none
  else
    relocExecSendSpecific st none (st.st.fs.readReg32 Reg.x0) (st.st.fs.readReg32 Reg.x1)

/-- `SYS_tgkill` (`131`) evaluator on `RelocAbortSigState`. -/
@[expose] def relocExecTgkill (st : RelocAbortSigState) : Option RelocAbortSigState :=
  if getGprTag st.st.rm Reg.x0 != .concrete || getGprTag st.st.rm Reg.x1 != .concrete ||
      getGprTag st.st.rm Reg.x2 != .concrete then
    none
  else
    relocExecSendSpecific st (some (st.st.fs.readReg32 Reg.x0)) (st.st.fs.readReg32 Reg.x1)
      (st.st.fs.readReg32 Reg.x2)

/-- `SYS_rt_sigprocmask` (`135`) evaluator on `RelocAbortSigState` under default dispositions. -/
@[expose] def relocExecRtSigprocmask (ast : RelocAbortSigState) : Option RelocAbortSigState :=
  let fs := ast.st.fs
  let rm := ast.st.rm
  if getGprTag rm Reg.x0 != .concrete || getGprTag rm Reg.x1 != .concrete ||
      getGprTag rm Reg.x2 != .concrete || getGprTag rm Reg.x3 != .concrete then
    none
  else
    let how        := fs.readReg32 Reg.x0
    let set        := fs.readReg64 Reg.x1
    let oldset     := fs.readReg64 Reg.x2
    let sigsetsize := fs.readReg64 Reg.x3
    let retX0 (v : BitVec 64) : Option RelocAbortSigState :=
      some { ast with st := { fs := (fs.writeReg64 Reg.x0 v).advancePC, rm := setGprTag rm Reg.x0 .concrete } }
    if sigsetsize != 8#64 then
      retX0 (-EINVAL)
    else if set != 0#64 && !decide (set.toNat + 8 ≤ BASE_VA_LIMIT) then
      none
    else if set != 0#64 && !fs.mem.allPerm (·.r) set 8 then
      if !rm.regions.all (!·.live) then none else retX0 EFAULT_RET
    else if set != 0#64 && !fs.mem.canRead set 8 then
      none
    else if set != 0#64 && how != 0#32 && how != 1#32 && how != 2#32 then
      retX0 (-EINVAL)
    else if set != 0#64 && !allConcreteMemTags rm.memTags set 8 then
      none
    else
      let oldMask := ast.sigMask
      let newMask :=
        if set == 0#64 then oldMask
        else
          let m := fs.mem.read64 set
          (if how == 0#32 then oldMask ||| m
           else if how == 1#32 then oldMask &&& ~~~m
           else m) &&& ~~~SIG_UNBLOCKABLE_MASK
      withForcedBV newMask fun mask' =>
        let step2 : Option RelocState :=
          if oldset == 0#64 then
            some { fs := (fs.writeReg64 Reg.x0 0#64).advancePC,
                   rm := setGprTag rm Reg.x0 .concrete }
          else if !decide (oldset.toNat + 8 ≤ BASE_VA_LIMIT) then
            none
          else if !fs.mem.canWrite oldset 8 then
            if !rm.regions.all (!·.live) then none
            else some { fs := (fs.writeReg64 Reg.x0 EFAULT_RET).advancePC,
                        rm := setGprTag rm Reg.x0 .concrete }
          else
            some {
              fs := ((fs.setMem (fs.mem.writeBytes oldset (leBytes64 oldMask))).writeReg64
                Reg.x0 0#64).advancePC
              rm := setGprTag { rm with memTags := clearMemTagsLoop rm.memTags oldset 8 }
                Reg.x0 .concrete
            }
        match step2 with
        | none => none
        | some st2 =>
          let deliverable := ast.sigPending &&& ~~~mask'
          if deliverable == 0#64 then
            some { st := st2, sigMask := mask', sigPending := ast.sigPending }
          else if deliverable == SIGABRT_MASK then
            withForcedBV (ast.sigPending &&& ~~~SIGABRT_MASK) fun pend' =>
              some { st := { st2 with fs := st2.fs.setStatus (.Signaled 6#7) },
                     sigMask := mask', sigPending := pend' }
          else
            none

theorem relocAgrees_setSigMask {st : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) (m : BitVec 64) :
    RelocAgrees st env (s.setSigMask m) :=
  { hag with }

theorem relocAgrees_setSigPending {st : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) (p : BitVec 64) :
    RelocAgrees st env (s.setSigPending p) :=
  { hag with }

theorem relocAgrees_setSigAction {st : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) (sig : BitVec 32) (act : SigAction) :
    RelocAgrees st env (s.setSigAction sig act) :=
  { hag with }

theorem abortSig_ret_x0 {ast : RelocAbortSigState} {env : Nat → BitVec 64} {s : State}
    (hag : ast.Agrees env s) (hclean : CellsHavePerm ast.st.fs.mem) (htb : TagsBounded ast.st.rm)
    (v : BitVec 64) :
    RelocAbortSigState.Agrees
      { ast with st := { fs := (ast.st.fs.writeReg64 Reg.x0 v).advancePC,
                         rm := setGprTag ast.st.rm Reg.x0 .concrete } }
      env ((s.writeReg64 Reg.x0 v).advancePC) ∧
    CellsHavePerm ((ast.st.fs.writeReg64 Reg.x0 v).advancePC).mem ∧
    TagsBounded (setGprTag ast.st.rm Reg.x0 .concrete) ∧
    s.mem.KeepsFrozen ((s.writeReg64 Reg.x0 v).advancePC).mem := by
  have hag' := relocAgrees_advancePC (relocAgrees_writeX0_concrete hag.1 v)
  dsimp only at hag'
  refine ⟨⟨hag', hag.2.1, hag.2.2.1, hag.2.2.2⟩, ?_,
    tagsBounded_setGprTag htb Reg.x0 (regTagBounded_concrete _), keepsFrozen_refl_mem _⟩
  rw [advancePC_mem, writeReg64_mem]; exact hclean

private theorem relocExecSendSpecific_sound
    {st st' : RelocAbortSigState} {env : Nat → BitVec 64} {s : State}
    {tgid? : Option (BitVec 32)} {tid sig : BitVec 32} {name : String}
    (hag : st.Agrees env s) (hclean : CellsHavePerm st.st.fs.mem) (htb : TagsBounded st.st.rm)
    (heval : relocExecSendSpecific st tgid? tid sig = some st') :
    st'.Agrees env (execSendSpecific s tgid? tid sig name) ∧
    CellsHavePerm st'.st.fs.mem ∧ TagsBounded st'.st.rm ∧
    s.mem.KeepsFrozen (execSendSpecific s tgid? tid sig name).mem := by
  let b1 : Bool := tgid?.elim false (·.sle 0#32)
  let b3 : Bool := tgid?.elim false (· != 1#32)
  have heval' :
      (let fs := st.st.fs
       let rm := st.st.rm
       let retX0 (v : BitVec 64) : Option RelocAbortSigState :=
         some { st with st := { fs := (fs.writeReg64 Reg.x0 v).advancePC, rm := setGprTag rm Reg.x0 .concrete } }
       if tid.sle 0#32 || b1 then retX0 (-EINVAL)
       else if tid != 1#32 then
         if tid.toNat > PID_MAX_LIMIT then retX0 (-ESRCH) else none
       else if b3 then retX0 (-ESRCH)
       else if sig.slt 0#32 || sig.toNat > 64 then retX0 (-EINVAL)
       else if sig == 0#32 then retX0 0#64
       else if sig == LINUX_SIGABRT then
         if (st.sigMask &&& SIGABRT_MASK) != 0#64 then
           withForcedBV (st.sigPending ||| SIGABRT_MASK) fun pend' =>
             some {
               st := { fs := (fs.writeReg64 Reg.x0 0#64).advancePC, rm := setGprTag rm Reg.x0 .concrete }
               sigMask := st.sigMask
               sigPending := pend'
             }
         else
           some { st with st := { st.st with fs := fs.setStatus (.Signaled 6#7) } }
       else none) = some st' := by
    cases tgid? <;> exact heval
  have hspec : execSendSpecific s tgid? tid sig name =
      (if tid.sle 0#32 || b1 then (s.writeReg64 Reg.x0 (-EINVAL)).advancePC
       else if tid != 1#32 then
         if tid.toNat > PID_MAX_LIMIT then (s.writeReg64 Reg.x0 (-ESRCH)).advancePC
         else s.setStatus (.Exception s!"unmodeled {name}")
       else if b3 then (s.writeReg64 Reg.x0 (-ESRCH)).advancePC
       else if sig.slt 0#32 || sig.toNat > 64 then (s.writeReg64 Reg.x0 (-EINVAL)).advancePC
       else if sig == 0#32 then (s.writeReg64 Reg.x0 0#64).advancePC
       else if sig == LINUX_SIGABRT then
         if (s.sigMask &&& SIGABRT_MASK) != 0#64 then
           ((s.setSigPending (s.sigPending ||| SIGABRT_MASK)).writeReg64 Reg.x0 0#64).advancePC
         else
           let disp := (s.getSigAction LINUX_SIGABRT).handler
           if disp == SIG_DFL then s.setStatus (.Signaled 6#7)
           else if disp == SIG_IGN then (s.writeReg64 Reg.x0 0#64).advancePC
           else s.setStatus (.Exception s!"unmodeled {name}")
       else s.setStatus (.Exception s!"unmodeled {name}")) := by
    cases tgid? <;> rfl
  rw [hspec]; clear heval hspec
  dsimp only at heval' ⊢
  by_cases h1 : (tid.sle 0#32 || b1) = true
  · simp only [h1, ↓reduceIte, Option.some.injEq] at heval' ⊢; subst heval'
    exact abortSig_ret_x0 hag hclean htb (-EINVAL)
  simp only [Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ↓reduceIte] at heval' ⊢
  by_cases h2 : (tid != 1#32) = true
  · simp only [h2, ↓reduceIte] at heval' ⊢
    by_cases hpid : tid.toNat > PID_MAX_LIMIT
    · simp only [hpid, ↓reduceIte, Option.some.injEq] at heval' ⊢; subst heval'
      exact abortSig_ret_x0 hag hclean htb (-ESRCH)
    · simp only [hpid, ↓reduceIte] at heval'; nomatch heval'
  simp only [Bool.eq_false_iff.mpr h2, Bool.false_eq_true, ↓reduceIte] at heval' ⊢
  by_cases h3 : b3 = true
  · simp only [h3, ↓reduceIte, Option.some.injEq] at heval' ⊢; subst heval'
    exact abortSig_ret_x0 hag hclean htb (-ESRCH)
  simp only [Bool.eq_false_iff.mpr h3, Bool.false_eq_true, ↓reduceIte] at heval' ⊢
  by_cases h4 : (sig.slt 0#32 || decide (sig.toNat > 64)) = true
  · simp only [h4, ↓reduceIte, Option.some.injEq] at heval' ⊢; subst heval'
    exact abortSig_ret_x0 hag hclean htb (-EINVAL)
  simp only [Bool.eq_false_iff.mpr h4, Bool.false_eq_true, ↓reduceIte] at heval' ⊢
  by_cases h5 : (sig == 0#32) = true
  · simp only [h5, ↓reduceIte, Option.some.injEq] at heval' ⊢; subst heval'
    exact abortSig_ret_x0 hag hclean htb 0#64
  simp only [Bool.eq_false_iff.mpr h5, Bool.false_eq_true, ↓reduceIte] at heval' ⊢
  by_cases h6 : (sig == LINUX_SIGABRT) = true
  · simp only [h6, ↓reduceIte] at heval' ⊢
    rw [hag.2.1] at heval'
    by_cases hblk : ((s.sigMask &&& SIGABRT_MASK) != 0#64) = true
    · simp only [hblk, ↓reduceIte, withForcedBV_eq, Option.some.injEq] at heval' ⊢; subst heval'
      have hag' := relocAgrees_advancePC
        (relocAgrees_writeX0_concrete (relocAgrees_setSigPending hag.1 (s.sigPending ||| SIGABRT_MASK)) 0#64)
      dsimp only at hag'
      refine ⟨⟨hag', rfl, congrArg (· ||| SIGABRT_MASK) hag.2.2.1, hag.2.2.2⟩, ?_,
        tagsBounded_setGprTag htb Reg.x0 (regTagBounded_concrete _), keepsFrozen_refl_mem _⟩
      rw [advancePC_mem, writeReg64_mem]; exact hclean
    · simp only [Bool.eq_false_iff.mpr hblk, Bool.false_eq_true, ↓reduceIte,
        Option.some.injEq] at heval' ⊢; subst heval'
      have hdisp : (s.getSigAction LINUX_SIGABRT).handler = SIG_DFL := by
        have ha := hag.2.2.2
        simp [Arm64.CpuState.getSigAction, Arm64.CpuState.sigActions, SIG_DFL] at ha ⊢
        simp [ha]
      simp only [hdisp, beq_self_eq_true, ↓reduceIte]
      have hag' := relocAgrees_setStatus hag.1 (.Signaled 6#7)
      refine ⟨⟨hag', rfl, hag.2.2.1, hag.2.2.2⟩, ?_, htb, keepsFrozen_refl_mem _⟩
      rw [setStatus_mem]; exact hclean
  · simp only [Bool.eq_false_iff.mpr h6, Bool.false_eq_true, ↓reduceIte] at heval'; nomatch heval'

/-- Soundness of `relocExecTkill` against `Arm64.execTkill`. -/
theorem relocExecTkill_sound
    {st st' : RelocAbortSigState} {env : Nat → BitVec 64} {s : State}
    (hag : st.Agrees env s) (hclean : CellsHavePerm st.st.fs.mem) (htb : TagsBounded st.st.rm)
    (heval : relocExecTkill st = some st') :
    st'.Agrees env (execTkill s) ∧ CellsHavePerm st'.st.fs.mem ∧ TagsBounded st'.st.rm ∧
      s.mem.KeepsFrozen (execTkill s).mem := by
  unfold relocExecTkill at heval
  by_cases ht : (getGprTag st.st.rm Reg.x0 != .concrete ||
      getGprTag st.st.rm Reg.x1 != .concrete) = true
  · simp only [ht, ↓reduceIte] at heval; nomatch heval
  simp only [Bool.eq_false_iff.mpr ht, Bool.false_eq_true, ↓reduceIte] at heval
  have hx0c : getGprTag st.st.rm Reg.x0 = .concrete := by
    cases h : getGprTag st.st.rm Reg.x0 <;> simp [h] at ht ⊢
  have hx1c : getGprTag st.st.rm Reg.x1 = .concrete := by
    cases h : getGprTag st.st.rm Reg.x1 <;> simp [h] at ht ⊢
  rw [← readReg32_concrete hag.1 hx0c, ← readReg32_concrete hag.1 hx1c] at heval
  exact relocExecSendSpecific_sound hag hclean htb heval

/-- Soundness of `relocExecTgkill` against `Arm64.execTgkill`. -/
theorem relocExecTgkill_sound
    {st st' : RelocAbortSigState} {env : Nat → BitVec 64} {s : State}
    (hag : st.Agrees env s) (hclean : CellsHavePerm st.st.fs.mem) (htb : TagsBounded st.st.rm)
    (heval : relocExecTgkill st = some st') :
    st'.Agrees env (execTgkill s) ∧ CellsHavePerm st'.st.fs.mem ∧ TagsBounded st'.st.rm ∧
      s.mem.KeepsFrozen (execTgkill s).mem := by
  unfold relocExecTgkill at heval
  by_cases ht : (getGprTag st.st.rm Reg.x0 != .concrete || getGprTag st.st.rm Reg.x1 != .concrete ||
      getGprTag st.st.rm Reg.x2 != .concrete) = true
  · simp only [ht, ↓reduceIte] at heval; nomatch heval
  simp only [Bool.eq_false_iff.mpr ht, Bool.false_eq_true, ↓reduceIte] at heval
  have hx0c : getGprTag st.st.rm Reg.x0 = .concrete := by
    cases h : getGprTag st.st.rm Reg.x0 <;> simp [h] at ht ⊢
  have hx1c : getGprTag st.st.rm Reg.x1 = .concrete := by
    cases h : getGprTag st.st.rm Reg.x1 <;> simp [h] at ht ⊢
  have hx2c : getGprTag st.st.rm Reg.x2 = .concrete := by
    cases h : getGprTag st.st.rm Reg.x2 <;> simp [h] at ht ⊢
  rw [← readReg32_concrete hag.1 hx0c, ← readReg32_concrete hag.1 hx1c,
    ← readReg32_concrete hag.1 hx2c] at heval
  exact relocExecSendSpecific_sound hag hclean htb heval

/-- Soundness of `relocExecRtSigprocmask` against `Arm64.execRtSigprocmask`. -/
theorem relocExecRtSigprocmask_sound
    {st st' : RelocAbortSigState} {env : Nat → BitVec 64} {s : State}
    (hag : st.Agrees env s) (hclean : CellsHavePerm st.st.fs.mem) (htb : TagsBounded st.st.rm)
    (heval : relocExecRtSigprocmask st = some st') :
    st'.Agrees env (execRtSigprocmask s) ∧ CellsHavePerm st'.st.fs.mem ∧ TagsBounded st'.st.rm ∧
      s.mem.KeepsFrozen (execRtSigprocmask s).mem := by
  unfold relocExecRtSigprocmask at heval
  unfold execRtSigprocmask
  dsimp only at heval ⊢
  by_cases ht : (getGprTag st.st.rm Reg.x0 != .concrete || getGprTag st.st.rm Reg.x1 != .concrete ||
      getGprTag st.st.rm Reg.x2 != .concrete || getGprTag st.st.rm Reg.x3 != .concrete) = true
  · simp only [ht, ↓reduceIte] at heval; nomatch heval
  simp only [Bool.eq_false_iff.mpr ht, Bool.false_eq_true, ↓reduceIte] at heval
  have hx0c : getGprTag st.st.rm Reg.x0 = .concrete := by
    cases h : getGprTag st.st.rm Reg.x0 <;> simp [h] at ht ⊢
  have hx1c : getGprTag st.st.rm Reg.x1 = .concrete := by
    cases h : getGprTag st.st.rm Reg.x1 <;> simp [h] at ht ⊢
  have hx2c : getGprTag st.st.rm Reg.x2 = .concrete := by
    cases h : getGprTag st.st.rm Reg.x2 <;> simp [h] at ht ⊢
  have hx3c : getGprTag st.st.rm Reg.x3 = .concrete := by
    cases h : getGprTag st.st.rm Reg.x3 <;> simp [h] at ht ⊢
  rw [← readReg32_concrete hag.1 hx0c, ← readReg64_concrete hag.1 hx1c,
    ← readReg64_concrete hag.1 hx2c, ← readReg64_concrete hag.1 hx3c] at heval
  set how := s.readReg32 Reg.x0
  set set := s.readReg64 Reg.x1
  set oldset := s.readReg64 Reg.x2
  set sigsetsize := s.readReg64 Reg.x3
  have hbase_lt : BASE_VA_LIMIT < 2 ^ 64 := by decide
  by_cases hsz : (sigsetsize != 8#64) = true
  · simp only [hsz, ↓reduceIte, Option.some.injEq] at heval ⊢; subst heval
    exact abortSig_ret_x0 hag hclean htb (-EINVAL)
  simp only [Bool.eq_false_iff.mpr hsz, Bool.false_eq_true, ↓reduceIte] at heval ⊢
  by_cases hslim : (set != 0#64 && !decide (set.toNat + 8 ≤ BASE_VA_LIMIT)) = true
  · simp only [hslim, ↓reduceIte] at heval; nomatch heval
  simp only [Bool.eq_false_iff.mpr hslim, Bool.false_eq_true, ↓reduceIte] at heval
  have hswrap : (set != 0#64 && !decide (set.toNat + 8 ≤ 2 ^ 64)) = false := by
    cases hne : (set != 0#64)
    · rfl
    · have hle : set.toNat + 8 ≤ BASE_VA_LIMIT := Classical.byContradiction fun hlt =>
        hslim (by simp [hne, hlt])
      simp [show set.toNat + 8 ≤ 2 ^ 64 by omega]
  simp only [hswrap, Bool.false_eq_true, ↓reduceIte]
  by_cases hsp : (set != 0#64 && !st.st.fs.mem.allPerm (·.r) set 8) = true
  · simp only [hsp, ↓reduceIte] at heval
    by_cases hnd : (!st.st.rm.regions.all (!·.live)) = true
    · simp only [hnd, ↓reduceIte] at heval; nomatch heval
    simp only [Bool.eq_false_iff.mpr hnd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at heval
    subst heval
    have hdead : st.st.rm.regions.all (!·.live) = true := by
      cases h : st.st.rm.regions.all (!·.live) <;> simp [h] at hnd ⊢
    have hap_eq : st.st.fs.mem.allPerm (·.r) set 8 = s.mem.allPerm (·.r) set 8 := by
      rw [FastMem.allPerm_eq (fmToMemory_agrees st.st.fs.mem)]
      exact allPerm_eq_of_range fun k _ =>
        (perm_eq_of_cellAgrees (cellAgrees_of_all_dead hag.1 hdead _)).1
    rw [hap_eq] at hsp
    simp only [hsp, ↓reduceIte]
    exact abortSig_ret_x0 hag hclean htb EFAULT_RET
  simp only [Bool.eq_false_iff.mpr hsp, Bool.false_eq_true, ↓reduceIte] at heval
  by_cases hcr : (set != 0#64 && !st.st.fs.mem.canRead set 8) = true
  · simp only [hcr, ↓reduceIte] at heval; nomatch heval
  simp only [Bool.eq_false_iff.mpr hcr, Bool.false_eq_true, ↓reduceIte] at heval
  have hscr : set ≠ 0#64 → st.st.fs.mem.canRead set 8 = true ∧ set.toNat + 8 ≤ BASE_VA_LIMIT ∧
      s.mem.canRead set 8 = true ∧ s.mem.allPerm (·.r) set 8 = true := by
    intro hne
    have hneb : (set != 0#64) = true := bne_iff_ne.mpr hne
    have hle : set.toNat + 8 ≤ BASE_VA_LIMIT := Classical.byContradiction fun hlt =>
      hslim (by simp [hneb, hlt])
    have hfcr : st.st.fs.mem.canRead set 8 = true := by
      cases hc : st.st.fs.mem.canRead set 8
      · exfalso; exact hcr (by simp [hneb, hc])
      · rfl
    have hsc := (canRead_base_of_fast hag.1 hle hfcr).1
    have hsap : s.mem.allPerm (·.r) set 8 = true := by
      unfold Mem.canRead at hsc; exact (Bool.and_eq_true _ _ |>.mp hsc).1
    exact ⟨hfcr, hle, hsc, hsap⟩
  have hsap_f : (set != 0#64 && !s.mem.allPerm (·.r) set 8) = false := by
    by_cases h0 : set = 0#64
    · simp [h0]
    · simp [(hscr h0).2.2.2]
  have hscr_f : (set != 0#64 && !s.mem.canRead set 8) = false := by
    by_cases h0 : set = 0#64
    · simp [h0]
    · simp [(hscr h0).2.2.1]
  simp only [hsap_f, hscr_f, Bool.false_eq_true, ↓reduceIte]
  by_cases hhow : (set != 0#64 && how != 0#32 && how != 1#32 && how != 2#32) = true
  · simp only [hhow, ↓reduceIte, Option.some.injEq] at heval ⊢; subst heval
    exact abortSig_ret_x0 hag hclean htb (-EINVAL)
  simp only [Bool.eq_false_iff.mpr hhow, Bool.false_eq_true, ↓reduceIte] at heval ⊢
  by_cases hconc : (set != 0#64 && !allConcreteMemTags st.st.rm.memTags set 8) = true
  · simp only [hconc, ↓reduceIte] at heval; nomatch heval
  simp only [Bool.eq_false_iff.mpr hconc, Bool.false_eq_true, ↓reduceIte] at heval
  set newMask : BitVec 64 :=
    if set == 0#64 then s.sigMask
    else
      let m := s.mem.read64 set
      (if how == 0#32 then s.sigMask ||| m
       else if how == 1#32 then s.sigMask &&& ~~~m
       else m) &&& ~~~SIG_UNBLOCKABLE_MASK
  have hmask_eq :
      (if set == 0#64 then st.sigMask
       else
         let m := st.st.fs.mem.read64 set
         (if how == 0#32 then st.sigMask ||| m
          else if how == 1#32 then st.sigMask &&& ~~~m
          else m) &&& ~~~SIG_UNBLOCKABLE_MASK) = newMask := by
    dsimp only [newMask]; rw [hag.2.1]
    by_cases h0 : set = 0#64
    · simp [h0]
    · have h0f : (set == 0#64) = false := beq_eq_false_iff_ne.mpr h0
      have hneb : (set != 0#64) = true := bne_iff_ne.mpr h0
      have hct : allConcreteMemTags st.st.rm.memTags set 8 = true := by
        cases hc : allConcreteMemTags st.st.rm.memTags set 8
        · exfalso; exact hconc (by simp [hneb, hc])
        · rfl
      have h64 := read64_base_eq hag.1 (hscr h0).2.1 (hscr h0).1 hct
      simp only [h0f, Bool.false_eq_true, ↓reduceIte, h64]
  simp only [withForcedBV_eq, hmask_eq] at heval
  set s1 : State :=
    if set == 0#64 then s
    else
      let m := s.mem.read64 set
      s.setSigMask
        ((if how == 0#32 then s.sigMask ||| m
          else if how == 1#32 then s.sigMask &&& ~~~m
          else m) &&& ~~~SIG_UNBLOCKABLE_MASK)
  have hs1_ag : RelocAgrees st.st env s1 := by
    dsimp only [s1]; split
    · exact hag.1
    · exact relocAgrees_setSigMask hag.1 _
  have hs1_mem : s1.mem = s.mem := by dsimp only [s1]; split <;> rfl
  have hs1_mask : s1.sigMask = newMask := by dsimp only [s1, newMask]; split <;> rfl
  have hs1_pend : s1.sigPending = s.sigPending := by dsimp only [s1]; split <;> rfl
  have hs1_acts : s1.sigActions = fun _ => {} := by
    dsimp only [s1]; split <;> exact hag.2.2.2
  set s2 : State :=
    if oldset == 0#64 then (s1.writeReg64 Reg.x0 0#64).advancePC
    else if !decide (oldset.toNat + 8 ≤ 2 ^ 64) || !s1.mem.canWrite oldset 8 then
      (s1.writeReg64 Reg.x0 EFAULT_RET).advancePC
    else ((s1.setMem (s1.mem.writeBytes oldset (leBytes64 s.sigMask))).writeReg64 Reg.x0 0#64).advancePC
  have hstep2 : ∃ st2,
      (if oldset == 0#64 then
        some { fs := (st.st.fs.writeReg64 Reg.x0 0#64).advancePC,
               rm := setGprTag st.st.rm Reg.x0 .concrete }
       else if !decide (oldset.toNat + 8 ≤ BASE_VA_LIMIT) then none
       else if !st.st.fs.mem.canWrite oldset 8 then
         if !st.st.rm.regions.all (!·.live) then none
         else some { fs := (st.st.fs.writeReg64 Reg.x0 EFAULT_RET).advancePC,
                     rm := setGprTag st.st.rm Reg.x0 .concrete }
       else
         some {
           fs := ((st.st.fs.setMem (st.st.fs.mem.writeBytes oldset (leBytes64 st.sigMask))).writeReg64
             Reg.x0 0#64).advancePC
           rm := setGprTag { st.st.rm with memTags := clearMemTagsLoop st.st.rm.memTags oldset 8 }
             Reg.x0 .concrete
         }) = some st2 ∧
      RelocAgrees st2 env s2 ∧ CellsHavePerm st2.fs.mem ∧ TagsBounded st2.rm ∧
      s.mem.KeepsFrozen s2.mem ∧ s2.sigMask = newMask ∧ s2.sigPending = s.sigPending ∧
      s2.sigActions = fun _ => {} := by
    dsimp only [s2]
    by_cases ho0 : (oldset == 0#64) = true
    · simp only [ho0, ↓reduceIte]
      have hag2 := relocAgrees_advancePC (relocAgrees_writeX0_concrete hs1_ag 0#64)
      dsimp only at hag2
      refine ⟨_, rfl, hag2, by rw [advancePC_mem, writeReg64_mem]; exact hclean,
        tagsBounded_setGprTag htb Reg.x0 (regTagBounded_concrete _), ?_,
        hs1_mask, hs1_pend, hs1_acts⟩
      rw [show ((s1.writeReg64 Reg.x0 0#64).advancePC).mem = s.mem from hs1_mem]
      exact keepsFrozen_refl_mem s.mem
    simp only [Bool.eq_false_iff.mpr ho0, Bool.false_eq_true, ↓reduceIte] at heval ⊢
    by_cases holim : (!decide (oldset.toNat + 8 ≤ BASE_VA_LIMIT)) = true
    · simp only [holim, ↓reduceIte] at heval; nomatch heval
    simp only [Bool.eq_false_iff.mpr holim, Bool.false_eq_true, ↓reduceIte] at heval ⊢
    have hole : oldset.toNat + 8 ≤ BASE_VA_LIMIT := Classical.byContradiction fun hlt =>
      holim (by simp [hlt])
    have howrap : decide (oldset.toNat + 8 ≤ 2 ^ 64) = true :=
      decide_eq_true (by omega)
    by_cases hcw : (!st.st.fs.mem.canWrite oldset 8) = true
    · simp only [hcw, ↓reduceIte] at heval ⊢
      by_cases hnd : (!st.st.rm.regions.all (!·.live)) = true
      · simp only [hnd, ↓reduceIte] at heval; nomatch heval
      simp only [Bool.eq_false_iff.mpr hnd, Bool.false_eq_true, ↓reduceIte]
      have hdead : st.st.rm.regions.all (!·.live) = true := by
        cases h : st.st.rm.regions.all (!·.live) <;> simp [h] at hnd ⊢
      have hcw_eq : st.st.fs.mem.canWrite oldset 8 = s1.mem.canWrite oldset 8 := by
        rw [hs1_mem, FastMem.canWrite_eq (fmToMemory_agrees st.st.fs.mem)]
        exact allPerm_eq_of_range fun k _ =>
          (perm_eq_of_cellAgrees (cellAgrees_of_all_dead hag.1 hdead _)).1
      rw [hcw_eq] at hcw
      simp only [howrap, Bool.not_true, Bool.false_or, hcw, ↓reduceIte]
      have hag2 := relocAgrees_advancePC (relocAgrees_writeX0_concrete hs1_ag EFAULT_RET)
      dsimp only at hag2
      refine ⟨_, rfl, hag2, by rw [advancePC_mem, writeReg64_mem]; exact hclean,
        tagsBounded_setGprTag htb Reg.x0 (regTagBounded_concrete _), ?_,
        hs1_mask, hs1_pend, hs1_acts⟩
      rw [show ((s1.writeReg64 Reg.x0 EFAULT_RET).advancePC).mem = s.mem from hs1_mem]
      exact keepsFrozen_refl_mem s.mem
    · simp only [Bool.eq_false_iff.mpr hcw, Bool.false_eq_true, ↓reduceIte]
      have hfcw : st.st.fs.mem.canWrite oldset 8 = true := by
        cases h : st.st.fs.mem.canWrite oldset 8 <;> simp [h] at hcw ⊢
      have hlen : (leBytes64 s.sigMask).length = 8 := rfl
      obtain ⟨hscw, hwb, hkf⟩ := relocAgrees_writeBytes_base hs1_ag (bs := leBytes64 s.sigMask)
        (by rw [hlen]; exact hole) (by rw [hlen]; exact hfcw)
      rw [hlen] at hscw hwb
      simp only [howrap, Bool.not_true, Bool.false_or, hscw, Bool.false_eq_true, ↓reduceIte]
      have hag2 := relocAgrees_advancePC (relocAgrees_writeX0_concrete hwb 0#64)
      dsimp only at hag2
      refine ⟨_, rfl, ?_, ?_,
        tagsBounded_setGprTag (tagsBounded_clearMemTagsLoop htb (by omega)) Reg.x0
          (regTagBounded_concrete _),
        ?_, hs1_mask, hs1_pend, hs1_acts⟩
      · rw [hag.2.1]; exact hag2
      · rw [advancePC_mem, writeReg64_mem, setMem_mem]
        have hlen' : (leBytes64 st.sigMask).length = 8 := rfl
        exact cellsHavePerm_writeBytes hclean (by rw [hlen']; omega) (by rw [hlen']; exact hfcw)
      · rw [show (((s1.setMem (s1.mem.writeBytes oldset (leBytes64 s.sigMask))).writeReg64
            Reg.x0 0#64).advancePC).mem = s1.mem.writeBytes oldset (leBytes64 s.sigMask) from rfl]
        rw [← hs1_mem]; exact hkf
  obtain ⟨st2, hst2_eq, hag2, hclean2, htb2, hkf2, hmask2, hpend2, hacts2⟩ := hstep2
  rw [hst2_eq] at heval; dsimp only at heval
  have hdeliv : st.sigPending &&& ~~~newMask = s2.sigPending &&& ~~~s2.sigMask := by
    rw [hag.2.2.1, hpend2, hmask2]
  rw [hdeliv] at heval
  by_cases hd0 : (s2.sigPending &&& ~~~s2.sigMask == 0#64) = true
  · simp only [hd0, ↓reduceIte, Option.some.injEq] at heval ⊢; subst heval
    exact ⟨⟨hag2, hmask2.symm, hag.2.2.1.trans hpend2.symm, hacts2⟩, hclean2, htb2, hkf2⟩
  simp only [Bool.eq_false_iff.mpr hd0, Bool.false_eq_true, ↓reduceIte] at heval ⊢
  by_cases hda : (s2.sigPending &&& ~~~s2.sigMask == SIGABRT_MASK) = true
  · simp only [hda, ↓reduceIte, Option.some.injEq] at heval ⊢; subst heval
    have hdisp : ((s2.setSigPending (s2.sigPending &&& ~~~SIGABRT_MASK)).getSigAction
        LINUX_SIGABRT).handler = SIG_DFL := by
      simp [Arm64.CpuState.getSigAction, Arm64.CpuState.setSigPending, Arm64.CpuState.sigActions,
        SIG_DFL] at hacts2 ⊢
      simp [hacts2]
    simp only [hdisp, beq_self_eq_true, ↓reduceIte]
    have hag3 := relocAgrees_setStatus
      (relocAgrees_setSigPending hag2 (s2.sigPending &&& ~~~SIGABRT_MASK)) (.Signaled 6#7)
    refine ⟨⟨hag3, hmask2.symm, congrArg (· &&& ~~~SIGABRT_MASK) (hag.2.2.1.trans hpend2.symm),
      hacts2⟩, ?_, htb2, hkf2⟩
    rw [setStatus_mem]; exact hclean2
  · simp only [Bool.eq_false_iff.mpr hda, Bool.false_eq_true, ↓reduceIte] at heval; nomatch heval

end

end BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallAbort
