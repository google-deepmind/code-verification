/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import BugInjection.Proofs.Spec.CliExec.RadixMemAux
public import BugInjection.Proofs.Spec.CliExec.RadixMem
public import BugInjection.Proofs.Spec.CliExec.FastState
public import BugInjection.Proofs.Spec.CliExec.FastEvalScalar
public import BugInjection.Proofs.Spec.CliExec.PlacedExecCore
public import BugInjection.Proofs.Spec.CliExec.PlacedExecBatched
public import BugInjection.Proofs.Spec.CliExec.ElfFullSpecPlacedCore

/-!
# Spec-Free LSE/RCpc Atomic and Native `SIGABRT` Evaluators (`FastEvalAbortCore`)

Pure `Arm64`-only executable definitions and chunk runners split out of `FastEvalAbort` so
generated LSE/RCpc `Call*/C*.lean` chunks and `CkptDump` tools depend on zero
`LibsignalBinary.Specifications.*` modules. Soundness proofs and `cliRunElf` bridges live in
`FastEvalAbort`.
-/

namespace Symbolic.BugInjection.Proofs.CliExec.FastEvalAbortCore

public section

set_option autoImplicit false

open Arm64 (
  AtomicOp EFAULT_RET EINVAL ESRCH Instr LINUX_SIGABRT MemWidth PID_MAX_LIMIT Reg SIGABRT_MASK
  SIG_UNBLOCKABLE_MASK SYS_RT_SIGPROCMASK SYS_TGKILL SYS_TKILL State Width evalAtomicOp leBytes64
)
open Arm64.Process (ProcessInputs)
open Symbolic.BugInjection.Proofs.CliExec.RadixMemAux (
  BinTree btGet withForcedBV withForcedBinTree
)
open Symbolic.BugInjection.Proofs.CliExec.FastState (FastState)
open Symbolic.BugInjection.Proofs.CliExec.FastEvalScalar (fastCheckRegSPAligned)
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecCore (
  FastProgPlaced FastReachablePlacedCore StepEntryPlaced btSetStepPlaced checkFastAborted
  checkFastExited checkFastExited0 fastEvalInstPlaced fastRunChunkCachedPlacedCore
  fastRunChunkCachedPlacedCore_eq initFastStateFromBasePlacedProcess lookupStepEntryPlaced
  progPlacedDepth progPlacedWordBound
)
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecBatched (
  fastEvalInstPlacedB fastEvalInstPlaced_eq_batched
)
open Symbolic.BugInjection.Proofs.CliExec.ElfFullSpecPlacedCore (
  ElfFullSpecPlaced MkCkpt ckptInit headerElfOfFullPlaced prebuiltOfFullPlaced
  runElfChunkPlacedRHS
)

/-! ## 1. Pure `FastState` Evaluators for the 5 LSE/RCpc Atomic Opcodes -/

/-- Evaluator for `Instr.cas` (`CAS{A}{L}{B,H}`) on `FastState`, matching `execInstWithSvc`. -/
@[expose] def fastExecCas (sz : MemWidth) (rs rn rt : Reg) (fs : FastState) : Option FastState :=
  if !fastCheckRegSPAligned fs rn then
    none
  else
    let ea := fs.readReg64 rn
    if !sz.isAligned ea then
      none
    else if !(fs.mem.canRead ea sz.bytes && fs.mem.canWrite ea sz.bytes) then
      none
    else
      let w : Width := match sz with | .X64 => .W64 | _ => .W32
      let old := fs.mem.readSized sz false ea
      let rsv := fs.readReg64 rs
      let expected : BitVec 64 :=
        match sz with
        | .B8 => (rsv.truncate 8).zeroExtend 64
        | .H16 => (rsv.truncate 16).zeroExtend 64
        | .W32 => (rsv.truncate 32).zeroExtend 64
        | .X64 => rsv
      let fs1 :=
        if old == expected then fs.setMem (fs.mem.writeSized sz ea (fs.readReg64 rt)) else fs
      some (fs1.writeReg w rs old).advancePC

/-- Evaluator for `Instr.casp` (`CASP{A}{L}`) on `FastState`, matching `execInstWithSvc`. -/
@[expose] def fastExecCasp (sz : MemWidth) (rs rs2 rn rt rt2 : Reg) (fs : FastState) :
    Option FastState :=
  if !fastCheckRegSPAligned fs rn then
    none
  else
    let ea := fs.readReg64 rn
    let step : BitVec 64 := BitVec.ofNat 64 sz.bytes
    if (ea &&& (step + step - 1#64)) != 0#64 then
      none
    else if !(fs.mem.canRead ea (2 * sz.bytes) && fs.mem.canWrite ea (2 * sz.bytes)) then
      none
    else
      let w : Width := match sz with | .X64 => .W64 | _ => .W32
      let old1 := fs.mem.readSized sz false ea
      let old2 := fs.mem.readSized sz false (ea + step)
      let cmp := old1 == (fs.readReg w rs) && old2 == (fs.readReg w rs2)
      let fs1 :=
        if cmp then
          fs.setMem ((fs.mem.writeSized sz ea (fs.readReg64 rt)).writeSized sz (ea + step)
            (fs.readReg64 rt2))
        else fs
      some ((fs1.writeReg w rs old1).writeReg w rs2 old2).advancePC

/-- Evaluator for `Instr.atomicRmw` (`LD<op>*`, `ST<op>*`, `SWP*`) on `FastState`, matching
`execInstWithSvc`. -/
@[expose] def fastExecAtomicRmw (op : AtomicOp) (sz : MemWidth) (rs rn rt : Reg)
    (fs : FastState) : Option FastState :=
  if !fastCheckRegSPAligned fs rn then
    none
  else
    let ea := fs.readReg64 rn
    if !sz.isAligned ea then
      none
    else if !(fs.mem.canRead ea sz.bytes && fs.mem.canWrite ea sz.bytes) then
      none
    else
      let w : Width := match sz with | .X64 => .W64 | _ => .W32
      let old := fs.mem.readSized sz false ea
      let new := evalAtomicOp op sz old (fs.readReg64 rs)
      some ((fs.setMem (fs.mem.writeSized sz ea new)).writeReg w rt old).advancePC

/-- Evaluator for `Instr.ldapr` (`LDAPR*`) on `FastState`, matching `execInstWithSvc`. -/
@[expose] def fastExecLdapr (sz : MemWidth) (rn rt : Reg) (fs : FastState) : Option FastState :=
  if !fastCheckRegSPAligned fs rn then
    none
  else
    let ea := fs.readReg64 rn
    if !sz.isAligned ea then
      none
    else if !fs.mem.canRead ea sz.bytes then
      none
    else
      let w : Width := match sz with | .X64 => .W64 | _ => .W32
      some (fs.writeReg w rt (fs.mem.readSized sz false ea)).advancePC

/-- Evaluator for `Instr.ldapurStlur` (`STLUR*` / `LDAPUR*` / `LDAPURS*`) on `FastState`,
matching `execInstWithSvc`. -/
@[expose] def fastExecLdapurStlur (sz : MemWidth) (opc : BitVec 2) (rn rt : Reg)
    (offset : BitVec 64) (fs : FastState) : Option FastState :=
  if !fastCheckRegSPAligned fs rn then
    none
  else
    let ea := fs.readReg64 rn + offset
    if !sz.isAligned ea then
      none
    else if opc == 0#2 then
      if !fs.mem.canWrite ea sz.bytes then
        none
      else
        some (fs.setMem (fs.mem.writeSized sz ea (fs.readReg64 rt))).advancePC
    else if !fs.mem.canRead ea sz.bytes then
      none
    else if opc == 1#2 then
      let w : Width := match sz with | .X64 => .W64 | _ => .W32
      some (fs.writeReg w rt (fs.mem.readSized sz false ea)).advancePC
    else if opc == 2#2 then
      some (fs.writeReg .W64 rt (fs.mem.readSized sz true ea)).advancePC
    else
      some (fs.writeReg .W32 rt (fs.mem.readSized sz true ea)).advancePC

/-- LSE/RCpc-extended instruction evaluator on `FastState`, delegating all other instructions to
`PlacedExecCore.fastEvalInstPlaced`. -/
@[expose] def fastEvalInstAbort (inst : Arm64.Instr) (fs : FastState) : Option FastState :=
  match inst with
  | .casp sz _acq _rel rs rs2 rn rt rt2 => fastExecCasp sz rs rs2 rn rt rt2 fs
  | .ldapurStlur sz opc rn rt offset => fastExecLdapurStlur sz opc rn rt offset fs
  | _ => fastEvalInstPlaced inst fs

/-- Cache-line-batched counterpart of `fastEvalInstAbort`, delegating all other instructions to
`PlacedExecBatched.fastEvalInstPlacedB`. -/
@[expose] def fastEvalInstAbortB (inst : Arm64.Instr) (fs : FastState) : Option FastState :=
  match inst with
  | .casp sz _acq _rel rs rs2 rn rt rt2 => fastExecCasp sz rs rs2 rn rt rt2 fs
  | .ldapurStlur sz opc rn rt offset => fastExecLdapurStlur sz opc rn rt offset fs
  | _ => fastEvalInstPlacedB inst fs

theorem fastEvalInstAbort_eq_batched :
    fastEvalInstAbort = fastEvalInstAbortB := by
  funext inst fs
  cases inst with
  | casp _ _ _ _ _ _ _ _ => rfl
  | ldapurStlur _ _ _ _ _ => rfl
  | _ =>
    dsimp only [fastEvalInstAbort, fastEvalInstAbortB]
    exact congrFun (congrFun fastEvalInstPlaced_eq_batched _) fs

theorem fastEvalInstAbort_of_placed {inst : Arm64.Instr} {fs fs' : FastState}
    (h : fastEvalInstPlaced inst fs = some fs') :
    fastEvalInstAbort inst fs = some fs' := by
  cases inst with
  | casp _ _ _ _ _ _ _ _ => nomatch h
  | ldapurStlur _ _ _ _ _ => nomatch h
  | _ => exact h

/-! ## 2. Standard LSE-Capable Chunk Runners -/

abbrev fastRunChunkCachedPlacedLse : FastProgPlaced → Nat → FastState → Option FastState :=
  fastRunChunkCachedPlacedCore fastEvalInstAbort

abbrev fastRunChunkCachedPlacedLseB : FastProgPlaced → Nat → FastState → Option FastState :=
  fastRunChunkCachedPlacedCore fastEvalInstAbortB

theorem fastRunChunkCachedPlacedLse_eq_batched (fp : FastProgPlaced) (k : Nat) (fs : FastState) :
    fastRunChunkCachedPlacedLse fp k fs = fastRunChunkCachedPlacedLseB fp k fs := by
  unfold fastRunChunkCachedPlacedLse fastRunChunkCachedPlacedLseB
  rw [fastEvalInstAbort_eq_batched]

/-- LSE-capable counterpart of `ElfFullSpecPlacedCore.runElfChunkPlacedLHS`. -/
@[expose] def runElfChunkPlacedLseLHS (fs : ElfFullSpecPlaced) (pinputs : ProcessInputs) (k : Nat)
    (src : MkCkpt) : Option FastState :=
  let pb := prebuiltOfFullPlaced fs
  match initFastStateFromBasePlacedProcess (headerElfOfFullPlaced fs) pb pinputs with
  | none => none
  | some fs0 => fastRunChunkCachedPlacedLse pb.prog k (src pb fs0)

/-- Cache-line-batched counterpart of `runElfChunkPlacedLseLHS`. -/
@[expose] def runElfChunkPlacedLseLHSB (fs : ElfFullSpecPlaced) (pinputs : ProcessInputs) (k : Nat)
    (src : MkCkpt) : Option FastState :=
  let pb := prebuiltOfFullPlaced fs
  match initFastStateFromBasePlacedProcess (headerElfOfFullPlaced fs) pb pinputs with
  | none => none
  | some fs0 => fastRunChunkCachedPlacedLseB pb.prog k (src pb fs0)

theorem runElfChunkPlacedLseLHS_eq_batched (fs : ElfFullSpecPlaced) (pinputs : ProcessInputs)
    (k : Nat) (src : MkCkpt) :
    runElfChunkPlacedLseLHS fs pinputs k src = runElfChunkPlacedLseLHSB fs pinputs k src := by
  unfold runElfChunkPlacedLseLHS runElfChunkPlacedLseLHSB
  dsimp only
  cases initFastStateFromBasePlacedProcess (headerElfOfFullPlaced fs)
      (prebuiltOfFullPlaced fs) pinputs with
  | none => rfl
  | some fs0 => exact fastRunChunkCachedPlacedLse_eq_batched _ k _

/-- LSE-capable final `.exited 0` chunk checker. -/
@[expose] def checkElfFinalChunkPlacedExited0Lse (fs : ElfFullSpecPlaced) (pinputs : ProcessInputs)
    (k : Nat) (src : MkCkpt) (outStdout : List (BitVec 8))
    (outFiles : List (String × List (BitVec 8))) : Bool :=
  let pb := prebuiltOfFullPlaced fs
  match initFastStateFromBasePlacedProcess (headerElfOfFullPlaced fs) pb pinputs with
  | none => false
  | some fs0 =>
    match fastRunChunkCachedPlacedLse pb.prog k (src pb fs0) with
    | none => false
    | some fsf => checkFastExited0 fsf outStdout outFiles

/-- LSE-capable final `.exited code` chunk checker. -/
@[expose] def checkElfFinalChunkPlacedExitedLse (fs : ElfFullSpecPlaced) (pinputs : ProcessInputs)
    (k : Nat) (src : MkCkpt) (code : BitVec 64) (outStdout : List (BitVec 8))
    (outFiles : List (String × List (BitVec 8))) : Bool :=
  let pb := prebuiltOfFullPlaced fs
  match initFastStateFromBasePlacedProcess (headerElfOfFullPlaced fs) pb pinputs with
  | none => false
  | some fs0 =>
    match fastRunChunkCachedPlacedLse pb.prog k (src pb fs0) with
    | none => false
    | some fsf => checkFastExited fsf code outStdout outFiles

/-- LSE-capable reachability from `fs0` to `dst (prebuiltOfFullPlaced fs) fs0`. -/
@[expose] def ElfCkptReachablePlacedLse (fs : ElfFullSpecPlaced) (pinputs : ProcessInputs)
    (dst : MkCkpt) : Prop :=
  ∀ fs0 : FastState,
    initFastStateFromBasePlacedProcess (headerElfOfFullPlaced fs) (prebuiltOfFullPlaced fs) pinputs =
      some fs0 →
    FastReachablePlacedCore fastEvalInstAbort (prebuiltOfFullPlaced fs).prog fs0
      (dst (prebuiltOfFullPlaced fs) fs0)

theorem ElfCkptReachablePlacedLse.init {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs} :
    ElfCkptReachablePlacedLse fs pinputs ckptInit := by
  intro fs0 _
  exact .refl fs0

theorem ElfCkptReachablePlacedLse.step {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs}
    {src dst : MkCkpt} {k : Nat}
    (hprev : ElfCkptReachablePlacedLse fs pinputs src)
    (hchunk : runElfChunkPlacedLseLHS fs pinputs k src = runElfChunkPlacedRHS fs pinputs dst) :
    ElfCkptReachablePlacedLse fs pinputs dst := by
  intro fs0 hinit
  have h1 := hprev fs0 hinit
  unfold runElfChunkPlacedLseLHS runElfChunkPlacedRHS at hchunk
  dsimp only at hchunk
  rw [hinit] at hchunk
  dsimp only at hchunk
  exact .trans h1 (.pow2 k (fastRunChunkCachedPlacedCore_eq hchunk))

/-! ## 3. Signal-Tracking `AbortSigState` & Cached Runners for Native-`SIGABRT` Final Chunks -/

/-- `FastState` paired with the per-thread `sigMask` and `sigPending` words needed to step musl's
native `abort()` -> `raise(SIGABRT)` (`__block_app_sigs` / `tkill` / `__restore_sigs`) chain to
`.Signaled 6#7` under `Program.pureMem`. -/
structure AbortSigState where
  fs         : FastState
  sigMask    : BitVec 64 := 0#64
  sigPending : BitVec 64 := 0#64

/-- Extensional agreement of `AbortSigState` with `Arm64.State` under default signal dispositions
(`sigActions = fun _ => {}`). -/
@[expose] def AbortSigState.Agrees (st : AbortSigState) (s : State) : Prop :=
  st.fs.Agrees s ∧
  st.sigMask = s.sigMask ∧
  st.sigPending = s.sigPending ∧
  s.sigActions = fun _ => {}

/-- `SYS_RT_SIGPROCMASK` (`135`) on `AbortSigState` under default signal dispositions (`SIG_DFL`). -/
@[expose] def fastExecRtSigprocmask (st : AbortSigState) : Option AbortSigState :=
  let fs := st.fs
  let how        := fs.readReg32 Reg.x0
  let set        := fs.readReg64 Reg.x1
  let oldset     := fs.readReg64 Reg.x2
  let sigsetsize := fs.readReg64 Reg.x3
  if sigsetsize != 8#64 then
    some { st with fs := (fs.writeReg64 Reg.x0 (-EINVAL)).advancePC }
  else if set != 0#64 && !decide (set.toNat + 8 ≤ 2 ^ 64) then
    some { st with fs := (fs.writeReg64 Reg.x0 EFAULT_RET).advancePC }
  else if set != 0#64 && !fs.mem.allPerm (·.r) set 8 then
    some { st with fs := (fs.writeReg64 Reg.x0 EFAULT_RET).advancePC }
  else if set != 0#64 && !fs.mem.canRead set 8 then
    none
  else if set != 0#64 && how != 0#32 && how != 1#32 && how != 2#32 then
    some { st with fs := (fs.writeReg64 Reg.x0 (-EINVAL)).advancePC }
  else
    let oldMask := st.sigMask
    let newMask :=
      if set == 0#64 then oldMask
      else
        let m := fs.mem.read64 set
        (if how == 0#32 then oldMask ||| m
         else if how == 1#32 then oldMask &&& ~~~m
         else m) &&& ~~~SIG_UNBLOCKABLE_MASK
    withForcedBV newMask fun mask' =>
      let fs2 :=
        if oldset == 0#64 then
          (fs.writeReg64 Reg.x0 0#64).advancePC
        else if !decide (oldset.toNat + 8 ≤ 2 ^ 64) || !fs.mem.canWrite oldset 8 then
          (fs.writeReg64 Reg.x0 EFAULT_RET).advancePC
        else
          ((fs.setMem (fs.mem.writeBytes oldset (leBytes64 oldMask))).writeReg64 Reg.x0 0#64).advancePC
      let deliverable := st.sigPending &&& ~~~mask'
      if deliverable == 0#64 then
        some { fs := fs2, sigMask := mask', sigPending := st.sigPending }
      else if deliverable == SIGABRT_MASK then
        withForcedBV (st.sigPending &&& ~~~SIGABRT_MASK) fun pend' =>
          some { fs := fs2.setStatus (.Signaled 6#7), sigMask := mask', sigPending := pend' }
      else
        none

/-- `SYS_TKILL` (`130`) on `AbortSigState` under default signal dispositions (`SIG_DFL`). -/
@[expose] def fastExecTkill (st : AbortSigState) : Option AbortSigState :=
  let fs := st.fs
  let tid := fs.readReg32 Reg.x0
  let sig := fs.readReg32 Reg.x1
  if tid.sle 0#32 then
    some { st with fs := (fs.writeReg64 Reg.x0 (-EINVAL)).advancePC }
  else if tid != 1#32 then
    if tid.toNat > PID_MAX_LIMIT then
      some { st with fs := (fs.writeReg64 Reg.x0 (-ESRCH)).advancePC }
    else
      none
  else if sig.slt 0#32 || sig.toNat > 64 then
    some { st with fs := (fs.writeReg64 Reg.x0 (-EINVAL)).advancePC }
  else if sig == 0#32 then
    some { st with fs := (fs.writeReg64 Reg.x0 0#64).advancePC }
  else if sig == LINUX_SIGABRT then
    if (st.sigMask &&& SIGABRT_MASK) != 0#64 then
      withForcedBV (st.sigPending ||| SIGABRT_MASK) fun pend' =>
        some {
          fs := (fs.writeReg64 Reg.x0 0#64).advancePC
          sigMask := st.sigMask
          sigPending := pend'
        }
    else
      some { st with fs := fs.setStatus (.Signaled 6#7) }
  else
    none

/-- `SYS_TGKILL` (`131`) on `AbortSigState` under default signal dispositions (`SIG_DFL`). -/
@[expose] def fastExecTgkill (st : AbortSigState) : Option AbortSigState :=
  let fs := st.fs
  let tgid := fs.readReg32 Reg.x0
  let tid  := fs.readReg32 Reg.x1
  let sig  := fs.readReg32 Reg.x2
  if tid.sle 0#32 || tgid.sle 0#32 then
    some { st with fs := (fs.writeReg64 Reg.x0 (-EINVAL)).advancePC }
  else if tid != 1#32 then
    if tid.toNat > PID_MAX_LIMIT then
      some { st with fs := (fs.writeReg64 Reg.x0 (-ESRCH)).advancePC }
    else
      none
  else if tgid != 1#32 then
    some { st with fs := (fs.writeReg64 Reg.x0 (-ESRCH)).advancePC }
  else if sig.slt 0#32 || sig.toNat > 64 then
    some { st with fs := (fs.writeReg64 Reg.x0 (-EINVAL)).advancePC }
  else if sig == 0#32 then
    some { st with fs := (fs.writeReg64 Reg.x0 0#64).advancePC }
  else if sig == LINUX_SIGABRT then
    if (st.sigMask &&& SIGABRT_MASK) != 0#64 then
      withForcedBV (st.sigPending ||| SIGABRT_MASK) fun pend' =>
        some {
          fs := (fs.writeReg64 Reg.x0 0#64).advancePC
          sigMask := st.sigMask
          sigPending := pend'
        }
    else
      some { st with fs := fs.setStatus (.Signaled 6#7) }
  else
    none

/-- Signal-tracking instruction evaluator on `AbortSigState` extending `fastEvalInstAbort` with
`tkill` (`130`), `tgkill` (`131`), and `rt_sigprocmask` (`135`). -/
@[expose] def fastEvalInstAbortSig (inst : Instr) (st : AbortSigState) : Option AbortSigState :=
  match inst with
  | .system false 0#16 =>
    let nr := st.fs.readReg64 Reg.x8
    if nr == SYS_TKILL then fastExecTkill st
    else if nr == SYS_TGKILL then fastExecTgkill st
    else if nr == SYS_RT_SIGPROCMASK then fastExecRtSigprocmask st
    else
      match fastEvalInstAbort (.system false 0#16) st.fs with
      | some fs' => some { st with fs := fs' }
      | none => none
  | _ =>
    match fastEvalInstAbort inst st.fs with
    | some fs' => some { st with fs := fs' }
    | none => none

/-- Cache-line-batched counterpart of `fastEvalInstAbortSig`. -/
@[expose] def fastEvalInstAbortSigB (inst : Instr) (st : AbortSigState) : Option AbortSigState :=
  match inst with
  | .system false 0#16 =>
    let nr := st.fs.readReg64 Reg.x8
    if nr == SYS_TKILL then fastExecTkill st
    else if nr == SYS_TGKILL then fastExecTgkill st
    else if nr == SYS_RT_SIGPROCMASK then fastExecRtSigprocmask st
    else
      match fastEvalInstAbortB (.system false 0#16) st.fs with
      | some fs' => some { st with fs := fs' }
      | none => none
  | _ =>
    match fastEvalInstAbortB inst st.fs with
    | some fs' => some { st with fs := fs' }
    | none => none

theorem fastEvalInstAbortSig_eq_batched :
    fastEvalInstAbortSig = fastEvalInstAbortSigB := by
  funext inst st
  unfold fastEvalInstAbortSig fastEvalInstAbortSigB
  rw [fastEvalInstAbort_eq_batched]

/-- Single-step runner on `AbortSigState` populating instruction cache `ic`. -/
@[expose] def fastStepCachedPlacedAbortSig
    (evalS : Instr → AbortSigState → Option AbortSigState)
    (fp : FastProgPlaced) (ic : BinTree StepEntryPlaced) (st : AbortSigState) :
    Option (BinTree StepEntryPlaced × AbortSigState) :=
  match st.fs.status with
  | .Running =>
    let va := st.fs.pc.toNat
    if Nat.beq (Nat.mod va 4) 0 && Nat.blt (Nat.div va 4) progPlacedWordBound then
      let idx := Nat.div va 4
      match btGet progPlacedDepth ic idx with
      | some (.instr inst) =>
        match evalS inst st with
        | some st' => some (ic, st')
        | none => none
      | some .unmapped => none
      | none =>
        let e := lookupStepEntryPlaced fp idx
        withForcedBinTree (btSetStepPlaced ic idx e) fun ic' =>
          match e with
          | .instr inst =>
            match evalS inst st with
            | some st' => some (ic', st')
            | none => none
          | .unmapped => none
    else
      none
  | _ => none

/-- Execute up to `2 ^ k` steps on `AbortSigState` by recursive doubling, populating `ic`. -/
@[expose] def fastRunPow2CachedPlacedAbortSig
    (evalS : Instr → AbortSigState → Option AbortSigState) (fp : FastProgPlaced) :
    Nat → BinTree StepEntryPlaced → AbortSigState → Option (BinTree StepEntryPlaced × AbortSigState)
  | 0, ic, st =>
    match st.fs.status with
    | .Running => fastStepCachedPlacedAbortSig evalS fp ic st
    | _ => some (ic, st)
  | k + 1, ic, st =>
    match st.fs.status with
    | .Running =>
      match fastRunPow2CachedPlacedAbortSig evalS fp k ic st with
      | some (ic1, st1) => fastRunPow2CachedPlacedAbortSig evalS fp k ic1 st1
      | none => none
    | _ => some (ic, st)

/-- Final `.aborted` (empty-stdout `SIGABRT`) chunk checker using `fastEvalInstAbortSig`. -/
@[expose] def checkElfFinalChunkPlacedAbortedLse (fs : ElfFullSpecPlaced) (pinputs : ProcessInputs)
    (k : Nat) (src : MkCkpt) : Bool :=
  let pb := prebuiltOfFullPlaced fs
  match initFastStateFromBasePlacedProcess (headerElfOfFullPlaced fs) pb pinputs with
  | none => false
  | some fs0 =>
    match fastRunPow2CachedPlacedAbortSig fastEvalInstAbortSig pb.prog k .empty
        { fs := src pb fs0, sigMask := 0#64, sigPending := 0#64 } with
    | none => false
    | some (_, stf) => checkFastAborted stf.fs

end

end Symbolic.BugInjection.Proofs.CliExec.FastEvalAbortCore
