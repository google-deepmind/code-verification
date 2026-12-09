/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.CliExec.FastState
public import BugInjection.Proofs.Spec.CliExec.FastEvalAlu

/-!
# Closure-Free Scalar, Load/Store, System-Register, and `fastEvalScalar` Evaluator

GPR and SIMD load/store, `dc zva`, system-register, `brk`/`svc`, and top-level `fastEvalScalar`
instruction evaluators over `FastState` with `InstStepDet` / `execInstPure` soundness (`fastEvalScalar_sound`).
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.CliExec.FastEvalScalar

open Arm64 Arm64.Mem
open Symbolic.BugInjection.Proofs.CliExec.RadixMemAux
open Symbolic.BugInjection.Proofs.CliExec.RadixMem
open Symbolic.BugInjection.Proofs.CliExec.FastState

/-- Unique post-state relation for executing decoded instruction `inst` from `s` under `prog`:
`execInstPure inst s` for non-`SVC #0` instructions, and a unique `evalSvcRel prog.svc`
successor for `SVC #0` (`.system false 0#16`). -/
def InstStepDet (prog : Program) (inst : Instr) (s s' : State) : Prop :=
  if inst = .system false 0#16 then
    ∀ s'', evalSvcRel prog.svc s s'' ↔ s'' = s'
  else
    s' = execInstPure inst s

theorem InstStepDet.of_pure {prog : Program} {inst : Instr} {s : State}
    (hnot : inst ≠ .system false 0#16) :
    InstStepDet prog inst s (execInstPure inst s) := by
  simp [InstStepDet, hnot]

theorem InstStepDet.of_svc_det {prog : Program} {s s' : State}
    (hdet : ∀ s'', evalSvcRel prog.svc s s'' ↔ s'' = s') :
    InstStepDet prog (.system false 0#16) s s' := by
  simpa [InstStepDet] using hdet

theorem evalSvcRel_iff_of_det {svc : Syscall.SyscallRel} {s sRaw0 : State}
    (h : ∀ sRaw, svc s sRaw ↔ sRaw = sRaw0) (s'' : State) :
    evalSvcRel svc s s'' ↔ s'' = wrapSvcState s sRaw0 := by
  constructor
  · rintro ⟨sRaw, hsvc, rfl⟩; rw [(h sRaw).mp hsvc]
  · rintro rfl; exact ⟨sRaw0, (h sRaw0).mpr rfl, rfl⟩

def fastExecLdr (w : Width) (size : MemWidth) (signed : Bool) (rt : Reg) (addr : AddrMode)
    (fs : FastState) : Option FastState :=
  if !fastCheckAddrSPAligned fs addr then
    none
  else
    let (ea, wb) := fastEvalAddrMode fs addr
    if !fs.mem.canRead ea size.bytes then
      none
    else
      let val := fs.mem.readSized size signed ea
      let fs1 := applyWriteback fs wb
      some (fs1.writeReg w rt val).advancePC

theorem fastExecLdr_sound {fs fs' : FastState} {s : State} (h : fs.Agrees s)
    {w : Width} {size : MemWidth} {signed : Bool} {rt : Reg} {addr : AddrMode}
    (heval : fastExecLdr w size signed rt addr fs = some fs') :
    fs'.Agrees (execLdr w size signed rt addr s) := by
  unfold fastExecLdr at heval
  rw [fastCheckAddrSPAligned_eq h, fastEvalAddrMode_eq h] at heval
  unfold execLdr
  cases hsp : checkAddrSPAligned s addr
  · simp [hsp] at heval
  · simp only [hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval ⊢
    rw [FastMem.canRead_eq h.mem] at heval
    cases hcr : s.mem.canRead (evalAddrMode s addr).1 size.bytes
    · simp [hcr] at heval
    · simp only [hcr, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at heval ⊢
      subst heval
      rw [FastMem.readSized_eq h.mem]
      exact FastState.advancePC_agrees
        (FastState.writeReg_agrees (applyWriteback_agrees h _) w rt _)

def fastExecStr (size : MemWidth) (rt : Reg) (addr : AddrMode)
    (fs : FastState) : Option FastState :=
  if !fastCheckAddrSPAligned fs addr then
    none
  else
    let (ea, wb) := fastEvalAddrMode fs addr
    if !fs.mem.canWrite ea size.bytes then
      none
    else
      let val := fs.readReg64 rt
      let fs1 := fs.setMem (fs.mem.writeSized size ea val)
      let fs2 := applyWriteback fs1 wb
      some fs2.advancePC

theorem fastExecStr_sound {fs fs' : FastState} {s : State} (h : fs.Agrees s)
    {size : MemWidth} {rt : Reg} {addr : AddrMode}
    (heval : fastExecStr size rt addr fs = some fs') :
    fs'.Agrees (execStr size rt addr s) := by
  unfold fastExecStr at heval
  rw [fastCheckAddrSPAligned_eq h, fastEvalAddrMode_eq h] at heval
  unfold execStr
  cases hsp : checkAddrSPAligned s addr
  · simp [hsp] at heval
  · simp only [hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval ⊢
    rw [FastMem.canWrite_eq h.mem] at heval
    cases hcw : s.mem.canWrite (evalAddrMode s addr).1 size.bytes
    · simp [hcw] at heval
    · simp only [hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at heval ⊢
      subst heval
      rw [FastState.readReg64_eq h]
      exact FastState.advancePC_agrees
        (applyWriteback_agrees (writeSized_setMem_agrees h size _ _) _)

def fastExecLdp (w : Width) (signed : Bool) (rt1 rt2 : Reg) (addr : AddrMode)
    (fs : FastState) : Option FastState :=
  if !fastCheckAddrSPAligned fs addr then
    none
  else
    let (ea, wb) := fastEvalAddrMode fs addr
    let stepBytes : BitVec 64 := if signed then 4#64 else match w with | .W32 => 4#64 | .W64 => 8#64
    let sz : MemWidth := if signed then .W32 else match w with | .W32 => .W32 | .W64 => .X64
    if !(fs.mem.canRead ea sz.bytes && fs.mem.canRead (ea + stepBytes) sz.bytes) then
      none
    else
      let v1 := fs.mem.readSized sz signed ea
      let v2 := fs.mem.readSized sz signed (ea + stepBytes)
      let outW : Width := if signed then .W64 else w
      let fs1 := applyWriteback fs wb
      let fs2 := fs1.writeReg outW rt1 v1
      let fs3 := fs2.writeReg outW rt2 v2
      some fs3.advancePC

theorem fastExecLdp_sound {fs fs' : FastState} {s : State} (h : fs.Agrees s)
    {w : Width} {signed : Bool} {rt1 rt2 : Reg} {addr : AddrMode}
    (heval : fastExecLdp w signed rt1 rt2 addr fs = some fs') :
    fs'.Agrees (execLdp w signed rt1 rt2 addr s) := by
  unfold fastExecLdp at heval
  rw [fastCheckAddrSPAligned_eq h, fastEvalAddrMode_eq h] at heval
  unfold execLdp
  cases hsp : checkAddrSPAligned s addr
  · simp [hsp] at heval
  · simp only [hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval ⊢
    rw [FastMem.canRead_eq h.mem, FastMem.canRead_eq h.mem] at heval
    cases signed <;> cases w <;> simp only [Bool.false_eq_true, ↓reduceIte] at heval ⊢
    all_goals
      split at heval
      · nomatch heval
      · rename_i hok; simp only [hok]
        injection heval with heval; subst heval
        rw [FastMem.readSized_eq h.mem, FastMem.readSized_eq h.mem]
        exact FastState.advancePC_agrees
          (FastState.writeReg_agrees
            (FastState.writeReg_agrees (applyWriteback_agrees h _) _ rt1 _) _ rt2 _)

def fastExecStp (w : Width) (rt1 rt2 : Reg) (addr : AddrMode)
    (fs : FastState) : Option FastState :=
  if !fastCheckAddrSPAligned fs addr then
    none
  else
    let (ea, wb) := fastEvalAddrMode fs addr
    let stepBytes : BitVec 64 := match w with | .W32 => 4#64 | .W64 => 8#64
    let sz : MemWidth := match w with | .W32 => .W32 | .W64 => .X64
    if !(fs.mem.canWrite ea sz.bytes && fs.mem.canWrite (ea + stepBytes) sz.bytes) then
      none
    else
      let v1 := fs.readReg64 rt1
      let v2 := fs.readReg64 rt2
      let m1 := fs.mem.writeSized sz ea v1
      let m2 := m1.writeSized sz (ea + stepBytes) v2
      let fs1 := fs.setMem m2
      let fs2 := applyWriteback fs1 wb
      some fs2.advancePC

theorem fastExecStp_sound {fs fs' : FastState} {s : State} (h : fs.Agrees s)
    {w : Width} {rt1 rt2 : Reg} {addr : AddrMode}
    (heval : fastExecStp w rt1 rt2 addr fs = some fs') :
    fs'.Agrees (execStp w rt1 rt2 addr s) := by
  unfold fastExecStp at heval
  rw [fastCheckAddrSPAligned_eq h, fastEvalAddrMode_eq h] at heval
  unfold execStp
  cases hsp : checkAddrSPAligned s addr
  · simp [hsp] at heval
  · simp only [hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval ⊢
    rw [FastMem.canWrite_eq h.mem, FastMem.canWrite_eq h.mem] at heval
    cases w <;> dsimp only at heval ⊢
    all_goals
      split at heval
      · nomatch heval
      · rename_i hok; simp only [hok]
        injection heval with heval; subst heval
        rw [FastState.readReg64_eq h, FastState.readReg64_eq h]
        exact FastState.advancePC_agrees
          (applyWriteback_agrees (writeSized2_setMem_agrees h _ _ _ _ _) _)

def fastExecLdarStlr (sz : MemWidth) (isLoad : Bool) (rn rt : Reg)
    (fs : FastState) : Option FastState :=
  if !fastCheckRegSPAligned fs rn then
    none
  else
    let ea := fs.readReg64 rn
    if !sz.isAligned ea then
      none
    else if isLoad then
      if !fs.mem.canRead ea sz.bytes then
        none
      else
        let w : Width := match sz with | .X64 => .W64 | _ => .W32
        let val := fs.mem.readSized sz false ea
        some (fs.writeReg w rt val).advancePC
    else
      if !fs.mem.canWrite ea sz.bytes then
        none
      else
        let val := fs.readReg64 rt
        some (fs.setMem (fs.mem.writeSized sz ea val)).advancePC

theorem fastExecLdarStlr_sound {fs fs' : FastState} {s : State} (h : fs.Agrees s)
    {sz : MemWidth} {isLoad : Bool} {rn rt : Reg}
    (heval : fastExecLdarStlr sz isLoad rn rt fs = some fs') :
    fs'.Agrees (execInstPure (.ldarStlr sz isLoad rn rt) s) := by
  unfold fastExecLdarStlr at heval
  rw [fastCheckRegSPAligned_eq h, FastState.readReg64_eq h rn] at heval
  simp only [execInstPure]
  cases hsp : checkRegSPAligned s rn
  · simp [hsp] at heval
  · simp only [hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval ⊢
    cases hal : sz.isAligned (s.readReg64 rn)
    · simp [hal] at heval
    · simp only [hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval ⊢
      cases isLoad
      · simp only [Bool.false_eq_true, ↓reduceIte] at heval ⊢
        rw [FastMem.canWrite_eq h.mem] at heval
        cases hcw : s.mem.canWrite (s.readReg64 rn) sz.bytes
        · simp [hcw] at heval
        · simp only [hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at heval ⊢
          subst heval
          rw [FastState.readReg64_eq h rt]
          exact FastState.advancePC_agrees (writeSized_setMem_agrees h sz _ _)
      · simp only [↓reduceIte] at heval ⊢
        rw [FastMem.canRead_eq h.mem] at heval
        cases hcr : s.mem.canRead (s.readReg64 rn) sz.bytes
        · simp [hcr] at heval
        · simp only [hcr, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at heval ⊢
          subst heval
          rw [FastMem.readSized_eq h.mem]
          exact FastState.advancePC_agrees (FastState.writeReg_agrees h _ rt _)

def fastExecLdrSimd (sz : SimdMemSize) (vt : BitVec 5) (addr : AddrMode)
    (fs : FastState) : Option FastState :=
  if !fastCheckAddrSPAligned fs addr then none
  else
    let (ea, wb) := fastEvalAddrMode fs addr
    if !fs.mem.canRead ea sz.bytes then none
    else
      some ((applyWriteback fs wb).writeVReg128 vt (fs.mem.readSimdSized sz ea)).advancePC

theorem fastExecLdrSimd_sound {fs fs' : FastState} {s : State} (h : fs.Agrees s)
    {sz : SimdMemSize} {vt : BitVec 5} {addr : AddrMode}
    (heval : fastExecLdrSimd sz vt addr fs = some fs') :
    fs'.Agrees (execInstPure (.ldrSimd sz vt addr) s) := by
  unfold fastExecLdrSimd at heval
  rw [fastCheckAddrSPAligned_eq h, fastEvalAddrMode_eq h] at heval
  simp only [execInstPure]
  cases hsp : checkAddrSPAligned s addr
  · simp [hsp] at heval
  · simp only [hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval ⊢
    rw [FastMem.canRead_eq h.mem] at heval
    cases hcr : s.mem.canRead (evalAddrMode s addr).1 sz.bytes
    · simp [hcr] at heval
    · simp only [hcr, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at heval ⊢
      subst heval; rw [FastMem.readSimdSized_eq h.mem]
      exact FastState.advancePC_agrees (FastState.writeVReg128_agrees (applyWriteback_agrees h _) vt _)

def fastExecStrSimd (sz : SimdMemSize) (vt : BitVec 5) (addr : AddrMode)
    (fs : FastState) : Option FastState :=
  if !fastCheckAddrSPAligned fs addr then none
  else
    let (ea, wb) := fastEvalAddrMode fs addr
    if !fs.mem.canWrite ea sz.bytes then none
    else
      some (applyWriteback (fs.setMem (fs.mem.writeSimdSized sz ea (fs.readVReg128 vt))) wb).advancePC

theorem fastExecStrSimd_sound {fs fs' : FastState} {s : State} (h : fs.Agrees s)
    {sz : SimdMemSize} {vt : BitVec 5} {addr : AddrMode}
    (heval : fastExecStrSimd sz vt addr fs = some fs') :
    fs'.Agrees (execInstPure (.strSimd sz vt addr) s) := by
  unfold fastExecStrSimd at heval
  rw [fastCheckAddrSPAligned_eq h, fastEvalAddrMode_eq h] at heval
  simp only [execInstPure]
  cases hsp : checkAddrSPAligned s addr
  · simp [hsp] at heval
  · simp only [hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval ⊢
    rw [FastMem.canWrite_eq h.mem] at heval
    cases hcw : s.mem.canWrite (evalAddrMode s addr).1 sz.bytes
    · simp [hcw] at heval
    · simp only [hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at heval ⊢
      subst heval; rw [FastState.readVReg128_eq h vt]
      exact FastState.advancePC_agrees (applyWriteback_agrees (writeSimdSized_setMem_agrees h sz _ _) _)

def fastExecLdpSimd (sz : SimdMemSize) (vt1 vt2 : BitVec 5) (addr : AddrMode)
    (fs : FastState) : Option FastState :=
  if !fastCheckAddrSPAligned fs addr then none
  else
    let (ea, wb) := fastEvalAddrMode fs addr
    let stepBytes : BitVec 64 :=
      match sz with | .B8 => 1#64 | .H16 => 2#64 | .S32 => 4#64 | .D64 => 8#64 | .Q128 => 16#64
    if !(fs.mem.canRead ea sz.bytes && fs.mem.canRead (ea + stepBytes) sz.bytes) then none
    else
      let v1 := fs.mem.readSimdSized sz ea
      let v2 := fs.mem.readSimdSized sz (ea + stepBytes)
      some (((applyWriteback fs wb).writeVReg128 vt1 v1).writeVReg128 vt2 v2).advancePC

theorem fastExecLdpSimd_sound {fs fs' : FastState} {s : State} (h : fs.Agrees s)
    {sz : SimdMemSize} {vt1 vt2 : BitVec 5} {addr : AddrMode}
    (heval : fastExecLdpSimd sz vt1 vt2 addr fs = some fs') :
    fs'.Agrees (execInstPure (.ldpSimd sz vt1 vt2 addr) s) := by
  unfold fastExecLdpSimd at heval
  rw [fastCheckAddrSPAligned_eq h, fastEvalAddrMode_eq h] at heval
  simp only [execInstPure]
  cases hsp : checkAddrSPAligned s addr
  · simp [hsp] at heval
  · simp only [hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval ⊢
    rw [FastMem.canRead_eq h.mem, FastMem.canRead_eq h.mem] at heval
    cases sz <;> dsimp only at heval ⊢
    all_goals
      split at heval
      · nomatch heval
      · rename_i hok; simp only [hok]
        injection heval with heval; subst heval
        rw [FastMem.readSimdSized_eq h.mem, FastMem.readSimdSized_eq h.mem]
        exact FastState.advancePC_agrees
          (FastState.writeVReg128_agrees
            (FastState.writeVReg128_agrees (applyWriteback_agrees h _) vt1 _) vt2 _)

def fastExecStpSimd (sz : SimdMemSize) (vt1 vt2 : BitVec 5) (addr : AddrMode)
    (fs : FastState) : Option FastState :=
  if !fastCheckAddrSPAligned fs addr then none
  else
    let (ea, wb) := fastEvalAddrMode fs addr
    let stepBytes : BitVec 64 :=
      match sz with | .B8 => 1#64 | .H16 => 2#64 | .S32 => 4#64 | .D64 => 8#64 | .Q128 => 16#64
    if !(fs.mem.canWrite ea sz.bytes && fs.mem.canWrite (ea + stepBytes) sz.bytes) then none
    else
      let m2 := (fs.mem.writeSimdSized sz ea (fs.readVReg128 vt1)).writeSimdSized
        sz (ea + stepBytes) (fs.readVReg128 vt2)
      some (applyWriteback (fs.setMem m2) wb).advancePC

theorem fastExecStpSimd_sound {fs fs' : FastState} {s : State} (h : fs.Agrees s)
    {sz : SimdMemSize} {vt1 vt2 : BitVec 5} {addr : AddrMode}
    (heval : fastExecStpSimd sz vt1 vt2 addr fs = some fs') :
    fs'.Agrees (execInstPure (.stpSimd sz vt1 vt2 addr) s) := by
  unfold fastExecStpSimd at heval
  rw [fastCheckAddrSPAligned_eq h, fastEvalAddrMode_eq h] at heval
  simp only [execInstPure]
  cases hsp : checkAddrSPAligned s addr
  · simp [hsp] at heval
  · simp only [hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval ⊢
    rw [FastMem.canWrite_eq h.mem, FastMem.canWrite_eq h.mem] at heval
    cases sz <;> dsimp only at heval ⊢
    all_goals
      split at heval
      · nomatch heval
      · rename_i hok; simp only [hok]
        injection heval with heval; subst heval
        rw [FastState.readVReg128_eq h vt1, FastState.readVReg128_eq h vt2]
        exact FastState.advancePC_agrees
          (applyWriteback_agrees (writeSimdSized2_setMem_agrees h _ _ _ _ _) _)

/-- Evaluates `MRS`/`MSR` on `TPIDR_EL0` (`0x5e82`), `NZCV` (`0x5a10`), `FPCR` (`0x5a20`),
`FPSR` (`0x5a21`), and `DCZID_EL0` (`0x5807`). -/
def fastExecSysReg (isRead : Bool) (sysreg : BitVec 15) (rt : Reg)
    (fs : FastState) : Option FastState :=
  if sysreg == 0x5e82#15 then
    if isRead then
      some (fs.writeReg64 rt fs.tpidrEl0).advancePC
    else
      some (setTpidrEl0 fs (fs.readReg64 rt)).advancePC
  else if sysreg == 0x5a10#15 then
    if isRead then
      let ps := fs.pstate
      let b (x : Bool) (i : Nat) : BitVec 64 := if x then 1#64 <<< i else 0#64
      some (fs.writeReg64 rt (b ps.n 31 ||| b ps.z 30 ||| b ps.c 29 ||| b ps.v 28)).advancePC
    else
      some (fs.setPState (PState.ofBits4 ((fs.readReg64 rt).extractLsb' 28 4))).advancePC
  else if sysreg == 0x5a20#15 then
    if isRead then
      some (fs.writeReg64 rt 0#64).advancePC
    else if fs.readReg64 rt == 0#64 then
      some fs.advancePC
    else
      none
  else if sysreg == 0x5a21#15 then
    if isRead then
      some (fs.writeReg64 rt (fs.fpsr.zeroExtend 64)).advancePC
    else
      some (fs.setFpsr ((fs.readReg64 rt).truncate 32 &&& fpsrMask)).advancePC
  else if sysreg == 0x5807#15 then
    if isRead then
      some (fs.writeReg64 rt 4#64).advancePC
    else
      none
  else
    none

theorem fastExecSysReg_sound {fs fs' : FastState} {s : State} (h : fs.Agrees s)
    {isRead : Bool} {sysreg : BitVec 15} {rt : Reg}
    (heval : fastExecSysReg isRead sysreg rt fs = some fs') :
    fs'.Agrees (execInstPure (.sysReg isRead sysreg rt) s) := by
  unfold fastExecSysReg at heval
  simp only [execInstPure]
  by_cases h1 : (sysreg == 0x5e82#15) = true
  · simp only [h1, ↓reduceIte] at heval ⊢
    cases isRead
    · simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at heval ⊢
      subst heval; rw [FastState.readReg64_eq h]
      exact FastState.advancePC_agrees (setTpidrEl0_agrees h _)
    · simp only [↓reduceIte, Option.some.injEq] at heval ⊢
      subst heval; rw [h.tpidrEl0]
      exact FastState.advancePC_agrees (FastState.writeReg64_agrees h rt _)
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at heval ⊢
    by_cases h2 : (sysreg == 0x5a10#15) = true
    · simp only [h2, ↓reduceIte] at heval ⊢
      cases isRead
      · simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at heval ⊢
        subst heval; rw [FastState.readReg64_eq h]
        exact FastState.advancePC_agrees (FastState.setPState_agrees h _)
      · simp only [↓reduceIte, Option.some.injEq] at heval ⊢
        subst heval; rw [h.pstate]
        exact FastState.advancePC_agrees (FastState.writeReg64_agrees h rt _)
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at heval ⊢
      by_cases h3 : (sysreg == 0x5a20#15) = true
      · simp only [h3, ↓reduceIte] at heval ⊢
        cases isRead
        · simp only [Bool.false_eq_true, ↓reduceIte] at heval ⊢
          rw [FastState.readReg64_eq h] at heval
          cases hz : s.readReg64 rt == 0#64
          · simp [hz] at heval
          · simp only [hz, ↓reduceIte, Option.some.injEq] at heval ⊢
            subst heval; exact FastState.advancePC_agrees h
        · simp only [↓reduceIte, Option.some.injEq] at heval ⊢
          subst heval; exact FastState.advancePC_agrees (FastState.writeReg64_agrees h rt _)
      · simp only [h3, Bool.false_eq_true, ↓reduceIte] at heval ⊢
        by_cases h4 : (sysreg == 0x5a21#15) = true
        · simp only [h4, ↓reduceIte] at heval ⊢
          cases isRead
          · simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at heval ⊢
            subst heval; rw [FastState.readReg64_eq h]
            exact FastState.advancePC_agrees (FastState.setFpsr_agrees h _)
          · simp only [↓reduceIte, Option.some.injEq] at heval ⊢
            subst heval; rw [h.fpsr]
            exact FastState.advancePC_agrees (FastState.writeReg64_agrees h rt _)
        · simp only [h4, Bool.false_eq_true, ↓reduceIte] at heval ⊢
          by_cases h5 : (sysreg == 0x5807#15) = true
          · simp only [h5, ↓reduceIte] at heval ⊢
            cases isRead
            · simp at heval
            · simp only [↓reduceIte, Option.some.injEq] at heval ⊢
              subst heval; exact FastState.advancePC_agrees (FastState.writeReg64_agrees h rt _)
          · simp [h5] at heval

def fastExecDcZva (rn : Reg) (fs : FastState) : Option FastState :=
  if !fastCheckRegSPAligned fs rn then none
  else
    let base := fs.readReg64 rn &&& ~~~63#64
    if !fs.mem.canWrite base 64 then none
    else
      let m4 := (((fs.mem.writeSimdSized .Q128 base 0#128).writeSimdSized
        .Q128 (base + 16#64) 0#128).writeSimdSized
        .Q128 (base + 32#64) 0#128).writeSimdSized
        .Q128 (base + 48#64) 0#128
      some (fs.setMem m4).advancePC

theorem fastExecDcZva_sound {fs fs' : FastState} {s : State} (h : fs.Agrees s)
    {rn : Reg}
    (heval : fastExecDcZva rn fs = some fs') :
    fs'.Agrees (execInstPure (.dcZva rn) s) := by
  unfold fastExecDcZva at heval
  rw [fastCheckRegSPAligned_eq h, FastState.readReg64_eq h] at heval
  simp only [execInstPure]
  cases hsp : checkRegSPAligned s rn
  · simp [hsp] at heval
  · simp only [hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval ⊢
    rw [FastMem.canWrite_eq h.mem] at heval
    let base := s.readReg64 rn &&& ~~~63#64
    change (if !s.mem.canWrite base 64 then none else _) = some fs' at heval
    cases hcw : s.mem.canWrite base 64
    · simp [hcw] at heval
    · simp only [hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at heval ⊢
      subst heval
      simp only [simdStoreRegs, SimdMemSize.bytes, BitVec.add_assoc]
      exact FastState.advancePC_agrees (writeSimdSized4_setMem_agrees h .Q128 base 0#128
        (base + 16#64) 0#128 (base + 32#64) 0#128 (base + 48#64) 0#128)

/-- Evaluates halt instructions (`BRK #1` exits with status `101`; others halt) and `SVC #0`
for `exit_group` (`x8 = 94`) and `set_tid_address` (`x8 = 96`). -/
def fastExecSystem (isHalt : Bool) (imm : BitVec 16) (fs : FastState) : Option FastState :=
  if isHalt then
    if imm == 1#16 then
      some (fs.setStatus (.Exited 101#64))
    else
      some (fs.setStatus .Halted)
  else if imm == 0#16 then
    let nr := fs.readReg64 Reg.x8
    if nr == 94#64 then
      some (fs.setStatus (.Exited (fs.readReg64 Reg.x0)))
    else if nr == 96#64 then
      some (fs.writeReg64 Reg.x0 SIM_TID).advancePC
    else
      none
  else
    none

private theorem evalSvcRel_standard_exitGroup {s : State} (hx8 : (s.readReg64 Reg.x8 == 94#64) = true) :
    ∀ s'', evalSvcRel Syscall.standard s s'' ↔ s'' = s.setStatus (.Exited (s.readReg64 Reg.x0)) := by
  have hx8' : s.readReg64 Reg.x8 = 94#64 := eq_of_beq hx8
  have hstd : ∀ sRaw, Syscall.standard s sRaw ↔ sRaw = s.setStatus (.Exited (s.readReg64 Reg.x0)) := by
    intro sRaw
    simp [Syscall.standard, Syscall.dispatch, Syscall.standardTable, Syscall.stdioTable,
      SYS_READ, SYS_WRITE, SYS_READV, SYS_WRITEV, SYS_EXIT, SYS_EXIT_GROUP, SvcRel.ofFn, execExit, hx8']
  have hwrap : wrapSvcState s (s.setStatus (.Exited (s.readReg64 Reg.x0))) =
      s.setStatus (.Exited (s.readReg64 Reg.x0)) := by
    unfold wrapSvcState; cases s; cases ‹Memory›; simp only [CpuState.setStatus, ite_self]
  intro s''
  rw [evalSvcRel_iff_of_det hstd s'', hwrap]

private theorem evalSvcRel_standard_setTidAddress {s : State}
    (hx8 : (s.readReg64 Reg.x8 == 96#64) = true) :
    ∀ s'', evalSvcRel Syscall.standard s s'' ↔ s'' = (s.writeReg64 Reg.x0 SIM_TID).advancePC := by
  have hx8' : s.readReg64 Reg.x8 = 96#64 := eq_of_beq hx8
  have hstd : ∀ sRaw, Syscall.standard s sRaw ↔ sRaw = (s.writeReg64 Reg.x0 SIM_TID).advancePC := by
    intro sRaw
    simp [Syscall.standard, Syscall.dispatch, Syscall.standardTable, Syscall.stdioTable,
      Syscall.fileIoOnlyTable, Syscall.pollTable, Syscall.allocTable, Syscall.signalsTable,
      Syscall.timeTable, Syscall.randomTable, Syscall.miscTable,
      SYS_READ, SYS_WRITE, SYS_READV, SYS_WRITEV, SYS_EXIT, SYS_EXIT_GROUP, SYS_FCNTL, SYS_IOCTL,
      SYS_OPENAT, SYS_CLOSE, SYS_LSEEK, SYS_PREAD64, SYS_FSTAT, SYS_PPOLL, SYS_BRK, SYS_MUNMAP,
      SYS_MREMAP, SYS_MMAP, SYS_MPROTECT, SYS_MADVISE, SYS_TKILL, SYS_TGKILL,
      SYS_SIGALTSTACK, SYS_RT_SIGACTION, SYS_RT_SIGPROCMASK, SYS_CLOCK_GETTIME,
      SYS_GETRANDOM, SYS_SET_TID_ADDRESS, SvcRel.ofFn, execSetTidAddress, hx8']
  have hwrap : wrapSvcState s ((s.writeReg64 Reg.x0 SIM_TID).advancePC) =
      (s.writeReg64 Reg.x0 SIM_TID).advancePC := by
    unfold wrapSvcState; cases s; cases ‹Memory›; simp [CpuState.writeReg64, CpuState.advancePC]
  intro s''
  rw [evalSvcRel_iff_of_det hstd s'', hwrap]

theorem fastExecSystem_sound {prog : Program} (hsvc : prog.svc = Syscall.standard)
    {fs fs' : FastState} {s : State} (h : fs.Agrees s)
    {isHalt : Bool} {imm : BitVec 16}
    (heval : fastExecSystem isHalt imm fs = some fs') :
    ∃ s' : State, InstStepDet prog (.system isHalt imm) s s' ∧ fs'.Agrees s' := by
  unfold fastExecSystem at heval
  cases isHalt
  · simp only [Bool.false_eq_true, ↓reduceIte] at heval
    cases himm : imm == 0#16
    · simp [himm] at heval
    · have himm_eq : imm = 0#16 := eq_of_beq himm
      subst himm_eq
      simp only [himm, ↓reduceIte] at heval
      rw [FastState.readReg64_eq h Reg.x8] at heval
      cases hx94 : s.readReg64 Reg.x8 == 94#64
      · simp only [hx94, Bool.false_eq_true, ↓reduceIte] at heval
        cases hx96 : s.readReg64 Reg.x8 == 96#64
        · simp [hx96] at heval
        · simp only [hx96, ↓reduceIte, Option.some.injEq] at heval
          subst heval
          exact ⟨_, InstStepDet.of_svc_det (hsvc ▸ evalSvcRel_standard_setTidAddress hx96),
            FastState.advancePC_agrees (FastState.writeReg64_agrees h Reg.x0 SIM_TID)⟩
      · simp only [hx94, ↓reduceIte, Option.some.injEq] at heval
        subst heval
        rw [FastState.readReg64_eq h Reg.x0]
        exact ⟨_, InstStepDet.of_svc_det (hsvc ▸ evalSvcRel_standard_exitGroup hx94),
          FastState.setStatus_agrees h _⟩
  · simp only [↓reduceIte] at heval
    refine ⟨execInstPure (.system true imm) s, InstStepDet.of_pure (by nofun), ?_⟩
    simp only [execInstPure, ↓reduceIte]
    cases himm : imm == 1#16 <;>
      simp only [himm, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at heval ⊢ <;>
      subst heval <;>
      exact FastState.setStatus_agrees h _

/-- Closure-free evaluator for scalar, memory, system-register, and syscall instructions;
returns `none` on unhandled opcodes or faults. -/
def fastEvalScalar (inst : Instr) (fs : FastState) : Option FastState :=
  match inst with
  | .ldr w sz signed rt addr => fastExecLdr w sz signed rt addr fs
  | .str sz rt addr => fastExecStr sz rt addr fs
  | .ldp w signed rt1 rt2 addr => fastExecLdp w signed rt1 rt2 addr fs
  | .stp w rt1 rt2 addr => fastExecStp w rt1 rt2 addr fs
  | .adr page rd offset =>
    let base := if page then fs.pc &&& ~~~4095#64 else fs.pc
    some (fs.writeReg64 rd (base + offset)).advancePC
  | .addSubImm w op rd rn imm12 shift12 => some (fastExecAddSubImm w op rd rn imm12 shift12 fs)
  | .logicalImm w op rd rn mask => some (fastExecLogicalImm w op rd rn mask fs)
  | .moveWide w op rd imm16 hw => some (fastExecMoveWide w op rd imm16 hw fs)
  | .bitfield w op rd rn immr imms => some (fastExecBitfield w op rd rn immr imms fs)
  | .extr w rd rn rm lsb => some (fastExecExtr w rd rn rm lsb fs)
  | .logicalShift w op rd rn rm shift amount =>
    some (fastExecLogicalShift w op rd rn rm shift amount fs)
  | .addSubShift w op rd rn rm shift amount =>
    some (fastExecAddSubShift w op rd rn rm shift amount fs)
  | .addSubExt w op rd rn rm ext amount => some (fastExecAddSubExt w op rd rn rm ext amount fs)
  | .condCompareReg w isSub rn rm nzcv cond =>
    some (fastExecCondCompare w isSub false rn 0#64 rm nzcv cond fs)
  | .condCompareImm w isSub rn imm5 nzcv cond =>
    some (fastExecCondCompare w isSub true rn (imm5.zeroExtend 64) .xzr nzcv cond fs)
  | .condSelect w op rd rn rm cond => some (fastExecCondSelect w op rd rn rm cond fs)
  | .dataProc1 w op rd rn => some (fastExecDataProc1 w op rd rn fs)
  | .dataProc2 w op rd rn rm => some (fastExecDataProc2 w op rd rn rm fs)
  | .dataProc3 w op rd rn rm ra => some (fastExecDataProc3 w op rd rn rm ra fs)
  | .b offset => some (fs.setPC (fs.pc + offset))
  | .bl offset => some ((fs.writeReg64 Reg.lr (fs.pc + 4#64)).setPC (fs.pc + offset))
  | .bCond cond offset =>
    if ConditionHolds cond fs.pstate then some (fs.setPC (fs.pc + offset)) else some fs.advancePC
  | .br rn => some (fs.setPC (fs.readReg64 rn))
  | .blr rn => some ((fs.writeReg64 Reg.lr (fs.pc + 4#64)).setPC (fs.readReg64 rn))
  | .ret rn => some (fs.setPC (fs.readReg64 rn))
  | .cbz w isNonZero rt offset =>
    let val := fs.readReg w rt
    let cond := if isNonZero then (val == 0#64) != true else val == 0#64
    if cond then some (fs.setPC (fs.pc + offset)) else some fs.advancePC
  | .tbz _ isNonZero rt bitPos offset =>
    if (fs.readReg64 rt).getLsbD bitPos == isNonZero then
      some (fs.setPC (fs.pc + offset))
    else
      some fs.advancePC
  | .nop => some fs.advancePC
  | .dcZva rn => fastExecDcZva rn fs
  | .system isHalt imm => fastExecSystem isHalt imm fs
  | .ldarStlr sz isLoad rn rt => fastExecLdarStlr sz isLoad rn rt fs
  | .sysReg isRead sysreg rt => fastExecSysReg isRead sysreg rt fs
  | .ldpSimd sz vt1 vt2 addr => fastExecLdpSimd sz vt1 vt2 addr fs
  | .stpSimd sz vt1 vt2 addr => fastExecStpSimd sz vt1 vt2 addr fs
  | .ldrSimd sz vt addr => fastExecLdrSimd sz vt addr fs
  | .strSimd sz vt addr => fastExecStrSimd sz vt addr fs
  | _ => none

private theorem pureStep {prog : Program} {inst : Instr} {fs' : FastState} {s : State}
    (hnot : inst ≠ .system false 0#16) (hag : fs'.Agrees (execInstPure inst s)) :
    ∃ s' : State, InstStepDet prog inst s s' ∧ fs'.Agrees s' :=
  ⟨execInstPure inst s, InstStepDet.of_pure hnot, hag⟩

/-- Soundness of `fastEvalScalar` against `InstStepDet` under `Syscall.standard`. -/
theorem fastEvalScalar_sound {prog : Program} (hsvc : prog.svc = Syscall.standard)
    {inst : Instr} {fs fs' : FastState} {s : State}
    (hag : fs.Agrees s) (heval : fastEvalScalar inst fs = some fs') :
    ∃ s' : State, InstStepDet prog inst s s' ∧ fs'.Agrees s' := by
  delta fastEvalScalar at heval
  cases inst with
  | ldr w sz signed rt addr => exact pureStep (by nofun) (fastExecLdr_sound hag heval)
  | str sz rt addr => exact pureStep (by nofun) (fastExecStr_sound hag heval)
  | ldp w signed rt1 rt2 addr => exact pureStep (by nofun) (fastExecLdp_sound hag heval)
  | stp w rt1 rt2 addr => exact pureStep (by nofun) (fastExecStp_sound hag heval)
  | adr page rd offset =>
    dsimp only at heval; injection heval with heval; subst heval
    refine pureStep (by nofun) ?_
    simp only [execInstPure, hag.pc]
    exact FastState.advancePC_agrees (FastState.writeReg64_agrees hag rd _)
  | addSubImm w op rd rn imm12 shift12 =>
    dsimp only at heval; injection heval with heval; subst heval
    exact pureStep (by nofun) (fastExecAddSubImm_agrees hag w op rd rn imm12 shift12)
  | logicalImm w op rd rn mask =>
    dsimp only at heval; injection heval with heval; subst heval
    exact pureStep (by nofun) (fastExecLogicalImm_agrees hag w op rd rn mask)
  | moveWide w op rd imm16 hw =>
    dsimp only at heval; injection heval with heval; subst heval
    exact pureStep (by nofun) (fastExecMoveWide_agrees hag w op rd imm16 hw)
  | bitfield w op rd rn immr imms =>
    dsimp only at heval; injection heval with heval; subst heval
    exact pureStep (by nofun) (fastExecBitfield_agrees hag w op rd rn immr imms)
  | extr w rd rn rm lsb =>
    dsimp only at heval; injection heval with heval; subst heval
    exact pureStep (by nofun) (fastExecExtr_agrees hag w rd rn rm lsb)
  | logicalShift w op rd rn rm shift amount =>
    dsimp only at heval; injection heval with heval; subst heval
    exact pureStep (by nofun) (fastExecLogicalShift_agrees hag w op rd rn rm shift amount)
  | addSubShift w op rd rn rm shift amount =>
    dsimp only at heval; injection heval with heval; subst heval
    exact pureStep (by nofun) (fastExecAddSubShift_agrees hag w op rd rn rm shift amount)
  | addSubExt w op rd rn rm ext amount =>
    dsimp only at heval; injection heval with heval; subst heval
    exact pureStep (by nofun) (fastExecAddSubExt_agrees hag w op rd rn rm ext amount)
  | condCompareReg w isSub rn rm nzcv cond =>
    dsimp only at heval; injection heval with heval; subst heval
    exact pureStep (by nofun) (fastExecCondCompare_agrees hag w isSub false rn 0#64 rm nzcv cond)
  | condCompareImm w isSub rn imm5 nzcv cond =>
    dsimp only at heval; injection heval with heval; subst heval
    exact pureStep (by nofun) (fastExecCondCompare_agrees hag w isSub true rn (imm5.zeroExtend 64) .xzr nzcv cond)
  | condSelect w op rd rn rm cond =>
    dsimp only at heval; injection heval with heval; subst heval
    exact pureStep (by nofun) (fastExecCondSelect_agrees hag w op rd rn rm cond)
  | dataProc1 w op rd rn =>
    dsimp only at heval; injection heval with heval; subst heval
    exact pureStep (by nofun) (fastExecDataProc1_agrees hag w op rd rn)
  | dataProc2 w op rd rn rm =>
    dsimp only at heval; injection heval with heval; subst heval
    exact pureStep (by nofun) (fastExecDataProc2_agrees hag w op rd rn rm)
  | dataProc3 w op rd rn rm ra =>
    dsimp only at heval; injection heval with heval; subst heval
    exact pureStep (by nofun) (fastExecDataProc3_agrees hag w op rd rn rm ra)
  | b offset =>
    dsimp only at heval; injection heval with heval; subst heval
    refine pureStep (by nofun) ?_
    simp only [execInstPure, hag.pc]
    exact FastState.setPC_agrees hag _
  | bl offset =>
    dsimp only at heval; injection heval with heval; subst heval
    refine pureStep (by nofun) ?_
    simp only [execInstPure, hag.pc]
    exact FastState.setPC_agrees (FastState.writeReg64_agrees hag Reg.lr _) _
  | bCond cond offset =>
    dsimp only at heval
    simp only [hag.pstate, hag.pc] at heval
    refine pureStep (by nofun) ?_
    simp only [execInstPure]
    split at heval <;> rename_i hc <;>
      simp only [hc, ↓reduceIte, Bool.false_eq_true, Option.some.injEq] at heval ⊢ <;> subst heval
    · exact FastState.setPC_agrees hag _
    · exact FastState.advancePC_agrees hag
  | br rn =>
    dsimp only at heval; injection heval with heval; subst heval
    refine pureStep (by nofun) ?_
    simp only [execInstPure, FastState.readReg64_eq hag]
    exact FastState.setPC_agrees hag _
  | blr rn =>
    dsimp only at heval; injection heval with heval; subst heval
    refine pureStep (by nofun) ?_
    simp only [execInstPure, FastState.readReg64_eq hag, hag.pc]
    exact FastState.setPC_agrees (FastState.writeReg64_agrees hag Reg.lr _) _
  | ret rn =>
    dsimp only at heval; injection heval with heval; subst heval
    refine pureStep (by nofun) ?_
    simp only [execInstPure, FastState.readReg64_eq hag]
    exact FastState.setPC_agrees hag _
  | cbz w isNonZero rt offset =>
    dsimp only at heval
    simp only [FastState.readReg_eq hag, hag.pc] at heval
    refine pureStep (by nofun) ?_
    simp only [execInstPure]
    cases isNonZero <;> simp only [Bool.false_eq_true, ↓reduceIte] at heval ⊢
    all_goals
      split at heval <;> rename_i hc <;>
        simp only [hc, ↓reduceIte, Bool.false_eq_true, Option.some.injEq] at heval ⊢ <;> subst heval
      · exact FastState.setPC_agrees hag _
      · exact FastState.advancePC_agrees hag
  | tbz w isNonZero rt bitPos offset =>
    dsimp only at heval
    simp only [FastState.readReg64_eq hag, hag.pc] at heval
    refine pureStep (by nofun) ?_
    simp only [execInstPure]
    split at heval <;> rename_i hc <;>
      simp only [hc, ↓reduceIte, Bool.false_eq_true, Option.some.injEq] at heval ⊢ <;> subst heval
    · exact FastState.setPC_agrees hag _
    · exact FastState.advancePC_agrees hag
  | nop =>
    dsimp only at heval; injection heval with heval; subst heval
    refine pureStep (by nofun) ?_
    simp only [execInstPure]
    exact FastState.advancePC_agrees hag
  | dcZva rn => exact pureStep (by nofun) (fastExecDcZva_sound hag heval)
  | system isHalt imm => exact fastExecSystem_sound hsvc hag heval
  | ldarStlr sz isLoad rn rt => exact pureStep (by nofun) (fastExecLdarStlr_sound hag heval)
  | sysReg isRead sysreg rt => exact pureStep (by nofun) (fastExecSysReg_sound hag heval)
  | ldpSimd sz vt1 vt2 addr => exact pureStep (by nofun) (fastExecLdpSimd_sound hag heval)
  | stpSimd sz vt1 vt2 addr => exact pureStep (by nofun) (fastExecStpSimd_sound hag heval)
  | ldrSimd sz vt addr => exact pureStep (by nofun) (fastExecLdrSimd_sound hag heval)
  | strSimd sz vt addr => exact pureStep (by nofun) (fastExecStrSimd_sound hag heval)
  | _ => nomatch heval

end Symbolic.BugInjection.Proofs.CliExec.FastEvalScalar
