/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.ABI.Contract
public import ProofLib.X86.Object.ObjUnit
public import VerifiedLibraries.RustStdX86.Generated.RustStdX86Atoms
public import VerifiedLibraries.RustStdX86.Proofs.Spec
public import VerifiedLibraries.RustStdX86.Proofs.TlsGd
public import VerifiedLibraries.RustStdX86.Proofs.FmtLeaves
public import VerifiedLibraries.RustStdX86.Proofs.RuntimeLeaves

import ProofLib.Core.ModelCore
import ProofLib.X86.Core.Decode
import ProofLib.X86.Logic.Core
import ProofLib.X86.Logic.Hoare
import ProofLib.X86.Logic.StackFrame
import ProofLib.X86.Lowering.Placement
import ProofLib.X86.Sep.Tactics
import ProofLib.X86.SymExec.StepShapes
import VerifiedLibraries.RustStdX86.Proofs.StepHelpers
import VerifiedLibraries.RustStdX86.Proofs.StepExtras
import VerifiedLibraries.RustStdX86.Proofs.StepExtrasW5
import VerifiedLibraries.RustStdX86.Proofs.StepCommon

/-!
# Verified Placement-Generic `RustStdX86` Stdio Ref & `StdinLock::fill_buf` Wrappers

Placement-generic `ProofLib.X86.ABI.FnSpecAt` proofs for:
1. `<std::io::stdio::StdinLock as std::io::BufRead>::fill_buf` (`stdinLockFillBuf_fnSpecAt`),
   covering both the buffered fast path (`pos < filled`) and the `read(0, bufPtr, reqLen)` refill
   path (`filled ≤ pos`) with `sret` ABI (`rdi = sretPtr`, `rsi = lockPtr`, returns `rax = sretPtr`).
2. `<&std::io::stdio::Stdout as std::io::Write>::write_all` (`stdoutRefWriteAll_fast_fnSpecAt`),
   acquiring the `ReentrantLock` via `TLSGD` thread-ID lookup, delegating to `StdoutLock::write_all`,
   and releasing the lock on the uncontended fast path.
3. `<&std::io::stdio::Stdout as std::io::Write>::flush` (`stdoutRefFlush_fast_fnSpecAt`),
   acquiring the `ReentrantLock` and `RefCell` borrow, calling `BufWriter<StdoutRaw>::flush_buf`,
   and releasing both on the uncontended fast path.
4. `tls`-polymorphic `<std::io::stdio::Stdout as std::io::Write>::{write_all,flush}` wrappers
   (`stdoutWriteAll_tls_fnSpecAt`, `stdoutFlush_tls_fnSpecAt`).
-/

namespace VerifiedLibraries.RustStdX86

open AtomSep (Dfrac)
open X86 X86.ObjLink
open ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open scoped X86.SepNotation
open VerifiedLibraries.RustStdX86.Helpers

/-! ## 1. Public Atoms & Canonical Contracts -/

public section

public abbrev stdinLockFillBufAtom : CodeAtom :=
  rNvXs8_NtNtCsiaXzZB6mOEP_3std2io5stdioNtB5_9StdinLockNtB7_7BufRead8fill_bufAtom

public abbrev stdoutRefWriteAllAtom : CodeAtom :=
  rNvXsf_NtNtCsiaXzZB6mOEP_3std2io5stdioRNtB5_6StdoutNtB7_5Write9write_allAtom

public abbrev stdoutRefFlushAtom : CodeAtom :=
  rNvXsf_NtNtCsiaXzZB6mOEP_3std2io5stdioRNtB5_6StdoutNtB7_5Write5flushAtom

public abbrev stdoutFlushBufAtomId : AtomId :=
  rNvMs_NtNtNtCsiaXzZB6mOEP_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaAtomId

public abbrev stdoutOuterWriteAllAtom : CodeAtom :=
  rNvXse_NtNtCsiaXzZB6mOEP_3std2io5stdioNtB5_6StdoutNtB7_5Write9write_allAtom

public abbrev stdoutOuterFlushAtom : CodeAtom :=
  rNvXse_NtNtCsiaXzZB6mOEP_3std2io5stdioNtB5_6StdoutNtB7_5Write5flushAtom

/-- Callee `FnSpec` for POSIX `read(0, bufPtr, reqLen)` returning a non-error byte count `n ≠ -1`
    existentially in `rax` (supporting both deterministic and nondeterministic partial reads). -/
@[expose] def cReadFd0ExistsFnSpec (bufPtr reqLen : BitVec 64)
    (P : X86.SepProp) (Q : BitVec 64 → X86.SepProp)
    (stackNeed : Nat) (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | [.int .w64 fd, .int .w64 p, .int .w64 n, _, _, _] =>
          ⌜fd = 0#64 ∧ p = bufPtr ∧ n = reqLen⌝ ∗ P
        | _ => ⌜False⌝
      post := fun _ rets =>
        ∃ₛ n : BitVec 64, ⌜rets = [.int .w64 n] ∧ n ≠ 0xffffffffffffffff#64⌝ ∗ Q n }

/-- Request length clamped to `i64::MAX` (`0x7fffffffffffffff`) as passed by `StdinLock::fill_buf`
    to `read(0, bufPtr, reqLen)`. -/
@[expose] def stdinFillBufReqLen (cap : BitVec 64) : BitVec 64 :=
  if cap < 0x7fffffffffffffff#64 then cap else 0x7fffffffffffffff#64

/-- `sret` `FnSpec` for `<std::io::stdio::StdinLock as std::io::BufRead>::fill_buf(sretPtr, lockPtr)`.
    - When `pos < filled`, returns the remaining buffered slice `(bufPtr + pos, filled - pos)` without
      invoking `read`.
    - When `filled ≤ pos`, refills via `read(0, bufPtr, stdinFillBufReqLen cap)`, updates
      `pos := 0` and `filled := n`, and writes `Ok(&buf[0..n])` (`[bufPtr, n]`) to `sretPtr`. -/
@[expose] def stdinLockFillBufSretFnSpec
    (sretPtr lockPtr brPtr bufPtr cap pos filled : BitVec 64)
    (initByte : BitVec 8) (qLock qBuf qCap : Dfrac)
    (P : X86.SepProp) (Q : BitVec 64 → X86.SepProp)
    (stackNeed : Nat) (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | [.int .w64 sr, .int .w64 lk, _, _, _, _] =>
          ⌜sr = sretPtr ∧ lk = lockPtr⌝ ∗
          X86.ptsToUninit sretPtr 16 ∗
          X86.ptsToU64 lockPtr qLock brPtr ∗
          X86.ptsToU64 (brPtr + 0x08#64) qBuf bufPtr ∗
          X86.ptsToU64 (brPtr + 0x10#64) qCap cap ∗
          X86.ptsToU64 (brPtr + 0x18#64) .full pos ∗
          X86.ptsToU64 (brPtr + 0x20#64) .full filled ∗
          X86.ptsTo (brPtr + 0x28#64) .full [initByte] ∗ P
        | _ => ⌜False⌝
      post := fun _ rets =>
        if pos.toNat < filled.toNat then
          ⌜rets = [.int .w64 sretPtr]⌝ ∗
          X86.ptsToU64 sretPtr .full (bufPtr + pos) ∗
          X86.ptsToU64 (sretPtr + 8#64) .full (filled - pos) ∗
          X86.ptsToU64 lockPtr qLock brPtr ∗
          X86.ptsToU64 (brPtr + 0x08#64) qBuf bufPtr ∗
          X86.ptsToU64 (brPtr + 0x10#64) qCap cap ∗
          X86.ptsToU64 (brPtr + 0x18#64) .full pos ∗
          X86.ptsToU64 (brPtr + 0x20#64) .full filled ∗
          X86.ptsTo (brPtr + 0x28#64) .full [initByte] ∗ P
        else
          ∃ₛ n : BitVec 64,
            ⌜rets = [.int .w64 sretPtr] ∧ n ≠ 0xffffffffffffffff#64⌝ ∗
            X86.ptsToU64 sretPtr .full bufPtr ∗
            X86.ptsToU64 (sretPtr + 8#64) .full n ∗
            X86.ptsToU64 lockPtr qLock brPtr ∗
            X86.ptsToU64 (brPtr + 0x08#64) qBuf bufPtr ∗
            X86.ptsToU64 (brPtr + 0x10#64) qCap cap ∗
            X86.ptsToU64 (brPtr + 0x18#64) .full 0#64 ∗
            X86.ptsToU64 (brPtr + 0x20#64) .full n ∗
            X86.ptsTo (brPtr + 0x28#64) .full [initByte] ∗ Q n }

end -- public section

/-! ## 2. Private Step, Relocation, and TLSGD Helpers -/

private theorem step_mov_mem8_reg8_ptsTo {cfg : RunCfg} {pc disp : BitVec 64}
    {bs : List (BitVec 8)} {base : Reg64} {src : Reg8} {rb : X86Regs} {oldB : BitVec 8}
    (hNoExt : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs =
      some (.mov .B8 (.mem (baseDispAddr base disp)) (.reg8 src), bs.length)) :
    let addr := rb.readReg64 base + disp
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsTo addr .full [oldB])
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn rb ∗ X86.ptsTo addr .full [rb.readReg8 src]) := by
  intro addr
  have hraw := X86.Reaches.step_mem_write_ptsTo (cfg := cfg) (pc := pc)
    (nextPc := pc + BitVec.ofNat 64 bs.length) (addr := addr) (bs := bs)
    (inst := .mov .B8 (.mem (baseDispAddr base disp)) (.reg8 src))
    (rb := rb) (rb' := rb) (bsOld := [oldB]) (bsNew := [rb.readReg8 src])
    (ug := 0#16) (uf := RFlagsMask.none) hNoExt hpos hle15 hdec rfl (by
      intro s hrun hrip hreg hcanW _ _
      have haddr : X86.evalAddr s (baseDispAddr base disp) bs.length = addr := by
        subst hreg; simp [addr, baseDispAddr, X86.evalAddr, X86.evalEffectiveOffset,
          X86Regs.ofState, X86Regs.readReg64, X86.CpuState.readReg64]
      have hsrc : s.readReg8 src = rb.readReg8 src := by
        subst hreg; rfl
      have hcanW1 : s.mem.canWrite addr 1 = true := by simpa using hcanW
      have htr : ((rb.readReg8 src).zeroExtend 64).truncate 8 = rb.readReg8 src := by
        bv_omega
      simp only [X86.execInstPure, X86.execInstWithSvc, X86.readOperand, X86.writeRmOperand,
        X86.writeOpSize, X86.OpSize.bytes, haddr, hsrc, hcanW1, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, htr, hrip, mem_write8_eq_writeBytes_lsd]
      exact mem_write_pure_obligations_lsd hrun hreg (by simp))
  exact X86.Reaches.mono_post (fun pc' => X86.sepConj_mono_right _ elim_agree0_lsd) hraw

private theorem step_mov_mem32_imm_ptsTo {cfg : RunCfg} {pc disp imm : BitVec 64}
    {bs : List (BitVec 8)} {base : Reg64} {rb : X86Regs} {oldV : BitVec 32}
    (hNoExt : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs =
      some (.mov .D32 (.mem (baseDispAddr base disp)) (.imm imm), bs.length)) :
    let addr := rb.readReg64 base + disp
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU32 addr .full oldV)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn rb ∗ X86.ptsToU32 addr .full (imm.truncate 32)) := by
  intro addr
  have hraw := X86.Reaches.step_mem_write_ptsTo (cfg := cfg) (pc := pc)
    (nextPc := pc + BitVec.ofNat 64 bs.length) (addr := addr) (bs := bs)
    (inst := .mov .D32 (.mem (baseDispAddr base disp)) (.imm imm))
    (rb := rb) (rb' := rb) (bsOld := AsmCore.leBytes32 oldV)
    (bsNew := AsmCore.leBytes32 (imm.truncate 32))
    (ug := 0#16) (uf := RFlagsMask.none) hNoExt hpos hle15 hdec rfl (by
      intro s hrun hrip hreg hcanW _ _
      have haddr : X86.evalAddr s (baseDispAddr base disp) bs.length = addr := by
        subst hreg; simp [addr, baseDispAddr, X86.evalAddr, X86.evalEffectiveOffset,
          X86Regs.ofState, X86Regs.readReg64, X86.CpuState.readReg64]
      have hcanW4 : s.mem.canWrite addr 4 = true := by simpa [AsmCore.leBytes32] using hcanW
      have htr : (imm &&& 0xffffffff#64).truncate 32 = imm.truncate 32 := by
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        have hmask : (0xffffffff#64 : BitVec 64).getLsbD i = true := by
          revert i hi; decide
        simp only [BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_and, hi,
          decide_true, Bool.true_and, hmask, Bool.and_true]
      simp only [X86.execInstPure, X86.execInstWithSvc, X86.readOperand, X86.writeRmOperand,
        X86.writeOpSize, X86.OpSize.bytes, X86.opSizeMask, haddr, hcanW4, htr, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, hrip, AtomSep.write32_eq_writeBytes_core]
      exact mem_write_pure_obligations_lsd (bs := AsmCore.leBytes32 (imm.truncate 32)) hrun hreg
        (by simp [AsmCore.leBytes32]))
  exact X86.Reaches.mono_post (fun pc' => X86.sepConj_mono_right _ elim_agree0_lsd) hraw

private theorem step_cmp_mem64_imm {cfg : RunCfg} {pc disp imm : BitVec 64}
    {bs : List (BitVec 8)} {base : Reg64} {rb : X86Regs} {q : Dfrac} {v : BitVec 64}
    (hNoExt : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs =
      some (.alu .cmp .Q64 (.mem (baseDispAddr base disp)) (.imm imm), bs.length)) :
    let addr := rb.readReg64 base + disp
    let rf := (X86.computeSub .Q64 v imm false rb.rflags.df).2
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU64 addr q v)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.setRFlags rf) ∗ X86.ptsToU64 addr q v) := by
  intro addr rf
  have hraw := X86.Reaches.step_mem_read (cfg := cfg) (pc := pc)
    (nextPc := pc + BitVec.ofNat 64 bs.length) (addr := addr) (bs := bs)
    (inst := .alu .cmp .Q64 (.mem (baseDispAddr base disp)) (.imm imm))
    (rb := rb) (rb' := rb.setRFlags rf) (q := q) (memBs := AsmCore.leBytes64 v)
    (ug := 0#16) (uf := RFlagsMask.none) hNoExt hpos hle15 hdec (by
      intro s hrun hrip hreg hcanR hbytes
      have haddr : X86.evalAddr s (baseDispAddr base disp) bs.length = addr := by
        subst hreg; simp [addr, baseDispAddr, X86.evalAddr, X86.evalEffectiveOffset,
          X86Regs.ofState, X86Regs.readReg64, X86.CpuState.readReg64]
      have hcanR8 : s.mem.canRead addr 8 = true := by simpa using hcanR
      have hrd : s.mem.read64 addr = v := mem_read64_of_leBytes64_lsd hbytes
      simp only [X86.execInstPure, X86.execInstWithSvc, X86.evalAlu, X86.readRmOperand,
        X86.readOperand, X86.readOpSize, X86.OpSize.bytes, haddr,
        X86.opSizeMask, hcanR8, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hrd,
        bv64_and_mask64_lsd, X86.CpuState.setRip, X86.CpuState.setRFlags, hrip]
      subst hreg
      simp [hrun, rf, X86Regs.ofState, X86Regs.setRFlags])
  exact X86.Reaches.mono_post (fun pc' => X86.sepConj_mono_right _ elim_agree0_lsd) hraw

private theorem step_inc_mem64 {cfg : RunCfg} {pc disp v : BitVec 64}
    {bs : List (BitVec 8)} {base : Reg64} {rb : X86Regs}
    (hNoExt : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs =
      some (.unary .inc .Q64 (.mem (baseDispAddr base disp)), bs.length)) :
    let addr := rb.readReg64 base + disp
    let vNew := (X86.computeAdd .Q64 v 1#64 false rb.rflags.df).1
    let rf := { (X86.computeAdd .Q64 v 1#64 false rb.rflags.df).2 with cf := rb.rflags.cf }
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU64 addr .full v)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.setRFlags rf) ∗ X86.ptsToU64 addr .full vNew) := by
  intro addr vNew rf
  have hraw := X86.Reaches.step_mem_write_ptsTo (cfg := cfg) (pc := pc)
    (nextPc := pc + BitVec.ofNat 64 bs.length) (addr := addr) (bs := bs)
    (inst := .unary .inc .Q64 (.mem (baseDispAddr base disp)))
    (rb := rb) (rb' := rb.setRFlags rf) (bsOld := AsmCore.leBytes64 v)
    (bsNew := AsmCore.leBytes64 vNew) (ug := 0#16) (uf := RFlagsMask.none)
    hNoExt hpos hle15 hdec (by simp) (by
      intro s hrun hrip hreg hcanW hcanR hbytes
      have haddr : X86.evalAddr s (baseDispAddr base disp) bs.length = addr := by
        subst hreg; simp [addr, baseDispAddr, X86.evalAddr, X86.evalEffectiveOffset,
          X86Regs.ofState, X86Regs.readReg64, X86.CpuState.readReg64]
      have hcanR8 : s.mem.canRead addr 8 = true := by simpa using hcanR
      have hcanW8 : s.mem.canWrite addr 8 = true := by simpa using hcanW
      have hrd : s.mem.read64 addr = v := mem_read64_of_leBytes64_lsd hbytes
      simp only [X86.execInstPure, X86.execInstWithSvc, X86.evalUnary, X86.readRmOperand,
        X86.writeRmOperand, X86.readOpSize, X86.writeOpSize, X86.OpSize.bytes, haddr,
        hcanR8, hcanW8, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hrd,
        hrip, AtomSep.write64_eq_writeBytes_core]
      subst hreg
      have hobs := mem_write_pure_obligations_lsd (s := s.setRFlags rf)
        (nextPc := pc + BitVec.ofNat 64 bs.length) (addr := addr)
        (rb' := (X86Regs.ofState s).setRFlags rf) (bs := AsmCore.leBytes64 vNew) hrun rfl (by simp)
      simpa [vNew, rf, X86Regs.ofState, X86.CpuState.setMem, X86.CpuState.setRFlags, X86.CpuState.setRip] using hobs)
  exact X86.Reaches.mono_post (fun pc' => X86.sepConj_mono_right _ elim_agree0_lsd) hraw

private theorem step_dec_mem32_one {cfg : RunCfg} {pc disp : BitVec 64}
    {bs : List (BitVec 8)} {base : Reg64} {rb : X86Regs}
    (hNoExt : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs =
      some (.unary .dec .D32 (.mem (baseDispAddr base disp)), bs.length)) :
    let addr := rb.readReg64 base + disp
    let rf := { (X86.computeSub .D32 1#64 1#64 false rb.rflags.df).2 with cf := rb.rflags.cf }
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU32 addr .full 1#32)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.setRFlags rf) ∗ X86.ptsToU32 addr .full 0#32) := by
  intro addr rf
  have hraw := X86.Reaches.step_mem_write_ptsTo (cfg := cfg) (pc := pc)
    (nextPc := pc + BitVec.ofNat 64 bs.length) (addr := addr) (bs := bs)
    (inst := .unary .dec .D32 (.mem (baseDispAddr base disp)))
    (rb := rb) (rb' := rb.setRFlags rf) (bsOld := AsmCore.leBytes32 1#32)
    (bsNew := AsmCore.leBytes32 0#32) (ug := 0#16) (uf := RFlagsMask.none)
    hNoExt hpos hle15 hdec (by simp) (by
      intro s hrun hrip hreg hcanW hcanR hbytes
      have haddr : X86.evalAddr s (baseDispAddr base disp) bs.length = addr := by
        subst hreg; simp [addr, baseDispAddr, X86.evalAddr, X86.evalEffectiveOffset,
          X86Regs.ofState, X86Regs.readReg64, X86.CpuState.readReg64]
      have hcanR4 : s.mem.canRead addr 4 = true := by simpa using hcanR
      have hcanW4 : s.mem.canWrite addr 4 = true := by simpa using hcanW
      have hrd : s.mem.read32 addr = 1#32 := mem_read32_of_leBytes32_lsd hbytes
      have h1z : (1#32 : BitVec 32).zeroExtend 64 = 1#64 := by decide
      have hz32 : ((X86.computeSub .D32 1#64 1#64 false s.rflags.df).1).truncate 32 = 0#32 := by
        cases s.rflags.df <;> decide
      have hsub1 : (X86.computeSub .D32 1#64 1#64 false s.rflags.df).1 = 0#64 := by
        cases s.rflags.df <;> decide
      simp only [X86.execInstPure, X86.execInstWithSvc, X86.evalUnary, X86.readRmOperand,
        X86.writeRmOperand, X86.readOpSize, X86.writeOpSize, X86.OpSize.bytes, haddr,
        hcanR4, hcanW4, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hrd, h1z, hsub1,
        hrip, AtomSep.write32_eq_writeBytes_core]
      subst hreg
      have h0tr : (0#64 : BitVec 64).truncate 32 = 0#32 := by decide
      rw [h0tr]
      have hobs := mem_write_pure_obligations_lsd (s := s.setRFlags rf)
        (nextPc := pc + BitVec.ofNat 64 bs.length) (addr := addr)
        (rb' := (X86Regs.ofState s).setRFlags rf) (bs := AsmCore.leBytes32 0#32) hrun rfl (by simp)
      simpa [rf, X86Regs.ofState, X86.CpuState.setMem, X86.CpuState.setRFlags, X86.CpuState.setRip] using hobs)
  exact X86.Reaches.mono_post (fun pc' => X86.sepConj_mono_right _ elim_agree0_lsd) hraw

private theorem matchVerbatimGap_spec :
    ∀ (n : Nat) (a s a' s' : List (BitVec 8)),
      matchVerbatimGap n a s = some (a', s') →
      n ≤ a.length ∧ n ≤ s.length ∧ a' = a.drop n ∧ s' = s.drop n ∧ a.take n = s.take n
  | 0, a, s, a', s', h => by
    simp [matchVerbatimGap] at h
    exact ⟨Nat.zero_le _, Nat.zero_le _, h.1.symm, h.2.symm, rfl⟩
  | n + 1, [], _, _, _, h => by simp [matchVerbatimGap] at h
  | n + 1, _ :: _, [], _, _, h => by simp [matchVerbatimGap] at h
  | n + 1, a0 :: aRest, s0 :: ss, a', s', h => by
    simp only [matchVerbatimGap] at h
    split at h
    · rename_i heq
      have h0 : a0 = s0 := eq_of_beq heq
      obtain ⟨ha, hs, ha', hs', ht⟩ := matchVerbatimGap_spec n aRest ss a' s' h
      exact ⟨Nat.succ_le_succ ha, Nat.succ_le_succ hs, by simpa using ha', by simpa using hs',
        by simp [h0, ht]⟩
    · cases h

private theorem signExtend64_relocWord32_tlsgd {sBase : BitVec 64}
    (hrange : X86.Obj.relocInRange .tlsgd 0#64 sBase (-4) = true) :
    (X86.Obj.relocWord32 .tlsgd 0#64 sBase (-4)).signExtend 64 = sBase := by
  simp only [X86.Obj.relocInRange, X86.Obj.inSigned32Range, X86.Obj.relocWord32,
    Bool.and_eq_true, decide_eq_true_eq] at hrange ⊢
  have h0 : BitVec.ofInt 64 (-4 + 4) = 0#64 := by decide
  rw [h0, BitVec.add_zero]
  have h1 : -2 ^ 31 ≤ sBase.toInt := by omega
  have h2 : sBase.toInt < 2 ^ 31 := by omega
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by omega), BitVec.toInt_setWidth]
  have hbm : sBase.toInt.bmod (2 ^ 32) = sBase.toInt := by
    rw [Int.bmod_eq_of_le (by omega) (by omega)]
  have hmod : (sBase.toNat : Int).bmod (2 ^ 32) = sBase.toInt.bmod (2 ^ 32) := by
    rw [BitVec.toInt_eq_toNat_cond]
    split
    · rfl
    · simp only [Int.bmod]
      have hrem : ((sBase.toNat : Int) - ((2 ^ 64 : Nat) : Int)) % ((2 ^ 32 : Nat) : Int) =
          (sBase.toNat : Int) % ((2 ^ 32 : Nat) : Int) := by omega
      rw [hrem]
  rw [hmod, hbm]

private theorem head_tlsgd_extract {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {r1 r2 : RelocSite} {rest : List RelocSite}
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hsort : sortRelocsByOffset atom.relocs = r1 :: r2 :: rest)
    (hk1 : r1.kind = .tlsgd) (hadd1 : r1.addend = -4)
    (hcall2 : isTlsGetAddrCallReloc r2 = true) (hoff2 : r2.offset = r1.offset + 8)
    (hge4 : 4 ≤ r1.offset) :
    let sBase := pl.codeTargetBase r1.target
    let tpoff32 := X86.Obj.relocWord32 .tlsgd 0#64 sBase (-4)
    tpoff32.signExtend 64 = sBase ∧
    (slice.drop (r1.offset - 4)).take 16 = X86.Obj.tlsGdLe16Bytes tpoff32 ∧
    codeAtomRealizesBytes pl (pl.atomAddr atom.id) (r1.offset + 12)
      (atom.bytes.drop (r1.offset + 12)) (slice.drop (r1.offset + 12)) rest = true := by
  intro sBase tpoff32
  simp only [codeAtomRealizesSlice, Bool.and_eq_true] at hreal
  have hbytes := hreal.2
  rw [hsort] at hbytes
  simp only [codeAtomRealizesBytes, hk1, X86.Obj.RelocKind.isGotPcRel, Bool.false_eq_true,
    ↓reduceIte, beq_self_eq_true, hcall2, hoff2, Bool.true_and, Nat.zero_le, hge4, and_self,
    decide_true, Nat.sub_zero] at hbytes
  cases hgap : matchVerbatimGap (r1.offset - 4) atom.bytes slice with
  | none => simp [hgap] at hbytes
  | some p =>
    rcases p with ⟨aWin, sWin⟩
    simp only [hgap] at hbytes
    obtain ⟨_, _, haWin, hsWin, _⟩ := matchVerbatimGap_spec _ _ _ _ _ hgap
    split at hbytes
    · simp only [Bool.and_eq_true] at hbytes
      have hchk := hbytes.1
      have htail := hbytes.2
      simp only [checkTlsGdWindow16, Bool.and_eq_true, beq_iff_eq] at hchk
      have hrange : X86.Obj.relocInRange .tlsgd 0#64 sBase (-4) = true := by
        simpa [sBase, hadd1] using hchk.1.2
      have hwin : sWin.take 16 = X86.Obj.tlsGdLe16Bytes tpoff32 := by
        simpa [sBase, tpoff32, hadd1] using hchk.2
      have hdrop16 : ∀ xs : List (BitVec 8), (xs.drop (r1.offset - 4)).drop 16 = xs.drop (r1.offset + 12) := by
        intro xs; rw [List.drop_drop]; congr 1; omega
      refine ⟨signExtend64_relocWord32_tlsgd hrange, by simpa [hsWin] using hwin, ?_⟩
      simpa [haWin, hsWin, hdrop16] using htail
    · simp at hbytes

private theorem decode_lea_rax_rax_disp32_bytes (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x48#8, 0x8d#8, 0x80#8, b0, b1, b2, b3] =
      some (.lea .Q64 .rax (baseDispAddr .rax ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64)), 7) := by
  rw [← bv32_append_eq_word32OfBytesLE]
  rfl

private theorem word32OfBytesLE_leBytes32_local (w : BitVec 32) :
    X86.Obj.word32OfBytesLE (X86.Obj.leBytes32 w) 0 = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [X86.Obj.leBytes32, X86.Obj.word32OfBytesLE, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  have hcases : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) := by omega
  rcases hcases with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [h]
  · have : ¬(i < 8) := by omega
    have : i - 8 < 8 := by omega
    have : 8 + (i - 8) = i := by omega
    simp_all
  · have : ¬(i < 8) := by omega
    have : ¬(i - 8 < 8) := by omega
    have : i - 8 - 8 < 8 := by omega
    have : 16 + (i - 8 - 8) = i := by omega
    simp_all
  · have hlt1 : ¬(i < 8) := by omega
    have hlt2 : ¬(i - 8 < 8) := by omega
    have hlt3 : ¬(i - 8 - 8 < 8) := by omega
    have hlt4 : i - 8 - 8 - 8 < 8 := by omega
    have hadd : 24 + (i - 8 - 8 - 8) = i := by omega
    simp only [hlt1, hlt2, hlt3, ↓reduceIte, hlt4, hadd, decide_true, Bool.true_and]

private theorem rflags_writeReg64 (rb : X86Regs) (r : Reg64) (v : BitVec 64) :
    (rb.writeReg64 r v).rflags = rb.rflags := rfl

private theorem rflags_setRFlags (rb : X86Regs) (rf : X86.RFlags) :
    (rb.setRFlags rf).rflags = rf := rfl

private theorem sysvPreserved_callee_regs {rb rb' : X86Regs} (h : SysvPreserved sysv6Cc rb rb') :
    rb'.rflags.df = rb.rflags.df ∧
    rb'.readReg64 .rbx = rb.readReg64 .rbx ∧ rb'.readReg64 .rbp = rb.readReg64 .rbp ∧
    rb'.readReg64 .r12 = rb.readReg64 .r12 ∧ rb'.readReg64 .r13 = rb.readReg64 .r13 ∧
    rb'.readReg64 .r14 = rb.readReg64 .r14 ∧ rb'.readReg64 .r15 = rb.readReg64 .r15 := by
  rcases h with ⟨_, hdf, hcs⟩
  have hget : ∀ r : Reg64, X86Loc.gpr r ∈ sysv6Cc.preservedLocs →
      rb'.readReg64 r = rb.readReg64 r := fun r hr => by
    have h0 := hcs (.gpr r) hr
    simpa [x86LocEnv] using h0
  exact ⟨hdf,
    hget .rbx (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs]),
    hget .rbp (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs]),
    hget .r12 (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs]),
    hget .r13 (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs]),
    hget .r14 (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs]),
    hget .r15 (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])⟩

private theorem computeAdd_Q64_val (a b : BitVec 64) (df : Bool) :
    (X86.computeAdd .Q64 a b false df).1 = a + b := by
  simp [X86.computeAdd, X86.opSizeMask, bv64_and_mask64_lsd]; bv_omega

private theorem computeSub_Q64_val (a b : BitVec 64) (df : Bool) :
    (X86.computeSub .Q64 a b false df).1 = a - b := by
  simp [X86.computeSub, X86.opSizeMask, bv64_and_mask64_lsd]

private theorem reaches_done {cfg : RunCfg} {pc : BitVec 64} {P : X86.SepProp}
    {post : BitVec 64 → X86.SepProp} (h : P ⊢ post pc) : X86.Reaches cfg pc P post :=
  X86.Reaches.mono_post (fun _ => X86.pure_sepConj_elim_left fun heq => heq ▸ h)
    (X86.Reaches.refl cfg pc P)

private theorem step_r {cfg : RunCfg} {base : BitVec 64} {off : Nat} {bs : List (BitVec 8)}
    {C Csub F : X86.SepProp} {rb rb' : X86Regs} {post : BitVec 64 → X86.SepProp}
    [X86.SepPersistent C]
    (hc : C ⊢ Csub)
    (hstep : X86.Reaches cfg (base + BitVec.ofNat 64 off) (Csub ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = (base + BitVec.ofNat 64 off) + BitVec.ofNat 64 bs.length⌝ ∗ X86.regsOwn rb'))
    (hk : X86.Reaches cfg (base + BitVec.ofNat 64 (off + bs.length)) (C ∗ X86.regsOwn rb' ∗ F) post) :
    X86.Reaches cfg (base + BitVec.ofNat 64 off) (C ∗ X86.regsOwn rb ∗ F) post :=
  step_bind hc hstep X86.Entails.rfl (by
    have hpc : (base + BitVec.ofNat 64 off) + BitVec.ofNat 64 bs.length =
        base + BitVec.ofNat 64 (off + bs.length) := by bv_omega
    exact hpc ▸ hk)

private theorem step_r_to {cfg : RunCfg} {pc pcNext : BitVec 64} (pcTarget : BitVec 64)
    {C Csub F : X86.SepProp} {rb rb' : X86Regs} {post : BitVec 64 → X86.SepProp}
    [X86.SepPersistent C]
    (hc : C ⊢ Csub)
    (hstep : X86.Reaches cfg pc (Csub ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pcNext⌝ ∗ X86.regsOwn rb'))
    (hpc : pcNext = pcTarget)
    (hk : X86.Reaches cfg pcTarget (C ∗ X86.regsOwn rb' ∗ F) post) :
    X86.Reaches cfg pc (C ∗ X86.regsOwn rb ∗ F) post :=
  step_bind hc hstep X86.Entails.rfl (hpc ▸ hk)

private theorem step_m {cfg : RunCfg} {base : BitVec 64} {off : Nat} {bs : List (BitVec 8)}
    {C Csub M M' F F' : X86.SepProp} {rb rb' : X86Regs} {post : BitVec 64 → X86.SepProp}
    [X86.SepPersistent C]
    (hc : C ⊢ Csub)
    (hstep : X86.Reaches cfg (base + BitVec.ofNat 64 off) (Csub ∗ X86.regsOwn rb ∗ M)
      (fun pc' => ⌜pc' = (base + BitVec.ofNat 64 off) + BitVec.ofNat 64 bs.length⌝ ∗ X86.regsOwn rb' ∗ M'))
    (hmem : F ⊢ M ∗ F')
    (hk : X86.Reaches cfg (base + BitVec.ofNat 64 (off + bs.length)) (C ∗ X86.regsOwn rb' ∗ (M' ∗ F')) post) :
    X86.Reaches cfg (base + BitVec.ofNat 64 off) (C ∗ X86.regsOwn rb ∗ F) post :=
  step_bind hc hstep
    (X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ hmem))
      (X86.sepConj_mono_right _ (X86.Entails.of_eq (X86.sepConj_assoc _ _ _).symm)))
    (by
      have hpc : (base + BitVec.ofNat 64 off) + BitVec.ofNat 64 bs.length =
          base + BitVec.ofNat 64 (off + bs.length) := by bv_omega
      exact hpc ▸ X86.Reaches.mono_pre
        (X86.sepConj_mono_right _ (X86.Entails.of_eq (X86.sepConj_assoc _ _ _))) hk)

private theorem step_m_to {cfg : RunCfg} {pc pcNext : BitVec 64} (pcTarget : BitVec 64)
    {C Csub M M' F F' : X86.SepProp} {rb rb' : X86Regs} {post : BitVec 64 → X86.SepProp}
    [X86.SepPersistent C]
    (hc : C ⊢ Csub)
    (hstep : X86.Reaches cfg pc (Csub ∗ X86.regsOwn rb ∗ M)
      (fun pc' => ⌜pc' = pcNext⌝ ∗ X86.regsOwn rb' ∗ M'))
    (hmem : F ⊢ M ∗ F')
    (hpc : pcNext = pcTarget)
    (hk : X86.Reaches cfg pcTarget (C ∗ X86.regsOwn rb' ∗ (M' ∗ F')) post) :
    X86.Reaches cfg pc (C ∗ X86.regsOwn rb ∗ F) post :=
  step_bind hc hstep
    (X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ hmem))
      (X86.sepConj_mono_right _ (X86.Entails.of_eq (X86.sepConj_assoc _ _ _).symm)))
    (hpc ▸ X86.Reaches.mono_pre
      (X86.sepConj_mono_right _ (X86.Entails.of_eq (X86.sepConj_assoc _ _ _))) hk)

private theorem step_m_exists {cfg : RunCfg} {base : BitVec 64} {off : Nat} {bs : List (BitVec 8)}
    {C Csub M F F' : X86.SepProp} {rb : X86Regs} {p : X86Regs → Prop} {M' : X86Regs → X86.SepProp}
    {post : BitVec 64 → X86.SepProp} [X86.SepPersistent C]
    (hc : C ⊢ Csub)
    (hstep : X86.Reaches cfg (base + BitVec.ofNat 64 off) (Csub ∗ X86.regsOwn rb ∗ M)
      (fun pc' => ⌜pc' = (base + BitVec.ofNat 64 off) + BitVec.ofNat 64 bs.length⌝ ∗ ∃ₛ rb' : X86Regs, ⌜p rb'⌝ ∗ X86.regsOwn rb' ∗ M' rb'))
    (hmem : F ⊢ M ∗ F')
    (hk : ∀ rb' : X86Regs, p rb' → X86.Reaches cfg (base + BitVec.ofNat 64 (off + bs.length)) (C ∗ X86.regsOwn rb' ∗ (M' rb' ∗ F')) post) :
    X86.Reaches cfg (base + BitVec.ofNat 64 off) (C ∗ X86.regsOwn rb ∗ F) post :=
  step_bind_exists_pure hc hstep
    (X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ hmem))
      (X86.sepConj_mono_right _ (X86.Entails.of_eq (X86.sepConj_assoc _ _ _).symm)))
    (fun rb' hp => by
      have hpc : (base + BitVec.ofNat 64 off) + BitVec.ofNat 64 bs.length =
          base + BitVec.ofNat 64 (off + bs.length) := by bv_omega
      exact hpc ▸ X86.Reaches.mono_pre
        (X86.sepConj_mono_right _ (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)))
        (hk rb' hp))

private theorem step_rb_let {cfg : RunCfg} {pc : BitVec 64} {C F : X86.SepProp}
    {rb : X86Regs} {post : BitVec 64 → X86.SepProp}
    (hk : ∀ rb' : X86Regs, rb' = rb → X86.Reaches cfg pc (C ∗ X86.regsOwn rb' ∗ F) post) :
    X86.Reaches cfg pc (C ∗ X86.regsOwn rb ∗ F) post :=
  hk rb rfl

private theorem step_push_val {cfg : RunCfg} {base : BitVec 64} {off : Nat} {bs : List (BitVec 8)}
    {C F F' : X86.SepProp} {src : Reg64} {rb : X86Regs} {rspCur rspNext val : BitVec 64}
    {post : BitVec 64 → X86.SepProp} [X86.SepPersistent C]
    (hc : C ⊢ X86.codeAt (base + BitVec.ofNat 64 off) bs)
    (hext : cfg.prog.externAt? (base + BitVec.ofNat 64 off) = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.push .Q64 (.reg src), bs.length))
    (hrsp : rb.readReg64 .rsp = rspCur)
    (hnext : rspCur - 8#64 = rspNext)
    (hval : rb.readReg64 src = val)
    (hmem : F ⊢ X86.ptsToUninit rspNext 8 ∗ F')
    (hk : X86.Reaches cfg (base + BitVec.ofNat 64 (off + bs.length))
      (C ∗ X86.regsOwn (rb.writeReg64 .rsp rspNext) ∗ (X86.ptsToU64 rspNext .full val ∗ F')) post) :
    X86.Reaches cfg (base + BitVec.ofNat 64 off) (C ∗ X86.regsOwn rb ∗ F) post := by
  have hstep := X86.step_push_reg64 (cfg := cfg) (pc := base + BitVec.ofNat 64 off) (bs := bs)
    (src := src) (rb := rb) hext hpos hle15 hdec
  dsimp only at hstep
  rw [hrsp, hnext, hval] at hstep
  exact step_m hc hstep hmem hk

private theorem step_pop_val {cfg : RunCfg} {base : BitVec 64} {off : Nat} {bs : List (BitVec 8)}
    {C F F' : X86.SepProp} {dst : Reg64} {rb : X86Regs} {q : Dfrac} {rspCur rspNext v : BitVec 64}
    {post : BitVec 64 → X86.SepProp} [X86.SepPersistent C]
    (hc : C ⊢ X86.codeAt (base + BitVec.ofNat 64 off) bs)
    (hext : cfg.prog.externAt? (base + BitVec.ofNat 64 off) = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.pop .Q64 (.reg dst), bs.length))
    (hrsp : rb.readReg64 .rsp = rspCur)
    (hnext : rspCur + 8#64 = rspNext)
    (hmem : F ⊢ X86.ptsToU64 rspCur q v ∗ F')
    (hk : X86.Reaches cfg (base + BitVec.ofNat 64 (off + bs.length))
      (C ∗ X86.regsOwn ((rb.writeReg64 .rsp rspNext).writeReg64 dst v) ∗ (X86.ptsToU64 rspCur q v ∗ F')) post) :
    X86.Reaches cfg (base + BitVec.ofNat 64 off) (C ∗ X86.regsOwn rb ∗ F) post := by
  have hstep := X86.step_pop_reg64 (cfg := cfg) (pc := base + BitVec.ofNat 64 off) (bs := bs)
    (dst := dst) (rb := rb) (q := q) (v := v) hext hpos hle15 hdec
  dsimp only at hstep
  rw [hrsp, hnext] at hstep
  exact step_m hc hstep hmem hk

private theorem step_ret_val {cfg : RunCfg} {base : BitVec 64} {off : Nat}
    {C F F' : X86.SepProp} {rb : X86Regs} {rsp0 retAddr : BitVec 64}
    {post : BitVec 64 → X86.SepProp} [X86.SepPersistent C]
    (hc : C ⊢ X86.codeAt (base + BitVec.ofNat 64 off) [0xc3#8])
    (hext : cfg.prog.externAt? (base + BitVec.ofNat 64 off) = none)
    (hrsp : rb.readReg64 .rsp = rsp0)
    (hmem : F ⊢ X86.retSlot rsp0 retAddr ∗ F')
    (hk : X86.Reaches cfg retAddr
      (C ∗ X86.regsOwn (rb.writeReg64 .rsp (rsp0 + 8#64)) ∗ (X86.retSlot rsp0 retAddr ∗ F')) post) :
    X86.Reaches cfg (base + BitVec.ofNat 64 off) (C ∗ X86.regsOwn rb ∗ F) post := by
  have hstep := X86.step_ret (cfg := cfg) (pc := base + BitVec.ofNat 64 off)
    (rb := rb) (retAddr := retAddr) (q := .full) hext
  dsimp only at hstep
  rw [hrsp] at hstep
  have hmem' : F ⊢ X86.ptsToU64 rsp0 .full retAddr ∗ F' := hmem
  exact step_m_to retAddr hc hstep hmem' rfl hk

private theorem step_store64_uninit_val {cfg : RunCfg} {base : BitVec 64} {off : Nat} {bs : List (BitVec 8)}
    {C F F' : X86.SepProp} {baseReg src : Reg64} {disp addr val : BitVec 64} {rb : X86Regs}
    {post : BitVec 64 → X86.SepProp} [X86.SepPersistent C]
    (hc : C ⊢ X86.codeAt (base + BitVec.ofNat 64 off) bs)
    (hext : cfg.prog.externAt? (base + BitVec.ofNat 64 off) = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .Q64 (.mem (baseDispAddr baseReg disp)) (.reg src), bs.length))
    (haddr : rb.readReg64 baseReg + disp = addr)
    (hval : rb.readReg64 src = val)
    (hmem : F ⊢ X86.ptsToUninit addr 8 ∗ F')
    (hk : X86.Reaches cfg (base + BitVec.ofNat 64 (off + bs.length))
      (C ∗ X86.regsOwn rb ∗ (X86.ptsToU64 addr .full val ∗ F')) post) :
    X86.Reaches cfg (base + BitVec.ofNat 64 off) (C ∗ X86.regsOwn rb ∗ F) post := by
  have hstep := step_mov_mem64_reg64_uninit (cfg := cfg) (pc := base + BitVec.ofNat 64 off)
    (disp := disp) (bs := bs) (base := baseReg) (src := src) (rb := rb) hext hpos hle15 hdec
  dsimp only at hstep
  rw [haddr, hval] at hstep
  exact step_m hc hstep hmem hk

private theorem step_bupd_sub {cfg : RunCfg} {pc : BitVec 64} {C P Q F F' : X86.SepProp}
    {rb : X86Regs} {post : BitVec 64 → X86.SepProp}
    (hmem : F ⊢ P ∗ F') (hb : P ⊢ |==> Q)
    (hk : X86.Reaches cfg pc (C ∗ X86.regsOwn rb ∗ (Q ∗ F')) post) :
    X86.Reaches cfg pc (C ∗ X86.regsOwn rb ∗ F) post := by
  refine X86.reaches_bupd ?_ hk
  refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ hmem)) ?_
  refine X86.Entails.trans (by sep_perm : _ ⊢ P ∗ (C ∗ X86.regsOwn rb ∗ F')) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ hb) ?_
  refine X86.Entails.trans (X86.bupd_frame_r _ _) ?_
  exact X86.bupd_mono (by sep_perm)

private theorem step_uninit_slot {cfg : RunCfg} {pc addr v : BitVec 64} {C F F' : X86.SepProp}
    {rb : X86Regs} {post : BitVec 64 → X86.SepProp}
    (hmem : F ⊢ X86.ptsToU64 addr .full v ∗ F')
    (hk : X86.Reaches cfg pc (C ∗ X86.regsOwn rb ∗ (X86.ptsToUninit addr 8 ∗ F')) post) :
    X86.Reaches cfg pc (C ∗ X86.regsOwn rb ∗ F) post :=
  step_bupd_sub hmem (ptsToU64_to_uninit _ _) hk

private theorem codeAt_chunk_sub {base : BitVec 64} {slice chunk sub : List (BitVec 8)}
    {chunkOff off len : Nat}
    (hchunk : X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 chunkOff) chunk)
    (hge : chunkOff ≤ off) (hoff : (off - chunkOff) + len ≤ chunk.length)
    (heq : (chunk.drop (off - chunkOff)).take len = sub) :
    X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 off) sub := by
  have h1 : chunk = (chunk.take (off - chunkOff) ++ sub) ++
      chunk.drop ((off - chunkOff) + len) := by
    rw [← heq, List.append_assoc,
      show chunk.drop ((off - chunkOff) + len) = (chunk.drop (off - chunkOff)).drop len by
        rw [List.drop_drop, Nat.add_comm],
      List.take_append_drop, List.take_append_drop]
  refine X86.Entails.trans hchunk ?_
  refine X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup _)) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.codeAt_length_le _ _)) ?_
  refine X86.pure_sepConj_elim_left fun hclen => ?_
  have htakeLen : (chunk.take (off - chunkOff)).length = off - chunkOff := by
    rw [List.length_take]; omega
  have hsubLen : sub.length = len := by
    rw [← heq, List.length_take, List.length_drop]; omega
  have hdropLen : (chunk.drop ((off - chunkOff) + len)).length = chunk.length - ((off - chunkOff) + len) :=
    List.length_drop
  have hb12 : (chunk.take (off - chunkOff) ++ sub).length +
      (chunk.drop ((off - chunkOff) + len)).length ≤ 2 ^ 64 := by
    rw [List.length_append, htakeLen, hsubLen, hdropLen]; omega
  have hb1 : (chunk.take (off - chunkOff)).length + sub.length ≤ 2 ^ 64 := by
    rw [htakeLen, hsubLen]; omega
  have haddr : base + BitVec.ofNat 64 chunkOff + BitVec.ofNat 64 (off - chunkOff) =
      base + BitVec.ofNat 64 off := by
    have hnat : chunkOff + (off - chunkOff) = off := by omega
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, hnat]
  rw [h1, X86.codeAt_append hb12, X86.codeAt_append hb1, htakeLen, haddr]
  exact X86.Entails.trans (X86.sepConj_elim_left _ _) (X86.sepConj_elim_right _ _)

private theorem step_xor32_self_r {cfg : RunCfg} {base : BitVec 64} {off : Nat} {bs : List (BitVec 8)}
    {C F : X86.SepProp} {r : Reg64} {rb : X86Regs} {post : BitVec 64 → X86.SepProp}
    [X86.SepPersistent C]
    (hc : C ⊢ X86.codeAt (base + BitVec.ofNat 64 off) bs)
    (hext : cfg.prog.externAt? (base + BitVec.ofNat 64 off) = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .xor .D32 (.reg r) (.reg r), bs.length))
    (hk : ∀ rb' : X86Regs,
      rb'.readReg64 r = 0#64 →
      (∀ r2 : Reg64, r2 ≠ r → rb'.readReg64 r2 = rb.readReg64 r2) →
      rb'.rflags.df = rb.rflags.df →
      X86.Reaches cfg (base + BitVec.ofNat 64 (off + bs.length)) (C ∗ X86.regsOwn rb' ∗ F) post) :
    X86.Reaches cfg (base + BitVec.ofNat 64 off) (C ∗ X86.regsOwn rb ∗ F) post := by
  have hstep := step_xor_reg32_self (cfg := cfg) (pc := base + BitVec.ofNat 64 off)
    (bs := bs) (r := r) (rb := rb) hext hpos hle15 hdec
  dsimp only at hstep
  have hpcEq : base + BitVec.ofNat 64 off + BitVec.ofNat 64 bs.length =
      base + BitVec.ofNat 64 (off + bs.length) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine step_bind hc hstep X86.Entails.rfl ?_
  rw [hpcEq]
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (∃ₛ rb' : X86Regs,
      ⌜X86Regs.agreeExcept 0#16 { af := true }
        ((rb.writeReg64 r 0#64).setRFlags (computeLogicFlags .D32 0#64 rb.rflags.df).1) rb'⌝ ∗
      X86.regsOwn rb') ∗ (C ∗ F)) ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.Reaches.exists_left fun rb' => ?_
  refine X86.Reaches.mono_pre (by sep_perm) ?_
  refine X86.Reaches.pure_left fun hagr => ?_
  refine X86.Reaches.mono_pre (by sep_perm) ?_
  simp only [X86Regs.agreeExcept, X86.RegFile.agreeExcept, X86.RFlags.agreeExcept] at hagr
  rcases hagr with ⟨hregs, _, ⟨_, _, _, _, _, _, hdf0⟩, _⟩
  have hr : rb'.readReg64 r = 0#64 := by
    have h0 := hregs r (by simp)
    change ((rb.writeReg64 r 0#64).setRFlags _).readReg64 r = rb'.readReg64 r at h0
    rw [← h0]; simp only [↓readReg64_setRFlags, ↓readReg64_writeReg64_self]
  have hne : ∀ r2 : Reg64, r2 ≠ r → rb'.readReg64 r2 = rb.readReg64 r2 := by
    intro r2 hne2
    have h0 := hregs r2 (by simp)
    change ((rb.writeReg64 r 0#64).setRFlags _).readReg64 r2 = rb'.readReg64 r2 at h0
    rw [← h0, readReg64_setRFlags]
    exact readReg64_writeReg64_of_ne rb hne2.symm 0#64
  have hdf : rb'.rflags.df = rb.rflags.df := by
    rw [← hdf0]; rfl
  exact X86.Reaches.mono_pre (by sep_perm) (hk rb' hr hne hdf)

private theorem step_store64_imm_ptsTo_val {cfg : RunCfg} {base : BitVec 64} {off : Nat} {bs : List (BitVec 8)}
    {C F F' : X86.SepProp} {baseReg : Reg64} {disp imm addr oldV : BitVec 64} {rb : X86Regs}
    {post : BitVec 64 → X86.SepProp} [X86.SepPersistent C]
    (hc : C ⊢ X86.codeAt (base + BitVec.ofNat 64 off) bs)
    (hext : cfg.prog.externAt? (base + BitVec.ofNat 64 off) = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .Q64 (.mem (baseDispAddr baseReg disp)) (.imm imm), bs.length))
    (haddr : rb.readReg64 baseReg + disp = addr)
    (hmem : F ⊢ X86.ptsToU64 addr .full oldV ∗ F')
    (hk : X86.Reaches cfg (base + BitVec.ofNat 64 (off + bs.length))
      (C ∗ X86.regsOwn rb ∗ (X86.ptsToU64 addr .full imm ∗ F')) post) :
    X86.Reaches cfg (base + BitVec.ofNat 64 off) (C ∗ X86.regsOwn rb ∗ F) post := by
  have hstep := step_mov_mem64_imm_ptsTo_w5 (cfg := cfg) (pc := base + BitVec.ofNat 64 off)
    (disp := disp) (imm := imm) (bs := bs) (base := baseReg) (rb := rb) (oldV := oldV)
    hext hpos hle15 hdec
  dsimp only at hstep
  rw [haddr] at hstep
  exact step_m hc hstep hmem hk

private theorem step_store64_ptsTo_val {cfg : RunCfg} {base : BitVec 64} {off : Nat} {bs : List (BitVec 8)}
    {C F F' : X86.SepProp} {baseReg src : Reg64} {disp addr val vOld : BitVec 64} {rb : X86Regs}
    {post : BitVec 64 → X86.SepProp} [X86.SepPersistent C]
    (hc : C ⊢ X86.codeAt (base + BitVec.ofNat 64 off) bs)
    (hext : cfg.prog.externAt? (base + BitVec.ofNat 64 off) = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .Q64 (.mem (baseDispAddr baseReg disp)) (.reg src), bs.length))
    (haddr : rb.readReg64 baseReg + disp = addr)
    (hval : rb.readReg64 src = val)
    (hmem : F ⊢ X86.ptsToU64 addr .full vOld ∗ F')
    (hk : X86.Reaches cfg (base + BitVec.ofNat 64 (off + bs.length))
      (C ∗ X86.regsOwn rb ∗ (X86.ptsToU64 addr .full val ∗ F')) post) :
    X86.Reaches cfg (base + BitVec.ofNat 64 off) (C ∗ X86.regsOwn rb ∗ F) post := by
  have hstep := step_mov_mem64_reg64_ptsTo (cfg := cfg) (pc := base + BitVec.ofNat 64 off)
    (disp := disp) (bs := bs) (base := baseReg) (src := src) (rb := rb) (vOld := vOld)
    hext hpos hle15 hdec
  dsimp only at hstep
  rw [haddr, hval] at hstep
  exact step_m hc hstep hmem hk

private theorem step_store8_ptsTo_val {cfg : RunCfg} {base : BitVec 64} {off : Nat} {bs : List (BitVec 8)}
    {C F F' : X86.SepProp} {baseReg : Reg64} {src : Reg8} {disp addr : BitVec 64} {val oldB : BitVec 8}
    {rb : X86Regs} {post : BitVec 64 → X86.SepProp} [X86.SepPersistent C]
    (hc : C ⊢ X86.codeAt (base + BitVec.ofNat 64 off) bs)
    (hext : cfg.prog.externAt? (base + BitVec.ofNat 64 off) = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .B8 (.mem (baseDispAddr baseReg disp)) (.reg8 src), bs.length))
    (haddr : rb.readReg64 baseReg + disp = addr)
    (hval : rb.readReg8 src = val)
    (hmem : F ⊢ X86.ptsTo addr .full [oldB] ∗ F')
    (hk : X86.Reaches cfg (base + BitVec.ofNat 64 (off + bs.length))
      (C ∗ X86.regsOwn rb ∗ (X86.ptsTo addr .full [val] ∗ F')) post) :
    X86.Reaches cfg (base + BitVec.ofNat 64 off) (C ∗ X86.regsOwn rb ∗ F) post := by
  have hstep := step_mov_mem8_reg8_ptsTo (cfg := cfg) (pc := base + BitVec.ofNat 64 off)
    (disp := disp) (bs := bs) (base := baseReg) (src := src) (rb := rb) (oldB := oldB)
    hext hpos hle15 hdec
  dsimp only at hstep
  rw [haddr, hval] at hstep
  exact step_m hc hstep hmem hk

private theorem step_load64_val {cfg : RunCfg} {base : BitVec 64} {off : Nat} {bs : List (BitVec 8)}
    {C F F' : X86.SepProp} {dst baseReg : Reg64} {disp addr v : BitVec 64} {q : Dfrac} {rb : X86Regs}
    {post : BitVec 64 → X86.SepProp} [X86.SepPersistent C]
    (hc : C ⊢ X86.codeAt (base + BitVec.ofNat 64 off) bs)
    (hext : cfg.prog.externAt? (base + BitVec.ofNat 64 off) = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .Q64 (.reg dst) (.mem (baseDispAddr baseReg disp)), bs.length))
    (haddr : rb.readReg64 baseReg + disp = addr)
    (hmem : F ⊢ X86.ptsToU64 addr q v ∗ F')
    (hk : X86.Reaches cfg (base + BitVec.ofNat 64 (off + bs.length))
      (C ∗ X86.regsOwn (rb.writeReg64 dst v) ∗ (X86.ptsToU64 addr q v ∗ F')) post) :
    X86.Reaches cfg (base + BitVec.ofNat 64 off) (C ∗ X86.regsOwn rb ∗ F) post := by
  have hstep := step_mov_reg64_mem64 (cfg := cfg) (pc := base + BitVec.ofNat 64 off)
    (disp := disp) (bs := bs) (dst := dst) (base := baseReg) (rb := rb) (q := q) (v := v)
    hext hpos hle15 hdec
  dsimp only at hstep
  rw [haddr] at hstep
  exact step_m hc hstep hmem hk

private theorem step_store32_imm_ptsTo_val {cfg : RunCfg} {base : BitVec 64} {off : Nat} {bs : List (BitVec 8)}
    {C F F' : X86.SepProp} {baseReg : Reg64} {disp imm addr : BitVec 64} {oldV newV : BitVec 32} {rb : X86Regs}
    {post : BitVec 64 → X86.SepProp} [X86.SepPersistent C]
    (hc : C ⊢ X86.codeAt (base + BitVec.ofNat 64 off) bs)
    (hext : cfg.prog.externAt? (base + BitVec.ofNat 64 off) = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .D32 (.mem (baseDispAddr baseReg disp)) (.imm imm), bs.length))
    (haddr : rb.readReg64 baseReg + disp = addr)
    (hnew : imm.truncate 32 = newV)
    (hmem : F ⊢ X86.ptsToU32 addr .full oldV ∗ F')
    (hk : X86.Reaches cfg (base + BitVec.ofNat 64 (off + bs.length))
      (C ∗ X86.regsOwn rb ∗ (X86.ptsToU32 addr .full newV ∗ F')) post) :
    X86.Reaches cfg (base + BitVec.ofNat 64 off) (C ∗ X86.regsOwn rb ∗ F) post := by
  have hstep := step_mov_mem32_imm_ptsTo (cfg := cfg) (pc := base + BitVec.ofNat 64 off)
    (disp := disp) (imm := imm) (bs := bs) (base := baseReg) (rb := rb) (oldV := oldV)
    hext hpos hle15 hdec
  dsimp only at hstep
  rw [haddr, hnew] at hstep
  exact step_m hc hstep hmem hk

private theorem step_cmp_mem64_imm_val {cfg : RunCfg} {base : BitVec 64} {off : Nat} {bs : List (BitVec 8)}
    {C F F' : X86.SepProp} {baseReg : Reg64} {disp imm addr v : BitVec 64} {q : Dfrac} {rb : X86Regs}
    {post : BitVec 64 → X86.SepProp} [X86.SepPersistent C]
    (hc : C ⊢ X86.codeAt (base + BitVec.ofNat 64 off) bs)
    (hext : cfg.prog.externAt? (base + BitVec.ofNat 64 off) = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .cmp .Q64 (.mem (baseDispAddr baseReg disp)) (.imm imm), bs.length))
    (haddr : rb.readReg64 baseReg + disp = addr)
    (hmem : F ⊢ X86.ptsToU64 addr q v ∗ F')
    (hk : X86.Reaches cfg (base + BitVec.ofNat 64 (off + bs.length))
      (C ∗ X86.regsOwn (rb.setRFlags (X86.computeSub .Q64 v imm false rb.rflags.df).2) ∗
        (X86.ptsToU64 addr q v ∗ F')) post) :
    X86.Reaches cfg (base + BitVec.ofNat 64 off) (C ∗ X86.regsOwn rb ∗ F) post := by
  have hstep := step_cmp_mem64_imm (cfg := cfg) (pc := base + BitVec.ofNat 64 off)
    (disp := disp) (imm := imm) (bs := bs) (base := baseReg) (rb := rb) (q := q) (v := v)
    hext hpos hle15 hdec
  dsimp only at hstep
  rw [haddr] at hstep
  exact step_m hc hstep hmem hk

private theorem step_inc_mem64_val {cfg : RunCfg} {base : BitVec 64} {off : Nat} {bs : List (BitVec 8)}
    {C F F' : X86.SepProp} {baseReg : Reg64} {disp addr v vNew : BitVec 64} {rb : X86Regs}
    {post : BitVec 64 → X86.SepProp} [X86.SepPersistent C]
    (hc : C ⊢ X86.codeAt (base + BitVec.ofNat 64 off) bs)
    (hext : cfg.prog.externAt? (base + BitVec.ofNat 64 off) = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.unary .inc .Q64 (.mem (baseDispAddr baseReg disp)), bs.length))
    (haddr : rb.readReg64 baseReg + disp = addr)
    (hnew : (X86.computeAdd .Q64 v 1#64 false rb.rflags.df).1 = vNew)
    (hmem : F ⊢ X86.ptsToU64 addr .full v ∗ F')
    (hk : ∀ rb' : X86Regs,
      (∀ r : Reg64, rb'.readReg64 r = rb.readReg64 r) →
      rb'.rflags.df = rb.rflags.df →
      X86.Reaches cfg (base + BitVec.ofNat 64 (off + bs.length))
        (C ∗ X86.regsOwn rb' ∗ (X86.ptsToU64 addr .full vNew ∗ F')) post) :
    X86.Reaches cfg (base + BitVec.ofNat 64 off) (C ∗ X86.regsOwn rb ∗ F) post := by
  have hstep := step_inc_mem64 (cfg := cfg) (pc := base + BitVec.ofNat 64 off)
    (disp := disp) (v := v) (bs := bs) (base := baseReg) (rb := rb)
    hext hpos hle15 hdec
  dsimp only at hstep
  rw [haddr, hnew] at hstep
  refine step_m hc hstep hmem ?_
  refine hk _ (fun r => by simp only [↓readReg64_setRFlags]) ?_
  simp only [↓rflags_setRFlags, X86.computeAdd]

private theorem step_dec_mem32_one_val {cfg : RunCfg} {base : BitVec 64} {off : Nat} {bs : List (BitVec 8)}
    {C F F' : X86.SepProp} {baseReg : Reg64} {disp addr : BitVec 64} {rb : X86Regs}
    {post : BitVec 64 → X86.SepProp} [X86.SepPersistent C]
    (hc : C ⊢ X86.codeAt (base + BitVec.ofNat 64 off) bs)
    (hext : cfg.prog.externAt? (base + BitVec.ofNat 64 off) = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.unary .dec .D32 (.mem (baseDispAddr baseReg disp)), bs.length))
    (haddr : rb.readReg64 baseReg + disp = addr)
    (hmem : F ⊢ X86.ptsToU32 addr .full 1#32 ∗ F')
    (hk : X86.Reaches cfg (base + BitVec.ofNat 64 (off + bs.length))
      (C ∗ X86.regsOwn (rb.setRFlags { (X86.computeSub .D32 1#64 1#64 false rb.rflags.df).2 with cf := rb.rflags.cf }) ∗
        (X86.ptsToU32 addr .full 0#32 ∗ F')) post) :
    X86.Reaches cfg (base + BitVec.ofNat 64 off) (C ∗ X86.regsOwn rb ∗ F) post := by
  have hstep := step_dec_mem32_one (cfg := cfg) (pc := base + BitVec.ofNat 64 off)
    (disp := disp) (bs := bs) (base := baseReg) (rb := rb)
    hext hpos hle15 hdec
  dsimp only at hstep
  rw [haddr] at hstep
  exact step_m hc hstep hmem hk

private theorem step_xchg_mem32_reg32_val {cfg : RunCfg} {base : BitVec 64} {off : Nat} {bs : List (BitVec 8)}
    {C F F' : X86.SepProp} {baseReg r : Reg64} {disp addr : BitVec 64} {oldVal newVal : BitVec 32} {rb : X86Regs}
    {post : BitVec 64 → X86.SepProp} [X86.SepPersistent C]
    (hc : C ⊢ X86.codeAt (base + BitVec.ofNat 64 off) bs)
    (hext : cfg.prog.externAt? (base + BitVec.ofNat 64 off) = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.xchgMem .D32 (baseDispAddr baseReg disp) (.reg r), bs.length))
    (haddr : rb.readReg64 baseReg + disp = addr)
    (hnew : (rb.readReg64 r).truncate 32 = newVal)
    (hmem : F ⊢ X86.ptsToU32 addr .full oldVal ∗ F')
    (hk : X86.Reaches cfg (base + BitVec.ofNat 64 (off + bs.length))
      (C ∗ X86.regsOwn (rb.writeReg64 r (oldVal.zeroExtend 64)) ∗ (X86.ptsToU32 addr .full newVal ∗ F')) post) :
    X86.Reaches cfg (base + BitVec.ofNat 64 off) (C ∗ X86.regsOwn rb ∗ F) post := by
  have hstep := step_xchg_mem32_reg32 (cfg := cfg) (pc := base + BitVec.ofNat 64 off)
    (disp := disp) (bs := bs) (base := baseReg) (r := r) (rb := rb) (oldVal := oldVal)
    hext hpos hle15 hdec
  dsimp only at hstep
  rw [haddr, hnew] at hstep
  exact step_m hc hstep hmem hk

private theorem step_lock_cmpxchg_mem32_eq_val {cfg : RunCfg} {base : BitVec 64} {off : Nat} {bs : List (BitVec 8)}
    {C F F' : X86.SepProp} {baseReg src : Reg64} {disp addr : BitVec 64} {oldVal newVal : BitVec 32} {rb : X86Regs}
    {post : BitVec 64 → X86.SepProp} [X86.SepPersistent C]
    (hc : C ⊢ X86.codeAt (base + BitVec.ofNat 64 off) bs)
    (hext : cfg.prog.externAt? (base + BitVec.ofNat 64 off) = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.lockCmpxchg .D32 (baseDispAddr baseReg disp) (.reg src), bs.length))
    (heq : (rb.readReg64 .rax).truncate 32 = oldVal)
    (haddr : rb.readReg64 baseReg + disp = addr)
    (hnew : (rb.readReg64 src).truncate 32 = newVal)
    (hmem : F ⊢ X86.ptsToU32 addr .full oldVal ∗ F')
    (hk : X86.Reaches cfg (base + BitVec.ofNat 64 (off + bs.length))
      (C ∗ X86.regsOwn (rb.setRFlags (X86.computeSub .D32 (oldVal.zeroExtend 64) (oldVal.zeroExtend 64) false rb.rflags.df).2) ∗
       (X86.ptsToU32 addr .full newVal ∗ F')) post) :
    X86.Reaches cfg (base + BitVec.ofNat 64 off) (C ∗ X86.regsOwn rb ∗ F) post := by
  have hstep := step_lock_cmpxchg_mem32_eq (cfg := cfg) (pc := base + BitVec.ofNat 64 off)
    (disp := disp) (bs := bs) (base := baseReg) (src := src) (rb := rb) (oldVal := oldVal)
    hext hpos hle15 hdec heq
  dsimp only at hstep
  rw [haddr, hnew] at hstep
  exact step_m hc hstep hmem hk

private theorem step_tlsgd_le16 {cfg : RunCfg} {pc tp sBase : BitVec 64} {tpoff32 : BitVec 32}
    {rb : X86Regs} {qSelf : Dfrac}
    (hNoExt : ∀ p, cfg.prog.externAt? p = none)
    (hsext : tpoff32.signExtend 64 = sBase) :
    X86.Reaches cfg pc
      (X86.codeAt pc (X86.Obj.tlsGdLe16Bytes tpoff32) ∗
       X86.fsBaseOwnAt .discarded tp ∗ X86.ptsToU64 tp qSelf tp ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + 16#64⌝ ∗
        X86.fsBaseOwnAt .discarded tp ∗ X86.ptsToU64 tp qSelf tp ∗
        X86.regsOwn (rb.writeReg64 .rax (tp + sBase))) := by
  let b0 := tpoff32.extractLsb' 0 8
  let b1 := tpoff32.extractLsb' 8 8
  let b2 := tpoff32.extractLsb' 16 8
  let b3 := tpoff32.extractLsb' 24 8
  have hle : X86.Obj.leBytes32 tpoff32 = [b0, b1, b2, b3] := rfl
  have hword : X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0 = tpoff32 := by
    rw [← hle, word32OfBytesLE_leBytes32_local]
  have hsplit : X86.Obj.tlsGdLe16Bytes tpoff32 =
      [0x64#8, 0x48#8, 0x8b#8, 0x04#8, 0x25#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8] ++
      [0x48#8, 0x8d#8, 0x80#8, b0, b1, b2, b3] := by
    simp [X86.Obj.tlsGdLe16Bytes, hle]
  have hcode1 : X86.codeAt pc (X86.Obj.tlsGdLe16Bytes tpoff32) ⊢
      X86.codeAt pc [0x64#8, 0x48#8, 0x8b#8, 0x04#8, 0x25#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8] := by
    have hsub := X86.ObjLink.codeAt_subslice (base := pc) (bs := X86.Obj.tlsGdLe16Bytes tpoff32)
      (off := 0) (len := 9) (by simp [hsplit]) (by simp [hsplit])
    simpa [hsplit] using hsub
  have hcode2 : X86.codeAt pc (X86.Obj.tlsGdLe16Bytes tpoff32) ⊢
      X86.codeAt (pc + 9#64) [0x48#8, 0x8d#8, 0x80#8, b0, b1, b2, b3] := by
    have hsub := X86.ObjLink.codeAt_subslice (base := pc) (bs := X86.Obj.tlsGdLe16Bytes tpoff32)
      (off := 9) (len := 7) (by simp [hsplit]) (by simp [hsplit])
    simpa [hsplit] using hsub
  refine step_bind hcode1
    (step_mov_rax_fs0_w5 (cfg := cfg) (pc := pc) (fsVal := tp) (v := tp) (rb := rb)
      (dqFs := .discarded) (q := qSelf) (hNoExt pc))
    (by sep_perm) ?_
  have hdecLea : X86.decode [0x48#8, 0x8d#8, 0x80#8, b0, b1, b2, b3] =
      some (.lea .Q64 .rax (baseDispAddr .rax (tpoff32.signExtend 64)), 7) := by
    simpa [hword] using decode_lea_rax_rax_disp32_bytes b0 b1 b2 b3
  have hlea := step_lea_baseDisp (cfg := cfg) (pc := pc + 9#64) (disp := tpoff32.signExtend 64)
    (bs := [0x48#8, 0x8d#8, 0x80#8, b0, b1, b2, b3])
    (dst := .rax) (base := .rax) (rb := rb.writeReg64 .rax tp)
    (hNoExt (pc + 9#64)) (by simp) (by simp) hdecLea
  refine step_bind hcode2 hlea (by sep_perm) ?_
  refine reaches_done ?_
  have hpc16 : pc + 9#64 + BitVec.ofNat 64 7 = pc + 16#64 := by bv_omega
  have hrb : (rb.writeReg64 .rax tp).writeReg64 .rax ((rb.writeReg64 .rax tp).readReg64 .rax + tpoff32.signExtend 64) =
      rb.writeReg64 .rax (tp + sBase) := by
    rw [readReg64_writeReg64_self, hsext]
    cases rb
    simp [X86Regs.writeReg64, X86.RegFile.set]
  simp only [List.length_cons, List.length_nil]
  rw [hpc16, hrb]
  refine X86.pure_sepConj_intro_left rfl ?_
  refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.fsBaseOwnAt .discarded tp ∗ X86.ptsToU64 tp qSelf tp ∗
      X86.regsOwn (rb.writeReg64 .rax (tp + sBase))) ∗ X86.codeAt pc (X86.Obj.tlsGdLe16Bytes tpoff32)) ?_
  exact X86.sepConj_elim_left _ _

private theorem step_tlsgd_le16_val {cfg : RunCfg} {base : BitVec 64} {off : Nat}
    {C F F1 F2 : X86.SepProp} {tp sBase : BitVec 64} {tpoff32 : BitVec 32}
    {rb : X86Regs} {qSelf : Dfrac} {post : BitVec 64 → X86.SepProp} [X86.SepPersistent C]
    (hc : C ⊢ X86.codeAt (base + BitVec.ofNat 64 off) (X86.Obj.tlsGdLe16Bytes tpoff32))
    (hNoExt : ∀ p, cfg.prog.externAt? p = none)
    (hsext : tpoff32.signExtend 64 = sBase)
    (hfs : F ⊢ X86.fsBaseOwnAt .discarded tp ∗ F1)
    (hself : F1 ⊢ X86.ptsToU64 tp qSelf tp ∗ F2)
    (hk : X86.Reaches cfg (base + BitVec.ofNat 64 (off + 16))
      (C ∗ X86.regsOwn (rb.writeReg64 .rax (tp + sBase)) ∗
       (X86.fsBaseOwnAt .discarded tp ∗ X86.ptsToU64 tp qSelf tp ∗ F2)) post) :
    X86.Reaches cfg (base + BitVec.ofNat 64 off) (C ∗ X86.regsOwn rb ∗ F) post := by
  have hstep := step_tlsgd_le16 (cfg := cfg) (pc := base + BitVec.ofNat 64 off)
    (tp := tp) (sBase := sBase) (tpoff32 := tpoff32) (rb := rb) (qSelf := qSelf) hNoExt hsext
  have hpc : base + BitVec.ofNat 64 off + 16#64 = base + BitVec.ofNat 64 (off + 16) := by
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [hpc] at hstep
  have hmem : F ⊢ X86.fsBaseOwnAt .discarded tp ∗ X86.ptsToU64 tp qSelf tp ∗ F2 :=
    X86.Entails.trans hfs (X86.sepConj_mono_right _ hself)
  refine step_bind hc hstep (F := F2) ?_ ?_
  · exact X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ hmem)) (by sep_perm)
  · exact X86.Reaches.mono_pre (by sep_perm) hk

private theorem list_drop_take_split (xs : List (BitVec 8)) (off m n : Nat) :
    (xs.drop off).take (m + n) = (xs.drop off).take m ++ (xs.drop (off + m)).take n := by
  rw [List.take_add, List.drop_drop]

private theorem codeAt_tail_pre_got_eq {atom : CodeAtom} {pl : LinkPlacement}
    {slice sub : List (BitVec 8)} {pos0 off len : Nat} {rs : List RelocSite}
    {r : RelocSite} {a2 : BitVec 8}
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (htail : codeAtomRealizesBytes pl (pl.atomAddr atom.id) pos0
      (atom.bytes.drop pos0) (slice.drop pos0) rs = true)
    (hposOff : pos0 ≤ off)
    (hlenPos : 1 ≤ len) (hoffEnd : off + len = r.offset - 2) (hr3 : 3 ≤ r.offset)
    (hnoPrefix : sliceHasNoReloc atom.relocs off (len - 1) = true)
    (hbound : off + len ≤ atom.bytes.length)
    (hsorted : rs.Pairwise (fun x y => x.offset < y.offset))
    (hnoTls : ∀ r' ∈ rs, r'.kind ≠ .tlsgd ∧ r'.kind ≠ .tlsld)
    (hgap3 : ∀ r' ∈ rs, r'.kind.isGotPcRel = true → 3 ≤ r'.offset)
    (hclear : ∀ r1 ∈ rs, ∀ r2 ∈ rs, r1.offset < r2.offset → r2.kind.isGotPcRel = true →
      r1.offset + relocWidth r1.kind ≤ r2.offset - 3)
    (hposAll : ∀ r' ∈ rs, r'.kind.isGotPcRel = true → pos0 ≤ r'.offset - 3)
    (hr : r ∈ rs) (hgot : r.kind.isGotPcRel = true)
    (ha2 : a2 = 0x15#8 ∨ a2 = 0x25#8)
    (hOp : (atom.bytes.drop (r.offset - 2)).take 2 = [0xff#8, a2])
    (heq : (atom.bytes.drop off).take len = sub) :
    X86.codeAt (pl.atomAddr atom.id) slice ⊢
      X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) sub := by
  have hOp' : ((atom.bytes.drop pos0).drop (r.offset - 2 - pos0)).take 2 = [0xff#8, a2] := by
    rw [List.drop_drop, show pos0 + (r.offset - 2 - pos0) = r.offset - 2 by
      have := hposAll r hr hgot; omega]
    exact hOp
  have hs0 := codeAtomRealizesBytes_got7_s0 htail hsorted hnoTls hgap3 hclear hposAll hr hgot ha2 hOp'
  have hs0' : (slice.drop (r.offset - 3)).take 1 = (atom.bytes.drop (r.offset - 3)).take 1 := by
    simpa [List.drop_drop, Nat.add_sub_cancel' (hposAll r hr hgot)] using hs0
  have hpre : (slice.drop off).take (len - 1) = (atom.bytes.drop off).take (len - 1) :=
    codeAtomRealizesSlice_slice_eq_of_bool hreal hnoPrefix
  have hsubEq : (slice.drop off).take len = (atom.bytes.drop off).take len := by
    have hlen : len = (len - 1) + 1 := by omega
    rw [hlen, list_drop_take_split, list_drop_take_split, hpre]
    have hidx : off + (len - 1) = r.offset - 3 := by omega
    rw [hidx, hs0']
  have hsub := codeAt_atom_subslice hreal hbound
  simpa [hsubEq, heq] using hsub

private theorem step_got_call_tail {runCfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {pos0 off : Nat} {rs : List RelocSite} {r : RelocSite}
    {fnSpec : FnSpec} {rb : X86Regs} {cap : Nat}
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (htail : codeAtomRealizesBytes pl (pl.atomAddr atom.id) pos0
      (atom.bytes.drop pos0) (slice.drop pos0) rs = true)
    (hsorted : rs.Pairwise (fun x y => x.offset < y.offset))
    (hnoTls : ∀ r' ∈ rs, r'.kind ≠ .tlsgd ∧ r'.kind ≠ .tlsld)
    (hgap2 : ∀ r' ∈ rs, r'.kind.isGotPcRel = true → 2 ≤ r'.offset)
    (hclearAll : ∀ r1 ∈ rs, ∀ r2 ∈ rs, r1.offset < r2.offset → r2.kind.isGotPcRel = true →
      r1.offset + relocWidth r1.kind ≤ r2.offset - 2)
    (hposAll : ∀ r' ∈ rs, r'.kind.isGotPcRel = true → pos0 ≤ r'.offset - 2)
    (hr : r ∈ rs) (hgot : r.kind.isGotPcRel = true)
    (hoff : r.offset = off + 2) (hadd : r.addend = -4)
    (hOp : (atom.bytes.drop off).take 2 = [0xff#8, 0x15#8])
    (hbound : off + 6 ≤ atom.bytes.length)
    (hdef : pl.isUndefWeakTarget r.target = false)
    (hGot : ctx ⊢ GotSlotFrozen pl r.target)
    (hNoRsp : X86Loc.gpr .rsp ∉ fnSpec.cc.argLocs)
    (hAlign : X86.rspAligned16 (rb.readReg64 .rsp))
    (hRspGe : 8 ≤ (rb.readReg64 .rsp).toNat)
    (hDf : rb.rflags.df = false)
    (hCap : fnSpec.stackNeed + 8 ≤ cap)
    (hcallee : FnSpecAt runCfg (pl.codeTargetBase r.target) ctx fnSpec) :
    let base := pl.atomAddr atom.id
    let pc := base + BitVec.ofNat 64 off
    let nextPc := base + BitVec.ofNat 64 (off + 6)
    let rbEntry := rb.writeReg64 .rsp (rb.readReg64 .rsp - 8#64)
    X86.Reaches runCfg pc
      (X86.codeAt base slice ∗ ctx ∗ tlsRes fnSpec.tls ∗ x86V4Arch.ditInv fnSpec.lm ∗
       X86.regsOwn rb ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
       fnSpec.spec.pre (readCallConvArgs fnSpec.cc rb))
      (fun pc' => ⌜pc' = nextPc⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜rb'.readReg64 .rsp = rb.readReg64 .rsp ∧ SysvPreserved fnSpec.cc rbEntry rb'⌝ ∗
          X86.regsOwn rb' ∗
          X86.stackBytes (rb.readReg64 .rsp) cap ∗
          fnSpec.spec.post (readCallConvArgs fnSpec.cc rb) (readCallConvRets fnSpec.cc rb')) := by
  intro base pc nextPc rbEntry
  have hOp' : ((atom.bytes.drop pos0).drop (r.offset - 2 - pos0)).take 2 = [0xff#8, 0x15#8] := by
    rw [List.drop_drop]
    have hidx : pos0 + (r.offset - 2 - pos0) = off := by
      have := hposAll r hr hgot; omega
    rw [hidx]; exact hOp
  obtain ⟨s1, s2, s3, s4, s5, s6, hslice6, hchk⟩ :=
    codeAtomRealizesBytes_got6 htail hsorted hnoTls hgap2 hclearAll hposAll hr hgot
      (Or.inl rfl) hOp'
  have hslice6' : (slice.drop off).take 6 = [s1, s2, s3, s4, s5, s6] := by
    have hidx : pos0 + (r.offset - 2 - pos0) = off := by
      have := hposAll r hr hgot; omega
    simpa [List.drop_drop, hidx] using hslice6
  have hcode6 : X86.codeAt base slice ⊢ X86.codeAt pc [s1, s2, s3, s4, s5, s6] := by
    simpa [pc, hslice6'] using codeAt_atom_subslice hreal hbound
  have hstep := step_got_call (runCfg := runCfg) (pl := pl) (base := pl.atomAddr atom.id) (off := off)
    (r := r) (s1 := s1) (s2 := s2) (s3 := s3) (s4 := s4) (s5 := s5) (s6 := s6)
    (ctx := ctx) (fnSpec := fnSpec) (rb := rb) (cap := cap)
    (hNoExt _) (hNoExt _) hgot hoff hadd hdef hGot hNoRsp hAlign hRspGe hDf hCap hcallee hchk
  exact X86.Reaches.mono_pre (X86.sepConj_mono_left _ hcode6) hstep

private theorem step_plt32_call {runCfg : RunCfg} {pl : LinkPlacement} {base : BitVec 64}
    {off : Nat} {tgt : TargetRef} {b0 b1 b2 b3 : BitVec 8}
    {ctx : X86.SepProp} [X86.SepPersistent ctx] {fnSpec : FnSpec} {rb : X86Regs} {cap : Nat}
    (hNoExt : ∀ p, runCfg.prog.externAt? p = none)
    (hdisp : (base + BitVec.ofNat 64 (off + 5)) +
        (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 = pl.codeTargetBase tgt)
    (hCc : fnSpec.cc = sysv6Cc)
    (hAlign : X86.rspAligned16 (rb.readReg64 .rsp))
    (hRspGe : 8 ≤ (rb.readReg64 .rsp).toNat)
    (hDf : rb.rflags.df = false)
    (hCap : fnSpec.stackNeed + 8 ≤ cap)
    (hcallee : FnSpecAt runCfg (pl.codeTargetBase tgt) ctx fnSpec) :
    let pc := base + BitVec.ofNat 64 off
    let nextPc := base + BitVec.ofNat 64 (off + 5)
    let rbCall := rb.writeReg64 .rsp (rb.readReg64 .rsp - 8#64)
    X86.Reaches runCfg pc
      (X86.codeAt pc [0xe8#8, b0, b1, b2, b3] ∗ ctx ∗ tlsRes fnSpec.tls ∗ x86V4Arch.ditInv fnSpec.lm ∗
       X86.regsOwn rb ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
       fnSpec.spec.pre (readCallConvArgs fnSpec.cc rb))
      (fun pc' => ⌜pc' = nextPc⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜SysvPreserved fnSpec.cc rbCall rb' ∧
           rb'.readReg64 .rsp = rb.readReg64 .rsp ∧
           rb'.rflags.df = false⌝ ∗
          X86.regsOwn rb' ∗
          X86.stackBytes (rb.readReg64 .rsp) cap ∗
          fnSpec.spec.post (readCallConvArgs fnSpec.cc rb) (readCallConvRets fnSpec.cc rb')) := by
  intro pc nextPc rbCall
  have hnext : pc + 5#64 = nextPc := by simp only [pc, nextPc]; bv_omega
  have hdisp' : pc + 5#64 + (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 =
      pl.codeTargetBase tgt := by
    rw [hnext]; exact hdisp
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ X86.stackBytes (rb.readReg64 .rsp) cap ∗ _) ?_
  refine reaches_stackBytes_bounds fun _ hcap264 => ?_
  have hsplit : X86.stackBytes (rb.readReg64 .rsp) cap ⊢
      X86.stackBytes (rb.readReg64 .rsp - 8#64) (cap - 8) ∗
      X86.ptsToUninit (rb.readReg64 .rsp - 8#64) 8 :=
    X86.stackBytes_split (rsp := rb.readReg64 .rsp) (cap := cap) (frame := 8) (by omega)
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ hsplit) ?_
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (X86.codeAt pc [0xe8#8, b0, b1, b2, b3] ∗ X86.regsOwn rb ∗
         X86.ptsToUninit (rb.readReg64 .rsp - 8#64) 8) ∗ _) ?_
  have hstepCall := X86.step_call_rel (cfg := runCfg) (pc := pc)
    (disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64)
    (bs := [0xe8#8, b0, b1, b2, b3]) (rb := rb)
    (hNoExt pc) (by simp) (by simp) (decode_call_rel32_lsd b0 b1 b2 b3)
  refine X86.Reaches.trans (X86.Reaches.frame _ hstepCall) ?_
  intro pc1
  refine X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) ?_
  refine X86.Reaches.pure_left fun hpc1 => ?_
  have hpc1' : pc1 = pl.codeTargetBase tgt := by
    rw [hpc1]; simpa using hdisp'
  subst hpc1'
  have hAlignEntry : X86.rspAlignedEntry (rbCall.readReg64 .rsp) := by
    simp only [rbCall, ↓readReg64_writeReg64_self, X86.rspAlignedEntry]
    have h16 : (rb.readReg64 .rsp).toNat % 16 = 0 := by simpa [X86.rspAligned16] using hAlign
    rw [bv64_toNat_sub_of_le hRspGe]; omega
  have hDfCall : rbCall.rflags.df = false := by simpa [rbCall, ↓rflags_writeReg64] using hDf
  have hArgsEq : readCallConvArgs fnSpec.cc rbCall = readCallConvArgs fnSpec.cc rb := by
    rw [hCc, Helpers.readCallConvArgs_sysv6, Helpers.readCallConvArgs_sysv6]
    simp only [rbCall, ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
  have hbody := hcallee rbCall nextPc (cap - 8) hAlignEntry hDfCall (by omega)
  refine X86.Reaches.trans (X86.Reaches.mono_pre (by
    simp only [List.length_cons, List.length_nil]
    rw [hnext, ← hArgsEq]
    have hrsp : rbCall.readReg64 .rsp = rb.readReg64 .rsp - 8#64 := by
      simp [rbCall, ↓readReg64_writeReg64_self]
    rw [← hrsp]
    have hret : X86.ptsToU64 (rbCall.readReg64 .rsp) .full nextPc =
        X86.retSlot (rbCall.readReg64 .rsp) nextPc := rfl
    rw [hret]
    sep_perm) hbody) ?_
  intro pc'
  refine X86.Reaches.pure_left fun hpc' => ?_
  subst hpc'
  refine X86.Reaches.exists_left fun rb' => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ ⌜SysvPreserved fnSpec.cc rbCall rb'⌝ ∗ _) ?_
  refine X86.Reaches.pure_left fun hpres => ?_
  have hrsp' : rb'.readReg64 .rsp = rb.readReg64 .rsp := by
    have h1 := hpres.rsp_eq
    simp only [rbCall, ↓readReg64_writeReg64_self] at h1
    rw [h1]; bv_omega
  have hdf' : rb'.rflags.df = false := by
    have h1 := hpres.df_eq
    simpa [hDfCall] using h1
  have hrspCall : rbCall.readReg64 .rsp = rb.readReg64 .rsp - 8#64 := by
    simp [rbCall, ↓readReg64_writeReg64_self]
  have hjoin := X86.retSlot_pop_join (rsp := rb.readReg64 .rsp) (retAddr := nextPc) (cap := cap) (by omega) hcap264
  refine X86.Reaches.mono_pre (by
    rw [hrspCall]
    sep_perm : _ ⊢ (X86.stackBytes (rb.readReg64 .rsp - 8#64) (cap - 8) ∗
         X86.retSlot (rb.readReg64 .rsp - 8#64) nextPc) ∗ _) ?_
  refine X86.reaches_bupd (X86.Entails.trans (X86.sepConj_mono_left _ hjoin) (X86.bupd_frame_r _ _)) ?_
  refine reaches_done ?_
  refine X86.pure_sepConj_intro_left rfl ?_
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb')
  refine X86.pure_sepConj_intro_left ⟨hpres, hrsp', hdf'⟩ ?_
  rw [hArgsEq]
  sep_perm

private theorem uninit16_split_8 (addr : BitVec 64) :
    X86.ptsToUninit addr 16 ⊢ X86.ptsToUninit addr 8 ∗ X86.ptsToUninit (addr + 8#64) 8 :=
  X86.stackFrame_split_step (base := addr) (nextAddr := addr + 8#64) (sz := 8) (cap := 16) (rem := 8)
    (by decide) rfl rfl

private theorem bv64_sub_add (x a b c : BitVec 64) (h : a - b = c) : x - a + b = x - c := by
  rw [← h]; bv_omega

private theorem frame_split_56 (rsp0 : BitVec 64) {cap : Nat} (h56 : 56 ≤ cap) :
    X86.stackBytes rsp0 cap ⊢
      X86.ptsToUninit (rsp0 - 8#64) 8 ∗ X86.ptsToUninit (rsp0 - 16#64) 8 ∗
      X86.ptsToUninit (rsp0 - 24#64) 8 ∗ X86.ptsToUninit (rsp0 - 32#64) 8 ∗
      X86.ptsToUninit (rsp0 - 40#64) 8 ∗ X86.ptsToUninit (rsp0 - 48#64) 8 ∗
      X86.ptsToUninit (rsp0 - 56#64) 8 ∗ X86.stackBytes (rsp0 - 56#64) (cap - 56) := by
  have hsp := X86.stackBytes_split (rsp := rsp0) (cap := cap) (frame := 56) h56
  have ha1 := X86.stackFrame_split_step (base := rsp0 - 56#64) (nextAddr := rsp0 - 48#64)
    (sz := 8) (cap := 56) (rem := 48) (by decide) rfl (bv64_sub_add rsp0 56#64 8#64 48#64 rfl)
  have ha2 := X86.stackFrame_split_step (base := rsp0 - 48#64) (nextAddr := rsp0 - 40#64)
    (sz := 8) (cap := 48) (rem := 40) (by decide) rfl (bv64_sub_add rsp0 48#64 8#64 40#64 rfl)
  have ha3 := X86.stackFrame_split_step (base := rsp0 - 40#64) (nextAddr := rsp0 - 32#64)
    (sz := 8) (cap := 40) (rem := 32) (by decide) rfl (bv64_sub_add rsp0 40#64 8#64 32#64 rfl)
  have ha4 := X86.stackFrame_split_step (base := rsp0 - 32#64) (nextAddr := rsp0 - 24#64)
    (sz := 8) (cap := 32) (rem := 24) (by decide) rfl (bv64_sub_add rsp0 32#64 8#64 24#64 rfl)
  have ha5 := X86.stackFrame_split_step (base := rsp0 - 24#64) (nextAddr := rsp0 - 16#64)
    (sz := 8) (cap := 24) (rem := 16) (by decide) rfl (bv64_sub_add rsp0 24#64 8#64 16#64 rfl)
  have ha6 := X86.stackFrame_split_step (base := rsp0 - 16#64) (nextAddr := rsp0 - 8#64)
    (sz := 8) (cap := 16) (rem := 8) (by decide) rfl (bv64_sub_add rsp0 16#64 8#64 8#64 rfl)
  refine X86.Entails.trans hsp ?_
  refine X86.Entails.trans (X86.sepConj_mono_right _ ha1) ?_
  refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ha2)) ?_
  refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ha3))) ?_
  refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ha4)))) ?_
  refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ha5))))) ?_
  refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ha6)))))) ?_
  sep_perm

private theorem frame_join_56 (rsp0 : BitVec 64) {cap : Nat} (h56 : 56 ≤ cap) (h264 : cap ≤ 2 ^ 64) :
    (X86.ptsToUninit (rsp0 - 56#64) 8 ∗ X86.ptsToUninit (rsp0 - 48#64) 8 ∗
     X86.ptsToUninit (rsp0 - 40#64) 8 ∗ X86.ptsToUninit (rsp0 - 32#64) 8 ∗
     X86.ptsToUninit (rsp0 - 24#64) 8 ∗ X86.ptsToUninit (rsp0 - 16#64) 8 ∗
     X86.ptsToUninit (rsp0 - 8#64) 8 ∗ X86.stackBytes (rsp0 - 56#64) (cap - 56)) ⊢
      X86.stackBytes rsp0 cap := by
  have j1 := X86.stackFrame_join_uninit_pair (base := rsp0 - 16#64) (addr2 := rsp0 - 8#64) (m := 8) (n := 8) (outSz := 16) (bv64_sub_add rsp0 16#64 8#64 8#64 rfl).symm rfl (by decide)
  have j2 := X86.stackFrame_join_uninit_pair (base := rsp0 - 24#64) (addr2 := rsp0 - 16#64) (m := 8) (n := 16) (outSz := 24) (bv64_sub_add rsp0 24#64 8#64 16#64 rfl).symm rfl (by decide)
  have j3 := X86.stackFrame_join_uninit_pair (base := rsp0 - 32#64) (addr2 := rsp0 - 24#64) (m := 8) (n := 24) (outSz := 32) (bv64_sub_add rsp0 32#64 8#64 24#64 rfl).symm rfl (by decide)
  have j4 := X86.stackFrame_join_uninit_pair (base := rsp0 - 40#64) (addr2 := rsp0 - 32#64) (m := 8) (n := 32) (outSz := 40) (bv64_sub_add rsp0 40#64 8#64 32#64 rfl).symm rfl (by decide)
  have j5 := X86.stackFrame_join_uninit_pair (base := rsp0 - 48#64) (addr2 := rsp0 - 40#64) (m := 8) (n := 40) (outSz := 48) (bv64_sub_add rsp0 48#64 8#64 40#64 rfl).symm rfl (by decide)
  have j6 := X86.stackFrame_join_uninit_pair (base := rsp0 - 56#64) (addr2 := rsp0 - 48#64) (m := 8) (n := 48) (outSz := 56) (bv64_sub_add rsp0 56#64 8#64 48#64 rfl).symm rfl (by decide)
  have hstk := X86.stackBytes_join_entails (rsp := rsp0) (cap := cap) (frame := 56) h56 h264
  rw [← j6, ← j5, ← j4, ← j3, ← j2, ← j1] at hstk
  exact X86.Entails.trans (by sep_perm) hstk

private theorem frame_split_24 (rsp0 : BitVec 64) {cap : Nat} (h24 : 24 ≤ cap) :
    X86.stackBytes rsp0 cap ⊢
      X86.ptsToUninit (rsp0 - 8#64) 8 ∗ X86.ptsToUninit (rsp0 - 16#64) 8 ∗
      X86.ptsToUninit (rsp0 - 24#64) 8 ∗ X86.stackBytes (rsp0 - 24#64) (cap - 24) := by
  have hsp := X86.stackBytes_split (rsp := rsp0) (cap := cap) (frame := 24) h24
  have ha1 := X86.stackFrame_split_step (base := rsp0 - 24#64) (nextAddr := rsp0 - 16#64)
    (sz := 8) (cap := 24) (rem := 16) (by decide) rfl (bv64_sub_add rsp0 24#64 8#64 16#64 rfl)
  have ha2 := X86.stackFrame_split_step (base := rsp0 - 16#64) (nextAddr := rsp0 - 8#64)
    (sz := 8) (cap := 16) (rem := 8) (by decide) rfl (bv64_sub_add rsp0 16#64 8#64 8#64 rfl)
  refine X86.Entails.trans hsp ?_
  refine X86.Entails.trans (X86.sepConj_mono_right _ ha1) ?_
  refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ha2)) ?_
  sep_perm

private theorem frame_join_24 (rsp0 : BitVec 64) {cap : Nat} (h24 : 24 ≤ cap) (h264 : cap ≤ 2 ^ 64) :
    (X86.ptsToUninit (rsp0 - 24#64) 8 ∗ X86.ptsToUninit (rsp0 - 16#64) 8 ∗
     X86.ptsToUninit (rsp0 - 8#64) 8 ∗ X86.stackBytes (rsp0 - 24#64) (cap - 24)) ⊢
      X86.stackBytes rsp0 cap := by
  have j1 := X86.stackFrame_join_uninit_pair (base := rsp0 - 16#64) (addr2 := rsp0 - 8#64) (m := 8) (n := 8) (outSz := 16) (bv64_sub_add rsp0 16#64 8#64 8#64 rfl).symm rfl (by decide)
  have j2 := X86.stackFrame_join_uninit_pair (base := rsp0 - 24#64) (addr2 := rsp0 - 16#64) (m := 8) (n := 16) (outSz := 24) (bv64_sub_add rsp0 24#64 8#64 16#64 rfl).symm rfl (by decide)
  have hstk := X86.stackBytes_join_entails (rsp := rsp0) (cap := cap) (frame := 24) h24 h264
  rw [← j2, ← j1] at hstk
  exact X86.Entails.trans (by sep_perm) hstk

private theorem computeAdd_df (sz : OpSize) (a b : BitVec 64) (cin df : Bool) :
    (X86.computeAdd sz a b cin df).2.df = df := by
  cases sz <;> simp [X86.computeAdd]

private theorem computeSub_df (sz : OpSize) (a b : BitVec 64) (cin df : Bool) :
    (X86.computeSub sz a b cin df).2.df = df := by
  cases sz <;> simp [X86.computeSub]

private theorem computeLogicFlags_df (sz : OpSize) (v : BitVec 64) (df : Bool) :
    (X86.computeLogicFlags sz v df).1.df = df := by
  cases sz <;> simp [X86.computeLogicFlags]

private theorem evalCond_b_computeSub_Q64 (a b : BitVec 64) (df : Bool) :
    X86.evalCond .b (X86.computeSub .Q64 a b false df).2 = decide (a.toNat < b.toNat) := by
  simp only [X86.evalCond, X86.computeSub, X86.opSizeMask, bv64_and_mask64_lsd,
    Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

private theorem evalCond_ne_computeSub_Q64 (a b : BitVec 64) (df : Bool) :
    X86.evalCond .ne (X86.computeSub .Q64 a b false df).2 = decide (a ≠ b) := by
  simp only [X86.evalCond, X86.computeSub, X86.opSizeMask, bv64_and_mask64_lsd,
    Bool.false_eq_true, ↓reduceIte, BitVec.sub_zero]
  by_cases h : a = b
  · subst h; simp
  · have hsub : a - b ≠ 0#64 := fun heq => h (by bv_omega)
    simp [h, hsub]

private theorem evalCond_e_computeLogicFlags_Q64 (v : BitVec 64) (df : Bool) :
    X86.evalCond .e (X86.computeLogicFlags .Q64 v df).1 = decide (v = 0#64) := by
  simp only [X86.evalCond, X86.computeLogicFlags, X86.opSizeMask, bv64_and_mask64_lsd]
  by_cases h : v = 0#64 <;> simp [h]

private theorem checkGotWindow7_call_s0 {kind : X86.Obj.RelocKind} {pc sBase gAddr : BitVec 64}
    {addend : Int} {a0 s0 s1 s2 s3 s4 s5 s6 : BitVec 8}
    (h : checkGotWindow7 kind pc sBase gAddr addend a0 0xff#8 0x15#8 s0 s1 s2 s3 s4 s5 s6 = true) :
    s0 = a0 := by
  unfold checkGotWindow7 at h
  cases hdet : detectGotRelaxBytes 0xff#8 0x15#8 s1 s2 s6 (some a0) (some s0) with
  | none =>
    simp only [hdet, Bool.and_eq_true, beq_iff_eq] at h
    exact h.1.1.1.1
  | some rk =>
    cases rk with
    | movToImm32 b =>
      cases b
      · simp only [hdet, Bool.and_eq_true, beq_iff_eq] at h; exact h.1
      · unfold detectGotRelaxBytes at hdet
        have hf : (0xff#8 == 0x8b#8) = false := rfl
        simp only [hf, Bool.false_and, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
          Bool.and_self] at hdet
        split at hdet
        · simp at hdet
        · split at hdet <;> simp at hdet
    | _ =>
      simp only [hdet, Bool.and_eq_true, beq_iff_eq] at h; exact h.1

private theorem step_test64_self_r {cfg : RunCfg} {base : BitVec 64} {off : Nat} {bs : List (BitVec 8)}
    {C F : X86.SepProp} {r : Reg64} {rb : X86Regs} {post : BitVec 64 → X86.SepProp}
    [X86.SepPersistent C]
    (hc : C ⊢ X86.codeAt (base + BitVec.ofNat 64 off) bs)
    (hext : cfg.prog.externAt? (base + BitVec.ofNat 64 off) = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.test .Q64 (.reg r) (.reg r), bs.length))
    (hk : ∀ rb' : X86Regs,
      rb'.rflags.zf = decide (rb.readReg64 r = 0#64) →
      (∀ r' : Reg64, rb'.readReg64 r' = rb.readReg64 r') →
      rb'.rflags.df = rb.rflags.df →
      X86.Reaches cfg (base + BitVec.ofNat 64 (off + bs.length)) (C ∗ X86.regsOwn rb' ∗ F) post) :
    X86.Reaches cfg (base + BitVec.ofNat 64 off) (C ∗ X86.regsOwn rb ∗ F) post := by
  have hstep := step_test_reg64_reg64 (cfg := cfg) (pc := base + BitVec.ofNat 64 off)
    (bs := bs) (r1 := r) (r2 := r) (rb := rb) hext hpos hle15 hdec
  have hpc : base + BitVec.ofNat 64 off + BitVec.ofNat 64 bs.length =
      base + BitVec.ofNat 64 (off + bs.length) := by
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [hpc] at hstep
  refine step_bind_exists_pure hc hstep (F := F) (by sep_perm) fun rb' hAgree => ?_
  have hzf : rb'.rflags.zf = decide (rb.readReg64 r = 0#64) := by
    have h := (rflags_zf_of_agree_af hAgree).symm
    rw [h, rflags_setRFlags, BitVec.and_self]
    exact evalCond_e_computeLogicFlags_Q64 (rb.readReg64 r) rb.rflags.df
  have hreg : ∀ r' : Reg64, rb'.readReg64 r' = rb.readReg64 r' := fun r' => by
    have h := (readReg64_of_agree0 hAgree r').symm
    simpa [↓readReg64_setRFlags] using h
  have hdf : rb'.rflags.df = rb.rflags.df := by
    have h := (rflags_df_of_agree_af hAgree).symm
    simpa [↓rflags_setRFlags, computeLogicFlags_df] using h
  exact hk rb' hzf hreg hdf

private theorem step_lea_baseDisp_val {cfg : RunCfg} {base disp val : BitVec 64} {off : Nat}
    {bs : List (BitVec 8)} {C F : X86.SepProp} {dst baseReg : Reg64} {rb : X86Regs}
    {post : BitVec 64 → X86.SepProp} [X86.SepPersistent C]
    (hc : C ⊢ X86.codeAt (base + BitVec.ofNat 64 off) bs)
    (hext : cfg.prog.externAt? (base + BitVec.ofNat 64 off) = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.lea .Q64 dst (baseDispAddr baseReg disp), bs.length))
    (hval : rb.readReg64 baseReg + disp = val)
    (hk : X86.Reaches cfg (base + BitVec.ofNat 64 (off + bs.length))
      (C ∗ X86.regsOwn (rb.writeReg64 dst val) ∗ F) post) :
    X86.Reaches cfg (base + BitVec.ofNat 64 off) (C ∗ X86.regsOwn rb ∗ F) post := by
  have hstep := step_lea_baseDisp (cfg := cfg) (pc := base + BitVec.ofNat 64 off) (disp := disp)
    (bs := bs) (dst := dst) (base := baseReg) (rb := rb) hext hpos hle15 hdec
  rw [hval] at hstep
  have hpc : base + BitVec.ofNat 64 off + BitVec.ofNat 64 bs.length =
      base + BitVec.ofNat 64 (off + bs.length) := by
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
  exact step_r_to (base + BitVec.ofNat 64 (off + bs.length)) hc hstep hpc hk

private theorem step_mov_reg64_val {cfg : RunCfg} {base val : BitVec 64} {off : Nat}
    {bs : List (BitVec 8)} {C F : X86.SepProp} {dst src : Reg64} {rb : X86Regs}
    {post : BitVec 64 → X86.SepProp} [X86.SepPersistent C]
    (hc : C ⊢ X86.codeAt (base + BitVec.ofNat 64 off) bs)
    (hext : cfg.prog.externAt? (base + BitVec.ofNat 64 off) = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .Q64 (.reg dst) (.reg src), bs.length))
    (hval : rb.readReg64 src = val)
    (hk : X86.Reaches cfg (base + BitVec.ofNat 64 (off + bs.length))
      (C ∗ X86.regsOwn (rb.writeReg64 dst val) ∗ F) post) :
    X86.Reaches cfg (base + BitVec.ofNat 64 off) (C ∗ X86.regsOwn rb ∗ F) post := by
  have hstep := step_mov_reg64_reg64 (cfg := cfg) (pc := base + BitVec.ofNat 64 off) (bs := bs)
    (dst := dst) (src := src) (rb := rb) hext hpos hle15 hdec
  rw [hval] at hstep
  have hpc : base + BitVec.ofNat 64 off + BitVec.ofNat 64 bs.length =
      base + BitVec.ofNat 64 (off + bs.length) := by
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
  exact step_r_to (base + BitVec.ofNat 64 (off + bs.length)) hc hstep hpc hk

private theorem bv64_sub8_sub48 (x : BitVec 64) : x - 8#64 - 48#64 = x - 56#64 := by bv_omega
private theorem bv64_sub8_sub16 (x : BitVec 64) : x - 8#64 - 16#64 = x - 24#64 := by bv_omega
private theorem bv64_sub_sub (x a b c : BitVec 64) (h : a + b = c) : x - a - b = x - c := by
  rw [← h]; bv_omega
private theorem bv64_sub8_add_m40 (x : BitVec 64) : x - 8#64 + 0xffffffffffffffd8#64 = x - 48#64 := by bv_omega
private theorem bv64_add2_eq (x a b c : BitVec 64) (h : a + b = c) : x + a + b = x + c := by
  rw [BitVec.add_assoc, h]
private theorem bv64_add3_eq (x a b c d : BitVec 64) (h : a + b + c = d) :
    x + a + b + c = x + d := by
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.add_assoc a b c, h]

private theorem evalCond_e_dec32_1 (df cf : Bool) :
    X86.evalCond .e { (X86.computeSub .D32 1#64 1#64 false df).2 with cf := cf } = true := by
  cases df <;> cases cf <;> decide

private theorem evalCond_ne_dec32_1 (df cf : Bool) :
    X86.evalCond .ne { (X86.computeSub .D32 1#64 1#64 false df).2 with cf := cf } = false := by
  cases df <;> cases cf <;> decide

private theorem evalCond_e_cmp32_1_2 (df : Bool) :
    X86.evalCond .e (X86.computeSub .D32 (((1#32 : BitVec 32).zeroExtend 64).truncate 32 |>.zeroExtend 64)
      (2#64 &&& 0xffffffff#64) false df).2 = false := by
  cases df <;> decide

private theorem evalCond_ne_cmp32_1_2 (df : Bool) :
    X86.evalCond .ne (X86.computeSub .D32 (((1#32 : BitVec 32).zeroExtend 64).truncate 32 |>.zeroExtend 64)
      (2#64 &&& 0xffffffff#64) false df).2 = true := by
  cases df <;> decide

/-! ## 3. `<std::io::stdio::StdinLock as std::io::BufRead>::fill_buf` -/

private theorem fillBuf_relocs_sorted :
    sortRelocsByOffset stdinLockFillBufAtom.relocs = stdinLockFillBufAtom.relocs := by decide

private theorem fillBuf_relocs_pw :
    stdinLockFillBufAtom.relocs.Pairwise (fun x y => x.offset < y.offset) := by decide

private theorem fillBuf_relocs_noTls :
    ∀ r' ∈ stdinLockFillBufAtom.relocs, r'.kind ≠ .tlsgd ∧ r'.kind ≠ .tlsld := by decide

private theorem fillBuf_relocs_gap2 :
    ∀ r' ∈ stdinLockFillBufAtom.relocs, r'.kind.isGotPcRel = true → 2 ≤ r'.offset := by decide

private theorem fillBuf_relocs_clear2 :
    ∀ r1 ∈ stdinLockFillBufAtom.relocs, ∀ r2 ∈ stdinLockFillBufAtom.relocs,
      r1.offset < r2.offset → r2.kind.isGotPcRel = true →
      r1.offset + relocWidth r1.kind ≤ r2.offset - 2 := by decide

private theorem fillBuf_bytes_len :
    stdinLockFillBufAtom.bytes.length = 222 := by decide +kernel

/-- Extract the two pre-GOT instructions in `StdinLock::fill_buf` (`0x41` before GOT reloc `0x46`,
    and `0x4e` before GOT reloc `0x52`) directly from the first two relocations of
    `codeAtomRealizesBytes`, independent of later cold-path relocations (`0xab`, `0xb1`). -/
private theorem fillBuf_pre_got_bytes {pl : LinkPlacement} {slice : List (BitVec 8)}
    (hreal : codeAtomRealizesSlice stdinLockFillBufAtom pl slice = true) :
    (slice.drop 0x41).take 3 = [0x4c#8, 0x89#8, 0xf6#8] ∧
    (slice.drop 0x4e).take 2 = [0x75#8, 0x27#8] := by
  have hlenS : slice.length = stdinLockFillBufAtom.bytes.length := (codeAtomRealizesSlice_bounds hreal).1
  simp only [codeAtomRealizesSlice, Bool.and_eq_true] at hreal
  have hbytes := hreal.2
  have hRel2 : sortRelocsByOffset stdinLockFillBufAtom.relocs =
      { offset := 0x46, kind := .gotpcrel, target := .sym "read" false, addend := -4 } ::
      { offset := 0x52, kind := .gotpcrel, target := .sym "__errno_location" false, addend := -4 } ::
      stdinLockFillBufAtom.relocs.drop 2 := by decide
  rw [hRel2] at hbytes
  simp only [codeAtomRealizesBytes, X86.Obj.RelocKind.isGotPcRel, ↓reduceIte,
    show (3 ≤ (0x46 : Nat) ∧ 0 ≤ (0x46 : Nat) - 3) from by decide, Nat.sub_zero] at hbytes
  cases hg1 : matchVerbatimGap 0x43 stdinLockFillBufAtom.bytes slice with
  | none => simp [hg1] at hbytes
  | some p1 =>
    rcases p1 with ⟨a1, s1⟩
    simp only [hg1] at hbytes
    obtain ⟨_, _, ha1, hs1, hpre1⟩ := matchVerbatimGap_spec _ _ _ _ _ hg1
    have ha1_7 : a1.take 7 = [0xf6#8, 0xff#8, 0x15#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8] := by
      rw [ha1]; decide +kernel
    have hs1_ge7 : 7 ≤ s1.length := by
      rw [hs1, List.length_drop, hlenS, fillBuf_bytes_len]; decide
    cases hs1_eq : s1 with
    | nil => simp [hs1_eq] at hs1_ge7
    | cons s0 t0 =>
      cases t0 with
      | nil => simp [hs1_eq] at hs1_ge7
      | cons s1b t1 =>
        cases t1 with
        | nil => simp [hs1_eq] at hs1_ge7
        | cons s2 t2 =>
          cases t2 with
          | nil => simp [hs1_eq] at hs1_ge7
          | cons s3 t3 =>
            cases t3 with
            | nil => simp [hs1_eq] at hs1_ge7
            | cons s4 t4 =>
              cases t4 with
              | nil => simp [hs1_eq] at hs1_ge7
              | cons s5 t5 =>
                cases t5 with
                | nil => simp [hs1_eq] at hs1_ge7
                | cons s6 sRest1 =>
                  have ha1_cons : ∃ aRest1, a1 = 0xf6#8 :: 0xff#8 :: 0x15#8 :: 0x00#8 :: 0x00#8 :: 0x00#8 :: 0x00#8 :: aRest1 := by
                    refine ⟨a1.drop 7, ?_⟩
                    have hcat := (List.take_append_drop 7 a1).symm
                    rw [ha1_7] at hcat; exact hcat
                  rcases ha1_cons with ⟨aRest1, ha1_eq⟩
                  rw [ha1_eq, hs1_eq] at hbytes
                  simp only [and_self, decide_true, ↓reduceIte, Bool.and_eq_true] at hbytes
                  have hs0_eq : s0 = 0xf6#8 := checkGotWindow7_call_s0 hbytes.1
                  have h41 : (slice.drop 0x41).take 3 = [0x4c#8, 0x89#8, 0xf6#8] := by
                    have hpre41 : (slice.drop 0x41).take 2 = [0x4c#8, 0x89#8] := by
                      have hno : sliceHasNoReloc stdinLockFillBufAtom.relocs 0x41 2 = true := by decide +kernel
                      rw [codeAtomRealizesSlice_slice_eq_of_bool (by
                        simp only [codeAtomRealizesSlice, Bool.and_eq_true]; exact hreal) hno]
                      decide +kernel
                    have h43 : (slice.drop 0x43).take 1 = [0xf6#8] := by
                      rw [← hs1, hs1_eq, hs0_eq]; rfl
                    rw [show (3 : Nat) = 2 + 1 from rfl, List.take_add, List.drop_drop, hpre41, h43]
                    rfl
                  have hbytes2 := hbytes.2
                  have haRest1 : aRest1 = stdinLockFillBufAtom.bytes.drop 0x4a := by
                    have h := congrArg (List.drop 7) ha1_eq
                    rw [ha1, List.drop_drop] at h; simpa using h.symm
                  have hsRest1 : sRest1 = slice.drop 0x4a := by
                    have h := congrArg (List.drop 7) hs1_eq
                    rw [hs1, List.drop_drop] at h; simpa using h.symm
                  rw [haRest1, hsRest1] at hbytes2
                  unfold codeAtomRealizesBytes at hbytes2
                  simp only [X86.Obj.RelocKind.isGotPcRel, ↓reduceIte,
                    show (3 ≤ (0x52 : Nat) ∧ (0x46 + 4 : Nat) ≤ (0x52 : Nat) - 3) from by decide,
                    and_self, decide_true] at hbytes2
                  cases hg2 : matchVerbatimGap (0x52 - 3 - (0x46 + 4))
                      (stdinLockFillBufAtom.bytes.drop 0x4a) (slice.drop 0x4a) with
                  | none => simp [hg2] at hbytes2
                  | some p2 =>
                    rcases p2 with ⟨a2, s2'⟩
                    simp only [hg2] at hbytes2
                    obtain ⟨_, _, ha2, hs2, _⟩ := matchVerbatimGap_spec _ _ _ _ _ hg2
                    have ha2_eq : a2 = stdinLockFillBufAtom.bytes.drop 0x4f := by
                      rw [ha2, List.drop_drop]
                    have hs2_eq : s2' = slice.drop 0x4f := by
                      rw [hs2, List.drop_drop]
                    have ha2_7 : a2.take 7 = [0x27#8, 0xff#8, 0x15#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8] := by
                      rw [ha2_eq]; decide +kernel
                    have hs2_ge7 : 7 ≤ s2'.length := by
                      rw [hs2_eq, List.length_drop, hlenS, fillBuf_bytes_len]; decide
                    cases hs2_c : s2' with
                    | nil => simp [hs2_c] at hs2_ge7
                    | cons u0 v0 =>
                      cases v0 with
                      | nil => simp [hs2_c] at hs2_ge7
                      | cons u1 v1 =>
                        cases v1 with
                        | nil => simp [hs2_c] at hs2_ge7
                        | cons u2 v2 =>
                          cases v2 with
                          | nil => simp [hs2_c] at hs2_ge7
                          | cons u3 v3 =>
                            cases v3 with
                            | nil => simp [hs2_c] at hs2_ge7
                            | cons u4 v4 =>
                              cases v4 with
                              | nil => simp [hs2_c] at hs2_ge7
                              | cons u5 v5 =>
                                cases v5 with
                                | nil => simp [hs2_c] at hs2_ge7
                                | cons u6 uRest =>
                                  have ha2_cons : ∃ aRest2, a2 = 0x27#8 :: 0xff#8 :: 0x15#8 :: 0x00#8 :: 0x00#8 :: 0x00#8 :: 0x00#8 :: aRest2 := by
                                    refine ⟨a2.drop 7, ?_⟩
                                    have hcat := (List.take_append_drop 7 a2).symm
                                    rw [ha2_7] at hcat; exact hcat
                                  rcases ha2_cons with ⟨aRest2, ha2_c⟩
                                  rw [ha2_c, hs2_c] at hbytes2
                                  simp only [Bool.and_eq_true] at hbytes2
                                  have hu0_eq : u0 = 0x27#8 := checkGotWindow7_call_s0 hbytes2.1
                                  have h4e : (slice.drop 0x4e).take 2 = [0x75#8, 0x27#8] := by
                                    have hpre4e : (slice.drop 0x4e).take 1 = [0x75#8] := by
                                      have hno : sliceHasNoReloc stdinLockFillBufAtom.relocs 0x4e 1 = true := by decide +kernel
                                      rw [codeAtomRealizesSlice_slice_eq_of_bool (by
                                        simp only [codeAtomRealizesSlice, Bool.and_eq_true]; exact hreal) hno]
                                      decide +kernel
                                    have h4f : (slice.drop 0x4f).take 1 = [0x27#8] := by
                                      rw [← hs2_eq, hs2_c, hu0_eq]; rfl
                                    rw [show (2 : Nat) = 1 + 1 from rfl, List.take_add, List.drop_drop, hpre4e, h4f]
                                    rfl
                                  exact ⟨h41, h4e⟩

private abbrev fillBufEpilogueBytes : List (BitVec 8) :=
  [ 0x48#8, 0x29#8, 0xc8#8,
    0x49#8, 0x01#8, 0xce#8,
    0x4c#8, 0x89#8, 0x33#8,
    0x48#8, 0x89#8, 0x43#8, 0x08#8,
    0x48#8, 0x89#8, 0xd8#8,
    0x48#8, 0x83#8, 0xc4#8, 0x08#8,
    0x5b#8,
    0x41#8, 0x5c#8,
    0x41#8, 0x5d#8,
    0x41#8, 0x5e#8,
    0x41#8, 0x5f#8,
    0x5d#8,
    0xc3#8 ]

private theorem fillBuf_epilogue_bytes_eq :
    (stdinLockFillBufAtom.bytes.drop 0x89).take 31 = fillBufEpilogueBytes := by decide +kernel

private abbrev fillBufPostReadBytes : List (BitVec 8) :=
  [ 0x49#8, 0xc7#8, 0x47#8, 0x18#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8,
    0x49#8, 0x89#8, 0x47#8, 0x20#8,
    0x45#8, 0x88#8, 0x67#8, 0x28#8,
    0x31#8, 0xc9#8 ]

private theorem fillBuf_postread_bytes_eq :
    (stdinLockFillBufAtom.bytes.drop 0x77).take 18 = fillBufPostReadBytes := by decide +kernel

private abbrev fillBufPrologueBytes : List (BitVec 8) :=
  [ 0x55#8,
    0x48#8, 0x89#8, 0xe5#8,
    0x41#8, 0x57#8,
    0x41#8, 0x56#8,
    0x41#8, 0x55#8,
    0x41#8, 0x54#8,
    0x53#8,
    0x50#8,
    0x48#8, 0x89#8, 0xfb#8,
    0x4c#8, 0x8b#8, 0x3e#8,
    0x4d#8, 0x8b#8, 0x77#8, 0x08#8,
    0x49#8, 0x8b#8, 0x4f#8, 0x18#8,
    0x49#8, 0x8b#8, 0x47#8, 0x20#8,
    0x48#8, 0x39#8, 0xc1#8,
    0x72#8, 0x64#8,
    0x49#8, 0x8b#8, 0x47#8, 0x10#8,
    0x45#8, 0x0f#8, 0xb6#8, 0x67#8, 0x28#8,
    0x48#8, 0xba#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0x7f#8,
    0x48#8, 0x39#8, 0xd0#8,
    0x48#8, 0x0f#8, 0x42#8, 0xd0#8,
    0x31#8, 0xff#8 ]

private theorem fillBuf_noReloc_prologue :
    sliceHasNoReloc stdinLockFillBufAtom.relocs 0 65 = true := by decide

private theorem fillBuf_prologue_bytes_eq :
    (stdinLockFillBufAtom.bytes.drop 0).take 65 = fillBufPrologueBytes := by decide +kernel

private theorem fillBuf_noReloc_4a :
    sliceHasNoReloc stdinLockFillBufAtom.relocs 0x4a 4 = true := by decide

private theorem fillBuf_4a_bytes_eq :
    (stdinLockFillBufAtom.bytes.drop 0x4a).take 4 = [0x48#8, 0x83#8, 0xf8#8, 0xff#8] := by decide +kernel

private abbrev pop6RetBytes : List (BitVec 8) :=
  [0x5b#8, 0x41#8, 0x5c#8, 0x41#8, 0x5d#8, 0x41#8, 0x5e#8, 0x41#8, 0x5f#8, 0x5d#8, 0xc3#8]

private theorem step_pop6_ret_56 {runCfg : RunCfg} {base : BitVec 64} {off : Nat}
    {slice : List (BitVec 8)} {rb0 rb : X86Regs} {retAddr raxVal : BitVec 64} {cap : Nat}
    {F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hNoExt : ∀ p, runCfg.prog.externAt? p = none)
    (hchunk : X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 off) pop6RetBytes)
    (hCap56 : 56 ≤ cap) (hCap264 : cap ≤ 2 ^ 64)
    (hRsp : rb.readReg64 .rsp = rb0.readReg64 .rsp - 48#64)
    (hRax : rb.readReg64 .rax = raxVal)
    (hDf : rb.rflags.df = false) (hDf0 : rb0.rflags.df = false)
    (hPost : ∀ rbOut : X86Regs,
      SysvPreserved sysv6Cc rb0 rbOut →
      rbOut.readReg64 .rax = raxVal →
      (X86.codeAt base slice ∗ X86.regsOwn rbOut ∗ X86.retSlot (rb0.readReg64 .rsp) retAddr ∗
       X86.stackBytes (rb0.readReg64 .rsp) cap ∗ F) ⊢ post retAddr) :
    let rsp0 := rb0.readReg64 .rsp
    X86.Reaches runCfg (base + BitVec.ofNat 64 off)
      (X86.codeAt base slice ∗ X86.regsOwn rb ∗
       (X86.retSlot rsp0 retAddr ∗
        X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
        X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r15) ∗
        X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .r14) ∗
        X86.ptsToU64 (rsp0 - 32#64) .full (rb0.readReg64 .r13) ∗
        X86.ptsToU64 (rsp0 - 40#64) .full (rb0.readReg64 .r12) ∗
        X86.ptsToU64 (rsp0 - 48#64) .full (rb0.readReg64 .rbx) ∗
        X86.ptsToUninit (rsp0 - 56#64) 8 ∗
        X86.stackBytes (rsp0 - 56#64) (cap - 56) ∗ F)) post := by
  intro rsp0
  have hcode (d len : Nat) (sub : List (BitVec 8))
      (hoff : d + len ≤ pop6RetBytes.length)
      (heq : (pop6RetBytes.drop d).take len = sub) :
      X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 (off + d)) sub :=
    codeAt_chunk_sub hchunk (by omega) (by simpa [Nat.add_sub_cancel_left] using hoff)
      (by simpa [Nat.add_sub_cancel_left] using heq)
  -- +0: pop rbx (5b)
  refine step_pop_val (off := off) (by simpa using hcode 0 1 [0x5b#8] (by decide) (by decide))
    (hNoExt _) (by decide) (by decide) (by decide) (dst := .rbx) (q := .full) (v := rb0.readReg64 .rbx)
    hRsp (bv64_sub_add rsp0 48#64 8#64 40#64 rfl) (by sep_perm) ?_
  -- +1: pop r12 (41 5c)
  refine step_pop_val (off := off + 1) (hcode 1 2 [0x41#8, 0x5c#8] (by decide) (by decide))
    (hNoExt _) (by decide) (by decide) (by decide) (dst := .r12) (q := .full) (v := rb0.readReg64 .r12)
    (by simp only [↓readReg64_writeReg64_self, ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true])
    (bv64_sub_add rsp0 40#64 8#64 32#64 rfl) (by sep_perm) ?_
  -- +3: pop r13 (41 5d)
  refine step_pop_val (off := off + 3) (hcode 3 2 [0x41#8, 0x5d#8] (by decide) (by decide))
    (hNoExt _) (by decide) (by decide) (by decide) (dst := .r13) (q := .full) (v := rb0.readReg64 .r13)
    (by simp only [↓readReg64_writeReg64_self, ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true])
    (bv64_sub_add rsp0 32#64 8#64 24#64 rfl) (by sep_perm) ?_
  -- +5: pop r14 (41 5e)
  refine step_pop_val (off := off + 5) (hcode 5 2 [0x41#8, 0x5e#8] (by decide) (by decide))
    (hNoExt _) (by decide) (by decide) (by decide) (dst := .r14) (q := .full) (v := rb0.readReg64 .r14)
    (by simp only [↓readReg64_writeReg64_self, ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true])
    (bv64_sub_add rsp0 24#64 8#64 16#64 rfl) (by sep_perm) ?_
  -- +7: pop r15 (41 5f)
  refine step_pop_val (off := off + 7) (hcode 7 2 [0x41#8, 0x5f#8] (by decide) (by decide))
    (hNoExt _) (by decide) (by decide) (by decide) (dst := .r15) (q := .full) (v := rb0.readReg64 .r15)
    (by simp only [↓readReg64_writeReg64_self, ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true])
    (bv64_sub_add rsp0 16#64 8#64 8#64 rfl) (by sep_perm) ?_
  -- +9: pop rbp (5d)
  refine step_pop_val (off := off + 9) (hcode 9 1 [0x5d#8] (by decide) (by decide))
    (hNoExt _) (by decide) (by decide) (by decide) (dst := .rbp) (q := .full) (v := rb0.readReg64 .rbp)
    (by simp only [↓readReg64_writeReg64_self, ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true])
    (bv64_sub_add_cancel rsp0 8#64) (by sep_perm) ?_
  -- +10: ret (c3)
  refine step_ret_val (off := off + 10) (hcode 10 1 [0xc3#8] (by decide) (by decide))
    (rsp0 := rsp0) (retAddr := retAddr) (hNoExt _)
    (by simp only [↓readReg64_writeReg64_self, ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true])
    (by sep_perm) ?_
  refine step_rb_let fun rbOut hrbOut => ?_
  have hPresOut : SysvPreserved sysv6Cc rb0 rbOut := by
    rw [hrbOut]
    refine sysvPreserved_of_same_calleeSaved ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp only [↓readReg64_writeReg64_self, rsp0]
    · simp only [↓rflags_writeReg64, hDf, hDf0]
    · simp only [↓readReg64_writeReg64_self, ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
    · simp only [↓readReg64_writeReg64_self, ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
    · simp only [↓readReg64_writeReg64_self, ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
    · simp only [↓readReg64_writeReg64_self, ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
    · simp only [↓readReg64_writeReg64_self, ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
    · simp only [↓readReg64_writeReg64_self, ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
  have hRaxOut : rbOut.readReg64 .rax = raxVal := by
    rw [hrbOut]; simp only [↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hRax]
  clear hrbOut
  have hrejoin :
      (X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
       X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r15) ∗
       X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .r14) ∗
       X86.ptsToU64 (rsp0 - 32#64) .full (rb0.readReg64 .r13) ∗
       X86.ptsToU64 (rsp0 - 40#64) .full (rb0.readReg64 .r12) ∗
       X86.ptsToU64 (rsp0 - 48#64) .full (rb0.readReg64 .rbx) ∗
       X86.ptsToUninit (rsp0 - 56#64) 8 ∗
       X86.stackBytes (rsp0 - 56#64) (cap - 56)) ⊢ |==> X86.stackBytes rsp0 cap := by
    have h6 : (X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
        X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r15) ∗
        X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .r14) ∗
        X86.ptsToU64 (rsp0 - 32#64) .full (rb0.readReg64 .r13) ∗
        X86.ptsToU64 (rsp0 - 40#64) .full (rb0.readReg64 .r12) ∗
        X86.ptsToU64 (rsp0 - 48#64) .full (rb0.readReg64 .rbx)) ⊢
        |==> (X86.ptsToUninit (rsp0 - 8#64) 8 ∗ X86.ptsToUninit (rsp0 - 16#64) 8 ∗
              X86.ptsToUninit (rsp0 - 24#64) 8 ∗ X86.ptsToUninit (rsp0 - 32#64) 8 ∗
              X86.ptsToUninit (rsp0 - 40#64) 8 ∗ X86.ptsToUninit (rsp0 - 48#64) 8) := by
      refine bupd_sepConj_lsd (ptsToU64_to_uninit _ _) ?_
      refine bupd_sepConj_lsd (ptsToU64_to_uninit _ _) ?_
      refine bupd_sepConj_lsd (ptsToU64_to_uninit _ _) ?_
      refine bupd_sepConj_lsd (ptsToU64_to_uninit _ _) ?_
      refine bupd_sepConj_lsd (ptsToU64_to_uninit _ _) (ptsToU64_to_uninit _ _)
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
           X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r15) ∗
           X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .r14) ∗
           X86.ptsToU64 (rsp0 - 32#64) .full (rb0.readReg64 .r13) ∗
           X86.ptsToU64 (rsp0 - 40#64) .full (rb0.readReg64 .r12) ∗
           X86.ptsToU64 (rsp0 - 48#64) .full (rb0.readReg64 .rbx)) ∗
          (X86.ptsToUninit (rsp0 - 56#64) 8 ∗ X86.stackBytes (rsp0 - 56#64) (cap - 56))) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ h6) ?_
    refine X86.Entails.trans (X86.bupd_frame_r _ _) ?_
    refine X86.bupd_mono ?_
    exact X86.Entails.trans (by sep_perm) (frame_join_56 rsp0 hCap56 hCap264)
  refine step_bupd_sub (by sep_perm) hrejoin ?_
  refine reaches_done ?_
  exact X86.Entails.trans (by sep_perm) (hPost rbOut hPresOut hRaxOut)

private theorem bv64_sub56_add8 (x : BitVec 64) : x - 56#64 + 8#64 = x - 48#64 := by bv_omega

private theorem fillBuf_epilogue_89 {runCfg : RunCfg} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {rb0 rb : X86Regs} {retAddr sretPtr sliceBase sliceLen : BitVec 64} {cap : Nat}
    {F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hNoExt : ∀ p, runCfg.prog.externAt? p = none)
    (hreal : codeAtomRealizesSlice stdinLockFillBufAtom pl slice = true)
    (hCap56 : 56 ≤ cap) (hCap264 : cap ≤ 2 ^ 64)
    (hRsp : rb.readReg64 .rsp = rb0.readReg64 .rsp - 56#64)
    (hDf : rb.rflags.df = false) (hDf0 : rb0.rflags.df = false)
    (hRbx : rb.readReg64 .rbx = sretPtr)
    (hR14 : rb.readReg64 .r14 + rb.readReg64 .rcx = sliceBase)
    (hRax : rb.readReg64 .rax - rb.readReg64 .rcx = sliceLen)
    (hPost : ∀ rbOut : X86Regs,
      SysvPreserved sysv6Cc rb0 rbOut →
      rbOut.readReg64 .rax = sretPtr →
      (X86.codeAt (pl.atomAddr stdinLockFillBufAtom.id) slice ∗
       X86.regsOwn rbOut ∗ X86.retSlot (rb0.readReg64 .rsp) retAddr ∗
       X86.stackBytes (rb0.readReg64 .rsp) cap ∗
       X86.ptsToU64 sretPtr .full sliceBase ∗
       X86.ptsToU64 (sretPtr + 8#64) .full sliceLen ∗ F) ⊢ post retAddr) :
    let base := pl.atomAddr stdinLockFillBufAtom.id
    let rsp0 := rb0.readReg64 .rsp
    X86.Reaches runCfg (base + 0x89#64)
      (X86.codeAt base slice ∗ X86.regsOwn rb ∗ X86.retSlot rsp0 retAddr ∗
       X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
       X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r15) ∗
       X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .r14) ∗
       X86.ptsToU64 (rsp0 - 32#64) .full (rb0.readReg64 .r13) ∗
       X86.ptsToU64 (rsp0 - 40#64) .full (rb0.readReg64 .r12) ∗
       X86.ptsToU64 (rsp0 - 48#64) .full (rb0.readReg64 .rbx) ∗
       X86.ptsToUninit (rsp0 - 56#64) 8 ∗
       X86.stackBytes (rsp0 - 56#64) (cap - 56) ∗
       X86.ptsToUninit sretPtr 16 ∗ F) post := by
  intro base rsp0
  have h89 : X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 0x89) fillBufEpilogueBytes :=
    codeAt_atom_noReloc_eq hreal (by decide) (by rw [fillBuf_bytes_len]; decide) fillBuf_epilogue_bytes_eq
  have hcode (off len : Nat) (sub : List (BitVec 8))
      (hge : 0x89 ≤ off) (hoff : (off - 0x89) + len ≤ fillBufEpilogueBytes.length)
      (heq : (fillBufEpilogueBytes.drop (off - 0x89)).take len = sub) :
      X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 off) sub :=
    codeAt_chunk_sub h89 hge hoff heq
  -- Split sretPtr 16 -> 8 + 8
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ X86.ptsToUninit sretPtr 16 ∗ _) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ (uninit16_split_8 sretPtr)) ?_
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ X86.codeAt base slice ∗ X86.regsOwn rb ∗ X86.retSlot rsp0 retAddr ∗
        X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
        X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r15) ∗
        X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .r14) ∗
        X86.ptsToU64 (rsp0 - 32#64) .full (rb0.readReg64 .r13) ∗
        X86.ptsToU64 (rsp0 - 40#64) .full (rb0.readReg64 .r12) ∗
        X86.ptsToU64 (rsp0 - 48#64) .full (rb0.readReg64 .rbx) ∗
        X86.ptsToUninit (rsp0 - 56#64) 8 ∗
        X86.stackBytes (rsp0 - 56#64) (cap - 56) ∗
        X86.ptsToUninit sretPtr 8 ∗ X86.ptsToUninit (sretPtr + 8#64) 8 ∗ F) ?_
  -- 0x89: sub rax, rcx (48 29 c8)
  refine step_r (hcode 0x89 3 [0x48#8, 0x29#8, 0xc8#8] (by decide) (by decide) (by decide))
    (step_sub_reg64_reg64 (cfg := runCfg) (pc := base + 0x89#64)
      (bs := [0x48#8, 0x29#8, 0xc8#8]) (dst := .rax) (src := .rcx)
      (hNoExt _) (by decide) (by decide) (by decide))
    ?_
  -- 0x8c: add r14, rcx (49 01 ce)
  refine step_r (hcode 0x8c 3 [0x49#8, 0x01#8, 0xce#8] (by decide) (by decide) (by decide))
    (step_add_reg64_reg64 (cfg := runCfg) (pc := base + 0x8c#64)
      (bs := [0x49#8, 0x01#8, 0xce#8]) (dst := .r14) (src := .rcx)
      (hNoExt _) (by decide) (by decide) (by decide))
    ?_
  refine step_rb_let fun rb8f hrb8f => ?_
  have hRbx8f : rb8f.readReg64 .rbx = sretPtr := by
    rw [hrb8f]; simp only [↓readReg64_setRFlags, ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hRbx]
  have hR14_8f : rb8f.readReg64 .r14 = sliceBase := by
    rw [hrb8f]; simp only [↓readReg64_setRFlags, ↓readReg64_writeReg64_self, ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hR14]
  have hRax8f : rb8f.readReg64 .rax = sliceLen := by
    rw [hrb8f]; simp only [↓readReg64_setRFlags, ↓readReg64_writeReg64_self, ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hRax]
  have hRsp8f : rb8f.readReg64 .rsp = rsp0 - 56#64 := by
    rw [hrb8f]; simp only [↓readReg64_setRFlags, ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hRsp]; rfl
  have hDf8f : rb8f.rflags.df = false := by
    rw [hrb8f]; simp only [↓rflags_setRFlags, computeAdd_df, computeSub_df, hDf]
  clear hrb8f
  -- 0x8f: mov [rbx], r14 (4c 89 33)
  refine step_store64_uninit_val (hcode 0x8f 3 [0x4c#8, 0x89#8, 0x33#8] (by decide) (by decide) (by decide))
    (baseReg := .rbx) (src := .r14) (disp := 0#64) (addr := sretPtr) (val := sliceBase)
    (hNoExt _) (by decide) (by decide) (by decide)
    (by rw [hRbx8f, BitVec.add_zero]) hR14_8f (by sep_perm) ?_
  -- 0x92: mov [rbx+0x8], rax (48 89 43 08)
  refine step_store64_uninit_val (hcode 0x92 4 [0x48#8, 0x89#8, 0x43#8, 0x08#8] (by decide) (by decide) (by decide))
    (baseReg := .rbx) (src := .rax) (disp := 8#64) (addr := sretPtr + 8#64) (val := sliceLen)
    (hNoExt _) (by decide) (by decide) (by decide)
    (by rw [hRbx8f]) hRax8f (by sep_perm) ?_
  -- 0x96: mov rax, rbx (48 89 d8)
  refine step_r (hcode 0x96 3 [0x48#8, 0x89#8, 0xd8#8] (by decide) (by decide) (by decide))
    (step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x96#64)
      (bs := [0x48#8, 0x89#8, 0xd8#8]) (dst := .rax) (src := .rbx)
      (hNoExt _) (by decide) (by decide) (by decide))
    ?_
  -- 0x99: add rsp, 8 (48 83 c4 08)
  refine step_r (hcode 0x99 4 [0x48#8, 0x83#8, 0xc4#8, 0x08#8] (by decide) (by decide) (by decide))
    (step_add_reg64_imm (cfg := runCfg) (pc := base + 0x99#64) (imm := 8#64)
      (bs := [0x48#8, 0x83#8, 0xc4#8, 0x08#8]) (r := .rsp)
      (hNoExt _) (by decide) (by decide) (by decide))
    ?_
  refine step_rb_let fun rbE1 hrbE1 => ?_
  have hRaxE1 : rbE1.readReg64 .rax = sretPtr := by
    rw [hrbE1]; simp only [↓readReg64_setRFlags, ↓readReg64_writeReg64_self,
      ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hRbx8f]
  have hRspE1 : rbE1.readReg64 .rsp = rsp0 - 48#64 := by
    rw [hrbE1]; simp only [↓readReg64_setRFlags, ↓readReg64_writeReg64_self,
      ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hRsp8f]
    exact bv64_sub56_add8 rsp0
  have hDfE1 : rbE1.rflags.df = false := by
    rw [hrbE1]; simp only [↓rflags_setRFlags, ↓rflags_writeReg64, computeAdd_df, hDf8f]
  clear hrbE1
  have h9d : X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 0x9d) pop6RetBytes :=
    hcode 0x9d 11 pop6RetBytes (by decide) (by decide) (by decide)
  refine X86.Reaches.mono_pre (by sep_perm)
    (step_pop6_ret_56 (base := base) (off := 0x9d) (rb0 := rb0) (rb := rbE1)
      (retAddr := retAddr) (raxVal := sretPtr) (cap := cap)
      (F := X86.ptsToU64 sretPtr .full sliceBase ∗ X86.ptsToU64 (sretPtr + 8#64) .full sliceLen ∗ F)
      hNoExt h9d hCap56 hCap264 hRspE1 hRaxE1 hDfE1 hDf0
      (fun rbOut hPresOut hRaxOut =>
        X86.Entails.trans (by sep_perm) (hPost rbOut hPresOut hRaxOut)))

public section

/-- Placement-generic proof of
    `<std::io::stdio::StdinLock as std::io::BufRead>::fill_buf(sretPtr, lockPtr)`.
    Handles both the buffered fast path (`pos < filled`, zero syscalls/calls) and the refill path
    (`filled ≤ pos`, invoking `read(0, bufPtr, stdinFillBufReqLen cap)` via `GOTPCREL`). -/
public theorem stdinLockFillBuf_fnSpecAt {runCfg : RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (sretPtr lockPtr brPtr bufPtr cap pos filled : BitVec 64)
    (initByte : BitVec 8) (qLock qBuf qCap : Dfrac)
    (P : X86.SepProp) (Q : BitVec 64 → X86.SepProp)
    (readStackNeed stackNeed : Nat)
    (hStackMin : 64 ≤ stackNeed)
    (hReadStack : filled.toNat ≤ pos.toNat → readStackNeed + 64 ≤ stackNeed)
    (hCode : ctx ⊢ CodeAtomLoaded stdinLockFillBufAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hReadDef : filled.toNat ≤ pos.toNat → pl.isUndefWeakTarget (.sym "read" false) = false)
    (hReadGot : filled.toNat ≤ pos.toNat → ctx ⊢ GotSlotFrozen pl (.sym "read" false))
    (hRead : filled.toNat ≤ pos.toNat →
      FnSpecAt runCfg (pl.symAddr "read") ctx
        (cReadFd0ExistsFnSpec bufPtr (stdinFillBufReqLen cap) P Q readStackNeed tls)) :
    FnSpecAt runCfg (pl.atomAddr stdinLockFillBufAtom.id) ctx
      (stdinLockFillBufSretFnSpec sretPtr lockPtr brPtr bufPtr cap pos filled
        initByte qLock qBuf qCap P Q stackNeed tls) := by
  let base := pl.atomAddr stdinLockFillBufAtom.id
  intro rb0 retAddr capStk hAlign0 hDf0 hCap
  dsimp only [stdinLockFillBufSretFnSpec] at hCap ⊢
  rw [Helpers.readCallConvArgs_sysv6]; dsimp only
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (ctx ∗ ⌜rb0.readReg64 .rdi = sretPtr ∧ rb0.readReg64 .rsi = lockPtr⌝ ∗ _)) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ (X86.Entails.of_eq (X86.pers_dup ctx))) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ hCode)) ?_
  refine X86.Reaches.mono_pre (by sep_perm) ?_
  refine reaches_of_codeAtomLoaded fun slice hReal => ?_
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ ⌜rb0.readReg64 .rdi = sretPtr ∧ rb0.readReg64 .rsi = lockPtr⌝ ∗ _) ?_
  refine X86.Reaches.pure_left fun ⟨hRdi0, hRsi0⟩ => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ X86.stackBytes (rb0.readReg64 .rsp) capStk ∗ _) ?_
  refine reaches_stackBytes_bounds fun hSpLe hCap264 => ?_
  let rsp0 := rb0.readReg64 .rsp
  have hCap56 : 56 ≤ capStk := by omega
  obtain ⟨hPreGot41, hPreGot4e⟩ := fillBuf_pre_got_bytes hReal
  -- Split stackBytes rsp0 capStk -> 7 * 8 bytes + stackBytes (rsp0 - 56) (capStk - 56)
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ (frame_split_56 rsp0 hCap56)) ?_
  have hPrologueChunk : X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 0) fillBufPrologueBytes :=
    codeAt_atom_noReloc_eq hReal fillBuf_noReloc_prologue
      (by rw [fillBuf_bytes_len]; decide) fillBuf_prologue_bytes_eq
  have hcodeP (off len : Nat) (sub : List (BitVec 8))
      (hoffP : off + len ≤ fillBufPrologueBytes.length)
      (heqP : (fillBufPrologueBytes.drop off).take len = sub) :
      X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 off) sub :=
    codeAt_chunk_sub hPrologueChunk (Nat.zero_le _) (by simpa using hoffP) (by simpa using heqP)
  -- 0x00: push rbp (55)
  change X86.Reaches runCfg base _ _
  have hpc0 : base = base + BitVec.ofNat 64 0 := (BitVec.add_zero base).symm
  rw [hpc0]
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ X86.codeAt base slice ∗ X86.regsOwn rb0 ∗ _) ?_
  refine step_push_val (hcodeP 0 1 [0x55#8] (by decide) (by decide))
    (hNoExt _) (by decide) (by decide) (by decide) (src := .rbp)
    rfl (rfl : rsp0 - 8#64 = rsp0 - 8#64) rfl (by sep_perm) ?_
  -- 0x01: mov rbp, rsp (48 89 e5)
  refine step_r (hcodeP 1 3 [0x48#8, 0x89#8, 0xe5#8] (by decide) (by decide))
    (step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x01#64)
      (bs := [0x48#8, 0x89#8, 0xe5#8]) (dst := .rbp) (src := .rsp)
      (hNoExt _) (by decide) (by decide) (by decide))
    ?_
  -- 0x04: push r15 (41 57)
  refine step_push_val (hcodeP 4 2 [0x41#8, 0x57#8] (by decide) (by decide))
    (src := .r15) (val := rb0.readReg64 .r15) (hNoExt _) (by decide) (by decide) (by decide)
    (by simp only [↓readReg64_writeReg64_self, ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true])
    (bv64_sub_sub rsp0 8#64 8#64 16#64 rfl)
    (by simp only [↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true])
    (by sep_perm) ?_
  -- 0x06: push r14 (41 56)
  refine step_push_val (hcodeP 6 2 [0x41#8, 0x56#8] (by decide) (by decide))
    (src := .r14) (val := rb0.readReg64 .r14) (hNoExt _) (by decide) (by decide) (by decide)
    (by simp only [↓readReg64_writeReg64_self])
    (bv64_sub_sub rsp0 16#64 8#64 24#64 rfl)
    (by simp only [↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true])
    (by sep_perm) ?_
  -- 0x08: push r13 (41 55)
  refine step_push_val (hcodeP 8 2 [0x41#8, 0x55#8] (by decide) (by decide))
    (src := .r13) (val := rb0.readReg64 .r13) (hNoExt _) (by decide) (by decide) (by decide)
    (by simp only [↓readReg64_writeReg64_self])
    (bv64_sub_sub rsp0 24#64 8#64 32#64 rfl)
    (by simp only [↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true])
    (by sep_perm) ?_
  -- 0x0a: push r12 (41 54)
  refine step_push_val (hcodeP 0xa 2 [0x41#8, 0x54#8] (by decide) (by decide))
    (src := .r12) (val := rb0.readReg64 .r12) (hNoExt _) (by decide) (by decide) (by decide)
    (by simp only [↓readReg64_writeReg64_self])
    (bv64_sub_sub rsp0 32#64 8#64 40#64 rfl)
    (by simp only [↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true])
    (by sep_perm) ?_
  -- 0x0c: push rbx (53)
  refine step_push_val (hcodeP 0xc 1 [0x53#8] (by decide) (by decide))
    (src := .rbx) (val := rb0.readReg64 .rbx) (hNoExt _) (by decide) (by decide) (by decide)
    (by simp only [↓readReg64_writeReg64_self])
    (bv64_sub_sub rsp0 40#64 8#64 48#64 rfl)
    (by simp only [↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true])
    (by sep_perm) ?_
  -- 0x0d: push rax (50)
  refine step_push_val (hcodeP 0xd 1 [0x50#8] (by decide) (by decide))
    (src := .rax) (val := rb0.readReg64 .rax) (hNoExt _) (by decide) (by decide) (by decide)
    (by simp only [↓readReg64_writeReg64_self])
    (bv64_sub_sub rsp0 48#64 8#64 56#64 rfl)
    (by simp only [↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true])
    (by sep_perm) ?_
  refine step_rb_let fun rbP2 hrbP2 => ?_
  have hRspP2 : rbP2.readReg64 .rsp = rsp0 - 56#64 := by
    rw [hrbP2]; simp only [↓readReg64_writeReg64_self]
  have hRdiP2 : rbP2.readReg64 .rdi = sretPtr := by
    rw [hrbP2]; simp only [↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hRdi0]
  have hRsiP2 : rbP2.readReg64 .rsi = lockPtr := by
    rw [hrbP2]; simp only [↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hRsi0]
  have hDfP2 : rbP2.rflags.df = false := by
    rw [hrbP2]; simp only [↓rflags_writeReg64, hDf0]
  -- Immediately convert the alignment scratch slot at (rsp0 - 56#64) back to uninit
  clear hrbP2
  refine step_uninit_slot (addr := rsp0 - 56#64) (v := rb0.readReg64 .rax) (by sep_perm) ?_
  -- 0x0e: mov rbx, rdi (48 89 fb)
  refine step_r (hcodeP 0xe 3 [0x48#8, 0x89#8, 0xfb#8] (by decide) (by decide))
    (step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x0e#64)
      (bs := [0x48#8, 0x89#8, 0xfb#8]) (dst := .rbx) (src := .rdi)
      (hNoExt _) (by decide) (by decide) (by decide))
    ?_
  -- 0x11: mov r15, [rsi] (4c 8b 3e)
  refine step_load64_val (hcodeP 0x11 3 [0x4c#8, 0x8b#8, 0x3e#8] (by decide) (by decide))
    (dst := .r15) (baseReg := .rsi) (disp := 0#64) (addr := lockPtr) (v := brPtr) (q := qLock)
    (hNoExt _) (by decide) (by decide) (by decide)
    (by simp only [↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hRsiP2, BitVec.add_zero])
    (by sep_perm) ?_
  -- 0x14: mov r14, [r15+0x8] (4d 8b 77 08)
  refine step_load64_val (hcodeP 0x14 4 [0x4d#8, 0x8b#8, 0x77#8, 0x08#8] (by decide) (by decide))
    (dst := .r14) (baseReg := .r15) (disp := 8#64) (addr := brPtr + 8#64) (v := bufPtr) (q := qBuf)
    (hNoExt _) (by decide) (by decide) (by decide)
    (by simp only [↓readReg64_writeReg64_self])
    (by sep_perm) ?_
  -- 0x18: mov rcx, [r15+0x18] (49 8b 4f 18)
  refine step_load64_val (hcodeP 0x18 4 [0x49#8, 0x8b#8, 0x4f#8, 0x18#8] (by decide) (by decide))
    (dst := .rcx) (baseReg := .r15) (disp := 0x18#64) (addr := brPtr + 0x18#64) (v := pos) (q := .full)
    (hNoExt _) (by decide) (by decide) (by decide)
    (by simp only [↓readReg64_writeReg64_self, ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true])
    (by sep_perm) ?_
  -- 0x1c: mov rax, [r15+0x20] (49 8b 47 20)
  refine step_load64_val (hcodeP 0x1c 4 [0x49#8, 0x8b#8, 0x47#8, 0x20#8] (by decide) (by decide))
    (dst := .rax) (baseReg := .r15) (disp := 0x20#64) (addr := brPtr + 0x20#64) (v := filled) (q := .full)
    (hNoExt _) (by decide) (by decide) (by decide)
    (by simp only [↓readReg64_writeReg64_self, ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true])
    (by sep_perm) ?_
  -- 0x20: cmp rcx, rax (48 39 c1)
  refine step_r (hcodeP 0x20 3 [0x48#8, 0x39#8, 0xc1#8] (by decide) (by decide))
    (step_cmp_reg64_reg64 (cfg := runCfg) (pc := base + 0x20#64)
      (bs := [0x48#8, 0x39#8, 0xc1#8]) (r1 := .rcx) (r2 := .rax)
      (hNoExt _) (by decide) (by decide) (by decide))
    ?_
  -- 0x23: jb 0x89 (72 64)
  by_cases hlt : pos.toNat < filled.toNat
  · -- Case A: Buffered non-empty (jb taken -> 0x89)
    have hcond : X86.evalCond .b (X86.computeSub .Q64 pos filled false rbP2.rflags.df).2 = true := by
      rw [evalCond_b_computeSub_Q64]; simp [hlt]
    refine step_r_to (base + 0x89#64) (hcodeP 0x23 2 [0x72#8, 0x64#8] (by decide) (by decide))
      (step_jcc_rel (cfg := runCfg) (pc := base + 0x23#64) (disp := 0x64#64)
        (bs := [0x72#8, 0x64#8]) (cc := .b) (hNoExt _) (by decide) (by decide) (by decide))
      (by simp only [List.length_cons, List.length_nil, ↓readReg64_writeReg64_self,
            ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, ↓rflags_writeReg64,
            ↓rflags_setRFlags, hcond, ↓reduceIte]
          exact bv64_add3_eq base 0x23#64 2#64 0x64#64 0x89#64 rfl)
      ?_
    refine step_rb_let fun rbA hrbA => ?_
    have hRspA : rbA.readReg64 .rsp = rsp0 - 56#64 := by
      rw [hrbA]; simp only [↓readReg64_setRFlags, ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hRspP2]
    have hDfA : rbA.rflags.df = false := by
      rw [hrbA]; simp only [↓rflags_setRFlags, ↓rflags_writeReg64, computeSub_df, hDfP2]
    have hRbxA : rbA.readReg64 .rbx = sretPtr := by
      rw [hrbA]; simp only [↓readReg64_setRFlags, ↓readReg64_writeReg64_self,
        ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hRdiP2]
    have hR14A : rbA.readReg64 .r14 + rbA.readReg64 .rcx = bufPtr + pos := by
      rw [hrbA]; simp only [↓readReg64_setRFlags, ↓readReg64_writeReg64_self,
        ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
    have hRaxA : rbA.readReg64 .rax - rbA.readReg64 .rcx = filled - pos := by
      rw [hrbA]; simp only [↓readReg64_setRFlags, ↓readReg64_writeReg64_self,
        ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
    clear hrbA
    refine X86.Reaches.mono_pre (by sep_perm)
      (fillBuf_epilogue_89 (rb0 := rb0) (rb := rbA) (retAddr := retAddr) (sretPtr := sretPtr)
        (sliceBase := bufPtr + pos) (sliceLen := filled - pos) (cap := capStk)
        hNoExt hReal hCap56 hCap264 hRspA hDfA hDf0 hRbxA hR14A hRaxA ?_)
    intro rbOut hpres hrax
    refine finish_fnSpec_post (rb := rb0) (rb' := rbOut) (retAddr := retAddr) (cap := capStk)
      (Drop := X86.codeAt base slice ∗ ctx) hpres ?_
    simp only [Helpers.readCallConvRets_sysv6, hrax, hlt, ↓reduceIte]
    refine X86.Entails.trans ?_ (X86.sepConj_mono_left _
      (X86.pure_sepConj_intro_left trivial
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
          (X86.sepConj_mono_right _
            (X86.pure_sepConj_intro_left trivial X86.Entails.rfl))))))
    sep_perm
  · -- Case B: Buffer exhausted (filled.toNat ≤ pos.toNat, jb not taken -> 0x25)
    have hge : filled.toNat ≤ pos.toNat := Nat.le_of_not_lt hlt
    have hcond : X86.evalCond .b (X86.computeSub .Q64 pos filled false rbP2.rflags.df).2 = false := by
      rw [evalCond_b_computeSub_Q64]; simp [hlt]
    refine step_r_to (base + 0x25#64) (hcodeP 0x23 2 [0x72#8, 0x64#8] (by decide) (by decide))
      (step_jcc_rel (cfg := runCfg) (pc := base + 0x23#64) (disp := 0x64#64)
        (bs := [0x72#8, 0x64#8]) (cc := .b) (hNoExt _) (by decide) (by decide) (by decide))
      (by simp only [List.length_cons, List.length_nil, ↓readReg64_writeReg64_self,
            ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, ↓rflags_writeReg64,
            ↓rflags_setRFlags, hcond, Bool.false_eq_true, ↓reduceIte]
          exact bv64_add2_eq base 0x23#64 2#64 0x25#64 rfl)
      ?_
    refine step_rb_let fun rbB hrbB => ?_
    have hRspB : rbB.readReg64 .rsp = rsp0 - 56#64 := by
      rw [hrbB]; simp only [↓readReg64_setRFlags, ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hRspP2]
    have hRbxB : rbB.readReg64 .rbx = sretPtr := by
      rw [hrbB]; simp only [↓readReg64_setRFlags, ↓readReg64_writeReg64_self,
        ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hRdiP2]
    have hR14B : rbB.readReg64 .r14 = bufPtr := by
      rw [hrbB]; simp only [↓readReg64_setRFlags, ↓readReg64_writeReg64_self,
        ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
    have hR15B : rbB.readReg64 .r15 = brPtr := by
      rw [hrbB]; simp only [↓readReg64_setRFlags, ↓readReg64_writeReg64_self,
        ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
    have hDfB : rbB.rflags.df = false := by
      rw [hrbB]; simp only [↓rflags_setRFlags, ↓rflags_writeReg64, computeSub_df, hDfP2]
    clear hrbB
    -- 0x25: mov rax, [r15+0x10] (49 8b 47 10)
    refine step_m (hcodeP 0x25 4 [0x49#8, 0x8b#8, 0x47#8, 0x10#8] (by decide) (by decide))
      (by
        have hstep := step_mov_reg64_mem64 (cfg := runCfg) (pc := base + 0x25#64) (disp := 0x10#64)
          (bs := [0x49#8, 0x8b#8, 0x47#8, 0x10#8]) (dst := .rax) (base := .r15) (q := qCap) (v := cap)
          (rb := rbB) (hNoExt _) (by decide) (by decide) (by decide)
        dsimp only at hstep; rw [hR15B] at hstep; exact hstep)
      (by sep_perm)
      ?_
    -- 0x29: movzx r12d, BYTE PTR [r15+0x28] (45 0f b6 67 28)
    refine step_m (hcodeP 0x29 5 [0x45#8, 0x0f#8, 0xb6#8, 0x67#8, 0x28#8] (by decide) (by decide))
      (by
        have hstep := step_movzx_reg32_mem8 (cfg := runCfg) (pc := base + 0x29#64) (disp := 0x28#64)
          (bs := [0x45#8, 0x0f#8, 0xb6#8, 0x67#8, 0x28#8]) (dst := .r12) (base := .r15)
          (rb := rbB.writeReg64 .rax cap) (q := .full) (b := initByte) (hNoExt _) (by decide) (by decide) (by decide)
        dsimp only at hstep
        have hr15 : (rbB.writeReg64 .rax cap).readReg64 .r15 = brPtr := by
          simp only [↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hR15B]
        rw [hr15] at hstep; exact hstep)
      (by sep_perm)
      ?_
    -- 0x2e: movabs rdx, 0x7fffffffffffffff (48 ba ff ff ff ff ff ff ff 7f)
    refine step_r (hcodeP 0x2e 10 [0x48#8, 0xba#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0x7f#8] (by decide) (by decide))
      (step_movabs_reg64_imm (cfg := runCfg) (pc := base + 0x2e#64) (imm := 0x7fffffffffffffff#64)
        (bs := [0x48#8, 0xba#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0x7f#8])
        (dst := .rdx) (hNoExt _) (by decide) (by decide) (by decide))
      ?_
    -- 0x38: cmp rax, rdx (48 39 d0)
    refine step_r (hcodeP 0x38 3 [0x48#8, 0x39#8, 0xd0#8] (by decide) (by decide))
      (step_cmp_reg64_reg64 (cfg := runCfg) (pc := base + 0x38#64)
        (bs := [0x48#8, 0x39#8, 0xd0#8]) (r1 := .rax) (r2 := .rdx)
        (hNoExt _) (by decide) (by decide) (by decide))
      ?_
    -- 0x3b: cmovb rdx, rax (48 0f 42 d0)
    refine step_r (hcodeP 0x3b 4 [0x48#8, 0x0f#8, 0x42#8, 0xd0#8] (by decide) (by decide))
      (step_cmovcc_reg64_reg64 (cfg := runCfg) (pc := base + 0x3b#64)
        (bs := [0x48#8, 0x0f#8, 0x42#8, 0xd0#8]) (cc := .b) (dst := .rdx) (src := .rax)
        (hNoExt _) (by decide) (by decide) (by decide))
      ?_
    refine step_rb_let fun rbC hrbC => ?_
    have hRdxC : rbC.readReg64 .rdx = stdinFillBufReqLen cap := by
      rw [hrbC]
      simp only [↓readReg64_setRFlags, ↓readReg64_writeReg64_self,
        ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true,
        ↓rflags_setRFlags, ↓rflags_writeReg64, evalCond_b_computeSub_Q64, stdinFillBufReqLen,
        BitVec.lt_def]
      by_cases hc : cap.toNat < (0x7fffffffffffffff#64 : BitVec 64).toNat
      · simp only [hc, decide_true, ↓reduceIte, ↓readReg64_writeReg64_self]
      · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte, ↓readReg64_setRFlags,
          ↓readReg64_writeReg64_self]
    have hRspC : rbC.readReg64 .rsp = rsp0 - 56#64 := by
      rw [hrbC]; split <;> simp only [↓readReg64_setRFlags, ↓readReg64_writeReg64_of_ne,
        ne_eq, reduceCtorEq, not_false_eq_true, hRspB]
    have hRbxC : rbC.readReg64 .rbx = sretPtr := by
      rw [hrbC]; split <;> simp only [↓readReg64_setRFlags, ↓readReg64_writeReg64_of_ne,
        ne_eq, reduceCtorEq, not_false_eq_true, hRbxB]
    have hR12C : rbC.readReg64 .r12 = initByte.zeroExtend 64 := by
      rw [hrbC]; split <;> simp only [↓readReg64_setRFlags, ↓readReg64_writeReg64_self,
        ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
    have hR14C : rbC.readReg64 .r14 = bufPtr := by
      rw [hrbC]; split <;> simp only [↓readReg64_setRFlags, ↓readReg64_writeReg64_of_ne,
        ne_eq, reduceCtorEq, not_false_eq_true, hR14B]
    have hR15C : rbC.readReg64 .r15 = brPtr := by
      rw [hrbC]; split <;> simp only [↓readReg64_setRFlags, ↓readReg64_writeReg64_of_ne,
        ne_eq, reduceCtorEq, not_false_eq_true, hR15B]
    have hDfC : rbC.rflags.df = false := by
      rw [hrbC]; split <;> simp only [↓rflags_setRFlags, ↓rflags_writeReg64, computeSub_df, hDfB]
    clear hrbC
    -- 0x3f: xor edi, edi (31 ff)
    refine step_xor32_self_r (hcodeP 0x3f 2 [0x31#8, 0xff#8] (by decide) (by decide))
      (r := .rdi) (hNoExt _) (by decide) (by decide) (by decide)
      fun rbX hRdiX hNeX hDfX => ?_
    have hRspX : rbX.readReg64 .rsp = rsp0 - 56#64 := by rw [hNeX .rsp (by decide), hRspC]
    have hRdxX : rbX.readReg64 .rdx = stdinFillBufReqLen cap := by rw [hNeX .rdx (by decide), hRdxC]
    have hRbxX : rbX.readReg64 .rbx = sretPtr := by rw [hNeX .rbx (by decide), hRbxC]
    have hR12X : rbX.readReg64 .r12 = initByte.zeroExtend 64 := by rw [hNeX .r12 (by decide), hR12C]
    have hR14X : rbX.readReg64 .r14 = bufPtr := by rw [hNeX .r14 (by decide), hR14C]
    have hR15X : rbX.readReg64 .r15 = brPtr := by rw [hNeX .r15 (by decide), hR15C]
    have hDfX' : rbX.rflags.df = false := by rw [hDfX, hDfC]
    -- 0x41: mov rsi, r14 (4c 89 f6) -- pre-GOT before reloc at 0x46!
    have hcode41 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x41#64) [0x4c#8, 0x89#8, 0xf6#8] := by
      have hsub := codeAt_atom_subslice hReal (off := 0x41) (len := 3) (by rw [fillBuf_bytes_len]; decide)
      simpa [hPreGot41] using hsub
    refine step_r hcode41
      (step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x41#64)
        (bs := [0x4c#8, 0x89#8, 0xf6#8]) (dst := .rsi) (src := .r14)
        (hNoExt _) (by decide) (by decide) (by decide))
      ?_
    -- 0x44: call got(read) (RELOC @ 0x46)
    have hReadSpec := hRead hge
    have hReadCap : readStackNeed + 8 ≤ capStk - 56 := by
      have := hReadStack hge; omega
    have hAlign56 : X86.rspAligned16 (rsp0 - 56#64) := by
      have h1 := rspAlignedEntry_sub8_aligned16 hAlign0 (by omega)
      have h2 := rspAligned16_sub_aligned16 h1 (k := 48) (by decide) (by
        have h8 : (8#64 : BitVec 64).toNat = 8 := by decide
        have h56 : 56 ≤ rsp0.toNat := by change capStk ≤ rsp0.toNat at hSpLe; omega
        rw [bv64_toNat_sub_of_le (by omega)]; omega)
      have heq : rb0.readReg64 .rsp - 8#64 - 48#64 = rsp0 - 56#64 := bv64_sub8_sub48 rsp0
      rwa [heq] at h2
    have hRspGe8 : 8 ≤ (rsp0 - 56#64).toNat := by
      have h56 : (56#64 : BitVec 64).toNat = 56 := by decide
      have h64 : 64 ≤ rsp0.toNat := by change capStk ≤ rsp0.toNat at hSpLe; omega
      rw [bv64_toNat_sub_of_le (by omega)]; omega
    have hCallRead := step_got_call_atom_w5 (runCfg := runCfg) (atom := stdinLockFillBufAtom)
      (pl := pl) (slice := slice) (ctx := ctx)
      (r := { offset := 0x46, kind := .gotpcrel, target := .sym "read" false, addend := -4 })
      (off := 0x44)
      (fnSpec := cReadFd0ExistsFnSpec bufPtr (stdinFillBufReqLen cap) P Q readStackNeed tls)
      (rb := rbX.writeReg64 .rsi (rbX.readReg64 .r14))
      (cap := capStk - 56)
      hNoExt hReal fillBuf_relocs_sorted fillBuf_relocs_pw fillBuf_relocs_noTls
      fillBuf_relocs_gap2 fillBuf_relocs_clear2 (by decide) (by decide) (by decide) (by decide)
      (hReadDef hge) (by decide) (by rw [fillBuf_bytes_len]; omega) (hReadGot hge)
      rsp_not_in_sysv6Cc_argLocs
      (by simp only [↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hRspX]; exact hAlign56)
      (by simp only [↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hRspX]; exact hRspGe8)
      (by simp only [↓rflags_writeReg64, hDfX'])
      hReadCap hReadSpec
    have hRspCall : (rbX.writeReg64 .rsi (rbX.readReg64 .r14)).readReg64 .rsp = rsp0 - 56#64 := by
      simp only [↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hRspX]
    dsimp only at hCallRead
    rw [hRspCall] at hCallRead
    have hReadPre :
        (X86.codeAt base slice ∗ X86.regsOwn (rbX.writeReg64 .rsi (rbX.readReg64 .r14)) ∗
         X86.ptsToU64 lockPtr qLock brPtr ∗
         X86.ptsToU64 (brPtr + 0x08#64) qBuf bufPtr ∗
         X86.ptsToU64 (brPtr + 0x10#64) qCap cap ∗
         X86.ptsToU64 (brPtr + 0x18#64) .full pos ∗
         X86.ptsToU64 (brPtr + 0x20#64) .full filled ∗
         X86.ptsTo (brPtr + 0x28#64) .full [initByte] ∗
         X86.ptsToUninit sretPtr 16 ∗ X86.retSlot rsp0 retAddr ∗
         X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
         X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r15) ∗
         X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .r14) ∗
         X86.ptsToU64 (rsp0 - 32#64) .full (rb0.readReg64 .r13) ∗
         X86.ptsToU64 (rsp0 - 40#64) .full (rb0.readReg64 .r12) ∗
         X86.ptsToU64 (rsp0 - 48#64) .full (rb0.readReg64 .rbx) ∗
         X86.ptsToUninit (rsp0 - 56#64) 8 ∗
         X86.stackBytes (rsp0 - 56#64) (capStk - 56) ∗
         ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv .erased ∗ P) ⊢
        (X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv .erased ∗
         X86.regsOwn (rbX.writeReg64 .rsi (rbX.readReg64 .r14)) ∗
         X86.stackBytes (rsp0 - 56#64) (capStk - 56) ∗
         (cReadFd0ExistsFnSpec bufPtr (stdinFillBufReqLen cap) P Q readStackNeed tls).spec.pre
           (readCallConvArgs sysv6Cc (rbX.writeReg64 .rsi (rbX.readReg64 .r14)))) ∗
        (X86.codeAt base slice ∗ ctx ∗
         X86.ptsToU64 lockPtr qLock brPtr ∗
         X86.ptsToU64 (brPtr + 0x08#64) qBuf bufPtr ∗
         X86.ptsToU64 (brPtr + 0x10#64) qCap cap ∗
         X86.ptsToU64 (brPtr + 0x18#64) .full pos ∗
         X86.ptsToU64 (brPtr + 0x20#64) .full filled ∗
         X86.ptsTo (brPtr + 0x28#64) .full [initByte] ∗
         X86.ptsToUninit sretPtr 16 ∗ X86.retSlot rsp0 retAddr ∗
         X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
         X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r15) ∗
         X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .r14) ∗
         X86.ptsToU64 (rsp0 - 32#64) .full (rb0.readReg64 .r13) ∗
         X86.ptsToU64 (rsp0 - 40#64) .full (rb0.readReg64 .r12) ∗
         X86.ptsToU64 (rsp0 - 48#64) .full (rb0.readReg64 .rbx) ∗
         X86.ptsToUninit (rsp0 - 56#64) 8) := by
      dsimp only [cReadFd0ExistsFnSpec]
      rw [Helpers.readCallConvArgs_sysv6]; dsimp only
      have harg : (rbX.writeReg64 .rsi (rbX.readReg64 .r14)).readReg64 .rdi = 0#64 ∧
          (rbX.writeReg64 .rsi (rbX.readReg64 .r14)).readReg64 .rsi = bufPtr ∧
          (rbX.writeReg64 .rsi (rbX.readReg64 .r14)).readReg64 .rdx = stdinFillBufReqLen cap := by
        simp only [↓readReg64_writeReg64_self, ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq,
          not_false_eq_true, hRdiX, hR14X, hRdxX, and_self]
      rw [harg.1, harg.2.1, harg.2.2]
      refine X86.Entails.trans (by sep_perm : _ ⊢ ctx ∗ (X86.codeAt base slice ∗ _)) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.Entails.of_eq (X86.pers_dup ctx))) ?_
      refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ (X86.Entails.of_eq (X86.pers_dup (X86.codeAt base slice))))) ?_
      refine X86.Entails.trans ?_ (X86.sepConj_mono_left _
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
          (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
            (X86.pure_sepConj_intro_left ⟨rfl, rfl, rfl⟩ X86.Entails.rfl))))))))
      sep_perm
    refine step_call_bind_frame_w5 (hcall := hCallRead) (X86.Entails.trans (by sep_perm) hReadPre) ?_
    intro rb1
    dsimp only [cReadFd0ExistsFnSpec]
    rw [X86.sepConj_assoc]
    refine X86.Reaches.pure_left fun ⟨hRsp1, hPres1⟩ => ?_
    obtain ⟨hDf1', hRbx1', _, hR12_1', _, hR14_1', hR15_1'⟩ := sysvPreserved_callee_regs hPres1
    have hDf1 : rb1.rflags.df = false := by
      simpa [↓rflags_writeReg64, hDfX'] using hDf1'
    refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (∃ₛ n : BitVec 64, ⌜readCallConvRets sysv6Cc rb1 = [.int .w64 n] ∧ n ≠ 0xffffffffffffffff#64⌝ ∗ Q n) ∗ _) ?_
    rw [X86.sepExists_sepConj_left]
    refine X86.Reaches.exists_left fun n => ?_
    rw [X86.sepConj_assoc]
    refine X86.Reaches.pure_left fun ⟨hRets1, hnNe⟩ => ?_
    rw [Helpers.readCallConvRets_sysv6] at hRets1
    have hRax1 : rb1.readReg64 .rax = n := by
      injection hRets1 with h1; injection h1
    have hRbx1 : rb1.readReg64 .rbx = sretPtr := by
      simpa [↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hRbxX] using hRbx1'
    have hR12_1 : rb1.readReg64 .r12 = initByte.zeroExtend 64 := by
      simpa [↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hR12X] using hR12_1'
    have hR14_1 : rb1.readReg64 .r14 = bufPtr := by
      simpa [↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hR14X] using hR14_1'
    have hR15_1 : rb1.readReg64 .r15 = brPtr := by
      simpa [↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hR15X] using hR15_1'
    have hRsp1' : rb1.readReg64 .rsp = rsp0 - 56#64 := by
      simpa [↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hRspX] using hRsp1
    -- 0x4a: cmp rax, -1 (48 83 f8 ff)
    refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ X86.codeAt base slice ∗ X86.regsOwn rb1 ∗ _) ?_
    have hcode4a : X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 0x4a) [0x48#8, 0x83#8, 0xf8#8, 0xff#8] :=
      codeAt_atom_noReloc_eq hReal fillBuf_noReloc_4a (by rw [fillBuf_bytes_len]; decide) fillBuf_4a_bytes_eq
    refine step_r hcode4a
      (step_cmp_reg64_imm (cfg := runCfg) (pc := base + 0x4a#64) (imm := 0xffffffffffffffff#64)
        (bs := [0x48#8, 0x83#8, 0xf8#8, 0xff#8]) (r := .rax)
        (hNoExt _) (by decide) (by decide) (by decide))
      ?_
    -- 0x4e: jne 0x77 (75 27) -- pre-GOT before reloc at 0x52!
    have hcode4e : X86.codeAt base slice ⊢ X86.codeAt (base + 0x4e#64) [0x75#8, 0x27#8] := by
      have hsub := codeAt_atom_subslice hReal (off := 0x4e) (len := 2) (by rw [fillBuf_bytes_len]; decide)
      simpa [hPreGot4e] using hsub
    have hneCond : X86.evalCond .ne (X86.computeSub .Q64 n 0xffffffffffffffff#64 false rb1.rflags.df).2 = true := by
      rw [evalCond_ne_computeSub_Q64]; simp [hnNe]
    refine step_r_to (base + 0x77#64) hcode4e
      (step_jcc_rel (cfg := runCfg) (pc := base + 0x4e#64) (disp := 0x27#64)
        (bs := [0x75#8, 0x27#8]) (cc := .ne) (hNoExt _) (by decide) (by decide) (by decide))
      (by simp only [List.length_cons, List.length_nil, ↓rflags_setRFlags, hRax1, hneCond, ↓reduceIte]
          exact bv64_add3_eq base 0x4e#64 2#64 0x27#64 0x77#64 rfl)
      ?_
    have h77 : X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 0x77) fillBufPostReadBytes :=
      codeAt_atom_noReloc_eq hReal (by decide) (by rw [fillBuf_bytes_len]; omega) fillBuf_postread_bytes_eq
    have hcode77 (off len : Nat) (sub : List (BitVec 8))
        (hge77 : 0x77 ≤ off) (hoff77 : (off - 0x77) + len ≤ fillBufPostReadBytes.length)
        (heq77 : (fillBufPostReadBytes.drop (off - 0x77)).take len = sub) :
        X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 off) sub :=
      codeAt_chunk_sub h77 hge77 hoff77 heq77
    have hr12b : ∀ rf : X86.RFlags, (rb1.setRFlags rf).readReg8 .r12b = initByte := by
      intro rf
      simp only [X86Regs.readReg8, X86Regs.setRFlags, Reg8.isHigh, Reg8.toReg64, Bool.false_eq_true, ↓reduceIte]
      have h12 : rb1.regs.get .r12 = initByte.zeroExtend 64 := hR12_1
      rw [h12]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.extractLsb', BitVec.zeroExtend, BitVec.toNat_ofNat, BitVec.toNat_setWidth, Nat.shiftRight_zero]
      have hlt256 : initByte.toNat < 256 := initByte.isLt
      omega
    -- 0x77: mov QWORD PTR [r15+0x18], 0 (49 c7 47 18 00 00 00 00)
    refine step_store64_imm_ptsTo_val
      (hcode77 0x77 8 [0x49#8, 0xc7#8, 0x47#8, 0x18#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8] (by decide) (by decide) (by decide))
      (baseReg := .r15) (disp := 0x18#64) (imm := 0#64) (addr := brPtr + 0x18#64) (oldV := pos)
      (hNoExt _) (by decide) (by decide) (by decide)
      (by simp only [↓readReg64_setRFlags, hR15_1]) (by sep_perm) ?_
    -- 0x7f: mov [r15+0x20], rax (49 89 47 20)
    refine step_store64_ptsTo_val
      (hcode77 0x7f 4 [0x49#8, 0x89#8, 0x47#8, 0x20#8] (by decide) (by decide) (by decide))
      (baseReg := .r15) (src := .rax) (disp := 0x20#64) (addr := brPtr + 0x20#64) (val := n) (vOld := filled)
      (hNoExt _) (by decide) (by decide) (by decide)
      (by simp only [↓readReg64_setRFlags, hR15_1])
      (by simp only [↓readReg64_setRFlags, hRax1]) (by sep_perm) ?_
    -- 0x83: mov BYTE PTR [r15+0x28], r12b (45 88 67 28)
    refine step_store8_ptsTo_val
      (hcode77 0x83 4 [0x45#8, 0x88#8, 0x67#8, 0x28#8] (by decide) (by decide) (by decide))
      (baseReg := .r15) (src := .r12b) (disp := 0x28#64) (addr := brPtr + 0x28#64) (val := initByte) (oldB := initByte)
      (hNoExt _) (by decide) (by decide) (by decide)
      (by simp only [↓readReg64_setRFlags, hR15_1]) (hr12b _) (by sep_perm) ?_
    -- 0x87: xor ecx, ecx (31 c9)
    refine step_xor32_self_r
      (hcode77 0x87 2 [0x31#8, 0xc9#8] (by decide) (by decide) (by decide))
      (r := .rcx) (hNoExt _) (by decide) (by decide) (by decide)
      fun rbZ hRcxZ hNeZ hDfZ => ?_
    refine X86.Reaches.mono_pre (by sep_perm)
      (fillBuf_epilogue_89 (rb0 := rb0) (rb := rbZ) (retAddr := retAddr) (sretPtr := sretPtr)
        (sliceBase := bufPtr) (sliceLen := n) (cap := capStk)
        hNoExt hReal hCap56 hCap264
        (by rw [hNeZ .rsp (by decide)]; simp only [↓readReg64_setRFlags, hRsp1']; rfl)
        (by rw [hDfZ]; simp only [↓rflags_setRFlags, computeSub_df, hDf1]) hDf0
        (by rw [hNeZ .rbx (by decide)]; simp only [↓readReg64_setRFlags, hRbx1])
        (by rw [hNeZ .r14 (by decide), hRcxZ]; simp only [↓readReg64_setRFlags, hR14_1, BitVec.add_zero])
        (by rw [hNeZ .rax (by decide), hRcxZ]; simp only [↓readReg64_setRFlags, hRax1, BitVec.sub_zero]) ?_)
    intro rbOut hpres hrax
    refine finish_fnSpec_post (rb := rb0) (rb' := rbOut) (retAddr := retAddr) (cap := capStk)
      (Drop := X86.codeAt base slice ∗ X86.codeAt base slice ∗ X86.codeAt base slice ∗
        ctx ∗ ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv .erased) hpres ?_
    simp only [Helpers.readCallConvRets_sysv6, hrax, hlt, ↓reduceIte]
    refine X86.Entails.trans ?_ (X86.sepConj_mono_left _
      (X86.pure_sepConj_intro_left trivial
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
          (X86.sepConj_mono_right _ (X86.sepExists_intro _ n))))))
    refine X86.Entails.trans ?_ (X86.sepConj_mono_left _
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _
          (X86.pure_sepConj_intro_left ⟨trivial, hnNe⟩ X86.Entails.rfl)))))
    sep_perm

end -- public section

/-! ## 4. `<&std::io::stdio::Stdout as std::io::Write>::write_all` -/

private theorem writeAllRef_sort_eq :
    sortRelocsByOffset stdoutRefWriteAllAtom.relocs = stdoutRefWriteAllAtom.relocs := by decide

private theorem writeAllRef_tail_pw :
    (stdoutRefWriteAllAtom.relocs.drop 2).Pairwise (fun x y => x.offset < y.offset) := by decide

private theorem writeAllRef_tail_noTls :
    ∀ r' ∈ stdoutRefWriteAllAtom.relocs.drop 2, r'.kind ≠ .tlsgd ∧ r'.kind ≠ .tlsld := by decide

private theorem writeAllRef_tail_gap3 :
    ∀ r' ∈ stdoutRefWriteAllAtom.relocs.drop 2, r'.kind.isGotPcRel = true → 3 ≤ r'.offset := by decide

private theorem writeAllRef_tail_gap2 :
    ∀ r' ∈ stdoutRefWriteAllAtom.relocs.drop 2, r'.kind.isGotPcRel = true → 2 ≤ r'.offset := by decide

private theorem writeAllRef_tail_clear3 :
    ∀ r1 ∈ stdoutRefWriteAllAtom.relocs.drop 2, ∀ r2 ∈ stdoutRefWriteAllAtom.relocs.drop 2,
      r1.offset < r2.offset → r2.kind.isGotPcRel = true →
      r1.offset + relocWidth r1.kind ≤ r2.offset - 3 := by decide

private theorem writeAllRef_tail_clear2 :
    ∀ r1 ∈ stdoutRefWriteAllAtom.relocs.drop 2, ∀ r2 ∈ stdoutRefWriteAllAtom.relocs.drop 2,
      r1.offset < r2.offset → r2.kind.isGotPcRel = true →
      r1.offset + relocWidth r1.kind ≤ r2.offset - 2 := by decide

private theorem writeAllRef_tail_pos3 :
    ∀ r' ∈ stdoutRefWriteAllAtom.relocs.drop 2, r'.kind.isGotPcRel = true → 0x2b ≤ r'.offset - 3 := by
  decide

private theorem writeAllRef_tail_pos2 :
    ∀ r' ∈ stdoutRefWriteAllAtom.relocs.drop 2, r'.kind.isGotPcRel = true → 0x2b ≤ r'.offset - 2 := by
  decide

private theorem writeAllRef_bytes_len :
    stdoutRefWriteAllAtom.bytes.length = 306 := by decide +kernel

private abbrev writeAllRefLockBytes : List (BitVec 8) :=
  [ 0xb9#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8,
    0x31#8, 0xc0#8,
    0xf0#8, 0x0f#8, 0xb1#8, 0x4b#8, 0x08#8,
    0x75#8, 0x5f#8,
    0x4c#8, 0x89#8, 0x23#8,
    0xc7#8, 0x43#8, 0x0c#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8,
    0x48#8, 0x89#8, 0x5d#8, 0xd8#8,
    0x48#8, 0x8d#8, 0x7d#8, 0xd8#8,
    0x4c#8, 0x89#8, 0xfe#8 ]

private theorem writeAllRef_lock_bytes_eq :
    (stdoutRefWriteAllAtom.bytes.drop 0x80).take 35 = writeAllRefLockBytes := by decide +kernel

private abbrev writeAllRefUnlockBytes : List (BitVec 8) :=
  [ 0xff#8, 0x4b#8, 0x0c#8,
    0x75#8, 0x11#8,
    0x48#8, 0xc7#8, 0x03#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8,
    0x31#8, 0xc9#8,
    0x87#8, 0x4b#8, 0x08#8,
    0x83#8, 0xf9#8, 0x02#8,
    0x74#8, 0x37#8,
    0x48#8, 0x83#8, 0xc4#8, 0x10#8,
    0x5b#8,
    0x41#8, 0x5c#8,
    0x41#8, 0x5e#8,
    0x41#8, 0x5f#8,
    0x5d#8,
    0xc3#8 ]

private abbrev writeAllRefPrologueBytes : List (BitVec 8) :=
  [ 0x55#8,
    0x48#8, 0x89#8, 0xe5#8,
    0x41#8, 0x57#8,
    0x41#8, 0x56#8,
    0x41#8, 0x54#8,
    0x53#8,
    0x48#8, 0x83#8, 0xec#8, 0x10#8,
    0x49#8, 0x89#8, 0xd6#8,
    0x49#8, 0x89#8, 0xf7#8,
    0x48#8, 0x8b#8, 0x07#8,
    0x48#8, 0x8b#8, 0x18#8 ]

private theorem writeAllRef_prologue_bytes_eq :
    (stdoutRefWriteAllAtom.bytes.drop 0).take 27 = writeAllRefPrologueBytes := by decide +kernel

private theorem writeAllRef_noReloc_prologue :
    sliceHasNoReloc stdoutRefWriteAllAtom.relocs 0 27 = true := by decide

private abbrev writeAllRefCheckBytes : List (BitVec 8) :=
  [ 0x4c#8, 0x8b#8, 0x20#8,
    0x4d#8, 0x85#8, 0xe4#8,
    0x74#8, 0x1b#8,
    0x48#8, 0x8b#8, 0x03#8,
    0x49#8, 0x39#8, 0xc4#8,
    0x75#8, 0x45#8 ]

private theorem writeAllRef_check_bytes_eq :
    (stdoutRefWriteAllAtom.bytes.drop 0x2b).take 16 = writeAllRefCheckBytes := by decide +kernel

private theorem writeAllRef_noReloc_check :
    sliceHasNoReloc stdoutRefWriteAllAtom.relocs 0x2b 16 = true := by decide

private theorem writeAllRef_noReloc_lock :
    sliceHasNoReloc stdoutRefWriteAllAtom.relocs 0x80 35 = true := by decide

private theorem writeAllRef_noReloc_unlock :
    sliceHasNoReloc stdoutRefWriteAllAtom.relocs 0xac 35 = true := by decide

private theorem writeAllRef_r_mem_tail :
    ({ offset := 0xa8, kind := .gotpcrel, target := .sym stdoutLockWriteAllSym false, addend := -4 } : RelocSite) ∈
      stdoutRefWriteAllAtom.relocs.drop 2 := by decide

private theorem writeAllRef_unlock_bytes_eq :
    (stdoutRefWriteAllAtom.bytes.drop 0xac).take 35 = writeAllRefUnlockBytes := by decide +kernel

private theorem writeAllRef_op_a6 :
    (stdoutRefWriteAllAtom.bytes.drop 0xa6).take 2 = [0xff#8, 0x15#8] := by decide +kernel

private theorem writeAllRef_a3_eq :
    (stdoutRefWriteAllAtom.bytes.drop 0xa3).take 3 = [0x4c#8, 0x89#8, 0xf2#8] := by decide +kernel

private theorem writeAllRef_noReloc_a3 :
    sliceHasNoReloc stdoutRefWriteAllAtom.relocs 0xa3 2 = true := by decide +kernel

private abbrev pop5RetBytes : List (BitVec 8) :=
  [0x5b#8, 0x41#8, 0x5c#8, 0x41#8, 0x5e#8, 0x41#8, 0x5f#8, 0x5d#8, 0xc3#8]

private theorem step_pop5_ret_56 {runCfg : RunCfg} {base : BitVec 64} {off : Nat}
    {slice : List (BitVec 8)} {rb0 rb : X86Regs} {retAddr raxVal holderVal : BitVec 64} {cap : Nat}
    {F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hNoExt : ∀ p, runCfg.prog.externAt? p = none)
    (hchunk : X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 off) pop5RetBytes)
    (hCap56 : 56 ≤ cap) (hCap264 : cap ≤ 2 ^ 64)
    (hRsp : rb.readReg64 .rsp = rb0.readReg64 .rsp - 40#64)
    (hRax : rb.readReg64 .rax = raxVal)
    (hR13 : rb.readReg64 .r13 = rb0.readReg64 .r13)
    (hDf : rb.rflags.df = false) (hDf0 : rb0.rflags.df = false)
    (hPost : ∀ rbOut : X86Regs,
      SysvPreserved sysv6Cc rb0 rbOut →
      rbOut.readReg64 .rax = raxVal →
      (X86.codeAt base slice ∗ X86.regsOwn rbOut ∗ X86.retSlot (rb0.readReg64 .rsp) retAddr ∗
       X86.stackBytes (rb0.readReg64 .rsp) cap ∗ F) ⊢ post retAddr) :
    let rsp0 := rb0.readReg64 .rsp
    X86.Reaches runCfg (base + BitVec.ofNat 64 off)
      (X86.codeAt base slice ∗ X86.regsOwn rb ∗
       (X86.retSlot rsp0 retAddr ∗
        X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
        X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r15) ∗
        X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .r14) ∗
        X86.ptsToU64 (rsp0 - 32#64) .full (rb0.readReg64 .r12) ∗
        X86.ptsToU64 (rsp0 - 40#64) .full (rb0.readReg64 .rbx) ∗
        X86.ptsToU64 (rsp0 - 48#64) .full holderVal ∗
        X86.ptsToUninit (rsp0 - 56#64) 8 ∗
        X86.stackBytes (rsp0 - 56#64) (cap - 56) ∗ F)) post := by
  intro rsp0
  have hcode (d len : Nat) (sub : List (BitVec 8))
      (hoff : d + len ≤ pop5RetBytes.length)
      (heq : (pop5RetBytes.drop d).take len = sub) :
      X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 (off + d)) sub :=
    codeAt_chunk_sub hchunk (by omega) (by simpa [Nat.add_sub_cancel_left] using hoff)
      (by simpa [Nat.add_sub_cancel_left] using heq)
  -- +0: pop rbx (5b)
  refine step_pop_val (off := off) (by simpa using hcode 0 1 [0x5b#8] (by decide) (by decide))
    (hNoExt _) (by decide) (by decide) (by decide) (dst := .rbx) (q := .full) (v := rb0.readReg64 .rbx)
    hRsp (bv64_sub_add rsp0 40#64 8#64 32#64 rfl) (by sep_perm) ?_
  -- +1: pop r12 (41 5c)
  refine step_pop_val (off := off + 1) (hcode 1 2 [0x41#8, 0x5c#8] (by decide) (by decide))
    (hNoExt _) (by decide) (by decide) (by decide) (dst := .r12) (q := .full) (v := rb0.readReg64 .r12)
    (by simp only [↓readReg64_writeReg64_self, ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true])
    (bv64_sub_add rsp0 32#64 8#64 24#64 rfl) (by sep_perm) ?_
  -- +3: pop r14 (41 5e)
  refine step_pop_val (off := off + 3) (hcode 3 2 [0x41#8, 0x5e#8] (by decide) (by decide))
    (hNoExt _) (by decide) (by decide) (by decide) (dst := .r14) (q := .full) (v := rb0.readReg64 .r14)
    (by simp only [↓readReg64_writeReg64_self, ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true])
    (bv64_sub_add rsp0 24#64 8#64 16#64 rfl) (by sep_perm) ?_
  -- +5: pop r15 (41 5f)
  refine step_pop_val (off := off + 5) (hcode 5 2 [0x41#8, 0x5f#8] (by decide) (by decide))
    (hNoExt _) (by decide) (by decide) (by decide) (dst := .r15) (q := .full) (v := rb0.readReg64 .r15)
    (by simp only [↓readReg64_writeReg64_self, ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true])
    (bv64_sub_add rsp0 16#64 8#64 8#64 rfl) (by sep_perm) ?_
  -- +7: pop rbp (5d)
  refine step_pop_val (off := off + 7) (hcode 7 1 [0x5d#8] (by decide) (by decide))
    (hNoExt _) (by decide) (by decide) (by decide) (dst := .rbp) (q := .full) (v := rb0.readReg64 .rbp)
    (by simp only [↓readReg64_writeReg64_self, ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true])
    (bv64_sub_add_cancel rsp0 8#64) (by sep_perm) ?_
  -- +8: ret (c3)
  refine step_ret_val (off := off + 8) (hcode 8 1 [0xc3#8] (by decide) (by decide))
    (rsp0 := rsp0) (retAddr := retAddr) (hNoExt _)
    (by simp only [↓readReg64_writeReg64_self, ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true])
    (by sep_perm) ?_
  refine step_rb_let fun rbOut hrbOut => ?_
  have hPresOut : SysvPreserved sysv6Cc rb0 rbOut := by
    rw [hrbOut]
    refine sysvPreserved_of_same_calleeSaved ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp only [↓readReg64_writeReg64_self, rsp0]
    · simp only [↓rflags_writeReg64, hDf, hDf0]
    · simp only [↓readReg64_writeReg64_self, ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
    · simp only [↓readReg64_writeReg64_self, ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
    · simp only [↓readReg64_writeReg64_self, ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
    · simp only [↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hR13]
    · simp only [↓readReg64_writeReg64_self, ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
    · simp only [↓readReg64_writeReg64_self, ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
  have hRaxOut : rbOut.readReg64 .rax = raxVal := by
    rw [hrbOut]; simp only [↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hRax]
  clear hrbOut
  have hrejoin :
      (X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
       X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r15) ∗
       X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .r14) ∗
       X86.ptsToU64 (rsp0 - 32#64) .full (rb0.readReg64 .r12) ∗
       X86.ptsToU64 (rsp0 - 40#64) .full (rb0.readReg64 .rbx) ∗
       X86.ptsToU64 (rsp0 - 48#64) .full holderVal ∗
       X86.ptsToUninit (rsp0 - 56#64) 8 ∗
       X86.stackBytes (rsp0 - 56#64) (cap - 56)) ⊢ |==> X86.stackBytes rsp0 cap := by
    have h6 : (X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
        X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r15) ∗
        X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .r14) ∗
        X86.ptsToU64 (rsp0 - 32#64) .full (rb0.readReg64 .r12) ∗
        X86.ptsToU64 (rsp0 - 40#64) .full (rb0.readReg64 .rbx) ∗
        X86.ptsToU64 (rsp0 - 48#64) .full holderVal) ⊢
        |==> (X86.ptsToUninit (rsp0 - 8#64) 8 ∗ X86.ptsToUninit (rsp0 - 16#64) 8 ∗
              X86.ptsToUninit (rsp0 - 24#64) 8 ∗ X86.ptsToUninit (rsp0 - 32#64) 8 ∗
              X86.ptsToUninit (rsp0 - 40#64) 8 ∗ X86.ptsToUninit (rsp0 - 48#64) 8) := by
      refine bupd_sepConj_lsd (ptsToU64_to_uninit _ _) ?_
      refine bupd_sepConj_lsd (ptsToU64_to_uninit _ _) ?_
      refine bupd_sepConj_lsd (ptsToU64_to_uninit _ _) ?_
      refine bupd_sepConj_lsd (ptsToU64_to_uninit _ _) ?_
      refine bupd_sepConj_lsd (ptsToU64_to_uninit _ _) (ptsToU64_to_uninit _ _)
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
           X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r15) ∗
           X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .r14) ∗
           X86.ptsToU64 (rsp0 - 32#64) .full (rb0.readReg64 .r12) ∗
           X86.ptsToU64 (rsp0 - 40#64) .full (rb0.readReg64 .rbx) ∗
           X86.ptsToU64 (rsp0 - 48#64) .full holderVal) ∗
          (X86.ptsToUninit (rsp0 - 56#64) 8 ∗ X86.stackBytes (rsp0 - 56#64) (cap - 56))) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ h6) ?_
    refine X86.Entails.trans (X86.bupd_frame_r _ _) ?_
    refine X86.bupd_mono ?_
    exact X86.Entails.trans (by sep_perm) (frame_join_56 rsp0 hCap56 hCap264)
  refine step_bupd_sub (by sep_perm) hrejoin ?_
  refine reaches_done ?_
  exact X86.Entails.trans (by sep_perm) (hPost rbOut hPresOut hRaxOut)

private theorem bv64_sub56_add16 (x : BitVec 64) : x - 56#64 + 0x10#64 = x - 40#64 := by bv_omega
private theorem bv64_sub40_sub16 (x : BitVec 64) : x - 40#64 - 0x10#64 = x - 56#64 := by bv_omega

private theorem writeAllRef_unlock_ac {runCfg : RunCfg} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {rb0 rb1 : X86Regs}
    {retAddr stdoutGlobal tid : BitVec 64} {capStk : Nat}
    {F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hReal : codeAtomRealizesSlice stdoutRefWriteAllAtom pl slice = true)
    (hCap56 : 56 ≤ capStk) (hCap264 : capStk ≤ 2 ^ 64)
    (hDf0 : rb0.rflags.df = false) (hDf1 : rb1.rflags.df = false)
    (hRsp1 : rb1.readReg64 .rsp = rb0.readReg64 .rsp - 56#64)
    (hRax1 : rb1.readReg64 .rax = 0#64)
    (hRbx1 : rb1.readReg64 .rbx = stdoutGlobal)
    (hR13_1 : rb1.readReg64 .r13 = rb0.readReg64 .r13)
    (hPost : ∀ rbOut : X86Regs,
      SysvPreserved sysv6Cc rb0 rbOut →
      rbOut.readReg64 .rax = 0#64 →
      (X86.codeAt (pl.atomAddr stdoutRefWriteAllAtom.id) slice ∗ X86.regsOwn rbOut ∗
       X86.retSlot (rb0.readReg64 .rsp) retAddr ∗
       X86.stackBytes (rb0.readReg64 .rsp) capStk ∗
       X86.ptsToU64 stdoutGlobal .full 0#64 ∗
       X86.ptsToU32 (stdoutGlobal + 8#64) .full 0#32 ∗
       X86.ptsToU32 (stdoutGlobal + 0xc#64) .full 0#32 ∗ F) ⊢ post retAddr) :
    let base := pl.atomAddr stdoutRefWriteAllAtom.id
    let rsp0 := rb0.readReg64 .rsp
    X86.Reaches runCfg (base + BitVec.ofNat 64 0xac)
      (X86.codeAt base slice ∗ X86.regsOwn rb1 ∗
       (X86.ptsToU64 stdoutGlobal .full tid ∗
        X86.ptsToU32 (stdoutGlobal + 8#64) .full 1#32 ∗
        X86.ptsToU32 (stdoutGlobal + 0xc#64) .full 1#32 ∗
        X86.ptsToU64 (rsp0 - 48#64) .full stdoutGlobal ∗
        X86.retSlot rsp0 retAddr ∗
        X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
        X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r15) ∗
        X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .r14) ∗
        X86.ptsToU64 (rsp0 - 32#64) .full (rb0.readReg64 .r12) ∗
        X86.ptsToU64 (rsp0 - 40#64) .full (rb0.readReg64 .rbx) ∗
        X86.ptsToUninit (rsp0 - 56#64) 8 ∗
        X86.stackBytes (rsp0 - 56#64) (capStk - 56) ∗ F))
      post := by
  intro base rsp0
  have hUnlockChunk : X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 0xac) writeAllRefUnlockBytes :=
    codeAt_atom_noReloc_eq hReal writeAllRef_noReloc_unlock
      (by rw [writeAllRef_bytes_len]; decide) writeAllRef_unlock_bytes_eq
  have hcodeU (off len : Nat) (sub : List (BitVec 8))
      (hgeU : 0xac ≤ off) (hoffU : (off - 0xac) + len ≤ writeAllRefUnlockBytes.length)
      (heqU : (writeAllRefUnlockBytes.drop (off - 0xac)).take len = sub) :
      X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 off) sub :=
    codeAt_chunk_sub hUnlockChunk hgeU hoffU heqU
  -- 0xac: dec DWORD PTR [rbx+0xc] (ff 4b 0c)
  refine step_dec_mem32_one_val (hcodeU 0xac 3 [0xff#8, 0x4b#8, 0x0c#8] (by decide) (by decide) (by decide))
    (baseReg := .rbx) (disp := 0xc#64) (addr := stdoutGlobal + 0xc#64)
    (hNoExt _) (by decide) (by decide) (by decide)
    (by rw [hRbx1]) (by sep_perm) ?_
  -- 0xaf: jne 0xc2 (75 11) -- not taken since ZF = true (1 - 1 = 0)
  refine step_r_to (base + 0xb1#64) (hcodeU 0xaf 2 [0x75#8, 0x11#8] (by decide) (by decide) (by decide))
    (step_jcc_rel (cfg := runCfg) (pc := base + 0xaf#64) (disp := 0x11#64)
      (bs := [0x75#8, 0x11#8]) (cc := .ne) (hNoExt _) (by decide) (by decide) (by decide))
    (by
      simp only [List.length_cons, List.length_nil, ↓rflags_setRFlags, evalCond_ne_dec32_1,
        Bool.false_eq_true, ↓reduceIte]
      exact bv64_add2_eq base 0xaf#64 2#64 0xb1#64 (by decide)) ?_
  -- 0xb1: mov QWORD PTR [rbx], 0 (48 c7 03 00 00 00 00)
  refine step_store64_imm_ptsTo_val
    (hcodeU 0xb1 7 [0x48#8, 0xc7#8, 0x03#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8] (by decide) (by decide) (by decide))
    (baseReg := .rbx) (disp := 0#64) (imm := 0#64) (addr := stdoutGlobal) (oldV := tid)
    (hNoExt _) (by decide) (by decide) (by decide)
    (by simp only [↓readReg64_setRFlags, hRbx1, BitVec.add_zero]) (by sep_perm) ?_
  -- 0xb8: xor ecx, ecx (31 c9)
  refine step_xor32_self_r (hcodeU 0xb8 2 [0x31#8, 0xc9#8] (by decide) (by decide) (by decide))
    (r := .rcx) (hNoExt _) (by decide) (by decide) (by decide)
    fun rbU hRcxU hNeU hDfU => ?_
  have hRbxU : rbU.readReg64 .rbx = stdoutGlobal := by
    rw [hNeU .rbx (by decide)]; simp only [↓readReg64_setRFlags, hRbx1]
  have hRspU : rbU.readReg64 .rsp = rsp0 - 56#64 := by
    rw [hNeU .rsp (by decide), readReg64_setRFlags]; exact hRsp1
  have hRaxU : rbU.readReg64 .rax = 0#64 := by
    rw [hNeU .rax (by decide)]; simp only [↓readReg64_setRFlags, hRax1]
  have hR13U : rbU.readReg64 .r13 = rb0.readReg64 .r13 := by
    rw [hNeU .r13 (by decide)]; simp only [↓readReg64_setRFlags, hR13_1]
  have hDfU' : rbU.rflags.df = false := by
    rw [hDfU]; simp only [↓rflags_setRFlags, computeSub_df, hDf1]
  -- 0xba: xchg DWORD PTR [rbx+0x8], ecx (87 4b 08)
  refine step_xchg_mem32_reg32_val (hcodeU 0xba 3 [0x87#8, 0x4b#8, 0x08#8] (by decide) (by decide) (by decide))
    (baseReg := .rbx) (r := .rcx) (disp := 8#64) (addr := stdoutGlobal + 8#64)
    (oldVal := 1#32) (newVal := 0#32)
    (hNoExt _) (by decide) (by decide) (by decide)
    (by rw [hRbxU]) (by rw [hRcxU]; decide) (by sep_perm) ?_
  -- 0xbd: cmp ecx, 2 (83 f9 02)
  refine step_r (hcodeU 0xbd 3 [0x83#8, 0xf9#8, 0x02#8] (by decide) (by decide) (by decide))
    (step_cmp_reg32_imm (cfg := runCfg) (pc := base + 0xbd#64) (imm := 2#64)
      (bs := [0x83#8, 0xf9#8, 0x02#8]) (r := .rcx) (hNoExt _) (by decide) (by decide) (by decide))
    ?_
  -- 0xc0: je 0xf9 (74 37) -- not taken since 1 ≠ 2
  refine step_r_to (base + 0xc2#64) (hcodeU 0xc0 2 [0x74#8, 0x37#8] (by decide) (by decide) (by decide))
    (step_jcc_rel (cfg := runCfg) (pc := base + 0xc0#64) (disp := 0x37#64)
      (bs := [0x74#8, 0x37#8]) (cc := .e) (hNoExt _) (by decide) (by decide) (by decide))
    (by
      simp only [List.length_cons, List.length_nil, ↓readReg64_writeReg64_self,
        ↓rflags_setRFlags, ↓rflags_writeReg64, evalCond_e_cmp32_1_2, Bool.false_eq_true, ↓reduceIte]
      exact bv64_add2_eq base 0xc0#64 2#64 0xc2#64 (by decide)) ?_
  -- 0xc2: add rsp, 0x10 (48 83 c4 10)
  refine step_r (hcodeU 0xc2 4 [0x48#8, 0x83#8, 0xc4#8, 0x10#8] (by decide) (by decide) (by decide))
    (step_add_reg64_imm (cfg := runCfg) (pc := base + 0xc2#64) (imm := 0x10#64)
      (bs := [0x48#8, 0x83#8, 0xc4#8, 0x10#8]) (r := .rsp)
      (hNoExt _) (by decide) (by decide) (by decide))
    ?_
  refine step_rb_let fun rbD hrbD => ?_
  have hRspD : rbD.readReg64 .rsp = rsp0 - 40#64 := by
    rw [hrbD]; simp only [↓readReg64_setRFlags, ↓readReg64_writeReg64_self,
      ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hRspU]
    exact bv64_sub56_add16 rsp0
  have hRaxD : rbD.readReg64 .rax = 0#64 := by
    rw [hrbD]; simp only [↓readReg64_setRFlags, ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hRaxU]
  have hR13D : rbD.readReg64 .r13 = rb0.readReg64 .r13 := by
    rw [hrbD]; simp only [↓readReg64_setRFlags, ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hR13U]
  have hDfD : rbD.rflags.df = false := by
    rw [hrbD]; simp only [↓rflags_setRFlags, ↓rflags_writeReg64, computeAdd_df, computeSub_df, hDfU']
  clear hrbD
  have hc6 : X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 0xc6) pop5RetBytes :=
    hcodeU 0xc6 9 pop5RetBytes (by decide) (by decide) (by decide)
  refine X86.Reaches.mono_pre (by sep_perm)
    (step_pop5_ret_56 (base := base) (off := 0xc6) (rb0 := rb0) (rb := rbD)
      (retAddr := retAddr) (raxVal := 0#64) (holderVal := stdoutGlobal) (cap := capStk)
      (F := X86.ptsToU64 stdoutGlobal .full 0#64 ∗
            X86.ptsToU32 (stdoutGlobal + 8#64) .full 0#32 ∗
            X86.ptsToU32 (stdoutGlobal + 0xc#64) .full 0#32 ∗ F)
      hNoExt hc6 hCap56 hCap264 hRspD hRaxD hR13D hDfD hDf0 ?_)
  intro rbOut hpres hrax
  exact X86.Entails.trans (by sep_perm) (hPost rbOut hpres hrax)

public section

/-- Placement-generic proof of `<&std::io::stdio::Stdout as std::io::Write>::write_all` on the
    uncontended fast path (`tid ≠ 0`, `ReentrantLock` unlocked, `StdoutLock::write_all` returns `Ok`). -/
public theorem stdoutRefWriteAll_fast_fnSpecAt {runCfg : RunCfg}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (stdoutRefPtr stdoutHandlePtr stdoutGlobal dataPtr dataLen tp tid : BitVec 64)
    (qRef qHandle qSelf qTid : Dfrac) (P Q : X86.SepProp)
    (lockWriteStackNeed stackNeed : Nat)
    (hTidNe : tid ≠ 0#64)
    (hLockWriteStack : lockWriteStackNeed + 64 ≤ stackNeed)
    (hCode : ctx ⊢ CodeAtomLoaded stdoutRefWriteAllAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hDefId : pl.isUndefWeakTarget (.sym threadCurrentIdSym false) = false)
    (hWriteDef : pl.isUndefWeakTarget (.sym stdoutLockWriteAllSym false) = false)
    (hWriteGot : ctx ⊢ GotSlotFrozen pl (.sym stdoutLockWriteAllSym false))
    (hLockWrite : ∀ holderPtr : BitVec 64,
      FnSpecAt runCfg (pl.symAddr stdoutLockWriteAllSym) ctx
        (writeAllOkFnSpec holderPtr dataPtr dataLen
          (X86.ptsToU64 holderPtr .full stdoutGlobal ∗ P)
          (X86.ptsToU64 holderPtr .full stdoutGlobal ∗ Q)
          lockWriteStackNeed (some tp))) :
    FnSpecAt runCfg (pl.atomAddr stdoutRefWriteAllAtom.id) ctx
      (writeAllOkFnSpec stdoutRefPtr dataPtr dataLen
        (X86.ptsToU64 stdoutRefPtr qRef stdoutHandlePtr ∗
         X86.ptsToU64 stdoutHandlePtr qHandle stdoutGlobal ∗
         X86.ptsToU64 tp qSelf tp ∗
         X86.ptsToU64 (tp + pl.symAddr threadCurrentIdSym) qTid tid ∗
         X86.ptsToU64 stdoutGlobal .full 0#64 ∗
         X86.ptsToU32 (stdoutGlobal + 8#64) .full 0#32 ∗
         X86.ptsToU32 (stdoutGlobal + 0xc#64) .full 0#32 ∗ P)
        (X86.ptsToU64 stdoutRefPtr qRef stdoutHandlePtr ∗
         X86.ptsToU64 stdoutHandlePtr qHandle stdoutGlobal ∗
         X86.ptsToU64 tp qSelf tp ∗
         X86.ptsToU64 (tp + pl.symAddr threadCurrentIdSym) qTid tid ∗
         X86.ptsToU64 stdoutGlobal .full 0#64 ∗
         X86.ptsToU32 (stdoutGlobal + 8#64) .full 0#32 ∗
         X86.ptsToU32 (stdoutGlobal + 0xc#64) .full 0#32 ∗ Q)
        stackNeed (some tp)) := by
  let base := pl.atomAddr stdoutRefWriteAllAtom.id
  intro rb0 retAddr capStk hAlign0 hDf0 hCap
  dsimp only [writeAllOkFnSpec, tlsRes] at hCap ⊢
  rw [Helpers.readCallConvArgs_sysv6]; dsimp only
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (ctx ∗ ⌜rb0.readReg64 .rdi = stdoutRefPtr ∧ rb0.readReg64 .rsi = dataPtr ∧
                rb0.readReg64 .rdx = dataLen⌝ ∗ _)) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ (X86.Entails.of_eq (X86.pers_dup ctx))) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ hCode)) ?_
  refine X86.Reaches.mono_pre (by sep_perm) ?_
  refine reaches_of_codeAtomLoaded fun slice hReal => ?_
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ ⌜rb0.readReg64 .rdi = stdoutRefPtr ∧ rb0.readReg64 .rsi = dataPtr ∧
         rb0.readReg64 .rdx = dataLen⌝ ∗ _) ?_
  refine X86.Reaches.pure_left fun ⟨hRdi0, hRsi0, hRdx0⟩ => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ X86.stackBytes (rb0.readReg64 .rsp) capStk ∗ _) ?_
  refine reaches_stackBytes_bounds fun hSpLe hCap264 => ?_
  let rsp0 := rb0.readReg64 .rsp
  have hCap56 : 56 ≤ capStk := by omega
  -- Extract head TLSGD and tail realization
  obtain ⟨htlsSext, htlsWin, hTail⟩ :=
    head_tlsgd_extract (r1 := { offset := 0x1f, kind := .tlsgd, target := .sym threadCurrentIdSym false, addend := -4 })
      (r2 := { offset := 0x27, kind := .plt32, target := .sym "__tls_get_addr" false, addend := -4 })
      (rest := stdoutRefWriteAllAtom.relocs.drop 2)
      hReal (by rw [writeAllRef_sort_eq]; decide) rfl rfl (by decide) (by decide) (by decide)
  have hSBase : pl.codeTargetBase (.sym threadCurrentIdSym false) = pl.symAddr threadCurrentIdSym := by
    simp [LinkPlacement.codeTargetBase, LinkPlacement.targetBase, hDefId]
  -- Split stackBytes rsp0 capStk -> 56 B local frame + rest
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ (frame_split_56 rsp0 hCap56)) ?_
  have hPrologueChunk : X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 0) writeAllRefPrologueBytes :=
    codeAt_atom_noReloc_eq hReal writeAllRef_noReloc_prologue
      (by rw [writeAllRef_bytes_len]; decide) writeAllRef_prologue_bytes_eq
  have hcodeP (off len : Nat) (sub : List (BitVec 8))
      (hoffP : off + len ≤ writeAllRefPrologueBytes.length)
      (heqP : (writeAllRefPrologueBytes.drop off).take len = sub) :
      X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 off) sub :=
    codeAt_chunk_sub hPrologueChunk (Nat.zero_le _) (by simpa using hoffP) (by simpa using heqP)
  have hCheckChunk : X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 0x2b) writeAllRefCheckBytes :=
    codeAt_atom_noReloc_eq hReal writeAllRef_noReloc_check
      (by rw [writeAllRef_bytes_len]; decide) writeAllRef_check_bytes_eq
  have hcodeC (off len : Nat) (sub : List (BitVec 8))
      (hgeC : 0x2b ≤ off) (hoffC : (off - 0x2b) + len ≤ writeAllRefCheckBytes.length)
      (heqC : (writeAllRefCheckBytes.drop (off - 0x2b)).take len = sub) :
      X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 off) sub :=
    codeAt_chunk_sub hCheckChunk hgeC hoffC heqC
  -- 0x00: push rbp (55)
  change X86.Reaches runCfg base _ _
  have hpc0 : base = base + BitVec.ofNat 64 0 := (BitVec.add_zero base).symm
  rw [hpc0]
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ X86.codeAt base slice ∗ X86.regsOwn rb0 ∗ _) ?_
  refine step_push_val (hcodeP 0 1 [0x55#8] (by decide) (by decide))
    (src := .rbp) (val := rb0.readReg64 .rbp) (hNoExt _) (by decide) (by decide) (by decide)
    rfl (rfl : rsp0 - 8#64 = rsp0 - 8#64) rfl (by sep_perm) ?_
  -- 0x01: mov rbp, rsp (48 89 e5)
  refine step_r (hcodeP 1 3 [0x48#8, 0x89#8, 0xe5#8] (by decide) (by decide))
    (step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x01#64)
      (bs := [0x48#8, 0x89#8, 0xe5#8]) (dst := .rbp) (src := .rsp)
      (hNoExt _) (by decide) (by decide) (by decide))
    ?_
  -- 0x04: push r15 (41 57)
  refine step_push_val (hcodeP 4 2 [0x41#8, 0x57#8] (by decide) (by decide))
    (src := .r15) (val := rb0.readReg64 .r15) (hNoExt _) (by decide) (by decide) (by decide)
    (by simp only [↓readReg64_writeReg64_self, ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true])
    (bv64_sub_sub rsp0 8#64 8#64 16#64 (by decide))
    (by simp only [↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true])
    (by sep_perm) ?_
  -- 0x06: push r14 (41 56)
  refine step_push_val (hcodeP 6 2 [0x41#8, 0x56#8] (by decide) (by decide))
    (src := .r14) (val := rb0.readReg64 .r14) (hNoExt _) (by decide) (by decide) (by decide)
    (by simp only [↓readReg64_writeReg64_self])
    (bv64_sub_sub rsp0 16#64 8#64 24#64 (by decide))
    (by simp only [↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true])
    (by sep_perm) ?_
  -- 0x08: push r12 (41 54)
  refine step_push_val (hcodeP 8 2 [0x41#8, 0x54#8] (by decide) (by decide))
    (src := .r12) (val := rb0.readReg64 .r12) (hNoExt _) (by decide) (by decide) (by decide)
    (by simp only [↓readReg64_writeReg64_self])
    (bv64_sub_sub rsp0 24#64 8#64 32#64 (by decide))
    (by simp only [↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true])
    (by sep_perm) ?_
  -- 0x0a: push rbx (53)
  refine step_push_val (hcodeP 0xa 1 [0x53#8] (by decide) (by decide))
    (src := .rbx) (val := rb0.readReg64 .rbx) (hNoExt _) (by decide) (by decide) (by decide)
    (by simp only [↓readReg64_writeReg64_self])
    (bv64_sub_sub rsp0 32#64 8#64 40#64 (by decide))
    (by simp only [↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true])
    (by sep_perm) ?_
  -- 0x0b: sub rsp, 0x10 (48 83 ec 10)
  refine step_r (hcodeP 0xb 4 [0x48#8, 0x83#8, 0xec#8, 0x10#8] (by decide) (by decide))
    (step_sub_reg64_imm (cfg := runCfg) (pc := base + 0x0b#64) (imm := 0x10#64)
      (bs := [0x48#8, 0x83#8, 0xec#8, 0x10#8]) (r := .rsp)
      (hNoExt _) (by decide) (by decide) (by decide))
    ?_
  refine step_rb_let fun rbA hrbA => ?_
  have hRspA : rbA.readReg64 .rsp = rsp0 - 56#64 := by
    rw [hrbA]; simp only [↓readReg64_setRFlags, ↓readReg64_writeReg64_self]
    exact bv64_sub40_sub16 rsp0
  have hRbpA : rbA.readReg64 .rbp = rsp0 - 8#64 := by
    rw [hrbA]; simp only [↓readReg64_setRFlags, ↓readReg64_writeReg64_self,
      ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
  have hRdiA : rbA.readReg64 .rdi = stdoutRefPtr := by
    rw [hrbA]; simp only [↓readReg64_setRFlags, ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hRdi0]
  have hRsiA : rbA.readReg64 .rsi = dataPtr := by
    rw [hrbA]; simp only [↓readReg64_setRFlags, ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hRsi0]
  have hRdxA : rbA.readReg64 .rdx = dataLen := by
    rw [hrbA]; simp only [↓readReg64_setRFlags, ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hRdx0]
  have hR13A : rbA.readReg64 .r13 = rb0.readReg64 .r13 := by
    rw [hrbA]; simp only [↓readReg64_setRFlags, ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
  have hDfA : rbA.rflags.df = false := by
    rw [hrbA]; simp only [↓rflags_setRFlags, ↓rflags_writeReg64, computeSub_df, hDf0]
  clear hrbA
  -- 0x0f: mov r14, rdx (49 89 d6)
  refine step_r (hcodeP 0xf 3 [0x49#8, 0x89#8, 0xd6#8] (by decide) (by decide))
    (step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x0f#64)
      (bs := [0x49#8, 0x89#8, 0xd6#8]) (dst := .r14) (src := .rdx)
      (hNoExt _) (by decide) (by decide) (by decide))
    ?_
  -- 0x12: mov r15, rsi (49 89 f7)
  refine step_r (hcodeP 0x12 3 [0x49#8, 0x89#8, 0xf7#8] (by decide) (by decide))
    (step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x12#64)
      (bs := [0x49#8, 0x89#8, 0xf7#8]) (dst := .r15) (src := .rsi)
      (hNoExt _) (by decide) (by decide) (by decide))
    ?_
  -- 0x15: mov rax, [rdi] (48 8b 07)
  refine step_load64_val (hcodeP 0x15 3 [0x48#8, 0x8b#8, 0x07#8] (by decide) (by decide))
    (dst := .rax) (baseReg := .rdi) (disp := 0#64) (addr := stdoutRefPtr) (v := stdoutHandlePtr) (q := qRef)
    (hNoExt _) (by decide) (by decide) (by decide)
    (by simp only [↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hRdiA, BitVec.add_zero])
    (by sep_perm) ?_
  -- 0x18: mov rbx, [rax] (48 8b 18)
  refine step_load64_val (hcodeP 0x18 3 [0x48#8, 0x8b#8, 0x18#8] (by decide) (by decide))
    (dst := .rbx) (baseReg := .rax) (disp := 0#64) (addr := stdoutHandlePtr) (v := stdoutGlobal) (q := qHandle)
    (hNoExt _) (by decide) (by decide) (by decide)
    (by simp only [↓readReg64_writeReg64_self, BitVec.add_zero])
    (by sep_perm) ?_
  -- 0x1b..0x2b: TLSGD 16 bytes
  have hcodeTls : X86.codeAt base slice ⊢
      X86.codeAt (base + BitVec.ofNat 64 0x1b)
        (X86.Obj.tlsGdLe16Bytes (X86.Obj.relocWord32 .tlsgd 0#64
          (pl.codeTargetBase (.sym threadCurrentIdSym false)) (-4))) := by
    have hsub := codeAt_atom_subslice hReal (off := 0x1b) (len := 16) (by rw [writeAllRef_bytes_len]; decide)
    change X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 0x1b) ((slice.drop (0x1f - 4)).take 16) at hsub
    rwa [htlsWin] at hsub
  refine step_tlsgd_le16_val (tp := tp) (qSelf := qSelf) hcodeTls hNoExt (by simpa [hSBase] using htlsSext) (by sep_perm) (by sep_perm) ?_
  -- 0x2b: mov r12, [rax] (4c 8b 20)
  refine step_rb_let fun rbB hrbB => ?_
  have hRspB : rbB.readReg64 .rsp = rsp0 - 56#64 := by
    rw [hrbB]; simp only [↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hRspA]
  have hRbpB : rbB.readReg64 .rbp = rsp0 - 8#64 := by
    rw [hrbB]; simp only [↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hRbpA]
  have hRbxB : rbB.readReg64 .rbx = stdoutGlobal := by
    rw [hrbB]; simp only [↓readReg64_writeReg64_self, ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
  have hR14B : rbB.readReg64 .r14 = dataLen := by
    rw [hrbB]; simp only [↓readReg64_writeReg64_self, ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hRdxA]
  have hR15B : rbB.readReg64 .r15 = dataPtr := by
    rw [hrbB]; simp only [↓readReg64_writeReg64_self, ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hRsiA]
  have hR13B : rbB.readReg64 .r13 = rb0.readReg64 .r13 := by
    rw [hrbB]; simp only [↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hR13A]
  have hRaxB : rbB.readReg64 .rax = tp + pl.symAddr threadCurrentIdSym := by
    rw [hrbB]; simp only [↓readReg64_writeReg64_self]
  have hDfB : rbB.rflags.df = false := by
    rw [hrbB]; simp only [↓rflags_writeReg64, hDfA]
  clear hrbB
  refine step_load64_val (hcodeC 0x2b 3 [0x4c#8, 0x8b#8, 0x20#8] (by decide) (by decide) (by decide))
    (dst := .r12) (baseReg := .rax) (disp := 0#64) (addr := tp + pl.symAddr threadCurrentIdSym) (v := tid) (q := qTid)
    (hNoExt _) (by decide) (by decide) (by decide)
    (by rw [hRaxB, BitVec.add_zero]) (by sep_perm) ?_
  -- 0x2e: test r12, r12 (4d 85 e4)
  refine step_test64_self_r (hcodeC 0x2e 3 [0x4d#8, 0x85#8, 0xe4#8] (by decide) (by decide) (by decide))
    (r := .r12) (hNoExt _) (by decide) (by decide) (by decide)
    fun rbT hZfT hRegT hDfT => ?_
  -- 0x31: je 0x4e (74 1b) -- not taken since tid ≠ 0
  refine step_r_to (base + 0x33#64) (hcodeC 0x31 2 [0x74#8, 0x1b#8] (by decide) (by decide) (by decide))
    (step_jcc_rel (cfg := runCfg) (pc := base + 0x31#64) (disp := 0x1b#64)
      (bs := [0x74#8, 0x1b#8]) (cc := .e) (hNoExt _) (by decide) (by decide) (by decide))
    (by
      simp only [List.length_cons, List.length_nil, X86.evalCond, hZfT, ↓readReg64_writeReg64_self,
        hTidNe, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact bv64_add2_eq base 0x31#64 2#64 0x33#64 (by decide)) ?_
  -- 0x33: mov rax, [rbx] (48 8b 03)
  refine step_load64_val (hcodeC 0x33 3 [0x48#8, 0x8b#8, 0x03#8] (by decide) (by decide) (by decide))
    (dst := .rax) (baseReg := .rbx) (disp := 0#64) (addr := stdoutGlobal) (v := 0#64) (q := .full)
    (hNoExt _) (by decide) (by decide) (by decide)
    (by rw [hRegT .rbx]; simp only [↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hRbxB, BitVec.add_zero])
    (by sep_perm) ?_
  -- 0x36: cmp r12, rax (49 39 c4)
  refine step_r (hcodeC 0x36 3 [0x49#8, 0x39#8, 0xc4#8] (by decide) (by decide) (by decide))
    (step_cmp_reg64_reg64 (cfg := runCfg) (pc := base + 0x36#64)
      (bs := [0x49#8, 0x39#8, 0xc4#8]) (r1 := .r12) (r2 := .rax)
      (hNoExt _) (by decide) (by decide) (by decide))
    ?_
  -- 0x39: jne 0x80 (75 45) -- taken since tid ≠ 0
  refine step_r_to (base + 0x80#64) (hcodeC 0x39 2 [0x75#8, 0x45#8] (by decide) (by decide) (by decide))
    (step_jcc_rel (cfg := runCfg) (pc := base + 0x39#64) (disp := 0x45#64)
      (bs := [0x75#8, 0x45#8]) (cc := .ne) (hNoExt _) (by decide) (by decide) (by decide))
    (by
      simp only [List.length_cons, List.length_nil, ↓rflags_setRFlags, ↓readReg64_writeReg64_self,
        ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hRegT,
        evalCond_ne_computeSub_Q64, hTidNe, decide_true, ↓reduceIte]
      exact bv64_add3_eq base 0x39#64 2#64 0x45#64 0x80#64 (by decide)) ?_
  refine step_rb_let fun rbC hrbC => ?_
  have hRspC : rbC.readReg64 .rsp = rsp0 - 56#64 := by
    rw [hrbC]; simp only [↓readReg64_setRFlags, ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hRegT, hRspB]
  have hRbpC : rbC.readReg64 .rbp = rsp0 - 8#64 := by
    rw [hrbC]; simp only [↓readReg64_setRFlags, ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hRegT, hRbpB]
  have hRbxC : rbC.readReg64 .rbx = stdoutGlobal := by
    rw [hrbC]; simp only [↓readReg64_setRFlags, ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hRegT, hRbxB]
  have hR12C : rbC.readReg64 .r12 = tid := by
    rw [hrbC]; simp only [↓readReg64_setRFlags, ↓readReg64_writeReg64_self,
      ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hRegT]
  have hR13C : rbC.readReg64 .r13 = rb0.readReg64 .r13 := by
    rw [hrbC]; simp only [↓readReg64_setRFlags, ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hRegT, hR13B]
  have hR14C : rbC.readReg64 .r14 = dataLen := by
    rw [hrbC]; simp only [↓readReg64_setRFlags, ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hRegT, hR14B]
  have hR15C : rbC.readReg64 .r15 = dataPtr := by
    rw [hrbC]; simp only [↓readReg64_setRFlags, ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hRegT, hR15B]
  have hDfC : rbC.rflags.df = false := by
    rw [hrbC]; simp only [↓rflags_setRFlags, ↓rflags_writeReg64, computeSub_df, hDfT, hDfB]
  clear hrbC
  have hLockChunk : X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 0x80) writeAllRefLockBytes :=
    codeAt_atom_noReloc_eq hReal writeAllRef_noReloc_lock (by rw [writeAllRef_bytes_len]; decide) writeAllRef_lock_bytes_eq
  have hcodeL (off len : Nat) (sub : List (BitVec 8))
      (hgeL : 0x80 ≤ off) (hoffL : (off - 0x80) + len ≤ writeAllRefLockBytes.length)
      (heqL : (writeAllRefLockBytes.drop (off - 0x80)).take len = sub) :
      X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 off) sub :=
    codeAt_chunk_sub hLockChunk hgeL hoffL heqL
  -- 0x80: mov ecx, 1 (b9 01 00 00 00)
  refine step_r (hcodeL 0x80 5 [0xb9#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8] (by decide) (by decide) (by decide))
    (step_mov_reg32_imm (cfg := runCfg) (pc := base + 0x80#64) (imm := 1#64)
      (bs := [0xb9#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .rcx)
      (hNoExt _) (by decide) (by decide) (by decide))
    ?_
  -- 0x85: xor eax, eax (31 c0)
  refine step_xor32_self_r (hcodeL 0x85 2 [0x31#8, 0xc0#8] (by decide) (by decide) (by decide))
    (r := .rax) (hNoExt _) (by decide) (by decide) (by decide)
    fun rbX hRaxX hNeX hDfX => ?_
  have hRcxX : rbX.readReg64 .rcx = ((1#64 : BitVec 64).truncate 32).zeroExtend 64 := by
    rw [hNeX .rcx (by decide)]; simp only [↓readReg64_writeReg64_self]
  have hRbxX : rbX.readReg64 .rbx = stdoutGlobal := by
    rw [hNeX .rbx (by decide)]; simp only [↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hRbxC]
  have hR12X : rbX.readReg64 .r12 = tid := by
    rw [hNeX .r12 (by decide)]; simp only [↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hR12C]
  have hR13X : rbX.readReg64 .r13 = rb0.readReg64 .r13 := by
    rw [hNeX .r13 (by decide)]; simp only [↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hR13C]
  have hR14X : rbX.readReg64 .r14 = dataLen := by
    rw [hNeX .r14 (by decide)]; simp only [↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hR14C]
  have hR15X : rbX.readReg64 .r15 = dataPtr := by
    rw [hNeX .r15 (by decide)]; simp only [↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hR15C]
  have hRbpX : rbX.readReg64 .rbp = rsp0 - 8#64 := by
    rw [hNeX .rbp (by decide)]; simp only [↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hRbpC]
  have hRspX : rbX.readReg64 .rsp = rsp0 - 56#64 := by
    rw [hNeX .rsp (by decide)]; simp only [↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hRspC]
  have hDfX' : rbX.rflags.df = false := by
    rw [hDfX]; simp only [↓rflags_writeReg64, hDfC]
  -- 0x87: lock cmpxchg DWORD PTR [rbx+0x8], ecx (f0 0f b1 4b 08)
  refine step_lock_cmpxchg_mem32_eq_val
    (hcodeL 0x87 5 [0xf0#8, 0x0f#8, 0xb1#8, 0x4b#8, 0x08#8] (by decide) (by decide) (by decide))
    (baseReg := .rbx) (src := .rcx) (disp := 8#64) (addr := stdoutGlobal + 8#64)
    (oldVal := 0#32) (newVal := 1#32)
    (hNoExt _) (by decide) (by decide) (by decide)
    (by rw [hRaxX]; rfl) (by rw [hRbxX]) (by rw [hRcxX]; decide) (by sep_perm) ?_
  refine step_rb_let fun rbCas hrbCas => ?_
  have hCasZf : rbCas.rflags.zf = true := by
    rw [hrbCas]; simp only [↓rflags_setRFlags, X86.computeSub, X86.opSizeMask,
      Bool.false_eq_true, ↓reduceIte, BitVec.sub_zero]; decide
  have hCasDf : rbCas.rflags.df = false := by
    rw [hrbCas]; simp only [↓rflags_setRFlags, computeSub_df, hDfX']
  have hCasReg (r : Reg64) : rbCas.readReg64 r = rbX.readReg64 r := by
    rw [hrbCas]; simp only [↓readReg64_setRFlags]
  clear hrbCas
  -- 0x8c: jne 0xed (75 5f) -- not taken since ZF = true
  refine step_r_to (base + 0x8e#64) (hcodeL 0x8c 2 [0x75#8, 0x5f#8] (by decide) (by decide) (by decide))
    (step_jcc_rel (cfg := runCfg) (pc := base + 0x8c#64) (disp := 0x5f#64)
      (bs := [0x75#8, 0x5f#8]) (cc := .ne)
      (hNoExt _) (by decide) (by decide) (by decide))
    (by simp only [List.length_cons, List.length_nil, X86.evalCond, hCasZf, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte]; exact bv64_add2_eq base 0x8c#64 2#64 0x8e#64 (by decide)) ?_
  have hCasRbx : rbCas.readReg64 .rbx = stdoutGlobal := by rw [hCasReg, hRbxX]
  have hCasR12 : rbCas.readReg64 .r12 = tid := by rw [hCasReg, hR12X]
  have hCasR13 : rbCas.readReg64 .r13 = rb0.readReg64 .r13 := by rw [hCasReg, hR13X]
  have hCasRbp : rbCas.readReg64 .rbp = rsp0 - 8#64 := by rw [hCasReg, hRbpX]
  have hCasR14 : rbCas.readReg64 .r14 = dataLen := by rw [hCasReg, hR14X]
  have hCasR15 : rbCas.readReg64 .r15 = dataPtr := by rw [hCasReg, hR15X]
  have hCasRsp : rbCas.readReg64 .rsp = rsp0 - 56#64 := by rw [hCasReg, hRspX]
  -- 0x8e: mov [rbx], r12 (4c 89 23)
  refine step_store64_ptsTo_val (hcodeL 0x8e 3 [0x4c#8, 0x89#8, 0x23#8] (by decide) (by decide) (by decide))
    (baseReg := .rbx) (src := .r12) (disp := 0#64) (addr := stdoutGlobal) (val := tid) (vOld := 0#64)
    (hNoExt _) (by decide) (by decide) (by decide)
    (by rw [hCasRbx, BitVec.add_zero]) hCasR12 (by sep_perm) ?_
  -- 0x91: mov DWORD PTR [rbx+0xc], 1 (c7 43 0c 01 00 00 00)
  refine step_store32_imm_ptsTo_val
    (hcodeL 0x91 7 [0xc7#8, 0x43#8, 0x0c#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8] (by decide) (by decide) (by decide))
    (baseReg := .rbx) (disp := 0xc#64) (imm := 1#64) (addr := stdoutGlobal + 0xc#64) (oldV := 0#32) (newV := 1#32)
    (hNoExt _) (by decide) (by decide) (by decide)
    (by rw [hCasRbx]) (by decide) (by sep_perm) ?_
  -- 0x98: mov [rbp-0x28], rbx (48 89 5d d8) -> slot is rsp0 - 48#64
  have hHolderAddr : rsp0 - 8#64 + 0xffffffffffffffd8#64 = rsp0 - 48#64 := bv64_sub8_add_m40 rsp0
  refine step_store64_uninit_val (hcodeL 0x98 4 [0x48#8, 0x89#8, 0x5d#8, 0xd8#8] (by decide) (by decide) (by decide))
    (baseReg := .rbp) (src := .rbx) (disp := 0xffffffffffffffd8#64) (addr := rsp0 - 48#64) (val := stdoutGlobal)
    (hNoExt _) (by decide) (by decide) (by decide)
    (by rw [hCasRbp, hHolderAddr]) hCasRbx (by sep_perm) ?_
  -- 0x9c: lea rdi, [rbp-0x28] (48 8d 7d d8)
  refine step_lea_baseDisp_val (hcodeL 0x9c 4 [0x48#8, 0x8d#8, 0x7d#8, 0xd8#8] (by decide) (by decide) (by decide))
    (disp := 0xffffffffffffffd8#64) (val := rsp0 - 48#64) (dst := .rdi) (baseReg := .rbp)
    (hNoExt _) (by decide) (by decide) (by decide) (by rw [hCasRbp, hHolderAddr]) ?_
  -- 0xa0: mov rsi, r15 (4c 89 fe)
  refine step_mov_reg64_val (hcodeL 0xa0 3 [0x4c#8, 0x89#8, 0xfe#8] (by decide) (by decide) (by decide))
    (val := dataPtr) (dst := .rsi) (src := .r15)
    (hNoExt _) (by decide) (by decide) (by decide)
    (by simp only [↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hCasR15]) ?_
  -- 0xa3: mov rdx, r14 (4c 89 f2) -- pre-GOT before reloc at 0xa8!
  have hcodea3 : X86.codeAt base slice ⊢ X86.codeAt (base + 0xa3#64) [0x4c#8, 0x89#8, 0xf2#8] :=
    codeAt_tail_pre_got_eq (off := 0xa3) (len := 3) hReal hTail (by decide) (by decide) (by decide) (by decide)
      writeAllRef_noReloc_a3 (by rw [writeAllRef_bytes_len]; decide) writeAllRef_tail_pw writeAllRef_tail_noTls
      writeAllRef_tail_gap3 writeAllRef_tail_clear3 writeAllRef_tail_pos3
      (r := { offset := 0xa8, kind := .gotpcrel, target := .sym stdoutLockWriteAllSym false, addend := -4 })
      writeAllRef_r_mem_tail rfl (Or.inl rfl) writeAllRef_op_a6 writeAllRef_a3_eq
  refine step_mov_reg64_val hcodea3
    (val := dataLen) (dst := .rdx) (src := .r14)
    (hNoExt _) (by decide) (by decide) (by decide)
    (by simp only [↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hCasR14]) ?_
  refine step_rb_let fun rbPre hrbPre => ?_
  have hRspPre : rbPre.readReg64 .rsp = rsp0 - 56#64 := by
    rw [hrbPre]; simp only [↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hCasRsp]
  have hRdiPre : rbPre.readReg64 .rdi = rsp0 - 48#64 := by
    rw [hrbPre]; simp only [↓readReg64_writeReg64_self, ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq,
      not_false_eq_true]
  have hRsiPre : rbPre.readReg64 .rsi = dataPtr := by
    rw [hrbPre]; simp only [↓readReg64_writeReg64_self, ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq,
      not_false_eq_true]
  have hRdxPre : rbPre.readReg64 .rdx = dataLen := by
    rw [hrbPre]; simp only [↓readReg64_writeReg64_self]
  have hRbxPre : rbPre.readReg64 .rbx = stdoutGlobal := by
    rw [hrbPre]; simp only [↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hCasRbx]
  have hR13Pre : rbPre.readReg64 .r13 = rb0.readReg64 .r13 := by
    rw [hrbPre]; simp only [↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hCasR13]
  have hDfPre : rbPre.rflags.df = false := by
    rw [hrbPre]; simp only [↓rflags_writeReg64, hCasDf]
  clear hrbPre
  -- 0xa6: call got(StdoutLock::write_all) (RELOC @ 0xa8)
  have hAlign56 : X86.rspAligned16 (rsp0 - 56#64) := by
    have h1 := rspAlignedEntry_sub8_aligned16 hAlign0 (by omega)
    have h2 := rspAligned16_sub_aligned16 h1 (k := 48) (by decide) (by
      have h8 : (8#64 : BitVec 64).toNat = 8 := by decide
      have h56 : 56 ≤ rsp0.toNat := by change capStk ≤ rsp0.toNat at hSpLe; omega
      rw [bv64_toNat_sub_of_le (by omega)]; omega)
    have heq : rb0.readReg64 .rsp - 8#64 - 48#64 = rsp0 - 56#64 := bv64_sub8_sub48 rsp0
    rwa [heq] at h2
  have hRspGe8 : 8 ≤ (rsp0 - 56#64).toNat := by
    have h56 : (56#64 : BitVec 64).toNat = 56 := by decide
    have h64 : 64 ≤ rsp0.toNat := by change capStk ≤ rsp0.toNat at hSpLe; omega
    rw [bv64_toNat_sub_of_le (by omega)]; omega
  have hCallWrite := step_got_call_tail (runCfg := runCfg) (atom := stdoutRefWriteAllAtom)
    (pl := pl) (slice := slice) (ctx := ctx) (pos0 := 0x2b) (off := 0xa6)
    (rs := stdoutRefWriteAllAtom.relocs.drop 2)
    (r := { offset := 0xa8, kind := .gotpcrel, target := .sym stdoutLockWriteAllSym false, addend := -4 })
    (fnSpec := writeAllOkFnSpec (rsp0 - 48#64) dataPtr dataLen
      (X86.ptsToU64 (rsp0 - 48#64) .full stdoutGlobal ∗ P)
      (X86.ptsToU64 (rsp0 - 48#64) .full stdoutGlobal ∗ Q)
      lockWriteStackNeed (some tp))
    (rb := rbPre) (cap := capStk - 56)
    hNoExt hReal hTail writeAllRef_tail_pw writeAllRef_tail_noTls
    writeAllRef_tail_gap2 writeAllRef_tail_clear2 writeAllRef_tail_pos2
    writeAllRef_r_mem_tail rfl rfl rfl writeAllRef_op_a6 (by rw [writeAllRef_bytes_len]; decide)
    hWriteDef hWriteGot rsp_not_in_sysv6Cc_argLocs
    (by rw [hRspPre]; exact hAlign56) (by rw [hRspPre]; exact hRspGe8)
    hDfPre (by dsimp only [writeAllOkFnSpec]; omega) (hLockWrite (rsp0 - 48#64))
  dsimp only at hCallWrite
  rw [hRspPre] at hCallWrite
  have hWritePre :
      (X86.codeAt base slice ∗ X86.regsOwn rbPre ∗
       X86.ptsToU64 stdoutRefPtr qRef stdoutHandlePtr ∗
       X86.ptsToU64 stdoutHandlePtr qHandle stdoutGlobal ∗
       X86.ptsToU64 tp qSelf tp ∗
       X86.ptsToU64 (tp + pl.symAddr threadCurrentIdSym) qTid tid ∗
       X86.ptsToU64 stdoutGlobal .full tid ∗
       X86.ptsToU32 (stdoutGlobal + 8#64) .full 1#32 ∗
       X86.ptsToU32 (stdoutGlobal + 0xc#64) .full 1#32 ∗
       X86.ptsToU64 (rsp0 - 48#64) .full stdoutGlobal ∗
       X86.retSlot rsp0 retAddr ∗
       X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
       X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r15) ∗
       X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .r14) ∗
       X86.ptsToU64 (rsp0 - 32#64) .full (rb0.readReg64 .r12) ∗
       X86.ptsToU64 (rsp0 - 40#64) .full (rb0.readReg64 .rbx) ∗
       X86.ptsToUninit (rsp0 - 56#64) 8 ∗
       X86.stackBytes (rsp0 - 56#64) (capStk - 56) ∗
       ctx ∗ X86.fsBaseOwnAt .discarded tp ∗ x86V4Arch.ditInv .erased ∗ P) ⊢
      (X86.codeAt base slice ∗ ctx ∗ tlsRes (some tp) ∗ x86V4Arch.ditInv .erased ∗
       X86.regsOwn rbPre ∗ X86.stackBytes (rsp0 - 56#64) (capStk - 56) ∗
       (writeAllOkFnSpec (rsp0 - 48#64) dataPtr dataLen
          (X86.ptsToU64 (rsp0 - 48#64) .full stdoutGlobal ∗ P)
          (X86.ptsToU64 (rsp0 - 48#64) .full stdoutGlobal ∗ Q)
          lockWriteStackNeed (some tp)).spec.pre (readCallConvArgs sysv6Cc rbPre)) ∗
      (X86.codeAt base slice ∗ ctx ∗ X86.fsBaseOwnAt .discarded tp ∗
       X86.ptsToU64 stdoutRefPtr qRef stdoutHandlePtr ∗
       X86.ptsToU64 stdoutHandlePtr qHandle stdoutGlobal ∗
       X86.ptsToU64 tp qSelf tp ∗
       X86.ptsToU64 (tp + pl.symAddr threadCurrentIdSym) qTid tid ∗
       X86.ptsToU64 stdoutGlobal .full tid ∗
       X86.ptsToU32 (stdoutGlobal + 8#64) .full 1#32 ∗
       X86.ptsToU32 (stdoutGlobal + 0xc#64) .full 1#32 ∗
       X86.retSlot rsp0 retAddr ∗
       X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
       X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r15) ∗
       X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .r14) ∗
       X86.ptsToU64 (rsp0 - 32#64) .full (rb0.readReg64 .r12) ∗
       X86.ptsToU64 (rsp0 - 40#64) .full (rb0.readReg64 .rbx) ∗
       X86.ptsToUninit (rsp0 - 56#64) 8) := by
    dsimp only [writeAllOkFnSpec, tlsRes]
    rw [Helpers.readCallConvArgs_sysv6]; dsimp only
    rw [hRdiPre, hRsiPre, hRdxPre]
    refine X86.Entails.trans (by sep_perm : _ ⊢ ctx ∗ (X86.codeAt base slice ∗ (X86.fsBaseOwnAt .discarded tp ∗ _))) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.Entails.of_eq (X86.pers_dup ctx))) ?_
    refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ (X86.Entails.of_eq (X86.pers_dup (X86.codeAt base slice))))) ?_
    refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ (X86.Entails.of_eq (X86.pers_dup (X86.fsBaseOwnAt .discarded tp)))))) ?_
    refine X86.Entails.trans ?_ (X86.sepConj_mono_left _
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
          (X86.pure_sepConj_intro_left ⟨rfl, rfl, rfl⟩ X86.Entails.rfl))))))))
    sep_perm
  refine step_call_bind_frame_w5 (hcall := hCallWrite) (X86.Entails.trans (by sep_perm) hWritePre) ?_
  intro rb1
  dsimp only [writeAllOkFnSpec]
  rw [X86.sepConj_assoc]
  refine X86.Reaches.pure_left fun ⟨hRsp1, hPres1⟩ => ?_
  obtain ⟨hDf1', hRbx1', _, _, hR13_1', _, _⟩ := sysvPreserved_callee_regs hPres1
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ ⌜readCallConvRets sysv6Cc rb1 = [.int .w64 0#64]⌝ ∗ _) ?_
  refine X86.Reaches.pure_left fun hRets1 => ?_
  have hDf1 : rb1.rflags.df = false := by simpa [↓rflags_writeReg64, hDfPre] using hDf1'
  rw [Helpers.readCallConvRets_sysv6] at hRets1
  have hRax1 : rb1.readReg64 .rax = 0#64 := by simpa using hRets1
  have hRbx1 : rb1.readReg64 .rbx = stdoutGlobal := by
    simpa [↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hRbxPre] using hRbx1'
  have hR13_1 : rb1.readReg64 .r13 = rb0.readReg64 .r13 := by
    simpa [↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hR13Pre] using hR13_1'
  refine X86.Reaches.mono_pre (by sep_perm)
    (writeAllRef_unlock_ac (rb0 := rb0) (rb1 := rb1) (retAddr := retAddr)
      (stdoutGlobal := stdoutGlobal) (tid := tid) (capStk := capStk)
      (F := ctx ∗ X86.fsBaseOwnAt .discarded tp ∗
            X86.ptsToU64 stdoutRefPtr qRef stdoutHandlePtr ∗
            X86.ptsToU64 stdoutHandlePtr qHandle stdoutGlobal ∗
            X86.ptsToU64 tp qSelf tp ∗
            X86.ptsToU64 (tp + pl.symAddr threadCurrentIdSym) qTid tid ∗ Q)
      hNoExt hReal hCap56 hCap264 hDf0 hDf1 hRsp1 hRax1 hRbx1 hR13_1 ?_)
  intro rbOut hpres hrax
  refine finish_fnSpec_post (rb := rb0) (rb' := rbOut) (retAddr := retAddr) (cap := capStk)
    (Drop := X86.codeAt base slice ∗ ctx ∗ X86.fsBaseOwnAt .discarded tp) hpres ?_
  simp only [Helpers.readCallConvRets_sysv6, hrax]
  refine X86.Entails.trans ?_ (X86.sepConj_mono_left _
    (X86.pure_sepConj_intro_left trivial
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _
          (X86.pure_sepConj_intro_left trivial X86.Entails.rfl))))))
  sep_perm

end -- public section

/-! ## 5. `<&std::io::stdio::Stdout as std::io::Write>::flush` -/

private theorem flushRef_sort_eq :
    sortRelocsByOffset stdoutRefFlushAtom.relocs = stdoutRefFlushAtom.relocs := by decide

private theorem flushRef_bytes_len :
    stdoutRefFlushAtom.bytes.length = 342 := by decide +kernel

private abbrev flushRefPrologueBytes : List (BitVec 8) :=
  [ 0x55#8,
    0x48#8, 0x89#8, 0xe5#8,
    0x41#8, 0x56#8,
    0x53#8,
    0x48#8, 0x8b#8, 0x07#8,
    0x48#8, 0x8b#8, 0x18#8 ]

private theorem flushRef_prologue_bytes_eq :
    (stdoutRefFlushAtom.bytes.drop 0).take 13 = flushRefPrologueBytes := by decide +kernel

private theorem flushRef_noReloc_prologue :
    sliceHasNoReloc stdoutRefFlushAtom.relocs 0 13 = true := by decide

private abbrev flushRefCheckBytes : List (BitVec 8) :=
  [ 0x4c#8, 0x8b#8, 0x30#8,
    0x4d#8, 0x85#8, 0xf6#8,
    0x74#8, 0x1b#8,
    0x48#8, 0x8b#8, 0x03#8,
    0x49#8, 0x39#8, 0xc6#8,
    0x75#8, 0x47#8 ]

private theorem flushRef_check_bytes_eq :
    (stdoutRefFlushAtom.bytes.drop 0x1d).take 16 = flushRefCheckBytes := by decide +kernel

private theorem flushRef_noReloc_check :
    sliceHasNoReloc stdoutRefFlushAtom.relocs 0x1d 16 = true := by decide

private theorem flushRef_noReloc_lock :
    sliceHasNoReloc stdoutRefFlushAtom.relocs 0x74 47 = true := by decide

private theorem flushRef_noReloc_unlock :
    sliceHasNoReloc stdoutRefFlushAtom.relocs 0xa8 31 = true := by decide

private abbrev flushRefLockBytes : List (BitVec 8) :=
  [ 0xb9#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8,
    0x31#8, 0xc0#8,
    0xf0#8, 0x0f#8, 0xb1#8, 0x4b#8, 0x08#8,
    0x0f#8, 0x85#8, 0x97#8, 0x00#8, 0x00#8, 0x00#8,
    0x4c#8, 0x89#8, 0x33#8,
    0xc7#8, 0x43#8, 0x0c#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8,
    0x48#8, 0x83#8, 0x7b#8, 0x10#8, 0x00#8,
    0x75#8, 0x5e#8,
    0x48#8, 0xc7#8, 0x43#8, 0x10#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8,
    0x48#8, 0x8d#8, 0x7b#8, 0x18#8 ]

private theorem flushRef_lock_bytes_eq :
    (stdoutRefFlushAtom.bytes.drop 0x74).take 47 = flushRefLockBytes := by decide +kernel

private abbrev flushRefUnlockBytes : List (BitVec 8) :=
  [ 0x48#8, 0xff#8, 0x43#8, 0x10#8,
    0xff#8, 0x4b#8, 0x0c#8,
    0x74#8, 0x05#8,
    0x5b#8,
    0x41#8, 0x5e#8,
    0x5d#8,
    0xc3#8,
    0x48#8, 0xc7#8, 0x03#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8,
    0x31#8, 0xc9#8,
    0x87#8, 0x4b#8, 0x08#8,
    0x83#8, 0xf9#8, 0x02#8,
    0x75#8, 0xea#8 ]

private theorem flushRef_unlock_bytes_eq :
    (stdoutRefFlushAtom.bytes.drop 0xa8).take 31 = flushRefUnlockBytes := by decide +kernel

private abbrev pop3RetBytes : List (BitVec 8) :=
  [0x5b#8, 0x41#8, 0x5e#8, 0x5d#8, 0xc3#8]

private theorem step_pop3_ret_24 {runCfg : RunCfg} {base : BitVec 64} {off : Nat}
    {slice : List (BitVec 8)} {rb0 rb : X86Regs} {retAddr raxVal : BitVec 64} {cap : Nat}
    {F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hNoExt : ∀ p, runCfg.prog.externAt? p = none)
    (hchunk : X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 off) pop3RetBytes)
    (hCap24 : 24 ≤ cap) (hCap264 : cap ≤ 2 ^ 64)
    (hRsp : rb.readReg64 .rsp = rb0.readReg64 .rsp - 24#64)
    (hRax : rb.readReg64 .rax = raxVal)
    (hR12 : rb.readReg64 .r12 = rb0.readReg64 .r12)
    (hR13 : rb.readReg64 .r13 = rb0.readReg64 .r13)
    (hR15 : rb.readReg64 .r15 = rb0.readReg64 .r15)
    (hDf : rb.rflags.df = false) (hDf0 : rb0.rflags.df = false)
    (hPost : ∀ rbOut : X86Regs,
      SysvPreserved sysv6Cc rb0 rbOut →
      rbOut.readReg64 .rax = raxVal →
      (X86.codeAt base slice ∗ X86.regsOwn rbOut ∗ X86.retSlot (rb0.readReg64 .rsp) retAddr ∗
       X86.stackBytes (rb0.readReg64 .rsp) cap ∗ F) ⊢ post retAddr) :
    let rsp0 := rb0.readReg64 .rsp
    X86.Reaches runCfg (base + BitVec.ofNat 64 off)
      (X86.codeAt base slice ∗ X86.regsOwn rb ∗
       (X86.retSlot rsp0 retAddr ∗
        X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
        X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r14) ∗
        X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .rbx) ∗
        X86.stackBytes (rsp0 - 24#64) (cap - 24) ∗ F))
      post := by
  intro rsp0
  have hcode (d len : Nat) (sub : List (BitVec 8))
      (hoff : d + len ≤ pop3RetBytes.length)
      (heq : (pop3RetBytes.drop d).take len = sub) :
      X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 (off + d)) sub :=
    codeAt_chunk_sub hchunk (by omega) (by simpa [Nat.add_sub_cancel_left] using hoff)
      (by simpa [Nat.add_sub_cancel_left] using heq)
  -- +0: pop rbx (5b)
  refine step_pop_val (off := off) (by simpa using hcode 0 1 [0x5b#8] (by decide) (by decide))
    (hNoExt _) (by decide) (by decide) (by decide) (dst := .rbx) (q := .full) (v := rb0.readReg64 .rbx)
    hRsp (bv64_sub_add rsp0 24#64 8#64 16#64 rfl) (by sep_perm) ?_
  -- +1: pop r14 (41 5e)
  refine step_pop_val (off := off + 1) (hcode 1 2 [0x41#8, 0x5e#8] (by decide) (by decide))
    (hNoExt _) (by decide) (by decide) (by decide) (dst := .r14) (q := .full) (v := rb0.readReg64 .r14)
    (by simp only [↓readReg64_writeReg64_self, ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true])
    (bv64_sub_add rsp0 16#64 8#64 8#64 rfl) (by sep_perm) ?_
  -- +3: pop rbp (5d)
  refine step_pop_val (off := off + 3) (hcode 3 1 [0x5d#8] (by decide) (by decide))
    (hNoExt _) (by decide) (by decide) (by decide) (dst := .rbp) (q := .full) (v := rb0.readReg64 .rbp)
    (by simp only [↓readReg64_writeReg64_self, ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true])
    (bv64_sub_add_cancel rsp0 8#64) (by sep_perm) ?_
  -- +4: ret (c3)
  refine step_ret_val (off := off + 4) (hcode 4 1 [0xc3#8] (by decide) (by decide))
    (rsp0 := rsp0) (retAddr := retAddr) (hNoExt _)
    (by simp only [↓readReg64_writeReg64_self, ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true])
    (by sep_perm) ?_
  refine step_rb_let fun rbOut hrbOut => ?_
  have hPresOut : SysvPreserved sysv6Cc rb0 rbOut := by
    rw [hrbOut]
    refine sysvPreserved_of_same_calleeSaved ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp only [↓readReg64_writeReg64_self, rsp0]
    · simp only [↓rflags_writeReg64, hDf, hDf0]
    · simp only [↓readReg64_writeReg64_self, ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
    · simp only [↓readReg64_writeReg64_self, ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
    · simp only [↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hR12]
    · simp only [↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hR13]
    · simp only [↓readReg64_writeReg64_self, ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
    · simp only [↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hR15]
  have hRaxOut : rbOut.readReg64 .rax = raxVal := by
    rw [hrbOut]; simp only [↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hRax]
  clear hrbOut
  have hrejoin :
      (X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
       X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r14) ∗
       X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .rbx) ∗
       X86.stackBytes (rsp0 - 24#64) (cap - 24)) ⊢ |==> X86.stackBytes rsp0 cap := by
    have h3 : (X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
        X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r14) ∗
        X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .rbx)) ⊢
        |==> (X86.ptsToUninit (rsp0 - 8#64) 8 ∗ X86.ptsToUninit (rsp0 - 16#64) 8 ∗
              X86.ptsToUninit (rsp0 - 24#64) 8) :=
      bupd_sepConj_lsd (ptsToU64_to_uninit _ _)
        (bupd_sepConj_lsd (ptsToU64_to_uninit _ _) (ptsToU64_to_uninit _ _))
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
           X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r14) ∗
           X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .rbx)) ∗
          X86.stackBytes (rsp0 - 24#64) (cap - 24)) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ h3) ?_
    refine X86.Entails.trans (X86.bupd_frame_r _ _) ?_
    refine X86.bupd_mono ?_
    exact X86.Entails.trans (by sep_perm) (frame_join_24 rsp0 hCap24 hCap264)
  refine step_bupd_sub (by sep_perm) hrejoin ?_
  refine reaches_done ?_
  exact X86.Entails.trans (by sep_perm) (hPost rbOut hPresOut hRaxOut)

private theorem dec_inc_rbx_10 :
    X86.decode [0x48#8, 0xff#8, 0x43#8, 0x10#8] =
      some (.unary .inc .Q64 (.mem (baseDispAddr .rbx 0x10#64)), 4) := by decide

private theorem bv64_neg1_add1 :
    (0xffffffffffffffff#64 : BitVec 64) + 1#64 = 0#64 := rfl

private theorem flushRef_unlock_a8 {runCfg : RunCfg} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {rb0 rb1 : X86Regs}
    {retAddr stdoutGlobal tid : BitVec 64} {capStk : Nat}
    {F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hReal : codeAtomRealizesSlice stdoutRefFlushAtom pl slice = true)
    (hCap24 : 24 ≤ capStk) (hCap264 : capStk ≤ 2 ^ 64)
    (hDf0 : rb0.rflags.df = false) (hDf1 : rb1.rflags.df = false)
    (hRsp1 : rb1.readReg64 .rsp = rb0.readReg64 .rsp - 24#64)
    (hRax1 : rb1.readReg64 .rax = 0#64)
    (hRbx1 : rb1.readReg64 .rbx = stdoutGlobal)
    (hR12_1 : rb1.readReg64 .r12 = rb0.readReg64 .r12)
    (hR13_1 : rb1.readReg64 .r13 = rb0.readReg64 .r13)
    (hR15_1 : rb1.readReg64 .r15 = rb0.readReg64 .r15)
    (hPost : ∀ rbOut : X86Regs,
      SysvPreserved sysv6Cc rb0 rbOut →
      rbOut.readReg64 .rax = 0#64 →
      (X86.codeAt (pl.atomAddr stdoutRefFlushAtom.id) slice ∗ X86.regsOwn rbOut ∗
       X86.retSlot (rb0.readReg64 .rsp) retAddr ∗
       X86.stackBytes (rb0.readReg64 .rsp) capStk ∗
       X86.ptsToU64 stdoutGlobal .full 0#64 ∗
       X86.ptsToU32 (stdoutGlobal + 8#64) .full 0#32 ∗
       X86.ptsToU32 (stdoutGlobal + 0xc#64) .full 0#32 ∗
       X86.ptsToU64 (stdoutGlobal + 0x10#64) .full 0#64 ∗ F) ⊢ post retAddr) :
    let base := pl.atomAddr stdoutRefFlushAtom.id
    let rsp0 := rb0.readReg64 .rsp
    X86.Reaches runCfg (base + BitVec.ofNat 64 0xa8)
      (X86.codeAt base slice ∗ X86.regsOwn rb1 ∗
       (X86.ptsToU64 stdoutGlobal .full tid ∗
        X86.ptsToU32 (stdoutGlobal + 8#64) .full 1#32 ∗
        X86.ptsToU32 (stdoutGlobal + 0xc#64) .full 1#32 ∗
        X86.ptsToU64 (stdoutGlobal + 0x10#64) .full 0xffffffffffffffff#64 ∗
        X86.retSlot rsp0 retAddr ∗
        X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
        X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r14) ∗
        X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .rbx) ∗
        X86.stackBytes (rsp0 - 24#64) (capStk - 24) ∗ F))
      post := by
  intro base rsp0
  have hUnlockChunk : X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 0xa8) flushRefUnlockBytes :=
    codeAt_atom_noReloc_eq hReal flushRef_noReloc_unlock
      (by rw [flushRef_bytes_len]; decide) flushRef_unlock_bytes_eq
  have hcodeU (off len : Nat) (sub : List (BitVec 8))
      (hgeU : 0xa8 ≤ off) (hoffU : (off - 0xa8) + len ≤ flushRefUnlockBytes.length)
      (heqU : (flushRefUnlockBytes.drop (off - 0xa8)).take len = sub) :
      X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 off) sub :=
    codeAt_chunk_sub hUnlockChunk hgeU hoffU heqU
  -- 0xa8: inc QWORD PTR [rbx+0x10] (48 ff 43 10)
  refine step_inc_mem64_val (hcodeU 0xa8 4 [0x48#8, 0xff#8, 0x43#8, 0x10#8] (by decide) (by decide) (by decide))
    (baseReg := .rbx) (disp := 0x10#64) (addr := stdoutGlobal + 0x10#64)
    (v := 0xffffffffffffffff#64) (vNew := 0#64)
    (hNoExt _) (by decide) (by decide) dec_inc_rbx_10
    (by rw [hRbx1]) (by rw [computeAdd_Q64_val]; exact bv64_neg1_add1) (by sep_perm)
    fun rbInc hIncReg hIncDf' => ?_
  have hIncDf : rbInc.rflags.df = false := by rw [hIncDf', hDf1]
  -- 0xac: dec DWORD PTR [rbx+0xc] (ff 4b 0c)
  refine step_dec_mem32_one_val (hcodeU 0xac 3 [0xff#8, 0x4b#8, 0x0c#8] (by decide) (by decide) (by decide))
    (baseReg := .rbx) (disp := 0xc#64) (addr := stdoutGlobal + 0xc#64)
    (hNoExt _) (by decide) (by decide) (by decide)
    (by rw [hIncReg, hRbx1]) (by sep_perm) ?_
  -- 0xaf: je 0xb6 (74 05) -- taken since ZF = true
  refine step_r_to (base + 0xb6#64) (hcodeU 0xaf 2 [0x74#8, 0x05#8] (by decide) (by decide) (by decide))
    (step_jcc_rel (cfg := runCfg) (pc := base + 0xaf#64) (disp := 0x05#64)
      (bs := [0x74#8, 0x05#8]) (cc := .e) (hNoExt _) (by decide) (by decide) (by decide))
    (by
      simp only [List.length_cons, List.length_nil, ↓rflags_setRFlags, evalCond_e_dec32_1, ↓reduceIte]
      exact bv64_add3_eq base 0xaf#64 2#64 0x05#64 0xb6#64 (by decide)) ?_
  -- 0xb6: mov QWORD PTR [rbx], 0 (48 c7 03 00 00 00 00)
  refine step_store64_imm_ptsTo_val
    (hcodeU 0xb6 7 [0x48#8, 0xc7#8, 0x03#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8] (by decide) (by decide) (by decide))
    (baseReg := .rbx) (disp := 0#64) (imm := 0#64) (addr := stdoutGlobal) (oldV := tid)
    (hNoExt _) (by decide) (by decide) (by decide)
    (by simp only [↓readReg64_setRFlags, hIncReg, hRbx1, BitVec.add_zero]) (by sep_perm) ?_
  -- 0xbd: xor ecx, ecx (31 c9)
  refine step_xor32_self_r (hcodeU 0xbd 2 [0x31#8, 0xc9#8] (by decide) (by decide) (by decide))
    (r := .rcx) (hNoExt _) (by decide) (by decide) (by decide)
    fun rbU hRcxU hNeU hDfU => ?_
  have hRbxU : rbU.readReg64 .rbx = stdoutGlobal := by
    rw [hNeU .rbx (by decide)]; simp only [↓readReg64_setRFlags, hIncReg, hRbx1]
  have hRspU : rbU.readReg64 .rsp = rsp0 - 24#64 := by
    rw [hNeU .rsp (by decide)]; simp only [↓readReg64_setRFlags, hIncReg]; exact hRsp1
  have hRaxU : rbU.readReg64 .rax = 0#64 := by
    rw [hNeU .rax (by decide)]; simp only [↓readReg64_setRFlags, hIncReg, hRax1]
  have hR12U : rbU.readReg64 .r12 = rb0.readReg64 .r12 := by
    rw [hNeU .r12 (by decide)]; simp only [↓readReg64_setRFlags, hIncReg, hR12_1]
  have hR13U : rbU.readReg64 .r13 = rb0.readReg64 .r13 := by
    rw [hNeU .r13 (by decide)]; simp only [↓readReg64_setRFlags, hIncReg, hR13_1]
  have hR15U : rbU.readReg64 .r15 = rb0.readReg64 .r15 := by
    rw [hNeU .r15 (by decide)]; simp only [↓readReg64_setRFlags, hIncReg, hR15_1]
  have hDfU' : rbU.rflags.df = false := by
    rw [hDfU]; simp only [↓rflags_setRFlags, computeSub_df, hIncDf]
  -- 0xbf: xchg DWORD PTR [rbx+0x8], ecx (87 4b 08)
  refine step_xchg_mem32_reg32_val (hcodeU 0xbf 3 [0x87#8, 0x4b#8, 0x08#8] (by decide) (by decide) (by decide))
    (baseReg := .rbx) (r := .rcx) (disp := 8#64) (addr := stdoutGlobal + 8#64)
    (oldVal := 1#32) (newVal := 0#32)
    (hNoExt _) (by decide) (by decide) (by decide)
    (by rw [hRbxU]) (by rw [hRcxU]; decide) (by sep_perm) ?_
  -- 0xc2: cmp ecx, 2 (83 f9 02)
  refine step_r (hcodeU 0xc2 3 [0x83#8, 0xf9#8, 0x02#8] (by decide) (by decide) (by decide))
    (step_cmp_reg32_imm (cfg := runCfg) (pc := base + 0xc2#64) (imm := 2#64)
      (bs := [0x83#8, 0xf9#8, 0x02#8]) (r := .rcx) (hNoExt _) (by decide) (by decide) (by decide))
    ?_
  -- 0xc5: jne 0xb1 (75 ea) -- taken since 1 ≠ 2!
  refine step_r_to (base + 0xb1#64) (hcodeU 0xc5 2 [0x75#8, 0xea#8] (by decide) (by decide) (by decide))
    (step_jcc_rel (cfg := runCfg) (pc := base + 0xc5#64) (disp := 0xffffffffffffffea#64)
      (bs := [0x75#8, 0xea#8]) (cc := .ne) (hNoExt _) (by decide) (by decide) (by decide))
    (by
      simp only [List.length_cons, List.length_nil, ↓readReg64_writeReg64_self,
        ↓rflags_setRFlags, ↓rflags_writeReg64, evalCond_ne_cmp32_1_2, ↓reduceIte]
      exact bv64_add3_eq base 0xc5#64 2#64 0xffffffffffffffea#64 0xb1#64 rfl) ?_
  refine step_rb_let fun rbC hrbC => ?_
  have hRspC : rbC.readReg64 .rsp = rsp0 - 24#64 := by
    rw [hrbC]; simp only [↓readReg64_setRFlags, ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hRspU]
  have hRaxC : rbC.readReg64 .rax = 0#64 := by
    rw [hrbC]; simp only [↓readReg64_setRFlags, ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hRaxU]
  have hR12C : rbC.readReg64 .r12 = rb0.readReg64 .r12 := by
    rw [hrbC]; simp only [↓readReg64_setRFlags, ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hR12U]
  have hR13C : rbC.readReg64 .r13 = rb0.readReg64 .r13 := by
    rw [hrbC]; simp only [↓readReg64_setRFlags, ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hR13U]
  have hR15C : rbC.readReg64 .r15 = rb0.readReg64 .r15 := by
    rw [hrbC]; simp only [↓readReg64_setRFlags, ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hR15U]
  have hDfC : rbC.rflags.df = false := by
    rw [hrbC]; simp only [↓rflags_setRFlags, ↓rflags_writeReg64, computeSub_df, hDfU']
  clear hrbC
  have hc3 : X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 0xb1) pop3RetBytes :=
    hcodeU 0xb1 5 pop3RetBytes (by decide) (by decide) (by decide)
  refine X86.Reaches.mono_pre (by sep_perm)
    (step_pop3_ret_24 (base := base) (off := 0xb1) (rb0 := rb0) (rb := rbC)
      (retAddr := retAddr) (raxVal := 0#64) (cap := capStk)
      (F := X86.ptsToU64 stdoutGlobal .full 0#64 ∗
            X86.ptsToU32 (stdoutGlobal + 8#64) .full 0#32 ∗
            X86.ptsToU32 (stdoutGlobal + 0xc#64) .full 0#32 ∗
            X86.ptsToU64 (stdoutGlobal + 0x10#64) .full 0#64 ∗ F)
      hNoExt hc3 hCap24 hCap264 hRspC hRaxC hR12C hR13C hR15C hDfC hDf0 ?_)
  intro rbOut hpres hrax
  exact X86.Entails.trans (by sep_perm) (hPost rbOut hpres hrax)

private theorem flushRef_extract_plt32_a4 {pl : LinkPlacement} {slice : List (BitVec 8)}
    (hreal : codeAtomRealizesSlice stdoutRefFlushAtom pl slice = true) :
    let base := pl.atomAddr stdoutRefFlushAtom.id
    let tgt := TargetRef.atom stdoutFlushBufAtomId 0
    ∃ b0 b1 b2 b3 : BitVec 8,
      (base + BitVec.ofNat 64 (0xa3 + 5)) + (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 =
        pl.codeTargetBase tgt ∧
      (X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 0xa3) [0xe8#8, b0, b1, b2, b3]) := by
  intro base tgt
  have hr : ({ offset := 0xa4, kind := .plt32, target := tgt, addend := -4 } : RelocSite) ∈
      stdoutRefFlushAtom.relocs := by decide
  have hnotTls : notTlsPaired stdoutRefFlushAtom.relocs
      { offset := 0xa4, kind := .plt32, target := tgt, addend := -4 } := by
    intro r' hr'
    have hcheck : stdoutRefFlushAtom.relocs.all (fun r1 =>
        (!(r1.kind == .tlsgd) || (0xa4 : Nat) != r1.offset + 8) &&
        (!(r1.kind == .tlsld) || ((0xa4 : Nat) != r1.offset + 5 && (0xa4 : Nat) != r1.offset + 6))) = true := by
      decide
    have hm := List.all_eq_true.mp hcheck r' hr'
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, 
      beq_eq_false_iff_ne] at hm
    refine ⟨?_, ?_⟩
    · intro hgd; rcases hm.1 with hne | hoff; exact absurd hgd hne; exact hoff
    · intro hld; rcases hm.2 with hne | hoff; exact absurd hld hne; exact hoff
  obtain ⟨hwLen, hdisp, hcode⟩ :=
    codeAt_pc32_bytes hreal hr (Or.inr rfl) hnotTls
      (off := 0xa3) (len := 5) (by decide) (by decide) (by rw [flushRef_bytes_len]; decide)
      (by decide +kernel) (Or.inl rfl)
  have hpre : (stdoutRefFlushAtom.bytes.drop 0xa3).take (0xa4 - 0xa3) = [0xe8#8] := by decide +kernel
  have hsuf : (stdoutRefFlushAtom.bytes.drop (0xa4 + 4)).take (0xa3 + 5 - (0xa4 + 4)) = [] := by decide +kernel
  have hadd0 : BitVec.ofInt 64 (-4 + (((0xa3 + 5 : Nat) : Int) - ((0xa4 : Nat) : Int))) = 0#64 := by decide
  cases hw : (slice.drop 0xa4).take 4 with
  | nil => simp [hw] at hwLen
  | cons b0 t0 =>
    cases t0 with
    | nil => simp [hw] at hwLen
    | cons b1 t1 =>
      cases t1 with
      | nil => simp [hw] at hwLen
      | cons b2 t2 =>
        cases t2 with
        | nil => simp [hw] at hwLen
        | cons b3 t3 =>
          cases t3 with
          | cons _ _ => simp [hw] at hwLen
          | nil =>
            rw [hw] at hdisp
            have hdisp' : (base + BitVec.ofNat 64 (0xa3 + 5)) +
                (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 =
                pl.codeTargetBase tgt := by
              simpa [base, hadd0] using hdisp
            rw [hpre, hsuf, hw] at hcode
            exact ⟨b0, b1, b2, b3, hdisp', by simpa [base] using hcode⟩

public section

/-- Placement-generic proof of `<&std::io::stdio::Stdout as std::io::Write>::flush` on the
    uncontended fast path (`tid ≠ 0`, `ReentrantLock` unlocked, `RefCell` unborrowed,
    `BufWriter<StdoutRaw>::flush_buf` returns `Ok`). -/
public theorem stdoutRefFlush_fast_fnSpecAt {runCfg : RunCfg}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (stdoutRefPtr stdoutHandlePtr stdoutGlobal tp tid : BitVec 64)
    (qRef qHandle qSelf qTid : Dfrac) (P Q : X86.SepProp)
    (flushStackNeed stackNeed : Nat)
    (hTidNe : tid ≠ 0#64)
    (hFlushStack : flushStackNeed + 32 ≤ stackNeed)
    (hCode : ctx ⊢ CodeAtomLoaded stdoutRefFlushAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hDefId : pl.isUndefWeakTarget (.sym threadCurrentIdSym false) = false)
    (hFlushBuf : FnSpecAt runCfg (pl.atomAddr stdoutFlushBufAtomId) ctx
      (flushBufOkFnSpec (stdoutGlobal + 0x18#64) P Q flushStackNeed (some tp))) :
    FnSpecAt runCfg (pl.atomAddr stdoutRefFlushAtom.id) ctx
      (flushBufOkFnSpec stdoutRefPtr
        (X86.ptsToU64 stdoutRefPtr qRef stdoutHandlePtr ∗
         X86.ptsToU64 stdoutHandlePtr qHandle stdoutGlobal ∗
         X86.ptsToU64 tp qSelf tp ∗
         X86.ptsToU64 (tp + pl.symAddr threadCurrentIdSym) qTid tid ∗
         X86.ptsToU64 stdoutGlobal .full 0#64 ∗
         X86.ptsToU32 (stdoutGlobal + 8#64) .full 0#32 ∗
         X86.ptsToU32 (stdoutGlobal + 0xc#64) .full 0#32 ∗
         X86.ptsToU64 (stdoutGlobal + 0x10#64) .full 0#64 ∗ P)
        (X86.ptsToU64 stdoutRefPtr qRef stdoutHandlePtr ∗
         X86.ptsToU64 stdoutHandlePtr qHandle stdoutGlobal ∗
         X86.ptsToU64 tp qSelf tp ∗
         X86.ptsToU64 (tp + pl.symAddr threadCurrentIdSym) qTid tid ∗
         X86.ptsToU64 stdoutGlobal .full 0#64 ∗
         X86.ptsToU32 (stdoutGlobal + 8#64) .full 0#32 ∗
         X86.ptsToU32 (stdoutGlobal + 0xc#64) .full 0#32 ∗
         X86.ptsToU64 (stdoutGlobal + 0x10#64) .full 0#64 ∗ Q)
        stackNeed (some tp)) := by
  let base := pl.atomAddr stdoutRefFlushAtom.id
  intro rb0 retAddr capStk hAlign0 hDf0 hCap
  dsimp only [flushBufOkFnSpec, tlsRes] at hCap ⊢
  rw [Helpers.readCallConvArgs_sysv6]; dsimp only
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (ctx ∗ ⌜rb0.readReg64 .rdi = stdoutRefPtr⌝ ∗ _)) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ (X86.Entails.of_eq (X86.pers_dup ctx))) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ hCode)) ?_
  refine X86.Reaches.mono_pre (by sep_perm) ?_
  refine reaches_of_codeAtomLoaded fun slice hReal => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ ⌜rb0.readReg64 .rdi = stdoutRefPtr⌝ ∗ _) ?_
  refine X86.Reaches.pure_left fun hRdi0 => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ X86.stackBytes (rb0.readReg64 .rsp) capStk ∗ _) ?_
  refine reaches_stackBytes_bounds fun hSpLe hCap264 => ?_
  let rsp0 := rb0.readReg64 .rsp
  have hCap24 : 24 ≤ capStk := by omega
  -- Extract TLSGD and plt32(flush_buf)
  obtain ⟨htlsSext, htlsWin, _⟩ :=
    head_tlsgd_extract
      (r1 := { offset := 0x11, kind := .tlsgd, target := .sym threadCurrentIdSym false, addend := -4 })
      (r2 := { offset := 0x19, kind := .plt32, target := .sym "__tls_get_addr" false, addend := -4 })
      (rest := stdoutRefFlushAtom.relocs.drop 2)
      hReal (by rw [flushRef_sort_eq]; decide) rfl rfl (by decide) (by decide) (by decide)
  have hSBase : pl.codeTargetBase (.sym threadCurrentIdSym false) = pl.symAddr threadCurrentIdSym := by
    simp [LinkPlacement.codeTargetBase, LinkPlacement.targetBase, hDefId]
  obtain ⟨b0, b1, b2, b3, hPltDisp, hcodePlt⟩ := flushRef_extract_plt32_a4 hReal
  -- Split stackBytes rsp0 capStk -> 24 B (3 pushes) + rest
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ (frame_split_24 rsp0 hCap24)) ?_
  have hPrologueChunk : X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 0) flushRefPrologueBytes :=
    codeAt_atom_noReloc_eq hReal flushRef_noReloc_prologue
      (by rw [flushRef_bytes_len]; decide) flushRef_prologue_bytes_eq
  have hcodeP (off len : Nat) (sub : List (BitVec 8))
      (hoffP : off + len ≤ flushRefPrologueBytes.length)
      (heqP : (flushRefPrologueBytes.drop off).take len = sub) :
      X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 off) sub :=
    codeAt_chunk_sub hPrologueChunk (Nat.zero_le _) (by simpa using hoffP) (by simpa using heqP)
  have hCheckChunk : X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 0x1d) flushRefCheckBytes :=
    codeAt_atom_noReloc_eq hReal flushRef_noReloc_check
      (by rw [flushRef_bytes_len]; decide) flushRef_check_bytes_eq
  have hcodeC (off len : Nat) (sub : List (BitVec 8))
      (hgeC : 0x1d ≤ off) (hoffC : (off - 0x1d) + len ≤ flushRefCheckBytes.length)
      (heqC : (flushRefCheckBytes.drop (off - 0x1d)).take len = sub) :
      X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 off) sub :=
    codeAt_chunk_sub hCheckChunk hgeC hoffC heqC
  -- 0x00: push rbp (55)
  change X86.Reaches runCfg base _ _
  have hpc0 : base = base + BitVec.ofNat 64 0 := (BitVec.add_zero base).symm
  rw [hpc0]
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ X86.codeAt base slice ∗ X86.regsOwn rb0 ∗ _) ?_
  refine step_push_val (hcodeP 0 1 [0x55#8] (by decide) (by decide))
    (src := .rbp) (val := rb0.readReg64 .rbp) (hNoExt _) (by decide) (by decide) (by decide)
    rfl (rfl : rsp0 - 8#64 = rsp0 - 8#64) rfl (by sep_perm) ?_
  -- 0x01: mov rbp, rsp (48 89 e5)
  refine step_r (hcodeP 1 3 [0x48#8, 0x89#8, 0xe5#8] (by decide) (by decide))
    (step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x01#64)
      (bs := [0x48#8, 0x89#8, 0xe5#8]) (dst := .rbp) (src := .rsp)
      (hNoExt _) (by decide) (by decide) (by decide))
    ?_
  -- 0x04: push r14 (41 56)
  refine step_push_val (hcodeP 4 2 [0x41#8, 0x56#8] (by decide) (by decide))
    (src := .r14) (val := rb0.readReg64 .r14) (hNoExt _) (by decide) (by decide) (by decide)
    (by simp only [↓readReg64_writeReg64_self, ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true])
    (bv64_sub_sub rsp0 8#64 8#64 16#64 (by decide))
    (by simp only [↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true])
    (by sep_perm) ?_
  -- 0x06: push rbx (53)
  refine step_push_val (hcodeP 6 1 [0x53#8] (by decide) (by decide))
    (src := .rbx) (val := rb0.readReg64 .rbx) (hNoExt _) (by decide) (by decide) (by decide)
    (by simp only [↓readReg64_writeReg64_self])
    (bv64_sub_sub rsp0 16#64 8#64 24#64 (by decide))
    (by simp only [↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true])
    (by sep_perm) ?_
  -- 0x07: mov rax, [rdi] (48 8b 07)
  refine step_load64_val (hcodeP 7 3 [0x48#8, 0x8b#8, 0x07#8] (by decide) (by decide))
    (dst := .rax) (baseReg := .rdi) (disp := 0#64) (addr := stdoutRefPtr) (v := stdoutHandlePtr) (q := qRef)
    (hNoExt _) (by decide) (by decide) (by decide)
    (by simp only [↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hRdi0, BitVec.add_zero])
    (by sep_perm) ?_
  -- 0x0a: mov rbx, [rax] (48 8b 18)
  refine step_load64_val (hcodeP 0xa 3 [0x48#8, 0x8b#8, 0x18#8] (by decide) (by decide))
    (dst := .rbx) (baseReg := .rax) (disp := 0#64) (addr := stdoutHandlePtr) (v := stdoutGlobal) (q := qHandle)
    (hNoExt _) (by decide) (by decide) (by decide)
    (by simp only [↓readReg64_writeReg64_self, BitVec.add_zero])
    (by sep_perm) ?_
  -- 0x0d..0x1d: TLSGD 16 bytes
  have hcodeTls : X86.codeAt base slice ⊢
      X86.codeAt (base + BitVec.ofNat 64 0x0d)
        (X86.Obj.tlsGdLe16Bytes (X86.Obj.relocWord32 .tlsgd 0#64
          (pl.codeTargetBase (.sym threadCurrentIdSym false)) (-4))) := by
    have hsub := codeAt_atom_subslice hReal (off := 0x0d) (len := 16) (by rw [flushRef_bytes_len]; decide)
    change X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 0x0d) ((slice.drop (0x11 - 4)).take 16) at hsub
    rwa [htlsWin] at hsub
  refine step_tlsgd_le16_val (tp := tp) (qSelf := qSelf) hcodeTls hNoExt (by simpa [hSBase] using htlsSext) (by sep_perm) (by sep_perm) ?_
  refine step_rb_let fun rbA hrbA => ?_
  have hRspA : rbA.readReg64 .rsp = rsp0 - 24#64 := by
    rw [hrbA]; simp only [↓readReg64_writeReg64_self, ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
  have hRaxA : rbA.readReg64 .rax = tp + pl.symAddr threadCurrentIdSym := by
    rw [hrbA]; simp only [↓readReg64_writeReg64_self]
  have hRbxA : rbA.readReg64 .rbx = stdoutGlobal := by
    rw [hrbA]; simp only [↓readReg64_writeReg64_self, ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
  have hR12A : rbA.readReg64 .r12 = rb0.readReg64 .r12 := by
    rw [hrbA]; simp only [↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
  have hR13A : rbA.readReg64 .r13 = rb0.readReg64 .r13 := by
    rw [hrbA]; simp only [↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
  have hR15A : rbA.readReg64 .r15 = rb0.readReg64 .r15 := by
    rw [hrbA]; simp only [↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
  have hDfA : rbA.rflags.df = false := by
    rw [hrbA]; simp only [↓rflags_writeReg64, hDf0]
  clear hrbA
  -- 0x1d: mov r14, [rax] (4c 8b 30)
  refine step_load64_val (hcodeC 0x1d 3 [0x4c#8, 0x8b#8, 0x30#8] (by decide) (by decide) (by decide))
    (dst := .r14) (baseReg := .rax) (disp := 0#64) (addr := tp + pl.symAddr threadCurrentIdSym) (v := tid) (q := qTid)
    (hNoExt _) (by decide) (by decide) (by decide)
    (by rw [hRaxA, BitVec.add_zero])
    (by sep_perm) ?_
  -- 0x20: test r14, r14 (4d 85 f6)
  refine step_test64_self_r (hcodeC 0x20 3 [0x4d#8, 0x85#8, 0xf6#8] (by decide) (by decide) (by decide))
    (r := .r14) (hNoExt _) (by decide) (by decide) (by decide)
    fun rbT hZfT hRegT hDfT => ?_
  -- 0x23: je 0x40 (74 1b) -- not taken since tid ≠ 0
  refine step_r_to (base + 0x25#64) (hcodeC 0x23 2 [0x74#8, 0x1b#8] (by decide) (by decide) (by decide))
    (step_jcc_rel (cfg := runCfg) (pc := base + 0x23#64) (disp := 0x1b#64)
      (bs := [0x74#8, 0x1b#8]) (cc := .e) (hNoExt _) (by decide) (by decide) (by decide))
    (by
      simp only [List.length_cons, List.length_nil, X86.evalCond, hZfT, ↓readReg64_writeReg64_self,
        hTidNe, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact bv64_add2_eq base 0x23#64 2#64 0x25#64 (by decide)) ?_
  -- 0x25: mov rax, [rbx] (48 8b 03)
  refine step_load64_val (hcodeC 0x25 3 [0x48#8, 0x8b#8, 0x03#8] (by decide) (by decide) (by decide))
    (dst := .rax) (baseReg := .rbx) (disp := 0#64) (addr := stdoutGlobal) (v := 0#64) (q := .full)
    (hNoExt _) (by decide) (by decide) (by decide)
    (by rw [hRegT .rbx]; simp only [↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hRbxA, BitVec.add_zero])
    (by sep_perm) ?_
  -- 0x28: cmp r14, rax (49 39 c6)
  refine step_r (hcodeC 0x28 3 [0x49#8, 0x39#8, 0xc6#8] (by decide) (by decide) (by decide))
    (step_cmp_reg64_reg64 (cfg := runCfg) (pc := base + 0x28#64)
      (bs := [0x49#8, 0x39#8, 0xc6#8]) (r1 := .r14) (r2 := .rax)
      (hNoExt _) (by decide) (by decide) (by decide))
    ?_
  -- 0x2b: jne 0x74 (75 47) -- taken since tid ≠ 0
  refine step_r_to (base + 0x74#64) (hcodeC 0x2b 2 [0x75#8, 0x47#8] (by decide) (by decide) (by decide))
    (step_jcc_rel (cfg := runCfg) (pc := base + 0x2b#64) (disp := 0x47#64)
      (bs := [0x75#8, 0x47#8]) (cc := .ne) (hNoExt _) (by decide) (by decide) (by decide))
    (by
      simp only [List.length_cons, List.length_nil, ↓rflags_setRFlags, ↓readReg64_writeReg64_self,
        ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hRegT,
        evalCond_ne_computeSub_Q64, hTidNe, decide_true, ↓reduceIte]
      exact bv64_add3_eq base 0x2b#64 2#64 0x47#64 0x74#64 (by decide)) ?_
  refine step_rb_let fun rbB hrbB => ?_
  have hRspB : rbB.readReg64 .rsp = rsp0 - 24#64 := by
    rw [hrbB]; simp only [↓readReg64_setRFlags, ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hRegT, hRspA]
  have hRbxB : rbB.readReg64 .rbx = stdoutGlobal := by
    rw [hrbB]; simp only [↓readReg64_setRFlags, ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hRegT, hRbxA]
  have hR14B : rbB.readReg64 .r14 = tid := by
    rw [hrbB]; simp only [↓readReg64_setRFlags, ↓readReg64_writeReg64_self,
      ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hRegT]
  have hR12B : rbB.readReg64 .r12 = rb0.readReg64 .r12 := by
    rw [hrbB]; simp only [↓readReg64_setRFlags, ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hRegT, hR12A]
  have hR13B : rbB.readReg64 .r13 = rb0.readReg64 .r13 := by
    rw [hrbB]; simp only [↓readReg64_setRFlags, ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hRegT, hR13A]
  have hR15B : rbB.readReg64 .r15 = rb0.readReg64 .r15 := by
    rw [hrbB]; simp only [↓readReg64_setRFlags, ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hRegT, hR15A]
  have hDfB : rbB.rflags.df = false := by
    rw [hrbB]; simp only [↓rflags_setRFlags, ↓rflags_writeReg64, computeSub_df, hDfT, hDfA]
  clear hrbB
  have hLockChunk : X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 0x74) flushRefLockBytes :=
    codeAt_atom_noReloc_eq hReal flushRef_noReloc_lock (by rw [flushRef_bytes_len]; decide) flushRef_lock_bytes_eq
  have hcodeL (off len : Nat) (sub : List (BitVec 8))
      (hgeL : 0x74 ≤ off) (hoffL : (off - 0x74) + len ≤ flushRefLockBytes.length)
      (heqL : (flushRefLockBytes.drop (off - 0x74)).take len = sub) :
      X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 off) sub :=
    codeAt_chunk_sub hLockChunk hgeL hoffL heqL
  -- 0x74: mov ecx, 1 (b9 01 00 00 00)
  refine step_r (hcodeL 0x74 5 [0xb9#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8] (by decide) (by decide) (by decide))
    (step_mov_reg32_imm (cfg := runCfg) (pc := base + 0x74#64) (imm := 1#64)
      (bs := [0xb9#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .rcx)
      (hNoExt _) (by decide) (by decide) (by decide))
    ?_
  -- 0x79: xor eax, eax (31 c0)
  refine step_xor32_self_r (hcodeL 0x79 2 [0x31#8, 0xc0#8] (by decide) (by decide) (by decide))
    (r := .rax) (hNoExt _) (by decide) (by decide) (by decide)
    fun rbX hRaxX hNeX hDfX => ?_
  have hRcxX : rbX.readReg64 .rcx = ((1#64 : BitVec 64).truncate 32).zeroExtend 64 := by
    rw [hNeX .rcx (by decide)]; simp only [↓readReg64_writeReg64_self]
  have hRbxX : rbX.readReg64 .rbx = stdoutGlobal := by
    rw [hNeX .rbx (by decide)]; simp only [↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hRbxB]
  have hR14X : rbX.readReg64 .r14 = tid := by
    rw [hNeX .r14 (by decide)]; simp only [↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hR14B]
  have hR12X : rbX.readReg64 .r12 = rb0.readReg64 .r12 := by
    rw [hNeX .r12 (by decide)]; simp only [↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hR12B]
  have hR13X : rbX.readReg64 .r13 = rb0.readReg64 .r13 := by
    rw [hNeX .r13 (by decide)]; simp only [↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hR13B]
  have hR15X : rbX.readReg64 .r15 = rb0.readReg64 .r15 := by
    rw [hNeX .r15 (by decide)]; simp only [↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hR15B]
  have hRspX : rbX.readReg64 .rsp = rsp0 - 24#64 := by
    rw [hNeX .rsp (by decide)]; simp only [↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hRspB]
  have hDfX' : rbX.rflags.df = false := by
    rw [hDfX]; simp only [↓rflags_writeReg64, hDfB]
  -- 0x7b: lock cmpxchg DWORD PTR [rbx+0x8], ecx (f0 0f b1 4b 08)
  refine step_lock_cmpxchg_mem32_eq_val
    (hcodeL 0x7b 5 [0xf0#8, 0x0f#8, 0xb1#8, 0x4b#8, 0x08#8] (by decide) (by decide) (by decide))
    (baseReg := .rbx) (src := .rcx) (disp := 8#64) (addr := stdoutGlobal + 8#64)
    (oldVal := 0#32) (newVal := 1#32)
    (hNoExt _) (by decide) (by decide) (by decide)
    (by rw [hRaxX]; rfl) (by rw [hRbxX]) (by rw [hRcxX]; decide) (by sep_perm) ?_
  refine step_rb_let fun rbCas hrbCas => ?_
  have hCasZf : rbCas.rflags.zf = true := by
    rw [hrbCas]; simp only [↓rflags_setRFlags, X86.computeSub, X86.opSizeMask,
      Bool.false_eq_true, ↓reduceIte, BitVec.sub_zero]; decide
  have hCasDf : rbCas.rflags.df = false := by
    rw [hrbCas]; simp only [↓rflags_setRFlags, computeSub_df, hDfX']
  have hCasReg (r : Reg64) : rbCas.readReg64 r = rbX.readReg64 r := by
    rw [hrbCas]; simp only [↓readReg64_setRFlags]
  clear hrbCas
  have hCasRbx : rbCas.readReg64 .rbx = stdoutGlobal := by rw [hCasReg, hRbxX]
  have hCasR14 : rbCas.readReg64 .r14 = tid := by rw [hCasReg, hR14X]
  have hCasR12 : rbCas.readReg64 .r12 = rb0.readReg64 .r12 := by rw [hCasReg, hR12X]
  have hCasR13 : rbCas.readReg64 .r13 = rb0.readReg64 .r13 := by rw [hCasReg, hR13X]
  have hCasR15 : rbCas.readReg64 .r15 = rb0.readReg64 .r15 := by rw [hCasReg, hR15X]
  have hCasRsp : rbCas.readReg64 .rsp = rsp0 - 24#64 := by rw [hCasReg, hRspX]
  -- 0x80: jne 0x11d (0f 85 97 00 00 00) -- not taken since ZF = true
  refine step_r_to (base + 0x86#64)
    (hcodeL 0x80 6 [0x0f#8, 0x85#8, 0x97#8, 0x00#8, 0x00#8, 0x00#8] (by decide) (by decide) (by decide))
    (step_jcc_rel (cfg := runCfg) (pc := base + 0x80#64) (disp := 0x97#64)
      (bs := [0x0f#8, 0x85#8, 0x97#8, 0x00#8, 0x00#8, 0x00#8]) (cc := .ne)
      (hNoExt _) (by decide) (by decide) (by decide))
    (by simp only [List.length_cons, List.length_nil, X86.evalCond, hCasZf, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte]; exact bv64_add2_eq base 0x80#64 6#64 0x86#64 (by decide)) ?_
  -- 0x86: mov [rbx], r14 (4c 89 33)
  refine step_store64_ptsTo_val (hcodeL 0x86 3 [0x4c#8, 0x89#8, 0x33#8] (by decide) (by decide) (by decide))
    (baseReg := .rbx) (src := .r14) (disp := 0#64) (addr := stdoutGlobal) (val := tid) (vOld := 0#64)
    (hNoExt _) (by decide) (by decide) (by decide)
    (by rw [hCasRbx, BitVec.add_zero]) hCasR14 (by sep_perm) ?_
  -- 0x89: mov DWORD PTR [rbx+0xc], 1 (c7 43 0c 01 00 00 00)
  refine step_store32_imm_ptsTo_val
    (hcodeL 0x89 7 [0xc7#8, 0x43#8, 0x0c#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8] (by decide) (by decide) (by decide))
    (baseReg := .rbx) (disp := 0xc#64) (imm := 1#64) (addr := stdoutGlobal + 0xc#64) (oldV := 0#32) (newV := 1#32)
    (hNoExt _) (by decide) (by decide) (by decide)
    (by rw [hCasRbx]) (by decide) (by sep_perm) ?_
  -- 0x90: cmp QWORD PTR [rbx+0x10], 0 (48 83 7b 10 00)
  refine step_cmp_mem64_imm_val
    (hcodeL 0x90 5 [0x48#8, 0x83#8, 0x7b#8, 0x10#8, 0x00#8] (by decide) (by decide) (by decide))
    (baseReg := .rbx) (disp := 0x10#64) (imm := 0#64) (addr := stdoutGlobal + 0x10#64) (q := .full) (v := 0#64)
    (hNoExt _) (by decide) (by decide) (by decide)
    (by rw [hCasRbx]) (by sep_perm) ?_
  -- 0x95: jne 0xf5 (75 5e) -- not taken since 0 - 0 = 0
  refine step_r_to (base + 0x97#64) (hcodeL 0x95 2 [0x75#8, 0x5e#8] (by decide) (by decide) (by decide))
    (step_jcc_rel (cfg := runCfg) (pc := base + 0x95#64) (disp := 0x5e#64)
      (bs := [0x75#8, 0x5e#8]) (cc := .ne) (hNoExt _) (by decide) (by decide) (by decide))
    (by
      simp only [List.length_cons, List.length_nil, ↓rflags_setRFlags, evalCond_ne_computeSub_Q64,
        ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact bv64_add2_eq base 0x95#64 2#64 0x97#64 (by decide)) ?_
  -- 0x97: mov QWORD PTR [rbx+0x10], -1 (48 c7 43 10 ff ff ff ff)
  refine step_store64_imm_ptsTo_val
    (hcodeL 0x97 8 [0x48#8, 0xc7#8, 0x43#8, 0x10#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8] (by decide) (by decide) (by decide))
    (baseReg := .rbx) (disp := 0x10#64) (imm := 0xffffffffffffffff#64) (addr := stdoutGlobal + 0x10#64) (oldV := 0#64)
    (hNoExt _) (by decide) (by decide) (by decide)
    (by simp only [↓readReg64_setRFlags, hCasRbx]) (by sep_perm) ?_
  -- 0x9f: lea rdi, [rbx+0x18] (48 8d 7b 18)
  refine step_lea_baseDisp_val (hcodeL 0x9f 4 [0x48#8, 0x8d#8, 0x7b#8, 0x18#8] (by decide) (by decide) (by decide))
    (disp := 0x18#64) (val := stdoutGlobal + 0x18#64) (dst := .rdi) (baseReg := .rbx)
    (hNoExt _) (by decide) (by decide) (by decide) (by simp only [↓readReg64_setRFlags, hCasRbx]) ?_
  refine step_rb_let fun rbPre hrbPre => ?_
  have hRspPre : rbPre.readReg64 .rsp = rsp0 - 24#64 := by
    rw [hrbPre]; simp only [↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, ↓readReg64_setRFlags, hCasRsp]
  have hRdiPre : rbPre.readReg64 .rdi = stdoutGlobal + 0x18#64 := by
    rw [hrbPre]; simp only [↓readReg64_writeReg64_self]
  have hRbxPre : rbPre.readReg64 .rbx = stdoutGlobal := by
    rw [hrbPre]; simp only [↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, ↓readReg64_setRFlags, hCasRbx]
  have hR12Pre : rbPre.readReg64 .r12 = rb0.readReg64 .r12 := by
    rw [hrbPre]; simp only [↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, ↓readReg64_setRFlags, hCasR12]
  have hR13Pre : rbPre.readReg64 .r13 = rb0.readReg64 .r13 := by
    rw [hrbPre]; simp only [↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, ↓readReg64_setRFlags, hCasR13]
  have hR15Pre : rbPre.readReg64 .r15 = rb0.readReg64 .r15 := by
    rw [hrbPre]; simp only [↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, ↓readReg64_setRFlags, hCasR15]
  have hDfPre : rbPre.rflags.df = false := by
    rw [hrbPre]; simp only [↓rflags_writeReg64, ↓rflags_setRFlags, computeSub_df, hCasDf]
  clear hrbPre
  -- 0xa3: call rel32(flush_buf) (RELOC @ 0xa4)
  have hAlign24 : X86.rspAligned16 (rsp0 - 24#64) := by
    have h1 := rspAlignedEntry_sub8_aligned16 hAlign0 (by omega)
    have h2 := rspAligned16_sub_aligned16 h1 (k := 16) (by decide) (by
      have h8 : (8#64 : BitVec 64).toNat = 8 := by decide
      have h24 : 24 ≤ rsp0.toNat := by change capStk ≤ rsp0.toNat at hSpLe; omega
      rw [bv64_toNat_sub_of_le (by omega)]; omega)
    have heq : rb0.readReg64 .rsp - 8#64 - 16#64 = rsp0 - 24#64 := bv64_sub8_sub16 rsp0
    rwa [heq] at h2
  have hRspGe8 : 8 ≤ (rsp0 - 24#64).toNat := by
    have h24 : (24#64 : BitVec 64).toNat = 24 := by decide
    have h32 : 32 ≤ rsp0.toNat := by change capStk ≤ rsp0.toNat at hSpLe; omega
    rw [bv64_toNat_sub_of_le (by omega)]; omega
  have hTgtEq : pl.codeTargetBase (.atom stdoutFlushBufAtomId 0) = pl.atomAddr stdoutFlushBufAtomId := by
    simp only [LinkPlacement.codeTargetBase, LinkPlacement.targetBase, LinkPlacement.isUndefWeakTarget,
      Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
  have hCallFlush := step_plt32_call (runCfg := runCfg) (pl := pl) (base := base) (off := 0xa3)
    (tgt := .atom stdoutFlushBufAtomId 0) (b0 := b0) (b1 := b1) (b2 := b2) (b3 := b3)
    (ctx := ctx) (fnSpec := flushBufOkFnSpec (stdoutGlobal + 0x18#64) P Q flushStackNeed (some tp))
    (rb := rbPre) (cap := capStk - 24) hNoExt hPltDisp rfl
    (by rw [hRspPre]; exact hAlign24) (by rw [hRspPre]; exact hRspGe8)
    hDfPre (by dsimp only [flushBufOkFnSpec]; omega) (by rw [hTgtEq]; exact hFlushBuf)
  dsimp only at hCallFlush
  rw [hRspPre] at hCallFlush
  have hFlushPre :
      (X86.codeAt base slice ∗ X86.regsOwn rbPre ∗
       X86.ptsToU64 stdoutRefPtr qRef stdoutHandlePtr ∗
       X86.ptsToU64 stdoutHandlePtr qHandle stdoutGlobal ∗
       X86.ptsToU64 tp qSelf tp ∗
       X86.ptsToU64 (tp + pl.symAddr threadCurrentIdSym) qTid tid ∗
       X86.ptsToU64 stdoutGlobal .full tid ∗
       X86.ptsToU32 (stdoutGlobal + 8#64) .full 1#32 ∗
       X86.ptsToU32 (stdoutGlobal + 0xc#64) .full 1#32 ∗
       X86.ptsToU64 (stdoutGlobal + 0x10#64) .full 0xffffffffffffffff#64 ∗
       X86.retSlot rsp0 retAddr ∗
       X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
       X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r14) ∗
       X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .rbx) ∗
       X86.stackBytes (rsp0 - 24#64) (capStk - 24) ∗
       ctx ∗ X86.fsBaseOwnAt .discarded tp ∗ x86V4Arch.ditInv .erased ∗ P) ⊢
      (X86.codeAt (base + BitVec.ofNat 64 0xa3) [0xe8#8, b0, b1, b2, b3] ∗ ctx ∗ tlsRes (some tp) ∗
       x86V4Arch.ditInv .erased ∗ X86.regsOwn rbPre ∗ X86.stackBytes (rsp0 - 24#64) (capStk - 24) ∗
       (flushBufOkFnSpec (stdoutGlobal + 0x18#64) P Q flushStackNeed (some tp)).spec.pre
         (readCallConvArgs sysv6Cc rbPre)) ∗
      (X86.codeAt base slice ∗ ctx ∗ X86.fsBaseOwnAt .discarded tp ∗
       X86.ptsToU64 stdoutRefPtr qRef stdoutHandlePtr ∗
       X86.ptsToU64 stdoutHandlePtr qHandle stdoutGlobal ∗
       X86.ptsToU64 tp qSelf tp ∗
       X86.ptsToU64 (tp + pl.symAddr threadCurrentIdSym) qTid tid ∗
       X86.ptsToU64 stdoutGlobal .full tid ∗
       X86.ptsToU32 (stdoutGlobal + 8#64) .full 1#32 ∗
       X86.ptsToU32 (stdoutGlobal + 0xc#64) .full 1#32 ∗
       X86.ptsToU64 (stdoutGlobal + 0x10#64) .full 0xffffffffffffffff#64 ∗
       X86.retSlot rsp0 retAddr ∗
       X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
       X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r14) ∗
       X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .rbx)) := by
    dsimp only [flushBufOkFnSpec, tlsRes]
    rw [Helpers.readCallConvArgs_sysv6]; dsimp only
    rw [hRdiPre]
    refine X86.Entails.trans (by sep_perm : _ ⊢ ctx ∗ (X86.codeAt base slice ∗ (X86.fsBaseOwnAt .discarded tp ∗ _))) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.Entails.of_eq (X86.pers_dup ctx))) ?_
    refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ (X86.Entails.of_eq (X86.pers_dup (X86.codeAt base slice))))) ?_
    refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ hcodePlt))) ?_
    refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ (X86.Entails.of_eq (X86.pers_dup (X86.fsBaseOwnAt .discarded tp)))))) ?_
    refine X86.Entails.trans ?_ (X86.sepConj_mono_left _
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
          (X86.pure_sepConj_intro_left rfl X86.Entails.rfl))))))))
    sep_perm
  refine step_call_bind_frame_w5 (hcall := hCallFlush) (X86.Entails.trans (by sep_perm) hFlushPre) ?_
  intro rb1
  dsimp only [flushBufOkFnSpec]
  rw [X86.sepConj_assoc]
  refine X86.Reaches.pure_left fun ⟨hPres1, hRsp1, hDf1⟩ => ?_
  obtain ⟨_, hRbx1', _, hR12_1', hR13_1', _, hR15_1'⟩ := sysvPreserved_callee_regs hPres1
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ ⌜readCallConvRets sysv6Cc rb1 = [.int .w64 0#64]⌝ ∗ _) ?_
  refine X86.Reaches.pure_left fun hRets1 => ?_
  rw [Helpers.readCallConvRets_sysv6] at hRets1
  have hRax1 : rb1.readReg64 .rax = 0#64 := by simpa using hRets1
  have hRbx1 : rb1.readReg64 .rbx = stdoutGlobal := by
    simpa [↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hRbxPre] using hRbx1'
  have hR12_1 : rb1.readReg64 .r12 = rb0.readReg64 .r12 := by
    simpa [↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hR12Pre] using hR12_1'
  have hR13_1 : rb1.readReg64 .r13 = rb0.readReg64 .r13 := by
    simpa [↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hR13Pre] using hR13_1'
  have hR15_1 : rb1.readReg64 .r15 = rb0.readReg64 .r15 := by
    simpa [↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hR15Pre] using hR15_1'
  refine X86.Reaches.mono_pre (by sep_perm)
    (flushRef_unlock_a8 (rb0 := rb0) (rb1 := rb1) (retAddr := retAddr)
      (stdoutGlobal := stdoutGlobal) (tid := tid) (capStk := capStk)
      (F := ctx ∗ X86.fsBaseOwnAt .discarded tp ∗
            X86.ptsToU64 stdoutRefPtr qRef stdoutHandlePtr ∗
            X86.ptsToU64 stdoutHandlePtr qHandle stdoutGlobal ∗
            X86.ptsToU64 tp qSelf tp ∗
            X86.ptsToU64 (tp + pl.symAddr threadCurrentIdSym) qTid tid ∗ Q)
      hNoExt hReal hCap24 hCap264 hDf0 hDf1 hRsp1 hRax1 hRbx1 hR12_1 hR13_1 hR15_1 ?_)
  intro rbOut hpres hrax
  refine finish_fnSpec_post (rb := rb0) (rb' := rbOut) (retAddr := retAddr) (cap := capStk)
    (Drop := X86.codeAt base slice ∗ ctx ∗ X86.fsBaseOwnAt .discarded tp) hpres ?_
  simp only [Helpers.readCallConvRets_sysv6, hrax]
  refine X86.Entails.trans ?_ (X86.sepConj_mono_left _
    (X86.pure_sepConj_intro_left trivial
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _
          (X86.pure_sepConj_intro_left trivial X86.Entails.rfl))))))
  sep_perm

end -- public section

/-! ## 6. `tls`-Polymorphic `<std::io::stdio::Stdout as Write>::{write_all,flush}` Wrappers -/

private theorem stdoutOuter_wrapper_fnSpecAt {runCfg : RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (atom : CodeAtom) (refSym : String)
    (hBytes : atom.bytes =
      [0x55#8, 0x48#8, 0x89#8, 0xe5#8, 0x48#8, 0x83#8, 0xec#8, 0x10#8,
       0x48#8, 0x89#8, 0x7d#8, 0xf8#8, 0x48#8, 0x8d#8, 0x7d#8, 0xf8#8,
       0xff#8, 0x15#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x48#8, 0x83#8,
       0xc4#8, 0x10#8, 0x5d#8, 0xc3#8])
    (hRelocs : atom.relocs = [{ offset := 0x12, kind := .gotpcrel, target := .sym refSym false, addend := -4 }])
    (stdoutHandlePtr : BitVec 64) (extraPre : List Val → Prop)
    (P Q : X86.SepProp) (refStackNeed : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hRefDef : pl.isUndefWeakTarget (.sym refSym false) = false)
    (hRefGot : ctx ⊢ GotSlotFrozen pl (.sym refSym false))
    (hRef : ∀ refSlot : BitVec 64,
      FnSpecAt runCfg (pl.symAddr refSym) ctx
        { cc := sysv6Cc
          stackNeed := refStackNeed
          tls := tls
          spec :=
            { cc := ccSysv6
              pre := fun args =>
                match args with
                | a0 :: tl => ⌜a0 = .int .w64 refSlot ∧ extraPre tl⌝ ∗ X86.ptsToU64 refSlot .full stdoutHandlePtr ∗ P
                | [] => ⌜False⌝
              post := fun _ rets => ⌜rets = [.int .w64 0#64]⌝ ∗ X86.ptsToU64 refSlot .full stdoutHandlePtr ∗ Q } }) :
    FnSpecAt runCfg (pl.atomAddr atom.id) ctx
      { cc := sysv6Cc
        stackNeed := 32 + refStackNeed
        tls := tls
        spec :=
          { cc := ccSysv6
            pre := fun args =>
              match args with
              | a0 :: tl => ⌜a0 = .int .w64 stdoutHandlePtr ∧ extraPre tl⌝ ∗ P
              | [] => ⌜False⌝
            post := fun _ rets => ⌜rets = [.int .w64 0#64]⌝ ∗ Q } } := by
  let base := pl.atomAddr atom.id
  intro rb0 retAddr capStk hAlign0 hDf0 hCap
  dsimp only at hCap
  rw [Helpers.readCallConvArgs_sysv6]; dsimp only
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ (X86.Entails.of_eq (X86.pers_dup ctx))) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ hCode)) ?_
  refine X86.Reaches.mono_pre (by sep_perm) ?_
  refine reaches_of_codeAtomLoaded fun slice hReal => ?_
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ ⌜Val.int .w64 (rb0.readReg64 .rdi) = Val.int .w64 stdoutHandlePtr ∧
         extraPre [Val.int .w64 (rb0.readReg64 .rsi), Val.int .w64 (rb0.readReg64 .rdx),
                   Val.int .w64 (rb0.readReg64 .rcx), Val.int .w64 (rb0.readReg64 .r8),
                   Val.int .w64 (rb0.readReg64 .r9)]⌝ ∗ _) ?_
  refine X86.Reaches.pure_left fun ⟨hRdiVal, hExtra⟩ => ?_
  have hRdi0 : rb0.readReg64 .rdi = stdoutHandlePtr := by injection hRdiVal
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ X86.stackBytes (rb0.readReg64 .rsp) capStk ∗ _) ?_
  refine reaches_stackBytes_bounds fun hSpLe hCap264 => ?_
  let rsp0 := rb0.readReg64 .rsp
  -- Split stackBytes rsp0 capStk -> 24 B (rbp + 16B local) + rest
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ (frame_split_24 rsp0 (by omega))) ?_
  have hSortEq : sortRelocsByOffset atom.relocs = atom.relocs := by rw [hRelocs]; rfl
  have hPw : atom.relocs.Pairwise (fun x y => x.offset < y.offset) := by rw [hRelocs]; simp
  have hNoTls : ∀ r' ∈ atom.relocs, r'.kind ≠ .tlsgd ∧ r'.kind ≠ .tlsld := by rw [hRelocs]; simp
  have hGap3 : ∀ r' ∈ atom.relocs, r'.kind.isGotPcRel = true → 3 ≤ r'.offset := by rw [hRelocs]; simp
  have hGap2 : ∀ r' ∈ atom.relocs, r'.kind.isGotPcRel = true → 2 ≤ r'.offset := by rw [hRelocs]; simp
  have hClear3 : ∀ r1 ∈ atom.relocs, ∀ r2 ∈ atom.relocs, r1.offset < r2.offset →
      r2.kind.isGotPcRel = true → r1.offset + relocWidth r1.kind ≤ r2.offset - 3 := by
    rw [hRelocs]; intro r1 h1 r2 h2 hlt; simp at h1 h2; subst h1; subst h2; omega
  have hClear2 : ∀ r1 ∈ atom.relocs, ∀ r2 ∈ atom.relocs, r1.offset < r2.offset →
      r2.kind.isGotPcRel = true → r1.offset + relocWidth r1.kind ≤ r2.offset - 2 := by
    rw [hRelocs]; intro r1 h1 r2 h2 hlt; simp at h1 h2; subst h1; subst h2; omega
  have hcode (off len : Nat) (sub : List (BitVec 8))
      (hno : sliceHasNoReloc atom.relocs off len = true)
      (hoff : off + len ≤ atom.bytes.length)
      (heq : (atom.bytes.drop off).take len = sub) :
      X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 off) sub :=
    codeAt_atom_noReloc_eq hReal hno hoff heq
  -- 0x00: push rbp (55)
  change X86.Reaches runCfg base _ _
  have hpc0 : base = base + BitVec.ofNat 64 0 := (BitVec.add_zero base).symm
  rw [hpc0]
  have hnoR (off len : Nat) (h1 : off + len ≤ 0xf ∨ 0x16 ≤ off) :
      sliceHasNoReloc atom.relocs off len = true := by
    rw [hRelocs]
    simp only [sliceHasNoReloc, List.all_cons, List.all_nil, Bool.and_true, relocSpanStart,
      relocSpanEnd, relocWidth, X86.Obj.RelocKind.isGotPcRel, ↓reduceIte,
      decide_eq_true_eq]
    omega
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ X86.codeAt base slice ∗ X86.regsOwn rb0 ∗ _) ?_
  refine step_push_val (hcode 0 1 [0x55#8] (hnoR 0 1 (by omega)) (by rw [hBytes]; decide) (by rw [hBytes]; decide))
    (src := .rbp) (val := rb0.readReg64 .rbp) (hNoExt _) (by decide) (by decide) (by decide)
    rfl (rfl : rsp0 - 8#64 = rsp0 - 8#64) rfl (by sep_perm) ?_
  -- 0x01: mov rbp, rsp (48 89 e5)
  refine step_r (hcode 1 3 [0x48#8, 0x89#8, 0xe5#8] (hnoR 1 3 (by omega)) (by rw [hBytes]; decide) (by rw [hBytes]; decide))
    (step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x01#64)
      (bs := [0x48#8, 0x89#8, 0xe5#8]) (dst := .rbp) (src := .rsp)
      (hNoExt _) (by decide) (by decide) (by decide))
    ?_
  -- 0x04: sub rsp, 0x10 (48 83 ec 10)
  refine step_r (hcode 4 4 [0x48#8, 0x83#8, 0xec#8, 0x10#8] (hnoR 4 4 (by omega)) (by rw [hBytes]; decide) (by rw [hBytes]; decide))
    (step_sub_reg64_imm (cfg := runCfg) (pc := base + 0x04#64) (imm := 0x10#64)
      (bs := [0x48#8, 0x83#8, 0xec#8, 0x10#8]) (r := .rsp)
      (hNoExt _) (by decide) (by decide) (by decide))
    ?_
  -- 0x08: mov [rbp-8], rdi (48 89 7d f8)
  have hSlot : rsp0 - 8#64 + 0xfffffffffffffff8#64 = rsp0 - 16#64 := bv64_sub_add rsp0 8#64 0xfffffffffffffff8#64 16#64 rfl
  refine step_store64_uninit_val
    (hcode 8 4 [0x48#8, 0x89#8, 0x7d#8, 0xf8#8] (hnoR 8 4 (by omega)) (by rw [hBytes]; decide) (by rw [hBytes]; decide))
    (baseReg := .rbp) (src := .rdi) (disp := 0xfffffffffffffff8#64) (addr := rsp0 - 16#64) (val := stdoutHandlePtr)
    (hNoExt _) (by decide) (by decide) (by decide)
    (by simp only [↓readReg64_setRFlags, ↓readReg64_writeReg64_self,
          ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hSlot])
    (by simp only [↓readReg64_setRFlags, ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hRdi0])
    (by sep_perm) ?_
  -- 0x0c: lea rdi, [rbp-8] (48 8d 7d f8) -- pre-GOT before reloc at 0x12!
  have hcodec : X86.codeAt base slice ⊢ X86.codeAt (base + 0x0c#64) [0x48#8, 0x8d#8, 0x7d#8, 0xf8#8] :=
    codeAt_atom_pre_got_eq hReal (off := 0x0c) (len := 4)
      (r := { offset := 0x12, kind := .gotpcrel, target := .sym refSym false, addend := -4 })
      (a2 := 0x15#8) (by decide) rfl (by simp)
      (hnoR 0x0c 3 (by omega))
      (by rw [hBytes]; decide) (by rw [hSortEq]; exact hPw) (by rw [hSortEq]; exact hNoTls)
      (by rw [hSortEq]; exact hGap3) (by rw [hSortEq]; exact hClear3)
      (by rw [hSortEq, hRelocs]; simp) rfl (Or.inl rfl) (by rw [hBytes]; rfl)
      (by rw [hBytes]; decide)
  refine step_r hcodec
    (step_lea_baseDisp (cfg := runCfg) (pc := base + 0x0c#64) (disp := 0xfffffffffffffff8#64)
      (bs := [0x48#8, 0x8d#8, 0x7d#8, 0xf8#8]) (dst := .rdi) (base := .rbp)
      (hNoExt _) (by decide) (by decide) (by decide))
    ?_
  refine step_rb_let fun rbPre hrbPre => ?_
  have h24 : rsp0 - 8#64 - 0x10#64 = rsp0 - 24#64 := bv64_sub8_sub16 rsp0
  have hRspPre : rbPre.readReg64 .rsp = rsp0 - 24#64 := by
    rw [hrbPre]; simp only [↓readReg64_writeReg64_of_ne, ↓readReg64_setRFlags, ↓readReg64_writeReg64_self,
      ne_eq, reduceCtorEq, not_false_eq_true, h24]
  have hRdiPre : rbPre.readReg64 .rdi = rsp0 - 16#64 := by
    rw [hrbPre]; simp only [↓readReg64_writeReg64_self, ↓readReg64_setRFlags,
      ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hSlot]
  have hTailPre :
      [Val.int .w64 (rbPre.readReg64 .rsi), Val.int .w64 (rbPre.readReg64 .rdx),
       Val.int .w64 (rbPre.readReg64 .rcx), Val.int .w64 (rbPre.readReg64 .r8),
       Val.int .w64 (rbPre.readReg64 .r9)] =
      [Val.int .w64 (rb0.readReg64 .rsi), Val.int .w64 (rb0.readReg64 .rdx),
       Val.int .w64 (rb0.readReg64 .rcx), Val.int .w64 (rb0.readReg64 .r8),
       Val.int .w64 (rb0.readReg64 .r9)] := by
    rw [hrbPre]; simp only [↓readReg64_writeReg64_of_ne, ↓readReg64_setRFlags, ne_eq, reduceCtorEq, not_false_eq_true]
  have hRbxPre : rbPre.readReg64 .rbx = rb0.readReg64 .rbx := by
    rw [hrbPre]; simp only [↓readReg64_writeReg64_of_ne, ↓readReg64_setRFlags, ne_eq, reduceCtorEq, not_false_eq_true]
  have hR12Pre : rbPre.readReg64 .r12 = rb0.readReg64 .r12 := by
    rw [hrbPre]; simp only [↓readReg64_writeReg64_of_ne, ↓readReg64_setRFlags, ne_eq, reduceCtorEq, not_false_eq_true]
  have hR13Pre : rbPre.readReg64 .r13 = rb0.readReg64 .r13 := by
    rw [hrbPre]; simp only [↓readReg64_writeReg64_of_ne, ↓readReg64_setRFlags, ne_eq, reduceCtorEq, not_false_eq_true]
  have hR14Pre : rbPre.readReg64 .r14 = rb0.readReg64 .r14 := by
    rw [hrbPre]; simp only [↓readReg64_writeReg64_of_ne, ↓readReg64_setRFlags, ne_eq, reduceCtorEq, not_false_eq_true]
  have hR15Pre : rbPre.readReg64 .r15 = rb0.readReg64 .r15 := by
    rw [hrbPre]; simp only [↓readReg64_writeReg64_of_ne, ↓readReg64_setRFlags, ne_eq, reduceCtorEq, not_false_eq_true]
  have hDfPre : rbPre.rflags.df = false := by
    rw [hrbPre]; simp only [↓rflags_writeReg64, ↓rflags_setRFlags, computeSub_df, hDf0]
  clear hrbPre
  -- 0x10: call got(refSym) (RELOC @ 0x12)
  have hAlign24 : X86.rspAligned16 (rsp0 - 24#64) := by
    have h1 := rspAlignedEntry_sub8_aligned16 hAlign0 (by omega)
    have h2 := rspAligned16_sub_aligned16 h1 (k := 16) (by decide) (by
      have h8 : (8#64 : BitVec 64).toNat = 8 := by decide
      have h24' : 24 ≤ rsp0.toNat := by change capStk ≤ rsp0.toNat at hSpLe; omega
      rw [bv64_toNat_sub_of_le (by omega)]; omega)
    have heq : rb0.readReg64 .rsp - 8#64 - 16#64 = rsp0 - 24#64 := bv64_sub8_sub16 rsp0
    rwa [heq] at h2
  have hRspGe8 : 8 ≤ (rsp0 - 24#64).toNat := by
    have h24' : (24#64 : BitVec 64).toNat = 24 := by decide
    have h32 : 32 ≤ rsp0.toNat := by change capStk ≤ rsp0.toNat at hSpLe; omega
    rw [bv64_toNat_sub_of_le (by omega)]; omega
  have hRefSpec : FnSpecAt runCfg (pl.codeTargetBase (.sym refSym false)) ctx
      { cc := sysv6Cc
        stackNeed := refStackNeed
        tls := tls
        spec :=
          { cc := ccSysv6
            pre := fun args =>
              match args with
              | a0 :: tl => ⌜a0 = .int .w64 (rsp0 - 16#64) ∧ extraPre tl⌝ ∗ X86.ptsToU64 (rsp0 - 16#64) .full stdoutHandlePtr ∗ P
              | [] => ⌜False⌝
            post := fun _ rets => ⌜rets = [.int .w64 0#64]⌝ ∗ X86.ptsToU64 (rsp0 - 16#64) .full stdoutHandlePtr ∗ Q } } := by
    simpa [LinkPlacement.codeTargetBase, LinkPlacement.targetBase, hRefDef] using hRef (rsp0 - 16#64)
  have hCallRef := step_got_call_atom_w5 (runCfg := runCfg) (atom := atom)
    (pl := pl) (slice := slice) (ctx := ctx)
    (r := { offset := 0x12, kind := .gotpcrel, target := .sym refSym false, addend := -4 })
    (off := 0x10) (rb := rbPre) (cap := capStk - 24)
    hNoExt hReal hSortEq hPw hNoTls hGap2 hClear2
    (by rw [hRelocs]; simp) rfl rfl rfl
    hRefDef (by rw [hBytes]; decide) (by rw [hBytes]; decide) hRefGot
    rsp_not_in_sysv6Cc_argLocs
    (by rw [hRspPre]; exact hAlign24) (by rw [hRspPre]; exact hRspGe8)
    hDfPre (by dsimp only; omega) hRefSpec
  dsimp only at hCallRef
  rw [hRspPre] at hCallRef
  have hRefPre :
      (X86.codeAt base slice ∗ X86.regsOwn rbPre ∗
       X86.ptsToU64 (rsp0 - 16#64) .full stdoutHandlePtr ∗
       X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
       X86.ptsToUninit (rsp0 - 24#64) 8 ∗
       X86.stackBytes (rsp0 - 24#64) (capStk - 24) ∗
       X86.retSlot rsp0 retAddr ∗
       ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv .erased ∗ P) ⊢
      (X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv .erased ∗
       X86.regsOwn rbPre ∗ X86.stackBytes (rsp0 - 24#64) (capStk - 24) ∗
       (match readCallConvArgs sysv6Cc rbPre with
        | a0 :: tl => ⌜a0 = .int .w64 (rsp0 - 16#64) ∧ extraPre tl⌝ ∗ X86.ptsToU64 (rsp0 - 16#64) .full stdoutHandlePtr ∗ P
        | [] => ⌜False⌝)) ∗
      (X86.codeAt base slice ∗ ctx ∗
       X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
       X86.ptsToUninit (rsp0 - 24#64) 8 ∗
       X86.retSlot rsp0 retAddr) := by
    rw [Helpers.readCallConvArgs_sysv6]; dsimp only
    rw [hRdiPre, hTailPre]
    refine X86.Entails.trans (by sep_perm : _ ⊢ ctx ∗ (X86.codeAt base slice ∗ _)) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.Entails.of_eq (X86.pers_dup ctx))) ?_
    refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ (X86.Entails.of_eq (X86.pers_dup (X86.codeAt base slice))))) ?_
    refine X86.Entails.trans ?_ (X86.sepConj_mono_left _
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
          (X86.pure_sepConj_intro_left ⟨rfl, hExtra⟩ X86.Entails.rfl))))))))
    sep_perm
  refine step_call_bind_frame_w5 (hcall := hCallRef) (X86.Entails.trans (by sep_perm) hRefPre) ?_
  intro rb1
  rw [X86.sepConj_assoc]
  refine X86.Reaches.pure_left fun ⟨hRsp1, hPres1⟩ => ?_
  obtain ⟨hDf1', hRbx1', _, hR12_1', hR13_1', hR14_1', hR15_1'⟩ := sysvPreserved_callee_regs hPres1
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ ⌜readCallConvRets sysv6Cc rb1 = [.int .w64 0#64]⌝ ∗ _) ?_
  refine X86.Reaches.pure_left fun hRets1 => ?_
  have hDf1 : rb1.rflags.df = false := by simpa [↓rflags_writeReg64, hDfPre] using hDf1'
  rw [Helpers.readCallConvRets_sysv6] at hRets1
  have hRax1 : rb1.readReg64 .rax = 0#64 := by simpa using hRets1
  have hRbx1 : rb1.readReg64 .rbx = rb0.readReg64 .rbx := by
    simpa [↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hRbxPre] using hRbx1'
  have hR12_1 : rb1.readReg64 .r12 = rb0.readReg64 .r12 := by
    simpa [↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hR12Pre] using hR12_1'
  have hR13_1 : rb1.readReg64 .r13 = rb0.readReg64 .r13 := by
    simpa [↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hR13Pre] using hR13_1'
  have hR14_1 : rb1.readReg64 .r14 = rb0.readReg64 .r14 := by
    simpa [↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hR14Pre] using hR14_1'
  have hR15_1 : rb1.readReg64 .r15 = rb0.readReg64 .r15 := by
    simpa [↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hR15Pre] using hR15_1'
  -- 0x16: add rsp, 0x10 (48 83 c4 10)
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ X86.codeAt base slice ∗ X86.regsOwn rb1 ∗ _) ?_
  refine step_r (hcode 0x16 4 [0x48#8, 0x83#8, 0xc4#8, 0x10#8] (hnoR 0x16 4 (by omega)) (by rw [hBytes]; decide) (by rw [hBytes]; decide))
    (step_add_reg64_imm (cfg := runCfg) (pc := base + 0x16#64) (imm := 0x10#64)
      (bs := [0x48#8, 0x83#8, 0xc4#8, 0x10#8]) (r := .rsp)
      (hNoExt _) (by decide) (by decide) (by decide))
    ?_
  -- 0x1a: pop rbp (5d)
  refine step_pop_val (off := 0x1a)
    (hcode 0x1a 1 [0x5d#8] (hnoR 0x1a 1 (by omega)) (by rw [hBytes]; decide) (by rw [hBytes]; decide))
    (hNoExt _) (by decide) (by decide) (by decide) (dst := .rbp) (q := .full) (v := rb0.readReg64 .rbp)
    (by simp only [↓readReg64_setRFlags, ↓readReg64_writeReg64_self, hRsp1]
        exact bv64_sub_add rsp0 24#64 0x10#64 8#64 rfl)
    (bv64_sub_add_cancel rsp0 8#64) (by sep_perm) ?_
  -- 0x1b: ret (c3)
  refine step_ret_val (off := 0x1b)
    (hcode 0x1b 1 [0xc3#8] (hnoR 0x1b 1 (by omega)) (by rw [hBytes]; decide) (by rw [hBytes]; decide))
    (rsp0 := rsp0) (retAddr := retAddr) (hNoExt _)
    (by simp only [↓readReg64_writeReg64_self, ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true])
    (by sep_perm) ?_
  refine step_rb_let fun rbOut hrbOut => ?_
  have hpres : SysvPreserved sysv6Cc rb0 rbOut := by
    rw [hrbOut]
    refine sysvPreserved_of_same_calleeSaved ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp only [↓readReg64_writeReg64_self, rsp0]
    · simp only [↓rflags_writeReg64, ↓rflags_setRFlags, computeAdd_df, hDf1, hDf0]
    · simp only [↓readReg64_writeReg64_of_ne, ↓readReg64_setRFlags, ne_eq, reduceCtorEq, not_false_eq_true, hRbx1]
    · simp only [↓readReg64_writeReg64_self, ↓readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
    · simp only [↓readReg64_writeReg64_of_ne, ↓readReg64_setRFlags, ne_eq, reduceCtorEq, not_false_eq_true, hR12_1]
    · simp only [↓readReg64_writeReg64_of_ne, ↓readReg64_setRFlags, ne_eq, reduceCtorEq, not_false_eq_true, hR13_1]
    · simp only [↓readReg64_writeReg64_of_ne, ↓readReg64_setRFlags, ne_eq, reduceCtorEq, not_false_eq_true, hR14_1]
    · simp only [↓readReg64_writeReg64_of_ne, ↓readReg64_setRFlags, ne_eq, reduceCtorEq, not_false_eq_true, hR15_1]
  have hRaxOut : rbOut.readReg64 .rax = 0#64 := by
    rw [hrbOut]; simp only [↓readReg64_writeReg64_of_ne, ↓readReg64_setRFlags, ne_eq, reduceCtorEq, not_false_eq_true, hRax1]
  clear hrbOut
  -- Rejoin stack
  have hrejoin :
      (X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
       X86.ptsToU64 (rsp0 - 16#64) .full stdoutHandlePtr ∗
       X86.ptsToUninit (rsp0 - 24#64) 8 ∗
       X86.stackBytes (rsp0 - 24#64) (capStk - 24)) ⊢ |==> X86.stackBytes rsp0 capStk := by
    have h2 : (X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
        X86.ptsToU64 (rsp0 - 16#64) .full stdoutHandlePtr) ⊢
        |==> (X86.ptsToUninit (rsp0 - 8#64) 8 ∗ X86.ptsToUninit (rsp0 - 16#64) 8) :=
      bupd_sepConj_lsd (ptsToU64_to_uninit _ _) (ptsToU64_to_uninit _ _)
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
           X86.ptsToU64 (rsp0 - 16#64) .full stdoutHandlePtr) ∗
          (X86.ptsToUninit (rsp0 - 24#64) 8 ∗ X86.stackBytes (rsp0 - 24#64) (capStk - 24))) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ h2) ?_
    refine X86.Entails.trans (X86.bupd_frame_r _ _) ?_
    refine X86.bupd_mono ?_
    exact X86.Entails.trans (by sep_perm) (frame_join_24 rsp0 (by omega) hCap264)
  refine step_bupd_sub (by sep_perm) hrejoin ?_
  refine reaches_done ?_
  refine finish_fnSpec_post (rb := rb0) (rb' := rbOut) (retAddr := retAddr) (cap := capStk)
    (Drop := X86.codeAt base slice ∗ ctx) hpres ?_
  simp only [Helpers.readCallConvRets_sysv6, hRaxOut]
  refine X86.Entails.trans ?_ (X86.sepConj_mono_left _
    (X86.pure_sepConj_intro_left trivial
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _
          (X86.pure_sepConj_intro_left trivial X86.Entails.rfl))))))
  sep_perm

public section

/-- `tls`-polymorphic proof of `<std::io::stdio::Stdout as std::io::Write>::write_all`,
    delegating to `<&std::io::stdio::Stdout as std::io::Write>::write_all`. -/
public theorem stdoutWriteAll_tls_fnSpecAt {runCfg : RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (stdoutHandlePtr dataPtr dataLen : BitVec 64) (P Q : X86.SepProp) (refStackNeed : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded stdoutOuterWriteAllAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hRefDef : pl.isUndefWeakTarget (.sym stdoutRefWriteAllSym false) = false)
    (hRefGot : ctx ⊢ GotSlotFrozen pl (.sym stdoutRefWriteAllSym false))
    (hRef : ∀ refSlot : BitVec 64,
      FnSpecAt runCfg (pl.symAddr stdoutRefWriteAllSym) ctx
        (writeAllOkFnSpec refSlot dataPtr dataLen
          (X86.ptsToU64 refSlot .full stdoutHandlePtr ∗ P)
          (X86.ptsToU64 refSlot .full stdoutHandlePtr ∗ Q)
          refStackNeed tls)) :
    FnSpecAt runCfg (pl.atomAddr stdoutOuterWriteAllAtom.id) ctx
      (writeAllOkFnSpec stdoutHandlePtr dataPtr dataLen P Q (32 + refStackNeed) tls) := by
  have h := stdoutOuter_wrapper_fnSpecAt (runCfg := runCfg) (tls := tls) (pl := pl) (ctx := ctx)
    stdoutOuterWriteAllAtom stdoutRefWriteAllSym rfl rfl stdoutHandlePtr
    (fun tl => match tl with | [.int .w64 a1, .int .w64 a2, _, _, _] => a1 = dataPtr ∧ a2 = dataLen | _ => False)
    P Q refStackNeed hCode hNoExt hRefDef hRefGot (fun refSlot =>
      FnSpec.weaken (s := writeAllOkFnSpec refSlot dataPtr dataLen
        (X86.ptsToU64 refSlot .full stdoutHandlePtr ∗ P)
        (X86.ptsToU64 refSlot .full stdoutHandlePtr ∗ Q) refStackNeed tls)
        (Nat.le_refl _)
        (fun args => by
          match args with
          | [] => exact X86.pure_elim False.elim
          | a0 :: tl =>
            refine X86.pure_sepConj_elim_left fun ⟨ha0, htl⟩ => ?_
            subst ha0
            match tl, htl with
            | [.int .w64 v1, .int .w64 v2, a3, a4, a5], ⟨h1, h2⟩ =>
              dsimp only [writeAllOkFnSpec]
              exact X86.pure_sepConj_intro_left ⟨rfl, h1, h2⟩ X86.Entails.rfl)
        (fun _ _ => X86.Entails.rfl) (hRef refSlot))
  exact FnSpec.weaken
    (s := { cc := sysv6Cc
            stackNeed := 32 + refStackNeed
            tls := tls
            spec :=
              { cc := ccSysv6
                pre := fun args =>
                  match args with
                  | a0 :: tl =>
                    ⌜a0 = .int .w64 stdoutHandlePtr ∧
                      (match tl with | [.int .w64 a1, .int .w64 a2, _, _, _] => a1 = dataPtr ∧ a2 = dataLen | _ => False)⌝ ∗ P
                  | [] => ⌜False⌝
                post := fun _ rets => ⌜rets = [.int .w64 0#64]⌝ ∗ Q } })
    (pre' := (writeAllOkFnSpec stdoutHandlePtr dataPtr dataLen P Q (32 + refStackNeed) tls).spec.pre)
    (post' := (writeAllOkFnSpec stdoutHandlePtr dataPtr dataLen P Q (32 + refStackNeed) tls).spec.post)
    (stackNeed' := 32 + refStackNeed)
    (Nat.le_refl _) (fun args => by
      dsimp only [writeAllOkFnSpec]
      split
      · refine X86.pure_sepConj_elim_left fun ⟨h0, h1, h2⟩ => ?_
        exact X86.pure_sepConj_intro_left ⟨by rw [h0], h1, h2⟩ X86.Entails.rfl
      · exact X86.pure_elim False.elim)
    (fun _ _ => X86.Entails.rfl) h

/-- `tls`-polymorphic proof of `<std::io::stdio::Stdout as std::io::Write>::flush`,
    delegating to `<&std::io::stdio::Stdout as std::io::Write>::flush`. -/
public theorem stdoutFlush_tls_fnSpecAt {runCfg : RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (stdoutHandlePtr : BitVec 64) (P Q : X86.SepProp) (refStackNeed : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded stdoutOuterFlushAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hRefDef : pl.isUndefWeakTarget (.sym stdoutRefFlushSym false) = false)
    (hRefGot : ctx ⊢ GotSlotFrozen pl (.sym stdoutRefFlushSym false))
    (hRef : ∀ refSlot : BitVec 64,
      FnSpecAt runCfg (pl.symAddr stdoutRefFlushSym) ctx
        (flushBufOkFnSpec refSlot
          (X86.ptsToU64 refSlot .full stdoutHandlePtr ∗ P)
          (X86.ptsToU64 refSlot .full stdoutHandlePtr ∗ Q)
          refStackNeed tls)) :
    FnSpecAt runCfg (pl.atomAddr stdoutOuterFlushAtom.id) ctx
      (flushBufOkFnSpec stdoutHandlePtr P Q (32 + refStackNeed) tls) := by
  have h := stdoutOuter_wrapper_fnSpecAt (runCfg := runCfg) (tls := tls) (pl := pl) (ctx := ctx)
    stdoutOuterFlushAtom stdoutRefFlushSym rfl rfl stdoutHandlePtr
    (fun tl => tl.length = 5) P Q refStackNeed hCode hNoExt hRefDef hRefGot (fun refSlot =>
      FnSpec.weaken (s := flushBufOkFnSpec refSlot
        (X86.ptsToU64 refSlot .full stdoutHandlePtr ∗ P)
        (X86.ptsToU64 refSlot .full stdoutHandlePtr ∗ Q) refStackNeed tls)
        (Nat.le_refl _)
        (fun args => by
          match args with
          | [] => exact X86.pure_elim False.elim
          | a0 :: tl =>
            refine X86.pure_sepConj_elim_left fun ⟨ha0, hlen⟩ => ?_
            subst ha0
            match tl, hlen with
            | [a1, a2, a3, a4, a5], _ =>
              dsimp only [flushBufOkFnSpec]
              exact X86.pure_sepConj_intro_left rfl X86.Entails.rfl)
        (fun _ _ => X86.Entails.rfl) (hRef refSlot))
  exact FnSpec.weaken
    (s := { cc := sysv6Cc
            stackNeed := 32 + refStackNeed
            tls := tls
            spec :=
              { cc := ccSysv6
                pre := fun args =>
                  match args with
                  | a0 :: tl => ⌜a0 = .int .w64 stdoutHandlePtr ∧ tl.length = 5⌝ ∗ P
                  | [] => ⌜False⌝
                post := fun _ rets => ⌜rets = [.int .w64 0#64]⌝ ∗ Q } })
    (pre' := (flushBufOkFnSpec stdoutHandlePtr P Q (32 + refStackNeed) tls).spec.pre)
    (post' := (flushBufOkFnSpec stdoutHandlePtr P Q (32 + refStackNeed) tls).spec.post)
    (stackNeed' := 32 + refStackNeed)
    (Nat.le_refl _) (fun args => by
      dsimp only [flushBufOkFnSpec]
      split
      · refine X86.pure_sepConj_elim_left fun h0 => ?_
        exact X86.pure_sepConj_intro_left ⟨by rw [h0], rfl⟩ X86.Entails.rfl
      · exact X86.pure_elim False.elim)
    (fun _ _ => X86.Entails.rfl) h

end -- public section

end VerifiedLibraries.RustStdX86
