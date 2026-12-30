/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import X86.Trusted.Linux.Effects

/-!
# Constant-Time & Execution Effect Trace Parity Check (`X86.Testing.Conformance.CtEffectsCheck`)

Machine-checked conformance check against `X86.Trusted.Linux.Effects` and `AsmCore.Linux.Effects`:
- All 9 `AsmCore.Effect` constructors (`pc`, `branch`, `memRead`, `memWrite`, `nonDit`, `divOp`,
  `varTime`, `svcObs`, `syscall`) are reachable through `X86.Effect` and `stepEffects`.
- Conditional branch `jcc +0` emits `.branch true` vs `.branch false` so fallthrough-targeting
  branches cannot hide secret outcomes.
- `.classicCt` timing distinguishes constant-time integer operations (`add`) from
  variable-latency / operand-leaking instructions (`bsf`, `shl cl`, `rep movsq`, `lock xadd`,
  `rcl`).
- 128-by-64 `div` records upper dividend `RDX` in `.divOp (.q64 rdx) ...`.
- Scalar floating-point (`addsd`) and unmodeled/pointer-blind syscalls (`futex`, `ppoll`, unknown,
  and non-allowlisted `fcntl`/`ioctl` commands) emit `.varTime` and fail closed under `ctTraceEquiv`
  (PER non-reflexivity).
- `linuxSvcEffects` hardens `fcntl`, `ioctl`, `sigaltstack` (`rsp` + 32-bit `ss_flags`),
  `mmap`/`mremap` unused-`a4` masking, and `rt_sigprocmask` `.Signaled`, while `write` erases
  written byte values under `ctTraceEquiv` and preserves them in `syscallTrace`.
-/

namespace X86.Testing.Conformance.CtEffectsCheck

open X86

public def codeBase : BitVec 64 := 0x400000#64
public def bufAddr  : BitVec 64 := 0x100000#64
public def dstAddr  : BitVec 64 := 0x110000#64

public def mkState (code : List (BitVec 8)) (mem : X86.Memory := AsmCore.Mem.empty)
    (regs : RegFile := RegFile.empty) (rflags : RFlags := RFlags.zero)
    (xmms : XmmRegFile := XmmRegFile.empty) (cpu : CpuProfile := .baseline) : State :=
  let mCode : X86.Memory :=
    ⟨fun a =>
      let off := (a - codeBase).toNat
      if h : off < code.length then
        some (some (AsmCore.Perm.rx, AsmCore.VmMeta.defaultMeta), code[off])
      else
        mem.cells a⟩
  { regs, xmms, rip := codeBase, rflags, mem := mCode, cpu, os := default }

private theorem ctTraceEquiv_of_eq {tr₁ tr₂ t : List Effect}
    (h1 : ctTrace? tr₁ = some t) (h2 : ctTrace? tr₂ = some t) :
    ctTraceEquiv tr₁ tr₂ :=
  ⟨t, h1, h2⟩

private theorem not_ctTraceEquiv_of_ne {tr₁ tr₂ : List Effect}
    (hne : ctTrace? tr₁ ≠ ctTrace? tr₂) :
    ¬ ctTraceEquiv tr₁ tr₂ := by
  rintro ⟨t, h1, h2⟩
  exact hne (h1.trans h2.symm)

private theorem not_ctTraceEquiv_of_none {tr₁ tr₂ : List Effect}
    (h1 : ctTrace? tr₁ = none) :
    ¬ ctTraceEquiv tr₁ tr₂ := by
  rintro ⟨t, ht, _⟩
  rw [h1] at ht
  cases ht

/-! ## 1. Constant-time integer ALU `add rax, rbx` (`48 01 D8`) vs fail-closed `rcl rax, 1` (`48 D1 D0`) -/

public theorem ct_add_no_nonDit_and_equiv :
    decode [0x48#8, 0x01#8, 0xD8#8] = some (.alu .add .Q64 (.reg .rax) (.reg .rbx), 3) ∧
    let s1 := mkState [0x48#8, 0x01#8, 0xD8#8] AsmCore.Mem.empty
      { rax := 0x1111#64, rbx := 0x2222#64 } RFlags.zero XmmRegFile.empty
    let s2 := mkState [0x48#8, 0x01#8, 0xD8#8] AsmCore.Mem.empty
      { rax := 0x9999#64, rbx := 0xAAAA#64 } RFlags.zero XmmRegFile.empty
    let tr1 := stepEffects Program.pureMem s1 s1
    let tr2 := stepEffects Program.pureMem s2 s2
    tr1 = [.pc codeBase] ∧
    tr2 = [.pc codeBase] ∧
    ctTraceEquiv tr1 tr2 := by
  refine ⟨by decide, ?_⟩
  intro s1 s2 tr1 tr2
  have h1 : tr1 = [.pc codeBase] := by decide
  have h2 : tr2 = [.pc codeBase] := by decide
  refine ⟨h1, h2, ?_⟩
  exact ctTraceEquiv_of_eq (by rw [h1]; rfl) (by rw [h2]; rfl)

public theorem ct_rcl_emits_varTime_fail_closed :
    decode [0x48#8, 0xD1#8, 0xD0#8] = some (.shift .rcl .Q64 (.reg .rax) .one, 3) ∧
    let s := mkState [0x48#8, 0xD1#8, 0xD0#8] AsmCore.Mem.empty
      { rax := 0x1111#64 } RFlags.zero XmmRegFile.empty
    let tr := stepEffects Program.pureMem s s
    tr = [.pc codeBase, .varTime] ∧
    ctTrace? tr = none ∧
    ¬ ctTraceEquiv tr tr := by
  refine ⟨by decide, ?_⟩
  intro s tr
  have htr : tr = [.pc codeBase, .varTime] := by decide
  have hnone : ctTrace? tr = none := by rw [htr]; rfl
  exact ⟨htr, hnone, not_ctTraceEquiv_of_none hnone⟩

/-! ## 2. Variable-latency `.classicCt` ops emit `.nonDit` (`bsf`, `rep movsq`, `lock xadd`) -/

public theorem ct_nonDit_bsf :
    let s1 := mkState [0x48#8, 0x0F#8, 0xBC#8, 0xC3#8] AsmCore.Mem.empty
      { rbx := 0x18#64 } RFlags.zero XmmRegFile.empty
    let s2 := mkState [0x48#8, 0x0F#8, 0xBC#8, 0xC3#8] AsmCore.Mem.empty
      { rbx := 0x80#64 } RFlags.zero XmmRegFile.empty
    let tr1 := stepEffects Program.pureMem s1 s1
    let tr2 := stepEffects Program.pureMem s2 s2
    tr1 = [.pc codeBase, .nonDit [0x18#64]] ∧
    tr2 = [.pc codeBase, .nonDit [0x80#64]] ∧
    ¬ ctTraceEquiv tr1 tr2 := by
  intro s1 s2 tr1 tr2
  have h1 : tr1 = [.pc codeBase, .nonDit [0x18#64]] := by decide
  have h2 : tr2 = [.pc codeBase, .nonDit [0x80#64]] := by decide
  refine ⟨h1, h2, not_ctTraceEquiv_of_ne ?_⟩
  rw [h1, h2]
  decide

public theorem ct_nonDit_shl_cl :
    decode [0x48#8, 0xD3#8, 0xE0#8] = some (.shift .shl .Q64 (.reg .rax) .cl, 3) ∧
    let s1 := mkState [0x48#8, 0xD3#8, 0xE0#8] AsmCore.Mem.empty
      { rax := 0x1111#64, rcx := 3#64 } RFlags.zero XmmRegFile.empty
    let s2 := mkState [0x48#8, 0xD3#8, 0xE0#8] AsmCore.Mem.empty
      { rax := 0x9999#64, rcx := 3#64 } RFlags.zero XmmRegFile.empty
    let s3 := mkState [0x48#8, 0xD3#8, 0xE0#8] AsmCore.Mem.empty
      { rax := 0x1111#64, rcx := 7#64 } RFlags.zero XmmRegFile.empty
    let tr1 := stepEffects Program.pureMem s1 s1
    let tr2 := stepEffects Program.pureMem s2 s2
    let tr3 := stepEffects Program.pureMem s3 s3
    tr1 = [.pc codeBase, .nonDit [3#64]] ∧
    tr2 = [.pc codeBase, .nonDit [3#64]] ∧
    tr3 = [.pc codeBase, .nonDit [7#64]] ∧
    ctTraceEquiv tr1 tr2 ∧
    ¬ ctTraceEquiv tr1 tr3 := by
  refine ⟨by decide, ?_⟩
  intro s1 s2 s3 tr1 tr2 tr3
  have h1 : tr1 = [.pc codeBase, .nonDit [3#64]] := by decide
  have h2 : tr2 = [.pc codeBase, .nonDit [3#64]] := by decide
  have h3 : tr3 = [.pc codeBase, .nonDit [7#64]] := by decide
  refine ⟨h1, h2, h3, ctTraceEquiv_of_eq (by rw [h1]; rfl) (by rw [h2]; rfl),
    not_ctTraceEquiv_of_ne ?_⟩
  rw [h1, h3]
  decide

public theorem ct_nonDit_rep_movsq :
    let m1 := ((AsmCore.Mem.empty.mapFresh bufAddr 8 AsmCore.Perm.ro).write64 bufAddr 0x11#64).mapFresh
      dstAddr 8 AsmCore.Perm.rw
    let m2 := ((AsmCore.Mem.empty.mapFresh bufAddr 8 AsmCore.Perm.ro).write64 bufAddr 0x22#64).mapFresh
      dstAddr 8 AsmCore.Perm.rw
    let s1 := mkState [0xF3#8, 0x48#8, 0xA5#8] m1
      { rcx := 1#64, rsi := bufAddr, rdi := dstAddr } RFlags.zero XmmRegFile.empty
    let s2 := mkState [0xF3#8, 0x48#8, 0xA5#8] m2
      { rcx := 1#64, rsi := bufAddr, rdi := dstAddr } RFlags.zero XmmRegFile.empty
    let tr1 := stepEffects Program.pureMem s1 s1
    let tr2 := stepEffects Program.pureMem s2 s2
    tr1 = [.pc codeBase, .memRead bufAddr 8, .memWrite dstAddr 8,
           .nonDit [1#64, 0#64, 0x11#64]] ∧
    tr2 = [.pc codeBase, .memRead bufAddr 8, .memWrite dstAddr 8,
           .nonDit [1#64, 0#64, 0x22#64]] ∧
    ¬ ctTraceEquiv tr1 tr2 := by
  intro m1 m2 s1 s2 tr1 tr2
  have h1 : tr1 = [.pc codeBase, .memRead bufAddr 8, .memWrite dstAddr 8,
      .nonDit [1#64, 0#64, 0x11#64]] := by decide
  have h2 : tr2 = [.pc codeBase, .memRead bufAddr 8, .memWrite dstAddr 8,
      .nonDit [1#64, 0#64, 0x22#64]] := by decide
  refine ⟨h1, h2, not_ctTraceEquiv_of_ne ?_⟩
  rw [h1, h2]
  decide

public theorem ct_nonDit_lock_xadd :
    decode [0xF0#8, 0x48#8, 0x0F#8, 0xC1#8, 0x07#8] =
      some (.lockXadd .Q64 { base := some .rdi } (.reg .rax), 5) ∧
    let m := (AsmCore.Mem.empty.mapFresh bufAddr 8 AsmCore.Perm.rw).write64 bufAddr 0x10#64
    let s1 := mkState [0xF0#8, 0x48#8, 0x0F#8, 0xC1#8, 0x07#8] m
      { rdi := bufAddr, rax := 0x01#64 } RFlags.zero XmmRegFile.empty
    let s2 := mkState [0xF0#8, 0x48#8, 0x0F#8, 0xC1#8, 0x07#8] m
      { rdi := bufAddr, rax := 0x02#64 } RFlags.zero XmmRegFile.empty
    let tr1 := stepEffects Program.pureMem s1 s1
    let tr2 := stepEffects Program.pureMem s2 s2
    tr1 = [.pc codeBase, .memRead bufAddr 8, .memWrite bufAddr 8, .nonDit [0x10#64, 0x01#64]] ∧
    tr2 = [.pc codeBase, .memRead bufAddr 8, .memWrite bufAddr 8, .nonDit [0x10#64, 0x02#64]] ∧
    ¬ ctTraceEquiv tr1 tr2 := by
  refine ⟨by decide, ?_⟩
  intro m s1 s2 tr1 tr2
  have h1 : tr1 = [.pc codeBase, .memRead bufAddr 8, .memWrite bufAddr 8,
      .nonDit [0x10#64, 0x01#64]] := by decide
  have h2 : tr2 = [.pc codeBase, .memRead bufAddr 8, .memWrite bufAddr 8,
      .nonDit [0x10#64, 0x02#64]] := by decide
  refine ⟨h1, h2, not_ctTraceEquiv_of_ne ?_⟩
  rw [h1, h2]
  decide

/-! ## 3. `.divOp` captures full 128-bit `RDX:RAX` dividend -/

public theorem ct_div_rdx_changes_ctTrace :
    let s1 := mkState [0x48#8, 0xF7#8, 0xF1#8] AsmCore.Mem.empty
      { rdx := 0#64, rax := 5#64, rcx := 2#64 } RFlags.zero XmmRegFile.empty
    let s2 := mkState [0x48#8, 0xF7#8, 0xF1#8] AsmCore.Mem.empty
      { rdx := 1#64, rax := 5#64, rcx := 2#64 } RFlags.zero XmmRegFile.empty
    let tr1 := stepEffects Program.pureMem s1 s1
    let tr2 := stepEffects Program.pureMem s2 s2
    tr1 = [.pc codeBase, .divOp (.q64 0#64) false 5#64 2#64] ∧
    tr2 = [.pc codeBase, .divOp (.q64 1#64) false 5#64 2#64] ∧
    ctTrace? tr1 ≠ ctTrace? tr2 ∧
    ¬ ctTraceEquiv tr1 tr2 ∧
    ctTraceEquiv tr1 tr1 := by
  intro s1 s2 tr1 tr2
  have h1 : tr1 = [.pc codeBase, .divOp (.q64 0#64) false 5#64 2#64] := by decide
  have h2 : tr2 = [.pc codeBase, .divOp (.q64 1#64) false 5#64 2#64] := by decide
  have hne : ctTrace? tr1 ≠ ctTrace? tr2 := by
    rw [h1, h2]
    decide
  refine ⟨h1, h2, hne, not_ctTraceEquiv_of_ne hne, ?_⟩
  exact ctTraceEquiv_of_eq (by rw [h1]; rfl) (by rw [h1]; rfl)

/-! ## 4. `.varTime` fail-closed PER on scalar FP `addsd xmm0, xmm1` (`F2 0F 58 C1`) -/

public theorem ct_addsd_varTime_fail_closed :
    decode [0xF2#8, 0x0F#8, 0x58#8, 0xC1#8] =
      some (.sseFpBin .add .f64 .xmm0 (.xmm .xmm1), 4) ∧
    let s := mkState [0xF2#8, 0x0F#8, 0x58#8, 0xC1#8] AsmCore.Mem.empty
      RegFile.empty RFlags.zero XmmRegFile.empty
    let tr := stepEffects Program.pureMem s s
    tr = [.pc codeBase, .varTime] ∧
    ctTrace? tr = none ∧
    ¬ ctTraceEquiv tr tr := by
  refine ⟨by decide, ?_⟩
  intro s tr
  have htr : tr = [.pc codeBase, .varTime] := by decide
  have hnone : ctTrace? tr = none := by rw [htr]; rfl
  exact ⟨htr, hnone, not_ctTraceEquiv_of_none hnone⟩

/-! ## 5. `linuxSvcEffects`: `write` payload erasure vs `syscallTrace`, and fail-closed syscalls -/

public theorem ct_linuxSvc_write_erases_payload_but_syscallTrace_distinguishes :
    let payload1 : List (BitVec 8) := [0x41#8, 0x42#8, 0x43#8, 0x44#8]
    let payload2 : List (BitVec 8) := [0x58#8, 0x59#8, 0x5A#8, 0x5B#8]
    let m1 := (AsmCore.Mem.empty.mapFresh bufAddr 4 AsmCore.Perm.ro).writeBytes bufAddr payload1
    let m2 := (AsmCore.Mem.empty.mapFresh bufAddr 4 AsmCore.Perm.ro).writeBytes bufAddr payload2
    let s1 := mkState [0x0F#8, 0x05#8] m1 { rax := 1#64, rdi := 1#64, rsi := bufAddr, rdx := 4#64 }
    let s2 := mkState [0x0F#8, 0x05#8] m2 { rax := 1#64, rdi := 1#64, rsi := bufAddr, rdx := 4#64 }
    let s1' := s1.writeReg64 .rax 4#64
    let s2' := s2.writeReg64 .rax 4#64
    let tr1 := stepEffects Program.pureMem s1 s1'
    let tr2 := stepEffects Program.pureMem s2 s2'
    tr1 = [.pc codeBase, .svcObs 1#64 [1#64, bufAddr, 4#64], .memRead bufAddr 4,
           .syscall (.write 1#32 (some payload1) 4#64)] ∧
    tr2 = [.pc codeBase, .svcObs 1#64 [1#64, bufAddr, 4#64], .memRead bufAddr 4,
           .syscall (.write 1#32 (some payload2) 4#64)] ∧
    ctTraceEquiv tr1 tr2 ∧
    syscallTrace tr1 ≠ syscallTrace tr2 ∧
    memAccessBytes tr1 = 4 := by
  intro payload1 payload2 m1 m2 s1 s2 s1' s2' tr1 tr2
  have h1 : tr1 = [.pc codeBase, .svcObs 1#64 [1#64, bufAddr, 4#64], .memRead bufAddr 4,
      .syscall (.write 1#32 (some payload1) 4#64)] := by decide
  have h2 : tr2 = [.pc codeBase, .svcObs 1#64 [1#64, bufAddr, 4#64], .memRead bufAddr 4,
      .syscall (.write 1#32 (some payload2) 4#64)] := by decide
  refine ⟨h1, h2, ?_, ?_, ?_⟩
  · exact ctTraceEquiv_of_eq (by rw [h1]; rfl) (by rw [h2]; rfl)
  · rw [h1, h2]; decide
  · rw [h1]; rfl

public theorem ct_linuxSvc_futex_ppoll_unknown_fail_closed :
    let sFutex := mkState [0x0F#8, 0x05#8] AsmCore.Mem.empty { rax := 202#64 }
    let sPpoll := mkState [0x0F#8, 0x05#8] AsmCore.Mem.empty { rax := 271#64 }
    let sUnk   := mkState [0x0F#8, 0x05#8] AsmCore.Mem.empty { rax := 999#64 }
    let trFutex := linuxSvcEffects sFutex sFutex
    let trPpoll := linuxSvcEffects sPpoll (sPpoll.writeReg64 .rax 0#64)
    let trUnk   := linuxSvcEffects sUnk (sUnk.writeReg64 .rax (-38#64))
    trFutex = [.varTime] ∧
    trPpoll = [.varTime, .syscall (.ppoll (some []) none 0#64)] ∧
    trUnk = [.varTime, .syscall (.other 999#64 (-38#64))] ∧
    ¬ ctTraceEquiv trFutex trFutex ∧
    ¬ ctTraceEquiv trPpoll trPpoll ∧
    ¬ ctTraceEquiv trUnk trUnk := by
  intro sFutex sPpoll sUnk trFutex trPpoll trUnk
  have hf : trFutex = [.varTime] := rfl
  have hp : trPpoll = [.varTime, .syscall (.ppoll (some []) none 0#64)] := by decide
  have hu : trUnk = [.varTime, .syscall (.other 999#64 (-38#64))] := rfl
  refine ⟨hf, hp, hu, ?_, ?_, ?_⟩
  · exact not_ctTraceEquiv_of_none (by rw [hf]; rfl)
  · exact not_ctTraceEquiv_of_none (by rw [hp]; rfl)
  · exact not_ctTraceEquiv_of_none (by rw [hu]; rfl)

/-! ## 6. Conditional branch `.branch` distinguishes `jcc +0` taken vs not-taken -/

public theorem ct_jcc_zero_emits_branch_taken_vs_not_taken :
    decode [0x74#8, 0x00#8] = some (.jccRel .e 0#64, 2) ∧
    let sTaken := mkState [0x74#8, 0x00#8] AsmCore.Mem.empty RegFile.empty
      { RFlags.zero with zf := true } XmmRegFile.empty
    let sFall := mkState [0x74#8, 0x00#8] AsmCore.Mem.empty RegFile.empty
      { RFlags.zero with zf := false } XmmRegFile.empty
    let tr1 := stepEffects Program.pureMem sTaken sTaken
    let tr2 := stepEffects Program.pureMem sFall sFall
    tr1 = [.pc codeBase, .branch true] ∧
    tr2 = [.pc codeBase, .branch false] ∧
    ctTrace? tr1 ≠ ctTrace? tr2 ∧
    ¬ ctTraceEquiv tr1 tr2 := by
  refine ⟨by decide, ?_⟩
  intro sTaken sFall tr1 tr2
  have h1 : tr1 = [.pc codeBase, .branch true] := by decide
  have h2 : tr2 = [.pc codeBase, .branch false] := by decide
  have hne : ctTrace? tr1 ≠ ctTrace? tr2 := by
    rw [h1, h2]
    decide
  exact ⟨h1, h2, hne, not_ctTraceEquiv_of_ne hne⟩

/-! ## 7. Hardened `linuxSvcEffects` (`fcntl`, `ioctl`, `sigaltstack`, `mmap`/`mremap`, `rt_sigprocmask`) -/

public theorem ct_linuxSvc_fcntl_allowlist_and_fail_closed :
    let sGetFd := mkState [0x0F#8, 0x05#8] AsmCore.Mem.empty { rax := 72#64, rdi := 3#64, rsi := 1#64, rdx := 0#64 }
    let sSetFl := mkState [0x0F#8, 0x05#8] AsmCore.Mem.empty { rax := 72#64, rdi := 3#64, rsi := 4#64, rdx := 0#64 }
    let trGetFd := linuxSvcEffects sGetFd (sGetFd.writeReg64 .rax 0#64)
    let trSetFl := linuxSvcEffects sSetFl (sSetFl.writeReg64 .rax 0#64)
    trGetFd = [.svcObs 72#64 [3#64, 1#64, 0#64], .syscall (.other 72#64 0#64)] ∧
    trSetFl = [.varTime, .syscall (.other 72#64 0#64)] ∧
    ctTraceEquiv trGetFd trGetFd ∧
    ¬ ctTraceEquiv trSetFl trSetFl := by
  intro sGetFd sSetFl trGetFd trSetFl
  have hg : trGetFd = [.svcObs 72#64 [3#64, 1#64, 0#64], .syscall (.other 72#64 0#64)] := rfl
  have hs : trSetFl = [.varTime, .syscall (.other 72#64 0#64)] := rfl
  refine ⟨hg, hs, ?_, ?_⟩
  · exact ctTraceEquiv_of_eq (by rw [hg]; rfl) (by rw [hg]; rfl)
  · exact not_ctTraceEquiv_of_none (by rw [hs]; rfl)

public theorem ct_linuxSvc_ioctl_allowlist_and_fail_closed :
    let sFionread := mkState [0x0F#8, 0x05#8] AsmCore.Mem.empty
      { rax := 16#64, rdi := 0#64, rsi := 0x541B#64, rdx := dstAddr }
    let sTcgetsOk := mkState [0x0F#8, 0x05#8] AsmCore.Mem.empty
      { rax := 16#64, rdi := 1#64, rsi := 0x5401#64, rdx := dstAddr }
    let sTtyFail := mkState [0x0F#8, 0x05#8] AsmCore.Mem.empty
      { rax := 16#64, rdi := 1#64, rsi := 0x5402#64, rdx := dstAddr }
    let sTtyOk := mkState [0x0F#8, 0x05#8] AsmCore.Mem.empty
      { rax := 16#64, rdi := 1#64, rsi := 0x5402#64, rdx := dstAddr }
    let trFionread := linuxSvcEffects sFionread (sFionread.writeReg64 .rax 0#64)
    let trTcgetsOk := linuxSvcEffects sTcgetsOk (sTcgetsOk.writeReg64 .rax 0#64)
    let trTtyFail := linuxSvcEffects sTtyFail (sTtyFail.writeReg64 .rax (-25#64))
    let trTtyOk := linuxSvcEffects sTtyOk (sTtyOk.writeReg64 .rax 0#64)
    trFionread = [.svcObs 16#64 [0#64, 0x541B#64, dstAddr], .memWrite dstAddr 4,
                  .syscall (.other 16#64 0#64)] ∧
    trTcgetsOk = [.svcObs 16#64 [1#64, 0x5401#64, dstAddr], .memWrite dstAddr 36,
                  .syscall (.other 16#64 0#64)] ∧
    trTtyFail = [.svcObs 16#64 [1#64, 0x5402#64, dstAddr], .syscall (.other 16#64 (-25#64))] ∧
    trTtyOk = [.varTime, .syscall (.other 16#64 0#64)] ∧
    ctTraceEquiv trFionread trFionread ∧
    ctTraceEquiv trTcgetsOk trTcgetsOk ∧
    ctTraceEquiv trTtyFail trTtyFail ∧
    ¬ ctTraceEquiv trTtyOk trTtyOk := by
  intro sFionread sTcgetsOk sTtyFail sTtyOk trFionread trTcgetsOk trTtyFail trTtyOk
  have hf : trFionread = [.svcObs 16#64 [0#64, 0x541B#64, dstAddr], .memWrite dstAddr 4,
      .syscall (.other 16#64 0#64)] := rfl
  have htc : trTcgetsOk = [.svcObs 16#64 [1#64, 0x5401#64, dstAddr], .memWrite dstAddr 36,
      .syscall (.other 16#64 0#64)] := by decide
  have htf : trTtyFail = [.svcObs 16#64 [1#64, 0x5402#64, dstAddr],
      .syscall (.other 16#64 (-25#64))] := by decide
  have hto : trTtyOk = [.varTime, .syscall (.other 16#64 0#64)] := by decide
  refine ⟨hf, htc, htf, hto, ?_, ?_, ?_, ?_⟩
  · exact ctTraceEquiv_of_eq (by rw [hf]; rfl) (by rw [hf]; rfl)
  · exact ctTraceEquiv_of_eq (by rw [htc]; rfl) (by rw [htc]; rfl)
  · exact ctTraceEquiv_of_eq (by rw [htf]; rfl) (by rw [htf]; rfl)
  · exact not_ctTraceEquiv_of_none (by rw [hto]; rfl)

public theorem ct_linuxSvc_sigaltstack_rsp_and_32bit_ssFlags :
    let m1 := (((AsmCore.Mem.empty.mapFresh bufAddr 24 AsmCore.Perm.rw).write64 bufAddr 0x200000#64).write64
      (bufAddr + 8#64) 0x0000000000000002#64).write64 (bufAddr + 16#64) 0x4000#64
    let m2 := (((AsmCore.Mem.empty.mapFresh bufAddr 24 AsmCore.Perm.rw).write64 bufAddr 0x200000#64).write64
      (bufAddr + 8#64) 0xDEADBEEF00000002#64).write64 (bufAddr + 16#64) 0x4000#64
    let s1 := mkState [0x0F#8, 0x05#8] m1 { rax := 131#64, rdi := bufAddr, rsi := 0#64, rsp := 0x700000#64 }
    let s2 := mkState [0x0F#8, 0x05#8] m2 { rax := 131#64, rdi := bufAddr, rsi := 0#64, rsp := 0x700000#64 }
    let s3 := mkState [0x0F#8, 0x05#8] m1 { rax := 131#64, rdi := bufAddr, rsi := 0#64, rsp := 0x700010#64 }
    let tr1 := linuxSvcEffects s1 (s1.writeReg64 .rax 0#64)
    let tr2 := linuxSvcEffects s2 (s2.writeReg64 .rax 0#64)
    let tr3 := linuxSvcEffects s3 (s3.writeReg64 .rax 0#64)
    tr1 = [.svcObs 131#64 [bufAddr, 0#64, 0x700000#64, 0#64, 0x200000#64, 2#64, 0x4000#64],
           .memRead bufAddr 24] ∧
    tr2 = tr1 ∧
    ctTraceEquiv tr1 tr2 ∧
    ¬ ctTraceEquiv tr1 tr3 := by
  intro m1 m2 s1 s2 s3 tr1 tr2 tr3
  have h1 : tr1 = [.svcObs 131#64 [bufAddr, 0#64, 0x700000#64, 0#64, 0x200000#64, 2#64, 0x4000#64],
      .memRead bufAddr 24] := by decide
  have h2 : tr2 = tr1 := by decide
  have h3 : tr3 = [.svcObs 131#64 [bufAddr, 0#64, 0x700010#64, 0#64, 0x200000#64, 2#64, 0x4000#64],
      .memRead bufAddr 24] := by decide
  refine ⟨h1, h2, ?_, not_ctTraceEquiv_of_ne ?_⟩
  · exact ctTraceEquiv_of_eq (by rw [h1]; rfl) (by rw [h2, h1]; rfl)
  · rw [h1, h3]; decide

public theorem ct_linuxSvc_mmap_mremap_mask_unused_a4_and_sigprocmask_signaled :
    let sMmap1 := mkState [0x0F#8, 0x05#8] AsmCore.Mem.empty
      { rax := 9#64, rdi := 0#64, rsi := 4096#64, rdx := 3#64, r10 := 0x22#64, r8 := 0x111#64, r9 := 0#64 }
    let sMmap2 := mkState [0x0F#8, 0x05#8] AsmCore.Mem.empty
      { rax := 9#64, rdi := 0#64, rsi := 4096#64, rdx := 3#64, r10 := 0x22#64, r8 := 0x222#64, r9 := 0#64 }
    let sMremap1 := mkState [0x0F#8, 0x05#8] AsmCore.Mem.empty
      { rax := 25#64, rdi := bufAddr, rsi := 4096#64, rdx := 8192#64, r10 := 1#64, r8 := 0xAAA#64 }
    let sMremap2 := mkState [0x0F#8, 0x05#8] AsmCore.Mem.empty
      { rax := 25#64, rdi := bufAddr, rsi := 4096#64, rdx := 8192#64, r10 := 1#64, r8 := 0xBBB#64 }
    let sSig := mkState [0x0F#8, 0x05#8] AsmCore.Mem.empty { rax := 14#64, rdi := 2#64, rsi := 0#64, rdx := 0#64 }
    let trMmap1 := linuxSvcEffects sMmap1 (sMmap1.writeReg64 .rax bufAddr)
    let trMmap2 := linuxSvcEffects sMmap2 (sMmap2.writeReg64 .rax bufAddr)
    let trMremap1 := linuxSvcEffects sMremap1 (sMremap1.writeReg64 .rax dstAddr)
    let trMremap2 := linuxSvcEffects sMremap2 (sMremap2.writeReg64 .rax dstAddr)
    let trSig := linuxSvcEffects sSig (sSig.setStatus (.Signaled 15#7))
    trMmap1 = [.svcObs 9#64 [0#64, 4096#64, 3#64, 0x22#64, 0#64, 0#64, bufAddr]] ∧
    trMmap2 = trMmap1 ∧
    trMremap1 = [.svcObs 25#64 [bufAddr, 4096#64, 8192#64, 1#64, 0#64, dstAddr]] ∧
    trMremap2 = trMremap1 ∧
    trSig = [.varTime, .syscall (.signaled 15#7)] ∧
    ¬ ctTraceEquiv trSig trSig := by
  intro sMmap1 sMmap2 sMremap1 sMremap2 sSig trMmap1 trMmap2 trMremap1 trMremap2 trSig
  have hm1 : trMmap1 = [.svcObs 9#64 [0#64, 4096#64, 3#64, 0x22#64, 0#64, 0#64, bufAddr]] := by decide
  have hm2 : trMmap2 = trMmap1 := by decide
  have hr1 : trMremap1 = [.svcObs 25#64 [bufAddr, 4096#64, 8192#64, 1#64, 0#64, dstAddr]] := by decide
  have hr2 : trMremap2 = trMremap1 := by decide
  have hs : trSig = [.varTime, .syscall (.signaled 15#7)] := rfl
  exact ⟨hm1, hm2, hr1, hr2, hs, not_ctTraceEquiv_of_none (by rw [hs]; rfl)⟩

/-! ## 8. All 9 `AsmCore.Effect` constructors reachable via `X86.Effect` & `stepEffects` -/

public theorem all_nine_effect_constructors_reachable :
    (∃ s s' a,     Effect.pc a ∈ stepEffects Program.pureMem s s') ∧
    (∃ s s' b,     Effect.branch b ∈ stepEffects Program.pureMem s s') ∧
    (∃ s s' a n,   Effect.memRead a n ∈ stepEffects Program.pureMem s s') ∧
    (∃ s s' a n,   Effect.memWrite a n ∈ stepEffects Program.pureMem s s') ∧
    (∃ s s' vs,    Effect.nonDit vs ∈ stepEffects Program.pureMem s s') ∧
    (∃ s s' w sg a b, Effect.divOp w sg a b ∈ stepEffects Program.pureMem s s') ∧
    (∃ s s',       Effect.varTime ∈ stepEffects Program.pureMem s s') ∧
    (∃ s s' nr vs, Effect.svcObs nr vs ∈ stepEffects Program.pureMem s s') ∧
    (∃ s s' ev,    Effect.syscall ev ∈ stepEffects Program.pureMem s s') := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- .pc
    let s := mkState [0x90#8]
    have h : stepEffects Program.pureMem s s = [.pc codeBase] := by decide
    exact ⟨s, s, codeBase, by rw [h]; simp⟩
  · -- .branch
    let s := mkState [0x74#8, 0x00#8] AsmCore.Mem.empty RegFile.empty { RFlags.zero with zf := true }
    have h : stepEffects Program.pureMem s s = [.pc codeBase, .branch true] := by decide
    exact ⟨s, s, true, by rw [h]; simp⟩
  · -- .memRead
    let m : X86.Memory := (AsmCore.Mem.empty.mapFresh bufAddr 8 AsmCore.Perm.rw).write64 bufAddr 0x10#64
    let s := mkState [0xF0#8, 0x48#8, 0x0F#8, 0xC1#8, 0x07#8] m { rdi := bufAddr, rax := 1#64 }
    have h : stepEffects Program.pureMem s s =
        [.pc codeBase, .memRead bufAddr 8, .memWrite bufAddr 8, .nonDit [0x10#64, 1#64]] := by decide
    exact ⟨s, s, bufAddr, 8, by rw [h]; simp⟩
  · -- .memWrite
    let m : X86.Memory := (AsmCore.Mem.empty.mapFresh bufAddr 8 AsmCore.Perm.rw).write64 bufAddr 0x10#64
    let s := mkState [0xF0#8, 0x48#8, 0x0F#8, 0xC1#8, 0x07#8] m { rdi := bufAddr, rax := 1#64 }
    have h : stepEffects Program.pureMem s s =
        [.pc codeBase, .memRead bufAddr 8, .memWrite bufAddr 8, .nonDit [0x10#64, 1#64]] := by decide
    exact ⟨s, s, bufAddr, 8, by rw [h]; simp⟩
  · -- .nonDit
    let s := mkState [0x48#8, 0x0F#8, 0xBC#8, 0xC3#8] AsmCore.Mem.empty { rbx := 0x18#64 }
    have h : stepEffects Program.pureMem s s = [.pc codeBase, .nonDit [0x18#64]] := by decide
    exact ⟨s, s, [0x18#64], by rw [h]; simp⟩
  · -- .divOp
    let s := mkState [0x48#8, 0xF7#8, 0xF1#8] AsmCore.Mem.empty { rdx := 1#64, rax := 5#64, rcx := 2#64 }
    have h : stepEffects Program.pureMem s s =
        [.pc codeBase, .divOp (.q64 1#64) false 5#64 2#64] := by decide
    exact ⟨s, s, .q64 1#64, false, 5#64, 2#64, by rw [h]; simp⟩
  · -- .varTime
    let s := mkState [0xF2#8, 0x0F#8, 0x58#8, 0xC1#8]
    have h : stepEffects Program.pureMem s s = [.pc codeBase, .varTime] := by decide
    exact ⟨s, s, by rw [h]; simp⟩
  · -- .svcObs
    let s := mkState [0x0F#8, 0x05#8] AsmCore.Mem.empty { rax := 39#64 }
    have h : stepEffects Program.pureMem s s = [.pc codeBase, .svcObs 39#64 [39#64]] := by decide
    exact ⟨s, s, 39#64, [39#64], by rw [h]; simp⟩
  · -- .syscall
    let s := mkState [0x0F#8, 0x05#8] AsmCore.Mem.empty { rax := 3#64, rdi := 5#64 }
    have h : stepEffects Program.pureMem s s =
        [.pc codeBase, .svcObs 3#64 [5#64], .syscall (.close 5#32 3#64)] := by decide
    exact ⟨s, s, .close 5#32 3#64, by rw [h]; simp⟩

/-! ## 9. Wave 1 constant-time classification & `CpuProfile`-gated effects -/

public theorem ct_wave1_adx_bmi_prefetch_no_nonDit_and_equiv :
    -- adcx rax, rbx (66 48 0F 38 F6 C3), adox rax, rbx (F3 48 0F 38 F6 C3)
    decode [0x66#8, 0x48#8, 0x0F#8, 0x38#8, 0xF6#8, 0xC3#8] =
      some (.adcx .Q64 .rax (.reg .rbx), 6) ∧
    decode [0xF3#8, 0x48#8, 0x0F#8, 0x38#8, 0xF6#8, 0xC3#8] =
      some (.adox .Q64 .rax (.reg .rbx), 6) ∧
    -- andn rax, rcx, rbx (C4 E2 F0 F2 C3), mulx rax, rcx, rbx (C4 E2 F3 F6 C3)
    decode [0xC4#8, 0xE2#8, 0xF0#8, 0xF2#8, 0xC3#8] =
      some (.andn .Q64 .rax .rcx (.reg .rbx), 5) ∧
    decode [0xC4#8, 0xE2#8, 0xF3#8, 0xF6#8, 0xC3#8] =
      some (.mulx .Q64 .rax .rcx (.reg .rbx), 5) ∧
    -- rorx rax, rbx, 7 (C4 E3 FB F0 C3 07)
    decode [0xC4#8, 0xE3#8, 0xFB#8, 0xF0#8, 0xC3#8, 0x07#8] =
      some (.rorx .Q64 .rax (.reg .rbx) 7#8, 6) ∧
    -- shlx/shrx/sarx rax, rbx, rcx (C4 E2 F1/F3/F2 F7 C3)
    decode [0xC4#8, 0xE2#8, 0xF1#8, 0xF7#8, 0xC3#8] =
      some (.shlx .Q64 .rax (.reg .rbx) .rcx, 5) ∧
    decode [0xC4#8, 0xE2#8, 0xF3#8, 0xF7#8, 0xC3#8] =
      some (.shrx .Q64 .rax (.reg .rbx) .rcx, 5) ∧
    decode [0xC4#8, 0xE2#8, 0xF2#8, 0xF7#8, 0xC3#8] =
      some (.sarx .Q64 .rax (.reg .rbx) .rcx, 5) ∧
    -- prefetcht0 [rdi] (0F 18 0F) & prefetchw [rdi] (0F 0D 0F): 0-byte .memRead, no .nonDit
    decode [0x0F#8, 0x18#8, 0x0F#8] =
      some (.prefetch 1#8 { base := some .rdi }, 3) ∧
    decode [0x0F#8, 0x0D#8, 0x0F#8] =
      some (.prefetchw { base := some .rdi }, 3) ∧
    let s1 := mkState [0xC4#8, 0xE2#8, 0xF1#8, 0xF7#8, 0xC3#8] AsmCore.Mem.empty
      { rbx := 0x1111#64, rcx := 3#64 } RFlags.zero XmmRegFile.empty .x86_64_v3_crypto
    let s2 := mkState [0xC4#8, 0xE2#8, 0xF1#8, 0xF7#8, 0xC3#8] AsmCore.Mem.empty
      { rbx := 0x9999#64, rcx := 29#64 } RFlags.zero XmmRegFile.empty .x86_64_v3_crypto
    let sP := mkState [0x0F#8, 0x18#8, 0x0F#8] AsmCore.Mem.empty
      { rdi := bufAddr } RFlags.zero XmmRegFile.empty .x86_64_v3_crypto
    let sPw := mkState [0x0F#8, 0x0D#8, 0x0F#8] AsmCore.Mem.empty
      { rdi := bufAddr } RFlags.zero XmmRegFile.empty .x86_64_v3_crypto
    stepEffects Program.pureMem s1 s1 = [.pc codeBase] ∧
    stepEffects Program.pureMem s2 s2 = [.pc codeBase] ∧
    ctTraceEquiv (stepEffects Program.pureMem s1 s1) (stepEffects Program.pureMem s2 s2) ∧
    stepEffects Program.pureMem sP sP = [.pc codeBase, .memRead bufAddr 0] ∧
    memAccessBytes (stepEffects Program.pureMem sP sP) = 0 ∧
    stepEffects Program.pureMem sPw sPw = [.pc codeBase, .memRead bufAddr 0] ∧
    memAccessBytes (stepEffects Program.pureMem sPw sPw) = 0 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro s1 s2 sP sPw
  have h1 : stepEffects Program.pureMem s1 s1 = [.pc codeBase] := by decide
  have h2 : stepEffects Program.pureMem s2 s2 = [.pc codeBase] := by decide
  have hp : stepEffects Program.pureMem sP sP = [.pc codeBase, .memRead bufAddr 0] := by decide
  have hpw : stepEffects Program.pureMem sPw sPw = [.pc codeBase, .memRead bufAddr 0] := by decide
  refine ⟨h1, h2, ctTraceEquiv_of_eq (by rw [h1]; rfl) (by rw [h2]; rfl), hp, ?_, hpw, ?_⟩
  · rw [hp]; rfl
  · rw [hpw]; rfl

public theorem ct_wave1_nonDit_pdep_cpuid_xgetbv_popcnt :
    -- pdep rax, rcx, rbx (C4 E2 F3 F5 C3): emits .nonDit [rcx, rbx] on v3, [] on baseline
    let sPdepV3 := mkState [0xC4#8, 0xE2#8, 0xF3#8, 0xF5#8, 0xC3#8] AsmCore.Mem.empty
      { rcx := 0xAA#64, rbx := 0x0F#64 } RFlags.zero XmmRegFile.empty .x86_64_v3
    let sPdepBase := mkState [0xC4#8, 0xE2#8, 0xF3#8, 0xF5#8, 0xC3#8] AsmCore.Mem.empty
      { rcx := 0xAA#64, rbx := 0x0F#64 } RFlags.zero XmmRegFile.empty .baseline
    -- cpuid (0F A2): emits .nonDit [eax, ecx]; xgetbv (0F 01 D0): emits .nonDit [ecx]
    let sCpuid := mkState [0x0F#8, 0xA2#8] AsmCore.Mem.empty
      { rax := 7#64, rcx := 0#64 } RFlags.zero XmmRegFile.empty .x86_64_v3
    let sXgetbv := mkState [0x0F#8, 0x01#8, 0xD0#8] AsmCore.Mem.empty
      { rcx := 0#64 } RFlags.zero XmmRegFile.empty .x86_64_v3
    -- popcnt rax, rbx (F3 48 0F B8 C3): gated on s.cpu.popcnt
    let sPopV2 := mkState [0xF3#8, 0x48#8, 0x0F#8, 0xB8#8, 0xC3#8] AsmCore.Mem.empty
      { rbx := 0xF0#64 } RFlags.zero XmmRegFile.empty .x86_64_v2
    let sPopBase := mkState [0xF3#8, 0x48#8, 0x0F#8, 0xB8#8, 0xC3#8] AsmCore.Mem.empty
      { rbx := 0xF0#64 } RFlags.zero XmmRegFile.empty .baseline
    stepEffects Program.pureMem sPdepV3 sPdepV3 = [.pc codeBase, .nonDit [0xAA#64, 0x0F#64]] ∧
    stepEffects Program.pureMem sPdepBase sPdepBase = [.pc codeBase] ∧
    stepEffects Program.pureMem sCpuid sCpuid = [.pc codeBase, .nonDit [7#64, 0#64]] ∧
    stepEffects Program.pureMem sXgetbv sXgetbv = [.pc codeBase, .nonDit [0#64]] ∧
    stepEffects Program.pureMem sPopV2 sPopV2 = [.pc codeBase, .nonDit [0xF0#64]] ∧
    stepEffects Program.pureMem sPopBase sPopBase = [.pc codeBase] := by
  decide

/-! ## 10. Wave 2A constant-time classification & `CpuProfile`-gated effects -/

public theorem ct_wave2a_sse42_classification_and_profile_gating :
    let m := (AsmCore.Mem.empty.mapFresh bufAddr 32 AsmCore.Perm.ro).write128 bufAddr 0x11223344#128
    -- PSHUFB (SSSE3): constant-time (no .nonDit), memory read gated on s.cpu.ssse3
    let sPshufb1 := mkState [0x66#8, 0x0F#8, 0x38#8, 0x00#8, 0xC1#8] AsmCore.Mem.empty
      RegFile.empty RFlags.zero { xmm0 := 0x11#128, xmm1 := 0x03#128 } .x86_64_v2
    let sPshufb2 := mkState [0x66#8, 0x0F#8, 0x38#8, 0x00#8, 0xC1#8] AsmCore.Mem.empty
      RegFile.empty RFlags.zero { xmm0 := 0x99#128, xmm1 := 0x0F#128 } .x86_64_v2
    let sPshufbMemV2 := mkState [0x66#8, 0x0F#8, 0x38#8, 0x00#8, 0x07#8] m
      { rdi := bufAddr } RFlags.zero XmmRegFile.empty .x86_64_v2
    let sPshufbMemBase := mkState [0x66#8, 0x0F#8, 0x38#8, 0x00#8, 0x07#8] m
      { rdi := bufAddr } RFlags.zero XmmRegFile.empty .baseline
    -- PTEST (SSE4.1) & CRC32 (SSE4.2): constant-time (no .nonDit, no .varTime)
    let sPtest := mkState [0x66#8, 0x0F#8, 0x38#8, 0x17#8, 0xC1#8] AsmCore.Mem.empty
      RegFile.empty RFlags.zero { xmm0 := 0xFF#128, xmm1 := 0x0F#128 } .x86_64_v2
    let sCrc32 := mkState [0xF2#8, 0x0F#8, 0x38#8, 0xF1#8, 0xC3#8] AsmCore.Mem.empty
      { rax := 0x1234#64, rbx := 0x5678#64 } RFlags.zero XmmRegFile.empty .x86_64_v2
    -- MOVNTDQA (SSE4.1, 16B aligned) & LDDQU (SSE3, unaligned ok)
    let sNtV2 := mkState [0x66#8, 0x0F#8, 0x38#8, 0x2A#8, 0x07#8] m
      { rdi := bufAddr } RFlags.zero XmmRegFile.empty .x86_64_v2
    let sNtUnal := mkState [0x66#8, 0x0F#8, 0x38#8, 0x2A#8, 0x07#8] m
      { rdi := bufAddr + 4#64 } RFlags.zero XmmRegFile.empty .x86_64_v2
    let sNtBase := mkState [0x66#8, 0x0F#8, 0x38#8, 0x2A#8, 0x07#8] m
      { rdi := bufAddr } RFlags.zero XmmRegFile.empty .baseline
    let sLddquV2 := mkState [0xF2#8, 0x0F#8, 0xF0#8, 0x07#8] m
      { rdi := bufAddr + 4#64 } RFlags.zero XmmRegFile.empty .x86_64_v2
    let sLddquBase := mkState [0xF2#8, 0x0F#8, 0xF0#8, 0x07#8] m
      { rdi := bufAddr + 4#64 } RFlags.zero XmmRegFile.empty .baseline
    -- PCMPESTRI (SSE4.2): emits .varTime on v2 (fail-closed), [] on baseline (#UD)
    let sPcmpV2 := mkState [0x66#8, 0x0F#8, 0x3A#8, 0x61#8, 0xC1#8, 0x08#8] AsmCore.Mem.empty
      { rax := 4#64, rdx := 4#64 } RFlags.zero XmmRegFile.empty .x86_64_v2
    let sPcmpBase := mkState [0x66#8, 0x0F#8, 0x3A#8, 0x61#8, 0xC1#8, 0x08#8] AsmCore.Mem.empty
      { rax := 4#64, rdx := 4#64 } RFlags.zero XmmRegFile.empty .baseline
    stepEffects Program.pureMem sPshufb1 sPshufb1 = [.pc codeBase] ∧
    stepEffects Program.pureMem sPshufb2 sPshufb2 = [.pc codeBase] ∧
    ctTraceEquiv (stepEffects Program.pureMem sPshufb1 sPshufb1)
                 (stepEffects Program.pureMem sPshufb2 sPshufb2) ∧
    stepEffects Program.pureMem sPshufbMemV2 sPshufbMemV2 = [.pc codeBase, .memRead bufAddr 16] ∧
    stepEffects Program.pureMem sPshufbMemBase sPshufbMemBase = [.pc codeBase] ∧
    stepEffects Program.pureMem sPtest sPtest = [.pc codeBase] ∧
    stepEffects Program.pureMem sCrc32 sCrc32 = [.pc codeBase] ∧
    stepEffects Program.pureMem sNtV2 sNtV2 = [.pc codeBase, .memRead bufAddr 16] ∧
    stepEffects Program.pureMem sNtUnal sNtUnal = [.pc codeBase] ∧
    stepEffects Program.pureMem sNtBase sNtBase = [.pc codeBase] ∧
    stepEffects Program.pureMem sLddquV2 sLddquV2 = [.pc codeBase, .memRead (bufAddr + 4#64) 16] ∧
    stepEffects Program.pureMem sLddquBase sLddquBase = [.pc codeBase] ∧
    stepEffects Program.pureMem sPcmpV2 sPcmpV2 = [.pc codeBase, .varTime] ∧
    ¬ ctTraceEquiv (stepEffects Program.pureMem sPcmpV2 sPcmpV2)
                   (stepEffects Program.pureMem sPcmpV2 sPcmpV2) ∧
    stepEffects Program.pureMem sPcmpBase sPcmpBase = [.pc codeBase] := by
  intro m sPshufb1 sPshufb2 sPshufbMemV2 sPshufbMemBase sPtest sCrc32
        sNtV2 sNtUnal sNtBase sLddquV2 sLddquBase sPcmpV2 sPcmpBase
  have hp1 : stepEffects Program.pureMem sPshufb1 sPshufb1 = [.pc codeBase] := by decide
  have hp2 : stepEffects Program.pureMem sPshufb2 sPshufb2 = [.pc codeBase] := by decide
  have hpcmp : stepEffects Program.pureMem sPcmpV2 sPcmpV2 = [.pc codeBase, .varTime] := by decide
  refine ⟨hp1, hp2, ctTraceEquiv_of_eq (by rw [hp1]; rfl) (by rw [hp2]; rfl),
    by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, hpcmp, not_ctTraceEquiv_of_none (by rw [hpcmp]; rfl), by decide⟩

/-! ## 11. Wave 2B constant-time classification (`AVX`/`AVX2`/`F16C`/`FMA3`) & `CpuProfile` gating -/

public theorem ct_wave2b_avx2_f16c_fma3_classification_and_profile_gating :
    let m := (AsmCore.Mem.empty.mapFresh bufAddr 32 AsmCore.Perm.ro).write128 bufAddr 0x11223344#128
    -- VZEROUPPER (C5 F8 77) & VZEROALL (C5 FC 77): constant-time (no .nonDit, no .varTime)
    let sVzu := mkState [0xC5#8, 0xF8#8, 0x77#8] AsmCore.Mem.empty RegFile.empty
      RFlags.zero XmmRegFile.empty .x86_64_v3
    let sVza := mkState [0xC5#8, 0xFC#8, 0x77#8] AsmCore.Mem.empty RegFile.empty
      RFlags.zero XmmRegFile.empty .x86_64_v3
    -- 256-bit VPADDD ymm0, ymm1, [rdi] (C5 F5 FE 07): CT, 32-byte .memRead gated on avx2Enabled
    let sVpaddV3 := mkState [0xC5#8, 0xF5#8, 0xFE#8, 0x07#8] m { rdi := bufAddr }
      RFlags.zero XmmRegFile.empty .x86_64_v3
    let sVpaddV2 := mkState [0xC5#8, 0xF5#8, 0xFE#8, 0x07#8] m { rdi := bufAddr }
      RFlags.zero XmmRegFile.empty .x86_64_v2
    -- 256-bit VPSHUFB ymm0, ymm1, ymm2 (C4 E2 75 00 C2) & VPERMD ymm0, ymm1, ymm2 (C4 E2 75 36 C2): CT
    let sVpshufb1 := mkState [0xC4#8, 0xE2#8, 0x75#8, 0x00#8, 0xC2#8] AsmCore.Mem.empty
      RegFile.empty RFlags.zero { xmm1 := 0x11#128, xmm2 := 0x03#128 } .x86_64_v3
    let sVpshufb2 := mkState [0xC4#8, 0xE2#8, 0x75#8, 0x00#8, 0xC2#8] AsmCore.Mem.empty
      RegFile.empty RFlags.zero { xmm1 := 0x99#128, xmm2 := 0x07#128 } .x86_64_v3
    let sVpermd := mkState [0xC4#8, 0xE2#8, 0x75#8, 0x36#8, 0xC2#8] AsmCore.Mem.empty
      RegFile.empty RFlags.zero { xmm1 := 0x07#128, xmm2 := 0x42#128 } .x86_64_v3
    -- 256-bit VPSLLD ymm0, ymm1, xmm2 (C5 F5 F2 C2): leaks low 64-bit shift count on v3, [] on v2
    let sVpslldV3 := mkState [0xC5#8, 0xF5#8, 0xF2#8, 0xC2#8] AsmCore.Mem.empty
      RegFile.empty RFlags.zero { xmm2 := 5#128 } .x86_64_v3
    let sVpslldV2 := mkState [0xC5#8, 0xF5#8, 0xF2#8, 0xC2#8] AsmCore.Mem.empty
      RegFile.empty RFlags.zero { xmm2 := 5#128 } .x86_64_v2
    -- F16C VCVTPH2PS ymm0, xmm1 (C4 E2 7D 13 C1): emits .varTime on v3 (f16c=true), [] on v2 (#UD)
    let sF16cV3 := mkState [0xC4#8, 0xE2#8, 0x7D#8, 0x13#8, 0xC1#8] AsmCore.Mem.empty
      RegFile.empty RFlags.zero XmmRegFile.empty .x86_64_v3
    let sF16cV2 := mkState [0xC4#8, 0xE2#8, 0x7D#8, 0x13#8, 0xC1#8] AsmCore.Mem.empty
      RegFile.empty RFlags.zero XmmRegFile.empty .x86_64_v2
    -- FMA3 VFMADD213PS ymm0, ymm1, ymm2 (C4 E2 75 A8 C2): emits .varTime on v3 (fma=true), [] on v2 (#UD)
    let sFmaV3 := mkState [0xC4#8, 0xE2#8, 0x75#8, 0xA8#8, 0xC2#8] AsmCore.Mem.empty
      RegFile.empty RFlags.zero XmmRegFile.empty .x86_64_v3
    let sFmaV2 := mkState [0xC4#8, 0xE2#8, 0x75#8, 0xA8#8, 0xC2#8] AsmCore.Mem.empty
      RegFile.empty RFlags.zero XmmRegFile.empty .x86_64_v2
    stepEffects Program.pureMem sVzu sVzu = [.pc codeBase] ∧
    stepEffects Program.pureMem sVza sVza = [.pc codeBase] ∧
    stepEffects Program.pureMem sVpaddV3 sVpaddV3 = [.pc codeBase, .memRead bufAddr 32] ∧
    stepEffects Program.pureMem sVpaddV2 sVpaddV2 = [.pc codeBase] ∧
    stepEffects Program.pureMem sVpshufb1 sVpshufb1 = [.pc codeBase] ∧
    stepEffects Program.pureMem sVpshufb2 sVpshufb2 = [.pc codeBase] ∧
    ctTraceEquiv (stepEffects Program.pureMem sVpshufb1 sVpshufb1)
                 (stepEffects Program.pureMem sVpshufb2 sVpshufb2) ∧
    stepEffects Program.pureMem sVpermd sVpermd = [.pc codeBase] ∧
    stepEffects Program.pureMem sVpslldV3 sVpslldV3 = [.pc codeBase, .nonDit [5#64]] ∧
    stepEffects Program.pureMem sVpslldV2 sVpslldV2 = [.pc codeBase] ∧
    stepEffects Program.pureMem sF16cV3 sF16cV3 = [.pc codeBase, .varTime] ∧
    ¬ ctTraceEquiv (stepEffects Program.pureMem sF16cV3 sF16cV3)
                   (stepEffects Program.pureMem sF16cV3 sF16cV3) ∧
    stepEffects Program.pureMem sF16cV2 sF16cV2 = [.pc codeBase] ∧
    stepEffects Program.pureMem sFmaV3 sFmaV3 = [.pc codeBase, .varTime] ∧
    ¬ ctTraceEquiv (stepEffects Program.pureMem sFmaV3 sFmaV3)
                   (stepEffects Program.pureMem sFmaV3 sFmaV3) ∧
    stepEffects Program.pureMem sFmaV2 sFmaV2 = [.pc codeBase] := by
  intro m sVzu sVza sVpaddV3 sVpaddV2 sVpshufb1 sVpshufb2 sVpermd
        sVpslldV3 sVpslldV2 sF16cV3 sF16cV2 sFmaV3 sFmaV2
  have hs1 : stepEffects Program.pureMem sVpshufb1 sVpshufb1 = [.pc codeBase] := by decide
  have hs2 : stepEffects Program.pureMem sVpshufb2 sVpshufb2 = [.pc codeBase] := by decide
  have hf16 : stepEffects Program.pureMem sF16cV3 sF16cV3 = [.pc codeBase, .varTime] := by decide
  have hfma : stepEffects Program.pureMem sFmaV3 sFmaV3 = [.pc codeBase, .varTime] := by decide
  refine ⟨by decide, by decide, by decide, by decide, hs1, hs2,
    ctTraceEquiv_of_eq (by rw [hs1]; rfl) (by rw [hs2]; rfl),
    by decide, by decide, by decide,
    hf16, not_ctTraceEquiv_of_none (by rw [hf16]; rfl), by decide,
    hfma, not_ctTraceEquiv_of_none (by rw [hfma]; rfl), by decide⟩

/-! ## 12. Wave 3A constant-time classification (`AES-NI`/`VAES`, `PCLMULQDQ`/`VPCLMULQDQ`, `SHA-NI`, `GFNI`, Entropy, Timestamps, & `CLFLUSH*`) -/

public theorem ct_wave3a_crypto_entropy_cache_classification_and_gating :
    let m := (AsmCore.Mem.empty.mapFresh bufAddr 32 AsmCore.Perm.ro).write128 bufAddr 0x11223344#128
    -- AES-NI AESENC xmm0, xmm1 (66 0F 38 DC C1): hardware CT (.ditSafe), secret-independent trace
    let sAes1 := mkState [0x66#8, 0x0F#8, 0x38#8, 0xDC#8, 0xC1#8] AsmCore.Mem.empty
      RegFile.empty RFlags.zero { xmm0 := 0x1111#128, xmm1 := 0x2222#128 } .x86_64_v3_crypto
    let sAes2 := mkState [0x66#8, 0x0F#8, 0x38#8, 0xDC#8, 0xC1#8] AsmCore.Mem.empty
      RegFile.empty RFlags.zero { xmm0 := 0xAAAA#128, xmm1 := 0xBBBB#128 } .x86_64_v3_crypto
    -- 256-bit VAESENC ymm0, ymm1, [rdi] (C4 E2 75 DC 07): 32B .memRead on v4_crypto, [] on v3_crypto (#UD)
    let sVaesV4 := mkState [0xC4#8, 0xE2#8, 0x75#8, 0xDC#8, 0x07#8] m { rdi := bufAddr }
      RFlags.zero XmmRegFile.empty .x86_64_v4_crypto
    let sVaesV3c := mkState [0xC4#8, 0xE2#8, 0x75#8, 0xDC#8, 0x07#8] m { rdi := bufAddr }
      RFlags.zero XmmRegFile.empty .x86_64_v3_crypto
    -- PCLMULQDQ xmm0, xmm1, 0 (66 0F 3A 44 C1 00) & 256-bit VPCLMULQDQ ymm0, ymm1, [rdi], 0 (C4 E3 75 44 07 00)
    let sPclmul := mkState [0x66#8, 0x0F#8, 0x3A#8, 0x44#8, 0xC1#8, 0x00#8] AsmCore.Mem.empty
      RegFile.empty RFlags.zero { xmm0 := 0x1234#128, xmm1 := 0x5678#128 } .x86_64_v3_crypto
    let sVpclV4 := mkState [0xC4#8, 0xE3#8, 0x75#8, 0x44#8, 0x07#8, 0x00#8] m { rdi := bufAddr }
      RFlags.zero XmmRegFile.empty .x86_64_v4_crypto
    let sVpclV3c := mkState [0xC4#8, 0xE3#8, 0x75#8, 0x44#8, 0x07#8, 0x00#8] m { rdi := bufAddr }
      RFlags.zero XmmRegFile.empty .x86_64_v3_crypto
    -- SHA-NI SHA256RNDS2 xmm1, xmm2 (0F 38 CB CA) & SHA1RNDS4 xmm0, [rdi], 0 (0F 3A CC 07 00)
    let sShaReg := mkState [0x0F#8, 0x38#8, 0xCB#8, 0xCA#8] AsmCore.Mem.empty
      RegFile.empty RFlags.zero XmmRegFile.empty .x86_64_v3_crypto
    let sShaMemV3c := mkState [0x0F#8, 0x3A#8, 0xCC#8, 0x07#8, 0x00#8] m { rdi := bufAddr }
      RFlags.zero XmmRegFile.empty .x86_64_v3_crypto
    let sShaMemV3 := mkState [0x0F#8, 0x3A#8, 0xCC#8, 0x07#8, 0x00#8] m { rdi := bufAddr }
      RFlags.zero XmmRegFile.empty .x86_64_v3
    -- GFNI GF2P8MULB xmm0, xmm1 (66 0F 38 CF C1) & 256-bit VGF2P8AFFINEQB ymm0, ymm1, [rdi], 0x63 (C4 E3 F5 CE 07 63)
    let sGfniReg := mkState [0x66#8, 0x0F#8, 0x38#8, 0xCF#8, 0xC1#8] AsmCore.Mem.empty
      RegFile.empty RFlags.zero { xmm0 := 0x57#128, xmm1 := 0x83#128 } .x86_64_v4_crypto
    let sVgfniV4 := mkState [0xC4#8, 0xE3#8, 0xF5#8, 0xCE#8, 0x07#8, 0x63#8] m { rdi := bufAddr }
      RFlags.zero XmmRegFile.empty .x86_64_v4_crypto
    let sVgfniV3c := mkState [0xC4#8, 0xE3#8, 0xF5#8, 0xCE#8, 0x07#8, 0x63#8] m { rdi := bufAddr }
      RFlags.zero XmmRegFile.empty .x86_64_v3_crypto
    -- CLFLUSH [rdi] (0F AE 3F), CLFLUSHOPT [rdi] (66 0F AE 3F), CLWB [rdi] (66 0F AE 37): 0-byte .memRead
    let sClf := mkState [0x0F#8, 0xAE#8, 0x3F#8] m { rdi := bufAddr }
      RFlags.zero XmmRegFile.empty .baseline
    let sClfUnmapped := mkState [0x0F#8, 0xAE#8, 0x3F#8] AsmCore.Mem.empty { rdi := bufAddr }
      RFlags.zero XmmRegFile.empty .baseline
    let sClfoptV4 := mkState [0x66#8, 0x0F#8, 0xAE#8, 0x3F#8] m { rdi := bufAddr }
      RFlags.zero XmmRegFile.empty .x86_64_v4_crypto
    let sClfoptV3c := mkState [0x66#8, 0x0F#8, 0xAE#8, 0x3F#8] m { rdi := bufAddr }
      RFlags.zero XmmRegFile.empty .x86_64_v3_crypto
    let sClwbV4 := mkState [0x66#8, 0x0F#8, 0xAE#8, 0x37#8] m { rdi := bufAddr }
      RFlags.zero XmmRegFile.empty .x86_64_v4_crypto
    -- Entropy / timestamps: RDRAND (48 0F C7 F0), RDSEED (48 0F C7 F8), RDTSC (0F 31), RDTSCP (0F 01 F9)
    let sRdrand := mkState [0x48#8, 0x0F#8, 0xC7#8, 0xF0#8] AsmCore.Mem.empty RegFile.empty
      RFlags.zero XmmRegFile.empty .x86_64_v3_crypto
    let sRdseed := mkState [0x48#8, 0x0F#8, 0xC7#8, 0xF8#8] AsmCore.Mem.empty RegFile.empty
      RFlags.zero XmmRegFile.empty .x86_64_v3_crypto
    let sRdtsc := mkState [0x0F#8, 0x31#8] AsmCore.Mem.empty RegFile.empty
      RFlags.zero XmmRegFile.empty .baseline
    let sRdtscp := mkState [0x0F#8, 0x01#8, 0xF9#8] AsmCore.Mem.empty RegFile.empty
      RFlags.zero XmmRegFile.empty .x86_64_v3_crypto
    stepEffects Program.pureMem sAes1 sAes1 = [.pc codeBase] ∧
    stepEffects Program.pureMem sAes2 sAes2 = [.pc codeBase] ∧
    ctTraceEquiv (stepEffects Program.pureMem sAes1 sAes1)
                 (stepEffects Program.pureMem sAes2 sAes2) ∧
    stepEffects Program.pureMem sVaesV4 sVaesV4 = [.pc codeBase, .memRead bufAddr 32] ∧
    stepEffects Program.pureMem sVaesV3c sVaesV3c = [.pc codeBase] ∧
    stepEffects Program.pureMem sPclmul sPclmul = [.pc codeBase] ∧
    stepEffects Program.pureMem sVpclV4 sVpclV4 = [.pc codeBase, .memRead bufAddr 32] ∧
    stepEffects Program.pureMem sVpclV3c sVpclV3c = [.pc codeBase] ∧
    stepEffects Program.pureMem sShaReg sShaReg = [.pc codeBase] ∧
    stepEffects Program.pureMem sShaMemV3c sShaMemV3c = [.pc codeBase, .memRead bufAddr 16] ∧
    stepEffects Program.pureMem sShaMemV3 sShaMemV3 = [.pc codeBase] ∧
    stepEffects Program.pureMem sGfniReg sGfniReg = [.pc codeBase] ∧
    stepEffects Program.pureMem sVgfniV4 sVgfniV4 = [.pc codeBase, .memRead bufAddr 32] ∧
    stepEffects Program.pureMem sVgfniV3c sVgfniV3c = [.pc codeBase] ∧
    stepEffects Program.pureMem sClf sClf = [.pc codeBase, .memRead bufAddr 0] ∧
    stepEffects Program.pureMem sClfUnmapped sClfUnmapped = [.pc codeBase] ∧
    stepEffects Program.pureMem sClfoptV4 sClfoptV4 = [.pc codeBase, .memRead bufAddr 0] ∧
    stepEffects Program.pureMem sClfoptV3c sClfoptV3c = [.pc codeBase] ∧
    stepEffects Program.pureMem sClwbV4 sClwbV4 = [.pc codeBase, .memRead bufAddr 0] ∧
    stepEffects Program.pureMem sRdrand sRdrand = [.pc codeBase] ∧
    stepEffects Program.pureMem sRdseed sRdseed = [.pc codeBase] ∧
    stepEffects Program.pureMem sRdtsc sRdtsc = [.pc codeBase] ∧
    stepEffects Program.pureMem sRdtscp sRdtscp = [.pc codeBase] := by
  intro m sAes1 sAes2 sVaesV4 sVaesV3c sPclmul sVpclV4 sVpclV3c sShaReg sShaMemV3c sShaMemV3
        sGfniReg sVgfniV4 sVgfniV3c sClf sClfUnmapped sClfoptV4 sClfoptV3c sClwbV4
        sRdrand sRdseed sRdtsc sRdtscp
  have ha1 : stepEffects Program.pureMem sAes1 sAes1 = [.pc codeBase] := by decide
  have ha2 : stepEffects Program.pureMem sAes2 sAes2 = [.pc codeBase] := by decide
  refine ⟨ha1, ha2, ctTraceEquiv_of_eq (by rw [ha1]; rfl) (by rw [ha2]; rfl),
    by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide⟩

/-! ## 13. Wave 3B constant-time classification (VEX Opmask, EVEX AVX-512, & 512-bit Crypto) -/

public theorem ct_wave3b_opmask_evex_crypto_classification_and_gating :
    let m64 := (AsmCore.Mem.empty.mapFresh bufAddr 64 AsmCore.Perm.rw)
    -- Only bytes [0..3] and [8..11] mapped (testing per-element fault suppression under k1 = 0x5)
    let mSparse := ((AsmCore.Mem.empty.mapFresh bufAddr 4 AsmCore.Perm.ro).mapFresh
      (bufAddr + 8#64) 4 AsmCore.Perm.ro)
    -- KANDW k1, k2, k3 (C4 E1 6C 41 CB): hardware CT (.ditSafe), no memory access
    let sKand := mkState [0xC4#8, 0xE1#8, 0x6C#8, 0x41#8, 0xCB#8] AsmCore.Mem.empty
      RegFile.empty RFlags.zero XmmRegFile.empty .x86_64_v4_crypto
    -- VPADDD zmm16{k1}{z}, zmm17, [rdi] (62 E1 75 C1 FE 07) with k1 = 0x5 -> reads only lanes 0 and 2
    let sMasked := { mkState [0x62#8, 0xE1#8, 0x75#8, 0xC1#8, 0xFE#8, 0x07#8] mSparse
      { rdi := bufAddr } RFlags.zero XmmRegFile.empty .x86_64_v4_crypto with
      kmasks := { KMaskRegFile.empty with k1 := 0x5#64 } }
    -- VPADDD zmm16{k1}, zmm17, [rdi]{1to16} (62 E1 75 51 FE 07): 4B read when k1!=0, 0B addr log when k1=0
    let sBcstOn := { mkState [0x62#8, 0xE1#8, 0x75#8, 0x51#8, 0xFE#8, 0x07#8] mSparse
      { rdi := bufAddr } RFlags.zero XmmRegFile.empty .x86_64_v4_crypto with
      kmasks := { KMaskRegFile.empty with k1 := 0x1#64 } }
    let sBcstOff := { mkState [0x62#8, 0xE1#8, 0x75#8, 0x51#8, 0xFE#8, 0x07#8] AsmCore.Mem.empty
      { rdi := bufAddr } RFlags.zero XmmRegFile.empty .x86_64_v4_crypto with
      kmasks := KMaskRegFile.empty }
    -- 512-bit VAESENC / VPCLMULQDQ / VGF2P8MULB with [rdi]: 64B .memRead on v4_crypto, [] on v3_crypto
    let sVaes512V4 := mkState [0x62#8, 0xF2#8, 0x75#8, 0x48#8, 0xDC#8, 0x07#8] m64
      { rdi := bufAddr } RFlags.zero XmmRegFile.empty .x86_64_v4_crypto
    let sVaes512V3c := mkState [0x62#8, 0xF2#8, 0x75#8, 0x48#8, 0xDC#8, 0x07#8] m64
      { rdi := bufAddr } RFlags.zero XmmRegFile.empty .x86_64_v3_crypto
    let sVpcl512V4 := mkState [0x62#8, 0xF3#8, 0x75#8, 0x48#8, 0x44#8, 0x07#8, 0x00#8] m64
      { rdi := bufAddr } RFlags.zero XmmRegFile.empty .x86_64_v4_crypto
    let sVgfni512V4 := mkState [0x62#8, 0xF2#8, 0x75#8, 0x48#8, 0xCF#8, 0x07#8] m64
      { rdi := bufAddr } RFlags.zero XmmRegFile.empty .x86_64_v4_crypto
    -- VPCOMPRESSD [rdi]{k1}, zmm0 (62 F2 7D 49 8B 07): popcount(0x5)=2 -> 8B write; popcount(0)=0 -> 0B addr log
    let sComp2 := { mkState [0x62#8, 0xF2#8, 0x7D#8, 0x49#8, 0x8B#8, 0x07#8] m64
      { rdi := bufAddr } RFlags.zero XmmRegFile.empty .x86_64_v4_crypto with
      kmasks := { KMaskRegFile.empty with k1 := 0x5#64 } }
    let sComp0 := { mkState [0x62#8, 0xF2#8, 0x7D#8, 0x49#8, 0x8B#8, 0x07#8] AsmCore.Mem.empty
      { rdi := bufAddr } RFlags.zero XmmRegFile.empty .x86_64_v4_crypto with
      kmasks := KMaskRegFile.empty }
    -- EVEX VPSLLD zmm0, zmm1, xmm2 (62 F1 75 48 F2 C2): leaks shift count under .classicCt
    let sShift := mkState [0x62#8, 0xF1#8, 0x75#8, 0x48#8, 0xF2#8, 0xC2#8] AsmCore.Mem.empty
      RegFile.empty RFlags.zero { xmm2 := 7#128 } .x86_64_v4_crypto
    stepEffects Program.pureMem sKand sKand = [.pc codeBase] ∧
    stepEffects Program.pureMem sMasked sMasked =
      [.pc codeBase, .memRead bufAddr 4, .memRead (bufAddr + 8#64) 4] ∧
    stepEffects Program.pureMem sBcstOn sBcstOn = [.pc codeBase, .memRead bufAddr 4] ∧
    stepEffects Program.pureMem sBcstOff sBcstOff = [.pc codeBase, .memRead bufAddr 0] ∧
    stepEffects Program.pureMem sVaes512V4 sVaes512V4 = [.pc codeBase, .memRead bufAddr 64] ∧
    stepEffects Program.pureMem sVaes512V3c sVaes512V3c = [.pc codeBase] ∧
    stepEffects Program.pureMem sVpcl512V4 sVpcl512V4 = [.pc codeBase, .memRead bufAddr 64] ∧
    stepEffects Program.pureMem sVgfni512V4 sVgfni512V4 = [.pc codeBase, .memRead bufAddr 64] ∧
    stepEffects Program.pureMem sComp2 sComp2 = [.pc codeBase, .memWrite bufAddr 8] ∧
    stepEffects Program.pureMem sComp0 sComp0 = [.pc codeBase, .memWrite bufAddr 0] ∧
    stepEffects Program.pureMem sShift sShift = [.pc codeBase, .nonDit [7#64]] := by
  intro m64 mSparse sKand sMasked sBcstOn sBcstOff sVaes512V4 sVaes512V3c
        sVpcl512V4 sVgfni512V4 sComp2 sComp0 sShift
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Zero-masked VEX and EVEX vector memory operations (`VPMASKMOVD` load/store, EVEX `VMOVDQU32`
    load/store, `VPMOVZXBD`, `VPBROADCASTD`, `VPCOMPRESSD`, `VPEXPANDD`) still emit a zero-byte
    memory effect (`[.memRead va 0]` or `[.memWrite va 0]`) even on unmapped memory, so secret
    addresses under an all-zero mask break `ctTraceEquiv` while adding `0` to `memAccessBytes`,
    and register-to-register `VPCOMPRESSD` emits no spurious memory effect. -/
public theorem ct_zero_masked_vector_mem_logs_addr_and_breaks_ctTraceEquiv :
    let addr1 : BitVec 64 := bufAddr
    let addr2 : BitVec 64 := bufAddr + 0x100#64
    let mAddr : MemAddr := { base := some .rdi }
    let s1 : State := { mkState [] AsmCore.Mem.empty { rdi := addr1 } RFlags.zero
      XmmRegFile.empty .x86_64_v4_crypto with kmasks := KMaskRegFile.empty }
    let s2 : State := { s1 with regs := { rdi := addr2 } }
    let k1Mask : EvexMask := { mask := .k1 }
    let vpmaskLoad : Instr := .vexMaskmovLoad .w256 .d .xmm0 .xmm1 mAddr
    let vpmaskStore : Instr := .vexMaskmovStore .w256 .d mAddr .xmm1 .xmm0
    let evexLoad : Instr := .evexMove (.vmovdqu .d32) .w512 (.reg .zmm0) (.mem mAddr) k1Mask
    let evexStore : Instr := .evexMove (.vmovdqu .d32) .w512 (.mem mAddr) (.reg .zmm0) k1Mask
    let evexPartial : Instr := .evexUnary (.vpmovExt .zxBD) .w512 .zmm0 (.mem mAddr) 0#8 k1Mask
    let evexBcast : Instr := .evexBroadcast (.vpbroadcast .d32) .w512 .zmm0 (.mem mAddr) k1Mask
    let evexCompMem : Instr := .evexCompressExpand true .d32 .w512 (.mem mAddr) (.reg .zmm0) k1Mask
    let evexExpMem : Instr := .evexCompressExpand false .d32 .w512 (.reg .zmm0) (.mem mAddr) k1Mask
    let evexCompReg : Instr := .evexCompressExpand true .d32 .w512 (.reg .zmm1) (.reg .zmm0) k1Mask
    instEffects s1 s1 vpmaskLoad 5 = [.memRead addr1 0] ∧
    memAccessBytes (instEffects s1 s1 vpmaskLoad 5) = 0 ∧
    ¬ ctTraceEquiv (instEffects s1 s1 vpmaskLoad 5) (instEffects s2 s2 vpmaskLoad 5) ∧
    instEffects s1 s1 vpmaskStore 5 = [.memWrite addr1 0] ∧
    memAccessBytes (instEffects s1 s1 vpmaskStore 5) = 0 ∧
    ¬ ctTraceEquiv (instEffects s1 s1 vpmaskStore 5) (instEffects s2 s2 vpmaskStore 5) ∧
    instEffects s1 s1 evexLoad 6 = [.memRead addr1 0] ∧
    ¬ ctTraceEquiv (instEffects s1 s1 evexLoad 6) (instEffects s2 s2 evexLoad 6) ∧
    instEffects s1 s1 evexStore 6 = [.memWrite addr1 0] ∧
    ¬ ctTraceEquiv (instEffects s1 s1 evexStore 6) (instEffects s2 s2 evexStore 6) ∧
    instEffects s1 s1 evexPartial 6 = [.memRead addr1 0] ∧
    instEffects s1 s1 evexBcast 6 = [.memRead addr1 0] ∧
    instEffects s1 s1 evexCompMem 6 = [.memWrite addr1 0] ∧
    ¬ ctTraceEquiv (instEffects s1 s1 evexCompMem 6) (instEffects s2 s2 evexCompMem 6) ∧
    instEffects s1 s1 evexExpMem 6 = [.memRead addr1 0] ∧
    ¬ ctTraceEquiv (instEffects s1 s1 evexExpMem 6) (instEffects s2 s2 evexExpMem 6) ∧
    instEffects s1 s1 evexCompReg 6 = [] := by
  intro addr1 addr2 mAddr s1 s2 k1Mask
    vpmaskLoad vpmaskStore evexLoad evexStore evexPartial evexBcast
    evexCompMem evexExpMem evexCompReg
  have hL1 : instEffects s1 s1 vpmaskLoad 5 = [.memRead addr1 0] := by decide +kernel
  have hL2 : instEffects s2 s2 vpmaskLoad 5 = [.memRead addr2 0] := by decide +kernel
  have hS1 : instEffects s1 s1 vpmaskStore 5 = [.memWrite addr1 0] := by decide +kernel
  have hS2 : instEffects s2 s2 vpmaskStore 5 = [.memWrite addr2 0] := by decide +kernel
  have hEL1 : instEffects s1 s1 evexLoad 6 = [.memRead addr1 0] := by decide +kernel
  have hEL2 : instEffects s2 s2 evexLoad 6 = [.memRead addr2 0] := by decide +kernel
  have hES1 : instEffects s1 s1 evexStore 6 = [.memWrite addr1 0] := by decide +kernel
  have hES2 : instEffects s2 s2 evexStore 6 = [.memWrite addr2 0] := by decide +kernel
  have hC1 : instEffects s1 s1 evexCompMem 6 = [.memWrite addr1 0] := by decide +kernel
  have hC2 : instEffects s2 s2 evexCompMem 6 = [.memWrite addr2 0] := by decide +kernel
  have hE1 : instEffects s1 s1 evexExpMem 6 = [.memRead addr1 0] := by decide +kernel
  have hE2 : instEffects s2 s2 evexExpMem 6 = [.memRead addr2 0] := by decide +kernel
  have hne : addr1 ≠ addr2 := by decide
  refine ⟨hL1, by rw [hL1]; rfl, ?_, hS1, by rw [hS1]; rfl, ?_,
          hEL1, ?_, hES1, ?_, by decide +kernel, by decide +kernel,
          hC1, ?_, hE1, ?_, by decide +kernel⟩
  · rintro ⟨t, h1, h2⟩; rw [hL1] at h1; rw [hL2] at h2
    simp [ctTrace?, ctEffect?] at h1 h2; rw [← h1] at h2; exact hne (by simpa using h2.symm)
  · rintro ⟨t, h1, h2⟩; rw [hS1] at h1; rw [hS2] at h2
    simp [ctTrace?, ctEffect?] at h1 h2; rw [← h1] at h2; exact hne (by simpa using h2.symm)
  · rintro ⟨t, h1, h2⟩; rw [hEL1] at h1; rw [hEL2] at h2
    simp [ctTrace?, ctEffect?] at h1 h2; rw [← h1] at h2; exact hne (by simpa using h2.symm)
  · rintro ⟨t, h1, h2⟩; rw [hES1] at h1; rw [hES2] at h2
    simp [ctTrace?, ctEffect?] at h1 h2; rw [← h1] at h2; exact hne (by simpa using h2.symm)
  · rintro ⟨t, h1, h2⟩; rw [hC1] at h1; rw [hC2] at h2
    simp [ctTrace?, ctEffect?] at h1 h2; rw [← h1] at h2; exact hne (by simpa using h2.symm)
  · rintro ⟨t, h1, h2⟩; rw [hE1] at h1; rw [hE2] at h2
    simp [ctTrace?, ctEffect?] at h1 h2; rw [← h1] at h2; exact hne (by simpa using h2.symm)

end X86.Testing.Conformance.CtEffectsCheck
