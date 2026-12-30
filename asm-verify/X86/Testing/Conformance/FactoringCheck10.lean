/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import X86.Trusted.Linux.Effects

/-!
# 10-Instruction Lifting Factoring Check (`X86.Testing.Conformance.FactoringCheck10`)

Machine-checked conformance check directly against `X86.Trusted` (`decode`, `execInstPure`, `Step`,
`stepEffects`, `syscallPreState`, `applySyscallResult`) across 10 representative x86-64 instructions
covering the 8 adversarial lifting shapes plus carry/conditional operations.
-/

namespace X86.Testing.Conformance.FactoringCheck10

open X86

public def codeBase : BitVec 64 := 0x400000#64
public def dataAddr : BitVec 64 := 0x100000#64
public def dstAddr  : BitVec 64 := 0x110000#64
public def stackPtr : BitVec 64 := 0x200000#64

public def mkState (code : List (BitVec 8)) (mem : X86.Memory := AsmCore.Mem.empty)
    (regs : RegFile := RegFile.empty) (rflags : RFlags := RFlags.zero)
    (xmms : XmmRegFile := XmmRegFile.empty) (rip : BitVec 64 := codeBase)
    (cpu : CpuProfile := .baseline) : State :=
  let mCode : X86.Memory :=
    ⟨fun a =>
      let off := (a - rip).toNat
      if h : off < code.length then
        some (some (AsmCore.Perm.rx, AsmCore.VmMeta.defaultMeta), code[off])
      else
        mem.cells a⟩
  { regs, xmms, rip, rflags, mem := mCode, cpu, os := default }

public def woPerm : AsmCore.Perm := ⟨false, true, false⟩

private theorem agrees_refl (res : EvalResult AsmCore.LinuxOsState AsmCore.LinuxVmMeta) :
    res.Agrees res.state :=
  ⟨fun _ _ => by split <;> rfl, rfl, rfl, rfl, rfl,
   ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl⟩,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 1. `add [rdi], eax` (`01 07`): RMW + read-fault effect guard -/

public theorem check1_add_mem_decode :
    decode [0x01#8, 0x07#8] =
      some (.alu .add .D32 (.mem { base := some .rdi }) (.reg .rax), 2) := by
  decide

public theorem check1_add_mem_rw_eval_and_effects :
    let m := (AsmCore.Mem.empty.mapFresh dataAddr 4 AsmCore.Perm.rw).write32 dataAddr 0x00000010#32
    let s := mkState [0x01#8, 0x07#8] m { rax := 0x00000025#64, rdi := dataAddr }
    let inst := Instr.alu .add .D32 (.mem { base := some .rdi }) (.reg .rax)
    let res := execInstPure inst 2 s
    res.state.status = .Running ∧
    res.state.rip = codeBase + 2#64 ∧
    res.state.mem.read32 dataAddr = 0x00000035#32 ∧
    res.state.rflags = { pf := true } ∧
    res.undefFlags = RFlagsMask.none ∧
    Step Program.pureMem s res.state ∧
    stepEffects Program.pureMem s res.state =
      [.pc codeBase, .memRead dataAddr 4, .memWrite dataAddr 4] := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
  exact Step.exec rfl (by decide) (by decide) (Or.inl rfl) (agrees_refl _)

public theorem check1_add_mem_read_fault_no_memWrite :
    let m := AsmCore.Mem.empty.mapFresh dataAddr 4 woPerm
    let s := mkState [0x01#8, 0x07#8] m { rax := 1#64, rdi := dataAddr }
    let inst := Instr.alu .add .D32 (.mem { base := some .rdi }) (.reg .rax)
    let res := execInstPure inst 2 s
    res.state.status ≠ .Running ∧
    stepEffects Program.pureMem s res.state = [.pc codeBase] ∧
    ∀ a n, Effect.memWrite a n ∉ stepEffects Program.pureMem s res.state := by
  intro m s inst res
  have heff : stepEffects Program.pureMem s res.state = [.pc codeBase] := by decide
  refine ⟨by decide, heff, ?_⟩
  intro a n h
  rw [heff] at h
  simp at h

/-! ## 2. `mov al, bl` (`88 D8`) & `mov ah, bl` (`88 DC`): partial-register preservation -/

public theorem check2_mov_al_bl :
    decode [0x88#8, 0xD8#8] = some (.mov .B8 (.reg8 .al) (.reg8 .bl), 2) ∧
    let s := mkState [0x88#8, 0xD8#8] AsmCore.Mem.empty
      { rax := 0x1122334455667788#64, rbx := 0x00000000000000AA#64 }
    let res := execInstPure (.mov .B8 (.reg8 .al) (.reg8 .bl)) 2 s
    res.state.readReg64 .rax = 0x11223344556677AA#64 ∧
    res.state.rip = codeBase + 2#64 ∧
    Step Program.pureMem s res.state := by
  refine ⟨by decide, rfl, rfl, ?_⟩
  exact Step.exec rfl (by decide) (by decide) (Or.inl rfl) (agrees_refl _)

public theorem check2_mov_ah_bl :
    decode [0x88#8, 0xDC#8] = some (.mov .B8 (.reg8 .ah) (.reg8 .bl), 2) ∧
    let s := mkState [0x88#8, 0xDC#8] AsmCore.Mem.empty
      { rax := 0x1122334455667788#64, rbx := 0x00000000000000BB#64 }
    let res := execInstPure (.mov .B8 (.reg8 .ah) (.reg8 .bl)) 2 s
    res.state.readReg64 .rax = 0x112233445566BB88#64 ∧
    res.state.rip = codeBase + 2#64 ∧
    Step Program.pureMem s res.state := by
  refine ⟨by decide, rfl, rfl, ?_⟩
  exact Step.exec rfl (by decide) (by decide) (Or.inl rfl) (agrees_refl _)

/-! ## 3. Flag tri-state (`inc`, `imul`, `bsf`, `shl cl`) -/

public theorem check3_inc_preserves_cf :
    decode [0x48#8, 0xFF#8, 0xC0#8] = some (.unary .inc .Q64 (.reg .rax), 3) ∧
    let sT := mkState [0x48#8, 0xFF#8, 0xC0#8] AsmCore.Mem.empty
      { rax := 0xFFFFFFFFFFFFFFFF#64 } { cf := true }
    let sF := mkState [0x48#8, 0xFF#8, 0xC0#8] AsmCore.Mem.empty
      { rax := 0xFFFFFFFFFFFFFFFF#64 } { cf := false }
    let rT := execInstPure (.unary .inc .Q64 (.reg .rax)) 3 sT
    let rF := execInstPure (.unary .inc .Q64 (.reg .rax)) 3 sF
    rT.state.readReg64 .rax = 0#64 ∧ rT.state.rflags.cf = true ∧ rT.state.rflags.zf = true ∧
    rF.state.readReg64 .rax = 0#64 ∧ rF.state.rflags.cf = false ∧ rF.state.rflags.zf = true ∧
    rT.undefFlags = RFlagsMask.none := by
  decide

public theorem check3_imul_undef_flags :
    decode [0x48#8, 0x0F#8, 0xAF#8, 0xC3#8] = some (.imul2 .Q64 .rax (.reg .rbx), 4) ∧
    let s := mkState [0x48#8, 0x0F#8, 0xAF#8, 0xC3#8] AsmCore.Mem.empty { rax := 7#64, rbx := 6#64 }
    let res := execInstPure (.imul2 .Q64 .rax (.reg .rbx)) 4 s
    let sOvf := mkState [0x48#8, 0x0F#8, 0xAF#8, 0xC3#8] AsmCore.Mem.empty
      { rax := 0x4000000000000000#64, rbx := 4#64 }
    let resOvf := execInstPure (.imul2 .Q64 .rax (.reg .rbx)) 4 sOvf
    let sFlipped := { res.state with
      rflags := { res.state.rflags with sf := true, zf := true, af := true, pf := true } }
    res.state.readReg64 .rax = 42#64 ∧
    res.state.rflags.cf = false ∧ res.state.rflags.of = false ∧
    resOvf.state.rflags.cf = true ∧ resOvf.state.rflags.of = true ∧
    res.undefFlags = { sf := true, zf := true, af := true, pf := true } ∧
    res.undefFlags.cf = false ∧ res.undefFlags.of = false ∧
    Step Program.pureMem s sFlipped := by
  refine ⟨by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  exact Step.exec rfl (by decide) (by decide) (Or.inl rfl)
    ⟨fun _ _ => by split <;> rfl, rfl, rfl, rfl, rfl,
     ⟨fun _ => rfl, by decide, by decide, by decide, by decide, fun _ => rfl, rfl⟩,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public theorem check3_bsf_zero_and_nonzero :
    decode [0x48#8, 0x0F#8, 0xBC#8, 0xC3#8] = some (.bsf .Q64 .rax (.reg .rbx), 4) ∧
    let s0 := mkState [0x48#8, 0x0F#8, 0xBC#8, 0xC3#8] AsmCore.Mem.empty
      { rax := 0xDEADBEEF#64, rbx := 0#64 }
    let r0 := execInstPure (.bsf .Q64 .rax (.reg .rbx)) 4 s0
    let s1 := mkState [0x48#8, 0x0F#8, 0xBC#8, 0xC3#8] AsmCore.Mem.empty
      { rax := 0xDEADBEEF#64, rbx := 0x18#64 }
    let r1 := execInstPure (.bsf .Q64 .rax (.reg .rbx)) 4 s1
    r0.state.rflags.zf = true ∧
    r0.state.readReg64 .rax = 0xDEADBEEF#64 ∧
    r0.undefGpr = 0#16 ∧
    r0.undefFlags = bsfBsrUndefFlags ∧
    r1.state.rflags.zf = false ∧
    r1.state.readReg64 .rax = 3#64 ∧
    r1.undefFlags = bsfBsrUndefFlags := by
  decide

public theorem check3_shl_cl_tristate :
    decode [0x48#8, 0xD3#8, 0xE0#8] = some (.shift .shl .Q64 (.reg .rax) .cl, 3) ∧
    let fInit : RFlags := { cf := true, pf := true, af := true, zf := true, sf := true, of := true }
    let s0 := mkState [0x48#8, 0xD3#8, 0xE0#8] AsmCore.Mem.empty
      { rax := 0x4000000000000000#64, rcx := 0#64 } fInit
    let s1 := mkState [0x48#8, 0xD3#8, 0xE0#8] AsmCore.Mem.empty
      { rax := 0x4000000000000000#64, rcx := 1#64 } fInit
    let s2 := mkState [0x48#8, 0xD3#8, 0xE0#8] AsmCore.Mem.empty
      { rax := 0x4000000000000000#64, rcx := 2#64 } fInit
    let r0 := execInstPure (.shift .shl .Q64 (.reg .rax) .cl) 3 s0
    let r1 := execInstPure (.shift .shl .Q64 (.reg .rax) .cl) 3 s1
    let r2 := execInstPure (.shift .shl .Q64 (.reg .rax) .cl) 3 s2
    r0.state.rflags = fInit ∧ r0.undefFlags = RFlagsMask.none ∧
    r1.state.readReg64 .rax = 0x8000000000000000#64 ∧
    r1.state.rflags.of = true ∧ r1.undefFlags.of = false ∧
    r2.state.readReg64 .rax = 0#64 ∧ r2.undefFlags.of = true := by
  decide

/-! ## 4. `rep movsq` (`F3 48 A5`): zero-count, loop iteration, and read-fault guard -/

public theorem check4_rep_movsq_decode :
    decode [0xF3#8, 0x48#8, 0xA5#8] = some (.movs .Q64 .rep, 3) := by
  decide

public theorem check4_rep_movsq_rcx0_no_mem :
    let s := mkState [0xF3#8, 0x48#8, 0xA5#8] AsmCore.Mem.empty
      { rcx := 0#64, rsi := dataAddr, rdi := dstAddr }
    let res := execInstPure (.movs .Q64 .rep) 3 s
    res.state.status = .Running ∧
    res.state.rip = codeBase + 3#64 ∧
    (∀ a n, Effect.memRead a n ∉ stepEffects Program.pureMem s res.state) ∧
    (∀ a n, Effect.memWrite a n ∉ stepEffects Program.pureMem s res.state) := by
  intro s res
  have heff : stepEffects Program.pureMem s res.state =
      [.pc codeBase, .nonDit [0#64, 0#64]] := by decide
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro a n h
    rw [heff] at h
    simp at h
  · intro a n h
    rw [heff] at h
    simp at h

public theorem check4_rep_movsq_step_self_loop :
    let m0 : X86.Memory :=
      ⟨fun a =>
        if (a - dataAddr).toNat < 8 then
          let shift := (a - dataAddr).toNat * 8
          some (some (AsmCore.Perm.ro, AsmCore.VmMeta.defaultMeta),
            (0x0123456789ABCDEF#64 >>> shift).truncate 8)
        else if (a - dstAddr).toNat < 8 then
          some (some (AsmCore.Perm.rw, AsmCore.VmMeta.defaultMeta), 0#8)
        else none⟩
    let s := mkState [0xF3#8, 0x48#8, 0xA5#8] m0
      { rcx := 2#64, rsi := dataAddr, rdi := dstAddr } { df := false }
    let res := execInstPure (.movs .Q64 .rep) 3 s
    res.state.status = .Running ∧
    res.state.mem.read64 dstAddr = 0x0123456789ABCDEF#64 ∧
    res.state.readReg64 .rsi = dataAddr + 8#64 ∧
    res.state.readReg64 .rdi = dstAddr + 8#64 ∧
    res.state.readReg64 .rcx = 1#64 ∧
    res.state.rip = s.rip ∧
    Step Program.pureMem s res.state ∧
    Effect.memRead dataAddr 8 ∈ stepEffects Program.pureMem s res.state ∧
    Effect.memWrite dstAddr 8 ∈ stepEffects Program.pureMem s res.state := by
  intro m0 s res
  have heff : stepEffects Program.pureMem s res.state =
      [.pc codeBase, .memRead dataAddr 8, .memWrite dstAddr 8,
       .nonDit [2#64, 0#64, 0x0123456789ABCDEF#64]] := by decide
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_, ?_⟩
  · exact Step.exec rfl (by decide) (by decide) (Or.inl rfl) (agrees_refl _)
  · rw [heff]; simp
  · rw [heff]; simp

public theorem check4_rep_movsq_read_fault_no_memWrite :
    let m := AsmCore.Mem.empty.mapFresh dstAddr 8 AsmCore.Perm.rw
    let s := mkState [0xF3#8, 0x48#8, 0xA5#8] m
      { rcx := 2#64, rsi := dataAddr, rdi := dstAddr }
    let res := execInstPure (.movs .Q64 .rep) 3 s
    res.state.status ≠ .Running ∧
    ∀ a n, Effect.memWrite a n ∉ stepEffects Program.pureMem s res.state := by
  intro m s res
  refine ⟨by decide, ?_⟩
  intro a n h
  have heff : stepEffects Program.pureMem s res.state =
      [.pc codeBase, .nonDit [2#64, 0#64]] := by decide
  rw [heff] at h
  simp at h

/-! ## 5. `push` / `pop [rsp+8]` / `call rel32` / `ret` -/

public theorem check5_push_rbx :
    decode [0x53#8] = some (.push .Q64 (.reg .rbx), 1) ∧
    let m := AsmCore.Mem.empty.mapFresh (stackPtr - 8#64) 16 AsmCore.Perm.rw
    let s := mkState [0x53#8] m { rsp := stackPtr, rbx := 0x0102030405060708#64 }
    let res := execInstPure (.push .Q64 (.reg .rbx)) 1 s
    res.state.readReg64 .rsp = stackPtr - 8#64 ∧
    res.state.mem.read64 (stackPtr - 8#64) = 0x0102030405060708#64 ∧
    res.state.rip = codeBase + 1#64 ∧
    stepEffects Program.pureMem s res.state = [.pc codeBase, .memWrite (stackPtr - 8#64) 8] := by
  decide

public theorem check5_pop_rsp_disp8_post_increment :
    decode [0x8F#8, 0x44#8, 0x24#8, 0x08#8] =
      some (.pop .Q64 (.mem { base := some .rsp, disp := 8#64 }), 4) ∧
    let m0 := AsmCore.Mem.empty.mapFresh stackPtr 24 AsmCore.Perm.rw
    let m1 := (m0.write64 stackPtr 0xCAFEBABE12345678#64).write64
      (stackPtr + 8#64) 0x1111111111111111#64
    let s := mkState [0x8F#8, 0x44#8, 0x24#8, 0x08#8] m1 { rsp := stackPtr }
    let inst := Instr.pop .Q64 (.mem { base := some .rsp, disp := 8#64 })
    let res := execInstPure inst 4 s
    res.state.status = .Running ∧
    res.state.readReg64 .rsp = stackPtr + 8#64 ∧
    res.state.mem.read64 (stackPtr + 8#64) = 0x1111111111111111#64 ∧
    res.state.mem.read64 (stackPtr + 16#64) = 0xCAFEBABE12345678#64 ∧
    stepEffects Program.pureMem s res.state =
      [.pc codeBase, .memRead stackPtr 8, .memWrite (stackPtr + 16#64) 8] := by
  decide

public theorem check5_call_rel32_and_ret :
    decode [0xE8#8, 0x10#8, 0x00#8, 0x00#8, 0x00#8] = some (.callRel 0x10#64, 5) ∧
    decode [0xC3#8] = some (.ret 0#16, 1) ∧
    let mCall := AsmCore.Mem.empty.mapFresh (stackPtr - 8#64) 16 AsmCore.Perm.rw
    let sCall := mkState [0xE8#8, 0x10#8, 0x00#8, 0x00#8, 0x00#8] mCall { rsp := stackPtr }
    let rCall := execInstPure (.callRel 0x10#64) 5 sCall
    let mRet := (AsmCore.Mem.empty.mapFresh stackPtr 8 AsmCore.Perm.rw).write64
      stackPtr 0x401234#64
    let sRet := mkState [0xC3#8] mRet { rsp := stackPtr }
    let rRet := execInstPure (.ret 0#16) 1 sRet
    rCall.state.readReg64 .rsp = stackPtr - 8#64 ∧
    rCall.state.mem.read64 (stackPtr - 8#64) = codeBase + 5#64 ∧
    rCall.state.rip = codeBase + 0x15#64 ∧
    stepEffects Program.pureMem sCall rCall.state =
      [.pc codeBase, .memWrite (stackPtr - 8#64) 8] ∧
    rRet.state.readReg64 .rsp = stackPtr + 8#64 ∧
    rRet.state.rip = 0x401234#64 ∧
    stepEffects Program.pureMem sRet rRet.state = [.pc codeBase, .memRead stackPtr 8] := by
  decide

/-! ## 6. 128-by-64 `div rcx` (`48 F7 F1`): quotient/remainder, faults, and full `.divOp` -/

public theorem check6_div_rcx_valid_faults_and_effect :
    decode [0x48#8, 0xF7#8, 0xF1#8] = some (.mulDiv .div .Q64 (.reg .rcx), 3) ∧
    let sOk := mkState [0x48#8, 0xF7#8, 0xF1#8] AsmCore.Mem.empty
      { rdx := 1#64, rax := 5#64, rcx := 2#64 }
    let rOk := execInstPure (.mulDiv .div .Q64 (.reg .rcx)) 3 sOk
    let sZero := mkState [0x48#8, 0xF7#8, 0xF1#8] AsmCore.Mem.empty
      { rdx := 0#64, rax := 5#64, rcx := 0#64 }
    let rZero := execInstPure (.mulDiv .div .Q64 (.reg .rcx)) 3 sZero
    let sOvf := mkState [0x48#8, 0xF7#8, 0xF1#8] AsmCore.Mem.empty
      { rdx := 2#64, rax := 0#64, rcx := 2#64 }
    let rOvf := execInstPure (.mulDiv .div .Q64 (.reg .rcx)) 3 sOvf
    rOk.state.status = .Running ∧
    rOk.state.readReg64 .rax = 0x8000000000000002#64 ∧
    rOk.state.readReg64 .rdx = 1#64 ∧
    rOk.undefFlags = RFlagsMask.all ∧
    rZero.state.status ≠ .Running ∧
    rOvf.state.status ≠ .Running ∧
    stepEffects Program.pureMem sOk rOk.state =
      [.pc codeBase, .divOp (.q64 1#64) false 5#64 2#64] := by
  decide

/-! ## 7. Aligned 128-bit SSE loads `movaps` (`0F 28 07`) & `movdqa` (`66 0F 6F 07`) -/

public theorem check7_movaps_aligned_and_unaligned :
    decode [0x0F#8, 0x28#8, 0x07#8] =
      some (.sseMove128 .movaps (.xmm .xmm0) (.mem { base := some .rdi }), 3) ∧
    let val : BitVec 128 := 0x01020304050607081112131415161718#128
    let m := (AsmCore.Mem.empty.mapFresh dataAddr 32 AsmCore.Perm.ro).write128 dataAddr val
    let inst := Instr.sseMove128 .movaps (.xmm .xmm0) (.mem { base := some .rdi })
    let sAligned := mkState [0x0F#8, 0x28#8, 0x07#8] m { rdi := dataAddr }
    let rAligned := execInstPure inst 3 sAligned
    let sUnaligned := mkState [0x0F#8, 0x28#8, 0x07#8] m { rdi := dataAddr + 8#64 }
    let rUnaligned := execInstPure inst 3 sUnaligned
    rAligned.state.status = .Running ∧
    rAligned.state.readXmm .xmm0 = val ∧
    stepEffects Program.pureMem sAligned rAligned.state =
      [.pc codeBase, .memRead dataAddr 16] ∧
    rUnaligned.state.status = .Exception "#GP: unaligned 128-bit SSE memory load" ∧
    stepEffects Program.pureMem sUnaligned rUnaligned.state = [.pc codeBase] := by
  decide

public theorem check7_movdqa_aligned_and_unaligned :
    decode [0x66#8, 0x0F#8, 0x6F#8, 0x07#8] =
      some (.sseMove128 .movdqa (.xmm .xmm0) (.mem { base := some .rdi }), 4) ∧
    let val : BitVec 128 := 0xAABBCCDDEEFF00112233445566778899#128
    let m := (AsmCore.Mem.empty.mapFresh dataAddr 32 AsmCore.Perm.ro).write128 dataAddr val
    let inst := Instr.sseMove128 .movdqa (.xmm .xmm0) (.mem { base := some .rdi })
    let sAligned := mkState [0x66#8, 0x0F#8, 0x6F#8, 0x07#8] m { rdi := dataAddr }
    let rAligned := execInstPure inst 4 sAligned
    let sUnaligned := mkState [0x66#8, 0x0F#8, 0x6F#8, 0x07#8] m { rdi := dataAddr + 4#64 }
    let rUnaligned := execInstPure inst 4 sUnaligned
    rAligned.state.status = .Running ∧
    rAligned.state.readXmm .xmm0 = val ∧
    stepEffects Program.pureMem sAligned rAligned.state =
      [.pc codeBase, .memRead dataAddr 16] ∧
    rUnaligned.state.status = .Exception "#GP: unaligned 128-bit SSE memory load" ∧
    stepEffects Program.pureMem sUnaligned rUnaligned.state = [.pc codeBase] := by
  decide

/-! ## 8. `syscall` (`0F 05`): `syscallPreState`, `applySyscallResult`, & `Step.exec_svc` -/

public theorem check8_syscall_decode_pre_and_return :
    decode [0x0F#8, 0x05#8] = some (.syscall, 2) ∧
    let f : RFlags := { cf := true, zf := true, of := true }
    let s := mkState [0x0F#8, 0x05#8] AsmCore.Mem.empty { rax := 39#64 } f
    let sPre := syscallPreState 2 s
    let sPost := applySyscallResult sPre { mem := sPre.mem, os := sPre.os, ret := 42#64 }
    sPre.readReg64 .rcx = codeBase + 2#64 ∧
    sPre.readReg64 .r11 = f.toBitVec64 ∧
    sPost.readReg64 .rax = 42#64 ∧
    sPost.rip = codeBase + 2#64 := by
  decide

public theorem check8_syscall_step_exec_svc :
    let svcFn : State → State := fun sPre =>
      applySyscallResult sPre { mem := sPre.mem, os := sPre.os, ret := 42#64 }
    let prog := Program.pureWithSvc (SvcRel.ofFn svcFn)
    let s := mkState [0x0F#8, 0x05#8] AsmCore.Mem.empty { rax := 39#64 }
    let sPost := ((wrapSvcState (syscallPreState 2 s) (svcFn (syscallPreState 2 s))).writeReg64
      .rcx 0x1111111111111111#64).writeReg64 .r11 0x2222222222222222#64
    Step prog s sPost ∧ sPost.readReg64 .rax = 42#64 ∧ sPost.rip = codeBase + 2#64 := by
  refine ⟨?_, rfl, rfl⟩
  exact Step.exec_svc rfl (by decide) ⟨_, _, _, rfl, rfl⟩

/-! ## 9. `cmovne eax, ebx` (`0F 45 C3`), `cmovne eax, [rdi]` (`0F 45 07`), & `jcc` (`75 08`) -/

public theorem check9_cmovne_zero_ext_and_mem_fault :
    decode [0x0F#8, 0x45#8, 0xC3#8] = some (.cmovcc .ne .D32 .rax (.reg .rbx), 3) ∧
    decode [0x0F#8, 0x45#8, 0x07#8] =
      some (.cmovcc .ne .D32 .rax (.mem { base := some .rdi }), 3) ∧
    let sFalse := mkState [0x0F#8, 0x45#8, 0xC3#8] AsmCore.Mem.empty
      { rax := 0xDEADBEEF12345678#64, rbx := 0xCAFEBABE87654321#64 } { zf := true }
    let rFalse := execInstPure (.cmovcc .ne .D32 .rax (.reg .rbx)) 3 sFalse
    let sTrue := mkState [0x0F#8, 0x45#8, 0xC3#8] AsmCore.Mem.empty
      { rax := 0xDEADBEEF12345678#64, rbx := 0xCAFEBABE87654321#64 } { zf := false }
    let rTrue := execInstPure (.cmovcc .ne .D32 .rax (.reg .rbx)) 3 sTrue
    let sMemFalse := mkState [0x0F#8, 0x45#8, 0x07#8] AsmCore.Mem.empty
      { rax := 0xDEADBEEF12345678#64, rdi := dataAddr } { zf := true }
    let rMemFalse := execInstPure (.cmovcc .ne .D32 .rax (.mem { base := some .rdi })) 3 sMemFalse
    rFalse.state.readReg64 .rax = 0x0000000012345678#64 ∧
    rTrue.state.readReg64 .rax = 0x0000000087654321#64 ∧
    rMemFalse.state.status ≠ .Running := by
  decide

public theorem check9_jcc_taken_and_fallthrough :
    decode [0x75#8, 0x08#8] = some (.jccRel .ne 8#64, 2) ∧
    let sTaken := mkState [0x75#8, 0x08#8] AsmCore.Mem.empty RegFile.empty { zf := false }
    let sFall := mkState [0x75#8, 0x08#8] AsmCore.Mem.empty RegFile.empty { zf := true }
    (execInstPure (.jccRel .ne 8#64) 2 sTaken).state.rip = codeBase + 10#64 ∧
    (execInstPure (.jccRel .ne 8#64) 2 sFall).state.rip = codeBase + 2#64 := by
  decide

/-! ## 10. `adc al, bl` (`10 D8`) & `sbb al, bl` (`18 D8`): carry/borrow wraparound boundaries -/

public theorem check10_adc_sbb_carry_boundaries :
    decode [0x10#8, 0xD8#8] = some (.alu .adc .B8 (.reg8 .al) (.reg8 .bl), 2) ∧
    decode [0x18#8, 0xD8#8] = some (.alu .sbb .B8 (.reg8 .al) (.reg8 .bl), 2) ∧
    let sAdc1 := mkState [0x10#8, 0xD8#8] AsmCore.Mem.empty
      { rax := 0xAABBCCDD000000FF#64, rbx := 0x00#64 } { cf := true }
    let rAdc1 := execInstPure (.alu .adc .B8 (.reg8 .al) (.reg8 .bl)) 2 sAdc1
    let sAdc2 := mkState [0x10#8, 0xD8#8] AsmCore.Mem.empty
      { rax := 0xAABBCCDD00000000#64, rbx := 0xFF#64 } { cf := true }
    let rAdc2 := execInstPure (.alu .adc .B8 (.reg8 .al) (.reg8 .bl)) 2 sAdc2
    let sSbb := mkState [0x18#8, 0xD8#8] AsmCore.Mem.empty
      { rax := 0xAABBCCDD00000000#64, rbx := 0xFF#64 } { cf := true }
    let rSbb := execInstPure (.alu .sbb .B8 (.reg8 .al) (.reg8 .bl)) 2 sSbb
    rAdc1.state.readReg64 .rax = 0xAABBCCDD00000000#64 ∧
    rAdc1.state.rflags = { cf := true, pf := true, af := true, zf := true } ∧
    rAdc2.state.readReg64 .rax = 0xAABBCCDD00000000#64 ∧
    rAdc2.state.rflags = { cf := true, pf := true, af := true, zf := true } ∧
    rSbb.state.readReg64 .rax = 0xAABBCCDD00000000#64 ∧
    rSbb.state.rflags = { cf := true, pf := true, af := true, zf := true } := by
  decide

/-! ## 11. `CpuProfile`-gated `CPUID`/`XGETBV`/`TZCNT`/`LZCNT` & Wave 1 instructions -/

public theorem check11_cpuid_xgetbv_and_profile_gating :
    decode [0x0F#8, 0xA2#8] = some (.cpuid, 2) ∧
    decode [0x0F#8, 0x01#8, 0xD0#8] = some (.xgetbv, 3) ∧
    let sCpuidBase := mkState [0x0F#8, 0xA2#8] AsmCore.Mem.empty { rax := 7#64, rcx := 0#64 }
      RFlags.zero XmmRegFile.empty codeBase .baseline
    let sCpuidV3 := mkState [0x0F#8, 0xA2#8] AsmCore.Mem.empty { rax := 7#64, rcx := 0#64 }
      RFlags.zero XmmRegFile.empty codeBase .x86_64_v3_crypto
    let rCpuidBase := execInstPure .cpuid 2 sCpuidBase
    let rCpuidV3 := execInstPure .cpuid 2 sCpuidV3
    let sXgetbvOk := mkState [0x0F#8, 0x01#8, 0xD0#8] AsmCore.Mem.empty { rcx := 0#64 }
      RFlags.zero XmmRegFile.empty codeBase .x86_64_v3_crypto
    let sXgetbvUd := mkState [0x0F#8, 0x01#8, 0xD0#8] AsmCore.Mem.empty { rcx := 0#64 }
      RFlags.zero XmmRegFile.empty codeBase .baseline
    let sXgetbvGp := mkState [0x0F#8, 0x01#8, 0xD0#8] AsmCore.Mem.empty { rcx := 1#64 }
      RFlags.zero XmmRegFile.empty codeBase .x86_64_v3_crypto
    -- TZCNT on 0: baseline falls back to BSF (preserves dst, ZF=1), v3 returns 64 (CF=1, ZF=0)
    let sTzBase := mkState [0xF3#8, 0x48#8, 0x0F#8, 0xBC#8, 0xC3#8] AsmCore.Mem.empty
      { rax := 0xDEADBEEF#64, rbx := 0#64 } RFlags.zero XmmRegFile.empty codeBase .baseline
    let sTzV3 := mkState [0xF3#8, 0x48#8, 0x0F#8, 0xBC#8, 0xC3#8] AsmCore.Mem.empty
      { rax := 0xDEADBEEF#64, rbx := 0#64 } RFlags.zero XmmRegFile.empty codeBase .x86_64_v3
    let rTzBase := execInstPure (.tzcnt .Q64 .rax (.reg .rbx)) 5 sTzBase
    let rTzV3 := execInstPure (.tzcnt .Q64 .rax (.reg .rbx)) 5 sTzV3
    rCpuidBase.state.readReg64 .rbx = 0#64 ∧
    (rCpuidV3.state.readReg64 .rbx &&& (1#64 <<< 3)) ≠ 0#64 ∧
    (rCpuidV3.state.readReg64 .rbx &&& (1#64 <<< 19)) ≠ 0#64 ∧
    (execInstPure .xgetbv 3 sXgetbvOk).state.readReg64 .rax = 7#64 ∧
    (execInstPure .xgetbv 3 sXgetbvUd).state.status = .Exception "#UD: xgetbv requires XSAVE and OSXSAVE" ∧
    (execInstPure .xgetbv 3 sXgetbvGp).state.status = .Exception "#GP: unsupported XCR index in xgetbv" ∧
    rTzBase.state.readReg64 .rax = 0xDEADBEEF#64 ∧ rTzBase.state.rflags.zf = true ∧
    rTzV3.state.readReg64 .rax = 64#64 ∧ rTzV3.state.rflags.cf = true := by
  decide

public theorem check11_wave1_bmi_adx_movbe_cmpxchg16b :
    let m0 := (AsmCore.Mem.empty.mapFresh dataAddr 32 AsmCore.Perm.rw).write128
      dataAddr (0x1122334455667788#64 ++ 0x99AABBCCDDEEFF00#64)
    let sPdep := mkState [0xC4#8, 0xE2#8, 0xF3#8, 0xF5#8, 0xC3#8] AsmCore.Mem.empty
      { rcx := 0x0000000000000005#64, rbx := 0x00000000000000AA#64 }
      RFlags.zero XmmRegFile.empty codeBase .x86_64_v3
    let rPdep := execInstPure (.pdep .Q64 .rax .rcx (.reg .rbx)) 5 sPdep
    let sAdcx := mkState [0x66#8, 0x48#8, 0x0F#8, 0x38#8, 0xF6#8, 0xC3#8] AsmCore.Mem.empty
      { rax := 0xFFFFFFFFFFFFFFFF#64, rbx := 1#64 }
      { cf := false, of := true } XmmRegFile.empty codeBase .x86_64_v3_crypto
    let rAdcx := execInstPure (.adcx .Q64 .rax (.reg .rbx)) 6 sAdcx
    let sCxOk := mkState [0x48#8, 0x0F#8, 0xC7#8, 0x0F#8] m0
      { rdi := dataAddr, rax := 0x99AABBCCDDEEFF00#64, rdx := 0x1122334455667788#64,
        rbx := 0x0102030405060708#64, rcx := 0xA0B0C0D0E0F01122#64 }
      RFlags.zero XmmRegFile.empty codeBase .x86_64_v2
    let rCxOk := execInstPure (.cmpxchg16b { base := some .rdi }) 4 sCxOk
    let sCxUnaligned := mkState [0x48#8, 0x0F#8, 0xC7#8, 0x0F#8] m0
      { rdi := dataAddr + 8#64 } RFlags.zero XmmRegFile.empty codeBase .x86_64_v2
    let rCxUnaligned := execInstPure (.cmpxchg16b { base := some .rdi }) 4 sCxUnaligned
    rPdep.state.readReg64 .rax = 0x22#64 ∧
    rAdcx.state.readReg64 .rax = 0#64 ∧
    rAdcx.state.rflags.cf = true ∧ rAdcx.state.rflags.of = true ∧
    rCxOk.state.status = .Running ∧ rCxOk.state.rflags.zf = true ∧
    rCxOk.state.mem.read128 dataAddr = (0xA0B0C0D0E0F01122#64 ++ 0x0102030405060708#64) ∧
    rCxUnaligned.state.status = .Exception "#GP: unaligned cmpxchg16b memory operand" := by
  decide

/-! ## 12. Wave 2A: SSE3/SSSE3/SSE4.1/SSE4.2 (`PSHUFB`, `PTEST`, `CRC32`, `PCMPESTRI`, `MOVNTDQA`, `LDDQU`) & `CpuProfile` Gating -/

set_option exponentiation.threshold 1024 in
public theorem check12_wave2a_sse42_and_profile_gating :
    -- Decode checks
    decode [0x66#8, 0x0F#8, 0x38#8, 0x00#8, 0xC1#8] =
      some (.ssePackedIntExt .pshufb .xmm0 (.xmm .xmm1), 5) ∧
    decode [0x66#8, 0x0F#8, 0x38#8, 0x17#8, 0xC1#8] =
      some (.ptest .xmm0 (.xmm .xmm1), 5) ∧
    decode [0xF2#8, 0x0F#8, 0x38#8, 0xF1#8, 0xC3#8] =
      some (.crc32 .D32 .D32 .rax (.reg .rbx), 5) ∧
    decode [0x66#8, 0x0F#8, 0x3A#8, 0x61#8, 0xC1#8, 0x08#8] =
      some (.pcmpStr (.estri false) .xmm0 (.xmm .xmm1) 0x08#8, 6) ∧
    decode [0x66#8, 0x0F#8, 0x38#8, 0x2A#8, 0x07#8] =
      some (.movntdqa .xmm0 { base := some .rdi }, 5) ∧
    decode [0xF2#8, 0x0F#8, 0xF0#8, 0x07#8] =
      some (.lddqu .xmm0 { base := some .rdi }, 4) ∧
    -- PSHUFB: SSSE3 evaluation + upper ZMM/kmask preservation + baseline #UD
    let hiInit : VecHiFile := { VecHiFile.empty with hi0 := 0x123456789ABCDEF#384 }
    let kInit : KMaskRegFile := { KMaskRegFile.empty with k1 := 0x55AA#64 }
    let sPshufbV2 : State :=
      { mkState [0x66#8, 0x0F#8, 0x38#8, 0x00#8, 0xC1#8] AsmCore.Mem.empty RegFile.empty
          RFlags.zero { xmm0 := 0x0F0E0D0C0B0A09080706050403020100#128,
                        xmm1 := 0x8000800180028003800480058006800F#128 }
          codeBase .x86_64_v2 with vecHi := hiInit, kmasks := kInit }
    let sPshufbBase := { sPshufbV2 with cpu := .baseline }
    let rPshufbV2 := execInstPure (.ssePackedIntExt .pshufb .xmm0 (.xmm .xmm1)) 5 sPshufbV2
    let rPshufbBase := execInstPure (.ssePackedIntExt .pshufb .xmm0 (.xmm .xmm1)) 5 sPshufbBase
    -- PTEST: SSE4.1 ZF/CF + baseline #UD
    let sPtestV2 := mkState [0x66#8, 0x0F#8, 0x38#8, 0x17#8, 0xC1#8] AsmCore.Mem.empty RegFile.empty
      { df := true } { xmm0 := 0x0F#128, xmm1 := 0x05#128 } codeBase .x86_64_v2
    let rPtestV2 := execInstPure (.ptest .xmm0 (.xmm .xmm1)) 5 sPtestV2
    let rPtestBase := execInstPure (.ptest .xmm0 (.xmm .xmm1)) 5 { sPtestV2 with cpu := .baseline }
    -- CRC32: SSE4.2 exact CRC32C of 0x31323334 ("1234") from 0 + baseline #UD
    let sCrcV2 := mkState [0xF2#8, 0x0F#8, 0x38#8, 0xF1#8, 0xC3#8] AsmCore.Mem.empty
      { rax := 0#64, rbx := 0x34333231#64 } RFlags.zero XmmRegFile.empty codeBase .x86_64_v2
    let rCrcV2 := execInstPure (.crc32 .D32 .D32 .rax (.reg .rbx)) 5 sCrcV2
    let rCrcBase := execInstPure (.crc32 .D32 .D32 .rax (.reg .rbx)) 5 { sCrcV2 with cpu := .baseline }
    -- PCMPESTRI: SSE4.2 equal-each (`imm = 0x08`) on matching prefix + baseline #UD
    let sPcmpV2 := mkState [0x66#8, 0x0F#8, 0x3A#8, 0x61#8, 0xC1#8, 0x08#8] AsmCore.Mem.empty
      { rax := 4#64, rdx := 4#64 } RFlags.zero
      { xmm0 := 0x00000000000000000000000064636261#128,
        xmm1 := 0x00000000000000000000000064635861#128 }
      codeBase .x86_64_v2
    let rPcmpV2 := execInstPure (.pcmpStr (.estri false) .xmm0 (.xmm .xmm1) 0x08#8) 6 sPcmpV2
    let rPcmpBase := execInstPure (.pcmpStr (.estri false) .xmm0 (.xmm .xmm1) 0x08#8) 6
      { sPcmpV2 with cpu := .baseline }
    -- MOVNTDQA (SSE4.1, 16B aligned) & LDDQU (SSE3, unaligned ok)
    let val : BitVec 128 := 0xAABBCCDDEEFF00112233445566778899#128
    let m := (AsmCore.Mem.empty.mapFresh dataAddr 32 AsmCore.Perm.ro).write128 dataAddr val
    let sNtAligned := mkState [0x66#8, 0x0F#8, 0x38#8, 0x2A#8, 0x07#8] m { rdi := dataAddr }
      RFlags.zero XmmRegFile.empty codeBase .x86_64_v2
    let sNtUnaligned := mkState [0x66#8, 0x0F#8, 0x38#8, 0x2A#8, 0x07#8] m { rdi := dataAddr + 4#64 }
      RFlags.zero XmmRegFile.empty codeBase .x86_64_v2
    let sLddquUnaligned := mkState [0xF2#8, 0x0F#8, 0xF0#8, 0x07#8] m { rdi := dataAddr + 4#64 }
      RFlags.zero XmmRegFile.empty codeBase .x86_64_v2
    rPshufbV2.state.status = .Running ∧
    rPshufbV2.state.readXmm .xmm0 = 0x0000000100020003000400050006000F#128 ∧
    rPshufbV2.state.vecHi = hiInit ∧
    rPshufbV2.state.kmasks = kInit ∧
    rPshufbBase.state.status = .Exception "#UD: SSE packed integer extension not enabled in CpuProfile" ∧
    rPtestV2.state.status = .Running ∧
    rPtestV2.state.rflags = { cf := true, zf := false, df := true } ∧
    rPtestBase.state.status = .Exception "#UD: ptest requires SSE4.1" ∧
    rCrcV2.state.status = .Running ∧
    rCrcV2.state.readReg64 .rax = (crc32cBits 0#32 0x34333231#64 32).zeroExtend 64 ∧
    rCrcBase.state.status = .Exception "#UD: crc32 requires SSE4.2" ∧
    rPcmpV2.state.status = .Running ∧
    rPcmpV2.state.readReg64 .rcx = 0#64 ∧
    rPcmpV2.state.rflags.cf = true ∧ rPcmpV2.state.rflags.zf = true ∧ rPcmpV2.state.rflags.sf = true ∧
    rPcmpBase.state.status = .Exception "#UD: pcmp*str* requires SSE4.2" ∧
    (execInstPure (.movntdqa .xmm0 { base := some .rdi }) 5 sNtAligned).state.readXmm .xmm0 = val ∧
    (execInstPure (.movntdqa .xmm0 { base := some .rdi }) 5 sNtUnaligned).state.status =
      .Exception "#GP: unaligned 128-bit SSE memory load" ∧
    (execInstPure (.movntdqa .xmm0 { base := some .rdi }) 5 { sNtAligned with cpu := .baseline }).state.status =
      .Exception "#UD: movntdqa requires SSE4.1" ∧
    (execInstPure (.lddqu .xmm0 { base := some .rdi }) 4 sLddquUnaligned).state.status = .Running ∧
    (execInstPure (.lddqu .xmm0 { base := some .rdi }) 4 { sLddquUnaligned with cpu := .baseline }).state.status =
      .Exception "#UD: lddqu requires SSE3" := by
  decide +kernel

/-! ## 13. Wave 2B: `VZEROUPPER`/`VZEROALL`, 256-bit `VPADDD`/`VPSHUFB`/`VPERMD`, `F16C`, `FMA3`, & `CpuProfile` Gating -/

set_option exponentiation.threshold 1024 in
public theorem check13_wave2b_avx2_f16c_fma3_and_profile_gating :
    -- Decode checks (both 2-byte 0xC5 and 3-byte 0xC4 VEX)
    decode [0xC5#8, 0xF8#8, 0x77#8] = some (.vzeroupper, 3) ∧
    decode [0xC5#8, 0xFC#8, 0x77#8] = some (.vzeroall, 3) ∧
    decode [0xC5#8, 0xF5#8, 0xFE#8, 0xC2#8] =
      some (.vexPackedInt .w256 (.padd .d32) .xmm0 .xmm1 (.xmm .xmm2), 4) ∧
    decode [0xC4#8, 0xE2#8, 0x75#8, 0x00#8, 0xC2#8] =
      some (.vexPackedIntExt .w256 .pshufb .xmm0 .xmm1 (.xmm .xmm2), 5) ∧
    decode [0xC4#8, 0xE2#8, 0x75#8, 0x36#8, 0xC2#8] =
      some (.vexPerm .w256 .vpermd .xmm0 .xmm1 (.xmm .xmm2) 0#8, 5) ∧
    decode [0xC4#8, 0xE2#8, 0x7D#8, 0x13#8, 0xC1#8] =
      some (.vcvtph2ps .w256 .xmm0 (.xmm .xmm1), 5) ∧
    decode [0xC4#8, 0xE3#8, 0x7D#8, 0x1D#8, 0xC8#8, 0x00#8] =
      some (.vcvtps2ph .w256 (.xmm .xmm0) .xmm1 0x00#8, 6) ∧
    decode [0xC4#8, 0xE2#8, 0x75#8, 0xA8#8, 0xC2#8] =
      some (.vexFma .fmadd .o213 .ps256 .xmm0 .xmm1 (.xmm .xmm2), 5) ∧
    -- VZEROUPPER / VZEROALL preserve zmm16..31 while zeroing upper/all of zmm0..15
    let z16 : BitVec 512 := (0xCAFE#256) ++ (0xBABE#256)
    let sV0 : State :=
      let base := mkState [0xC5#8, 0xF8#8, 0x77#8] AsmCore.Mem.empty RegFile.empty
        RFlags.zero XmmRegFile.empty codeBase .x86_64_v3
      ((base.writeYmm .xmm0 ((0xAAAA#128) ++ (0x1234#128))).writeYmm .xmm1 ((0xBBBB#128) ++ (0x5678#128))).writeZmm .zmm16 z16
    let rVzu := execInstPure .vzeroupper 3 sV0
    let rVza := execInstPure .vzeroall 3 sV0
    let rVzuUd := execInstPure .vzeroupper 3 { sV0 with cpu := .x86_64_v2 }
    -- 256-bit VPADDD: adds 8 dwords across both 128-bit lanes + requires AVX2 (v2 -> #UD)
    let yA : BitVec 256 := (8#32) ++ (7#32) ++ (6#32) ++ (5#32) ++ (4#32) ++ (3#32) ++ (2#32) ++ (1#32)
    let yB : BitVec 256 := (10#32) ++ (20#32) ++ (30#32) ++ (40#32) ++ (50#32) ++ (60#32) ++ (70#32) ++ (80#32)
    let sAdd : State :=
      ((mkState [0xC5#8, 0xF5#8, 0xFE#8, 0xC2#8] AsmCore.Mem.empty RegFile.empty
        RFlags.zero XmmRegFile.empty codeBase .x86_64_v3).writeYmm .xmm1 yA).writeYmm .xmm2 yB
    let rAdd := execInstPure (.vexPackedInt .w256 (.padd .d32) .xmm0 .xmm1 (.xmm .xmm2)) 4 sAdd
    let rAddNoAvx2 := execInstPure (.vexPackedInt .w256 (.padd .d32) .xmm0 .xmm1 (.xmm .xmm2)) 4
      { sAdd with cpu := { CpuProfile.x86_64_v3 with avx2 := false } }
    -- 256-bit VPSHUFB: independent per-128-bit lane shuffle
    let shufData : BitVec 256 :=
      (0x1F1E1D1C1B1A19181716151413121110#128) ++ (0x0F0E0D0C0B0A09080706050403020100#128)
    let shufCtrl : BitVec 256 :=
      (0x8000000000000000000000000000000F#128) ++ (0x80000000000000000000000000000001#128)
    let sShuf : State :=
      ((mkState [0xC4#8, 0xE2#8, 0x75#8, 0x00#8, 0xC2#8] AsmCore.Mem.empty RegFile.empty
        RFlags.zero XmmRegFile.empty codeBase .x86_64_v3).writeYmm .xmm1 shufData).writeYmm .xmm2 shufCtrl
    let rShuf := execInstPure (.vexPackedIntExt .w256 .pshufb .xmm0 .xmm1 (.xmm .xmm2)) 5 sShuf
    -- 256-bit VPERMD: cross-lane dword gather across all 8 dwords
    let permIdx : BitVec 256 := (0#32) ++ (1#32) ++ (2#32) ++ (3#32) ++ (4#32) ++ (5#32) ++ (6#32) ++ (7#32)
    let sPerm : State :=
      ((mkState [0xC4#8, 0xE2#8, 0x75#8, 0x36#8, 0xC2#8] AsmCore.Mem.empty RegFile.empty
        RFlags.zero XmmRegFile.empty codeBase .x86_64_v3).writeYmm .xmm1 permIdx).writeYmm .xmm2 yA
    let rPerm := execInstPure (.vexPerm .w256 .vpermd .xmm0 .xmm1 (.xmm .xmm2) 0#8) 5 sPerm
    -- F16C: VCVTPH2PS (128-bit) & VCVTPS2PH round-trip + f16c profile gating
    let f16Vec : BitVec 128 := 0#64 ++ (0x3800#16 ++ 0xC000#16 ++ 0x3E00#16 ++ 0x3C00#16)
    let f32Expected : BitVec 128 := 0x3F000000#32 ++ 0xC0000000#32 ++ 0x3FC00000#32 ++ 0x3F800000#32
    let sF16 : State :=
      (mkState [0xC4#8, 0xE2#8, 0x79#8, 0x13#8, 0xC1#8] AsmCore.Mem.empty RegFile.empty
        RFlags.zero { xmm1 := f16Vec } codeBase .x86_64_v3)
    let rPh2Ps := execInstPure (.vcvtph2ps .w128 .xmm0 (.xmm .xmm1)) 5 sF16
    let rPs2Ph := execInstPure (.vcvtps2ph .w128 (.xmm .xmm2) .xmm0 0x00#8) 6 rPh2Ps.state
    let rF16Ud := execInstPure (.vcvtph2ps .w128 .xmm0 (.xmm .xmm1)) 5
      { sF16 with cpu := { CpuProfile.x86_64_v3 with f16c := false } }
    -- FMA3: single-rounding VFMSUB213SS (1 + 2^-23)*(1 + 2^-23) - (1 + 2^-22) = 2^-46 (0x28800000)
    let sFma : State :=
      mkState [0xC4#8, 0xE2#8, 0x71#8, 0xAB#8, 0xC2#8] AsmCore.Mem.empty RegFile.empty
        RFlags.zero { xmm0 := 0x3F800001#128, xmm1 := 0x3F800001#128, xmm2 := 0x3F800002#128 }
        codeBase .x86_64_v3
    let rFma := execInstPure (.vexFma .fmsub .o213 .ss .xmm0 .xmm1 (.xmm .xmm2)) 5 sFma
    let rFmaUd := execInstPure (.vexFma .fmsub .o213 .ss .xmm0 .xmm1 (.xmm .xmm2)) 5
      { sFma with cpu := { CpuProfile.x86_64_v3 with fma := false } }
    rVzu.state.status = .Running ∧
    rVzu.state.readYmm .xmm0 = ((0#128) ++ (0x1234#128)) ∧
    rVzu.state.readYmm .xmm1 = ((0#128) ++ (0x5678#128)) ∧
    rVzu.state.readZmm .zmm16 = z16 ∧
    rVza.state.status = .Running ∧
    rVza.state.readYmm .xmm0 = 0#256 ∧
    rVza.state.readYmm .xmm1 = 0#256 ∧
    rVza.state.readZmm .zmm16 = z16 ∧
    rVzuUd.state.status = .Exception "#UD: vzeroupper requires AVX" ∧
    rAdd.state.readYmm .xmm0 =
      ((18#32) ++ (27#32) ++ (36#32) ++ (45#32) ++ (54#32) ++ (63#32) ++ (72#32) ++ (81#32)) ∧
    rAddNoAvx2.state.status = .Exception "#UD: VEX packed integer op requires AVX/AVX2" ∧
    rShuf.state.readYmm .xmm0 =
      ((0x0010101010101010101010101010101F#128) ++ (0x00000000000000000000000000000001#128)) ∧
    rPerm.state.readYmm .xmm0 =
      ((1#32) ++ (2#32) ++ (3#32) ++ (4#32) ++ (5#32) ++ (6#32) ++ (7#32) ++ (8#32)) ∧
    rPh2Ps.state.readXmm .xmm0 = f32Expected ∧
    rPs2Ph.state.readXmm .xmm2 = f16Vec ∧
    rF16Ud.state.status = .Exception "#UD: vcvtph2ps requires AVX and F16C" ∧
    (rFma.state.readXmm .xmm0).extractLsb' 0 32 = 0x28800000#32 ∧
    rFmaUd.state.status = .Exception "#UD: FMA3 requires AVX and FMA" := by
  decide +kernel

/-! ## 14. Wave 3A: `AES-NI`/`VAES`, `PCLMULQDQ`/`VPCLMULQDQ`, `SHA-NI`, `GFNI`, `CLFLUSH*`, & `Step.exec_nondet` Witnesses -/

/-- Wave 3A decode, kernel evaluation, `CLFLUSH*` `#PF`/`#UD` + 0-byte `.memRead`, and
    `CpuProfile` feature-gating checks. -/
public theorem check14_wave3a_crypto_cache_and_profile_gating :
    decode [0x66#8, 0x0F#8, 0x38#8, 0xDC#8, 0xC1#8] = some (.aesRound .enc .xmm0 (.xmm .xmm1), 5) ∧
    decode [0xC4#8, 0xE2#8, 0x75#8, 0xDC#8, 0xC2#8] = some (.vaesRound .w256 .enc .xmm0 .xmm1 (.xmm .xmm2), 5) ∧
    decode [0x66#8, 0x0F#8, 0x3A#8, 0x44#8, 0xC1#8, 0x00#8] = some (.pclmulqdq .xmm0 (.xmm .xmm1) 0x00#8, 6) ∧
    decode [0xC4#8, 0xE3#8, 0x75#8, 0x44#8, 0xC2#8, 0x11#8] = some (.vpclmulqdq .w256 .xmm0 .xmm1 (.xmm .xmm2) 0x11#8, 6) ∧
    decode [0x0F#8, 0x38#8, 0xCB#8, 0xCA#8] = some (.shaOp .sha256Rnds2 .xmm1 (.xmm .xmm2), 4) ∧
    decode [0x0F#8, 0x3A#8, 0xCC#8, 0xC1#8, 0x00#8] = some (.sha1Rnds4 .xmm0 (.xmm .xmm1) 0x00#8, 5) ∧
    decode [0x66#8, 0x0F#8, 0x38#8, 0xCF#8, 0xC1#8] = some (.gf2p8Mul .xmm0 (.xmm .xmm1), 5) ∧
    decode [0xC4#8, 0xE3#8, 0xF5#8, 0xCE#8, 0xC2#8, 0x63#8] = some (.vgf2p8Affine .w256 .affine .xmm0 .xmm1 (.xmm .xmm2) 0x63#8, 6) ∧
    decode [0x48#8, 0x0F#8, 0xC7#8, 0xF0#8] = some (.rdrand .Q64 .rax, 4) ∧
    decode [0x48#8, 0x0F#8, 0xC7#8, 0xF8#8] = some (.rdseed .Q64 .rax, 4) ∧
    decode [0x0F#8, 0x31#8] = some (.rdtsc, 2) ∧
    decode [0x0F#8, 0x01#8, 0xF9#8] = some (.rdtscp, 3) ∧
    decode [0x0F#8, 0xAE#8, 0x3F#8] = some (.cacheFlush .clflush { base := some .rdi }, 3) ∧
    decode [0x66#8, 0x0F#8, 0xAE#8, 0x3F#8] = some (.cacheFlush .clflushopt { base := some .rdi }, 4) ∧
    decode [0x66#8, 0x0F#8, 0xAE#8, 0x37#8] = some (.cacheFlush .clwb { base := some .rdi }, 4) ∧
    -- GF2P8MULB: 0x57 * 0x83 = 0xC1 in GF(2^8) mod 0x11B (FIPS-197 §4.2)
    let sGf := mkState [0x66#8, 0x0F#8, 0x38#8, 0xCF#8, 0xC1#8] AsmCore.Mem.empty RegFile.empty
      RFlags.zero { xmm0 := 0x57#128, xmm1 := 0x83#128 } codeBase .x86_64_v4_crypto
    let rGf := execInstPure (.gf2p8Mul .xmm0 (.xmm .xmm1)) 5 sGf
    let rGfUd := execInstPure (.gf2p8Mul .xmm0 (.xmm .xmm1)) 5 { sGf with cpu := .x86_64_v3_crypto }
    -- PCLMULQDQ: (x^2 + 1) * (x + 1) = x^3 + x^2 + x + 1 (0x05 * 0x03 = 0x0F)
    let sPcl := mkState [0x66#8, 0x0F#8, 0x3A#8, 0x44#8, 0xC1#8, 0x00#8] AsmCore.Mem.empty RegFile.empty
      RFlags.zero { xmm0 := 0x05#128, xmm1 := 0x03#128 } codeBase .x86_64_v3_crypto
    let rPcl := execInstPure (.pclmulqdq .xmm0 (.xmm .xmm1) 0x00#8) 6 sPcl
    let rPclUd := execInstPure (.pclmulqdq .xmm0 (.xmm .xmm1) 0x00#8) 6 { sPcl with cpu := .x86_64_v3 }
    -- CLFLUSH / CLFLUSHOPT / CLWB: mapped ok + 0-byte .memRead, unmapped -> #PF, disabled -> #UD
    let mRo := AsmCore.Mem.empty.mapFresh dataAddr 1 AsmCore.Perm.ro
    let sClfOk := mkState [0x0F#8, 0xAE#8, 0x3F#8] mRo { rdi := dataAddr } RFlags.zero XmmRegFile.empty codeBase .baseline
    let sClfPf := mkState [0x0F#8, 0xAE#8, 0x3F#8] AsmCore.Mem.empty { rdi := dataAddr } RFlags.zero XmmRegFile.empty codeBase .baseline
    let sClwbOk := mkState [0x66#8, 0x0F#8, 0xAE#8, 0x37#8] mRo { rdi := dataAddr } RFlags.zero XmmRegFile.empty codeBase .x86_64_v4_crypto
    let sClwbUd := mkState [0x66#8, 0x0F#8, 0xAE#8, 0x37#8] mRo { rdi := dataAddr } RFlags.zero XmmRegFile.empty codeBase .x86_64_v3_crypto
    let rClfOk := execInstPure (.cacheFlush .clflush { base := some .rdi }) 3 sClfOk
    let rClfPf := execInstPure (.cacheFlush .clflush { base := some .rdi }) 3 sClfPf
    let rClwbOk := execInstPure (.cacheFlush .clwb { base := some .rdi }) 4 sClwbOk
    let rClwbUd := execInstPure (.cacheFlush .clwb { base := some .rdi }) 4 sClwbUd
    rGf.state.readXmm .xmm0 = 0xC1#128 ∧
    rGfUd.state.status = .Exception "#UD: gf2p8mulb requires GFNI" ∧
    rPcl.state.readXmm .xmm0 = 0x0F#128 ∧
    rPclUd.state.status = .Exception "#UD: pclmulqdq requires PCLMULQDQ" ∧
    rClfOk.state.status = .Running ∧
    rClfOk.state.rip = codeBase + 3#64 ∧
    stepEffects Program.pureMem sClfOk rClfOk.state = [.pc codeBase, .memRead dataAddr 0] ∧
    rClfPf.state.status = .Exception "#PF: unreadable memory (cache flush)" ∧
    rClwbOk.state.status = .Running ∧
    rClwbOk.state.rip = codeBase + 4#64 ∧
    stepEffects Program.pureMem sClwbOk rClwbOk.state = [.pc codeBase, .memRead dataAddr 0] ∧
    rClwbUd.state.status = .Exception "#UD: clwb requires CLWB" := by
  refine ⟨by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro sGf rGf rGfUd sPcl rPcl rPclUd mRo sClfOk sClfPf sClwbOk sClwbUd rClfOk rClfPf rClwbOk rClwbUd
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide,
         by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Relational `Step.exec_nondet` witnesses for `RDRAND`, `RDSEED`, `RDTSC`, and `RDTSCP`:
    - `RDRAND`/`RDSEED`: both `CF = 0` retry (zeroing dst) AND `CF = 1` entropy sample transitions
      step via `Step.exec_nondet`, preserving `DF` and clearing `OF/SF/ZF/AF/PF`, while disabled
      `CpuProfile` faults `#UD` via `Step.exec`.
    - `RDTSC`/`RDTSCP`: arbitrary `(lo, hi)` (and `aux` for `RDTSCP`) step via `Step.exec_nondet`,
      while disabled `RDTSCP` faults `#UD` via `Step.exec`. -/
public theorem check14_wave3a_nondet_step_witnesses :
    -- RDRAND rax (48 0F C7 F0)
    let fInit : RFlags := { cf := true, pf := true, af := true, zf := true, sf := true, of := true, df := true }
    let fRetry : RFlags := { cf := false, pf := false, af := false, zf := false, sf := false, of := false, df := true }
    let fOk : RFlags := { cf := true, pf := false, af := false, zf := false, sf := false, of := false, df := true }
    let sRdr := mkState [0x48#8, 0x0F#8, 0xC7#8, 0xF0#8] AsmCore.Mem.empty
      { rax := 0xDEADBEEFCAFEBABE#64 } fInit XmmRegFile.empty codeBase .x86_64_v3_crypto
    let sRdrRetry := ((sRdr.writeRegSize .Q64 .rax 0#64).setRFlags fRetry).setRip (codeBase + 4#64)
    let sRdrSample := ((sRdr.writeRegSize .Q64 .rax 0x123456789ABCDEF0#64).setRFlags fOk).setRip (codeBase + 4#64)
    let sRdrDis := { sRdr with cpu := .x86_64_v3 }
    -- RDSEED eax (0F C7 F8)
    let sRds := mkState [0x0F#8, 0xC7#8, 0xF8#8] AsmCore.Mem.empty
      { rax := 0xFFFFFFFF11111111#64 } fInit XmmRegFile.empty codeBase .x86_64_v3_crypto
    let sRdsRetry := ((sRds.writeRegSize .D32 .rax 0#64).setRFlags fRetry).setRip (codeBase + 3#64)
    let sRdsSample := ((sRds.writeRegSize .D32 .rax 0x00000000CAFEBABE#64).setRFlags fOk).setRip (codeBase + 3#64)
    -- RDTSC (0F 31) & RDTSCP (0F 01 F9)
    let sTsc := mkState [0x0F#8, 0x31#8] AsmCore.Mem.empty
      { rax := 0xFFFFFFFFFFFFFFFF#64, rdx := 0xFFFFFFFFFFFFFFFF#64 } RFlags.zero XmmRegFile.empty codeBase .baseline
    let sTscPost := ((sTsc.writeReg32 .rax 0x11223344#32).writeReg32 .rdx 0x55667788#32).setRip (codeBase + 2#64)
    let sTscp := mkState [0x0F#8, 0x01#8, 0xF9#8] AsmCore.Mem.empty
      { rax := 1#64, rdx := 2#64, rcx := 3#64 } RFlags.zero XmmRegFile.empty codeBase .x86_64_v3_crypto
    let sTscpPost := (((sTscp.writeReg32 .rax 0xAABBCCDD#32).writeReg32 .rdx 0x13579BDF#32).writeReg32 .rcx 0x00000007#32).setRip (codeBase + 3#64)
    let sTscpDis := { sTscp with cpu := .x86_64_v3 }
    Step Program.pureMem sRdr sRdrRetry ∧
    Step Program.pureMem sRdr sRdrSample ∧
    sRdrRetry.readReg64 .rax = 0#64 ∧ sRdrRetry.rflags.cf = false ∧ sRdrRetry.rflags.df = true ∧
    sRdrSample.readReg64 .rax = 0x123456789ABCDEF0#64 ∧ sRdrSample.rflags.cf = true ∧
    Step Program.pureMem sRdrDis (execInstPure (.rdrand .Q64 .rax) 4 sRdrDis).state ∧
    (execInstPure (.rdrand .Q64 .rax) 4 sRdrDis).state.status = .Exception "#UD: rdrand requires RDRAND" ∧
    Step Program.pureMem sRds sRdsRetry ∧
    Step Program.pureMem sRds sRdsSample ∧
    sRdsSample.readReg64 .rax = 0x00000000CAFEBABE#64 ∧
    Step Program.pureMem sTsc sTscPost ∧
    sTscPost.readReg64 .rax = 0x0000000011223344#64 ∧
    sTscPost.readReg64 .rdx = 0x0000000055667788#64 ∧
    Step Program.pureMem sTscp sTscpPost ∧
    sTscpPost.readReg64 .rcx = 0x0000000000000007#64 ∧
    Step Program.pureMem sTscpDis (execInstPure .rdtscp 3 sTscpDis).state ∧
    (execInstPure .rdtscp 3 sTscpDis).state.status = .Exception "#UD: rdtscp requires RDTSCP" := by
  refine ⟨?_, ?_, rfl, rfl, rfl, rfl, rfl, ?_, rfl, ?_, ?_, rfl, ?_, rfl, rfl, ?_, rfl, ?_, rfl⟩
  · exact Step.exec_nondet (inst := .rdrand .Q64 .rax) (len := 4) rfl (by decide) rfl ⟨rfl, Or.inl rfl⟩
  · exact Step.exec_nondet (inst := .rdrand .Q64 .rax) (len := 4) rfl (by decide) rfl ⟨rfl, Or.inr ⟨0x123456789ABCDEF0#64, rfl⟩⟩
  · exact Step.exec rfl (by decide) (by decide) (Or.inr (by decide)) (agrees_refl _)
  · exact Step.exec_nondet (inst := .rdseed .D32 .rax) (len := 3) rfl (by decide) rfl ⟨rfl, Or.inl rfl⟩
  · exact Step.exec_nondet (inst := .rdseed .D32 .rax) (len := 3) rfl (by decide) rfl ⟨rfl, Or.inr ⟨0xCAFEBABE#64, rfl⟩⟩
  · exact Step.exec_nondet (inst := .rdtsc) (len := 2) rfl (by decide) rfl ⟨0x11223344#32, 0x55667788#32, rfl⟩
  · exact Step.exec_nondet (inst := .rdtscp) (len := 3) rfl (by decide) rfl ⟨rfl, 0xAABBCCDD#32, 0x13579BDF#32, 0x00000007#32, rfl⟩
  · exact Step.exec rfl (by decide) (by decide) (Or.inr (by decide)) (agrees_refl _)

/-! ## Wave 3B: VEX Opmask, EVEX Masked Fault-Suppression, & Dense Compress Step Checks -/

public theorem wave3b_opmask_and_evex_step_checks :
    -- 1. KANDW k1, k2, k3 (C4 E1 6C 41 CB): computes 16-bit AND and zero-extends to 64 bits
    let sKand := { mkState [0xC4#8, 0xE1#8, 0x6C#8, 0x41#8, 0xCB#8] AsmCore.Mem.empty
      RegFile.empty RFlags.zero XmmRegFile.empty codeBase .x86_64_v4_crypto with
      kmasks := { KMaskRegFile.empty with k2 := 0xFFFF00FF#64, k3 := 0xFFFF0F0F#64 } }
    let rKand := execInstPure (.opmaskBin .kand .W16 .k1 .k2 .k3) 5 sKand
    -- 2. VPADDD zmm16{k1}{z}, zmm17, [rdi] (62 E1 75 C1 FE 07) with sparse memory (only lanes 0 & 2 mapped!)
    let buf : BitVec 64 := 0x500000#64
    let mSparse := (((AsmCore.Mem.empty.mapFresh buf 4 AsmCore.Perm.ro).write32 buf 10#32).mapFresh
      (buf + 8#64) 4 AsmCore.Perm.ro).write32 (buf + 8#64) 20#32
    let z17Val : BitVec 512 := (3#512 <<< 64) ||| (99#512 <<< 32) ||| 1#512
    let sAdd := { mkState [0x62#8, 0xE1#8, 0x75#8, 0xC1#8, 0xFE#8, 0x07#8] mSparse
      { rdi := buf } RFlags.zero XmmRegFile.empty codeBase .x86_64_v4_crypto with
      vecHi := VecHiFile.empty.setZ16_31 .zmm17 z17Val
      kmasks := { KMaskRegFile.empty with k1 := 0x5#64 } }
    let rAdd := execInstPure (.evexBin (.vpadd .d32) .w512 .zmm16 .zmm17 (.mem { base := some .rdi })
      { mask := .k1, zeroing := true }) 6 sAdd
    -- 3. VPCOMPRESSD [rdi]{k1}, zmm0 (62 F2 7D 49 8B 07) writes only 8 dense bytes (lanes 0 & 2)
    let m8 := AsmCore.Mem.empty.mapFresh buf 8 AsmCore.Perm.rw
    let sComp := { mkState [0x62#8, 0xF2#8, 0x7D#8, 0x49#8, 0x8B#8, 0x07#8] m8
      { rdi := buf } RFlags.zero { xmm0 := (0x33333333#128 <<< 64) ||| (0x22222222#128 <<< 32) ||| 0x11111111#128 }
      codeBase .x86_64_v4_crypto with
      kmasks := { KMaskRegFile.empty with k1 := 0x5#64 } }
    let rComp := execInstPure (.evexCompressExpand true .d32 .w512 (.mem { base := some .rdi })
      (.reg .zmm0) { mask := .k1 }) 6 sComp
    -- 4. Disabled AVX-512 profile triggers #UD
    let sDis := { sKand with cpu := .x86_64_v3_crypto }
    let rDis := execInstPure (.opmaskBin .kand .W16 .k1 .k2 .k3) 5 sDis
    Step Program.pureMem sKand rKand.state ∧
    rKand.state.readKMask .k1 = 0x000000000000000F#64 ∧
    Step Program.pureMem sAdd rAdd.state ∧
    rAdd.state.status = .Running ∧
    zmmLane (rAdd.state.readZmm .zmm16) 32 0 = 11#32 ∧
    zmmLane (rAdd.state.readZmm .zmm16) 32 1 = 0#32 ∧
    zmmLane (rAdd.state.readZmm .zmm16) 32 2 = 23#32 ∧
    Step Program.pureMem sComp rComp.state ∧
    rComp.state.mem.read32 buf = 0x11111111#32 ∧
    rComp.state.mem.read32 (buf + 4#64) = 0x33333333#32 ∧
    Step Program.pureMem sDis rDis.state ∧
    rDis.state.status = .Exception "#UD: opmask ALU requires AVX-512F/DQ/BW" := by
  refine ⟨?_, by decide +kernel, ?_, by decide +kernel, by decide +kernel, by decide +kernel,
          by decide +kernel, ?_, by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩
  · exact Step.exec rfl (by decide +kernel) (by decide +kernel) (Or.inl rfl) (agrees_refl _)
  · exact Step.exec rfl (by decide +kernel) (by decide +kernel) (Or.inl rfl) (agrees_refl _)
  · exact Step.exec rfl (by decide +kernel) (by decide +kernel) (Or.inl rfl) (agrees_refl _)
  · exact Step.exec rfl (by decide +kernel) (by decide +kernel) (Or.inr (by decide +kernel)) (agrees_refl _)

/-! ## Soundness & Nondeterminism Regression Checks -/

/-- `CPUID` and `XGETBV` are classified as `isNondetHw = true` and transition relationally via
    `NondetHwStep`: real-world hardware responses (`max_leaf = 0x16`, `HTT=1`, non-zero APIC ID,
    `XCR0` with `PKRU` bit 9 = `0x207`) are accepted, while wrong modeled feature / `XCR0` bits
    are rejected. -/
public theorem check15_cpuid_xgetbv_nondet_hw_step :
    Instr.isNondetHw .cpuid = true ∧
    Instr.isNondetHw .xgetbv = true ∧
    let sCpuid0 := mkState [0x0F#8, 0xA2#8] AsmCore.Mem.empty { rax := 0#64, rcx := 0#64 }
      RFlags.zero XmmRegFile.empty codeBase .x86_64_v3_crypto
    let sCpuid0Real := ((((sCpuid0.writeReg32 .rax 0x16#32).writeReg32 .rbx 0x756E6547#32).writeReg32
      .rcx 0x6C65746E#32).writeReg32 .rdx 0x49656E69#32).setRip (codeBase + 2#64)
    let sCpuid0Bad := ((((sCpuid0.writeReg32 .rax 6#32).writeReg32 .rbx 0#32).writeReg32
      .rcx 0#32).writeReg32 .rdx 0#32).setRip (codeBase + 2#64)
    let (_, _, refEcx1, refEdx1) := CpuProfile.x86_64_v3_crypto.cpuidLeaf 1#32 0#32
    let sCpuid1 := mkState [0x0F#8, 0xA2#8] AsmCore.Mem.empty { rax := 1#64, rcx := 0#64 }
      RFlags.zero XmmRegFile.empty codeBase .x86_64_v3_crypto
    let sCpuid1Real := ((((sCpuid1.writeReg32 .rax 0x000A0652#32).writeReg32 .rbx 0x05100800#32).writeReg32
      .rcx refEcx1).writeReg32 .rdx (refEdx1 ||| (1#32 <<< 28))).setRip (codeBase + 2#64)
    let sCpuid1Wrong := ((((sCpuid1.writeReg32 .rax 0x000A0652#32).writeReg32 .rbx 0x05100800#32).writeReg32
      .rcx (refEcx1 &&& ~~~(1#32 <<< 28))).writeReg32 .rdx refEdx1).setRip (codeBase + 2#64)
    let sXgetbv := mkState [0x0F#8, 0x01#8, 0xD0#8] AsmCore.Mem.empty { rcx := 0#64 }
      RFlags.zero XmmRegFile.empty codeBase .x86_64_v3_crypto
    let sXgetbvPkru := ((sXgetbv.writeReg32 .rax 0x207#32).writeReg32 .rdx 0#32).setRip (codeBase + 3#64)
    Step Program.pureMem sCpuid0 sCpuid0Real ∧
    ¬ NondetHwStep .cpuid 2 sCpuid0 sCpuid0Bad ∧
    Step Program.pureMem sCpuid1 sCpuid1Real ∧
    ¬ NondetHwStep .cpuid 2 sCpuid1 sCpuid1Wrong ∧
    Step Program.pureMem sXgetbv sXgetbvPkru ∧
    ¬ CpuProfile.x86_64_v3_crypto.xcr0Agrees 0x203#64 := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, by unfold CpuProfile.xcr0Agrees; decide⟩
  · exact Step.exec_nondet (inst := .cpuid) (len := 2) rfl (by decide) rfl
      ⟨0x16#32, 0x756E6547#32, 0x6C65746E#32, 0x49656E69#32,
       ⟨by decide, trivial⟩, rfl⟩
  · rintro ⟨eax, ebx, ecx, edx, hag, heq⟩
    have hrax := congrArg (fun st => st.regs.rax.truncate 32) heq
    have heax : eax = 6#32 := by
      simpa [CpuState.writeReg32, CpuState.setRip, RegFile.set] using hrax.symm
    subst heax
    exact absurd hag.1 (by decide)
  · exact Step.exec_nondet (inst := .cpuid) (len := 2) rfl (by decide) rfl
      ⟨0x000A0652#32, 0x05100800#32, (CpuProfile.x86_64_v3_crypto.cpuidLeaf 1#32 0#32).2.2.1,
       (CpuProfile.x86_64_v3_crypto.cpuidLeaf 1#32 0#32).2.2.2 ||| (1#32 <<< 28),
       ⟨by decide, by decide⟩, rfl⟩
  · rintro ⟨eax, ebx, ecx, edx, hag, heq⟩
    have hrcx := congrArg (fun st => st.regs.rcx.truncate 32) heq
    simp [CpuState.writeReg32, CpuState.setRip, RegFile.set] at hrcx
    rw [← hrcx] at hag
    exact absurd hag.1 (by decide)
  · exact Step.exec_nondet (inst := .xgetbv) (len := 3) rfl (by decide) rfl
      ⟨rfl, rfl, rfl, 0x207#64, by unfold CpuProfile.xcr0Agrees; decide, rfl⟩

/-- 32-bit `BSF`/`BSR` with `src = 0` and 32-bit `CMPXCHG` mismatch set `undefGprHi32` (not
    `undefGpr`), allowing upper-32-bit clearing while preserving `[31:0]`. -/
public theorem check15_undef_gpr_hi32_bsf_bsr_cmpxchg :
    let sBsf := mkState [0x0F#8, 0xBC#8, 0xC3#8] AsmCore.Mem.empty
      { rax := 0xAABBCCDD11223344#64, rbx := 0#64 }
    let rBsf := execInstPure (.bsf .D32 .rax (.reg .rbx)) 3 sBsf
    let sBsfCleared := { rBsf.state with regs := rBsf.state.regs.set .rax 0x0000000011223344#64 }
    let sBsfCorrupt := { rBsf.state with regs := rBsf.state.regs.set .rax 0x0000000011223345#64 }
    let rBsr := execInstPure (.bsr .D32 .rax (.reg .rbx)) 3 sBsf
    let sCx := mkState [0x0F#8, 0xB1#8, 0xD1#8] AsmCore.Mem.empty
      { rax := 1#64, rcx := 0xAABBCCDD22222222#64, rdx := 3#64 }
    let rCx := execInstPure (.cmpxchg .D32 (.reg .rcx) (.reg .rdx)) 3 sCx
    let sCxCleared := { rCx.state with regs := rCx.state.regs.set .rcx 0x0000000022222222#64 }
    rBsf.undefGpr = 0#16 ∧
    rBsf.undefGprHi32 = gprMaskBit .rax ∧
    rBsf.Agrees sBsfCleared ∧
    ¬ rBsf.Agrees sBsfCorrupt ∧
    rBsr.undefGpr = 0#16 ∧
    rBsr.undefGprHi32 = gprMaskBit .rax ∧
    rCx.undefGpr = 0#16 ∧
    rCx.undefGprHi32 = gprMaskBit .rcx ∧
    rCx.Agrees sCxCleared := by
  refine ⟨by decide, by decide, ?_, ?_, by decide, by decide, by decide, by decide, ?_⟩
  · refine ⟨fun r _ => by cases r <;> decide, rfl, rfl, rfl, rfl,
      ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl⟩,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro h
    have hrax := h.1 .rax (by decide)
    exact absurd hrax (by decide)
  · refine ⟨fun r _ => by cases r <;> decide, rfl, rfl, rfl, rfl,
      ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl⟩,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `mxcsrModeSupported` fails closed on `DAZ=1` (`0x1FC0`), `FTZ=1` (`0x9F80`), and unmasked
    `#XM` (`0x1F00`), and `stmxcsr` masks reserved bits `[31:16]` to zero. -/
public theorem check15_mxcsr_mode_supported_and_stmxcsr_mask :
    let mRw := AsmCore.Mem.empty.mapFresh dataAddr 16 AsmCore.Perm.rw
    let sBase := mkState [0xF3#8, 0x0F#8, 0x58#8, 0xC1#8] mRw { rdi := dataAddr }
      RFlags.zero XmmRegFile.empty codeBase .x86_64_v3
    let fpInst := Instr.sseFpBin .add .f32 .xmm0 (.xmm .xmm1)
    let vexFpInst := Instr.vexPackedFp .w256 .add .ps .xmm0 .xmm1 (.xmm .xmm2)
    let rDaz := execInstPure fpInst 4 { sBase with mxcsr := 0x1FC0#32 }
    let rFtz := execInstPure fpInst 4 { sBase with mxcsr := 0x9F80#32 }
    let rUnm := execInstPure fpInst 4 { sBase with mxcsr := 0x1F00#32 }
    let rVexDaz := execInstPure vexFpInst 4 { sBase with mxcsr := 0x1FC0#32 }
    let rSt := execInstPure (.stmxcsr { base := some .rdi }) 3 { sBase with mxcsr := 0xDEAD1F80#32 }
    mxcsrModeSupported 0x1F80#32 = true ∧
    mxcsrModeSupported 0x1FC0#32 = false ∧
    mxcsrModeSupported 0x9F80#32 = false ∧
    mxcsrModeSupported 0x1F00#32 = false ∧
    rDaz.state.status = .Exception "unmodeled MXCSR mode (FTZ/DAZ/unmasked FP)" ∧
    rFtz.state.status = .Exception "unmodeled MXCSR mode (FTZ/DAZ/unmasked FP)" ∧
    rUnm.state.status = .Exception "unmodeled MXCSR mode (FTZ/DAZ/unmasked FP)" ∧
    rVexDaz.state.status = .Exception "unmodeled MXCSR mode (FTZ/DAZ/unmasked FP)" ∧
    rSt.state.status = .Running ∧
    rSt.state.mem.read32 dataAddr = 0x00001F80#32 := by
  decide

/-- Decoder rejections: `VCVTSS2SI` rejects `VEX.L=1`; `KMOVW`/`KANDW` reject `VEX.R=0`;
    `VPCMPD`/`VPMOVD2M` reject `EVEX.R=0`. -/
public theorem check15_vex_evex_decode_rejections :
    -- VCVTSS2SI eax, xmm0: VEX.L=0 accepted, VEX.L=1 rejected
    decode [0xC5#8, 0xFA#8, 0x2D#8, 0xC0#8] =
      some (.vexCvtFpToGp false false .D32 .rax (.xmm .xmm0), 4) ∧
    decode [0xC5#8, 0xFE#8, 0x2D#8, 0xC0#8] = none ∧
    -- KMOVW k1, k2: VEX.R=1 accepted, VEX.R=0 (vex.r = true) rejected
    decode [0xC5#8, 0xF8#8, 0x90#8, 0xCA#8] =
      some (.opmaskMov .W16 (.kreg .k1) (.kreg .k2), 4) ∧
    decode [0xC5#8, 0x78#8, 0x90#8, 0xCA#8] = none ∧
    -- KANDW k1, k2, k3: VEX.R=1 accepted, VEX.R=0 (vex.r = true) rejected
    decode [0xC4#8, 0xE1#8, 0x6C#8, 0x41#8, 0xCB#8] =
      some (.opmaskBin .kand .W16 .k1 .k2 .k3, 5) ∧
    decode [0xC4#8, 0x61#8, 0x6C#8, 0x41#8, 0xCB#8] = none ∧
    -- VPCMPD k1, zmm2, zmm3, 0: EVEX.R=1 accepted, EVEX.R=0 (e.r = true) rejected
    (decode [0x62#8, 0xF3#8, 0x6D#8, 0x48#8, 0x1F#8, 0xCB#8, 0x00#8]).isSome = true ∧
    decode [0x62#8, 0x73#8, 0x6D#8, 0x48#8, 0x1F#8, 0xCB#8, 0x00#8] = none ∧
    -- VPMOVD2M k1, zmm2: EVEX.R=1 accepted, EVEX.R=0 (e.r = true) rejected
    (decode [0x62#8, 0xF2#8, 0x7E#8, 0x48#8, 0x39#8, 0xCA#8]).isSome = true ∧
    decode [0x62#8, 0x72#8, 0x7E#8, 0x48#8, 0x39#8, 0xCA#8] = none := by
  decide

/-- Unaligned `SHA1RNDS4` / `SHA256RNDS2` fault `#GP`, EVEX `VEXTRACTI32x4` (`E6NF`) faults `#PF`
    on unwritable memory even when masked off, and `VPAVGB` (`E4.nb`) / `VPBROADCASTD` (`E6`)
    suppress `#PF` on masked-off lanes. -/
public theorem check15_shani_align_and_evex_fault_suppression :
    let m32 := AsmCore.Mem.empty.mapFresh dataAddr 32 AsmCore.Perm.rw
    let sUnal := mkState [] m32 { rdi := dataAddr + 4#64 }
      RFlags.zero XmmRegFile.empty codeBase .x86_64_v4_crypto
    let rSha1 := execInstPure (.sha1Rnds4 .xmm0 (.mem { base := some .rdi }) 0#8) 5 sUnal
    let rSha256 := execInstPure (.shaOp .sha256Rnds2 .xmm0 (.mem { base := some .rdi })) 4 sUnal
    -- VEXTRACTI32x4 [rdi]{k1}, zmm0, 0 with k1 = 0 to unmapped memory -> #PF (E6NF)
    let sExt := { mkState [] AsmCore.Mem.empty { rdi := dataAddr }
      RFlags.zero XmmRegFile.empty codeBase .x86_64_v4_crypto with
      kmasks := { KMaskRegFile.empty with k1 := 0#64 } }
    let rExt := execInstPure (.evexLaneXfer true .i32x4 .w512 (.mem { base := some .rdi })
      .zmm0 (.reg .zmm0) 0#8 { mask := .k1 }) 7 sExt
    -- VPAVGB zmm0{k1}{z}, zmm1, [rdi] with k1 = 1 and only byte 0 mapped RO -> suppresses #PF (E4.nb)
    let m1 := (AsmCore.Mem.empty.mapFresh dataAddr 1 AsmCore.Perm.ro).write8 dataAddr 10#8
    let sAvg := { mkState [] m1 { rdi := dataAddr }
      RFlags.zero { xmm1 := 20#128 } codeBase .x86_64_v4_crypto with
      kmasks := { KMaskRegFile.empty with k1 := 1#64 } }
    let rAvg := execInstPure (.evexBin (.vpavg .b8) .w512 .zmm0 .zmm1
      (.mem { base := some .rdi }) { mask := .k1, zeroing := true }) 6 sAvg
    -- VPBROADCASTD zmm0{k1}{z}, [rdi] with k1 = 0 and unmapped memory -> suppresses #PF (E6)
    let sBcast0 := { mkState [] AsmCore.Mem.empty { rdi := dataAddr }
      RFlags.zero XmmRegFile.empty codeBase .x86_64_v4_crypto with
      kmasks := { KMaskRegFile.empty with k1 := 0#64 } }
    let rBcast0 := execInstPure (.evexBroadcast (.vpbroadcast .d32) .w512 .zmm0
      (.mem { base := some .rdi }) { mask := .k1, zeroing := true }) 6 sBcast0
    rSha1.state.status = .Exception "#GP: unaligned 128-bit SSE memory load" ∧
    rSha256.state.status = .Exception "#GP: unaligned 128-bit SSE memory load" ∧
    rExt.state.status = .Exception "#PF: unwritable memory (evex extract store)" ∧
    rAvg.state.status = .Running ∧
    zmmLane (rAvg.state.readZmm .zmm0) 8 0 = 15#8 ∧
    zmmLane (rAvg.state.readZmm .zmm0) 8 1 = 0#8 ∧
    rBcast0.state.status = .Running ∧
    rBcast0.state.readZmm .zmm0 = 0#512 := by
  decide +kernel

/-- Ambiguous `F3 + REX.B + 0x90` (`PAUSE` vs. `XCHG r8, rAX` across silicon) fails closed,
    while canonical `PAUSE` (`F3 90`, `F3 48 90`) and `XCHG r8, rAX` (`41 90`, `49 90`) decode. -/
public theorem check15_f3_rexb_90_fail_closed :
    decode [0xF3#8, 0x90#8] = some (.pause, 2) ∧
    decode [0xF3#8, 0x48#8, 0x90#8] = some (.pause, 3) ∧
    decode [0x41#8, 0x90#8] = some (.xchg .D32 (.reg .rax) (.reg .r8), 2) ∧
    decode [0x49#8, 0x90#8] = some (.xchg .Q64 (.reg .rax) (.reg .r8), 2) ∧
    decode [0xF3#8, 0x41#8, 0x90#8] = none ∧
    decode [0xF3#8, 0x49#8, 0x90#8] = none ∧
    decode [0xF3#8, 0x66#8, 0x41#8, 0x90#8] = none := by
  decide

end X86.Testing.Conformance.FactoringCheck10
