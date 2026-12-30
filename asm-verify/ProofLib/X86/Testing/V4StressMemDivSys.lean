/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.V4.L1Rules
public import ProofLib.X86.Testing.V4FreezeCheck
public import ProofLib.Core.V4.Shallow.Origins

/-!
# ProofLib V4 x86-64 Gate 1 Stress Proofs: Memory/RMW/REP & Div/Syscall (`ProofLib.X86.V4.StressMemDivSys`)

- **Layer / Role**: Untrusted Gate 1 stress verification (`prooflib-x86`, `Role::Proof`,
  zero `Arm64` imports).
- **Purpose**: Exact byte-for-byte decoding, V4 CFG well-formedness, concrete L0 → L1 simulation
  (via `ProofLib.X86.V4.L1Rules`), dual `LeakModel` (`.erased` / `.traced`) analysis, and
  3-origin `Shallow.Origins` / `CallSummary X86.X86DivW` framing for Gate 1 Stress Functions #2
  (`x86_mem_rmw_rep_memcpy`, 41 bytes, 13 insns, 3 blocks) and #3
  (`x86_div_mod_and_syscall_write`, 20 bytes, 9 insns, 3 blocks).
-/

set_option autoImplicit false

namespace ProofLib.X86.V4

open ProofLib.V4 ProofLib.V4.Shallow AtomSep AtomSep.IPM
open _root_.X86 (X86Regs Reg64 XmmReg SseMoveKind baseDispAddr)
open scoped X86.SepNotation

/-! ## 0. Private Code-Slice & Step-Composition Helpers -/

private theorem codeAt_split_slice (base : BitVec 64) (bs : List (BitVec 8)) (off len : Nat)
    (hBound : off + len ≤ bs.length) (hLen : bs.length ≤ 2 ^ 64) :
    X86.codeAt base bs =
      (X86.codeAt (base + BitVec.ofNat 64 off) ((bs.drop off).take len) ∗
        (X86.codeAt base (bs.take off) ∗ X86.codeAt (base + BitVec.ofNat 64 off + BitVec.ofNat 64 len) (bs.drop (off + len)))) := by
  have hSplit1 : bs = bs.take off ++ bs.drop off := (List.take_append_drop off bs).symm
  have hSplit2 : bs.drop off = (bs.drop off).take len ++ bs.drop (off + len) := by
    rw [← List.drop_drop]; exact (List.take_append_drop len (bs.drop off)).symm
  have hTakeLen : (bs.take off).length = off := List.length_take_of_le (by omega)
  have hMidLen : ((bs.drop off).take len).length = len := by rw [List.length_take, List.length_drop]; omega
  have h1 : (bs.take off).length + (bs.drop off).length ≤ 2 ^ 64 := by rw [List.length_take, List.length_drop]; omega
  have h2 : ((bs.drop off).take len).length + (bs.drop (off + len)).length ≤ 2 ^ 64 := by rw [hMidLen, List.length_drop]; omega
  calc X86.codeAt base bs
      = X86.codeAt base (bs.take off ++ bs.drop off) := congrArg (X86.codeAt base) hSplit1
    _ = (X86.codeAt base (bs.take off) ∗ X86.codeAt (base + BitVec.ofNat 64 off) ((bs.drop off).take len ++ bs.drop (off + len))) := by
        rw [X86.codeAt_append h1, hTakeLen, ← hSplit2]
    _ = _ := by rw [X86.codeAt_append h2, hMidLen]; exact X86.sepConj_left_comm (X86.codeAt base (bs.take off)) _ _

private theorem l1Step_subcode {A : V4Arch X86.SepProp} {ctx : X86L1Ctx A} {codeCtx c1 rest : X86.SepProp}
    {pc : BitVec 64} {preGuard : X86Regs → List Val → Prop} {pcPost : BitVec 64 → X86Regs → List Val → Prop}
    {locMap locMap' : X86LocMap} {ops : List Op} (hEq : codeCtx = (c1 ∗ rest))
    (h : X86L1StepSimG ctx c1 pc preGuard pcPost locMap locMap' ops) :
    X86L1StepSimG ctx codeCtx pc preGuard pcPost locMap locMap' ops := by
  intro rb env k hg; rw [hEq]
  refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_) (X86.Reaches.frame rest (h rb env k hg))
  rw [X86.sepConj_assoc]; exact X86.Entails.of_eq (by sep_perm)

private theorem l1Step_weaken_pcPost {A : V4Arch X86.SepProp} {ctx : X86L1Ctx A} {codeCtx : X86.SepProp}
    {pc : BitVec 64} {preGuard : X86Regs → List Val → Prop} {pcPost1 pcPost2 : BitVec 64 → X86Regs → List Val → Prop}
    {locMap locMap' : X86LocMap} {ops : List Op}
    (h : X86L1StepSimG ctx codeCtx pc preGuard pcPost1 locMap locMap' ops)
    (hp : ∀ pc' rb' env', pcPost1 pc' rb' env' → pcPost2 pc' rb' env') :
    X86L1StepSimG ctx codeCtx pc preGuard pcPost2 locMap locMap' ops := fun rb env k hg =>
  X86.Reaches.mono_post (fun pc' => X86.sepConj_mono_right codeCtx
    (X86.sepExists_mono fun rb' => X86.sepExists_mono fun env' =>
      X86.pure_sepConj_elim_left fun h1 => X86.pure_sepConj_intro_left (hp pc' rb' env' h1) (X86.Entails.refl _)))
    (h rb env k hg)

private theorem l1Step_slice {A : V4Arch X86.SepProp} {ctx : X86L1Ctx A} {base : BitVec 64}
    {fnBytes insnBytes : List (BitVec 8)} {off : Nat} {preGuard : X86Regs → List Val → Prop}
    {pcPost : BitVec 64 → X86Regs → List Val → Prop} {locMap locMap' : X86LocMap} {ops : List Op}
    (hBound : off + insnBytes.length ≤ fnBytes.length) (hLen : fnBytes.length ≤ 2 ^ 64)
    (hSlice : (fnBytes.drop off).take insnBytes.length = insnBytes)
    (h : X86L1StepSimG ctx (X86.codeAt (base + BitVec.ofNat 64 off) insnBytes)
      (base + BitVec.ofNat 64 off) preGuard pcPost locMap locMap' ops) :
    X86L1StepSimG ctx (X86.codeAt base fnBytes) (base + BitVec.ofNat 64 off) preGuard pcPost locMap locMap' ops :=
  l1Step_subcode (by rw [codeAt_split_slice base fnBytes off insnBytes.length hBound hLen, hSlice]) h

/-! ## 1. Exact Machine-Code Byte Arrays & Full Byte-for-Byte Decode -/

/-- Exact 41-byte machine code for Gate 1 Stress Function #2 (`x86_mem_rmw_rep_memcpy`). -/
@[expose] public def x86MemRmwRepMemcpyBytes : List (BitVec 8) :=
  [ 0x53#8, 0x48#8, 0x83#8, 0xEC#8, 0x10#8, 0x66#8, 0x0F#8, 0x6F#8, 0x06#8,
    0x66#8, 0x0F#8, 0xEF#8, 0xC1#8, 0x66#8, 0x0F#8, 0x7F#8, 0x07#8,
    0x48#8, 0x83#8, 0xC6#8, 0x10#8, 0x48#8, 0x83#8, 0xC7#8, 0x10#8,
    0xF3#8, 0x48#8, 0xA5#8, 0xB8#8, 0x10#8, 0x00#8, 0x00#8, 0x00#8,
    0x01#8, 0x02#8, 0x48#8, 0x83#8, 0xC4#8, 0x10#8, 0x5B#8, 0xC3#8 ]

/-- Exact 20-byte machine code for Gate 1 Stress Function #3 (`x86_div_mod_and_syscall_write`). -/
@[expose] public def x86DivModSyscallBytes : List (BitVec 8) :=
  [ 0x48#8, 0x85#8, 0xC9#8, 0x74#8, 0x0C#8, 0x48#8, 0xF7#8, 0xF1#8, 0x48#8, 0xFF#8,
    0xC0#8, 0x48#8, 0xD3#8, 0xE0#8, 0x0F#8, 0x05#8, 0xC3#8, 0x31#8, 0xC0#8, 0xC3#8 ]

/-- All 13 instructions of `x86MemRmwRepMemcpyBytes` decode byte-for-byte via `X86.decode`. -/
public theorem decode_x86MemRmwRepMemcpy_all :
    X86.decode (x86MemRmwRepMemcpyBytes.drop 0x00) = some (.push .Q64 (.reg .rbx), 1) ∧
    X86.decode (x86MemRmwRepMemcpyBytes.drop 0x01) = some (.alu .sub .Q64 (.reg .rsp) (.imm 16#64), 4) ∧
    X86.decode (x86MemRmwRepMemcpyBytes.drop 0x05) = some (.sseMove128 .movdqa (.xmm .xmm0) (.mem (baseDispAddr .rsi 0#64)), 4) ∧
    X86.decode (x86MemRmwRepMemcpyBytes.drop 0x09) = some (.sseBitwise .pxor .xmm0 (.xmm .xmm1), 4) ∧
    X86.decode (x86MemRmwRepMemcpyBytes.drop 0x0D) = some (.sseMove128 .movdqa (.mem (baseDispAddr .rdi 0#64)) (.xmm .xmm0), 4) ∧
    X86.decode (x86MemRmwRepMemcpyBytes.drop 0x11) = some (.alu .add .Q64 (.reg .rsi) (.imm 16#64), 4) ∧
    X86.decode (x86MemRmwRepMemcpyBytes.drop 0x15) = some (.alu .add .Q64 (.reg .rdi) (.imm 16#64), 4) ∧
    X86.decode (x86MemRmwRepMemcpyBytes.drop 0x19) = some (.movs .Q64 .rep, 3) ∧
    X86.decode (x86MemRmwRepMemcpyBytes.drop 0x1C) = some (.mov .D32 (.reg .rax) (.imm 16#64), 5) ∧
    X86.decode (x86MemRmwRepMemcpyBytes.drop 0x21) = some (.alu .add .D32 (.mem (baseDispAddr .rdx 0#64)) (.reg .rax), 2) ∧
    X86.decode (x86MemRmwRepMemcpyBytes.drop 0x23) = some (.alu .add .Q64 (.reg .rsp) (.imm 16#64), 4) ∧
    X86.decode (x86MemRmwRepMemcpyBytes.drop 0x27) = some (.pop .Q64 (.reg .rbx), 1) ∧
    X86.decode (x86MemRmwRepMemcpyBytes.drop 0x28) = some (.ret 0#16, 1) := by
  decide +kernel

/-- All 9 instructions of `x86DivModSyscallBytes` decode byte-for-byte via `X86.decode`. -/
public theorem decode_x86DivModSyscall_all :
    X86.decode (x86DivModSyscallBytes.drop 0x00) = some (.test .Q64 (.reg .rcx) (.reg .rcx), 3) ∧
    X86.decode (x86DivModSyscallBytes.drop 0x03) = some (.jccRel .e 0x0C#64, 2) ∧
    X86.decode (x86DivModSyscallBytes.drop 0x05) = some (.mulDiv .div .Q64 (.reg .rcx), 3) ∧
    X86.decode (x86DivModSyscallBytes.drop 0x08) = some (.unary .inc .Q64 (.reg .rax), 3) ∧
    X86.decode (x86DivModSyscallBytes.drop 0x0B) = some (.shift .shl .Q64 (.reg .rax) .cl, 3) ∧
    X86.decode (x86DivModSyscallBytes.drop 0x0E) = some (.syscall, 2) ∧
    X86.decode (x86DivModSyscallBytes.drop 0x10) = some (.ret 0#16, 1) ∧
    X86.decode (x86DivModSyscallBytes.drop 0x11) = some (.alu .xor .D32 (.reg .rax) (.reg .rax), 2) ∧
    X86.decode (x86DivModSyscallBytes.drop 0x13) = some (.ret 0#16, 1) := by
  decide +kernel

/-! ## 2. V4 `V4Fn`s, `PrologueShape`, & Static Well-Formedness -/

/-- Multi-SP-adjust prologue for `x86_mem_rmw_rep_memcpy` (`push rbx` `-8` + `sub rsp, 16` `-16`). -/
@[expose] public def x86MemRmwRepPrologue : PrologueShape where
  spAdjusts := [{ insnOffset := 0x00, delta := -8 }, { insnOffset := 0x01, delta := -16 }]
  totalFrameBytes := 24

public theorem x86MemRmwRepPrologue_netDelta :
    x86MemRmwRepPrologue.netDelta = -24 ∧ x86MemRmwRepPrologue.spAdjusts.length = 2 := ⟨rfl, rfl⟩

/-- 3-block V4 IR for `x86_mem_rmw_rep_memcpy` (B0 prologue + 2× align16 `Op.assert` + `movdqa`/`pxor`/`movdqa`,
    B1 `rep movsq` 1-block self-loop `condBr` to B2/B1, B2 RMW `add [rdx], eax` + epilogue `ret`). -/
@[expose] public def x86MemRmwRepMemcpyFn : V4Fn where
  cc := ccSysv6; entry := 0; allocas := [{ size := 24, align := 8 }]
  blocks :=
    [ { params := List.replicate 6 (.int .w64)
        ops :=
          [ .pure (.allocaAddr 0 16) [], .store .w64 0 2, .pure (.const .w64 15#64) [],
            .pure (.bin .and .w64) [6, 0], .pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0],
            .assert 0, .load .w128 9, .undef .v128, .isaRaw rawPxor [1, 0],
            .pure (.bin .and .w64) [13, 6], .pure (.cmp .eq .w64) [0, 5], .assert 0, .store .w128 15 2,
            .pure (.const .w64 16#64) [], .pure (.bin .add .w64) [15, 0], .pure (.bin .add .w64) [17, 1] ]
        term := .br 1 [0, 1, 15, 16, 12] },
      { params := List.replicate 5 (.int .w64)
        ops :=
          [ .load .w64 3, .store .w64 5 0, .pure (.const .w64 8#64) [],
            .pure (.bin .add .w64) [6, 0], .pure (.bin .add .w64) [6, 1], .pure (.const .w64 1#64) [],
            .pure (.bin .sub .w64) [7, 0], .pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0] ]
        term := .condBr 0 2 [9, 8] 1 [5, 4, 2, 9, 8] },
      { params := [.int .w64, .int .w64]
        ops :=
          [ .pure (.const .w32 16#32) [], .load .w32 2, .pure (.bin .add .w32) [0, 1], .store .w32 4 0,
            .pure (.ovf .addU .w32) [1, 2], .pure (.ovf .addS .w32) [2, 3], .pure (.const .w32 0#32) [],
            .pure (.cmp .eq .w32) [3, 0], .pure (.cmp .slt .w32) [4, 1], .pure (.trunc .w32 .w8) [5],
            .pure .parity8 [0], .load .w64 10, .pure (.zext .w32 .w64) [10] ]
        term := .ret [0] } ]

public theorem x86MemRmwRepMemcpyFn_wf : x86FnWf x86MemRmwRepMemcpyFn = true := by decide

/-- 3-block V4 IR for `x86_div_mod_and_syscall_write` (B0 `test/jz` → B2/B1, B1 2× `#DE` `Op.assert` +
    `udiv`/`urem` + `inc`/`shl cl` flag tri-state + 6-arg `Op.syscall` + `rcx`/`r11` kills + `ret`, B2 `0; ret`). -/
@[expose] public def x86DivModSyscallFn : V4Fn where
  cc := ccSysv6; entry := 0
  blocks :=
    [ { params := List.replicate 6 (.int .w64)
        ops := [.pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [3, 0]]
        term := .condBr 0 2 [] 1 [7, 6, 5, 4, 3, 2] },
      { params := List.replicate 6 (.int .w64)
        ops :=
          [ .undef (.int .w64), .pure (.const .w64 0#64) [], .pure (.cmp .ne .w64) [4, 0], .assert 0,
            .pure (.cmp .ult .w64) [6, 5], .assert 0, .pure (.bin .udiv .w64) [3, 6],
            .pure (.bin .urem .w64) [4, 7], .undef .bool, .pure (.const .w64 1#64) [],
            .pure (.bin .add .w64) [3, 0], .pure (.ovf .addS .w64) [4, 1], .pure (.const .w64 63#64) [],
            .pure (.bin .and .w64) [13, 0], .pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0],
            .pure (.bin .shl .w64) [5, 2], .undef .bool, .pure (.select .bool) [2, 9, 0],
            .undef .bool, .pure (.select .bool) [4, 8, 0], .undef (.int .w64),
            .syscall 5 [25, 24, 14, 0, 21, 20], .undef (.int .w64), .undef (.int .w64) ]
        term := .ret [2] },
      { params := [], ops := [.pure (.const .w64 0#64) []], term := .ret [0] } ]

public theorem x86DivModSyscallFn_wf : x86FnWf x86DivModSyscallFn = true := by decide

/-! ## 3. Concrete L0 → L1 Machine Simulation: `x86_mem_rmw_rep_memcpy` -/

private theorem decode_movdqa_load :
    X86.decode [0x66#8, 0x0F#8, 0x6F#8, 0x06#8] = some (.sseMove128 .movdqa (.xmm .xmm0) (.mem (baseDispAddr .rsi 0#64)), 4) := by decide +kernel
private theorem decode_pxor_01 :
    X86.decode [0x66#8, 0x0F#8, 0xEF#8, 0xC1#8] = some (.sseBitwise .pxor .xmm0 (.xmm .xmm1), 4) := by decide +kernel
private theorem decode_movdqa_store :
    X86.decode [0x66#8, 0x0F#8, 0x7F#8, 0x07#8] = some (.sseMove128 .movdqa (.mem (baseDispAddr .rdi 0#64)) (.xmm .xmm0), 4) := by decide +kernel
private theorem decode_add_rdx_eax :
    X86.decode [0x01#8, 0x02#8] = some (.alu .add .D32 (.mem (baseDispAddr .rdx 0#64)) (.reg .rax), 2) := by decide +kernel

/-- Composed L1 ops for the 3-instruction SSE core (`movdqa xmm0, [rsi]; pxor xmm0, xmm1; movdqa [rdi], xmm0`). -/
@[expose] public def x86MemRmwRepSseCoreOps (vRsi vRdi vXmm1 : VarId) : List Op :=
  ((sseAlignOps 0#64 vRsi ++ [.load .w128 4]) ++ [.isaRaw rawPxor [0, vXmm1 + 7]]) ++ (sseAlignOps 0#64 (vRdi + 8) ++ [.store .w128 4 6])

/-- Resulting `X86LocMap` after the 3-instruction SSE core. -/
@[expose] public def x86MemRmwRepSseCoreLocMap (locMap : X86LocMap) : X86LocMap :=
  shiftLocMap 6 (pushBindLoc (setLocMap (shiftLocMap 7 locMap) (.xmm .xmm0) 0) (.xmm .xmm0))

/-- **Stress #2 SSE Core (`0x05 → 0x11`)**: composes `movdqa xmm0, [rsi]` + constant-time `pxor xmm0, xmm1` +
    `movdqa [rdi], xmm0` via `l1Step_cons` over `X86.codeAt pc x86MemRmwRepMemcpyBytes` on real `x86V4Arch`. -/
public theorem x86MemRmwRep_sseCore_sim
    (ctx : X86L1Ctx x86V4Arch) {pc : BitVec 64} {locMap : X86LocMap} {vRsi vRdi vXmm1 : VarId}
    (hext05 : ctx.runCfg.prog.externAt? (pc + 0x05#64) = none) (hext09 : ctx.runCfg.prog.externAt? (pc + 0x09#64) = none)
    (hext0D : ctx.runCfg.prog.externAt? (pc + 0x0D#64) = none)
    (hRsi : locMap (.gpr .rsi) = some vRsi) (hRdi : locMap (.gpr .rdi) = some vRdi) (hXmm1 : locMap (.xmm .xmm1) = some vXmm1) :
    X86L1StepSim ctx (X86.codeAt pc x86MemRmwRepMemcpyBytes) (pc + 0x05#64) (fun pc' _ _ => pc' = pc + 0x11#64)
      locMap (x86MemRmwRepSseCoreLocMap locMap) (x86MemRmwRepSseCoreOps vRsi vRdi vXmm1) := by
  let lm1 := setLocMap (shiftLocMap 7 locMap) (.xmm .xmm0) 0
  let lm2 := pushBindLoc lm1 (.xmm .xmm0)
  have h1 : X86L1StepSim ctx (X86.codeAt pc x86MemRmwRepMemcpyBytes) (pc + 0x05#64)
      (fun pc' _ _ => pc' = pc + 0x09#64) locMap lm1 (sseAlignOps 0#64 vRsi ++ [.load .w128 4]) :=
    l1Step_weaken_pcPost (l1Step_slice (off := 0x05) (by decide) (by decide) rfl
      (l1_rule_sse_load128_aligned ctx (pc := pc + 0x05#64) (disp := 0#64)
        (bs := [0x66#8, 0x0F#8, 0x6F#8, 0x06#8]) hext05 (by decide) (by decide) decode_movdqa_load hRsi))
      (fun _ _ _ h => by simpa [BitVec.add_assoc] using h)
  have h2 : X86L1StepSim ctx (X86.codeAt pc x86MemRmwRepMemcpyBytes) (pc + 0x09#64)
      (fun pc' _ _ => pc' = pc + 0x0D#64) lm1 lm2 [.isaRaw rawPxor [0, vXmm1 + 7]] :=
    l1Step_weaken_pcPost (l1Step_slice (off := 0x09) (by decide) (by decide) rfl
      (l1_rule_pxor_ditSafe ctx (pc := pc + 0x09#64) (bs := [0x66#8, 0x0F#8, 0xEF#8, 0xC1#8])
        hext09 (by decide) (by decide) decode_pxor_01 (by simp [lm1, setLocMap]) (by simp [lm1, setLocMap, shiftLocMap, hXmm1])))
      (fun _ _ _ h => by simpa [BitVec.add_assoc] using h)
  have h3 : X86L1StepSim ctx (X86.codeAt pc x86MemRmwRepMemcpyBytes) (pc + 0x0D#64)
      (fun pc' _ _ => pc' = pc + 0x11#64) lm2 (x86MemRmwRepSseCoreLocMap locMap) (sseAlignOps 0#64 (vRdi + 8) ++ [.store .w128 4 6]) :=
    l1Step_weaken_pcPost (l1Step_slice (off := 0x0D) (by decide) (by decide) rfl
      (l1_rule_sse_store128_aligned ctx (pc := pc + 0x0D#64) (disp := 0#64)
        (bs := [0x66#8, 0x0F#8, 0x7F#8, 0x07#8]) hext0D (by decide) (by decide) decode_movdqa_store
        (by simp [lm2, lm1, pushBindLoc, setLocMap, shiftLocMap, hRdi]) (by simp [lm2, pushBindLoc, setLocMap])))
      (fun _ _ _ h => by simpa [BitVec.add_assoc] using h)
  exact l1Step_cons (l1Step_cons h1 h2) h3

/-- **Stress #2 Prologue `push rbx` (`0x00 → 0x01`)** over `X86.codeAt pc x86MemRmwRepMemcpyBytes`. -/
public theorem x86MemRmwRep_push_sim {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A) {pc : BitVec 64}
    {locMap : X86LocMap} {vRsp vRbx : VarId} (hext : ctx.runCfg.prog.externAt? pc = none)
    (hRsp : locMap (.gpr .rsp) = some vRsp) (hRbx : locMap (.gpr .rbx) = some vRbx) :
    X86L1StepSim ctx (X86.codeAt pc x86MemRmwRepMemcpyBytes) pc (fun pc' _ _ => pc' = pc + 1#64)
      locMap (setLocMap (shiftLocMap 2 locMap) (.gpr .rsp) 0)
      [.pure (.const .w64 8#64) [], .pure (.bin .sub .w64) [vRsp + 1, 0], .store .w64 0 (vRbx + 2)] := by
  have hraw := l1_rule_push_reg64 ctx (pc := pc + 0#64) (bs := x86PushRbxBytes)
    (by simpa using hext) (by decide) (by decide) decode_x86PushRbx hRsp hRbx
  have h := l1Step_slice (base := pc) (fnBytes := x86MemRmwRepMemcpyBytes) (off := 0) (by decide) (by decide) rfl hraw
  simpa [X86L1StepSim, x86PushRbxBytes] using h

/-- **Stress #2 B1 `rep movsq` Zero-Trip Exit (`0x19 → 0x1C`)** over `X86.codeAt pc x86MemRmwRepMemcpyBytes` (`.erased`-gated). -/
public theorem x86MemRmwRep_repMovsq_zero_sim {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A) (hlm : ctx.lm = .erased)
    {pc : BitVec 64} {locMap : X86LocMap} (hext : ctx.runCfg.prog.externAt? (pc + 0x19#64) = none) :
    X86L1StepSimG ctx (X86.codeAt pc x86MemRmwRepMemcpyBytes) (pc + 0x19#64)
      (fun rb _ => rb.readReg64 .rcx = 0#64) (fun pc' _ _ => pc' = pc + 0x1C#64) locMap locMap [] :=
  l1Step_weaken_pcPost (l1Step_slice (off := 0x19) (by decide) (by decide) rfl
    (l1_rule_rep_movsq_zero ctx hlm (pc := pc + 0x19#64) (locMap := locMap) hext))
    (fun _ _ _ h => by simpa [BitVec.add_assoc] using h)

/-- **Stress #2 B1 `rep movsq` Self-Loop Step (`0x19 → 0x19 / 0x1C`)** over `X86.codeAt pc x86MemRmwRepMemcpyBytes` (`.erased`-gated). -/
public theorem x86MemRmwRep_repMovsq_step_sim {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A) (hlm : ctx.lm = .erased)
    {pc : BitVec 64} {locMap : X86LocMap} {vRsi vRdi vRcx : VarId}
    (hext : ctx.runCfg.prog.externAt? (pc + 0x19#64) = none) (hRsi : locMap (.gpr .rsi) = some vRsi)
    (hRdi : locMap (.gpr .rdi) = some vRdi) (hRcx : locMap (.gpr .rcx) = some vRcx)
    (rb : X86Regs) (env : List Val) (q : Dfrac) (val oldDst : BitVec 64) (k : List Val → X86.SepProp)
    (F : X86.SepProp) (hdf : rb.rflags.df = false) (hrcx : rb.readReg64 .rcx ≠ 0#64) :
    let rsi := rb.readReg64 .rsi; let rdi := rb.readReg64 .rdi; let rcx' := rb.readReg64 .rcx - 1#64
    let nextPc := if rcx' == 0#64 then pc + 0x1C#64 else pc + 0x19#64
    let env' : List Val := [.int .w64 rcx', .int .w64 1#64, .int .w64 (rdi + 8#64), .int .w64 (rsi + 8#64), .int .w64 8#64, .int .w64 val] ++ env
    X86.Reaches ctx.runCfg (pc + 0x19#64)
      (X86.codeAt pc x86MemRmwRepMemcpyBytes ∗ x86StateRel A ctx.lm locMap env rb (X86.ptsToU64 rsi q val ∗ X86.ptsToU64 rdi .full oldDst) F)
      (fun pc' => X86.codeAt pc x86MemRmwRepMemcpyBytes ∗ ∃ₛ rb' : X86Regs, ⌜pc' = nextPc⌝ ∗
        x86StateRel A ctx.lm (repMovsqStepLocMap locMap) env' rb' (X86.ptsToU64 rsi q val ∗ X86.ptsToU64 rdi .full val) F) ∧
    (x86EnvAgrees locMap env rb →
      (A.emitLeak ctx.lm (.memRead rsi .w64) ∗ A.emitLeak ctx.lm (.memWrite rdi .w64) ∗
        X86.ptsToU64 rsi q val ∗ X86.ptsToU64 rdi .full oldDst ∗ ((X86.ptsToU64 rsi q val ∗ X86.ptsToU64 rdi .full val) -∗ k env')) ⊢
      wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (repMovsqStepOps vRsi vRdi vRcx) env k) := by
  intro rsi rdi rcx' nextPc env'
  have hraw := l1_rule_rep_movsq_step ctx hlm (pc := pc + 0x19#64) hext hRsi hRdi hRcx rb env q val oldDst k F hdf hrcx
  have hSplit := codeAt_split_slice pc x86MemRmwRepMemcpyBytes 0x19 3 (by decide) (by decide)
  change X86.codeAt pc x86MemRmwRepMemcpyBytes = (X86.codeAt (pc + 0x19#64) X86.repMovsqBytes ∗ _) at hSplit
  refine ⟨?_, hraw.2⟩; rw [hSplit]; have h1 := hraw.1
  rw [show (if rcx' == 0#64 then pc + 0x19#64 + 3#64 else pc + 0x19#64) = nextPc by simp [nextPc, BitVec.add_assoc]] at h1
  refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_) (X86.Reaches.frame _ h1)
  rw [X86.sepConj_assoc]; exact X86.Entails.of_eq (by sep_perm)

/-- **Stress #2 B2 RMW `add [rdx], eax` (`0x21 → 0x23`)** over `X86.codeAt pc x86MemRmwRepMemcpyBytes`. -/
public theorem x86MemRmwRep_rmwAdd_sim {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A)
    {pc : BitVec 64} {locMap : X86LocMap} {vRdx vRax : VarId}
    (hext : ctx.runCfg.prog.externAt? (pc + 0x21#64) = none) (hRdx : locMap (.gpr .rdx) = some vRdx)
    (hRax : locMap (.gpr .rax) = some vRax) (rb : X86Regs) (env : List Val) (vOld : BitVec 32)
    (k : List Val → X86.SepProp) (F : X86.SepProp) :
    let addr := rb.readReg64 .rdx + 0#64; let src32 := rb.readReg32 .rax; let sum32 := vOld + src32
    let env' : List Val := [.bool (bvPopcnt (sum32.truncate 8) % 2 == 0), .int .w8 (sum32.truncate 8),
      .bool (evalCmpPred .slt .w32 sum32 0#32), .bool (evalCmpPred .eq .w32 sum32 0#32), .int .w32 0#32,
      .bool (evalOvfPred .addS .w32 vOld src32), .bool (evalOvfPred .addU .w32 vOld src32),
      .int .w32 sum32, .int .w32 src32, .int .w32 vOld, .int .w64 addr, .int .w64 0#64] ++ env
    X86.Reaches ctx.runCfg (pc + 0x21#64)
      (X86.codeAt pc x86MemRmwRepMemcpyBytes ∗ x86StateRel A ctx.lm locMap env rb (X86.ptsToU32 addr .full vOld) F)
      (fun pc' => X86.codeAt pc x86MemRmwRepMemcpyBytes ∗ ∃ₛ rb' : X86Regs, ⌜pc' = pc + 0x23#64⌝ ∗
        x86StateRel A ctx.lm (addMem32LocMap locMap) env' rb' (X86.ptsToU32 addr .full sum32) F) ∧
    (x86EnvAgrees locMap env rb →
      (A.emitLeak ctx.lm (.memRead addr .w32) ∗ A.emitLeak ctx.lm (.memWrite addr .w32) ∗
        X86.ptsToU32 addr .full vOld ∗ (X86.ptsToU32 addr .full sum32 -∗ k env')) ⊢
      wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (addMem32Ops 0#64 vRdx vRax) env k) := by
  intro addr src32 sum32 env'
  have hraw := l1_rule_add_mem32_reg32 ctx (pc := pc + 0x21#64) (disp := 0#64) (bs := [0x01#8, 0x02#8])
    hext (by decide) (by decide) decode_add_rdx_eax hRdx hRax rb env vOld k F
  have hSplit := codeAt_split_slice pc x86MemRmwRepMemcpyBytes 0x21 2 (by decide) (by decide)
  change X86.codeAt pc x86MemRmwRepMemcpyBytes = (X86.codeAt (pc + 0x21#64) [0x01#8, 0x02#8] ∗ _) at hSplit
  refine ⟨?_, hraw.2⟩; rw [hSplit]; have h1 := hraw.1
  rw [show pc + 0x21#64 + BitVec.ofNat 64 [0x01#8, 0x02#8].length = pc + 0x23#64 by simp [BitVec.add_assoc]] at h1
  refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_) (X86.Reaches.frame _ h1)
  rw [X86.sepConj_assoc]; exact X86.Entails.of_eq (by sep_perm)

/-- **Stress #2 Epilogue `pop rbx; ret` (`0x27 → retAddr`)** composed via `l1Step_cons`. -/
public theorem x86MemRmwRep_epilogue_pop_ret_sim {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A)
    {pc : BitVec 64} {locMap : X86LocMap} {vRsp : VarId}
    (hext27 : ctx.runCfg.prog.externAt? (pc + 0x27#64) = none) (hext28 : ctx.runCfg.prog.externAt? (pc + 0x28#64) = none)
    (hRsp : locMap (.gpr .rsp) = some vRsp) :
    X86L1StepSim ctx (X86.codeAt pc x86MemRmwRepMemcpyBytes) (pc + 0x27#64) (fun pc' _ env' => pc' = (envGet env' 2).as64) locMap
      (setLocMap (shiftLocMap 3 (setLocsMap (shiftLocMap 3 locMap) [(.gpr .rsp, 0), (.gpr .rbx, 2)])) (.gpr .rsp) 0)
      ([.load .w64 vRsp, .pure (.const .w64 8#64) [], .pure (.bin .add .w64) [vRsp + 2, 0]] ++
       [.load .w64 0, .pure (.const .w64 8#64) [], .pure (.bin .add .w64) [2, 0]]) := by
  let lm1 := setLocsMap (shiftLocMap 3 locMap) [(.gpr .rsp, 0), (.gpr .rbx, 2)]
  have hPop : X86L1StepSim ctx (X86.codeAt pc x86MemRmwRepMemcpyBytes) (pc + 0x27#64) (fun pc' _ _ => pc' = pc + 0x28#64)
      locMap lm1 [.load .w64 vRsp, .pure (.const .w64 8#64) [], .pure (.bin .add .w64) [vRsp + 2, 0]] :=
    l1Step_weaken_pcPost (l1Step_slice (off := 0x27) (by decide) (by decide) rfl
      (l1_rule_pop_reg64 ctx (pc := pc + 0x27#64) (bs := x86PopRbxBytes) hext27 (by decide) (by decide) decode_x86PopRbx hRsp))
      (fun _ _ _ h => by simpa [x86PopRbxBytes, BitVec.add_assoc] using h)
  have hRet : X86L1StepSim ctx (X86.codeAt pc x86MemRmwRepMemcpyBytes) (pc + 0x28#64)
      (fun pc' _ env' => pc' = (envGet env' 2).as64) lm1 (setLocMap (shiftLocMap 3 lm1) (.gpr .rsp) 0)
      [.load .w64 0, .pure (.const .w64 8#64) [], .pure (.bin .add .w64) [2, 0]] :=
    l1Step_slice (off := 0x28) (by decide) (by decide) rfl (l1_rule_ret ctx (pc := pc + 0x28#64) hext28 (by simp [lm1, setLocsMap, setLocMap]))
  exact l1Step_cons hPop hRet

/-! ## 4. Concrete L0 → L1 Machine Simulation: `x86_div_mod_and_syscall_write` (`.erased` & `.traced`) -/

/-- Composed L1 ops for Stress #3 B1 arithmetic/flag prefix (`div rcx; inc rax; shl rax, cl`). -/
@[expose] public def x86DivIncShlOps (vRdx vRax vRcx : VarId) : List Op :=
  (divReg64Ops vRdx vRax vRcx ++ incReg64Ops 7) ++ shl64ClOps 6 (vRcx + 20) 13 2

/-- Resulting `X86LocMap` after `div rcx; inc rax; shl rax, cl`. -/
@[expose] public def x86DivIncShlLocMap (locMap : X86LocMap) : X86LocMap :=
  shl64ClLocMap (incReg64LocMap (divReg64LocMap locMap) .rax) .rax

/-- **Stress #3 B1 Prefix (`0x05 → 0x0E`)**: composes `div rcx` + `inc rax` + `shl rax, cl`
    (combining both `cl&63 = 0` and `cl&63 ≠ 0` branches) via `l1Step_cons` in `.erased` mode
    (gated because `shl rax, cl` emits `.nonDit [cl]` in `X86.stepEffects`) over
    `X86.codeAt pc x86DivModSyscallBytes`. -/
public theorem x86DivModSyscall_div_inc_shl_sim {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A) (hlm : ctx.lm = .erased)
    {pc : BitVec 64} {locMap : X86LocMap} {vRdx vRax vRcx : VarId}
    (hext05 : ctx.runCfg.prog.externAt? (pc + 0x05#64) = none) (hext08 : ctx.runCfg.prog.externAt? (pc + 0x08#64) = none)
    (hext0B : ctx.runCfg.prog.externAt? (pc + 0x0B#64) = none)
    (hRdx : locMap (.gpr .rdx) = some vRdx) (hRax : locMap (.gpr .rax) = some vRax) (hRcx : locMap (.gpr .rcx) = some vRcx) :
    X86L1StepSim ctx (X86.codeAt pc x86DivModSyscallBytes) (pc + 0x05#64) (fun pc' _ _ => pc' = pc + 0x0E#64)
      locMap (x86DivIncShlLocMap locMap) (x86DivIncShlOps vRdx vRax vRcx) := by
  let lm1 := divReg64LocMap locMap; let lm2 := incReg64LocMap lm1 .rax
  have hDiv : X86L1StepSim ctx (X86.codeAt pc x86DivModSyscallBytes) (pc + 0x05#64)
      (fun pc' _ _ => pc' = pc + 0x08#64) locMap lm1 (divReg64Ops vRdx vRax vRcx) :=
    l1Step_weaken_pcPost (l1Step_slice (off := 0x05) (by decide) (by decide) rfl
      (l1_rule_div_reg64 ctx hlm (pc := pc + 0x05#64) (bs := x86DivRcxBytes) hext05 (by decide) (by decide) decode_x86DivRcx hRdx hRax hRcx))
      (fun _ _ _ h => by simpa [x86DivRcxBytes, BitVec.add_assoc] using h.1)
  have hInc : X86L1StepSim ctx (X86.codeAt pc x86DivModSyscallBytes) (pc + 0x08#64)
      (fun pc' _ _ => pc' = pc + 0x0B#64) lm1 lm2 (incReg64Ops 7) :=
    l1Step_weaken_pcPost (l1Step_slice (off := 0x08) (by decide) (by decide) rfl
      (l1_rule_inc_reg64 ctx (pc := pc + 0x08#64) (bs := x86IncRaxBytes) hext08 (by decide) (by decide) decode_x86IncRax
        (by simp [lm1, divReg64LocMap, setLocsMap, setLocMap])).2)
      (fun _ _ _ h => by simpa [x86IncRaxBytes, BitVec.add_assoc] using h)
  have hShl : X86L1StepSim ctx (X86.codeAt pc x86DivModSyscallBytes) (pc + 0x0B#64)
      (fun pc' _ _ => pc' = pc + 0x0E#64) lm2 (x86DivIncShlLocMap locMap) (shl64ClOps 6 (vRcx + 20) 13 2) := by
    have hRax2 : lm2 (.gpr .rax) = some 6 := by simp [lm2, incReg64LocMap, setLocsMap, setLocMap]
    have hRcx2 : lm2 (.gpr .rcx) = some (vRcx + 20) := by simp [lm2, lm1, incReg64LocMap, divReg64LocMap, setLocsMap, killLocMap, shiftLocMap, setLocMap, hRcx]
    have hCf2 : lm2 (.flag .cf) = some 13 := by simp [lm2, lm1, incReg64LocMap, divReg64LocMap, setLocsMap, killLocMap, shiftLocMap, setLocMap]
    have hOf2 : lm2 (.flag .of) = some 2 := by simp [lm2, incReg64LocMap, setLocsMap, setLocMap]
    have h0 := l1_rule_shl64_cl_zero ctx hlm (pc := pc + 0x0B#64) (bs := x86ShlRaxClBytes) hext0B (by decide) (by decide) decode_x86ShlRaxCl hRax2 hRcx2 hCf2 hOf2
    have hN := l1_rule_shl64_cl_nonzero ctx hlm (pc := pc + 0x0B#64) (bs := x86ShlRaxClBytes) hext0B (by decide) (by decide) decode_x86ShlRaxCl hRax2 hRcx2 hCf2 hOf2
    have hBoth : X86L1StepSim ctx (X86.codeAt (pc + 0x0B#64) x86ShlRaxClBytes) (pc + 0x0B#64)
        (fun pc' _ _ => pc' = pc + 0x0B#64 + BitVec.ofNat 64 x86ShlRaxClBytes.length) lm2 (x86DivIncShlLocMap locMap)
        (shl64ClOps 6 (vRcx + 20) 13 2) := fun rb env k _ => if hcl : ((rb.readReg8 .cl).toNat &&& 63) = 0 then h0 rb env k hcl else hN rb env k hcl
    exact l1Step_weaken_pcPost (l1Step_slice (off := 0x0B) (by decide) (by decide) rfl hBoth)
      (fun _ _ _ h => by simpa [x86ShlRaxClBytes, BitVec.add_assoc] using h)
  exact l1Step_cons (l1Step_cons hDiv hInc) hShl

/-- **Stress #3 B1 Tail (`0x0E → retAddr`)**: composes 6-arg `syscall` (killing `rcx`/`r11` via
    `Op.undef`) + `ret` via `l1Step_cons` in `.erased` mode over real `x86V4Arch` and
    `X86.codeAt pc x86DivModSyscallBytes` (in `.traced` mode `x86V4Arch.wpSyscall` fails closed). -/
public theorem x86DivModSyscall_syscall_ret_sim
    (ctx : X86L1Ctx x86V4Arch) (hlm : ctx.lm = .erased) {pc : BitVec 64} {h : AsmCore.SyscallHandler}
    {ret : BitVec 64} {locMap : X86LocMap} {vRax vRdi vRsi vRdx vR10 vR8 vR9 vRsp : VarId}
    (hext0E : ctx.runCfg.prog.externAt? (pc + 0x0E#64) = none) (hext10 : ctx.runCfg.prog.externAt? (pc + 0x10#64) = none)
    (hRax : locMap (.gpr .rax) = some vRax) (hRsp : locMap (.gpr .rsp) = some vRsp)
    (hsvc : ∀ rb (s : X86.State), s.status = .Running → s.rip = pc + 0x0E#64 → X86Regs.ofState s = rb →
      ∀ sRaw : X86.State, ctx.runCfg.prog.svc (X86.syscallPreState 2 s) sRaw ↔ sRaw = X86.liftHandler h (X86.syscallPreState 2 s))
    (hret : ∀ rb (s : X86.State), s.status = .Running → s.rip = pc + 0x0E#64 → X86Regs.ofState s = rb →
      h X86.x86Abi (AsmCore.SyscallArgs.mk (rb.readReg64 .rdi) (rb.readReg64 .rsi) (rb.readReg64 .rdx)
        (rb.readReg64 .r10) (rb.readReg64 .r8) (rb.readReg64 .r9) (rb.readReg64 .rsp)) s.mem s.os =
        AsmCore.SyscallResult.retVal s.mem s.os ret) :
    X86L1StepSimG ctx (X86.codeAt pc x86DivModSyscallBytes) (pc + 0x0E#64)
      (fun rb _ => ∀ sc, x86SyscallContract.whitelist (rb.readReg64 .rax) = some sc → sc.isExiting = false)
      (fun pc' _ env' => pc' = (envGet env' 2).as64) locMap (setLocMap (shiftLocMap 3 (syscall6LocMap locMap)) (.gpr .rsp) 0)
      ([.syscall vRax [vRdi, vRsi, vRdx, vR10, vR8, vR9], .undef (.int .w64), .undef (.int .w64)] ++
       [.load .w64 (vRsp + 3), .pure (.const .w64 8#64) [], .pure (.bin .add .w64) [vRsp + 5, 0]]) := by
  let lm1 := syscall6LocMap locMap
  have hSys : X86L1StepSimG ctx (X86.codeAt pc x86DivModSyscallBytes) (pc + 0x0E#64)
      (fun rb _ => ∀ sc, x86SyscallContract.whitelist (rb.readReg64 .rax) = some sc → sc.isExiting = false)
      (fun pc' _ _ => pc' = pc + 0x10#64) locMap lm1
      [.syscall vRax [vRdi, vRsi, vRdx, vR10, vR8, vR9], .undef (.int .w64), .undef (.int .w64)] :=
    l1Step_weaken_pcPost (l1Step_slice (off := 0x0E) (by decide) (by decide) rfl
      (l1_rule_syscall_6arg ctx hlm (pc := pc + 0x0E#64) (h := h) (ret := ret)
        (vRdi := vRdi) (vRsi := vRsi) (vRdx := vRdx) (vR10 := vR10) (vR8 := vR8) (vR9 := vR9) hext0E hRax hsvc hret))
      (fun _ _ _ heq => by simpa [BitVec.add_assoc] using heq)
  have hRet : X86L1StepSim ctx (X86.codeAt pc x86DivModSyscallBytes) (pc + 0x10#64)
      (fun pc' _ env' => pc' = (envGet env' 2).as64) lm1 (setLocMap (shiftLocMap 3 lm1) (.gpr .rsp) 0)
      [.load .w64 (vRsp + 3), .pure (.const .w64 8#64) [], .pure (.bin .add .w64) [vRsp + 5, 0]] := by
    have hraw := l1_rule_ret ctx (pc := pc + 0x10#64) (locMap := lm1) (vRsp := vRsp + 3) hext10
      (by simp [lm1, syscall6LocMap, setLocsMap, setLocMap, shiftLocMap, hRsp])
    have h := l1Step_slice (base := pc) (fnBytes := x86DivModSyscallBytes) (off := 0x10) (by decide) (by decide) rfl hraw
    rw [Nat.add_assoc vRsp 3 2] at h; exact h
  exact l1Step_cons hSys hRet

/-- **Stress #3 Dual-Mode Audit (`.traced` vs `.erased`)**: `.divOp` emitted in `.traced` vs collapsed
    in `.erased`, `rcx`/`r11` kills in `syscall6LocMap`, `onExit` propagation in `.erased`, and
    fail-closed `wpSyscall .traced = X86.pure False`. -/
public theorem x86DivModSyscall_dualMode_divOp_and_onExit (emitTraced : LeakEvent → X86.SepProp)
    (envCtx : X86EnvCtx) (cfg : X86CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect X86.X86DivW) → Prop)
    (a b : BitVec 64) (env args : List Val) (k : List Val → X86.SepProp) (kSys : Val → X86.SepProp) (locMap : X86LocMap) :
    (wpOp (x86V4ArchWith emitTraced) .traced envCtx cfg ab onExit (.pure (.bin .udiv .w64) [1, 0]) (.int .w64 b :: .int .w64 a :: env) k =
      X86.sepConj (emitTraced (.divOp .w64 false a b)) (k (.int .w64 (evalBinOp .udiv .w64 a b) :: .int .w64 b :: .int .w64 a :: env))) ∧
    (wpOp (x86V4ArchWith emitTraced) .erased envCtx cfg ab onExit (.pure (.bin .udiv .w64) [1, 0]) (.int .w64 b :: .int .w64 a :: env) k =
      k (.int .w64 (evalBinOp .udiv .w64 a b) :: .int .w64 b :: .int .w64 a :: env)) ∧
    (syscall6LocMap locMap (.gpr .rcx) = some 1 ∧ syscall6LocMap locMap (.gpr .r11) = some 0) ∧
    ((x86V4ArchWith emitTraced).wpSyscall .erased cfg onExit X86.__NR_exit args kSys =
      X86.pure (∀ out : AsmCore.Process.ProcessOutcome, onExit out []) ∧
     (x86V4ArchWith emitTraced).wpSyscall .traced cfg onExit X86.__NR_exit_group args kSys =
      X86.pure False) := by
  have hDiv := x86_shape6_div_traced_vs_erased emitTraced envCtx cfg ab onExit a b env k
  exact ⟨hDiv.1, hDiv.2, ⟨by simp [syscall6LocMap, setLocsMap, setLocMap], by simp [syscall6LocMap, setLocsMap, setLocMap]⟩, rfl, rfl⟩

/-! ## 5. 3-Origin `Shallow.Origins` / `CallSummary X86.X86DivW` Framing for `x86MemRmwRepMemcpy` -/

/-- 3-slice `CallSummary X86.X86DivW` for `x86_mem_rmw_rep_memcpy` (`[mut dst, immut src, mut 4B counter]`). -/
@[expose] public def x86MemRmwRepSummary : CallSummary X86.X86DivW where
  params := [true, false, true]
  pre := fun _ ext _ => match ext with
    | [eDst, eSrc, eCnt] => eDst.len = eSrc.len ∧ 16 ≤ eDst.len ∧ eCnt.len = 4 | _ => False
  post := fun _ _ ins _ outs fresh => match ins, outs with
    | [_, _, bsCnt], [outDst, _, outCnt] =>
        outDst.length = (ins[1]?.getD []).length ∧ outCnt = AsmCore.leBytes32 (AsmCore.word32OfBytesLE bsCnt 0 + 16#32) ∧ fresh = []
    | _, _ => False
  consumed := []; ctDelta := some [.pc 0x401000#64]

/-- Establishes `InstOk` for `x86MemRmwRepSummary` on 3 slices (`dst`, `src`, distinct 4B `counter`). -/
public theorem x86MemRmwRepSummary_instOk_of_distinct {st : MemState} {sDst sSrc sCnt : Slice}
    (hwDst : Writable st.origins sDst) (hwCnt : Writable st.origins sCnt)
    (hDstSrc : sDst.origin ≠ sSrc.origin ∨ sDst.off + sDst.len ≤ sSrc.off ∨ sSrc.off + sSrc.len ≤ sDst.off)
    (hDstCnt : sDst.origin ≠ sCnt.origin) (hSrcCnt : sSrc.origin ≠ sCnt.origin) :
    InstOk st x86MemRmwRepSummary [sDst, sSrc, sCnt] := by
  refine InstOk.of_consumed_nil rfl rfl (fun k s hsk hpk => ?_) (fun k l s t hkl hsk hsl _ => ?_)
  · match k with
    | 0 => simp at hsk; subst hsk; exact hwDst
    | 1 => simp [x86MemRmwRepSummary] at hpk
    | 2 => simp at hsk; subst hsk; exact hwCnt
    | _ + 3 => simp at hsk
  · match k, l with
    | 0, 1 => simp at hsk hsl; subst hsk; subst hsl; exact hDstSrc
    | 0, 2 => simp at hsk hsl; subst hsk; subst hsl; exact Or.inl hDstCnt
    | 1, 2 => simp at hsk hsl; subst hsk; subst hsl; exact Or.inl hSrcCnt
    | _ + 3, _ => simp at hsk | _, _ + 3 => simp at hsl
    | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 => omega

private theorem interpFrom_congr_live (bs1 bs2 : Contents) : ∀ (i : Nat) (os : Origins),
    (∀ k o, os[k]? = some (some o) → bs1 (i + k) = bs2 (i + k)) →
    interpFrom (L := x86IpmLogic) bs1 i os = interpFrom (L := x86IpmLogic) bs2 i os
  | _, [], _ => rfl
  | i, none :: rest, h => interpFrom_congr_live bs1 bs2 (i + 1) rest fun k o hk => by
      have := h (k + 1) o hk; simpa [Nat.add_assoc, Nat.add_comm 1 k] using this
  | i, some o :: rest, h => by
      have h0 := h 0 o rfl; rw [Nat.add_zero] at h0; simp only [interpFrom, h0]
      rw [interpFrom_congr_live bs1 bs2 (i + 1) rest fun k o' hk => by
        have := h (k + 1) o' hk; simpa [Nat.add_assoc, Nat.add_comm 1 k] using this]

/-- **3-Slice `Shallow.interp` Framing over `x86IpmLogic` (`X86.SepProp`)**: simultaneously extracts
    mutable `dst`, immutable `src`, and mutable 4-byte `counter` from `interp st` and restores
    `interp (st.applyCall x86MemRmwRepSummary.params [sDst, sSrc, sCnt] [newDst, [], newCnt] [] [])`. -/
public theorem x86MemRmwRep_origins_interp_frame {st : MemState}
    {addrDst addrSrc addrCnt : BitVec 64} {n : Nat} {sDst sSrc sCnt : Slice} {oSrc : Origin}
    (hinst : InstOk st x86MemRmwRepSummary [sDst, sSrc, sCnt])
    (hDstCnt : sDst.origin ≠ sCnt.origin) (hSrcCnt : sSrc.origin ≠ sCnt.origin)
    (hresDst : Resolves st.origins addrDst n sDst) (hoSrc : st.origins[sSrc.origin]? = some (some oSrc))
    (hresSrc : Resolves st.origins addrSrc n sSrc) (hresCnt : Resolves st.origins addrCnt 4 sCnt)
    (hws : st.WellSized) :
    X86.Entails (interp (L := x86IpmLogic) st)
      (X86.ptsTo addrDst .full (st.readSlice sDst) ∗ X86.ptsTo addrSrc oSrc.kind.dq (st.readSlice sSrc) ∗
        X86.ptsTo addrCnt .full (st.readSlice sCnt) ∗
        (∀ₛ newDst : Bytes, ∀ₛ newCnt : Bytes, ⌜newDst.length = n⌝ -∗ ⌜newCnt.length = 4⌝ -∗
          X86.ptsTo addrDst .full newDst -∗ X86.ptsTo addrSrc oSrc.kind.dq (st.readSlice sSrc) -∗
          X86.ptsTo addrCnt .full newCnt -∗
          interp (L := x86IpmLogic) (st.applyCall x86MemRmwRepSummary.params [sDst, sSrc, sCnt] [newDst, [], newCnt] [] []))) := by
  rcases hinst with ⟨_, hwr, hdisj, _, _⟩
  have hwDst := hwr 0 sDst rfl rfl; have hwCnt := hwr 2 sCnt rfl rfl
  have hdj := hdisj 0 1 sDst sSrc (by decide) rfl rfl (Or.inl rfl)
  rcases hwCnt with ⟨oCnt, hoCnt, hmutCnt, _, hleCnt⟩
  rcases hresCnt with ⟨hlenCnt, oCnt', hoCnt', _, _, haddrCnt⟩
  rw [hoCnt] at hoCnt'; simp only [Option.some.injEq] at hoCnt'; subst hoCnt'
  have hdqCnt : oCnt.kind.dq = .full := by rw [hmutCnt]
  have hboundCnt : sCnt.off + sCnt.len ≤ (st.bytes sCnt.origin).length := by have := hws sCnt.origin oCnt hoCnt; omega
  let st1 := st.free sCnt.origin
  have hGetFree : ∀ oid, oid ≠ sCnt.origin → st1.origins[oid]? = st.origins[oid]? := fun oid hne => by
    simp [st1, MemState.free, List.getElem?_set_ne (Ne.symm hne)]
  have hwDst1 : Writable st1.origins sDst := by
    rcases hwDst with ⟨o, ho, hm, hn, hl⟩; exact ⟨o, by rw [hGetFree _ hDstCnt]; exact ho, hm, hn, hl⟩
  have hresDst1 : Resolves st1.origins addrDst n sDst := by
    rcases hresDst with ⟨h1, o, ho, h2, h3, h4⟩; exact ⟨h1, o, by rw [hGetFree _ hDstCnt]; exact ho, h2, h3, h4⟩
  have hoSrc1 : st1.origins[sSrc.origin]? = some (some oSrc) := by rw [hGetFree _ hSrcCnt]; exact hoSrc
  have hresSrc1 : Resolves st1.origins addrSrc n sSrc := by
    rcases hresSrc with ⟨h1, o, ho, h2, h3, h4⟩; exact ⟨h1, o, by rw [hGetFree _ hSrcCnt]; exact ho, h2, h3, h4⟩
  let wandCnt : X86.SepProp := ∀ₛ bs' : Bytes, ⌜bs'.length = sCnt.len⌝ -∗ X86.ptsTo addrCnt .full bs' -∗
    X86.ptsTo oCnt.ext.base .full (spliceBytes (st.bytes sCnt.origin) sCnt.off sCnt.len bs')
  let wand12 : X86.SepProp := ∀ₛ newBs : Bytes, ⌜newBs.length = n⌝ -∗ X86.ptsTo addrDst .full newBs -∗
    X86.ptsTo addrSrc oSrc.kind.dq (st.readSlice sSrc) -∗
    interp (L := x86IpmLogic) (st1.applyCall [true, false] [sDst, sSrc] [newBs, []] [] [])
  have hFrame12 : interp (L := x86IpmLogic) st1 ⊢
      (X86.ptsTo addrDst .full (st.readSlice sDst) ∗ X86.ptsTo addrSrc oSrc.kind.dq (st.readSlice sSrc) ∗ wand12) :=
    interp_call_write_frame (L := x86IpmLogic) hwDst1 hresDst1 hoSrc1 hresSrc1 (wellSized_free hws sCnt.origin) hdj
  have hFocusCnt : X86.ptsTo oCnt.ext.base .full (st.bytes sCnt.origin) ⊢ (X86.ptsTo addrCnt .full (st.readSlice sCnt) ∗ wandCnt) := by
    have h := EnvsEntails.ptsTo_focus_wandG (L := x86IpmLogic) (base := oCnt.ext.base) (bs := st.bytes sCnt.origin)
      (off := sCnt.off) (len := sCnt.len) (endOff := sCnt.off + sCnt.len) rfl hboundCnt
    rw [← haddrCnt] at h; exact h
  rw [interp_free_eq (L := x86IpmLogic) hoCnt, hdqCnt]
  refine X86.Entails.trans (X86.sepConj_mono hFocusCnt hFrame12) ?_
  refine X86.Entails.trans (Q := X86.ptsTo addrDst .full (st.readSlice sDst) ∗ X86.ptsTo addrSrc oSrc.kind.dq (st.readSlice sSrc) ∗
    X86.ptsTo addrCnt .full (st.readSlice sCnt) ∗ (wandCnt ∗ wand12)) (by sep_perm) ?_
  refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_))
  refine X86.sepForall_intro fun newDst => X86.sepForall_intro fun newCnt =>
    X86.sepImp_intro (X86.Entails.trans (Q := ⌜newDst.length = n⌝ ∗ (wandCnt ∗ wand12)) (by sep_perm)
      (X86.pure_sepConj_elim_left fun hLenDst =>
        X86.sepImp_intro (X86.Entails.trans (Q := ⌜newCnt.length = 4⌝ ∗ (wandCnt ∗ wand12)) (by sep_perm)
          (X86.pure_sepConj_elim_left fun hLenCnt => X86.sepImp_intro (X86.sepImp_intro (X86.sepImp_intro ?_))))))
  have hW12 : (wand12 ∗ X86.ptsTo addrDst .full newDst ∗ X86.ptsTo addrSrc oSrc.kind.dq (st.readSlice sSrc)) ⊢
      interp (L := x86IpmLogic) (st1.writeSlice sDst newDst) := by
    let tail12 := X86.ptsTo addrDst .full newDst -∗ X86.ptsTo addrSrc oSrc.kind.dq (st.readSlice sSrc) -∗
      interp (L := x86IpmLogic) (st1.applyCall [true, false] [sDst, sSrc] [newDst, []] [] [])
    refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.sepForall_elim _ newDst)) ?_
    refine X86.Entails.trans (X86.pure_sepConj_intro_left (φ := newDst.length = n) hLenDst (X86.Entails.refl _)) ?_
    refine X86.Entails.trans (Q := ((⌜newDst.length = n⌝ -∗ tail12) ∗ ⌜newDst.length = n⌝) ∗
      (X86.ptsTo addrDst .full newDst ∗ X86.ptsTo addrSrc oSrc.kind.dq (st.readSlice sSrc))) (by sep_perm) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.sepImp_mp _ _)) ?_
    refine X86.Entails.trans (Q := (tail12 ∗ X86.ptsTo addrDst .full newDst) ∗
      X86.ptsTo addrSrc oSrc.kind.dq (st.readSlice sSrc)) (by sep_perm) ?_
    exact X86.Entails.trans (X86.sepConj_mono_left _ (X86.sepImp_mp _ _)) (X86.sepImp_mp _ _)
  have hWCnt : (wandCnt ∗ X86.ptsTo addrCnt .full newCnt) ⊢
      X86.ptsTo oCnt.ext.base .full (spliceBytes (st.bytes sCnt.origin) sCnt.off sCnt.len newCnt) := by
    let tailCnt := X86.ptsTo addrCnt .full newCnt -∗
      X86.ptsTo oCnt.ext.base .full (spliceBytes (st.bytes sCnt.origin) sCnt.off sCnt.len newCnt)
    refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.sepForall_elim _ newCnt)) ?_
    refine X86.Entails.trans (X86.pure_sepConj_intro_left (φ := newCnt.length = sCnt.len) (by omega) (X86.Entails.refl _)) ?_
    refine X86.Entails.trans (Q := ((⌜newCnt.length = sCnt.len⌝ -∗ tailCnt) ∗ ⌜newCnt.length = sCnt.len⌝) ∗
      X86.ptsTo addrCnt .full newCnt) (by sep_perm) ?_
    exact X86.Entails.trans (X86.sepConj_mono_left _ (X86.sepImp_mp _ _)) (X86.sepImp_mp _ _)
  refine X86.Entails.trans (Q := (wandCnt ∗ X86.ptsTo addrCnt .full newCnt) ∗
    (wand12 ∗ X86.ptsTo addrDst .full newDst ∗ X86.ptsTo addrSrc oSrc.kind.dq (st.readSlice sSrc))) (by sep_perm) ?_
  refine X86.Entails.trans (X86.sepConj_mono hWCnt hW12) ?_
  let stFin := (st.writeSlice sDst newDst).writeSlice sCnt newCnt
  have hBytesCnt : stFin.bytes sCnt.origin = spliceBytes (st.bytes sCnt.origin) sCnt.off sCnt.len newCnt := by
    simp [stFin, MemState.writeSlice, MemState.writeOrigin, Ne.symm hDstCnt]
  have hInterpFree : interp (L := x86IpmLogic) (stFin.free sCnt.origin) = interp (L := x86IpmLogic) (st1.writeSlice sDst newDst) :=
    interpFrom_congr_live _ _ 0 _ fun k o hk => by
      have hne : k ≠ sCnt.origin := fun heq => by
        subst heq; have hlen : sCnt.origin < st.origins.length :=
          Nat.lt_of_not_le fun hge => by rw [List.getElem?_eq_none hge] at hoCnt; cases hoCnt
        simp [stFin, MemState.writeSlice, MemState.writeOrigin, MemState.free, hlen] at hk
      simp [stFin, st1, MemState.free, MemState.writeSlice, MemState.writeOrigin, hne]
  have hFin : interp (L := x86IpmLogic) stFin =
      (X86.ptsTo oCnt.ext.base .full (spliceBytes (st.bytes sCnt.origin) sCnt.off sCnt.len newCnt) ∗
        interp (L := x86IpmLogic) (st1.writeSlice sDst newDst)) := by
    rw [interp_free_eq (L := x86IpmLogic) (st := stFin) hoCnt, hdqCnt, hBytesCnt, hInterpFree]; rfl
  exact X86.Entails.of_eq hFin.symm

end ProofLib.X86.V4
