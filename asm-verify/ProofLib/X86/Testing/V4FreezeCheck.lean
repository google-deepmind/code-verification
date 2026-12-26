/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.V4.Arch
import ProofLib.Core.V4.Shallow.Origins
import ProofLib.Core.V4.L2.Raise

/-!
# ProofLib V4 x86-64 Two-Sided Track 0b Freeze Check (`ProofLib.X86.V4.FreezeCheck`)

- **Layer / Role**: Untrusted Track 0b contract freeze check (`prooflib-x86`, `Role::Proof`,
  zero `Arm64` and zero `prooflib-arm64` imports).
- **Purpose**: Binds all 8 mandatory adversarial CISC shapes, real x86-64 instruction encodings
  (`X86.decode`), real effect traces (`X86.classicCtLeakVals`, `X86.instEffects`, `X86.stepEffects`),
  all three `RawTiming` island classes, dual `LeakModel` (`erased` / `traced`) `FnRefines`
  refinement, and `ProofLib.V4.Shallow` (`Origins`, `CallSummary X86.X86DivW`, `CtCallSummary`,
  `Shallow.interp` over `x86IpmLogic` / `X86.SepProp`) directly against the frozen `4.0.0`
  `ProofLib.Core.V4` contracts.
-/

set_option autoImplicit false

namespace ProofLib.X86.V4

open ProofLib.V4
open ProofLib.V4.Shallow
open AtomSep
open AtomSep.IPM

/-- Static well-formedness check against `x86IslandSpec` and `x86CallConvTable`. -/
@[expose] public def x86FnWf (fn : V4Fn) : Bool :=
  V4Fn.wf x86IslandSpec.table x86CallConvTable.sigOf fn

/-! ## 1. Shape 1: Multi-Effect RMW + Exploded Flags (`add [rdi], eax` — `01 07`) -/

@[expose] public def x86AddMem32Bytes : List (BitVec 8) := [0x01#8, 0x07#8]

public theorem decode_x86AddMem32 :
    X86.decode x86AddMem32Bytes =
      some (.alu .add .D32 (.mem { base := some .rdi, disp := 0#64 }) (.reg .rax), 2) := by
  decide +kernel

/-- Shape 1 (`add [rdi], eax`): `load .w32` + `add` + `store .w32` + exploded `bool` flags. -/
@[expose] public def x86_shape1_addMem32 : V4Fn where
  cc := ccRmwFlags
  entry := 0
  blocks :=
    [ { params := [.int .w64, .int .w64]
        -- initial tenv: [0: rax, 1: rdi]
        ops :=
          [ .load .w32 1,                     -- 0: mem32 (i32)
            .pure (.trunc .w64 .w32) [1],     -- 0: eax (i32), 1: mem32, 2: rax, 3: rdi
            .pure (.bin .add .w32) [1, 0],    -- 0: sum (i32), 1: eax, 2: mem32, 3: rax, 4: rdi
            .store .w32 4 0,                  -- store sum to [rdi]
            .pure (.ovf .addU .w32) [2, 1],   -- 0: cf, 1: sum, 2: eax, 3: mem32
            .pure (.ovf .addS .w32) [3, 2],   -- 0: of, 1: cf, 2: sum
            .pure (.const .w32 0#32) [],      -- 0: zero32, 1: of, 2: cf, 3: sum
            .pure (.cmp .eq .w32) [3, 0],     -- 0: zf, 1: zero32, 2: of, 3: cf, 4: sum
            .pure (.cmp .slt .w32) [4, 1],    -- 0: sf, 1: zf, 2: zero32, 3: of, 4: cf, 5: sum
            .pure (.trunc .w32 .w8) [5],      -- 0: low8, 1: sf, 2: zf, 3: zero32, 4: of, 5: cf, 6: sum
            .pure .parity8 [0] ]              -- 0: pf, 1: low8, 2: sf, 3: zf, 4: zero32, 5: of, 6: cf, 7: sum
        term := .ret [7, 6, 5, 3, 2, 0] } ]

theorem x86_shape1_addMem32_wf : x86FnWf x86_shape1_addMem32 = true := by decide

/-! ## 2. Shape 2: Partial-Register Write (`mov al, bl` — `88 D8`) + `FnRefines` Fold -/

@[expose] public def x86MovAlBlBytes : List (BitVec 8) := [0x88#8, 0xD8#8]

public theorem decode_x86MovAlBl :
    X86.decode x86MovAlBlBytes = some (.mov .B8 (.reg8 .al) (.reg8 .bl), 2) := by
  decide +kernel

/-- Shape 2 (lowered L1): `mov al, bl` via `insertBits .w64 0 8` followed by reading `al`. -/
@[expose] public def x86_shape2_movAlBl_lo : V4Fn where
  cc := ccSysv2
  entry := 0
  blocks :=
    [ { params := [.int .w64, .int .w64]
        -- initial tenv: [0: rbx, 1: rax]
        ops :=
          [ .pure (.trunc .w64 .w8) [0],          -- 0: bl (i8), 1: rbx, 2: rax
            .pure (.zext .w8 .w64) [0],           -- 0: zbl (i64), 1: bl, 2: rbx, 3: rax
            .pure (.insertBits .w64 0 8) [3, 0],  -- 0: rax', 1: zbl, 2: bl, 3: rbx, 4: rax
            .pure (.trunc .w64 .w8) [0],          -- 0: al', 1: rax', ...
            .pure (.zext .w8 .w64) [0] ]          -- 0: res (i64)
        term := .ret [0] } ]

/-- Shape 2 (L2-canonicalized): folds `trunc .w64 .w8 (insertBits .w64 0 8 dst src)` directly to `src`. -/
@[expose] public def x86_shape2_movAlBl_hi : V4Fn where
  cc := ccSysv2
  entry := 0
  blocks :=
    [ { params := [.int .w64, .int .w64]
        ops :=
          [ .pure (.trunc .w64 .w8) [0],
            .pure (.zext .w8 .w64) [0] ]
        term := .ret [0] } ]

theorem x86_shape2_movAlBl_lo_wf : x86FnWf x86_shape2_movAlBl_lo = true := by decide
theorem x86_shape2_movAlBl_hi_wf : x86FnWf x86_shape2_movAlBl_hi = true := by decide

/-- Generic `FnRefines x86V4Arch lm` proof holding simultaneously in `.erased` and `.traced` modes,
    discharged directly via composed `ProofLib.V4.L2.raise_sound_pure`. -/
theorem x86_shape2_movAlBl_refines (lm : LeakModel) (ctx : X86.SepProp)
    (hPers : x86V4Arch.logic.Persistent ctx) :
    FnRefines x86V4Arch lm ctx hPers x86_shape2_movAlBl_hi x86_shape2_movAlBl_lo := by
  cases lm <;>
    exact ProofLib.V4.L2.raise_sound_pure x86V4Arch _ ctx hPers
      x86_shape2_movAlBl_lo x86_shape2_movAlBl_hi ProofLib.V4.L2.L2Hints.default rfl rfl rfl

theorem x86_shape2_movAlBl_refines_erased :
    FnRefines x86V4Arch .erased X86.emp X86.sepPersistent_emp
      x86_shape2_movAlBl_hi x86_shape2_movAlBl_lo :=
  x86_shape2_movAlBl_refines .erased X86.emp X86.sepPersistent_emp

theorem x86_shape2_movAlBl_refines_traced :
    FnRefines x86V4Arch .traced X86.emp X86.sepPersistent_emp
      x86_shape2_movAlBl_hi x86_shape2_movAlBl_lo :=
  x86_shape2_movAlBl_refines .traced X86.emp X86.sepPersistent_emp

/-! ## 3. Shape 3: Flag Tri-State (`inc`, `imul`, `bsf`, `shl cl`) -/

@[expose] public def x86IncRaxBytes : List (BitVec 8) := [0x48#8, 0xFF#8, 0xC0#8]
def x86ImulRaxRbxBytes : List (BitVec 8) := [0x48#8, 0x0F#8, 0xAF#8, 0xC3#8]
def x86BsfRaxRbxBytes : List (BitVec 8) := [0x48#8, 0x0F#8, 0xBC#8, 0xC3#8]
@[expose] public def x86ShlRaxClBytes : List (BitVec 8) := [0x48#8, 0xD3#8, 0xE0#8]

public theorem decode_x86IncRax : X86.decode x86IncRaxBytes = some (.unary .inc .Q64 (.reg .rax), 3) := by decide +kernel
theorem decode_x86ImulRaxRbx : X86.decode x86ImulRaxRbxBytes = some (.imul2 .Q64 .rax (.reg .rbx), 4) := by decide +kernel
theorem decode_x86BsfRaxRbx : X86.decode x86BsfRaxRbxBytes = some (.bsf .Q64 .rax (.reg .rbx), 4) := by decide +kernel
public theorem decode_x86ShlRaxCl : X86.decode x86ShlRaxClBytes = some (.shift .shl .Q64 (.reg .rax) .cl, 3) := by decide +kernel

/-- Shape 3: preserved `CF` (`inc`), `Op.undef .bool` (`imul`/`bsf`), and `select .bool` (`shl cl`). -/
@[expose] public def x86_shape3_flagTriState : V4Fn where
  cc := ccFlagTriState
  entry := 0
  blocks :=
    [ { params := [.int .w64, .int .w64, .bool]
        -- initial tenv: [0: oldCf, 1: shAmt, 2: x]
        ops :=
          [ .pure (.const .w64 1#64) [],       -- 0: one, 1: oldCf, 2: shAmt, 3: x
            .pure (.bin .add .w64) [3, 0],     -- 0: incVal, 1: one, 2: oldCf, 3: shAmt, 4: x
            .pure (.const .w64 0#64) [],       -- 0: zero, 1: incVal, 2: one, 3: oldCf, 4: shAmt, 5: x
            .pure (.cmp .eq .w64) [1, 0],      -- 0: incZf, 1: zero, 2: incVal, 3: one, 4: oldCf, 5: shAmt, 6: x
            .pure (.ovf .addS .w64) [6, 3],    -- 0: incOf, 1: incZf, 2: zero, 3: incVal, 4: one, 5: oldCf, 6: shAmt, 7: x
            .undef .bool,                      -- 0: undefFlag, 1: incOf, 2: incZf, 3: zero, 4: incVal, 5: one, 6: oldCf, 7: shAmt, 8: x
            .pure (.cmp .eq .w64) [7, 3],      -- 0: cntIsZero, 1: undefFlag, 2: incOf, 3: incZf, 4: zero, 5: incVal, 6: one, 7: oldCf, 8: shAmt, 9: x
            .pure (.bin .shl .w64) [9, 8],     -- 0: shifted, 1: cntIsZero, 2: undefFlag, ..., 5: zero, ..., 8: oldCf, 9: shAmt, 10: x
            .pure (.cmp .slt .w64) [0, 5],     -- 0: newCf, 1: shifted, 2: cntIsZero, 3: undefFlag, ..., 9: oldCf
            .pure (.select .bool) [2, 9, 0] ]  -- 0: shlCf, ..., 4: undefFlag, ..., 10: oldCf
        term := .ret [10, 4, 0] } ]

theorem x86_shape3_flagTriState_wf : x86FnWf x86_shape3_flagTriState = true := by decide

/-! ## 4. Shape 4: Self-Looping String Op (`rep movsq` — `F3 48 A5`) -/

@[expose] public def x86RepMovsqBytes : List (BitVec 8) := [0xF3#8, 0x48#8, 0xA5#8]

public theorem decode_x86RepMovsq : X86.decode x86RepMovsqBytes = some (.movs .Q64 .rep, 3) := by decide +kernel

/-- Shape 4 (`rep movsq`): explicit 1-block self-loop (`blocks[1]`) copying 8 bytes per iteration
    with zero `memCopy`/`memFill` intrinsics. -/
@[expose] public def x86_shape4_repMovsq : V4Fn where
  cc := ccRepMovsq
  entry := 0
  blocks :=
    [ -- blocks[0]: entry guard (`cnt == 0` skips straight to exit `blocks[2]`)
      { params := [.int .w64, .int .w64, .int .w64]
        ops :=
          [ .pure (.const .w64 0#64) [],    -- 0: zero, 1: cnt, 2: src, 3: dst
            .pure (.cmp .eq .w64) [1, 0] ]  -- 0: done, 1: zero, 2: cnt, 3: src, 4: dst
        term := .condBr 0 2 [4] 1 [4, 3, 2] },
      -- blocks[1]: 1-block self-loop body copying 8B per iteration (`condBr` loops back to `1`)
      { params := [.int .w64, .int .w64, .int .w64]
        ops :=
          [ .load .w64 1,                   -- 0: word, 1: cnt, 2: src, 3: dst
            .store .w64 3 0,                -- store word to [dst]
            .pure (.const .w64 8#64) [],    -- 0: eight, 1: word, 2: cnt, 3: src, 4: dst
            .pure (.bin .add .w64) [4, 0],  -- 0: dst', 1: eight, 2: word, 3: cnt, 4: src, 5: dst
            .pure (.bin .add .w64) [4, 1],  -- 0: src', 1: dst', 2: eight, 3: word, 4: cnt, 5: src, 6: dst
            .pure (.const .w64 1#64) [],    -- 0: one, 1: src', 2: dst', 3: eight, 4: word, 5: cnt, 6: src, 7: dst
            .pure (.bin .sub .w64) [5, 0],  -- 0: cnt', 1: one, 2: src', 3: dst', ...
            .pure (.const .w64 0#64) [],    -- 0: zero, 1: cnt', 2: one, 3: src', 4: dst', ...
            .pure (.cmp .eq .w64) [1, 0] ]  -- 0: done, 1: zero, 2: cnt', 3: one, 4: src', 5: dst', ...
        term := .condBr 0 2 [5] 1 [5, 4, 2] },
      -- blocks[2]: exit returning final `dst`
      { params := [.int .w64]
        ops := []
        term := .ret [0] } ]

theorem x86_shape4_repMovsq_wf : x86FnWf x86_shape4_repMovsq = true := by decide

/-! ## 5. Shape 5: Implicit-Stack `push`/`pop`/`call`/`ret` + `callerReturnSlot` -/

@[expose] public def x86PushRbxBytes : List (BitVec 8) := [0x53#8]
@[expose] public def x86PopRbxBytes : List (BitVec 8) := [0x5B#8]
def x86CallRelBytes : List (BitVec 8) := [0xE8#8, 0x10#8, 0x00#8, 0x00#8, 0x00#8]
def x86RetBytes : List (BitVec 8) := [0xC3#8]

public theorem decode_x86PushRbx : X86.decode x86PushRbxBytes = some (.push .Q64 (.reg .rbx), 1) := by decide +kernel
public theorem decode_x86PopRbx : X86.decode x86PopRbxBytes = some (.pop .Q64 (.reg .rbx), 1) := by decide +kernel
theorem decode_x86CallRel : X86.decode x86CallRelBytes = some (.callRel 0x10#64, 5) := by decide +kernel
theorem decode_x86Ret : X86.decode x86RetBytes = some (.ret 0#16, 1) := by decide +kernel

/-- Shape 5: explicit `alloca` spill across `Op.call` governed by `callerReturnSlot := true`. -/
@[expose] public def x86_shape5_implicitStackCall : V4Fn where
  cc := ccSysv2
  entry := 0
  allocas := [{ size := 16, align := 8 }]
  blocks :=
    [ { params := [.int .w64, .int .w64]
        ops :=
          [ .pure (.allocaAddr 0 0) [],      -- 0: slotPtr, 1: rsi, 2: rdi
            .store .w64 0 2,                 -- spill rdi to [alloca 0]
            .call 10 ccSysv2 [2, 1],         -- 0: calleeRet, 1: slotPtr, 2: rsi, 3: rdi
            .load .w64 1,                    -- 0: savedRdi, 1: calleeRet, ...
            .pure (.bin .add .w64) [1, 0] ]  -- 0: sum
        term := .ret [0] } ]

theorem x86_shape5_implicitStackCall_wf : x86FnWf x86_shape5_implicitStackCall = true := by decide

theorem x86_shape5_callerReturnSlot :
    (x86CallConvTable.lookup x86_shape5_implicitStackCall.cc).map (·.callerReturnSlot) =
      some true := rfl

/-! ## 6. Shape 6: Faulting 128-by-64 `div rcx` (`48 F7 F1`) + `.divOp` / `X86DivW.q64` -/

@[expose] public def x86DivRcxBytes : List (BitVec 8) := [0x48#8, 0xF7#8, 0xF1#8]

public theorem decode_x86DivRcx : X86.decode x86DivRcxBytes = some (.mulDiv .div .Q64 (.reg .rcx), 3) := by
  decide +kernel

/-- Real `X86.instEffects` for `div rcx` emits `.divOp (.q64 rdx) false rax rcx` matching `X86DivW.q64`. -/
theorem x86_shape6_instEffects_divOp (s s' : X86.State) :
    X86.instEffects s s' (.mulDiv .div .Q64 (.reg .rcx)) 3 =
      [.divOp (.q64 (s.readReg64 .rdx)) false (s.readReg64 .rax) (s.readReg64 .rcx)] := by
  dsimp only [X86.instEffects, X86.instEffectsBase, X86.classicCtLeakVals]
  simp [X86.rmReadEff, X86.readRmOperand, X86.CpuState.readRegSize]
  decide

/-- Shape 6 (`div rcx`): explicit `Op.assert` for `d ≠ 0` and `rdx <u d` before `bin .udiv .w64`. -/
@[expose] public def x86_shape6_div128By64 : V4Fn where
  cc := ccDiv128
  entry := 0
  blocks :=
    [ { params := [.int .w64, .int .w64, .int .w64]
        -- initial tenv: [0: rcx (d), 1: rax (lo), 2: rdx (hi)]
        ops :=
          [ .pure (.const .w64 0#64) [],       -- 0: zero, 1: d, 2: lo, 3: hi
            .pure (.cmp .ne .w64) [1, 0],      -- 0: dNz, 1: zero, 2: d, 3: lo, 4: hi
            .assert 0,                         -- assert d ≠ 0
            .pure (.cmp .ult .w64) [4, 2],     -- 0: noOvf, 1: dNz, 2: zero, 3: d, 4: lo, 5: hi
            .assert 0,                         -- assert rdx <u d
            .pure (.bin .udiv .w64) [4, 3],    -- 0: quot, 1: noOvf, 2: dNz, 3: zero, 4: d, 5: lo, 6: hi
            .pure (.bin .urem .w64) [5, 4] ]   -- 0: rem, 1: quot, ...
        term := .ret [1, 0] } ]

theorem x86_shape6_div128By64_wf : x86FnWf x86_shape6_div128By64 = true := by decide

/-- In `.traced` mode `wpOp` on `bin .udiv .w64` emits `LeakEvent.divOp .w64 false a b`; in
    `.erased` mode leakage collapses completely. -/
public theorem x86_shape6_div_traced_vs_erased (emitTraced : LeakEvent → X86.SepProp)
    (envCtx : X86EnvCtx) (cfg : X86CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect X86.X86DivW) → Prop)
    (a b : BitVec 64) (env : List Val) (k : List Val → X86.SepProp) :
    (wpOp (x86V4ArchWith emitTraced) .traced envCtx cfg ab onExit
        (.pure (.bin .udiv .w64) [1, 0]) (.int .w64 b :: .int .w64 a :: env) k =
      X86.sepConj (emitTraced (.divOp .w64 false a b))
        (k (.int .w64 (evalBinOp .udiv .w64 a b) :: .int .w64 b :: .int .w64 a :: env))) ∧
    (wpOp (x86V4ArchWith emitTraced) .erased envCtx cfg ab onExit
        (.pure (.bin .udiv .w64) [1, 0]) (.int .w64 b :: .int .w64 a :: env) k =
      k (.int .w64 (evalBinOp .udiv .w64 a b) :: .int .w64 b :: .int .w64 a :: env)) := by
  constructor
  · simp [wpOp, x86V4ArchWith, BinOp.isDiv, BinOp.isSignedDiv, evalCorePureOp,
      envGetList, envGet, argAt, Val.asInt]
  · simp [wpOp, x86V4ArchWith, BinOp.isDiv, BinOp.isSignedDiv, evalCorePureOp,
      envGetList, envGet, argAt, Val.asInt]
    exact X86.emp_sepConj _

/-! ## 7. Shape 7: Aligned 128-Bit SSE Load (`movaps`/`movdqa xmm0, [rdi]`) -/

@[expose] public def x86MovapsBytes : List (BitVec 8) := [0x0F#8, 0x28#8, 0x07#8]
def x86MovdqaBytes : List (BitVec 8) := [0x66#8, 0x0F#8, 0x6F#8, 0x07#8]

public theorem decode_x86Movaps :
    X86.decode x86MovapsBytes =
      some (.sseMove128 .movaps (.xmm .xmm0) (.mem { base := some .rdi, disp := 0#64 }), 3) := by
  decide +kernel

theorem decode_x86Movdqa :
    X86.decode x86MovdqaBytes =
      some (.sseMove128 .movdqa (.xmm .xmm0) (.mem { base := some .rdi, disp := 0#64 }), 4) := by
  decide +kernel

/-- Shape 7: asserts `(addr &&& 15) == 0` before `Op.load .w128`. -/
@[expose] public def x86_shape7_alignedSseLoad128 : V4Fn where
  cc := ccSysvVec1
  entry := 0
  blocks :=
    [ { params := [.int .w64]
        ops :=
          [ .pure (.const .w64 15#64) [],    -- 0: mask15, 1: addr
            .pure (.bin .and .w64) [1, 0],   -- 0: low4, 1: mask15, 2: addr
            .pure (.const .w64 0#64) [],     -- 0: zero, 1: low4, 2: mask15, 3: addr
            .pure (.cmp .eq .w64) [1, 0],    -- 0: aligned, 1: zero, 2: low4, 3: mask15, 4: addr
            .assert 0,                       -- assert 16-byte alignment
            .load .w128 4 ]                  -- 0: vec (v128)
        term := .ret [0] } ]

theorem x86_shape7_alignedSseLoad128_wf : x86FnWf x86_shape7_alignedSseLoad128 = true := by decide

/-! ## 8. Shape 8: `syscall` (`0F 05`) Killing `rcx`/`r11` + `tlsBase` + `onExit` -/

@[expose] public def x86SyscallBytes : List (BitVec 8) := [0x0F#8, 0x05#8]

public theorem decode_x86Syscall : X86.decode x86SyscallBytes = some (.syscall, 2) := by decide +kernel

/-- Shape 8 (`syscall`): reads `CorePureOp.tlsBase`, issues a 6-arg `Op.syscall`, kills `rcx`
    and `r11` via `Op.undef (.int .w64)`, and returns the 64-bit syscall result. -/
@[expose] public def x86_shape8_syscallKillRcxR11 : V4Fn where
  cc := ccSysv6
  entry := 0
  blocks :=
    [ { params := List.replicate 6 (.int .w64)
        -- initial tenv: [0: a5, 1: a4, 2: a3, 3: a2, 4: a1, 5: a0]
        ops :=
          [ .pure .tlsBase [],                 -- 0: tls, 1: a5, ..., 6: a0
            .pure (.const .w64 1#64) [],       -- 0: nrWrite, 1: tls, 2: a5, ..., 7: a0
            .syscall 0 [7, 6, 5, 4, 3, 2],     -- 0: sysRet, 1: nrWrite, 2: tls, ...
            .undef (.int .w64),                -- 0: killedRcx, 1: sysRet, ...
            .undef (.int .w64) ]               -- 0: killedR11, 1: killedRcx, 2: sysRet, ...
        term := .ret [2] } ]

theorem x86_shape8_syscallKillRcxR11_wf : x86FnWf x86_shape8_syscallKillRcxR11 = true := by decide

theorem x86_shape8_exit_propagates_onExit (cfg : X86CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect X86.X86DivW) → Prop)
    (args : List Val) (k : Val → X86.SepProp) :
    x86V4Arch.wpSyscall .erased cfg onExit X86.__NR_exit args k =
      X86.pure (∀ out : AsmCore.Process.ProcessOutcome, onExit out []) ∧
    x86V4Arch.wpSyscall .traced cfg onExit X86.__NR_exit_group args k =
      X86.pure False :=
  ⟨rfl, rfl⟩

/-! ## 9. Real `X86.classicCtLeakVals` / `X86.stepEffects` Agreement Across All 3 `RawTiming` Classes -/

def x86PxorBytes : List (BitVec 8) := [0x66#8, 0x0F#8, 0xEF#8, 0xC1#8]
@[expose] public def x86AddsdBytes : List (BitVec 8) := [0xF2#8, 0x0F#8, 0x58#8, 0xC1#8]

theorem decode_x86Pxor :
    X86.decode x86PxorBytes = some (.sseBitwise .pxor .xmm0 (.xmm .xmm1), 4) := by decide +kernel

public theorem decode_x86Addsd :
    X86.decode x86AddsdBytes = some (.sseFpBin .add .f64 .xmm0 (.xmm .xmm1), 4) := by decide +kernel

/-- All 3 `x86IslandSpec.table` `RawTiming` classes agree with real `X86.classicCtLeakVals` and
    `X86.stepEffects` when fetched from executable memory:
    1. `.ditSafe` (`pxor xmm0, xmm1`): `classicCtLeakVals = []`, `stepEffects = [.pc s.rip]`,
       `ctTrace? = some [.pc s.rip]`.
    2. `.leakInputs` (`bsf rax, rbx`): `stepEffects = [.pc s.rip, .nonDit [rbx]]`.
    3. `.varTime` (`addsd xmm0, xmm1`): `stepEffects = [.pc s.rip, .varTime]`,
       `ctTrace? = none` (and `x86V4Arch.emitLeak .traced (.rawVarTime rawAddsd)` fails closed). -/
theorem x86_island_rawTiming_agrees_with_effects (prog : X86.Program) (s s' : X86.State) :
    (rawTiming? x86IslandSpec.table rawPxor = some .ditSafe ∧
      X86.classicCtLeakVals s (.sseBitwise .pxor .xmm0 (.xmm .xmm1)) 4 = [] ∧
      (prog.fetchMem s.mem s.rip = some (.sseBitwise .pxor .xmm0 (.xmm .xmm1), 4) →
        X86.stepEffects prog s s' = [.pc s.rip] ∧
          AsmCore.ctTrace? (X86.stepEffects prog s s') = some [.pc s.rip])) ∧
    (rawTiming? x86IslandSpec.table rawBsf64 = some .leakInputs ∧
      (prog.fetchMem s.mem s.rip = some (.bsf .Q64 .rax (.reg .rbx), 4) →
        X86.stepEffects prog s s' = [.pc s.rip, .nonDit [s.readReg64 .rbx]])) ∧
    (rawTiming? x86IslandSpec.table rawAddsd = some .varTime ∧
      (prog.fetchMem s.mem s.rip = some (.sseFpBin .add .f64 .xmm0 (.xmm .xmm1), 4) →
        X86.stepEffects prog s s' = [.pc s.rip, .varTime] ∧
          AsmCore.ctTrace? (X86.stepEffects prog s s') = none) ∧
      x86V4Arch.emitLeak .traced (.rawVarTime rawAddsd) = X86.pure False) := by
  refine ⟨⟨rfl, rfl, fun hFetch => ?_⟩, ⟨rfl, fun hFetch => ?_⟩, ⟨rfl, fun hFetch => ?_, ?_⟩⟩
  · have hEq : X86.stepEffects prog s s' = [.pc s.rip] := by
      simp only [X86.stepEffects, hFetch]
      dsimp only [X86.instEffects, X86.instEffectsBase, X86.classicCtLeakVals]
      simp [X86.xmmReadEff]
    exact ⟨hEq, by rw [hEq]; rfl⟩
  · simp only [X86.stepEffects, hFetch]
    dsimp only [X86.instEffects, X86.instEffectsBase, X86.classicCtLeakVals]
    simp [X86.rmReadEff, X86.rmDataVals, X86.readRmOperand, X86.CpuState.readRegSize]
  · have hEq : X86.stepEffects prog s s' = [.pc s.rip, .varTime] := by
      simp only [X86.stepEffects, hFetch]
      dsimp only [X86.instEffects, X86.instEffectsBase, X86.classicCtLeakVals]
      simp [X86.xmmReadEff]
    exact ⟨hEq, by rw [hEq]; rfl⟩
  · simp [x86V4Arch, x86EmitLeak]

/-! ## 10. `Shallow.Origins` + `CallSummary X86.X86DivW` Over `x86IpmLogic` (`X86.SepProp`) -/

/-- Sample origin-generic `CallSummary X86.X86DivW` (`memcpy`-shaped `[mut, immut]`). -/
def x86MemcpySummary : CallSummary X86.X86DivW where
  params := [true, false]
  pre := fun _ ext _ =>
    match ext with
    | [eDst, eSrc] => eDst.len = eSrc.len
    | _ => False
  post := fun _ _ ins _ outs fresh =>
    match ins, outs with
    | [_, bsSrc], [outDst, _] => outDst = bsSrc ∧ fresh = []
    | _, _ => False
  consumed := []
  ctDelta := some [.pc 0x401000#64]

/-- Constant-time call summary instantiated with `DivW := X86.X86DivW`. -/
def x86CtMemcpySummary : CtCallSummary Nat (List (BitVec 8)) X86.X86DivW where
  ctDelta := fun _ => [.pc 0x401000#64]
  summary := fun _ _ => x86MemcpySummary
  ctDelta_eq := fun _ _ => rfl
  ctDelta_clean := fun _ => ⟨[.pc 0x401000#64], rfl⟩

/-- `Shallow.interp` elaborates directly over `x86IpmLogic` (`X86.SepProp`) and frames a
    `CallSummary X86.X86DivW` call via `interp_call_write_frame_of_instOk`. -/
theorem x86_origins_interp_call_frame {st : MemState}
    {addrDst addrSrc : BitVec 64} {n : Nat} {sDst sSrc : Slice} {oSrc : Origin}
    (hinst : InstOk st x86MemcpySummary [sDst, sSrc])
    (hresDst : Resolves st.origins addrDst n sDst)
    (hoSrc : st.origins[sSrc.origin]? = some (some oSrc))
    (hresSrc : Resolves st.origins addrSrc n sSrc)
    (hws : st.WellSized) :
    X86.Entails (interp (L := x86IpmLogic) st)
      (X86.sepConj (X86.ptsTo addrDst .full (st.readSlice sDst))
        (X86.sepConj (X86.ptsTo addrSrc oSrc.kind.dq (st.readSlice sSrc))
          (X86.sepForall fun newBs : Bytes =>
            X86.sepImp (X86.pure (newBs.length = n))
              (X86.sepImp (X86.ptsTo addrDst .full newBs)
                (X86.sepImp (X86.ptsTo addrSrc oSrc.kind.dq (st.readSlice sSrc))
                  (interp (L := x86IpmLogic)
                    (st.applyCall [true, false] [sDst, sSrc] [newBs, []] [] []))))))) :=
  interp_call_write_frame_of_instOk (L := x86IpmLogic) rfl hinst hresDst hoSrc hresSrc hws

/-- Constant-time noninterference of `x86CtMemcpySummary` over `X86.X86DivW`. -/
theorem x86_ctMemcpy_noninterference (n : Nat) (sec₁ sec₂ : List (BitVec 8)) :
    AsmCore.ctTraceEquiv (x86CtMemcpySummary.ctDelta n) (x86CtMemcpySummary.ctDelta n) :=
  x86CtMemcpySummary.noninterference n sec₁ sec₂ _ _ rfl rfl

end ProofLib.X86.V4
