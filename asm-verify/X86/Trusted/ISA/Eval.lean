/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import X86.Trusted.ISA.EvalAlu
public import X86.Trusted.ISA.EvalSse
public import X86.Trusted.ISA.EvalSseExt
public import X86.Trusted.ISA.EvalSseFp
public import X86.Trusted.ISA.EvalBmi
public import X86.Trusted.ISA.EvalAvx
public import X86.Trusted.ISA.EvalAvxFp
public import X86.Trusted.ISA.EvalCrypto
public import X86.Trusted.ISA.EvalOpmask
public import X86.Trusted.ISA.EvalEvexInt

/-!
# x86-64 Top-Level Instruction Evaluator (`X86.Trusted.ISA.Eval`)

Defines `noSyscalls` and `execInstWithSvc`, dispatching every decoded `X86.Instr` (data movement,
stack, control flow, string instructions, `LOCK` atomics, `SYSCALL`, ALU via `EvalAlu`, SSE/SSE2
via `EvalSse`, and CPUID/XGETBV/BMI1/BMI2/ADX/MOVBE/flags/CMPXCHG16B/LODS via `EvalBmi`) to its
architectural post-state and undefined-output masks (`EvalResult`).
-/

@[expose] public section

namespace X86

/-- Supervisor-call handler that fails closed on every `SYSCALL` with
    `.Exception "unmodeled syscall"`. -/
def noSyscalls {OsExt VmExt : Type} (s : CpuState OsExt VmExt) : CpuState OsExt VmExt :=
  s.setStatus (.Exception "unmodeled syscall")

/-- Execute a single decoded x86-64 `Instr` of byte length `insnLen` on state `s`, delegating
    `SYSCALL` to `svc` after saving `rcx := s.rip + insnLen` and `r11 := s.rflags.toBitVec64`. -/
def execInstWithSvc {OsExt VmExt : Type} [AsmCore.VmMeta VmExt]
    (svc : CpuState OsExt VmExt → CpuState OsExt VmExt)
    (inst : Instr) (insnLen : Nat) (s : CpuState OsExt VmExt) : EvalResult OsExt VmExt :=
  let nextRip := s.rip + BitVec.ofNat 64 insnLen
  match inst with
  -- Data movement
  | .mov sz dst src =>
    match readOperand s sz src insnLen with
    | .error msg => EvalResult.fault s msg
    | .ok v =>
      match writeRmOperand s sz dst v insnLen with
      | .error msg => EvalResult.fault s msg
      | .ok s'     => EvalResult.pure (s'.setRip nextRip)

  | .movabs dst imm =>
    EvalResult.pure ((s.writeReg64 dst imm).setRip nextRip)

  | .movzx dstSz srcSz dst src =>
    match readRmOperand s srcSz src insnLen with
    | .error msg => EvalResult.fault s msg
    | .ok v      => EvalResult.pure ((s.writeRegSize dstSz dst v).setRip nextRip)

  | .movsx dstSz srcSz dst src =>
    match readRmOperand s srcSz src insnLen with
    | .error msg => EvalResult.fault s msg
    | .ok v      => EvalResult.pure ((s.writeRegSize dstSz dst (sext64 srcSz v)).setRip nextRip)

  | .movsxd dstSz dst src =>
    let srcSz : OpSize := if dstSz == .W16 then .W16 else .D32
    match readRmOperand s srcSz src insnLen with
    | .error msg => EvalResult.fault s msg
    | .ok v      => EvalResult.pure ((s.writeRegSize dstSz dst (sext64 srcSz v)).setRip nextRip)

  | .lea sz dst addr =>
    -- LEA ignores segment overrides (`fs:`/`gs:`).
    let off := evalEffectiveOffset s addr insnLen
    EvalResult.pure ((s.writeRegSize sz dst off).setRip nextRip)

  | .xchg sz dst src =>
    match readRmOperand s sz dst insnLen, readRmOperand s sz src insnLen with
    | .error msg, _ | _, .error msg => EvalResult.fault s msg
    | .ok vDst, .ok vSrc =>
      match dst, src with
      | .mem _, _ =>
        match writeRmOperand s sz dst vSrc insnLen with
        | .error msg => EvalResult.fault s msg
        | .ok s1 =>
          match writeRmOperand s1 sz src vDst insnLen with
          | .error msg => EvalResult.fault s msg
          | .ok s2     => EvalResult.pure (s2.setRip nextRip)
      | _, .mem _ =>
        -- Write memory `src` using the pre-instruction register state before overwriting `dst`
        -- (mirroring `evalXadd` so `xchg rax, [rax]` stores to `[old_rax]`).
        match writeRmOperand s sz src vDst insnLen with
        | .error msg => EvalResult.fault s msg
        | .ok s1 =>
          match writeRmOperand s1 sz dst vSrc insnLen with
          | .error msg => EvalResult.fault s msg
          | .ok s2     => EvalResult.pure (s2.setRip nextRip)
      | _, _ =>
        match writeRmOperand s sz dst vSrc insnLen with
        | .error msg => EvalResult.fault s msg
        | .ok s1 =>
          match writeRmOperand s1 sz src vDst insnLen with
          | .error msg => EvalResult.fault s msg
          | .ok s2     => EvalResult.pure (s2.setRip nextRip)

  | .cmovcc cc sz dst src =>
    -- Memory source is always read (faulting if unmapped even when condition is false).
    -- For 32-bit `CMOVcc`, upper 32 bits of `dst` are ALWAYS zeroed even when `cc` is false.
    match readRmOperand s sz src insnLen with
    | .error msg => EvalResult.fault s msg
    | .ok v =>
      let s1 :=
        if evalCond cc s.rflags then
          s.writeRegSize sz dst v
        else if sz == .D32 then
          s.writeReg32 dst (s.readReg32 dst)
        else
          s
      EvalResult.pure (s1.setRip nextRip)

  | .setcc cc dst =>
    let v : BitVec 64 := if evalCond cc s.rflags then 1#64 else 0#64
    match writeRmOperand s .B8 dst v insnLen with
    | .error msg => EvalResult.fault s msg
    | .ok s'     => EvalResult.pure (s'.setRip nextRip)

  | .push sz src =>
    -- Read source before decrementing `rsp` so `push rsp` pushes the original `rsp`.
    match readOperand s sz src insnLen with
    | .error msg => EvalResult.fault s msg
    | .ok v =>
      let newRsp := s.readReg64 .rsp - BitVec.ofNat 64 sz.bytes
      match writeOpSize s.mem sz newRsp v with
      | none    => EvalResult.fault s "#PF: unwritable stack memory"
      | some m' => EvalResult.pure (((s.setMem m').writeReg64 .rsp newRsp).setRip nextRip)

  | .pop sz dst =>
    -- Load from `[rsp]` and increment `rsp` before writing `dst` (handles `pop rsp` and `pop [rsp+d]`).
    let oldRsp := s.readReg64 .rsp
    match readOpSize s.mem sz oldRsp with
    | none   => EvalResult.fault s "#PF: unreadable stack memory"
    | some v =>
      let s1 := s.writeReg64 .rsp (oldRsp + BitVec.ofNat 64 sz.bytes)
      match writeRmOperand s1 sz dst v insnLen with
      | .error msg => EvalResult.fault s msg
      | .ok s2     => EvalResult.pure (s2.setRip nextRip)

  | .pushf sz                  => evalPushf sz insnLen s
  | .popf sz                   => evalPopf sz insnLen s
  | .lahf                      => evalLahf insnLen s
  | .sahf                      => evalSahf insnLen s

  | .signExt op =>
    let s1 :=
      match op with
      | .cbw  => s.writeReg16 .rax ((s.readReg8 .al).signExtend 16)
      | .cwde => s.writeReg32 .rax ((s.readReg16 .rax).signExtend 32)
      | .cdqe => s.writeReg64 .rax ((s.readReg32 .rax).signExtend 64)
      | .cwd  => s.writeReg16 .rdx (if (s.readReg16 .rax).msb then 0xffff#16 else 0#16)
      | .cdq  => s.writeReg32 .rdx (if (s.readReg32 .rax).msb then 0xffffffff#32 else 0#32)
      | .cqo  => s.writeReg64 .rdx (if (s.readReg64 .rax).msb then 0xffffffffffffffff#64 else 0#64)
    EvalResult.pure (s1.setRip nextRip)

  | .bswap sz dst =>
    let s1 :=
      match sz with
      | .Q64 => s.writeReg64 dst (bswap64 (s.readReg64 dst))
      | _    => s.writeReg32 dst (bswap32 (s.readReg32 dst))
    EvalResult.pure (s1.setRip nextRip)

  | .movbeLoad sz dst addr     => evalMovbeLoad sz dst addr insnLen s
  | .movbeStore sz addr src    => evalMovbeStore sz addr src insnLen s

  -- ALU & arithmetic
  | .alu op sz dst src         => evalAlu op sz dst src insnLen s
  | .test sz lhs rhs           => evalTest sz lhs rhs insnLen s
  | .unary op sz dst           => evalUnary op sz dst insnLen s
  | .imul2 sz dst src          => evalImul2 sz dst src insnLen s
  | .imul3 sz dst src imm      => evalImul3 sz dst src imm insnLen s
  | .mulDiv op sz src          => evalMulDiv op sz src insnLen s
  | .shift op sz dst cnt       => evalShift op sz dst cnt insnLen s
  | .shld sz dst src cnt       => evalShldShrd true sz dst src cnt insnLen s
  | .shrd sz dst src cnt       => evalShldShrd false sz dst src cnt insnLen s
  | .bitTest op sz dst bit     => evalBitTest op sz dst bit insnLen s
  | .bsf sz dst src            => evalBitScan false sz dst src insnLen s
  | .bsr sz dst src            => evalBitScan true sz dst src insnLen s
  | .tzcnt sz dst src =>
    if s.cpu.bmi1 then evalBitCount false sz dst src insnLen s
    else evalBitScan false sz dst src insnLen s
  | .lzcnt sz dst src =>
    if s.cpu.lzcnt then evalBitCount true sz dst src insnLen s
    else evalBitScan true sz dst src insnLen s
  | .popcnt sz dst src =>
    if !s.cpu.popcnt then EvalResult.fault s "#UD: popcnt requires POPCNT"
    else evalPopcnt sz dst src insnLen s
  | .andn sz dst src1 src2     => evalAndn sz dst src1 src2 insnLen s
  | .bextr sz dst src1 src2    => evalBextr sz dst src1 src2 insnLen s
  | .blsi sz dst src           => evalBlsi sz dst src insnLen s
  | .blsmsk sz dst src         => evalBlsmsk sz dst src insnLen s
  | .blsr sz dst src           => evalBlsr sz dst src insnLen s
  | .bzhi sz dst src1 src2     => evalBzhi sz dst src1 src2 insnLen s
  | .mulx sz dstHi dstLo src   => evalMulx sz dstHi dstLo src insnLen s
  | .pdep sz dst src mask      => evalPdep sz dst src mask insnLen s
  | .pext sz dst src mask      => evalPext sz dst src mask insnLen s
  | .rorx sz dst src imm       => evalRorx sz dst src imm insnLen s
  | .shlx sz dst src cnt       => evalShiftX .shl sz dst src cnt insnLen s
  | .shrx sz dst src cnt       => evalShiftX .shr sz dst src cnt insnLen s
  | .sarx sz dst src cnt       => evalShiftX .sar sz dst src cnt insnLen s
  | .adcx sz dst src           => evalAdcxAdox false sz dst src insnLen s
  | .adox sz dst src           => evalAdcxAdox true sz dst src insnLen s
  | .cmpxchg sz dst src        => evalCmpxchg sz dst src insnLen s
  | .cmpxchg16b addr           => evalCmpxchg16b addr insnLen s
  | .xadd sz dst src           => evalXadd sz dst src insnLen s

  -- Control flow & system
  | .jmpRel disp =>
    EvalResult.pure (s.setRip (nextRip + disp))

  | .jmpInd target =>
    match readRmOperand s .Q64 target insnLen with
    | .error msg => EvalResult.fault s msg
    | .ok tgt    => EvalResult.pure (s.setRip tgt)

  | .jccRel cc disp =>
    let tgt := if evalCond cc s.rflags then nextRip + disp else nextRip
    EvalResult.pure (s.setRip tgt)

  | .callRel disp =>
    let newRsp := s.readReg64 .rsp - 8#64
    match writeOpSize s.mem .Q64 newRsp nextRip with
    | none    => EvalResult.fault s "#PF: unwritable stack memory"
    | some m' => EvalResult.pure (((s.setMem m').writeReg64 .rsp newRsp).setRip (nextRip + disp))

  | .callInd target =>
    match readRmOperand s .Q64 target insnLen with
    | .error msg => EvalResult.fault s msg
    | .ok tgt =>
      let newRsp := s.readReg64 .rsp - 8#64
      match writeOpSize s.mem .Q64 newRsp nextRip with
      | none    => EvalResult.fault s "#PF: unwritable stack memory"
      | some m' => EvalResult.pure (((s.setMem m').writeReg64 .rsp newRsp).setRip tgt)

  | .ret imm16 =>
    let oldRsp := s.readReg64 .rsp
    match readOpSize s.mem .Q64 oldRsp with
    | none        => EvalResult.fault s "#PF: unreadable stack memory"
    | some retRip =>
      let newRsp := oldRsp + 8#64 + imm16.zeroExtend 64
      EvalResult.pure ((s.writeReg64 .rsp newRsp).setRip retRip)

  | .syscall =>
    let sPre := (s.writeReg64 .rcx nextRip).writeReg64 .r11 s.rflags.toBitVec64
    EvalResult.pure (svc sPre)

  | .cpuid                     => evalCpuid insnLen s
  | .xgetbv                    => evalXgetbv insnLen s

  | .hlt =>
    -- Privileged (CPL=0 only) per Intel SDM Vol. 2A `HLT`; raises `#GP(0)` in CPL=3 Linux user space.
    EvalResult.fault s "#GP: privileged instruction (hlt)"

  | .ud2 =>
    EvalResult.fault s "#UD: undefined instruction (ud2)"

  | .int3 =>
    EvalResult.fault s "#BP: breakpoint (int3)"

  | .nop | .pause | .fence _ | .prefetch _ _ | .prefetchw _ =>
    EvalResult.pure (s.setRip nextRip)

  | .cld =>
    EvalResult.pure ((s.setRFlags { s.rflags with df := false }).setRip nextRip)

  | .std =>
    EvalResult.pure ((s.setRFlags { s.rflags with df := true }).setRip nextRip)

  -- String operations (exact single-iteration hardware step for REP/REPE/REPNE)
  | .movs sz pfx =>
    let hasRep := pfx != .none
    if hasRep && s.readReg64 .rcx == 0#64 then
      EvalResult.pure (s.setRip nextRip)
    else
      let rsi := s.readReg64 .rsi
      let rdi := s.readReg64 .rdi
      match readOpSize s.mem sz rsi with
      | none   => EvalResult.fault s "#PF: unreadable memory (movs)"
      | some v =>
        match writeOpSize s.mem sz rdi v with
        | none    => EvalResult.fault s "#PF: unwritable memory (movs)"
        | some m' =>
          let delta := stringStepDelta sz s.rflags.df
          let s1 := ((s.setMem m').writeReg64 .rsi (rsi + delta)).writeReg64 .rdi (rdi + delta)
          if hasRep then
            let rcx' := s1.readReg64 .rcx - 1#64
            let rip' := if rcx' == 0#64 then nextRip else s.rip
            EvalResult.pure ((s1.writeReg64 .rcx rcx').setRip rip')
          else
            EvalResult.pure (s1.setRip nextRip)

  | .stos sz pfx =>
    let hasRep := pfx != .none
    if hasRep && s.readReg64 .rcx == 0#64 then
      EvalResult.pure (s.setRip nextRip)
    else
      let rdi := s.readReg64 .rdi
      let v := s.readRegSize sz .rax
      match writeOpSize s.mem sz rdi v with
      | none    => EvalResult.fault s "#PF: unwritable memory (stos)"
      | some m' =>
        let delta := stringStepDelta sz s.rflags.df
        let s1 := (s.setMem m').writeReg64 .rdi (rdi + delta)
        if hasRep then
          let rcx' := s1.readReg64 .rcx - 1#64
          let rip' := if rcx' == 0#64 then nextRip else s.rip
          EvalResult.pure ((s1.writeReg64 .rcx rcx').setRip rip')
        else
          EvalResult.pure (s1.setRip nextRip)

  | .lods sz pfx               => evalLods sz pfx insnLen s

  | .scas sz pfx =>
    let hasRep := pfx != .none
    if hasRep && s.readReg64 .rcx == 0#64 then
      EvalResult.pure (s.setRip nextRip)
    else
      let rdi := s.readReg64 .rdi
      match readOpSize s.mem sz rdi with
      | none     => EvalResult.fault s "#PF: unreadable memory (scas)"
      | some rhs =>
        let lhs := s.readRegSize sz .rax
        let (_, flags) := computeSub sz lhs rhs false s.rflags.df
        let delta := stringStepDelta sz s.rflags.df
        let s1 := (s.writeReg64 .rdi (rdi + delta)).setRFlags flags
        if hasRep then
          let rcx' := s1.readReg64 .rcx - 1#64
          let cont := rcx' != 0#64 && (if pfx == .rep then flags.zf else !flags.zf)
          let rip' := if cont then s.rip else nextRip
          EvalResult.pure ((s1.writeReg64 .rcx rcx').setRip rip')
        else
          EvalResult.pure (s1.setRip nextRip)

  | .cmps sz pfx =>
    let hasRep := pfx != .none
    if hasRep && s.readReg64 .rcx == 0#64 then
      EvalResult.pure (s.setRip nextRip)
    else
      let rsi := s.readReg64 .rsi
      let rdi := s.readReg64 .rdi
      match readOpSize s.mem sz rsi, readOpSize s.mem sz rdi with
      | none, _ | _, none => EvalResult.fault s "#PF: unreadable memory (cmps)"
      | some lhs, some rhs =>
        let (_, flags) := computeSub sz lhs rhs false s.rflags.df
        let delta := stringStepDelta sz s.rflags.df
        let s1 := ((s.writeReg64 .rsi (rsi + delta)).writeReg64 .rdi (rdi + delta)).setRFlags flags
        if hasRep then
          let rcx' := s1.readReg64 .rcx - 1#64
          let cont := rcx' != 0#64 && (if pfx == .rep then flags.zf else !flags.zf)
          let rip' := if cont then s.rip else nextRip
          EvalResult.pure ((s1.writeReg64 .rcx rcx').setRip rip')
        else
          EvalResult.pure (s1.setRip nextRip)

  -- Atomic / LOCK-prefixed memory operations
  | .lockAlu op sz addr src    => evalAlu op sz (.mem addr) src insnLen s
  | .lockIncDec op sz addr     => evalUnary op sz (.mem addr) insnLen s
  | .lockCmpxchg sz addr src   => evalCmpxchg sz (.mem addr) src insnLen s
  | .lockCmpxchg16b addr       => evalCmpxchg16b addr insnLen s
  | .lockXadd sz addr src      => evalXadd sz (.mem addr) src insnLen s
  | .xchgMem sz addr reg =>
    match readRmOperand s sz (.mem addr) insnLen, readRmOperand s sz reg insnLen with
    | .error msg, _ | _, .error msg => EvalResult.fault s msg
    | .ok vMem, .ok vReg =>
      match writeRmOperand s sz (.mem addr) vReg insnLen with
      | .error msg => EvalResult.fault s msg
      | .ok s1 =>
        match writeRmOperand s1 sz reg vMem insnLen with
        | .error msg => EvalResult.fault s msg
        | .ok s2     => EvalResult.pure (s2.setRip nextRip)
  | .lockBitTest op sz addr bit => evalBitTest op sz (.mem addr) bit insnLen s

  -- SSE / SSE2 moves, packed integer, and scalar floating-point
  | .sseMove128 kind dst src => evalSseMove128 kind dst src insnLen s
  | .movss dst src           => evalMovScalar false dst src insnLen s
  | .movsd dst src           => evalMovScalar true dst src insnLen s

  | .movdToXmm dst src =>
    match readRmOperand s .D32 src insnLen with
    | .error msg => EvalResult.fault s msg
    | .ok v      => EvalResult.pure ((s.writeXmm dst (v.zeroExtend 128)).setRip nextRip)

  | .movdFromXmm dst src =>
    let v := ((s.readXmm src).extractLsb' 0 32).zeroExtend 64
    match writeRmOperand s .D32 dst v insnLen with
    | .error msg => EvalResult.fault s msg
    | .ok s'     => EvalResult.pure (s'.setRip nextRip)

  | .movqToXmm dst src =>
    match readRmOperand s .Q64 src insnLen with
    | .error msg => EvalResult.fault s msg
    | .ok v      => EvalResult.pure ((s.writeXmm dst (v.zeroExtend 128)).setRip nextRip)

  | .movqFromXmm dst src =>
    let v := (s.readXmm src).extractLsb' 0 64
    match writeRmOperand s .Q64 dst v insnLen with
    | .error msg => EvalResult.fault s msg
    | .ok s'     => EvalResult.pure (s'.setRip nextRip)

  | .movqXmm dst src           => evalMovqXmm dst src insnLen s
  | .sseBitwise op dst src     => evalSseBitwise op dst src insnLen s
  | .ssePackedInt op dst src   => evalSsePackedInt op dst src insnLen s

  | .pmovmskb dst src =>
    let mask := computePmovmskbAux (s.readXmm src) 16 0#64
    EvalResult.pure ((s.writeReg64 dst mask).setRip nextRip)

  | .sseShuffle op dst src imm =>
    match readXmmRm128 s src insnLen true with
    | .error msg => EvalResult.fault s msg
    | .ok v      => EvalResult.pure ((s.writeXmm dst (computeSseShuffle op v imm)).setRip nextRip)

  | .sseShiftImm op dst imm =>
    let res := computeSseShift op (s.readXmm dst) imm.toNat
    EvalResult.pure ((s.writeXmm dst res).setRip nextRip)

  | .sseShiftReg op dst src =>
    match readXmmRm128 s src insnLen true with
    | .error msg => EvalResult.fault s msg
    | .ok v =>
      let cnt := (v.extractLsb' 0 64).toNat
      let res := computeSseShift op (s.readXmm dst) cnt
      EvalResult.pure ((s.writeXmm dst res).setRip nextRip)

  | .pextrw dst src imm =>
    let idx := (imm &&& 7#8).toNat
    let lane := xmmLane (s.readXmm src) 16 idx
    EvalResult.pure ((s.writeReg64 dst (lane.zeroExtend 64)).setRip nextRip)

  | .pinsrw dst src imm        => evalPinsrw dst src imm insnLen s
  | .sseFpBin op w dst src     => evalSseFpBin op w dst src insnLen s
  | .sseFpSqrt w dst src       => evalSseFpSqrt w dst src insnLen s
  | .sseFpCmp ord w lhs rhs    => evalSseFpCmp ord w lhs rhs insnLen s
  | .cvtsi2s w srcSz dst src   => evalCvtSi2S w srcSz dst src insnLen s
  | .cvtts2si w dstSz dst src  => evalCvtS2Si true w dstSz dst src insnLen s
  | .cvts2si w dstSz dst src   => evalCvtS2Si false w dstSz dst src insnLen s

  | .cvtss2sd dst src =>
    if !mxcsrModeSupported s.mxcsr then
      EvalResult.fault s "unmodeled MXCSR mode (FTZ/DAZ/unmasked FP)"
    else
      let rm := FpRoundMode.ofMxcsr s.mxcsr
      match readXmmRm32 s src insnLen with
      | .error msg => EvalResult.fault s msg
      | .ok v =>
        let (res, flags) := cvtss2sd v rm
        let old := s.readXmm dst
        let s' := ((s.writeXmm dst (mergeLow64 old res)).setMxcsr (s.mxcsr ||| flags)).setRip nextRip
        EvalResult.pure s'

  | .cvtsd2ss dst src =>
    if !mxcsrModeSupported s.mxcsr then
      EvalResult.fault s "unmodeled MXCSR mode (FTZ/DAZ/unmasked FP)"
    else
      let rm := FpRoundMode.ofMxcsr s.mxcsr
      match readXmmRm64 s src insnLen with
      | .error msg => EvalResult.fault s msg
      | .ok v =>
        let (res, flags) := cvtsd2ss v rm
        let old := s.readXmm dst
        let s' := ((s.writeXmm dst (mergeLow32 old res)).setMxcsr (s.mxcsr ||| flags)).setRip nextRip
        EvalResult.pure s'

  | .stmxcsr dst =>
    match writeOpSize s.mem .D32 (evalAddr s dst insnLen) ((s.mxcsr &&& 0x0000FFFF#32).zeroExtend 64) with
    | none    => EvalResult.fault s "#PF: unwritable memory (stmxcsr)"
    | some m' => EvalResult.pure ((s.setMem m').setRip nextRip)

  | .ldmxcsr src =>
    match readOpSize s.mem .D32 (evalAddr s src insnLen) with
    | none   => EvalResult.fault s "#PF: unreadable memory (ldmxcsr)"
    | some v =>
      let mx := v.truncate 32
      if (mx &&& BitVec.ofNat 32 0xffff0000) != BitVec.ofNat 32 0 then
        EvalResult.fault s "#GP: reserved bits set in ldmxcsr"
      else if !mxcsrModeSupported mx then
        EvalResult.fault s "unmodeled ldmxcsr mode (FTZ/DAZ/unmasked FP)"
      else
        EvalResult.pure ((s.setMxcsr mx).setRip nextRip)

  -- SSE1–SSE4.2 extended packed integer, packed FP, shuffles, blends, extracts, non-temporal, CRC32, & PCMP*STR*
  | .ssePackedIntExt op dst src   => evalSsePackedIntExt op dst src insnLen s
  | .ssePackedFp op w dst src     => evalSsePackedFp op w dst src insnLen s
  | .ssePackedFpCmp w dst src imm => evalSsePackedFpCmp w dst src imm insnLen s
  | .sseCvt op dst src            => evalSseCvt op dst src insnLen s
  | .sseRound kind dst src imm    => evalSseRound kind dst src imm insnLen s
  | .sseShufFp isPd dst src imm   => evalSseShufFp isPd dst src imm insnLen s
  | .sseFpLane op dst src         => evalSseFpLane op dst src insnLen s
  | .sseMovmskFp isPd dst src     => evalSseMovmskFp isPd dst src insnLen s
  | .sseHalfMem op reg addr       => evalSseHalfMem op reg addr insnLen s
  | .lddqu dst addr               => evalLddqu dst addr insnLen s
  | .palignr dst src imm          => evalPalignr dst src imm insnLen s
  | .sseBlendImm op dst src imm   => evalSseBlendImm op dst src imm insnLen s
  | .sseBlendVar op dst src       => evalSseBlendVar op dst src insnLen s
  | .ptest dst src                => evalPtest dst src insnLen s
  | .ssePmovExt op dst src        => evalSsePmovExt op dst src insnLen s
  | .pinsr w dst src imm          => evalPinsr w dst src imm insnLen s
  | .pextr w dst src imm          => evalPextr w dst src imm insnLen s
  | .pextrw41 dst src imm         => evalPextrw41 dst src imm insnLen s
  | .insertps dst src imm         => evalInsertps dst src imm insnLen s
  | .extractps dst src imm        => evalExtractps dst src imm insnLen s
  | .movnti sz addr src           => evalMovnti sz addr src insnLen s
  | .movnt128 kind addr src       => evalMovnt128 kind addr src insnLen s
  | .movntdqa dst addr            => evalMovntdqa dst addr insnLen s
  | .crc32 dstSz srcSz dst src    => evalCrc32 dstSz srcSz dst src insnLen s
  | .pcmpStr kind dst src imm     => evalPcmpStr kind dst src imm insnLen s

  -- AVX / AVX2 / F16C / FMA3 (128/256-bit VEX)
  | .vzeroupper                                     => evalVzeroupper insnLen s
  | .vzeroall                                       => evalVzeroall insnLen s
  | .vexMoveLoad w kind dst src                     => evalVexMoveLoad w kind dst src insnLen s
  | .vexMoveStore w kind addr src                   => evalVexMoveStore w kind addr src insnLen s
  | .vexMovdToXmm dst src                           => evalVexMovdToXmm dst src insnLen s
  | .vexMovdFromXmm dst src                         => evalVexMovdFromXmm dst src insnLen s
  | .vexMovqToXmm dst src                           => evalVexMovqToXmm dst src insnLen s
  | .vexMovqFromXmm dst src                         => evalVexMovqFromXmm dst src insnLen s
  | .vexMovqXmm dst src                             => evalVexMovqXmm dst src insnLen s
  | .vexMovqStore addr src                          => evalVexMovqStore addr src insnLen s
  | .vexMovScalarLoad isSd dst addr                 => evalVexMovScalarLoad isSd dst addr insnLen s
  | .vexMovScalarStore isSd addr src                => evalVexMovScalarStore isSd addr src insnLen s
  | .vexMovScalarReg isSd dst src1 src2             => evalVexMovScalarReg isSd dst src1 src2 insnLen s
  | .vexHalfMemLoad op dst src1 addr                => evalVexHalfMemLoad op dst src1 addr insnLen s
  | .vexHalfMemStore op addr src                    => evalVexHalfMemStore op addr src insnLen s
  | .vexBitwise w op isInt dst src1 src2            => evalVexBitwise w op isInt dst src1 src2 insnLen s
  | .vexTest w kind dst src                         => evalVexTest w kind dst src insnLen s
  | .vexMovmsk w kind dst src                       => evalVexMovmsk w kind dst src insnLen s
  | .vexPackedInt w op dst src1 src2                => evalVexPackedInt w op dst src1 src2 insnLen s
  | .vexPackedIntExt w op dst src1 src2             => evalVexPackedIntExt w op dst src1 src2 insnLen s
  | .vexShuffle w op dst src imm                    => evalVexShuffle w op dst src imm insnLen s
  | .vexShiftImm w op dst src imm                   => evalVexShiftImm w op dst src imm insnLen s
  | .vexShiftReg w op dst src1 src2                 => evalVexShiftReg w op dst src1 src2 insnLen s
  | .vexVarShift w op dst src1 src2                 => evalVexVarShift w op dst src1 src2 insnLen s
  | .vexPalignr w dst src1 src2 imm                 => evalVexPalignr w dst src1 src2 imm insnLen s
  | .vexBlendImm w op dst src1 src2 imm             => evalVexBlendImm w op dst src1 src2 imm insnLen s
  | .vexBlendVar w op dst src1 src2 mask            => evalVexBlendVar w op dst src1 src2 mask insnLen s
  | .vexPmovExt w op dst src                        => evalVexPmovExt w op dst src insnLen s
  | .vexPinsr w dst src1 src2 imm                   => evalVexPinsr w dst src1 src2 imm insnLen s
  | .vexPextr w dst src imm                         => evalVexPextr w dst src imm insnLen s
  | .vexInsertps dst src1 src2 imm                  => evalVexInsertps dst src1 src2 imm insnLen s
  | .vexExtractps dst src imm                       => evalVexExtractps dst src imm insnLen s
  | .vexBroadcast w op dst src                      => evalVexBroadcast w op dst src insnLen s
  | .vexInsert128 isInt dst src1 src2 imm           => evalVexInsert128 isInt dst src1 src2 imm insnLen s
  | .vexExtract128 isInt dst src imm                => evalVexExtract128 isInt dst src imm insnLen s
  | .vexPerm2x128 isInt dst src1 src2 imm           => evalVexPerm2x128 isInt dst src1 src2 imm insnLen s
  | .vexPerm w op dst src1 src2 imm                 => evalVexPerm w op dst src1 src2 imm insnLen s
  | .vexShufFp w isPd dst src1 src2 imm             => evalVexShufFp w isPd dst src1 src2 imm insnLen s
  | .vexFpLane w op dst src1 src2                   => evalVexFpLane w op dst src1 src2 insnLen s
  | .vexMaskmovLoad w kind dst mask addr            => evalVexMaskmovLoad w kind dst mask addr insnLen s
  | .vexMaskmovStore w kind addr mask src           => evalVexMaskmovStore w kind addr mask src insnLen s
  | .vexScalarFp op isSd dst src1 src2              => evalVexScalarFp op isSd dst src1 src2 insnLen s
  | .vexScalarFpCmp isSd dst src1 src2 imm          => evalVexScalarFpCmp isSd dst src1 src2 imm insnLen s
  | .vexUcomi isSd isComi dst src                   => evalVexUcomi isSd isComi dst src insnLen s
  | .vexScalarCvt op dst src1 src2                  => evalVexScalarCvt op dst src1 src2 insnLen s
  | .vexCvtFpToGp isSd trunc dstSz dst src          => evalVexCvtFpToGp isSd trunc dstSz dst src insnLen s
  | .vexCvtGpToFp isSd srcSz dst src1 src2          => evalVexCvtGpToFp isSd srcSz dst src1 src2 insnLen s
  | .vexPackedFp w op fpW dst src1 src2             => evalVexPackedFp w op fpW dst src1 src2 insnLen s
  | .vexPackedFpCmp w fpW dst src1 src2 imm         => evalVexPackedFpCmp w fpW dst src1 src2 imm insnLen s
  | .vexCvt w op dst src                            => evalVexCvt w op dst src insnLen s
  | .vexRound w kind dst src1 src2 imm              => evalVexRound w kind dst src1 src2 imm insnLen s
  | .vcvtph2ps w dst src                            => evalVcvtph2ps w dst src insnLen s
  | .vcvtps2ph w dst src imm                        => evalVcvtps2ph w dst src imm insnLen s
  | .vexFma kind order shape dst src1 src2          => evalVexFma kind order shape dst src1 src2 insnLen s

  -- AES-NI / VAES, PCLMULQDQ / VPCLMULQDQ, SHA-NI, GFNI, Entropy, Timestamps, & Cache Flush
  | .aesRound op dst src                            => evalAesRound op dst src insnLen s
  | .aesImc dst src                                 => evalAesImc dst src insnLen s
  | .aesKeygenAssist dst src imm                    => evalAesKeygenAssist dst src imm insnLen s
  | .vaesRound w op dst src1 src2                   => evalVaesRound w op dst src1 src2 insnLen s
  | .vaesImc dst src                                => evalVaesImc dst src insnLen s
  | .vaesKeygenAssist dst src imm                   => evalVaesKeygenAssist dst src imm insnLen s
  | .pclmulqdq dst src imm                          => evalPclmulqdq dst src imm insnLen s
  | .vpclmulqdq w dst src1 src2 imm                 => evalVpclmulqdq w dst src1 src2 imm insnLen s
  | .shaOp op dst src                               => evalShaOp op dst src insnLen s
  | .sha1Rnds4 dst src imm                          => evalSha1Rnds4 dst src imm insnLen s
  | .gf2p8Affine op dst src imm                     => evalGf2p8Affine op dst src imm insnLen s
  | .gf2p8Mul dst src                               => evalGf2p8Mul dst src insnLen s
  | .vgf2p8Affine w op dst src1 src2 imm            => evalVgf2p8Affine w op dst src1 src2 imm insnLen s
  | .vgf2p8Mul w dst src1 src2                      => evalVgf2p8Mul w dst src1 src2 insnLen s
  | .rdrand sz dst                                  => evalRdrand sz dst insnLen s
  | .rdseed sz dst                                  => evalRdseed sz dst insnLen s
  | .rdtsc                                          => evalRdtsc insnLen s
  | .rdtscp                                         => evalRdtscp insnLen s
  | .cacheFlush kind addr                           => evalCacheFlush kind addr insnLen s

  -- AVX-512 VEX opmask & EVEX 128/256/512-bit integer/permute/crypto
  | .opmaskMov sz dst src                           => evalOpmaskMov sz dst src insnLen s
  | .opmaskBin op sz dst src1 src2                  => evalOpmaskBin op sz dst src1 src2 insnLen s
  | .opmaskNot sz dst src                           => evalOpmaskNot sz dst src insnLen s
  | .opmaskShift op sz dst src imm                  => evalOpmaskShift op sz dst src imm insnLen s
  | .opmaskTest op sz src1 src2                     => evalOpmaskTest op sz src1 src2 insnLen s
  | .evexMove kind w dst src mask                   => evalEvexMove kind w dst src mask insnLen s
  | .evexMovGpr toVec isQ zreg rm                   => evalEvexMovGpr toVec isQ zreg rm insnLen s
  | .evexMovq dst src                               => evalEvexMovq dst src insnLen s
  | .evexUnary op w dst src imm mask                => evalEvexUnary op w dst src imm mask insnLen s
  | .evexBin op w dst src1 src2 mask                => evalEvexBin op w dst src1 src2 mask insnLen s
  | .evexBinImm op w dst src1 src2 imm mask         => evalEvexBinImm op w dst src1 src2 imm mask insnLen s
  | .evexTernary op w dst src1 src2 imm mask        => evalEvexTernary op w dst src1 src2 imm mask insnLen s
  | .evexCmpMask kind w dst src1 src2 mask          => evalEvexCmpMask kind w dst src1 src2 mask insnLen s
  | .evexVecMaskCvt toMask sz w kreg zreg           => evalEvexVecMaskCvt toMask sz w kreg zreg insnLen s
  | .evexBroadcast op w dst src mask                => evalEvexBroadcast op w dst src mask insnLen s
  | .evexBroadcastGpr sz w dst src mask             => evalEvexBroadcastGpr sz w dst src mask insnLen s
  | .evexLaneXfer isExt op w dst src1 src2 imm mask => evalEvexLaneXfer isExt op w dst src1 src2 imm mask insnLen s
  | .evexCompressExpand isC sz w dst src mask       => evalEvexCompressExpand isC sz w dst src mask insnLen s

end X86
