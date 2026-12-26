/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import X86.Trusted.ISA.Decode
public import X86.Testing.Harness.Encode

/-!
# Kernel-Checked x86-64 Encoder-Decoder Round-Trip Proofs (`X86.Testing.Proofs.EncoderDecoder`)

- **Layer / Role**: Untrusted `X86/Testing/Proofs/` verification suite (`Role::Test`).
- **Purpose & Key Exports**: Proves kernel-checked encoder-decoder round-trip soundness
  (`RoundTrips i`: `∃ bs, encode i = some bs ∧ decode bs = some (i, bs.length) ∧ 1 ≤ bs.length ∧ bs.length ≤ 15`)
  universally across canonical register, condition-code, ALU, unary, shift, multiply/divide,
  string, and SSE/SSE2 instruction families, plus a comprehensive addressing-mode and opcode
  corpus. Uses only standard kernel-checked Lean proofs (`decide +kernel` and structural lemmas;
  zero `sorry`, zero `axiom`, zero `native_decide`, zero `bv_decide`).
-/

namespace X86.Testing.Proofs

open X86

/-! ## Round-Trip Specification & Soundness Bridge -/

/-- An instruction `i` round-trips cleanly through `encode` and `decode` within the architectural
    x86-64 `1..15` byte length bound. -/
@[expose] public def RoundTrips (i : Instr) : Prop :=
  ∃ bs, encode i = some bs ∧ decode bs = some (i, bs.length) ∧ 1 ≤ bs.length ∧ bs.length ≤ 15

/-- Decidable boolean check that `encode i` succeeds, obeys `1 ≤ len ≤ 15`, and `decode` recovers
    `(i, bs.length)` exactly. -/
@[expose] public def roundTripsCheck (i : Instr) : Bool :=
  match encode i with
  | some bs =>
    decide (decode bs = some (i, bs.length)) && decide (1 ≤ bs.length) && decide (bs.length ≤ 15)
  | none => false

/-- Soundness bridge from `roundTripsCheck` to `RoundTrips`. -/
public theorem roundTrips_of_check {i : Instr} (h : roundTripsCheck i = true) : RoundTrips i := by
  unfold roundTripsCheck at h
  cases hEnc : encode i with
  | none =>
    rw [hEnc] at h
    exact Bool.noConfusion h
  | some bs =>
    rw [hEnc] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨bs, hEnc, h.1.1, h.1.2, h.2⟩

/-! ## Exhaustive Finite Enumerations -/

private def allReg64 : List Reg64 :=
  [.rax, .rcx, .rdx, .rbx, .rsp, .rbp, .rsi, .rdi,
   .r8,  .r9,  .r10, .r11, .r12, .r13, .r14, .r15]

private def allReg8 : List Reg8 :=
  [.al, .cl, .dl, .bl, .ah, .ch, .dh, .bh,
   .spl, .bpl, .sil, .dil,
   .r8b, .r9b, .r10b, .r11b, .r12b, .r13b, .r14b, .r15b]

private def allXmmReg : List XmmReg :=
  [.xmm0, .xmm1, .xmm2, .xmm3, .xmm4, .xmm5, .xmm6, .xmm7,
   .xmm8, .xmm9, .xmm10, .xmm11, .xmm12, .xmm13, .xmm14, .xmm15]

private def allOpSize : List OpSize := [.B8, .W16, .D32, .Q64]

private def allCondCode : List CondCode :=
  [.o, .no, .b, .ae, .e, .ne, .be, .a, .s, .ns, .p, .np, .l, .ge, .le, .g]

private def allAluOp : List AluOp := [.add, .or, .adc, .sbb, .and, .sub, .xor, .cmp]

private def allShiftOp : List ShiftOp := [.rol, .ror, .rcl, .rcr, .shl, .shr, .sar]

private def allUnaryOp : List UnaryOp := [.not, .neg, .inc, .dec]

private def allMulDivOp : List MulDivOp := [.mul, .imul1, .div, .idiv]

private def allSignExtOp : List SignExtOp := [.cbw, .cwde, .cdqe, .cwd, .cdq, .cqo]

private def allRepPrefix : List RepPrefix := [.none, .rep, .repne]

private def allFenceKind : List FenceKind := [.lfence, .sfence, .mfence]

private def allBitTestOp : List BitTestOp := [.bt, .bts, .btr, .btc]

private def allSseMoveKind : List SseMoveKind := [.movups, .movaps, .movdqu, .movdqa]

private def allSseBitOp : List SseBitOp :=
  [.xorps, .xorpd, .pxor, .orps, .orpd, .por, .andps, .andpd, .pand, .andnps, .andnpd, .pandn]

private def allSseFpBinOp : List SseFpBinOp := [.add, .sub, .mul, .div, .min, .max]

private def allSseScalarWidth : List SseScalarWidth := [.f32, .f64]

private theorem mem_allReg64 (r : Reg64) : r ∈ allReg64 := by cases r <;> simp [allReg64]
private theorem mem_allReg8 (r : Reg8) : r ∈ allReg8 := by cases r <;> simp [allReg8]
private theorem mem_allXmmReg (r : XmmReg) : r ∈ allXmmReg := by cases r <;> simp [allXmmReg]
private theorem mem_allOpSize (sz : OpSize) : sz ∈ allOpSize := by cases sz <;> simp [allOpSize]
private theorem mem_allCondCode (cc : CondCode) : cc ∈ allCondCode := by cases cc <;> simp [allCondCode]
private theorem mem_allAluOp (op : AluOp) : op ∈ allAluOp := by cases op <;> simp [allAluOp]
private theorem mem_allShiftOp (op : ShiftOp) : op ∈ allShiftOp := by cases op <;> simp [allShiftOp]
private theorem mem_allUnaryOp (op : UnaryOp) : op ∈ allUnaryOp := by cases op <;> simp [allUnaryOp]
private theorem mem_allMulDivOp (op : MulDivOp) : op ∈ allMulDivOp := by cases op <;> simp [allMulDivOp]
private theorem mem_allSignExtOp (op : SignExtOp) : op ∈ allSignExtOp := by cases op <;> simp [allSignExtOp]
private theorem mem_allRepPrefix (p : RepPrefix) : p ∈ allRepPrefix := by cases p <;> simp [allRepPrefix]
private theorem mem_allFenceKind (k : FenceKind) : k ∈ allFenceKind := by cases k <;> simp [allFenceKind]
private theorem mem_allBitTestOp (op : BitTestOp) : op ∈ allBitTestOp := by cases op <;> simp [allBitTestOp]
private theorem mem_allSseMoveKind (k : SseMoveKind) : k ∈ allSseMoveKind := by cases k <;> simp [allSseMoveKind]
private theorem mem_allSseBitOp (op : SseBitOp) : op ∈ allSseBitOp := by cases op <;> simp [allSseBitOp]
private theorem mem_allSseFpBinOp (op : SseFpBinOp) : op ∈ allSseFpBinOp := by cases op <;> simp [allSseFpBinOp]
private theorem mem_allSseScalarWidth (w : SseScalarWidth) : w ∈ allSseScalarWidth := by
  cases w <;> simp [allSseScalarWidth]

/-! ## Universal Family Round-Trip Theorems -/

public theorem roundtrip_system_nullary :
    RoundTrips .syscall ∧ RoundTrips .hlt ∧ RoundTrips .ud2 ∧ RoundTrips .int3 ∧
    RoundTrips .nop ∧ RoundTrips .pause ∧ RoundTrips .cld ∧ RoundTrips .std ∧
    RoundTrips (.ret 0#16) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact roundTrips_of_check (by decide +kernel)

private theorem check_fence :
    (allFenceKind.all fun k => roundTripsCheck (.fence k)) = true := by decide +kernel

public theorem roundtrip_fence (k : FenceKind) : RoundTrips (.fence k) :=
  roundTrips_of_check (List.all_eq_true.mp check_fence k (mem_allFenceKind k))

private theorem check_signExt :
    (allSignExtOp.all fun op => roundTripsCheck (.signExt op)) = true := by decide +kernel

public theorem roundtrip_signExt (op : SignExtOp) : RoundTrips (.signExt op) :=
  roundTrips_of_check (List.all_eq_true.mp check_signExt op (mem_allSignExtOp op))

private theorem check_bswap :
    (allReg64.all fun r =>
      roundTripsCheck (.bswap .D32 r) && roundTripsCheck (.bswap .Q64 r)) = true := by
  decide +kernel

public theorem roundtrip_bswap (r : Reg64) :
    RoundTrips (.bswap .D32 r) ∧ RoundTrips (.bswap .Q64 r) := by
  have h := List.all_eq_true.mp check_bswap r (mem_allReg64 r)
  simp only [Bool.and_eq_true] at h
  exact ⟨roundTrips_of_check h.1, roundTrips_of_check h.2⟩

private theorem check_push_pop_reg :
    (allReg64.all fun r =>
      roundTripsCheck (.push .Q64 (.reg r)) &&
      roundTripsCheck (.push .W16 (.reg r)) &&
      roundTripsCheck (.pop .Q64 (.reg r)) &&
      roundTripsCheck (.pop .W16 (.reg r))) = true := by
  decide +kernel

public theorem roundtrip_push_pop_reg (r : Reg64) :
    RoundTrips (.push .Q64 (.reg r)) ∧ RoundTrips (.push .W16 (.reg r)) ∧
    RoundTrips (.pop .Q64 (.reg r)) ∧ RoundTrips (.pop .W16 (.reg r)) := by
  have h := List.all_eq_true.mp check_push_pop_reg r (mem_allReg64 r)
  simp only [Bool.and_eq_true] at h
  exact ⟨roundTrips_of_check h.1.1.1, roundTrips_of_check h.1.1.2,
         roundTrips_of_check h.1.2, roundTrips_of_check h.2⟩

private theorem check_mov_q64_rr :
    (allReg64.all fun dst => allReg64.all fun src =>
      roundTripsCheck (.mov .Q64 (.reg dst) (.reg src))) = true := by
  decide +kernel

public theorem roundtrip_mov_q64_rr (dst src : Reg64) :
    RoundTrips (.mov .Q64 (.reg dst) (.reg src)) := by
  have h1 := List.all_eq_true.mp check_mov_q64_rr dst (mem_allReg64 dst)
  exact roundTrips_of_check (List.all_eq_true.mp h1 src (mem_allReg64 src))

private theorem check_mov_d32_rr :
    (allReg64.all fun dst => allReg64.all fun src =>
      roundTripsCheck (.mov .D32 (.reg dst) (.reg src))) = true := by
  decide +kernel

public theorem roundtrip_mov_d32_rr (dst src : Reg64) :
    RoundTrips (.mov .D32 (.reg dst) (.reg src)) := by
  have h1 := List.all_eq_true.mp check_mov_d32_rr dst (mem_allReg64 dst)
  exact roundTrips_of_check (List.all_eq_true.mp h1 src (mem_allReg64 src))

private theorem check_movabs :
    (allReg64.all fun r => roundTripsCheck (.movabs r 0x0123456789abcdef#64)) = true := by
  decide +kernel

public theorem roundtrip_movabs (r : Reg64) :
    RoundTrips (.movabs r 0x0123456789abcdef#64) :=
  roundTrips_of_check (List.all_eq_true.mp check_movabs r (mem_allReg64 r))

private theorem check_alu_q64_all_ops :
    (allAluOp.all fun op => allReg64.all fun dst =>
      roundTripsCheck (.alu op .Q64 (.reg dst) (.reg .rcx)) &&
      roundTripsCheck (.alu op .Q64 (.reg dst) (.reg .r13))) = true := by
  decide +kernel

public theorem roundtrip_alu_q64 (op : AluOp) (dst : Reg64) :
    RoundTrips (.alu op .Q64 (.reg dst) (.reg .rcx)) ∧
    RoundTrips (.alu op .Q64 (.reg dst) (.reg .r13)) := by
  have h1 := List.all_eq_true.mp check_alu_q64_all_ops op (mem_allAluOp op)
  have h2 := List.all_eq_true.mp h1 dst (mem_allReg64 dst)
  simp only [Bool.and_eq_true] at h2
  exact ⟨roundTrips_of_check h2.1, roundTrips_of_check h2.2⟩

private theorem check_unary_q64 :
    (allUnaryOp.all fun op => allReg64.all fun dst =>
      roundTripsCheck (.unary op .Q64 (.reg dst)) &&
      roundTripsCheck (.unary op .D32 (.reg dst))) = true := by
  decide +kernel

public theorem roundtrip_unary_reg (op : UnaryOp) (dst : Reg64) :
    RoundTrips (.unary op .Q64 (.reg dst)) ∧ RoundTrips (.unary op .D32 (.reg dst)) := by
  have h1 := List.all_eq_true.mp check_unary_q64 op (mem_allUnaryOp op)
  have h2 := List.all_eq_true.mp h1 dst (mem_allReg64 dst)
  simp only [Bool.and_eq_true] at h2
  exact ⟨roundTrips_of_check h2.1, roundTrips_of_check h2.2⟩

private theorem check_mulDiv_q64 :
    (allMulDivOp.all fun op => allReg64.all fun src =>
      roundTripsCheck (.mulDiv op .Q64 (.reg src)) &&
      roundTripsCheck (.mulDiv op .D32 (.reg src))) = true := by
  decide +kernel

public theorem roundtrip_mulDiv_reg (op : MulDivOp) (src : Reg64) :
    RoundTrips (.mulDiv op .Q64 (.reg src)) ∧ RoundTrips (.mulDiv op .D32 (.reg src)) := by
  have h1 := List.all_eq_true.mp check_mulDiv_q64 op (mem_allMulDivOp op)
  have h2 := List.all_eq_true.mp h1 src (mem_allReg64 src)
  simp only [Bool.and_eq_true] at h2
  exact ⟨roundTrips_of_check h2.1, roundTrips_of_check h2.2⟩

private theorem check_shift_q64 :
    (allShiftOp.all fun op => allReg64.all fun dst =>
      roundTripsCheck (.shift op .Q64 (.reg dst) .one) &&
      roundTripsCheck (.shift op .Q64 (.reg dst) .cl) &&
      roundTripsCheck (.shift op .Q64 (.reg dst) (.imm 5#8))) = true := by
  decide +kernel

public theorem roundtrip_shift_q64 (op : ShiftOp) (dst : Reg64) :
    RoundTrips (.shift op .Q64 (.reg dst) .one) ∧
    RoundTrips (.shift op .Q64 (.reg dst) .cl) ∧
    RoundTrips (.shift op .Q64 (.reg dst) (.imm 5#8)) := by
  have h1 := List.all_eq_true.mp check_shift_q64 op (mem_allShiftOp op)
  have h2 := List.all_eq_true.mp h1 dst (mem_allReg64 dst)
  simp only [Bool.and_eq_true] at h2
  exact ⟨roundTrips_of_check h2.1.1, roundTrips_of_check h2.1.2, roundTrips_of_check h2.2⟩

private theorem check_setcc_all :
    (allCondCode.all fun cc => allReg8.all fun dst =>
      roundTripsCheck (.setcc cc (.reg8 dst))) = true := by
  decide +kernel

public theorem roundtrip_setcc_reg8 (cc : CondCode) (dst : Reg8) :
    RoundTrips (.setcc cc (.reg8 dst)) := by
  have h1 := List.all_eq_true.mp check_setcc_all cc (mem_allCondCode cc)
  exact roundTrips_of_check (List.all_eq_true.mp h1 dst (mem_allReg8 dst))

private theorem check_jcc_all :
    (allCondCode.all fun cc =>
      roundTripsCheck (.jccRel cc 0x10#64) &&
      roundTripsCheck (.jccRel cc 0x1000#64)) = true := by
  decide +kernel

public theorem roundtrip_jcc_all (cc : CondCode) :
    RoundTrips (.jccRel cc 0x10#64) ∧ RoundTrips (.jccRel cc 0x1000#64) := by
  have h := List.all_eq_true.mp check_jcc_all cc (mem_allCondCode cc)
  simp only [Bool.and_eq_true] at h
  exact ⟨roundTrips_of_check h.1, roundTrips_of_check h.2⟩

private theorem check_cmovcc_all :
    (allCondCode.all fun cc => allReg64.all fun dst =>
      roundTripsCheck (.cmovcc cc .Q64 dst (.reg .r10))) = true := by
  decide +kernel

public theorem roundtrip_cmovcc (cc : CondCode) (dst : Reg64) :
    RoundTrips (.cmovcc cc .Q64 dst (.reg .r10)) := by
  have h1 := List.all_eq_true.mp check_cmovcc_all cc (mem_allCondCode cc)
  exact roundTrips_of_check (List.all_eq_true.mp h1 dst (mem_allReg64 dst))

private theorem check_bitTest_all :
    (allBitTestOp.all fun op => allReg64.all fun dst =>
      roundTripsCheck (.bitTest op .Q64 (.reg dst) (.reg .rcx)) &&
      roundTripsCheck (.bitTest op .Q64 (.reg dst) (.imm 7#64))) = true := by
  decide +kernel

public theorem roundtrip_bitTest (op : BitTestOp) (dst : Reg64) :
    RoundTrips (.bitTest op .Q64 (.reg dst) (.reg .rcx)) ∧
    RoundTrips (.bitTest op .Q64 (.reg dst) (.imm 7#64)) := by
  have h1 := List.all_eq_true.mp check_bitTest_all op (mem_allBitTestOp op)
  have h2 := List.all_eq_true.mp h1 dst (mem_allReg64 dst)
  simp only [Bool.and_eq_true] at h2
  exact ⟨roundTrips_of_check h2.1, roundTrips_of_check h2.2⟩

private theorem check_string_ops :
    (allOpSize.all fun sz => allRepPrefix.all fun pfx =>
      roundTripsCheck (.movs sz pfx) &&
      roundTripsCheck (.stos sz pfx) &&
      roundTripsCheck (.scas sz pfx) &&
      roundTripsCheck (.cmps sz pfx)) = true := by
  decide +kernel

public theorem roundtrip_string_ops (sz : OpSize) (pfx : RepPrefix) :
    RoundTrips (.movs sz pfx) ∧ RoundTrips (.stos sz pfx) ∧
    RoundTrips (.scas sz pfx) ∧ RoundTrips (.cmps sz pfx) := by
  have h1 := List.all_eq_true.mp check_string_ops sz (mem_allOpSize sz)
  have h2 := List.all_eq_true.mp h1 pfx (mem_allRepPrefix pfx)
  simp only [Bool.and_eq_true] at h2
  exact ⟨roundTrips_of_check h2.1.1.1, roundTrips_of_check h2.1.1.2,
         roundTrips_of_check h2.1.2, roundTrips_of_check h2.2⟩

private theorem check_sse_move128_rr :
    (allSseMoveKind.all fun k => allXmmReg.all fun dst =>
      roundTripsCheck (.sseMove128 k (.xmm dst) (.xmm .xmm3)) &&
      roundTripsCheck (.sseMove128 k (.xmm dst) (.xmm .xmm12))) = true := by
  decide +kernel

public theorem roundtrip_sse_move128_rr (k : SseMoveKind) (dst : XmmReg) :
    RoundTrips (.sseMove128 k (.xmm dst) (.xmm .xmm3)) ∧
    RoundTrips (.sseMove128 k (.xmm dst) (.xmm .xmm12)) := by
  have h1 := List.all_eq_true.mp check_sse_move128_rr k (mem_allSseMoveKind k)
  have h2 := List.all_eq_true.mp h1 dst (mem_allXmmReg dst)
  simp only [Bool.and_eq_true] at h2
  exact ⟨roundTrips_of_check h2.1, roundTrips_of_check h2.2⟩

private theorem check_sse_bitwise_rr :
    (allSseBitOp.all fun op => allXmmReg.all fun dst =>
      roundTripsCheck (.sseBitwise op dst (.xmm .xmm15))) = true := by
  decide +kernel

public theorem roundtrip_sse_bitwise_rr (op : SseBitOp) (dst : XmmReg) :
    RoundTrips (.sseBitwise op dst (.xmm .xmm15)) := by
  have h1 := List.all_eq_true.mp check_sse_bitwise_rr op (mem_allSseBitOp op)
  exact roundTrips_of_check (List.all_eq_true.mp h1 dst (mem_allXmmReg dst))

private theorem check_sse_fp_bin_rr :
    (allSseFpBinOp.all fun op => allSseScalarWidth.all fun w => allXmmReg.all fun dst =>
      roundTripsCheck (.sseFpBin op w dst (.xmm .xmm9))) = true := by
  decide +kernel

public theorem roundtrip_sse_fp_bin_rr (op : SseFpBinOp) (w : SseScalarWidth) (dst : XmmReg) :
    RoundTrips (.sseFpBin op w dst (.xmm .xmm9)) := by
  have h1 := List.all_eq_true.mp check_sse_fp_bin_rr op (mem_allSseFpBinOp op)
  have h2 := List.all_eq_true.mp h1 w (mem_allSseScalarWidth w)
  exact roundTrips_of_check (List.all_eq_true.mp h2 dst (mem_allXmmReg dst))

/-! ## Comprehensive Addressing-Mode, Lock, Immediate, & SSE2 Corpus -/

/-- Representative addressing modes covering base-only, `rsp`/`r12` SIB, `rbp`/`r13` disp,
    scaled index, disp-only, RIP-relative, `fs:`/`gs:`, and `0x67` 32-bit address size. -/
@[expose] public def corpusAddrs : List MemAddr := [
  { base := some .rax },
  { base := some .rsp },
  { base := some .rbp },
  { base := some .r12 },
  { base := some .r13 },
  { base := some .rbx, disp := 0x18#64 },
  { base := some .rsp, disp := 0xffffffffffffffe0#64 },
  { base := some .rdi, disp := 0x123456#64 },
  { base := some .rax, index := some (.rcx, .s4), disp := 0#64 },
  { base := some .r12, index := some (.r13, .s8), disp := 0x20#64 },
  { index := some (.r8, .s2), disp := 0x4000#64 },
  { disp := 0x600000#64 },
  { ripRel := true, disp := 0x1020#64 },
  { seg := .fs, disp := 0x28#64 },
  { seg := .gs, base := some .rax, disp := 0x10#64 },
  { base := some .rbx, disp := 0x40#64, addr32 := true }
]

private theorem check_lea_and_mov_addrs :
    (corpusAddrs.all fun a =>
      roundTripsCheck (.lea .Q64 .r11 a) &&
      roundTripsCheck (.mov .Q64 (.reg .rax) (.mem a)) &&
      roundTripsCheck (.mov .Q64 (.mem a) (.reg .r9)) &&
      roundTripsCheck (.mov .B8 (.reg8 .sil) (.mem a)) &&
      roundTripsCheck (.mov .D32 (.mem a) (.imm 0x1234#64))) = true := by
  decide +kernel

/-- Every canonical memory addressing mode (base-only, `rsp`/`r12` SIB, `rbp`/`r13` disp,
    scaled index, disp-only, RIP-relative, `fs:`/`gs:`, `addr32`) round-trips cleanly. -/
public theorem roundtrip_mem_addr_corpus :
    ∀ a ∈ corpusAddrs,
      RoundTrips (.lea .Q64 .r11 a) ∧
      RoundTrips (.mov .Q64 (.reg .rax) (.mem a)) ∧
      RoundTrips (.mov .Q64 (.mem a) (.reg .r9)) ∧
      RoundTrips (.mov .B8 (.reg8 .sil) (.mem a)) ∧
      RoundTrips (.mov .D32 (.mem a) (.imm 0x1234#64)) := by
  intro a ha
  have h := List.all_eq_true.mp check_lea_and_mov_addrs a ha
  simp only [Bool.and_eq_true] at h
  exact ⟨roundTrips_of_check h.1.1.1.1, roundTrips_of_check h.1.1.1.2,
         roundTrips_of_check h.1.1.2, roundTrips_of_check h.1.2, roundTrips_of_check h.2⟩

/-- Representative corpus covering remaining GP, control-flow, `LOCK`, and SSE2 instruction forms. -/
@[expose] public def canonicalCorpus : List Instr :=
  let m0 : MemAddr := { base := some .rdi, disp := 0x10#64 }
  let mFs : MemAddr := { seg := .fs, disp := 0x28#64 }
  [
    -- MOVZX / MOVSX / MOVSXD / XCHG / MOV imm
    .movzx .Q64 .B8 .rax (.reg8 .bl),
    .movzx .D32 .B8 .r8 (.reg8 .r15b),
    .movzx .Q64 .W16 .rcx (.mem m0),
    .movsx .D32 .B8 .rdx (.reg8 .ah),
    .movsx .Q64 .B8 .rdx (.reg8 .sil),
    .movsx .Q64 .W16 .r9 (.reg .r10),
    .movsxd .Q64 .rax (.reg .rcx),
    .movsxd .Q64 .r12 (.mem m0),
    .xchg .B8 (.reg8 .al) (.reg8 .bh),
    .xchg .Q64 (.reg .rax) (.reg .r8),
    .xchg .D32 (.reg .rdi) (.reg .rsi),
    .mov .D32 (.reg .rax) (.imm 0xdeadbeef#64),
    .mov .W16 (.reg .rbx) (.imm 0x1234#64),
    .mov .B8 (.reg8 .dh) (.imm 0x7f#64),
    -- ALU immediates, TEST, IMUL, SHLD/SHRD, bit scans, CMPXCHG, XADD
    .alu .add .Q64 (.reg .rsp) (.imm 0xffffffffffffffe0#64),
    .alu .sub .Q64 (.mem m0) (.imm 0x12345#64),
    .alu .and .B8 (.reg8 .dil) (.imm 0x0f#64),
    .test .B8 (.reg8 .al) (.reg8 .cl),
    .test .Q64 (.reg .rax) (.reg .r15),
    .test .D32 (.mem m0) (.imm 0x00ff00ff#64),
    .imul2 .Q64 .rax (.reg .r11),
    .imul3 .Q64 .rcx (.reg .rdx) 7#64,
    .imul3 .D32 .r8 (.mem m0) 0x12345#64,
    .shld .Q64 (.reg .rax) .rdx .cl,
    .shld .Q64 (.reg .r8) .r9 (.imm 4#8),
    .shrd .D32 (.mem m0) .rbx (.imm 3#8),
    .bsf .Q64 .rax (.reg .r14),
    .bsr .D32 .rcx (.mem m0),
    .tzcnt .Q64 .rdx (.reg .rsi),
    .lzcnt .Q64 .r10 (.reg .r11),
    .popcnt .Q64 .r12 (.reg .r13),
    -- Wave 1: BMI1, BMI2, ADX, MOVBE, flag stack/AH, CMPXCHG16B, CPUID/XGETBV, PREFETCH*, LODS
    .andn .Q64 .rax .rbx (.reg .rcx),
    .andn .D32 .r8 .r9 (.mem m0),
    .bextr .Q64 .rax (.reg .rbx) .rcx,
    .bextr .D32 .r10 (.mem m0) .r11,
    .blsi .Q64 .rax (.reg .rbx),
    .blsi .D32 .r12 (.mem m0),
    .blsmsk .Q64 .rcx (.reg .rdx),
    .blsmsk .D32 .r13 (.mem m0),
    .blsr .Q64 .rsi (.reg .rdi),
    .blsr .D32 .r14 (.mem m0),
    .bzhi .Q64 .rax (.reg .rbx) .rcx,
    .bzhi .D32 .r8 (.mem m0) .r9,
    .mulx .Q64 .r8 .r9 (.reg .r10),
    .mulx .Q64 .rax .rax (.mem m0),
    .mulx .D32 .rcx .r15 (.reg .rsi),
    .pdep .Q64 .rax .rbx (.reg .rcx),
    .pdep .D32 .r9 .r10 (.mem m0),
    .pext .Q64 .rdx .rsi (.reg .rdi),
    .pext .D32 .r11 .r12 (.mem m0),
    .rorx .Q64 .r11 (.reg .r12) 17#8,
    .rorx .D32 .rax (.mem m0) 5#8,
    .shlx .Q64 .rax (.reg .rbx) .rcx,
    .shlx .D32 .r9 (.mem m0) .r14,
    .shrx .Q64 .r10 (.reg .r11) .r12,
    .shrx .D32 .rdx (.mem m0) .rdi,
    .sarx .Q64 .r13 (.reg .r14) .r15,
    .sarx .D32 .rsi (.mem m0) .rax,
    .adcx .Q64 .rax (.reg .rbx),
    .adcx .D32 .r8 (.mem m0),
    .adox .Q64 .r12 (.reg .r15),
    .adox .D32 .rcx (.mem m0),
    .movbeLoad .W16 .rax m0,
    .movbeLoad .D32 .r8 m0,
    .movbeLoad .Q64 .r15 mFs,
    .movbeStore .W16 m0 .rbx,
    .movbeStore .D32 m0 .r9,
    .movbeStore .Q64 mFs .r14,
    .pushf .Q64,
    .pushf .W16,
    .popf .Q64,
    .popf .W16,
    .lahf,
    .sahf,
    .cmpxchg16b m0,
    .lockCmpxchg16b m0,
    .cpuid,
    .xgetbv,
    .prefetch 0#8 m0,
    .prefetch 1#8 m0,
    .prefetch 2#8 mFs,
    .prefetch 3#8 { ripRel := true, disp := 0x40#64 },
    .prefetchw m0,
    .prefetchw mFs,
    .lods .B8 .none,
    .lods .W16 .none,
    .lods .D32 .none,
    .lods .Q64 .none,
    .lods .B8 .rep,
    .lods .Q64 .rep,
    .cmpxchg .B8 (.mem m0) (.reg8 .cl),
    .cmpxchg .Q64 (.reg .rbx) (.reg .r9),
    .xadd .Q64 (.mem m0) (.reg .rdx),
    -- Stack & control flow
    .push .Q64 (.imm 0x20#64),
    .push .Q64 (.imm 0x123456#64),
    .push .Q64 (.mem m0),
    .pop .Q64 (.mem m0),
    .jmpRel 0x14#64,
    .jmpRel 0x12345#64,
    .jmpInd (.reg .rax),
    .jmpInd (.mem m0),
    .callRel 0xfffffffffffffe00#64,
    .callInd (.reg .r11),
    .ret 0x10#16,
    -- LOCK atomics & XCHG mem
    .lockAlu .add .Q64 m0 (.reg .rax),
    .lockAlu .or .D32 m0 (.imm 1#64),
    .lockAlu .xor .B8 m0 (.imm 0x80#64),
    .lockIncDec .inc .Q64 m0,
    .lockIncDec .dec .D32 m0,
    .lockCmpxchg .Q64 m0 (.reg .rcx),
    .lockXadd .Q64 m0 (.reg .r8),
    .xchgMem .Q64 m0 (.reg .r9),
    .lockBitTest .bts .Q64 m0 (.reg .rax),
    .lockBitTest .btr .Q64 m0 (.imm 3#64),
    -- SSE / SSE2 scalar, packed, shuffle, shift, conversions, MXCSR
    .sseMove128 .movdqa (.mem m0) (.xmm .xmm10),
    .sseMove128 .movups (.xmm .xmm0) (.mem mFs),
    .movss (.xmm .xmm1) (.xmm .xmm9),
    .movss (.mem m0) (.xmm .xmm2),
    .movsd (.xmm .xmm11) (.mem m0),
    .movsd (.mem m0) (.xmm .xmm4),
    .movdToXmm .xmm5 (.reg .rax),
    .movdFromXmm (.reg .r12) .xmm5,
    .movqToXmm .xmm14 (.reg .rbx),
    .movqFromXmm (.mem m0) .xmm14,
    .movqXmm (.xmm .xmm0) (.xmm .xmm1),
    .movqXmm (.mem m0) (.xmm .xmm8),
    .ssePackedInt (.padd .b8) .xmm0 (.xmm .xmm1),
    .ssePackedInt (.padd .w16) .xmm2 (.xmm .xmm3),
    .ssePackedInt (.padd .d32) .xmm4 (.xmm .xmm5),
    .ssePackedInt (.padd .q64) .xmm6 (.xmm .xmm7),
    .ssePackedInt (.psub .d32) .xmm8 (.mem m0),
    .ssePackedInt (.pcmpeq .b8) .xmm9 (.xmm .xmm10),
    .ssePackedInt (.pcmpgt .w16) .xmm11 (.xmm .xmm12),
    .ssePackedInt (.punpckl .q64) .xmm13 (.xmm .xmm14),
    .ssePackedInt (.punpckh .b8) .xmm15 (.xmm .xmm0),
    .ssePackedInt .pminub .xmm1 (.xmm .xmm2),
    .ssePackedInt .pmaxub .xmm3 (.xmm .xmm4),
    .ssePackedInt .pavgb .xmm5 (.xmm .xmm6),
    .pmovmskb .rax .xmm15,
    .sseShuffle .pshufd .xmm0 (.xmm .xmm8) 0x1b#8,
    .sseShuffle .pshuflw .xmm1 (.mem m0) 0xe4#8,
    .sseShuffle .pshufhw .xmm2 (.xmm .xmm3) 0x4e#8,
    .sseShiftImm (.psll .d32) .xmm4 3#8,
    .sseShiftImm (.psrl .q64) .xmm9 7#8,
    .sseShiftImm (.psra .w16) .xmm2 2#8,
    .sseShiftImm .pslldq .xmm10 4#8,
    .sseShiftImm .psrldq .xmm11 8#8,
    .sseShiftReg (.psll .q64) .xmm0 (.xmm .xmm1),
    .sseShiftReg (.psrl .d32) .xmm2 (.xmm .xmm3),
    .sseShiftReg (.psra .w16) .xmm4 (.xmm .xmm5),
    .pextrw .r10 .xmm12 3#8,
    .pinsrw .xmm13 (.reg .rax) 5#8,
    .sseFpSqrt .f32 .xmm0 (.xmm .xmm1),
    .sseFpSqrt .f64 .xmm8 (.mem m0),
    .sseFpCmp false .f32 .xmm2 (.xmm .xmm3),
    .sseFpCmp true .f64 .xmm14 (.xmm .xmm15),
    .cvtsi2s .f32 .D32 .xmm0 (.reg .rax),
    .cvtsi2s .f64 .Q64 .xmm9 (.mem m0),
    .cvtts2si .f32 .D32 .rcx (.xmm .xmm1),
    .cvtts2si .f64 .Q64 .r11 (.xmm .xmm10),
    .cvts2si .f32 .Q64 .rdx (.xmm .xmm2),
    .cvts2si .f64 .D32 .r12 (.mem m0),
    .cvtss2sd .xmm3 (.xmm .xmm4),
    .cvtsd2ss .xmm12 (.mem m0),
    .stmxcsr m0,
    .ldmxcsr m0,
    -- Wave 2A: SSE1–SSE4.2 extended packed int, packed FP, conversions, rounding, shuffles,
    -- lane ops, half-mem, LDDQU, PALIGNR, blends, PTEST, PMOVZX/SX, PINSR/PEXTR, INSERTPS/EXTRACTPS,
    -- non-temporal moves, CRC32, and PCMP*STR*
    .ssePackedIntExt .pshufb .xmm0 (.xmm .xmm8),
    .ssePackedIntExt .pmulld .xmm12 (.mem m0),
    .ssePackedIntExt .pcmpgtq .xmm15 (.xmm .xmm1),
    .ssePackedFp .add .ps .xmm1 (.xmm .xmm2),
    .ssePackedFp .div .pd .xmm9 (.mem m0),
    .ssePackedFpCmp .ps .xmm3 (.xmm .xmm4) 2#8,
    .ssePackedFpCmp .pd .xmm10 (.mem m0) 5#8,
    .sseCvt .cvtps2pd .xmm0 (.mem m0),
    .sseCvt .cvttpd2dq .xmm11 (.xmm .xmm12),
    .sseRound .roundps .xmm2 (.xmm .xmm3) 0x09#8,
    .sseRound .roundsd .xmm13 (.mem m0) 0x02#8,
    .sseShufFp false .xmm4 (.xmm .xmm5) 0x1B#8,
    .sseShufFp true .xmm14 (.mem m0) 0x02#8,
    .sseFpLane .movhlps .xmm0 (.xmm .xmm1),
    .sseFpLane .movddup .xmm8 (.mem m0),
    .sseMovmskFp false .rax .xmm15,
    .sseMovmskFp true .r12 .xmm3,
    .sseHalfMem .movlpsLoad .xmm1 m0,
    .sseHalfMem .movhpdStore .xmm10 mFs,
    .lddqu .xmm7 m0,
    .palignr .xmm6 (.xmm .xmm14) 5#8,
    .palignr .xmm9 (.mem m0) 11#8,
    .sseBlendImm .pblendw .xmm1 (.xmm .xmm2) 0xAA#8,
    .sseBlendImm .blendps .xmm8 (.mem m0) 0x05#8,
    .sseBlendVar .pblendvb .xmm3 (.xmm .xmm4),
    .sseBlendVar .blendvpd .xmm11 (.mem m0),
    .ptest .xmm5 (.xmm .xmm12),
    .ptest .xmm13 (.mem m0),
    .ssePmovExt .zxBW .xmm0 (.xmm .xmm1),
    .ssePmovExt .sxDQ .xmm14 (.mem m0),
    .pinsr .b8 .xmm2 (.reg .rax) 7#8,
    .pinsr .d32 .xmm9 (.mem m0) 2#8,
    .pinsr .q64 .xmm15 (.reg .r13) 1#8,
    .pextr .b8 (.reg .rcx) .xmm4 13#8,
    .pextr .d32 (.mem m0) .xmm10 3#8,
    .pextr .q64 (.reg .r14) .xmm11 1#8,
    .pextrw41 (.reg .rdx) .xmm6 5#8,
    .pextrw41 (.mem m0) .xmm12 2#8,
    .insertps .xmm7 (.xmm .xmm8) 0x52#8,
    .insertps .xmm1 (.mem m0) 0x20#8,
    .extractps (.reg .rsi) .xmm9 2#8,
    .extractps (.mem m0) .xmm15 3#8,
    .movnti .D32 m0 .rax,
    .movnti .Q64 m0 .r15,
    .movnt128 .ntdq m0 .xmm8,
    .movnt128 .ntps m0 .xmm2,
    .movnt128 .ntpd mFs .xmm11,
    .movntdqa .xmm14 m0,
    .crc32 .D32 .B8 .rax (.reg8 .cl),
    .crc32 .Q64 .B8 .r9 (.reg8 .r15b),
    .crc32 .D32 .W16 .rcx (.reg .rbx),
    .crc32 .D32 .D32 .r10 (.mem m0),
    .crc32 .Q64 .Q64 .r12 (.reg .r13),
    .pcmpStr (.estri false) .xmm1 (.xmm .xmm2) 0x08#8,
    .pcmpStr (.estri true) .xmm9 (.mem m0) 0x18#8,
    .pcmpStr (.estrm false) .xmm3 (.xmm .xmm4) 0x44#8,
    .pcmpStr (.estrm true) .xmm10 (.mem m0) 0x01#8,
    .pcmpStr .istri .xmm5 (.xmm .xmm6) 0x00#8,
    .pcmpStr .istrm .xmm11 (.mem m0) 0x4C#8
  ]

private theorem check_canonical_corpus :
    (canonicalCorpus.all roundTripsCheck) = true := by
  decide +kernel

/-- Every instruction in `canonicalCorpus` round-trips through `encode` and `decode`. -/
public theorem roundtrip_canonical_corpus :
    ∀ i ∈ canonicalCorpus, RoundTrips i := by
  intro i hi
  exact roundTrips_of_check (List.all_eq_true.mp check_canonical_corpus i hi)

/-- Architecturally unencodable REX + legacy high-byte register (`movsx r64, ah`) is rejected. -/
public theorem encode_rejects_rex_high_byte :
    encode (.movsx .Q64 .B8 .rdx (.reg8 .ah)) = none := by
  decide +kernel

/-- Legacy CS/DS/ES/SS (`2E/3E/26/36`) after FS/GS (`64/65`) diverges between Intel and AMD
    silicon and must fail closed (`decode = none`). -/
public theorem decode_rejects_fs_gs_followed_by_legacy_seg :
    decode [0x64#8, 0x2E#8, 0x48#8, 0x8B#8, 0x06#8] = none ∧
    decode [0x64#8, 0x3E#8, 0x48#8, 0x8B#8, 0x06#8] = none ∧
    decode [0x65#8, 0x26#8, 0x48#8, 0x8B#8, 0x06#8] = none ∧
    decode [0x65#8, 0x36#8, 0x48#8, 0x8B#8, 0x06#8] = none := by
  decide +kernel

/-- Unambiguous segment override sequences (single legacy `2E`, legacy `2E` followed by `64`,
    and `64 65`) agree on Intel and AMD and continue to decode cleanly. -/
public theorem decode_accepts_unambiguous_seg_prefixes :
    (decode [0x2E#8, 0x48#8, 0x8B#8, 0x06#8]).isSome = true ∧
    (decode [0x2E#8, 0x64#8, 0x48#8, 0x8B#8, 0x06#8]).isSome = true ∧
    (decode [0x64#8, 0x65#8, 0x48#8, 0x8B#8, 0x06#8]).isSome = true := by
  decide +kernel

/-! ## Wave 1 (VEX/BMI1/BMI2, ADX, MOVBE, Flags, CMPXCHG16B, CPUID/XGETBV, PREFETCH*, LODS) -/

private theorem check_adx_all_regs :
    (allReg64.all fun dst =>
      roundTripsCheck (.adcx .Q64 dst (.reg .r11)) &&
      roundTripsCheck (.adcx .D32 dst (.reg .rcx)) &&
      roundTripsCheck (.adox .Q64 dst (.reg .r14)) &&
      roundTripsCheck (.adox .D32 dst (.reg .rdx))) = true := by
  decide +kernel

public theorem roundtrip_adx_reg (dst : Reg64) :
    RoundTrips (.adcx .Q64 dst (.reg .r11)) ∧
    RoundTrips (.adcx .D32 dst (.reg .rcx)) ∧
    RoundTrips (.adox .Q64 dst (.reg .r14)) ∧
    RoundTrips (.adox .D32 dst (.reg .rdx)) := by
  have h := List.all_eq_true.mp check_adx_all_regs dst (mem_allReg64 dst)
  simp only [Bool.and_eq_true] at h
  exact ⟨roundTrips_of_check h.1.1.1, roundTrips_of_check h.1.1.2,
         roundTrips_of_check h.1.2, roundTrips_of_check h.2⟩

private theorem check_bmi1_all_regs :
    (allReg64.all fun r =>
      roundTripsCheck (.andn .Q64 r .r12 (.reg .r9)) &&
      roundTripsCheck (.andn .D32 .r8 r (.reg .rbx)) &&
      roundTripsCheck (.bextr .Q64 r (.reg .r15) .rcx) &&
      roundTripsCheck (.bextr .D32 .rax (.reg .rsi) r) &&
      roundTripsCheck (.blsi .Q64 r (.reg .r10)) &&
      roundTripsCheck (.blsmsk .Q64 r (.reg .r11)) &&
      roundTripsCheck (.blsr .D32 r (.reg .rdi))) = true := by
  decide +kernel

public theorem roundtrip_bmi1_reg (r : Reg64) :
    RoundTrips (.andn .Q64 r .r12 (.reg .r9)) ∧
    RoundTrips (.andn .D32 .r8 r (.reg .rbx)) ∧
    RoundTrips (.bextr .Q64 r (.reg .r15) .rcx) ∧
    RoundTrips (.bextr .D32 .rax (.reg .rsi) r) ∧
    RoundTrips (.blsi .Q64 r (.reg .r10)) ∧
    RoundTrips (.blsmsk .Q64 r (.reg .r11)) ∧
    RoundTrips (.blsr .D32 r (.reg .rdi)) := by
  have h := List.all_eq_true.mp check_bmi1_all_regs r (mem_allReg64 r)
  simp only [Bool.and_eq_true] at h
  exact ⟨roundTrips_of_check h.1.1.1.1.1.1, roundTrips_of_check h.1.1.1.1.1.2,
         roundTrips_of_check h.1.1.1.1.2, roundTrips_of_check h.1.1.1.2,
         roundTrips_of_check h.1.1.2, roundTrips_of_check h.1.2,
         roundTrips_of_check h.2⟩

private theorem check_bmi2_all_regs :
    (allReg64.all fun r =>
      roundTripsCheck (.bzhi .Q64 r (.reg .r14) .rcx) &&
      roundTripsCheck (.bzhi .D32 .rax (.reg .rbx) r) &&
      roundTripsCheck (.mulx .Q64 r .r13 (.reg .r9)) &&
      roundTripsCheck (.mulx .D32 .r8 r (.reg .rbx)) &&
      roundTripsCheck (.pdep .Q64 r .r10 (.reg .r11)) &&
      roundTripsCheck (.pext .D32 .r12 r (.reg .rsi)) &&
      roundTripsCheck (.rorx .Q64 r (.reg .r15) 23#8) &&
      roundTripsCheck (.rorx .D32 r (.reg .rax) 7#8) &&
      roundTripsCheck (.shlx .Q64 r (.reg .rsi) .r12) &&
      roundTripsCheck (.shrx .Q64 .rax (.reg .r10) r) &&
      roundTripsCheck (.sarx .D32 r (.reg .rdi) .rcx)) = true := by
  decide +kernel

public theorem roundtrip_bmi2_reg (r : Reg64) :
    RoundTrips (.bzhi .Q64 r (.reg .r14) .rcx) ∧
    RoundTrips (.bzhi .D32 .rax (.reg .rbx) r) ∧
    RoundTrips (.mulx .Q64 r .r13 (.reg .r9)) ∧
    RoundTrips (.mulx .D32 .r8 r (.reg .rbx)) ∧
    RoundTrips (.pdep .Q64 r .r10 (.reg .r11)) ∧
    RoundTrips (.pext .D32 .r12 r (.reg .rsi)) ∧
    RoundTrips (.rorx .Q64 r (.reg .r15) 23#8) ∧
    RoundTrips (.rorx .D32 r (.reg .rax) 7#8) ∧
    RoundTrips (.shlx .Q64 r (.reg .rsi) .r12) ∧
    RoundTrips (.shrx .Q64 .rax (.reg .r10) r) ∧
    RoundTrips (.sarx .D32 r (.reg .rdi) .rcx) := by
  have h := List.all_eq_true.mp check_bmi2_all_regs r (mem_allReg64 r)
  simp only [Bool.and_eq_true] at h
  exact ⟨roundTrips_of_check h.1.1.1.1.1.1.1.1.1.1,
         roundTrips_of_check h.1.1.1.1.1.1.1.1.1.2,
         roundTrips_of_check h.1.1.1.1.1.1.1.1.2,
         roundTrips_of_check h.1.1.1.1.1.1.1.2,
         roundTrips_of_check h.1.1.1.1.1.1.2,
         roundTrips_of_check h.1.1.1.1.1.2,
         roundTrips_of_check h.1.1.1.1.2,
         roundTrips_of_check h.1.1.1.2,
         roundTrips_of_check h.1.1.2,
         roundTrips_of_check h.1.2,
         roundTrips_of_check h.2⟩

private theorem check_movbe_all_regs :
    let m0 : MemAddr := { base := some .rdi, disp := 0x10#64 }
    (allReg64.all fun r =>
      roundTripsCheck (.movbeLoad .W16 r m0) &&
      roundTripsCheck (.movbeLoad .D32 r m0) &&
      roundTripsCheck (.movbeLoad .Q64 r m0) &&
      roundTripsCheck (.movbeStore .W16 m0 r) &&
      roundTripsCheck (.movbeStore .D32 m0 r) &&
      roundTripsCheck (.movbeStore .Q64 m0 r)) = true := by
  decide +kernel

public theorem roundtrip_movbe_reg (r : Reg64) :
    let m0 : MemAddr := { base := some .rdi, disp := 0x10#64 }
    RoundTrips (.movbeLoad .W16 r m0) ∧
    RoundTrips (.movbeLoad .D32 r m0) ∧
    RoundTrips (.movbeLoad .Q64 r m0) ∧
    RoundTrips (.movbeStore .W16 m0 r) ∧
    RoundTrips (.movbeStore .D32 m0 r) ∧
    RoundTrips (.movbeStore .Q64 m0 r) := by
  have h := List.all_eq_true.mp check_movbe_all_regs r (mem_allReg64 r)
  simp only [Bool.and_eq_true] at h
  exact ⟨roundTrips_of_check h.1.1.1.1.1, roundTrips_of_check h.1.1.1.1.2,
         roundTrips_of_check h.1.1.1.2, roundTrips_of_check h.1.1.2,
         roundTrips_of_check h.1.2, roundTrips_of_check h.2⟩

private theorem check_wave1_mem_corpus_bmi :
    (corpusAddrs.all fun a =>
      roundTripsCheck (.andn .Q64 .r8 .r9 (.mem a)) &&
      roundTripsCheck (.bextr .Q64 .r10 (.mem a) .r11) &&
      roundTripsCheck (.blsi .Q64 .r12 (.mem a)) &&
      roundTripsCheck (.blsmsk .Q64 .r13 (.mem a)) &&
      roundTripsCheck (.blsr .Q64 .r14 (.mem a)) &&
      roundTripsCheck (.bzhi .Q64 .r15 (.mem a) .rax) &&
      roundTripsCheck (.mulx .Q64 .r8 .r11 (.mem a)) &&
      roundTripsCheck (.pdep .Q64 .r9 .r10 (.mem a)) &&
      roundTripsCheck (.pext .Q64 .r11 .r12 (.mem a)) &&
      roundTripsCheck (.rorx .Q64 .r12 (.mem a) 19#8) &&
      roundTripsCheck (.shlx .Q64 .r13 (.mem a) .r14) &&
      roundTripsCheck (.shrx .Q64 .r14 (.mem a) .r15) &&
      roundTripsCheck (.sarx .Q64 .r15 (.mem a) .rax)) = true := by
  decide +kernel

private theorem check_wave1_mem_corpus_scalar :
    (corpusAddrs.all fun a =>
      roundTripsCheck (.adcx .Q64 .r9 (.mem a)) &&
      roundTripsCheck (.adox .Q64 .r10 (.mem a)) &&
      roundTripsCheck (.movbeLoad .Q64 .r11 a) &&
      roundTripsCheck (.movbeStore .Q64 a .r12) &&
      roundTripsCheck (.cmpxchg16b a) &&
      roundTripsCheck (.lockCmpxchg16b a) &&
      roundTripsCheck (.prefetch 0#8 a) &&
      roundTripsCheck (.prefetch 1#8 a) &&
      roundTripsCheck (.prefetch 2#8 a) &&
      roundTripsCheck (.prefetch 3#8 a) &&
      roundTripsCheck (.prefetchw a)) = true := by
  decide +kernel

public theorem roundtrip_wave1_mem_corpus :
    ∀ a ∈ corpusAddrs,
      (RoundTrips (.andn .Q64 .r8 .r9 (.mem a)) ∧
       RoundTrips (.bextr .Q64 .r10 (.mem a) .r11) ∧
       RoundTrips (.blsi .Q64 .r12 (.mem a)) ∧
       RoundTrips (.blsmsk .Q64 .r13 (.mem a)) ∧
       RoundTrips (.blsr .Q64 .r14 (.mem a)) ∧
       RoundTrips (.bzhi .Q64 .r15 (.mem a) .rax) ∧
       RoundTrips (.mulx .Q64 .r8 .r11 (.mem a)) ∧
       RoundTrips (.pdep .Q64 .r9 .r10 (.mem a)) ∧
       RoundTrips (.pext .Q64 .r11 .r12 (.mem a)) ∧
       RoundTrips (.rorx .Q64 .r12 (.mem a) 19#8) ∧
       RoundTrips (.shlx .Q64 .r13 (.mem a) .r14) ∧
       RoundTrips (.shrx .Q64 .r14 (.mem a) .r15) ∧
       RoundTrips (.sarx .Q64 .r15 (.mem a) .rax)) ∧
      (RoundTrips (.adcx .Q64 .r9 (.mem a)) ∧
       RoundTrips (.adox .Q64 .r10 (.mem a)) ∧
       RoundTrips (.movbeLoad .Q64 .r11 a) ∧
       RoundTrips (.movbeStore .Q64 a .r12) ∧
       RoundTrips (.cmpxchg16b a) ∧
       RoundTrips (.lockCmpxchg16b a) ∧
       RoundTrips (.prefetch 0#8 a) ∧
       RoundTrips (.prefetch 1#8 a) ∧
       RoundTrips (.prefetch 2#8 a) ∧
       RoundTrips (.prefetch 3#8 a) ∧
       RoundTrips (.prefetchw a)) := by
  intro a ha
  have hb := List.all_eq_true.mp check_wave1_mem_corpus_bmi a ha
  have hs := List.all_eq_true.mp check_wave1_mem_corpus_scalar a ha
  simp only [Bool.and_eq_true] at hb hs
  exact
    ⟨⟨roundTrips_of_check hb.1.1.1.1.1.1.1.1.1.1.1.1,
      roundTrips_of_check hb.1.1.1.1.1.1.1.1.1.1.1.2,
      roundTrips_of_check hb.1.1.1.1.1.1.1.1.1.1.2,
      roundTrips_of_check hb.1.1.1.1.1.1.1.1.1.2,
      roundTrips_of_check hb.1.1.1.1.1.1.1.1.2,
      roundTrips_of_check hb.1.1.1.1.1.1.1.2,
      roundTrips_of_check hb.1.1.1.1.1.1.2,
      roundTrips_of_check hb.1.1.1.1.1.2,
      roundTrips_of_check hb.1.1.1.1.2,
      roundTrips_of_check hb.1.1.1.2,
      roundTrips_of_check hb.1.1.2,
      roundTrips_of_check hb.1.2,
      roundTrips_of_check hb.2⟩,
     ⟨roundTrips_of_check hs.1.1.1.1.1.1.1.1.1.1,
      roundTrips_of_check hs.1.1.1.1.1.1.1.1.1.2,
      roundTrips_of_check hs.1.1.1.1.1.1.1.1.2,
      roundTrips_of_check hs.1.1.1.1.1.1.1.2,
      roundTrips_of_check hs.1.1.1.1.1.1.2,
      roundTrips_of_check hs.1.1.1.1.1.2,
      roundTrips_of_check hs.1.1.1.1.2,
      roundTrips_of_check hs.1.1.1.2,
      roundTrips_of_check hs.1.1.2,
      roundTrips_of_check hs.1.2,
      roundTrips_of_check hs.2⟩⟩

/-- Illegal prefix / field combinations for Wave 1 (VEX/BMI1/BMI2, ADX, MOVBE, CMPXCHG16B, XGETBV,
    PREFETCH*, LODS) fail closed (`decode = none`). -/
public theorem decode_rejects_illegal_wave1 :
    -- Both 66 and F3 on 0F 38 F6 -> #UD
    decode [0x66#8, 0xF3#8, 0x0F#8, 0x38#8, 0xF6#8, 0xC3#8] = none ∧
    decode [0xF3#8, 0x66#8, 0x0F#8, 0x38#8, 0xF6#8, 0xC3#8] = none ∧
    -- Neither 66 nor F3, or F2, or LOCK on 0F 38 F6 -> #UD
    decode [0x0F#8, 0x38#8, 0xF6#8, 0xC3#8] = none ∧
    decode [0xF2#8, 0x0F#8, 0x38#8, 0xF6#8, 0xC3#8] = none ∧
    decode [0xF0#8, 0x66#8, 0x0F#8, 0x38#8, 0xF6#8, 0xC3#8] = none ∧
    -- Preceding REX, REX+67, 66, F2, F3, LOCK before VEX -> #UD
    decode [0x48#8, 0xC4#8, 0xE2#8, 0xF3#8, 0xF6#8, 0xC3#8] = none ∧
    decode [0x40#8, 0x67#8, 0xC4#8, 0xE2#8, 0xF3#8, 0xF6#8, 0xC3#8] = none ∧
    decode [0x66#8, 0xC4#8, 0xE2#8, 0xF3#8, 0xF6#8, 0xC3#8] = none ∧
    decode [0xF2#8, 0xC4#8, 0xE2#8, 0xF3#8, 0xF6#8, 0xC3#8] = none ∧
    decode [0xF3#8, 0xC4#8, 0xE2#8, 0xF3#8, 0xF6#8, 0xC3#8] = none ∧
    decode [0xF0#8, 0xC4#8, 0xE2#8, 0xF3#8, 0xF6#8, 0xC3#8] = none ∧
    -- VEX.L = 1 on BMI1/BMI2 (bit 2 of byte 2 set) -> #UD
    decode [0xC4#8, 0xE2#8, 0xF7#8, 0xF6#8, 0xC3#8] = none ∧
    decode [0xC4#8, 0xE2#8, 0xFC#8, 0xF2#8, 0xC3#8] = none ∧
    -- RORX with VEX.vvvv != 1111b -> #UD; BMI1 F3 with /0 or /4 -> #UD; unassigned 2-byte VEX opcode -> none
    decode [0xC4#8, 0xE3#8, 0xF3#8, 0xF0#8, 0xC3#8, 0x05#8] = none ∧
    decode [0xC4#8, 0xE2#8, 0xF8#8, 0xF3#8, 0xC0#8] = none ∧
    decode [0xC4#8, 0xE2#8, 0xF8#8, 0xF3#8, 0xE0#8] = none ∧
    decode [0xC5#8, 0xF8#8, 0xFF#8] = none ∧
    -- MOVBE register operand (mod=11), F3 prefix (neither MOVBE nor CRC32), or LOCK -> #UD
    decode [0x48#8, 0x0F#8, 0x38#8, 0xF0#8, 0xC3#8] = none ∧
    decode [0x48#8, 0x0F#8, 0x38#8, 0xF1#8, 0xC3#8] = none ∧
    decode [0xF3#8, 0x48#8, 0x0F#8, 0x38#8, 0xF0#8, 0x07#8] = none ∧
    decode [0xF3#8, 0x48#8, 0x0F#8, 0x38#8, 0xF1#8, 0x07#8] = none ∧
    decode [0xF0#8, 0x48#8, 0x0F#8, 0x38#8, 0xF0#8, 0x07#8] = none ∧
    -- CMPXCHG16B without REX.W, with 66/F3, register operand, or wrong /reg (/2) -> #UD
    decode [0x0F#8, 0xC7#8, 0x0F#8] = none ∧
    decode [0x66#8, 0x48#8, 0x0F#8, 0xC7#8, 0x0F#8] = none ∧
    decode [0xF3#8, 0x48#8, 0x0F#8, 0xC7#8, 0x0F#8] = none ∧
    decode [0x48#8, 0x0F#8, 0xC7#8, 0xC8#8] = none ∧
    decode [0x48#8, 0x0F#8, 0xC7#8, 0x17#8] = none ∧
    -- XGETBV with 66/F2/F3/LOCK or wrong ModRM byte -> #UD
    decode [0x66#8, 0x0F#8, 0x01#8, 0xD0#8] = none ∧
    decode [0xF3#8, 0x0F#8, 0x01#8, 0xD0#8] = none ∧
    decode [0xF0#8, 0x0F#8, 0x01#8, 0xD0#8] = none ∧
    decode [0x0F#8, 0x01#8, 0xD1#8] = none ∧
    -- PREFETCH / PREFETCHW register operand, hint > 3, wrong /reg, or LOCK -> rejected
    decode [0x0F#8, 0x18#8, 0xC0#8] = none ∧
    decode [0x0F#8, 0x18#8, 0x20#8] = none ∧
    decode [0xF0#8, 0x0F#8, 0x18#8, 0x08#8] = none ∧
    decode [0x0F#8, 0x0D#8, 0xC8#8] = none ∧
    decode [0x0F#8, 0x0D#8, 0x07#8] = none ∧
    decode [0xF0#8, 0x0F#8, 0x0D#8, 0x0F#8] = none ∧
    -- LODS with 67 or fs: prefix -> rejected
    decode [0x67#8, 0xAC#8] = none ∧
    decode [0x64#8, 0xAD#8] = none := by
  decide +kernel

/-- Invalid operand sizes or hints on Wave 1 instructions fail closed in `encode`. -/
public theorem encode_rejects_invalid_wave1 :
    let m0 : MemAddr := { base := some .rdi }
    encode (.andn .W16 .rax .rbx (.reg .rcx)) = none ∧
    encode (.bzhi .B8 .rax (.reg .rbx) .rcx) = none ∧
    encode (.adcx .W16 .rax (.reg .rbx)) = none ∧
    encode (.adox .B8 .rax (.reg .rbx)) = none ∧
    encode (.movbeLoad .B8 .rax m0) = none ∧
    encode (.movbeStore .B8 m0 .rax) = none ∧
    encode (.pushf .D32) = none ∧
    encode (.popf .B8) = none ∧
    encode (.prefetch 4#8 m0) = none := by
  decide +kernel

/-! ## Wave 2A (SSE1–SSE4.2 Extended Packed Int, Packed FP, Blends, Extracts, Non-Temporal, CRC32, PCMP*STR*) -/

private def allSsePackedIntExtOp : List SsePackedIntExtOp := [
  -- SSE2
  .pmuludq, .pmullw, .pmulhw, .pmulhuw,
  .packuswb, .packsswb, .packssdw,
  .pmaddwd, .psadbw, .pavgw, .pminsw, .pmaxsw,
  .paddsb, .paddsw, .paddusb, .paddusw,
  .psubsb, .psubsw, .psubusb, .psubusw,
  -- SSSE3
  .pshufb, .pmaddubsw,
  .psignb, .psignw, .psignd,
  .pabsb, .pabsw, .pabsd,
  .phaddw, .phaddd, .phaddsw,
  .phsubw, .phsubd, .phsubsw,
  .pmulhrsw,
  -- SSE4.1
  .pmulld, .pmuldq,
  .pminsb, .pminsd, .pminuw, .pminud,
  .pmaxsb, .pmaxsd, .pmaxuw, .pmaxud,
  .pcmpeqq, .packusdw,
  -- SSE4.2
  .pcmpgtq
]

private def allSsePackedFpOp : List SsePackedFpOp :=
  [.add, .sub, .mul, .div, .sqrt, .min, .max]

private def allSsePackedFpWidth : List SsePackedFpWidth := [.ps, .pd]

private def allSseCvtOp : List SseCvtOp :=
  [.cvtps2pd, .cvtpd2ps, .cvtdq2ps, .cvtps2dq, .cvttps2dq, .cvtdq2pd, .cvtpd2dq, .cvttpd2dq]

private def allSseRoundKind : List SseRoundKind :=
  [.roundss, .roundsd, .roundps, .roundpd]

private def allSseFpLaneOp : List SseFpLaneOp :=
  [.movhlps, .movlhps, .unpcklps, .unpckhps, .unpcklpd, .unpckhpd,
   .movshdup, .movsldup, .movddup]

private def allSseHalfMemOp : List SseHalfMemOp :=
  [.movhpsLoad, .movlpsLoad, .movhpdLoad, .movlpdLoad,
   .movhpsStore, .movlpsStore, .movhpdStore, .movlpdStore]

private def allSseBlendImmOp : List SseBlendImmOp := [.pblendw, .blendps, .blendpd]

private def allSseBlendVarOp : List SseBlendVarOp := [.pblendvb, .blendvps, .blendvpd]

private def allSsePmovExtOp : List SsePmovExtOp :=
  [.zxBW, .zxBD, .zxBQ, .zxWD, .zxWQ, .zxDQ,
   .sxBW, .sxBD, .sxBQ, .sxWD, .sxWQ, .sxDQ]

private def allSseElemWidth : List SseElemWidth := [.b8, .d32, .q64]

private def allMovnt128Kind : List Movnt128Kind := [.ntdq, .ntps, .ntpd]

private def allPcmpStrKind : List PcmpStrKind :=
  [.estri false, .estri true, .estrm false, .estrm true, .istri, .istrm]

private theorem mem_allSsePackedIntExtOp (op : SsePackedIntExtOp) : op ∈ allSsePackedIntExtOp := by
  cases op <;> simp [allSsePackedIntExtOp]

private theorem mem_allSsePackedFpOp (op : SsePackedFpOp) : op ∈ allSsePackedFpOp := by
  cases op <;> simp [allSsePackedFpOp]

private theorem mem_allSsePackedFpWidth (w : SsePackedFpWidth) : w ∈ allSsePackedFpWidth := by
  cases w <;> simp [allSsePackedFpWidth]

private theorem mem_allSseCvtOp (op : SseCvtOp) : op ∈ allSseCvtOp := by
  cases op <;> simp [allSseCvtOp]

private theorem mem_allSseRoundKind (k : SseRoundKind) : k ∈ allSseRoundKind := by
  cases k <;> simp [allSseRoundKind]

private theorem mem_allSseFpLaneOp (op : SseFpLaneOp) : op ∈ allSseFpLaneOp := by
  cases op <;> simp [allSseFpLaneOp]

private theorem mem_allSseHalfMemOp (op : SseHalfMemOp) : op ∈ allSseHalfMemOp := by
  cases op <;> simp [allSseHalfMemOp]

private theorem mem_allSseBlendImmOp (op : SseBlendImmOp) : op ∈ allSseBlendImmOp := by
  cases op <;> simp [allSseBlendImmOp]

private theorem mem_allSseBlendVarOp (op : SseBlendVarOp) : op ∈ allSseBlendVarOp := by
  cases op <;> simp [allSseBlendVarOp]

private theorem mem_allSsePmovExtOp (op : SsePmovExtOp) : op ∈ allSsePmovExtOp := by
  cases op <;> simp [allSsePmovExtOp]

private theorem mem_allSseElemWidth (w : SseElemWidth) : w ∈ allSseElemWidth := by
  cases w <;> simp [allSseElemWidth]

private theorem mem_allMovnt128Kind (k : Movnt128Kind) : k ∈ allMovnt128Kind := by
  cases k <;> simp [allMovnt128Kind]

private theorem mem_allPcmpStrKind (k : PcmpStrKind) : k ∈ allPcmpStrKind := by
  cases k with
  | estri b => cases b <;> simp [allPcmpStrKind]
  | estrm b => cases b <;> simp [allPcmpStrKind]
  | istri => simp [allPcmpStrKind]
  | istrm => simp [allPcmpStrKind]

private theorem check_ssePackedIntExt_all :
    let m0 : MemAddr := { base := some .rdi, disp := 0x10#64 }
    (allSsePackedIntExtOp.all fun op =>
      roundTripsCheck (.ssePackedIntExt op .xmm0 (.xmm .xmm1)) &&
      roundTripsCheck (.ssePackedIntExt op .xmm12 (.xmm .xmm15)) &&
      roundTripsCheck (.ssePackedIntExt op .xmm9 (.mem m0))) = true := by
  decide +kernel

public theorem roundtrip_ssePackedIntExt (op : SsePackedIntExtOp) :
    let m0 : MemAddr := { base := some .rdi, disp := 0x10#64 }
    RoundTrips (.ssePackedIntExt op .xmm0 (.xmm .xmm1)) ∧
    RoundTrips (.ssePackedIntExt op .xmm12 (.xmm .xmm15)) ∧
    RoundTrips (.ssePackedIntExt op .xmm9 (.mem m0)) := by
  have h := List.all_eq_true.mp check_ssePackedIntExt_all op (mem_allSsePackedIntExtOp op)
  simp only [Bool.and_eq_true] at h
  exact ⟨roundTrips_of_check h.1.1, roundTrips_of_check h.1.2, roundTrips_of_check h.2⟩

private theorem check_ssePackedFp_all :
    let m0 : MemAddr := { base := some .rsi, disp := 0x20#64 }
    (allSsePackedFpOp.all fun op => allSsePackedFpWidth.all fun w =>
      roundTripsCheck (.ssePackedFp op w .xmm2 (.xmm .xmm11)) &&
      roundTripsCheck (.ssePackedFp op w .xmm14 (.mem m0))) = true := by
  decide +kernel

public theorem roundtrip_ssePackedFp (op : SsePackedFpOp) (w : SsePackedFpWidth) :
    let m0 : MemAddr := { base := some .rsi, disp := 0x20#64 }
    RoundTrips (.ssePackedFp op w .xmm2 (.xmm .xmm11)) ∧
    RoundTrips (.ssePackedFp op w .xmm14 (.mem m0)) := by
  have h1 := List.all_eq_true.mp check_ssePackedFp_all op (mem_allSsePackedFpOp op)
  have h2 := List.all_eq_true.mp h1 w (mem_allSsePackedFpWidth w)
  simp only [Bool.and_eq_true] at h2
  exact ⟨roundTrips_of_check h2.1, roundTrips_of_check h2.2⟩

private theorem check_sseCvt_and_round_all :
    let m0 : MemAddr := { base := some .rdi, disp := 0x10#64 }
    (allSseCvtOp.all fun op =>
      roundTripsCheck (.sseCvt op .xmm3 (.xmm .xmm10)) &&
      roundTripsCheck (.sseCvt op .xmm13 (.mem m0))) &&
    (allSseRoundKind.all fun k =>
      roundTripsCheck (.sseRound k .xmm4 (.xmm .xmm12) 0x09#8) &&
      roundTripsCheck (.sseRound k .xmm15 (.mem m0) 0x02#8)) = true := by
  decide +kernel

public theorem roundtrip_sseCvt (op : SseCvtOp) :
    let m0 : MemAddr := { base := some .rdi, disp := 0x10#64 }
    RoundTrips (.sseCvt op .xmm3 (.xmm .xmm10)) ∧
    RoundTrips (.sseCvt op .xmm13 (.mem m0)) := by
  have hAll := Bool.and_eq_true_iff.mp check_sseCvt_and_round_all
  have h := List.all_eq_true.mp hAll.1 op (mem_allSseCvtOp op)
  simp only [Bool.and_eq_true] at h
  exact ⟨roundTrips_of_check h.1, roundTrips_of_check h.2⟩

public theorem roundtrip_sseRound (k : SseRoundKind) :
    let m0 : MemAddr := { base := some .rdi, disp := 0x10#64 }
    RoundTrips (.sseRound k .xmm4 (.xmm .xmm12) 0x09#8) ∧
    RoundTrips (.sseRound k .xmm15 (.mem m0) 0x02#8) := by
  have hAll := Bool.and_eq_true_iff.mp check_sseCvt_and_round_all
  have h := List.all_eq_true.mp hAll.2 k (mem_allSseRoundKind k)
  simp only [Bool.and_eq_true] at h
  exact ⟨roundTrips_of_check h.1, roundTrips_of_check h.2⟩

private theorem check_sseLane_halfMem_blend_pmov_all :
    let m0 : MemAddr := { base := some .rdi, disp := 0x10#64 }
    (allSseFpLaneOp.all fun op =>
      roundTripsCheck (.sseFpLane op .xmm5 (.xmm .xmm11))) &&
    (allSseHalfMemOp.all fun op =>
      roundTripsCheck (.sseHalfMem op .xmm9 m0)) &&
    (allSseBlendImmOp.all fun op =>
      roundTripsCheck (.sseBlendImm op .xmm6 (.xmm .xmm13) 0x5A#8) &&
      roundTripsCheck (.sseBlendImm op .xmm14 (.mem m0) 0x03#8)) &&
    (allSseBlendVarOp.all fun op =>
      roundTripsCheck (.sseBlendVar op .xmm7 (.xmm .xmm12)) &&
      roundTripsCheck (.sseBlendVar op .xmm15 (.mem m0))) &&
    (allSsePmovExtOp.all fun op =>
      roundTripsCheck (.ssePmovExt op .xmm2 (.xmm .xmm9)) &&
      roundTripsCheck (.ssePmovExt op .xmm11 (.mem m0))) &&
    (allMovnt128Kind.all fun k =>
      roundTripsCheck (.movnt128 k m0 .xmm10)) &&
    (allPcmpStrKind.all fun k =>
      roundTripsCheck (.pcmpStr k .xmm1 (.xmm .xmm14) 0x08#8) &&
      roundTripsCheck (.pcmpStr k .xmm12 (.mem m0) 0x4C#8)) = true := by
  decide +kernel

public theorem roundtrip_sseFpLane (op : SseFpLaneOp) :
    RoundTrips (.sseFpLane op .xmm5 (.xmm .xmm11)) := by
  have h := check_sseLane_halfMem_blend_pmov_all
  simp only [Bool.and_eq_true] at h
  exact roundTrips_of_check (List.all_eq_true.mp h.1.1.1.1.1.1 op (mem_allSseFpLaneOp op))

public theorem roundtrip_sseHalfMem (op : SseHalfMemOp) :
    let m0 : MemAddr := { base := some .rdi, disp := 0x10#64 }
    RoundTrips (.sseHalfMem op .xmm9 m0) := by
  have h := check_sseLane_halfMem_blend_pmov_all
  simp only [Bool.and_eq_true] at h
  exact roundTrips_of_check (List.all_eq_true.mp h.1.1.1.1.1.2 op (mem_allSseHalfMemOp op))

public theorem roundtrip_sseBlendImm (op : SseBlendImmOp) :
    let m0 : MemAddr := { base := some .rdi, disp := 0x10#64 }
    RoundTrips (.sseBlendImm op .xmm6 (.xmm .xmm13) 0x5A#8) ∧
    RoundTrips (.sseBlendImm op .xmm14 (.mem m0) 0x03#8) := by
  have h := check_sseLane_halfMem_blend_pmov_all
  simp only [Bool.and_eq_true] at h
  have h2 := List.all_eq_true.mp h.1.1.1.1.2 op (mem_allSseBlendImmOp op)
  simp only [Bool.and_eq_true] at h2
  exact ⟨roundTrips_of_check h2.1, roundTrips_of_check h2.2⟩

public theorem roundtrip_sseBlendVar (op : SseBlendVarOp) :
    let m0 : MemAddr := { base := some .rdi, disp := 0x10#64 }
    RoundTrips (.sseBlendVar op .xmm7 (.xmm .xmm12)) ∧
    RoundTrips (.sseBlendVar op .xmm15 (.mem m0)) := by
  have h := check_sseLane_halfMem_blend_pmov_all
  simp only [Bool.and_eq_true] at h
  have h2 := List.all_eq_true.mp h.1.1.1.2 op (mem_allSseBlendVarOp op)
  simp only [Bool.and_eq_true] at h2
  exact ⟨roundTrips_of_check h2.1, roundTrips_of_check h2.2⟩

public theorem roundtrip_ssePmovExt (op : SsePmovExtOp) :
    let m0 : MemAddr := { base := some .rdi, disp := 0x10#64 }
    RoundTrips (.ssePmovExt op .xmm2 (.xmm .xmm9)) ∧
    RoundTrips (.ssePmovExt op .xmm11 (.mem m0)) := by
  have h := check_sseLane_halfMem_blend_pmov_all
  simp only [Bool.and_eq_true] at h
  have h2 := List.all_eq_true.mp h.1.1.2 op (mem_allSsePmovExtOp op)
  simp only [Bool.and_eq_true] at h2
  exact ⟨roundTrips_of_check h2.1, roundTrips_of_check h2.2⟩

public theorem roundtrip_movnt128 (k : Movnt128Kind) :
    let m0 : MemAddr := { base := some .rdi, disp := 0x10#64 }
    RoundTrips (.movnt128 k m0 .xmm10) := by
  have h := check_sseLane_halfMem_blend_pmov_all
  simp only [Bool.and_eq_true] at h
  exact roundTrips_of_check (List.all_eq_true.mp h.1.2 k (mem_allMovnt128Kind k))

public theorem roundtrip_pcmpStr (k : PcmpStrKind) :
    let m0 : MemAddr := { base := some .rdi, disp := 0x10#64 }
    RoundTrips (.pcmpStr k .xmm1 (.xmm .xmm14) 0x08#8) ∧
    RoundTrips (.pcmpStr k .xmm12 (.mem m0) 0x4C#8) := by
  have h := check_sseLane_halfMem_blend_pmov_all
  simp only [Bool.and_eq_true] at h
  have h2 := List.all_eq_true.mp h.2 k (mem_allPcmpStrKind k)
  simp only [Bool.and_eq_true] at h2
  exact ⟨roundTrips_of_check h2.1, roundTrips_of_check h2.2⟩

private theorem check_pinsr_pextr_crc32_all :
    let m0 : MemAddr := { base := some .rdi, disp := 0x10#64 }
    (allSseElemWidth.all fun w =>
      roundTripsCheck (.pinsr w .xmm9 (.reg .r11) 3#8) &&
      roundTripsCheck (.pinsr w .xmm2 (.mem m0) 1#8) &&
      roundTripsCheck (.pextr w (.reg .r12) .xmm10 3#8) &&
      roundTripsCheck (.pextr w (.mem m0) .xmm3 1#8)) &&
    (allReg64.all fun dst =>
      roundTripsCheck (.crc32 .D32 .B8 dst (.reg8 .cl)) &&
      roundTripsCheck (.crc32 .Q64 .B8 dst (.reg8 .r15b)) &&
      roundTripsCheck (.crc32 .D32 .W16 dst (.reg .r10)) &&
      roundTripsCheck (.crc32 .D32 .D32 dst (.reg .r11)) &&
      roundTripsCheck (.crc32 .Q64 .Q64 dst (.reg .r14)) &&
      roundTripsCheck (.crc32 .D32 .B8 dst (.mem m0)) &&
      roundTripsCheck (.crc32 .D32 .W16 dst (.mem m0)) &&
      roundTripsCheck (.crc32 .D32 .D32 dst (.mem m0)) &&
      roundTripsCheck (.crc32 .Q64 .Q64 dst (.mem m0))) = true := by
  decide +kernel

public theorem roundtrip_pinsr_pextr (w : SseElemWidth) :
    let m0 : MemAddr := { base := some .rdi, disp := 0x10#64 }
    RoundTrips (.pinsr w .xmm9 (.reg .r11) 3#8) ∧
    RoundTrips (.pinsr w .xmm2 (.mem m0) 1#8) ∧
    RoundTrips (.pextr w (.reg .r12) .xmm10 3#8) ∧
    RoundTrips (.pextr w (.mem m0) .xmm3 1#8) := by
  have hAll := Bool.and_eq_true_iff.mp check_pinsr_pextr_crc32_all
  have h := List.all_eq_true.mp hAll.1 w (mem_allSseElemWidth w)
  simp only [Bool.and_eq_true] at h
  exact ⟨roundTrips_of_check h.1.1.1, roundTrips_of_check h.1.1.2,
         roundTrips_of_check h.1.2, roundTrips_of_check h.2⟩

public theorem roundtrip_crc32 (dst : Reg64) :
    let m0 : MemAddr := { base := some .rdi, disp := 0x10#64 }
    RoundTrips (.crc32 .D32 .B8 dst (.reg8 .cl)) ∧
    RoundTrips (.crc32 .Q64 .B8 dst (.reg8 .r15b)) ∧
    RoundTrips (.crc32 .D32 .W16 dst (.reg .r10)) ∧
    RoundTrips (.crc32 .D32 .D32 dst (.reg .r11)) ∧
    RoundTrips (.crc32 .Q64 .Q64 dst (.reg .r14)) ∧
    RoundTrips (.crc32 .D32 .B8 dst (.mem m0)) ∧
    RoundTrips (.crc32 .D32 .W16 dst (.mem m0)) ∧
    RoundTrips (.crc32 .D32 .D32 dst (.mem m0)) ∧
    RoundTrips (.crc32 .Q64 .Q64 dst (.mem m0)) := by
  have hAll := Bool.and_eq_true_iff.mp check_pinsr_pextr_crc32_all
  have h := List.all_eq_true.mp hAll.2 dst (mem_allReg64 dst)
  simp only [Bool.and_eq_true] at h
  exact ⟨roundTrips_of_check h.1.1.1.1.1.1.1.1,
         roundTrips_of_check h.1.1.1.1.1.1.1.2,
         roundTrips_of_check h.1.1.1.1.1.1.2,
         roundTrips_of_check h.1.1.1.1.1.2,
         roundTrips_of_check h.1.1.1.1.2,
         roundTrips_of_check h.1.1.1.2,
         roundTrips_of_check h.1.1.2,
         roundTrips_of_check h.1.2,
         roundTrips_of_check h.2⟩

private theorem check_wave2a_mem_corpus :
    (corpusAddrs.all fun a =>
      roundTripsCheck (.ssePackedIntExt .pshufb .xmm9 (.mem a)) &&
      roundTripsCheck (.ssePackedFp .mul .pd .xmm10 (.mem a)) &&
      roundTripsCheck (.sseCvt .cvtps2pd .xmm11 (.mem a)) &&
      roundTripsCheck (.sseRound .roundps .xmm12 (.mem a) 0x01#8) &&
      roundTripsCheck (.sseHalfMem .movhpsLoad .xmm13 a) &&
      roundTripsCheck (.sseHalfMem .movlpdStore .xmm14 a) &&
      roundTripsCheck (.lddqu .xmm15 a) &&
      roundTripsCheck (.palignr .xmm8 (.mem a) 7#8) &&
      roundTripsCheck (.ptest .xmm9 (.mem a)) &&
      roundTripsCheck (.ssePmovExt .zxWD .xmm10 (.mem a)) &&
      roundTripsCheck (.insertps .xmm11 (.mem a) 0x31#8) &&
      roundTripsCheck (.extractps (.mem a) .xmm12 2#8) &&
      roundTripsCheck (.pextrw41 (.mem a) .xmm13 4#8) &&
      roundTripsCheck (.movnti .D32 a .r8) &&
      roundTripsCheck (.movnti .Q64 a .r9) &&
      roundTripsCheck (.movnt128 .ntdq a .xmm14) &&
      roundTripsCheck (.movntdqa .xmm15 a) &&
      roundTripsCheck (.pcmpStr .istri .xmm10 (.mem a) 0x00#8)) = true := by
  decide +kernel

public theorem roundtrip_wave2a_mem_corpus :
    ∀ a ∈ corpusAddrs,
      RoundTrips (.ssePackedIntExt .pshufb .xmm9 (.mem a)) ∧
      RoundTrips (.ssePackedFp .mul .pd .xmm10 (.mem a)) ∧
      RoundTrips (.sseCvt .cvtps2pd .xmm11 (.mem a)) ∧
      RoundTrips (.sseRound .roundps .xmm12 (.mem a) 0x01#8) ∧
      RoundTrips (.sseHalfMem .movhpsLoad .xmm13 a) ∧
      RoundTrips (.sseHalfMem .movlpdStore .xmm14 a) ∧
      RoundTrips (.lddqu .xmm15 a) ∧
      RoundTrips (.palignr .xmm8 (.mem a) 7#8) ∧
      RoundTrips (.ptest .xmm9 (.mem a)) ∧
      RoundTrips (.ssePmovExt .zxWD .xmm10 (.mem a)) ∧
      RoundTrips (.insertps .xmm11 (.mem a) 0x31#8) ∧
      RoundTrips (.extractps (.mem a) .xmm12 2#8) ∧
      RoundTrips (.pextrw41 (.mem a) .xmm13 4#8) ∧
      RoundTrips (.movnti .D32 a .r8) ∧
      RoundTrips (.movnti .Q64 a .r9) ∧
      RoundTrips (.movnt128 .ntdq a .xmm14) ∧
      RoundTrips (.movntdqa .xmm15 a) ∧
      RoundTrips (.pcmpStr .istri .xmm10 (.mem a) 0x00#8) := by
  intro a ha
  have h := List.all_eq_true.mp check_wave2a_mem_corpus a ha
  simp only [Bool.and_eq_true] at h
  exact ⟨roundTrips_of_check h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1,
         roundTrips_of_check h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
         roundTrips_of_check h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
         roundTrips_of_check h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
         roundTrips_of_check h.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
         roundTrips_of_check h.1.1.1.1.1.1.1.1.1.1.1.1.2,
         roundTrips_of_check h.1.1.1.1.1.1.1.1.1.1.1.2,
         roundTrips_of_check h.1.1.1.1.1.1.1.1.1.1.2,
         roundTrips_of_check h.1.1.1.1.1.1.1.1.1.2,
         roundTrips_of_check h.1.1.1.1.1.1.1.1.2,
         roundTrips_of_check h.1.1.1.1.1.1.1.2,
         roundTrips_of_check h.1.1.1.1.1.1.2,
         roundTrips_of_check h.1.1.1.1.1.2,
         roundTrips_of_check h.1.1.1.1.2,
         roundTrips_of_check h.1.1.1.2,
         roundTrips_of_check h.1.1.2,
         roundTrips_of_check h.1.2,
         roundTrips_of_check h.2⟩

/-- Illegal prefix / ModR/M combinations for Wave 2A instructions fail closed (`decode = none`). -/
public theorem decode_rejects_illegal_wave2a :
    -- LOCK prefix on SSE 0F / 0F 38 / 0F 3A -> #UD
    decode [0xF0#8, 0x0F#8, 0x58#8, 0xC1#8] = none ∧
    decode [0xF0#8, 0x66#8, 0x0F#8, 0x38#8, 0x00#8, 0xC1#8] = none ∧
    decode [0xF0#8, 0x66#8, 0x0F#8, 0x3A#8, 0x0F#8, 0xC1#8, 0x04#8] = none ∧
    decode [0xF0#8, 0xF2#8, 0x0F#8, 0x38#8, 0xF1#8, 0xC1#8] = none ∧
    -- Missing/wrong mandatory prefix on 0F 38 / 0F 3A (no 66, or F2/F3 instead of 66) -> #UD
    decode [0x0F#8, 0x38#8, 0x00#8, 0xC1#8] = none ∧
    decode [0xF3#8, 0x0F#8, 0x38#8, 0x17#8, 0xC1#8] = none ∧
    decode [0x0F#8, 0x3A#8, 0x0F#8, 0xC1#8, 0x04#8] = none ∧
    decode [0xF2#8, 0x0F#8, 0x3A#8, 0x63#8, 0xC1#8, 0x00#8] = none ∧
    -- Register operand (mod=11) on memory-only Wave 2A instructions -> #UD
    decode [0x66#8, 0x0F#8, 0x12#8, 0xC1#8] = none ∧  -- MOVLPD load reg
    decode [0x0F#8, 0x13#8, 0xC1#8] = none ∧          -- MOVLPS store reg
    decode [0x66#8, 0x0F#8, 0x16#8, 0xC1#8] = none ∧  -- MOVHPD load reg
    decode [0x66#8, 0x0F#8, 0x17#8, 0xC1#8] = none ∧  -- MOVHPD store reg
    decode [0x0F#8, 0x2B#8, 0xC1#8] = none ∧          -- MOVNTPS reg
    decode [0x66#8, 0x0F#8, 0x2B#8, 0xC1#8] = none ∧  -- MOVNTPD reg
    decode [0x66#8, 0x0F#8, 0xE7#8, 0xC1#8] = none ∧  -- MOVNTDQ reg
    decode [0x0F#8, 0xC3#8, 0xC1#8] = none ∧          -- MOVNTI reg
    decode [0xF2#8, 0x0F#8, 0xF0#8, 0xC1#8] = none ∧  -- LDDQU reg
    decode [0x66#8, 0x0F#8, 0x38#8, 0x2A#8, 0xC1#8] = none ∧ -- MOVNTDQA reg
    -- Memory operand (mod!=11) or F2/F3 prefix on MOVMSKPS/MOVMSKPD -> #UD
    decode [0x0F#8, 0x50#8, 0x07#8] = none ∧
    decode [0x66#8, 0x0F#8, 0x50#8, 0x07#8] = none ∧
    decode [0xF3#8, 0x0F#8, 0x50#8, 0xC1#8] = none ∧
    -- Invalid prefix on MOVNTI (66/F2/F3), CVTDQ2PS/CVTPS2DQ (F2), CVTDQ2PD/CVTPD2DQ (NP) -> #UD
    decode [0x66#8, 0x0F#8, 0xC3#8, 0x07#8] = none ∧
    decode [0xF2#8, 0x0F#8, 0x5B#8, 0xC1#8] = none ∧
    decode [0x0F#8, 0xE6#8, 0xC1#8] = none := by
  decide +kernel

/-- Invalid operand sizes or operand forms on Wave 2A instructions fail closed in `encode`. -/
public theorem encode_rejects_invalid_wave2a :
    let m0 : MemAddr := { base := some .rdi }
    encode (.sseFpLane .movhlps .xmm0 (.mem m0)) = none ∧
    encode (.sseFpLane .movlhps .xmm1 (.mem m0)) = none ∧
    encode (.movnti .B8 m0 .rax) = none ∧
    encode (.movnti .W16 m0 .rax) = none ∧
    encode (.crc32 .B8 .B8 .rax (.reg8 .cl)) = none ∧
    encode (.crc32 .W16 .W16 .rax (.reg .rbx)) = none ∧
    encode (.crc32 .Q64 .W16 .rax (.reg .rbx)) = none ∧
    encode (.crc32 .Q64 .D32 .rax (.reg .rbx)) = none ∧
    encode (.crc32 .D32 .Q64 .rax (.reg .rbx)) = none ∧
    encode (.crc32 .Q64 .B8 .rax (.reg8 .ah)) = none ∧
    encode (.pinsr .b8 .xmm0 (.reg8 .al) 0#8) = none ∧
    encode (.pextr .b8 (.reg8 .al) .xmm0 0#8) = none ∧
    encode (.pextrw41 (.reg8 .al) .xmm0 0#8) = none ∧
    encode (.extractps (.reg8 .al) .xmm0 0#8) = none := by
  decide +kernel

/-! ## Wave 2B: AVX / AVX2 (128/256-bit VEX), VZEROUPPER/VZEROALL, F16C, & FMA3 -/

private def allVexWidth : List VexWidth := [.w128, .w256]

private def allVexTestKind : List VexTestKind := [.vptest, .vtestps, .vtestpd]

private def allVexMovmskKind : List VexMovmskKind := [.vpmovmskb, .vmovmskps, .vmovmskpd]

private def allVexVarShiftOp : List VexVarShiftOp :=
  [.vpsllvd, .vpsllvq, .vpsrlvd, .vpsrlvq, .vpsravd]

private def allVexBlendImmOp : List VexBlendImmOp :=
  [.vpblendw, .vpblendd, .vblendps, .vblendpd]

private def allVexBlendVarOp : List VexBlendVarOp :=
  [.vpblendvb, .vblendvps, .vblendvpd]

private def allVexMaskmovKind : List VexMaskmovKind := [.ps, .pd, .d, .q]

private def allVexScalarCvtOp : List VexScalarCvtOp := [.cvtss2sd, .cvtsd2ss]

private def allFmaKind : List FmaKind :=
  [.fmadd, .fmsub, .fnmadd, .fnmsub, .fmaddsub, .fmsubadd]

private def allFmaOrder : List FmaOrder := [.o132, .o213, .o231]

private def allFmaShape : List FmaShape :=
  [.ss, .sd, .ps128, .pd128, .ps256, .pd256]

private def allSseElemSize : List SseElemSize := [.b8, .w16, .d32, .q64]

private theorem mem_allVexWidth (w : VexWidth) : w ∈ allVexWidth := by
  cases w <;> simp [allVexWidth]

private theorem mem_allVexTestKind (k : VexTestKind) : k ∈ allVexTestKind := by
  cases k <;> simp [allVexTestKind]

private theorem mem_allVexMovmskKind (k : VexMovmskKind) : k ∈ allVexMovmskKind := by
  cases k <;> simp [allVexMovmskKind]

private theorem mem_allVexVarShiftOp (op : VexVarShiftOp) : op ∈ allVexVarShiftOp := by
  cases op <;> simp [allVexVarShiftOp]

private theorem mem_allVexBlendImmOp (op : VexBlendImmOp) : op ∈ allVexBlendImmOp := by
  cases op <;> simp [allVexBlendImmOp]

private theorem mem_allVexBlendVarOp (op : VexBlendVarOp) : op ∈ allVexBlendVarOp := by
  cases op <;> simp [allVexBlendVarOp]

private theorem mem_allVexMaskmovKind (k : VexMaskmovKind) : k ∈ allVexMaskmovKind := by
  cases k <;> simp [allVexMaskmovKind]

private theorem mem_allVexScalarCvtOp (op : VexScalarCvtOp) : op ∈ allVexScalarCvtOp := by
  cases op <;> simp [allVexScalarCvtOp]

private theorem mem_allFmaKind (k : FmaKind) : k ∈ allFmaKind := by
  cases k <;> simp [allFmaKind]

private theorem mem_allFmaOrder (o : FmaOrder) : o ∈ allFmaOrder := by
  cases o <;> simp [allFmaOrder]

private theorem mem_allFmaShape (sh : FmaShape) : sh ∈ allFmaShape := by
  cases sh <;> simp [allFmaShape]

private theorem mem_allSseElemSize (ew : SseElemSize) : ew ∈ allSseElemSize := by
  cases ew <;> simp [allSseElemSize]

private theorem check_wave2b_moves_misc :
    let m0 : MemAddr := { base := some .rdi, disp := 0x20#64 }
    let m1 : MemAddr := { base := some .r12, index := some (.r13, .s4), disp := 0x40#64 }
    roundTripsCheck .vzeroupper &&
    roundTripsCheck .vzeroall &&
    (allVexWidth.all fun w =>
      ([VexMoveKind.vmovdqa, .vmovdqu, .vmovaps, .vmovups, .vmovapd, .vmovupd].all fun k =>
        roundTripsCheck (.vexMoveLoad w k .xmm3 (.xmm .xmm11)) &&
        roundTripsCheck (.vexMoveLoad w k .xmm14 (.mem m0)) &&
        roundTripsCheck (.vexMoveStore w k m1 .xmm10)) &&
      roundTripsCheck (.vexMoveLoad w .vlddqu .xmm9 (.mem m0)) &&
      roundTripsCheck (.vexMoveLoad w .vmovntdqa .xmm12 (.mem m0)) &&
      roundTripsCheck (.vexMoveStore w .vmovntdq m0 .xmm13) &&
      roundTripsCheck (.vexMoveStore w .vmovntps m0 .xmm6) &&
      roundTripsCheck (.vexMoveStore w .vmovntpd m1 .xmm15)) &&
    roundTripsCheck (.vexMovdToXmm .xmm10 (.reg .r11)) &&
    roundTripsCheck (.vexMovdToXmm .xmm2 (.mem m0)) &&
    roundTripsCheck (.vexMovdFromXmm (.reg .r12) .xmm13) &&
    roundTripsCheck (.vexMovdFromXmm (.mem m0) .xmm4) &&
    roundTripsCheck (.vexMovqToXmm .xmm11 (.reg .r14)) &&
    roundTripsCheck (.vexMovqToXmm .xmm3 (.mem m0)) &&
    roundTripsCheck (.vexMovqFromXmm (.reg .r15) .xmm12) &&
    roundTripsCheck (.vexMovqFromXmm (.mem m0) .xmm5) &&
    roundTripsCheck (.vexMovqXmm .xmm8 (.xmm .xmm9)) &&
    roundTripsCheck (.vexMovqXmm .xmm7 (.mem m0)) &&
    roundTripsCheck (.vexMovqStore m1 .xmm14) &&
    roundTripsCheck (.vexMovScalarLoad false .xmm10 m0) &&
    roundTripsCheck (.vexMovScalarLoad true .xmm11 m1) &&
    roundTripsCheck (.vexMovScalarStore false m0 .xmm12) &&
    roundTripsCheck (.vexMovScalarStore true m1 .xmm13) &&
    roundTripsCheck (.vexMovScalarReg false .xmm1 .xmm9 .xmm14) &&
    roundTripsCheck (.vexMovScalarReg true .xmm15 .xmm2 .xmm8) &&
    ([SseHalfMemOp.movlpsLoad, .movlpdLoad, .movhpsLoad, .movhpdLoad].all fun op =>
      roundTripsCheck (.vexHalfMemLoad op .xmm10 .xmm11 m0)) &&
    ([SseHalfMemOp.movlpsStore, .movlpdStore, .movhpsStore, .movhpdStore].all fun op =>
      roundTripsCheck (.vexHalfMemStore op m1 .xmm12)) = true := by
  decide +kernel

public theorem roundtrip_wave2b_vzero :
    RoundTrips .vzeroupper ∧ RoundTrips .vzeroall := by
  have h := check_wave2b_moves_misc
  simp only [Bool.and_eq_true] at h
  have hv := h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
  exact ⟨roundTrips_of_check hv.1, roundTrips_of_check hv.2⟩

private theorem check_wave2b_bitwise_test_movmsk :
    let m0 : MemAddr := { base := some .rdi, disp := 0x20#64 }
    (allVexWidth.all fun w =>
      ([SseBitOp.andps, .andpd, .andnps, .andnpd, .orps, .orpd, .xorps, .xorpd].all fun op =>
        roundTripsCheck (.vexBitwise w op false .xmm2 .xmm9 (.xmm .xmm14)) &&
        roundTripsCheck (.vexBitwise w op false .xmm13 .xmm4 (.mem m0))) &&
      ([SseBitOp.pand, .pandn, .por, .pxor].all fun op =>
        roundTripsCheck (.vexBitwise w op true .xmm3 .xmm10 (.xmm .xmm15)) &&
        roundTripsCheck (.vexBitwise w op true .xmm12 .xmm5 (.mem m0))) &&
      (allVexTestKind.all fun k =>
        roundTripsCheck (.vexTest w k .xmm6 (.xmm .xmm11)) &&
        roundTripsCheck (.vexTest w k .xmm14 (.mem m0))) &&
      (allVexMovmskKind.all fun k =>
        roundTripsCheck (.vexMovmsk w k .r11 .xmm13))) = true := by
  decide +kernel

public theorem roundtrip_wave2b_test_movmsk (w : VexWidth) (tk : VexTestKind) (mk : VexMovmskKind) :
    let m0 : MemAddr := { base := some .rdi, disp := 0x20#64 }
    RoundTrips (.vexTest w tk .xmm6 (.xmm .xmm11)) ∧
    RoundTrips (.vexTest w tk .xmm14 (.mem m0)) ∧
    RoundTrips (.vexMovmsk w mk .r11 .xmm13) := by
  have hw := List.all_eq_true.mp check_wave2b_bitwise_test_movmsk w (mem_allVexWidth w)
  simp only [Bool.and_eq_true] at hw
  have ht := List.all_eq_true.mp hw.1.2 tk (mem_allVexTestKind tk)
  simp only [Bool.and_eq_true] at ht
  have hm := List.all_eq_true.mp hw.2 mk (mem_allVexMovmskKind mk)
  exact ⟨roundTrips_of_check ht.1, roundTrips_of_check ht.2, roundTrips_of_check hm⟩

private theorem check_wave2b_packed_int_all :
    let m0 : MemAddr := { base := some .rdi, disp := 0x20#64 }
    let packedIntOps : List SsePackedIntOp :=
      [.padd .b8, .padd .w16, .padd .d32, .padd .q64,
       .psub .b8, .psub .w16, .psub .d32, .psub .q64,
       .pcmpeq .b8, .pcmpeq .w16, .pcmpeq .d32,
       .pcmpgt .b8, .pcmpgt .w16, .pcmpgt .d32,
       .punpckl .b8, .punpckl .w16, .punpckl .d32, .punpckl .q64,
       .punpckh .b8, .punpckh .w16, .punpckh .d32, .punpckh .q64,
       .pminub, .pmaxub, .pavgb]
    (allVexWidth.all fun w =>
      (packedIntOps.all fun op =>
        roundTripsCheck (.vexPackedInt w op .xmm2 .xmm9 (.xmm .xmm14)) &&
        roundTripsCheck (.vexPackedInt w op .xmm13 .xmm4 (.mem m0))) &&
      (allSsePackedIntExtOp.all fun op =>
        let s1 : XmmReg := match op with | .pabsb | .pabsw | .pabsd => .xmm0 | _ => .xmm10
        roundTripsCheck (.vexPackedIntExt w op .xmm3 s1 (.xmm .xmm15)) &&
        roundTripsCheck (.vexPackedIntExt w op .xmm12 s1 (.mem m0)))) = true := by
  decide +kernel

public theorem roundtrip_wave2b_packedIntExt (w : VexWidth) (op : SsePackedIntExtOp) :
    let m0 : MemAddr := { base := some .rdi, disp := 0x20#64 }
    let s1 : XmmReg := match op with | .pabsb | .pabsw | .pabsd => .xmm0 | _ => .xmm10
    RoundTrips (.vexPackedIntExt w op .xmm3 s1 (.xmm .xmm15)) ∧
    RoundTrips (.vexPackedIntExt w op .xmm12 s1 (.mem m0)) := by
  have hw := List.all_eq_true.mp check_wave2b_packed_int_all w (mem_allVexWidth w)
  simp only [Bool.and_eq_true] at hw
  have h := List.all_eq_true.mp hw.2 op (mem_allSsePackedIntExtOp op)
  simp only [Bool.and_eq_true] at h
  exact ⟨roundTrips_of_check h.1, roundTrips_of_check h.2⟩

private theorem check_wave2b_shuf_shift_blend_pmov_elem :
    let m0 : MemAddr := { base := some .rsi, disp := 0x20#64 }
    let shiftImmOps : List SseShiftOp :=
      [.psrl .w16, .psra .w16, .psll .w16,
       .psrl .d32, .psra .d32, .psll .d32,
       .psrl .q64, .psll .q64, .psrldq, .pslldq]
    let shiftRegOps : List SseShiftOp :=
      [.psrl .w16, .psrl .d32, .psrl .q64,
       .psra .w16, .psra .d32,
       .psll .w16, .psll .d32, .psll .q64]
    (allVexWidth.all fun w =>
      ([SseShuffleOp.pshufd, .pshuflw, .pshufhw].all fun op =>
        roundTripsCheck (.vexShuffle w op .xmm2 (.xmm .xmm11) 0xE4#8) &&
        roundTripsCheck (.vexShuffle w op .xmm13 (.mem m0) 0x1B#8)) &&
      (shiftImmOps.all fun op =>
        roundTripsCheck (.vexShiftImm w op .xmm10 .xmm14 5#8)) &&
      (shiftRegOps.all fun op =>
        roundTripsCheck (.vexShiftReg w op .xmm3 .xmm9 (.xmm .xmm12)) &&
        roundTripsCheck (.vexShiftReg w op .xmm15 .xmm4 (.mem m0))) &&
      (allVexVarShiftOp.all fun op =>
        roundTripsCheck (.vexVarShift w op .xmm5 .xmm10 (.xmm .xmm13)) &&
        roundTripsCheck (.vexVarShift w op .xmm14 .xmm6 (.mem m0))) &&
      roundTripsCheck (.vexPalignr w .xmm7 .xmm11 (.xmm .xmm15) 9#8) &&
      roundTripsCheck (.vexPalignr w .xmm12 .xmm2 (.mem m0) 3#8) &&
      (allVexBlendImmOp.all fun op =>
        roundTripsCheck (.vexBlendImm w op .xmm4 .xmm9 (.xmm .xmm14) 0xA5#8) &&
        roundTripsCheck (.vexBlendImm w op .xmm13 .xmm3 (.mem m0) 0x5A#8)) &&
      (allVexBlendVarOp.all fun op =>
        roundTripsCheck (.vexBlendVar w op .xmm5 .xmm10 (.xmm .xmm15) .xmm12) &&
        roundTripsCheck (.vexBlendVar w op .xmm14 .xmm6 (.mem m0) .xmm11)) &&
      (allSsePmovExtOp.all fun op =>
        roundTripsCheck (.vexPmovExt w op .xmm2 (.xmm .xmm9)) &&
        roundTripsCheck (.vexPmovExt w op .xmm11 (.mem m0)))) &&
    (allSseElemSize.all fun ew =>
      roundTripsCheck (.vexPinsr ew .xmm10 .xmm11 (.reg .r12) 2#8) &&
      roundTripsCheck (.vexPinsr ew .xmm3 .xmm8 (.mem m0) 1#8) &&
      roundTripsCheck (.vexPextr ew (.reg .r13) .xmm14 2#8) &&
      roundTripsCheck (.vexPextr ew (.mem m0) .xmm4 1#8)) &&
    roundTripsCheck (.vexInsertps .xmm10 .xmm11 (.xmm .xmm12) 0x62#8) &&
    roundTripsCheck (.vexInsertps .xmm2 .xmm9 (.mem m0) 0x14#8) &&
    roundTripsCheck (.vexExtractps (.reg .r14) .xmm13 3#8) &&
    roundTripsCheck (.vexExtractps (.mem m0) .xmm5 2#8) = true := by
  decide +kernel

public theorem roundtrip_wave2b_varShift_blend_elem (w : VexWidth) (vs : VexVarShiftOp)
    (bi : VexBlendImmOp) (bv : VexBlendVarOp) (ew : SseElemSize) :
    RoundTrips (.vexVarShift w vs .xmm5 .xmm10 (.xmm .xmm13)) ∧
    RoundTrips (.vexBlendImm w bi .xmm4 .xmm9 (.xmm .xmm14) 0xA5#8) ∧
    RoundTrips (.vexBlendVar w bv .xmm5 .xmm10 (.xmm .xmm15) .xmm12) ∧
    RoundTrips (.vexPinsr ew .xmm10 .xmm11 (.reg .r12) 2#8) ∧
    RoundTrips (.vexPextr ew (.reg .r13) .xmm14 2#8) := by
  have h := check_wave2b_shuf_shift_blend_pmov_elem
  simp only [Bool.and_eq_true] at h
  have hw := List.all_eq_true.mp h.1.1.1.1.1 w (mem_allVexWidth w)
  simp only [Bool.and_eq_true] at hw
  have hvs := List.all_eq_true.mp hw.1.1.1.1.1.2 vs (mem_allVexVarShiftOp vs)
  have hbi := List.all_eq_true.mp hw.1.1.2 bi (mem_allVexBlendImmOp bi)
  have hbv := List.all_eq_true.mp hw.1.2 bv (mem_allVexBlendVarOp bv)
  have hew := List.all_eq_true.mp h.1.1.1.1.2 ew (mem_allSseElemSize ew)
  simp only [Bool.and_eq_true] at hvs hbi hbv hew
  exact ⟨roundTrips_of_check hvs.1, roundTrips_of_check hbi.1, roundTrips_of_check hbv.1,
         roundTrips_of_check hew.1.1.1, roundTrips_of_check hew.1.2⟩

private theorem check_wave2b_bcast_perm_lane_maskmov :
    let m0 : MemAddr := { base := some .rdi, disp := 0x20#64 }
    let m1 : MemAddr := { base := some .r14, disp := 0x40#64 }
    -- Broadcasts (128/256 reg & mem)
    (allVexWidth.all fun w =>
      ([VexBroadcastOp.vbroadcastss, .vpbroadcastb, .vpbroadcastw, .vpbroadcastd, .vpbroadcastq].all
        fun op =>
          roundTripsCheck (.vexBroadcast w op .xmm9 (.xmm .xmm12)) &&
          roundTripsCheck (.vexBroadcast w op .xmm14 (.mem m0)))) &&
    roundTripsCheck (.vexBroadcast .w256 .vbroadcastsd .xmm10 (.xmm .xmm13)) &&
    roundTripsCheck (.vexBroadcast .w256 .vbroadcastsd .xmm11 (.mem m0)) &&
    roundTripsCheck (.vexBroadcast .w256 .vbroadcastf128 .xmm12 (.mem m0)) &&
    roundTripsCheck (.vexBroadcast .w256 .vbroadcasti128 .xmm15 (.mem m1)) &&
    -- 128-bit lane insert / extract / perm2x128
    ([false, true].all fun isInt =>
      roundTripsCheck (.vexInsert128 isInt .xmm9 .xmm10 (.xmm .xmm11) 1#8) &&
      roundTripsCheck (.vexInsert128 isInt .xmm12 .xmm3 (.mem m0) 0#8) &&
      roundTripsCheck (.vexExtract128 isInt (.xmm .xmm13) .xmm14 1#8) &&
      roundTripsCheck (.vexExtract128 isInt (.mem m1) .xmm15 0#8) &&
      roundTripsCheck (.vexPerm2x128 isInt .xmm8 .xmm9 (.xmm .xmm10) 0x31#8) &&
      roundTripsCheck (.vexPerm2x128 isInt .xmm11 .xmm2 (.mem m0) 0x20#8)) &&
    -- Permutes
    roundTripsCheck (.vexPerm .w256 .vpermd .xmm9 .xmm10 (.xmm .xmm11) 0#8) &&
    roundTripsCheck (.vexPerm .w256 .vpermd .xmm12 .xmm3 (.mem m0) 0#8) &&
    roundTripsCheck (.vexPerm .w256 .vpermps .xmm13 .xmm14 (.xmm .xmm15) 0#8) &&
    roundTripsCheck (.vexPerm .w256 .vpermps .xmm4 .xmm9 (.mem m0) 0#8) &&
    roundTripsCheck (.vexPerm .w256 .vpermq .xmm10 .xmm0 (.xmm .xmm12) 0x4E#8) &&
    roundTripsCheck (.vexPerm .w256 .vpermq .xmm11 .xmm0 (.mem m0) 0xE4#8) &&
    roundTripsCheck (.vexPerm .w256 .vpermpd .xmm14 .xmm0 (.xmm .xmm15) 0x1B#8) &&
    roundTripsCheck (.vexPerm .w256 .vpermpd .xmm5 .xmm0 (.mem m0) 0xB1#8) &&
    (allVexWidth.all fun w =>
      roundTripsCheck (.vexPerm w .vpermilpsImm .xmm9 .xmm0 (.xmm .xmm11) 0x1B#8) &&
      roundTripsCheck (.vexPerm w .vpermilpsImm .xmm12 .xmm0 (.mem m0) 0xE4#8) &&
      roundTripsCheck (.vexPerm w .vpermilpdImm .xmm13 .xmm0 (.xmm .xmm14) 0x05#8) &&
      roundTripsCheck (.vexPerm w .vpermilpdImm .xmm15 .xmm0 (.mem m0) 0x03#8) &&
      roundTripsCheck (.vexPerm w .vpermilpsVar .xmm2 .xmm10 (.xmm .xmm12) 0#8) &&
      roundTripsCheck (.vexPerm w .vpermilpsVar .xmm11 .xmm4 (.mem m0) 0#8) &&
      roundTripsCheck (.vexPerm w .vpermilpdVar .xmm3 .xmm13 (.xmm .xmm15) 0#8) &&
      roundTripsCheck (.vexPerm w .vpermilpdVar .xmm14 .xmm5 (.mem m0) 0#8) &&
      -- FP shuffle & lane ops
      roundTripsCheck (.vexShufFp w false .xmm9 .xmm10 (.xmm .xmm11) 0x4E#8) &&
      roundTripsCheck (.vexShufFp w true .xmm12 .xmm13 (.mem m0) 0x05#8) &&
      ([SseFpLaneOp.unpcklps, .unpckhps, .unpcklpd, .unpckhpd].all fun op =>
        roundTripsCheck (.vexFpLane w op .xmm8 .xmm9 (.xmm .xmm10)) &&
        roundTripsCheck (.vexFpLane w op .xmm11 .xmm2 (.mem m0))) &&
      ([SseFpLaneOp.movshdup, .movsldup, .movddup].all fun op =>
        roundTripsCheck (.vexFpLane w op .xmm12 .xmm0 (.xmm .xmm14)) &&
        roundTripsCheck (.vexFpLane w op .xmm15 .xmm0 (.mem m0))) &&
      -- Conditional masked loads & stores
      (allVexMaskmovKind.all fun k =>
        roundTripsCheck (.vexMaskmovLoad w k .xmm9 .xmm10 m0) &&
        roundTripsCheck (.vexMaskmovStore w k m1 .xmm11 .xmm12))) &&
    roundTripsCheck (.vexFpLane .w128 .movhlps .xmm9 .xmm10 (.xmm .xmm11)) &&
    roundTripsCheck (.vexFpLane .w128 .movlhps .xmm12 .xmm13 (.xmm .xmm14)) = true := by
  decide +kernel

public theorem roundtrip_wave2b_maskmov (w : VexWidth) (k : VexMaskmovKind) :
    let m0 : MemAddr := { base := some .rdi, disp := 0x20#64 }
    let m1 : MemAddr := { base := some .r14, disp := 0x40#64 }
    RoundTrips (.vexMaskmovLoad w k .xmm9 .xmm10 m0) ∧
    RoundTrips (.vexMaskmovStore w k m1 .xmm11 .xmm12) := by
  have h := check_wave2b_bcast_perm_lane_maskmov
  simp only [Bool.and_eq_true] at h
  have hw := List.all_eq_true.mp h.1.1.2 w (mem_allVexWidth w)
  simp only [Bool.and_eq_true] at hw
  have hk := List.all_eq_true.mp hw.2 k (mem_allVexMaskmovKind k)
  simp only [Bool.and_eq_true] at hk
  exact ⟨roundTrips_of_check hk.1, roundTrips_of_check hk.2⟩

private theorem check_wave2b_fp_f16c_fma :
    let m0 : MemAddr := { base := some .rdi, disp := 0x20#64 }
    -- Scalar & packed VEX FP, VCMP, VUCOMI/VCOMI, conversions, VROUND, F16C
    (allSsePackedFpOp.all fun op =>
      roundTripsCheck (.vexScalarFp op false .xmm2 .xmm9 (.xmm .xmm14)) &&
      roundTripsCheck (.vexScalarFp op true .xmm13 .xmm4 (.mem m0))) &&
    roundTripsCheck (.vexScalarFpCmp false .xmm3 .xmm10 (.xmm .xmm15) 0x11#8) &&
    roundTripsCheck (.vexScalarFpCmp true .xmm12 .xmm5 (.mem m0) 0x0E#8) &&
    ([false, true].all fun isSd =>
      [false, true].all fun isComi =>
        roundTripsCheck (.vexUcomi isSd isComi .xmm9 (.xmm .xmm14)) &&
        roundTripsCheck (.vexUcomi isSd isComi .xmm15 (.mem m0))) &&
    (allVexScalarCvtOp.all fun op =>
      roundTripsCheck (.vexScalarCvt op .xmm10 .xmm11 (.xmm .xmm12)) &&
      roundTripsCheck (.vexScalarCvt op .xmm13 .xmm2 (.mem m0))) &&
    ([false, true].all fun isSd =>
      [false, true].all fun trunc =>
        [OpSize.D32, .Q64].all fun sz =>
          roundTripsCheck (.vexCvtFpToGp isSd trunc sz .r11 (.xmm .xmm14)) &&
          roundTripsCheck (.vexCvtFpToGp isSd trunc sz .r12 (.mem m0))) &&
    ([false, true].all fun isSd =>
      [OpSize.D32, .Q64].all fun sz =>
        roundTripsCheck (.vexCvtGpToFp isSd sz .xmm10 .xmm11 (.reg .r13)) &&
        roundTripsCheck (.vexCvtGpToFp isSd sz .xmm14 .xmm3 (.mem m0))) &&
    (allVexWidth.all fun w =>
      (allSsePackedFpOp.all fun op => allSsePackedFpWidth.all fun fpW =>
        let s1 : XmmReg := match op with | .sqrt => .xmm0 | _ => .xmm10
        roundTripsCheck (.vexPackedFp w op fpW .xmm2 s1 (.xmm .xmm11)) &&
        roundTripsCheck (.vexPackedFp w op fpW .xmm14 s1 (.mem m0))) &&
      (allSsePackedFpWidth.all fun fpW =>
        roundTripsCheck (.vexPackedFpCmp w fpW .xmm3 .xmm9 (.xmm .xmm12) 0x1D#8) &&
        roundTripsCheck (.vexPackedFpCmp w fpW .xmm15 .xmm4 (.mem m0) 0x05#8)) &&
      (allSseCvtOp.all fun op =>
        roundTripsCheck (.vexCvt w op .xmm8 (.xmm .xmm13)) &&
        roundTripsCheck (.vexCvt w op .xmm14 (.mem m0))) &&
      roundTripsCheck (.vexRound w .roundps .xmm9 .xmm0 (.xmm .xmm11) 0x08#8) &&
      roundTripsCheck (.vexRound w .roundpd .xmm12 .xmm0 (.mem m0) 0x02#8) &&
      -- F16C
      roundTripsCheck (.vcvtph2ps w .xmm10 (.xmm .xmm13)) &&
      roundTripsCheck (.vcvtph2ps w .xmm14 (.mem m0)) &&
      roundTripsCheck (.vcvtps2ph w (.xmm .xmm11) .xmm15 0x00#8) &&
      roundTripsCheck (.vcvtps2ph w (.mem m0) .xmm9 0x04#8)) &&
    roundTripsCheck (.vexRound .w128 .roundss .xmm10 .xmm11 (.xmm .xmm12) 0x09#8) &&
    roundTripsCheck (.vexRound .w128 .roundsd .xmm13 .xmm14 (.mem m0) 0x01#8) &&
    -- FMA3: every valid (FmaKind × FmaOrder × FmaShape) combination
    (allFmaKind.all fun k => allFmaOrder.all fun o => allFmaShape.all fun sh =>
      let isScalar := sh == .ss || sh == .sd
      if isScalar && (k == .fmaddsub || k == .fmsubadd) then true
      else
        roundTripsCheck (.vexFma k o sh .xmm9 .xmm10 (.xmm .xmm11)) &&
        roundTripsCheck (.vexFma k o sh .xmm12 .xmm3 (.mem m0))) = true := by
  decide +kernel

public theorem roundtrip_wave2b_fma3 (k : FmaKind) (o : FmaOrder) (sh : FmaShape)
    (hValid : !((sh == .ss || sh == .sd) && (k == .fmaddsub || k == .fmsubadd))) :
    let m0 : MemAddr := { base := some .rdi, disp := 0x20#64 }
    RoundTrips (.vexFma k o sh .xmm9 .xmm10 (.xmm .xmm11)) ∧
    RoundTrips (.vexFma k o sh .xmm12 .xmm3 (.mem m0)) := by
  have h := check_wave2b_fp_f16c_fma
  simp only [Bool.and_eq_true] at h
  have hf := List.all_eq_true.mp h.2 k (mem_allFmaKind k)
  have hf := List.all_eq_true.mp hf o (mem_allFmaOrder o)
  have hf := List.all_eq_true.mp hf sh (mem_allFmaShape sh)
  have hcond : ¬ ((sh == .ss || sh == .sd) = true ∧ (k == .fmaddsub || k == .fmsubadd) = true) := by
    rintro ⟨h1, h2⟩
    simp [h1, h2] at hValid
  simp only [hcond, ↓reduceIte, Bool.and_eq_true] at hf
  exact ⟨roundTrips_of_check hf.1, roundTrips_of_check hf.2⟩

/-- 2-byte (`0xC5`) and 3-byte (`0xC4`) VEX prefixes decode identically across map-`0F` AVX/AVX2
    instructions (128-bit and 256-bit, register and memory operands). -/
public theorem decode_vex2_matches_vex3 :
    let m0 : MemAddr := { base := some .rdi, disp := 0x10#64 }
    let modrmReg := [mkModRM 3#2 2#3 3#3]
    let modrmMem := [mkModRM 1#2 1#3 7#3, 0x10#8]
    -- VZEROUPPER / VZEROALL via C5 vs C4
    (assembleVex2 .none false false 0#4 false 0#2 0x77#8 [] [] >>= decode) =
      some (.vzeroupper, 3) ∧
    (assembleVex2 .none false false 0#4 true 0#2 0x77#8 [] [] >>= decode) =
      some (.vzeroall, 3) ∧
    -- 256-bit VPADDD ymm10, ymm5, ymm3 via C5 (R=1 -> xmm10, vvvv=5, L=1, pp=1)
    (assembleVex2 .none false true 5#4 true 1#2 0xFE#8 modrmReg [] >>= decode) =
      some (.vexPackedInt .w256 (.padd .d32) .xmm10 .xmm5 (.xmm .xmm3), 4) ∧
    -- 256-bit VADDPS ymm1, ymm4, [rdi+0x10] via C5
    (assembleVex2 .none false false 4#4 true 0#2 0x58#8 modrmMem [] >>= decode) =
      some (.vexPackedFp .w256 .add .ps .xmm1 .xmm4 (.mem m0), 5) ∧
    -- 128-bit VXORPD xmm2, xmm6, xmm3 via C5
    (assembleVex2 .none false false 6#4 false 1#2 0x57#8 modrmReg [] >>= decode) =
      some (.vexBitwise .w128 .xorpd false .xmm2 .xmm6 (.xmm .xmm3), 4) ∧
    -- 256-bit VPSHUFD ymm2, xmm3/ymm3, 0x1B via C5
    (assembleVex2 .none false false 0#4 true 1#2 0x70#8 modrmReg [0x1B#8] >>= decode) =
      some (.vexShuffle .w256 .pshufd .xmm2 (.xmm .xmm3) 0x1B#8, 5) := by
  decide +kernel

private theorem check_wave2b_mem_corpus :
    (corpusAddrs.all fun a =>
      roundTripsCheck (.vexMoveLoad .w256 .vmovdqu .xmm9 (.mem a)) &&
      roundTripsCheck (.vexMoveStore .w256 .vmovaps a .xmm10) &&
      roundTripsCheck (.vexPackedInt .w256 (.padd .d32) .xmm11 .xmm12 (.mem a)) &&
      roundTripsCheck (.vexPackedIntExt .w256 .pshufb .xmm13 .xmm14 (.mem a)) &&
      roundTripsCheck (.vexVarShift .w256 .vpsllvd .xmm8 .xmm9 (.mem a)) &&
      roundTripsCheck (.vexBlendImm .w256 .vpblendd .xmm10 .xmm11 (.mem a) 0xAA#8) &&
      roundTripsCheck (.vexBlendVar .w256 .vpblendvb .xmm12 .xmm13 (.mem a) .xmm15) &&
      roundTripsCheck (.vexBroadcast .w256 .vpbroadcastd .xmm14 (.mem a)) &&
      roundTripsCheck (.vexPerm .w256 .vpermd .xmm15 .xmm8 (.mem a) 0#8) &&
      roundTripsCheck (.vexMaskmovLoad .w256 .d .xmm9 .xmm10 a) &&
      roundTripsCheck (.vexMaskmovStore .w256 .q a .xmm11 .xmm12) &&
      roundTripsCheck (.vcvtph2ps .w256 .xmm13 (.mem a)) &&
      roundTripsCheck (.vcvtps2ph .w256 (.mem a) .xmm14 0x00#8) &&
      roundTripsCheck (.vexFma .fmadd .o213 .pd256 .xmm15 .xmm9 (.mem a))) = true := by
  decide +kernel

public theorem roundtrip_wave2b_mem_corpus :
    ∀ a ∈ corpusAddrs,
      RoundTrips (.vexMoveLoad .w256 .vmovdqu .xmm9 (.mem a)) ∧
      RoundTrips (.vexMoveStore .w256 .vmovaps a .xmm10) ∧
      RoundTrips (.vexPackedInt .w256 (.padd .d32) .xmm11 .xmm12 (.mem a)) ∧
      RoundTrips (.vexPackedIntExt .w256 .pshufb .xmm13 .xmm14 (.mem a)) ∧
      RoundTrips (.vexVarShift .w256 .vpsllvd .xmm8 .xmm9 (.mem a)) ∧
      RoundTrips (.vexBlendImm .w256 .vpblendd .xmm10 .xmm11 (.mem a) 0xAA#8) ∧
      RoundTrips (.vexBlendVar .w256 .vpblendvb .xmm12 .xmm13 (.mem a) .xmm15) ∧
      RoundTrips (.vexBroadcast .w256 .vpbroadcastd .xmm14 (.mem a)) ∧
      RoundTrips (.vexPerm .w256 .vpermd .xmm15 .xmm8 (.mem a) 0#8) ∧
      RoundTrips (.vexMaskmovLoad .w256 .d .xmm9 .xmm10 a) ∧
      RoundTrips (.vexMaskmovStore .w256 .q a .xmm11 .xmm12) ∧
      RoundTrips (.vcvtph2ps .w256 .xmm13 (.mem a)) ∧
      RoundTrips (.vcvtps2ph .w256 (.mem a) .xmm14 0x00#8) ∧
      RoundTrips (.vexFma .fmadd .o213 .pd256 .xmm15 .xmm9 (.mem a)) := by
  intro a ha
  have h := List.all_eq_true.mp check_wave2b_mem_corpus a ha
  simp only [Bool.and_eq_true] at h
  exact ⟨roundTrips_of_check h.1.1.1.1.1.1.1.1.1.1.1.1.1,
         roundTrips_of_check h.1.1.1.1.1.1.1.1.1.1.1.1.2,
         roundTrips_of_check h.1.1.1.1.1.1.1.1.1.1.1.2,
         roundTrips_of_check h.1.1.1.1.1.1.1.1.1.1.2,
         roundTrips_of_check h.1.1.1.1.1.1.1.1.1.2,
         roundTrips_of_check h.1.1.1.1.1.1.1.1.2,
         roundTrips_of_check h.1.1.1.1.1.1.1.2,
         roundTrips_of_check h.1.1.1.1.1.1.2,
         roundTrips_of_check h.1.1.1.1.1.2,
         roundTrips_of_check h.1.1.1.1.2,
         roundTrips_of_check h.1.1.1.2,
         roundTrips_of_check h.1.1.2,
         roundTrips_of_check h.1.2,
         roundTrips_of_check h.2⟩

/-- Illegal VEX prefix / `vvvv` / `L` / `W` / operand-form combinations for Wave 2B instructions
    fail closed (`decode = none`). -/
public theorem decode_rejects_illegal_wave2b :
    -- Preceding REX / 66 / F2 / F3 / LOCK before 2-byte VEX (0xC5) or 3-byte VEX (0xC4) -> #UD
    decode [0x40#8, 0xC5#8, 0xF8#8, 0x77#8] = none ∧
    decode [0x48#8, 0xC4#8, 0xE2#8, 0x7D#8, 0x36#8, 0xC1#8] = none ∧
    decode [0x66#8, 0xC5#8, 0xF8#8, 0x77#8] = none ∧
    decode [0xF2#8, 0xC5#8, 0xF8#8, 0x77#8] = none ∧
    decode [0xF3#8, 0xC5#8, 0xF8#8, 0x77#8] = none ∧
    decode [0xF0#8, 0xC5#8, 0xF8#8, 0x77#8] = none ∧
    decode [0x66#8, 0xC4#8, 0xE2#8, 0x7D#8, 0x36#8, 0xC1#8] = none ∧
    decode [0xF2#8, 0xC4#8, 0xE2#8, 0x7D#8, 0x36#8, 0xC1#8] = none ∧
    decode [0xF3#8, 0xC4#8, 0xE2#8, 0x7D#8, 0x36#8, 0xC1#8] = none ∧
    decode [0xF0#8, 0xC4#8, 0xE2#8, 0x7D#8, 0x36#8, 0xC1#8] = none ∧
    -- Illegal non-zero vvvv (wire vvvv != 1111b) on unary / zero-operand VEX instructions -> #UD
    decode [0xC5#8, 0xF0#8, 0x77#8] = none ∧                           -- VZEROUPPER vvvv=1
    decode [0xC5#8, 0xF4#8, 0x77#8] = none ∧                           -- VZEROALL vvvv=1
    decode [0xC5#8, 0xF1#8, 0x6F#8, 0xC1#8] = none ∧                   -- VMOVDQA vvvv=1
    decode [0xC4#8, 0xE2#8, 0x71#8, 0x17#8, 0xC1#8] = none ∧           -- VPTEST vvvv=1
    decode [0xC4#8, 0xE2#8, 0x71#8, 0x13#8, 0xC1#8] = none ∧           -- VCVTPH2PS vvvv=1
    decode [0xC4#8, 0xE3#8, 0x71#8, 0x1D#8, 0xC1#8, 0x00#8] = none ∧   -- VCVTPS2PH vvvv=1
    decode [0xC4#8, 0xE3#8, 0xF5#8, 0x00#8, 0xC1#8, 0x00#8] = none ∧   -- VPERMQ vvvv=1
    decode [0xC4#8, 0xE3#8, 0x75#8, 0x39#8, 0xC1#8, 0x00#8] = none ∧   -- VEXTRACTI128 vvvv=1
    decode [0xC4#8, 0xE2#8, 0x71#8, 0x18#8, 0xC1#8] = none ∧           -- VBROADCASTSS vvvv=1
    -- Illegal VEX.L = 1 on 128-bit-only VEX instructions -> #UD
    decode [0xC5#8, 0xFD#8, 0x6E#8, 0xC0#8] = none ∧                   -- VMOVD L=1
    decode [0xC5#8, 0xFD#8, 0x7E#8, 0xC0#8] = none ∧                   -- VMOVD store L=1
    decode [0xC5#8, 0xFD#8, 0xD6#8, 0xC1#8] = none ∧                   -- VMOVQ store L=1
    decode [0xC5#8, 0xFC#8, 0x13#8, 0x07#8] = none ∧                   -- VMOVLPS store L=1
    decode [0xC4#8, 0xE3#8, 0x7D#8, 0x20#8, 0xC0#8, 0x00#8] = none ∧   -- VPINSRB L=1
    decode [0xC4#8, 0xE3#8, 0x7D#8, 0x14#8, 0xC0#8, 0x00#8] = none ∧   -- VPEXTRB L=1
    decode [0xC4#8, 0xE3#8, 0x7D#8, 0x21#8, 0xC1#8, 0x00#8] = none ∧   -- VINSERTPS L=1
    decode [0xC4#8, 0xE3#8, 0x7D#8, 0x17#8, 0xC0#8, 0x00#8] = none ∧   -- VEXTRACTPS L=1
    -- Illegal VEX.L = 0 on 256-bit-only VEX instructions -> #UD
    decode [0xC4#8, 0xE2#8, 0x79#8, 0x36#8, 0xC1#8] = none ∧           -- VPERMD L=0
    decode [0xC4#8, 0xE2#8, 0x79#8, 0x16#8, 0xC1#8] = none ∧           -- VPERMPS L=0
    decode [0xC4#8, 0xE3#8, 0xF9#8, 0x00#8, 0xC1#8, 0x00#8] = none ∧   -- VPERMQ L=0
    decode [0xC4#8, 0xE3#8, 0x79#8, 0x38#8, 0xC1#8, 0x00#8] = none ∧   -- VINSERTI128 L=0
    decode [0xC4#8, 0xE3#8, 0x79#8, 0x39#8, 0xC1#8, 0x00#8] = none ∧   -- VEXTRACTI128 L=0
    decode [0xC4#8, 0xE3#8, 0x79#8, 0x46#8, 0xC1#8, 0x00#8] = none ∧   -- VPERM2I128 L=0
    decode [0xC4#8, 0xE2#8, 0x79#8, 0x19#8, 0xC1#8] = none ∧           -- VBROADCASTSD L=0
    decode [0xC4#8, 0xE2#8, 0x79#8, 0x1A#8, 0x07#8] = none ∧           -- VBROADCASTF128 L=0
    -- Register operand on memory-only VEX instructions & memory operand on reg-only -> #UD
    decode [0xC5#8, 0xFB#8, 0xF0#8, 0xC1#8] = none ∧                   -- VLDDQU reg
    decode [0xC4#8, 0xE2#8, 0x79#8, 0x2A#8, 0xC1#8] = none ∧           -- VMOVNTDQA reg
    decode [0xC5#8, 0xF9#8, 0xE7#8, 0xC1#8] = none ∧                   -- VMOVNTDQ reg
    decode [0xC4#8, 0xE2#8, 0x7D#8, 0x1A#8, 0xC1#8] = none ∧           -- VBROADCASTF128 reg
    decode [0xC4#8, 0xE2#8, 0x7D#8, 0x2C#8, 0xC1#8] = none ∧           -- VMASKMOVPS reg
    decode [0xC4#8, 0xE2#8, 0x7D#8, 0x8C#8, 0xC1#8] = none ∧           -- VPMASKMOVD reg
    decode [0xC5#8, 0xF9#8, 0xD7#8, 0x07#8] = none ∧                   -- VPMOVMSKB mem
    -- Illegal W = 1 on W0-only VEX instructions -> #UD
    decode [0xC4#8, 0xE2#8, 0xF9#8, 0x13#8, 0xC1#8] = none ∧           -- VCVTPH2PS W=1
    decode [0xC4#8, 0xE2#8, 0xFD#8, 0x36#8, 0xC1#8] = none ∧           -- VPERMD W=1
    decode [0xC4#8, 0xE2#8, 0xFD#8, 0x46#8, 0xC1#8] = none ∧           -- VPSRAVD W=1
    decode [0xC4#8, 0xE3#8, 0xFD#8, 0x02#8, 0xC1#8, 0x55#8] = none := by -- VPBLENDD W=1
  decide +kernel

/-- Invalid Wave 2B AST operand/width combinations fail closed in `encode`. -/
public theorem encode_rejects_invalid_wave2b :
    let m0 : MemAddr := { base := some .rdi }
    encode (.vexMoveLoad .w128 .vlddqu .xmm0 (.xmm .xmm1)) = none ∧
    encode (.vexMoveLoad .w256 .vmovntdqa .xmm0 (.xmm .xmm1)) = none ∧
    encode (.vexMoveLoad .w128 .vmovntdq .xmm0 (.mem m0)) = none ∧
    encode (.vexMoveStore .w128 .vlddqu m0 .xmm0) = none ∧
    encode (.vexBitwise .w128 .pand false .xmm0 .xmm1 (.xmm .xmm2)) = none ∧
    encode (.vexBitwise .w256 .xorps true .xmm0 .xmm1 (.xmm .xmm2)) = none ∧
    encode (.vexBroadcast .w128 .vbroadcastsd .xmm0 (.mem m0)) = none ∧
    encode (.vexBroadcast .w256 .vbroadcastf128 .xmm0 (.xmm .xmm1)) = none ∧
    encode (.vexBroadcast .w256 .vbroadcasti128 .xmm0 (.xmm .xmm1)) = none ∧
    encode (.vexPerm .w128 .vpermd .xmm0 .xmm1 (.xmm .xmm2) 0#8) = none ∧
    encode (.vexPerm .w128 .vpermq .xmm0 .xmm0 (.xmm .xmm2) 0#8) = none ∧
    encode (.vexFma .fmaddsub .o213 .ss .xmm0 .xmm1 (.xmm .xmm2)) = none ∧
    encode (.vexFma .fmsubadd .o132 .sd .xmm0 .xmm1 (.xmm .xmm2)) = none ∧
    encode (.vexCvtFpToGp false false .W16 .rax (.xmm .xmm0)) = none ∧
    encode (.vexCvtGpToFp true .B8 .xmm0 .xmm1 (.reg8 .al)) = none := by
  decide +kernel

/-! ## Wave 3A: `AES-NI`/`VAES`, `PCLMULQDQ`/`VPCLMULQDQ`, `SHA-NI`, `GFNI`, Entropy, Timestamps, & Cache Flush -/

private def allAesOp : List AesOp := [.enc, .encLast, .dec, .decLast]
private def allShaOp : List ShaOp :=
  [.sha1NextE, .sha1Msg1, .sha1Msg2, .sha256Rnds2, .sha256Msg1, .sha256Msg2]
private def allGfniAffineOp : List GfniAffineOp := [.affine, .affineInv]
private def allCacheFlushKind : List CacheFlushKind := [.clflush, .clflushopt, .clwb]
private def allEntropySizes : List OpSize := [.W16, .D32, .Q64]

private theorem mem_allAesOp (op : AesOp) : op ∈ allAesOp := by cases op <;> simp [allAesOp]
private theorem mem_allShaOp (op : ShaOp) : op ∈ allShaOp := by cases op <;> simp [allShaOp]
private theorem mem_allGfniAffineOp (op : GfniAffineOp) : op ∈ allGfniAffineOp := by
  cases op <;> simp [allGfniAffineOp]
private theorem mem_allCacheFlushKind (k : CacheFlushKind) : k ∈ allCacheFlushKind := by
  cases k <;> simp [allCacheFlushKind]

private theorem check_wave3a_all :
    let m0 : MemAddr := { base := some .rdi, disp := 0x20#64 }
    (allAesOp.all fun op =>
      roundTripsCheck (.aesRound op .xmm2 (.xmm .xmm11)) &&
      roundTripsCheck (.aesRound op .xmm14 (.mem m0)) &&
      (allVexWidth.all fun w =>
        roundTripsCheck (.vaesRound w op .xmm9 .xmm10 (.xmm .xmm11)) &&
        roundTripsCheck (.vaesRound w op .xmm12 .xmm3 (.mem m0)))) &&
    roundTripsCheck (.aesImc .xmm8 (.xmm .xmm13)) &&
    roundTripsCheck (.aesImc .xmm15 (.mem m0)) &&
    roundTripsCheck (.aesKeygenAssist .xmm9 (.xmm .xmm14) 0x36#8) &&
    roundTripsCheck (.aesKeygenAssist .xmm10 (.mem m0) 0x1B#8) &&
    roundTripsCheck (.vaesImc .xmm11 (.xmm .xmm12)) &&
    roundTripsCheck (.vaesImc .xmm13 (.mem m0)) &&
    roundTripsCheck (.vaesKeygenAssist .xmm14 (.xmm .xmm15) 0x01#8) &&
    roundTripsCheck (.vaesKeygenAssist .xmm8 (.mem m0) 0x80#8) &&
    roundTripsCheck (.pclmulqdq .xmm2 (.xmm .xmm13) 0x11#8) &&
    roundTripsCheck (.pclmulqdq .xmm14 (.mem m0) 0x01#8) &&
    (allVexWidth.all fun w =>
      roundTripsCheck (.vpclmulqdq w .xmm9 .xmm10 (.xmm .xmm11) 0x10#8) &&
      roundTripsCheck (.vpclmulqdq w .xmm12 .xmm4 (.mem m0) 0x00#8) &&
      roundTripsCheck (.vgf2p8Mul w .xmm13 .xmm14 (.xmm .xmm15)) &&
      roundTripsCheck (.vgf2p8Mul w .xmm8 .xmm2 (.mem m0))) &&
    (allShaOp.all fun op =>
      roundTripsCheck (.shaOp op .xmm3 (.xmm .xmm12)) &&
      roundTripsCheck (.shaOp op .xmm15 (.mem m0))) &&
    roundTripsCheck (.sha1Rnds4 .xmm10 (.xmm .xmm11) 0x03#8) &&
    roundTripsCheck (.sha1Rnds4 .xmm12 (.mem m0) 0x02#8) &&
    (allGfniAffineOp.all fun op =>
      roundTripsCheck (.gf2p8Affine op .xmm9 (.xmm .xmm14) 0x63#8) &&
      roundTripsCheck (.gf2p8Affine op .xmm13 (.mem m0) 0x05#8) &&
      (allVexWidth.all fun w =>
        roundTripsCheck (.vgf2p8Affine w op .xmm10 .xmm11 (.xmm .xmm12) 0x63#8) &&
        roundTripsCheck (.vgf2p8Affine w op .xmm14 .xmm5 (.mem m0) 0x05#8))) &&
    roundTripsCheck (.gf2p8Mul .xmm8 (.xmm .xmm15)) &&
    roundTripsCheck (.gf2p8Mul .xmm11 (.mem m0)) &&
    (allEntropySizes.all fun sz => allReg64.all fun dst =>
      roundTripsCheck (.rdrand sz dst) &&
      roundTripsCheck (.rdseed sz dst)) &&
    roundTripsCheck .rdtsc &&
    roundTripsCheck .rdtscp &&
    (allCacheFlushKind.all fun k =>
      roundTripsCheck (.cacheFlush k m0)) = true := by
  decide +kernel

public theorem roundtrip_wave3a_aes_vaes (op : AesOp) (w : VexWidth) :
    let m0 : MemAddr := { base := some .rdi, disp := 0x20#64 }
    RoundTrips (.aesRound op .xmm2 (.xmm .xmm11)) ∧
    RoundTrips (.aesRound op .xmm14 (.mem m0)) ∧
    RoundTrips (.vaesRound w op .xmm9 .xmm10 (.xmm .xmm11)) ∧
    RoundTrips (.vaesRound w op .xmm12 .xmm3 (.mem m0)) ∧
    RoundTrips (.aesImc .xmm8 (.xmm .xmm13)) ∧
    RoundTrips (.aesImc .xmm15 (.mem m0)) ∧
    RoundTrips (.aesKeygenAssist .xmm9 (.xmm .xmm14) 0x36#8) ∧
    RoundTrips (.aesKeygenAssist .xmm10 (.mem m0) 0x1B#8) ∧
    RoundTrips (.vaesImc .xmm11 (.xmm .xmm12)) ∧
    RoundTrips (.vaesImc .xmm13 (.mem m0)) ∧
    RoundTrips (.vaesKeygenAssist .xmm14 (.xmm .xmm15) 0x01#8) ∧
    RoundTrips (.vaesKeygenAssist .xmm8 (.mem m0) 0x80#8) := by
  have h := check_wave3a_all
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hAes, hImcR⟩, hImcM⟩, hKgR⟩, hKgM⟩, hVImcR⟩, hVImcM⟩, hVKgR⟩, hVKgM⟩,
    _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  have ha := List.all_eq_true.mp hAes op (mem_allAesOp op)
  simp only [Bool.and_eq_true] at ha
  have hw := List.all_eq_true.mp ha.2 w (mem_allVexWidth w)
  simp only [Bool.and_eq_true] at hw
  exact ⟨roundTrips_of_check ha.1.1, roundTrips_of_check ha.1.2,
         roundTrips_of_check hw.1, roundTrips_of_check hw.2,
         roundTrips_of_check hImcR, roundTrips_of_check hImcM,
         roundTrips_of_check hKgR, roundTrips_of_check hKgM,
         roundTrips_of_check hVImcR, roundTrips_of_check hVImcM,
         roundTrips_of_check hVKgR, roundTrips_of_check hVKgM⟩

public theorem roundtrip_wave3a_pclmul_sha_gfni (w : VexWidth) (shaOp : ShaOp) (gfOp : GfniAffineOp) :
    let m0 : MemAddr := { base := some .rdi, disp := 0x20#64 }
    RoundTrips (.pclmulqdq .xmm2 (.xmm .xmm13) 0x11#8) ∧
    RoundTrips (.pclmulqdq .xmm14 (.mem m0) 0x01#8) ∧
    RoundTrips (.vpclmulqdq w .xmm9 .xmm10 (.xmm .xmm11) 0x10#8) ∧
    RoundTrips (.vpclmulqdq w .xmm12 .xmm4 (.mem m0) 0x00#8) ∧
    RoundTrips (.shaOp shaOp .xmm3 (.xmm .xmm12)) ∧
    RoundTrips (.shaOp shaOp .xmm15 (.mem m0)) ∧
    RoundTrips (.sha1Rnds4 .xmm10 (.xmm .xmm11) 0x03#8) ∧
    RoundTrips (.sha1Rnds4 .xmm12 (.mem m0) 0x02#8) ∧
    RoundTrips (.gf2p8Affine gfOp .xmm9 (.xmm .xmm14) 0x63#8) ∧
    RoundTrips (.gf2p8Affine gfOp .xmm13 (.mem m0) 0x05#8) ∧
    RoundTrips (.vgf2p8Affine w gfOp .xmm10 .xmm11 (.xmm .xmm12) 0x63#8) ∧
    RoundTrips (.vgf2p8Affine w gfOp .xmm14 .xmm5 (.mem m0) 0x05#8) ∧
    RoundTrips (.gf2p8Mul .xmm8 (.xmm .xmm15)) ∧
    RoundTrips (.gf2p8Mul .xmm11 (.mem m0)) ∧
    RoundTrips (.vgf2p8Mul w .xmm13 .xmm14 (.xmm .xmm15)) ∧
    RoundTrips (.vgf2p8Mul w .xmm8 .xmm2 (.mem m0)) := by
  have h := check_wave3a_all
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hPclR, hPclM⟩, hVexW⟩, hSha⟩, hSha1R⟩, hSha1M⟩, hGfAff⟩, hGfMulR⟩, hGfMulM⟩,
    _⟩, _⟩, _⟩, _⟩
  have hv := List.all_eq_true.mp hVexW w (mem_allVexWidth w)
  simp only [Bool.and_eq_true] at hv
  have hs := List.all_eq_true.mp hSha shaOp (mem_allShaOp shaOp)
  simp only [Bool.and_eq_true] at hs
  have hg := List.all_eq_true.mp hGfAff gfOp (mem_allGfniAffineOp gfOp)
  simp only [Bool.and_eq_true] at hg
  have hgv := List.all_eq_true.mp hg.2 w (mem_allVexWidth w)
  simp only [Bool.and_eq_true] at hgv
  exact ⟨roundTrips_of_check hPclR.2,
         roundTrips_of_check hPclM,
         roundTrips_of_check hv.1.1.1,
         roundTrips_of_check hv.1.1.2,
         roundTrips_of_check hs.1,
         roundTrips_of_check hs.2,
         roundTrips_of_check hSha1R,
         roundTrips_of_check hSha1M,
         roundTrips_of_check hg.1.1,
         roundTrips_of_check hg.1.2,
         roundTrips_of_check hgv.1,
         roundTrips_of_check hgv.2,
         roundTrips_of_check hGfMulR,
         roundTrips_of_check hGfMulM,
         roundTrips_of_check hv.1.2,
         roundTrips_of_check hv.2⟩

public theorem roundtrip_wave3a_entropy_tsc_cache (sz : OpSize) (hsz : sz ≠ .B8) (dst : Reg64)
    (k : CacheFlushKind) :
    let m0 : MemAddr := { base := some .rdi, disp := 0x20#64 }
    RoundTrips (.rdrand sz dst) ∧
    RoundTrips (.rdseed sz dst) ∧
    RoundTrips .rdtsc ∧
    RoundTrips .rdtscp ∧
    RoundTrips (.cacheFlush k m0) := by
  have h := check_wave3a_all
  simp only [Bool.and_eq_true] at h
  have hmemSz : sz ∈ allEntropySizes := by cases sz <;> simp_all [allEntropySizes]
  have he := List.all_eq_true.mp (List.all_eq_true.mp h.1.1.1.2 sz hmemSz) dst (mem_allReg64 dst)
  simp only [Bool.and_eq_true] at he
  have hk := List.all_eq_true.mp h.2 k (mem_allCacheFlushKind k)
  exact ⟨roundTrips_of_check he.1, roundTrips_of_check he.2,
         roundTrips_of_check h.1.1.2, roundTrips_of_check h.1.2,
         roundTrips_of_check hk⟩

private theorem check_wave3a_mem_corpus :
    (corpusAddrs.all fun a =>
      roundTripsCheck (.aesRound .enc .xmm9 (.mem a)) &&
      roundTripsCheck (.aesImc .xmm10 (.mem a)) &&
      roundTripsCheck (.aesKeygenAssist .xmm11 (.mem a) 0x01#8) &&
      roundTripsCheck (.vaesRound .w256 .decLast .xmm12 .xmm13 (.mem a)) &&
      roundTripsCheck (.vaesImc .xmm14 (.mem a)) &&
      roundTripsCheck (.vaesKeygenAssist .xmm15 (.mem a) 0x02#8) &&
      roundTripsCheck (.pclmulqdq .xmm8 (.mem a) 0x11#8) &&
      roundTripsCheck (.vpclmulqdq .w256 .xmm9 .xmm10 (.mem a) 0x01#8) &&
      roundTripsCheck (.shaOp .sha256Rnds2 .xmm11 (.mem a)) &&
      roundTripsCheck (.sha1Rnds4 .xmm12 (.mem a) 0x01#8) &&
      roundTripsCheck (.gf2p8Affine .affineInv .xmm13 (.mem a) 0x63#8) &&
      roundTripsCheck (.gf2p8Mul .xmm14 (.mem a)) &&
      roundTripsCheck (.vgf2p8Affine .w256 .affine .xmm15 .xmm8 (.mem a) 0x05#8) &&
      roundTripsCheck (.vgf2p8Mul .w256 .xmm9 .xmm10 (.mem a)) &&
      roundTripsCheck (.cacheFlush .clflush a) &&
      roundTripsCheck (.cacheFlush .clflushopt a) &&
      roundTripsCheck (.cacheFlush .clwb a)) = true := by
  decide +kernel

public theorem roundtrip_wave3a_mem_corpus :
    ∀ a ∈ corpusAddrs,
      RoundTrips (.aesRound .enc .xmm9 (.mem a)) ∧
      RoundTrips (.aesImc .xmm10 (.mem a)) ∧
      RoundTrips (.aesKeygenAssist .xmm11 (.mem a) 0x01#8) ∧
      RoundTrips (.vaesRound .w256 .decLast .xmm12 .xmm13 (.mem a)) ∧
      RoundTrips (.vaesImc .xmm14 (.mem a)) ∧
      RoundTrips (.vaesKeygenAssist .xmm15 (.mem a) 0x02#8) ∧
      RoundTrips (.pclmulqdq .xmm8 (.mem a) 0x11#8) ∧
      RoundTrips (.vpclmulqdq .w256 .xmm9 .xmm10 (.mem a) 0x01#8) ∧
      RoundTrips (.shaOp .sha256Rnds2 .xmm11 (.mem a)) ∧
      RoundTrips (.sha1Rnds4 .xmm12 (.mem a) 0x01#8) ∧
      RoundTrips (.gf2p8Affine .affineInv .xmm13 (.mem a) 0x63#8) ∧
      RoundTrips (.gf2p8Mul .xmm14 (.mem a)) ∧
      RoundTrips (.vgf2p8Affine .w256 .affine .xmm15 .xmm8 (.mem a) 0x05#8) ∧
      RoundTrips (.vgf2p8Mul .w256 .xmm9 .xmm10 (.mem a)) ∧
      RoundTrips (.cacheFlush .clflush a) ∧
      RoundTrips (.cacheFlush .clflushopt a) ∧
      RoundTrips (.cacheFlush .clwb a) := by
  intro a ha
  have h := List.all_eq_true.mp check_wave3a_mem_corpus a ha
  simp only [Bool.and_eq_true] at h
  exact ⟨roundTrips_of_check h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1,
         roundTrips_of_check h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
         roundTrips_of_check h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
         roundTrips_of_check h.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
         roundTrips_of_check h.1.1.1.1.1.1.1.1.1.1.1.1.2,
         roundTrips_of_check h.1.1.1.1.1.1.1.1.1.1.1.2,
         roundTrips_of_check h.1.1.1.1.1.1.1.1.1.1.2,
         roundTrips_of_check h.1.1.1.1.1.1.1.1.1.2,
         roundTrips_of_check h.1.1.1.1.1.1.1.1.2,
         roundTrips_of_check h.1.1.1.1.1.1.1.2,
         roundTrips_of_check h.1.1.1.1.1.1.2,
         roundTrips_of_check h.1.1.1.1.1.2,
         roundTrips_of_check h.1.1.1.1.2,
         roundTrips_of_check h.1.1.1.2,
         roundTrips_of_check h.1.1.2,
         roundTrips_of_check h.1.2,
         roundTrips_of_check h.2⟩

/-- Illegal prefix / `L` / `vvvv` / `W` / `ModRM.mod` combinations for Wave 3A instructions fail
    closed (`decode = none`). -/
public theorem decode_rejects_illegal_wave3a :
    -- VAESIMC: L=1 (7D) or vvvv!=0 (71) -> #UD
    decode [0xC4#8, 0xE2#8, 0x7D#8, 0xDB#8, 0xC1#8] = none ∧
    decode [0xC4#8, 0xE2#8, 0x71#8, 0xDB#8, 0xC1#8] = none ∧
    -- VAESKEYGENASSIST: L=1 (7D) or vvvv!=0 (71) -> #UD
    decode [0xC4#8, 0xE3#8, 0x7D#8, 0xDF#8, 0xC1#8, 0x01#8] = none ∧
    decode [0xC4#8, 0xE3#8, 0x71#8, 0xDF#8, 0xC1#8, 0x01#8] = none ∧
    -- VGF2P8MULB: W=1 (F9 / FD) -> #UD
    decode [0xC4#8, 0xE2#8, 0xF9#8, 0xCF#8, 0xC2#8] = none ∧
    decode [0xC4#8, 0xE2#8, 0xFD#8, 0xCF#8, 0xC2#8] = none ∧
    -- VGF2P8AFFINEQB / VGF2P8AFFINEINVQB: W=0 (79 / 7D) -> #UD
    decode [0xC4#8, 0xE3#8, 0x79#8, 0xCE#8, 0xC2#8, 0x00#8] = none ∧
    decode [0xC4#8, 0xE3#8, 0x7D#8, 0xCE#8, 0xC2#8, 0x00#8] = none ∧
    decode [0xC4#8, 0xE3#8, 0x79#8, 0xCF#8, 0xC2#8, 0x00#8] = none ∧
    decode [0xC4#8, 0xE3#8, 0x7D#8, 0xCF#8, 0xC2#8, 0x00#8] = none ∧
    -- RDRAND / RDSEED: memory operand (mod!=11), LOCK, or F2/F3 prefix -> #UD
    decode [0x0F#8, 0xC7#8, 0x37#8] = none ∧
    decode [0x0F#8, 0xC7#8, 0x3F#8] = none ∧
    decode [0xF0#8, 0x0F#8, 0xC7#8, 0xF0#8] = none ∧
    decode [0xF0#8, 0x0F#8, 0xC7#8, 0xF8#8] = none ∧
    decode [0xF2#8, 0x0F#8, 0xC7#8, 0xF0#8] = none ∧
    decode [0xF3#8, 0x0F#8, 0xC7#8, 0xF8#8] = none ∧
    -- CLFLUSHOPT / CLWB with reg operand (mod=11) & CLFLUSH* with F2/F3 -> #UD
    decode [0x66#8, 0x0F#8, 0xAE#8, 0xF8#8] = none ∧
    decode [0x66#8, 0x0F#8, 0xAE#8, 0xF0#8] = none ∧
    decode [0xF2#8, 0x0F#8, 0xAE#8, 0x3F#8] = none ∧
    decode [0xF3#8, 0x0F#8, 0xAE#8, 0x3F#8] = none ∧
    -- SHA-NI (NP 0F 38 C8..CD, NP 0F 3A CC) with 66 / F2 / F3 mandatory prefixes -> #UD
    decode [0x66#8, 0x0F#8, 0x38#8, 0xC8#8, 0xC1#8] = none ∧
    decode [0xF2#8, 0x0F#8, 0x38#8, 0xCB#8, 0xC1#8] = none ∧
    decode [0xF3#8, 0x0F#8, 0x38#8, 0xCD#8, 0xC1#8] = none ∧
    decode [0x66#8, 0x0F#8, 0x3A#8, 0xCC#8, 0xC1#8, 0x00#8] = none ∧
    decode [0xF2#8, 0x0F#8, 0x3A#8, 0xCC#8, 0xC1#8, 0x00#8] = none ∧
    decode [0xF3#8, 0x0F#8, 0x3A#8, 0xCC#8, 0xC1#8, 0x00#8] = none ∧
    -- RDTSCP with 66 / F2 / F3 mandatory prefix -> #UD
    decode [0x66#8, 0x0F#8, 0x01#8, 0xF9#8] = none ∧
    decode [0xF2#8, 0x0F#8, 0x01#8, 0xF9#8] = none ∧
    decode [0xF3#8, 0x0F#8, 0x01#8, 0xF9#8] = none ∧
    -- Legacy AES-NI / PCLMULQDQ / GFNI without 66 prefix -> #UD
    decode [0x0F#8, 0x38#8, 0xDC#8, 0xC1#8] = none ∧
    decode [0x0F#8, 0x3A#8, 0x44#8, 0xC1#8, 0x00#8] = none ∧
    decode [0x0F#8, 0x38#8, 0xCF#8, 0xC1#8] = none ∧
    decode [0x0F#8, 0x3A#8, 0xCE#8, 0xC1#8, 0x00#8] = none := by
  decide +kernel

/-- Invalid Wave 3A AST size combinations (`RDRAND`/`RDSEED` at `.B8`) fail closed in `encode`. -/
public theorem encode_rejects_invalid_wave3a :
    encode (.rdrand .B8 .rax) = none ∧
    encode (.rdseed .B8 .r15) = none := by
  decide +kernel

/-! ## Wave 3B: VEX Opmask (`k0..k7`) & 4-Byte EVEX (`AVX-512` + 512-bit Crypto) -/

private def allVecWidth : List VecWidth := [.w128, .w256, .w512]
private def allKMaskReg : List KMaskReg := [.k0, .k1, .k2, .k3, .k4, .k5, .k6, .k7]
private def allOpmaskBinOp : List OpmaskBinOp := [.kand, .kandn, .kor, .kxnor, .kxor, .kadd]
private def allOpmaskShiftOp : List OpmaskShiftOp := [.kshiftl, .kshiftr]
private def allOpmaskTestOp : List OpmaskTestOp := [.kortest, .ktest]

@[expose] public def allEvexMoveKind : List EvexMoveKind :=
  [.vmovdqu .b8, .vmovdqu .w16, .vmovdqu .d32, .vmovdqu .q64, .vmovdqa .d32, .vmovdqa .q64]

@[expose] public def allEvexBinOpGeneral : List EvexBinOp :=
  [.vpadd .b8, .vpadd .w16, .vpadd .d32, .vpadd .q64,
   .vpsub .b8, .vpsub .w16, .vpsub .d32, .vpsub .q64,
   .vpadds .b8, .vpadds .w16, .vpaddus .b8, .vpaddus .w16,
   .vpsubs .b8, .vpsubs .w16, .vpsubus .b8, .vpsubus .w16,
   .vpavg .b8, .vpavg .w16,
   .vpand false, .vpand true, .vpandn false, .vpandn true,
   .vpor false, .vpor true, .vpxor false, .vpxor true,
   .vpmullw, .vpmulld, .vpmullq, .vpmulhw, .vpmulhuw, .vpmulhrsw,
   .vpmuldq, .vpmuludq, .vpmaddwd, .vpmaddubsw,
   .vpmins .b8, .vpmins .w16, .vpmins .d32, .vpmins .q64,
   .vpminu .b8, .vpminu .w16, .vpminu .d32, .vpminu .q64,
   .vpmaxs .b8, .vpmaxs .w16, .vpmaxs .d32, .vpmaxs .q64,
   .vpmaxu .b8, .vpmaxu .w16, .vpmaxu .d32, .vpmaxu .q64,
   .vshiftReg (.psrl .w16), .vshiftReg (.psrl .d32), .vshiftReg (.psrl .q64),
   .vshiftReg (.psra .w16), .vshiftReg (.psra .d32), .vshiftReg (.psra .q64),
   .vshiftReg (.psll .w16), .vshiftReg (.psll .d32), .vshiftReg (.psll .q64),
   .vvarShift .srl .w16, .vvarShift .sra .w16, .vvarShift .sll .w16,
   .vvarShift .ror .d32, .vvarShift .ror .q64, .vvarShift .rol .d32, .vvarShift .rol .q64,
   .vvarShift .srl .d32, .vvarShift .srl .q64, .vvarShift .sra .d32, .vvarShift .sra .q64,
   .vvarShift .sll .d32, .vvarShift .sll .q64,
   .vpunpckl .b8, .vpunpckl .w16, .vpunpckl .d32, .vpunpckl .q64,
   .vpunpckh .b8, .vpunpckh .w16, .vpunpckh .d32, .vpunpckh .q64,
   .vpacksswb, .vpackssdw, .vpackuswb, .vpackusdw,
   .vpshufb,
   .vpblendm .b8, .vpblendm .w16, .vpblendm .d32, .vpblendm .q64,
   .vperm .b8, .vperm .w16, .vgf2p8mulb]

@[expose] public def allEvexBinOpNoMask : List EvexBinOp :=
  [.vpsadbw, .vaes .enc, .vaes .encLast, .vaes .dec, .vaes .decLast]

@[expose] public def allEvexTernaryOp : List EvexTernaryOp :=
  [.vpternlog false, .vpternlog true,
   .vpermt2 .b8, .vpermt2 .w16, .vpermt2 .d32, .vpermt2 .q64,
   .vpermi2 .b8, .vpermi2 .w16, .vpermi2 .d32, .vpermi2 .q64,
   .vpmadd52 false, .vpmadd52 true,
   .vpshldv .w16, .vpshldv .d32, .vpshldv .q64,
   .vpshrdv .w16, .vpshrdv .d32, .vpshrdv .q64,
   .vpdpbusd false, .vpdpbusd true,
   .vpdpwssd false, .vpdpwssd true]

@[expose] public def allEvexCmpKind : List EvexCmpKind :=
  [.vpcmp .b8 false 1#8, .vpcmp .b8 true 5#8,
   .vpcmp .w16 false 2#8, .vpcmp .w16 true 6#8,
   .vpcmp .d32 false 0#8, .vpcmp .d32 true 4#8,
   .vpcmp .q64 false 3#8, .vpcmp .q64 true 7#8,
   .vpcmpeq .b8, .vpcmpeq .w16, .vpcmpeq .d32, .vpcmpeq .q64,
   .vpcmpgt .b8, .vpcmpgt .w16, .vpcmpgt .d32, .vpcmpgt .q64,
   .vptestm .b8, .vptestm .w16, .vptestm .d32, .vptestm .q64,
   .vptestnm .b8, .vptestnm .w16, .vptestnm .d32, .vptestnm .q64,
   .vpshufbitqmb]

private theorem mem_allVecWidth (w : VecWidth) : w ∈ allVecWidth := by cases w <;> simp [allVecWidth]
private theorem mem_allKMaskReg (k : KMaskReg) : k ∈ allKMaskReg := by cases k <;> simp [allKMaskReg]
private theorem mem_allOpmaskBinOp (op : OpmaskBinOp) : op ∈ allOpmaskBinOp := by
  cases op <;> simp [allOpmaskBinOp]
private theorem mem_allOpmaskShiftOp (op : OpmaskShiftOp) : op ∈ allOpmaskShiftOp := by
  cases op <;> simp [allOpmaskShiftOp]
private theorem mem_allOpmaskTestOp (op : OpmaskTestOp) : op ∈ allOpmaskTestOp := by
  cases op <;> simp [allOpmaskTestOp]

private theorem check_wave3b_opmask :
    let m0 : MemAddr := { base := some .rdi, disp := 0x10#64 }
    (allOpSize.all fun sz =>
      (allKMaskReg.all fun k =>
        roundTripsCheck (.opmaskMov sz (.kreg k) (.kreg .k5)) &&
        roundTripsCheck (.opmaskMov sz (.kreg k) (.mem m0)) &&
        roundTripsCheck (.opmaskMov sz (.mem m0) (.kreg k)) &&
        roundTripsCheck (.opmaskMov sz (.kreg k) (.gpr .r11)) &&
        roundTripsCheck (.opmaskMov sz (.gpr .r12) (.kreg k)) &&
        roundTripsCheck (.opmaskNot sz k .k3)) &&
      (allOpmaskBinOp.all fun op =>
        roundTripsCheck (.opmaskBin op sz .k2 .k4 .k7)) &&
      (allOpmaskShiftOp.all fun op =>
        roundTripsCheck (.opmaskShift op sz .k6 .k1 5#8)) &&
      (allOpmaskTestOp.all fun op =>
        roundTripsCheck (.opmaskTest op sz .k3 .k7))) = true := by
  decide +kernel

public theorem roundtrip_wave3b_opmask (sz : OpSize) (k : KMaskReg)
    (bop : OpmaskBinOp) (sop : OpmaskShiftOp) (top : OpmaskTestOp) :
    let m0 : MemAddr := { base := some .rdi, disp := 0x10#64 }
    RoundTrips (.opmaskMov sz (.kreg k) (.kreg .k5)) ∧
    RoundTrips (.opmaskMov sz (.kreg k) (.mem m0)) ∧
    RoundTrips (.opmaskMov sz (.mem m0) (.kreg k)) ∧
    RoundTrips (.opmaskMov sz (.kreg k) (.gpr .r11)) ∧
    RoundTrips (.opmaskMov sz (.gpr .r12) (.kreg k)) ∧
    RoundTrips (.opmaskNot sz k .k3) ∧
    RoundTrips (.opmaskBin bop sz .k2 .k4 .k7) ∧
    RoundTrips (.opmaskShift sop sz .k6 .k1 5#8) ∧
    RoundTrips (.opmaskTest top sz .k3 .k7) := by
  have h := List.all_eq_true.mp check_wave3b_opmask sz (mem_allOpSize sz)
  simp only [Bool.and_eq_true] at h
  have hk := List.all_eq_true.mp h.1.1.1 k (mem_allKMaskReg k)
  simp only [Bool.and_eq_true] at hk
  have hb := List.all_eq_true.mp h.1.1.2 bop (mem_allOpmaskBinOp bop)
  have hs := List.all_eq_true.mp h.1.2 sop (mem_allOpmaskShiftOp sop)
  have ht := List.all_eq_true.mp h.2 top (mem_allOpmaskTestOp top)
  exact ⟨roundTrips_of_check hk.1.1.1.1.1,
         roundTrips_of_check hk.1.1.1.1.2,
         roundTrips_of_check hk.1.1.1.2,
         roundTrips_of_check hk.1.1.2,
         roundTrips_of_check hk.1.2,
         roundTrips_of_check hk.2,
         roundTrips_of_check hb,
         roundTrips_of_check hs,
         roundTrips_of_check ht⟩

private theorem check_wave3b_evex_moves_unary :
    let m64 : MemAddr := { base := some .rdi, disp := 64#64 }
    let mNeg : MemAddr := { base := some .rsi, disp := BitVec.ofInt 64 (-64) }
    let mB4 : MemAddr := { base := some .r13, disp := 4#64 }
    let mK1 : EvexMask := { mask := .k1, zeroing := false, broadcast := false }
    let mK2z : EvexMask := { mask := .k2, zeroing := true, broadcast := false }
    let mB : EvexMask := { mask := .k3, zeroing := true, broadcast := true }
    (allEvexMoveKind.all fun kind => allVecWidth.all fun w =>
      roundTripsCheck (.evexMove kind w (.reg .zmm19) (.reg .zmm28) mK2z) &&
      roundTripsCheck (.evexMove kind w (.reg .zmm20) (.mem m64) mK1) &&
      roundTripsCheck (.evexMove kind w (.mem mNeg) (.reg .zmm31) mK1)) &&
    roundTripsCheck (.evexMovGpr true false .zmm17 (.reg .r14)) &&
    roundTripsCheck (.evexMovGpr true true .zmm31 (.mem mB4)) &&
    roundTripsCheck (.evexMovGpr false false .zmm22 (.reg .rax)) &&
    roundTripsCheck (.evexMovGpr false true .zmm29 (.mem m64)) &&
    roundTripsCheck (.evexMovq (.reg .zmm18) (.reg .zmm27)) &&
    roundTripsCheck (.evexMovq (.reg .zmm25) (.mem m64)) &&
    roundTripsCheck (.evexMovq (.mem mNeg) (.reg .zmm30)) &&
    (allVecWidth.all fun w =>
      roundTripsCheck (.evexUnary (.vpabs .b8) w .zmm16 (.reg .zmm31) 0#8 mK2z) &&
      roundTripsCheck (.evexUnary (.vpabs .w16) w .zmm17 (.mem m64) 0#8 mK1) &&
      roundTripsCheck (.evexUnary (.vpabs .d32) w .zmm18 (.mem mB4) 0#8 mB) &&
      roundTripsCheck (.evexUnary (.vpabs .q64) w .zmm19 (.reg .zmm25) 0#8 mK2z) &&
      roundTripsCheck (.evexUnary (.vplzcnt .d32) w .zmm20 (.mem mB4) 0#8 mB) &&
      roundTripsCheck (.evexUnary (.vplzcnt .q64) w .zmm21 (.reg .zmm26) 0#8 mK1) &&
      roundTripsCheck (.evexUnary (.vpopcnt .b8) w .zmm22 (.reg .zmm27) 0#8 mK2z) &&
      roundTripsCheck (.evexUnary (.vpopcnt .w16) w .zmm23 (.mem m64) 0#8 mK1) &&
      roundTripsCheck (.evexUnary (.vpopcnt .d32) w .zmm24 (.mem mB4) 0#8 mB) &&
      roundTripsCheck (.evexUnary (.vpopcnt .q64) w .zmm25 (.reg .zmm28) 0#8 mK2z) &&
      roundTripsCheck (.evexUnary (.vpmovExt .sxBW) w .zmm16 (.mem m64) 0#8 mK1) &&
      roundTripsCheck (.evexUnary (.vpmovExt .sxBD) w .zmm17 (.mem m64) 0#8 mK1) &&
      roundTripsCheck (.evexUnary (.vpmovExt .sxBQ) w .zmm18 (.mem m64) 0#8 mK1) &&
      roundTripsCheck (.evexUnary (.vpmovExt .sxWD) w .zmm19 (.mem m64) 0#8 mK1) &&
      roundTripsCheck (.evexUnary (.vpmovExt .sxWQ) w .zmm20 (.mem m64) 0#8 mK1) &&
      roundTripsCheck (.evexUnary (.vpmovExt .sxDQ) w .zmm21 (.mem m64) 0#8 mK1) &&
      roundTripsCheck (.evexUnary (.vpmovExt .zxBW) w .zmm22 (.reg .zmm29) 0#8 mK2z) &&
      roundTripsCheck (.evexUnary (.vpmovExt .zxBD) w .zmm23 (.reg .zmm30) 0#8 mK2z) &&
      roundTripsCheck (.evexUnary (.vpmovExt .zxBQ) w .zmm24 (.reg .zmm31) 0#8 mK2z) &&
      roundTripsCheck (.evexUnary (.vpmovExt .zxWD) w .zmm25 (.mem m64) 0#8 mK1) &&
      roundTripsCheck (.evexUnary (.vpmovExt .zxWQ) w .zmm26 (.mem m64) 0#8 mK1) &&
      roundTripsCheck (.evexUnary (.vpmovExt .zxDQ) w .zmm27 (.mem m64) 0#8 mK1) &&
      roundTripsCheck (.evexUnary (.vpshuf .pshufd) w .zmm28 (.mem mB4) 0xE4#8 mB) &&
      roundTripsCheck (.evexUnary (.vpshuf .pshufhw) w .zmm29 (.reg .zmm16) 0x1B#8 mK1) &&
      roundTripsCheck (.evexUnary (.vpshuf .pshuflw) w .zmm30 (.mem m64) 0xB1#8 mK2z) &&
      roundTripsCheck (.evexUnary (.vshiftImm (.psrl .w16)) w .zmm16 (.reg .zmm31) 3#8 mK1) &&
      roundTripsCheck (.evexUnary (.vshiftImm (.psra .w16)) w .zmm17 (.mem m64) 4#8 mK2z) &&
      roundTripsCheck (.evexUnary (.vshiftImm (.psll .w16)) w .zmm18 (.reg .zmm29) 5#8 mK1) &&
      roundTripsCheck (.evexUnary (.vshiftImm (.psrl .d32)) w .zmm19 (.mem mB4) 7#8 mB) &&
      roundTripsCheck (.evexUnary (.vshiftImm (.psra .d32)) w .zmm20 (.reg .zmm28) 9#8 mK1) &&
      roundTripsCheck (.evexUnary (.vshiftImm (.psra .q64)) w .zmm21 (.mem m64) 11#8 mK2z) &&
      roundTripsCheck (.evexUnary (.vshiftImm (.psll .d32)) w .zmm22 (.reg .zmm27) 13#8 mK1) &&
      roundTripsCheck (.evexUnary (.vshiftImm (.psrl .q64)) w .zmm23 (.mem m64) 15#8 mK2z) &&
      roundTripsCheck (.evexUnary (.vshiftImm (.psll .q64)) w .zmm24 (.reg .zmm26) 17#8 mK1) &&
      roundTripsCheck (.evexUnary (.vshiftImm .psrldq) w .zmm25 (.mem m64) 4#8 {}) &&
      roundTripsCheck (.evexUnary (.vshiftImm .pslldq) w .zmm26 (.reg .zmm25) 8#8 {}) &&
      roundTripsCheck (.evexUnary (.vrotImm false false) w .zmm27 (.mem mB4) 5#8 mB) &&
      roundTripsCheck (.evexUnary (.vrotImm false true) w .zmm28 (.reg .zmm24) 19#8 mK1) &&
      roundTripsCheck (.evexUnary (.vrotImm true false) w .zmm29 (.mem mB4) 7#8 mB) &&
      roundTripsCheck (.evexUnary (.vrotImm true true) w .zmm30 (.reg .zmm23) 23#8 mK2z)) &&
    roundTripsCheck (.evexUnary .vpermqImm .w256 .zmm17 (.reg .zmm29) 0xE1#8 mK2z) &&
    roundTripsCheck (.evexUnary .vpermqImm .w512 .zmm31 (.mem m64) 0x4E#8 mB) = true := by
  decide +kernel

private theorem check_wave3b_evex_bin_ternary_cmp :
    let m64 : MemAddr := { base := some .rdi, disp := 64#64 }
    let mB4 : MemAddr := { base := some .r12, disp := 12#64 }
    let mK1 : EvexMask := { mask := .k1, zeroing := false, broadcast := false }
    let mK4z : EvexMask := { mask := .k4, zeroing := true, broadcast := false }
    let mB : EvexMask := { mask := .k5, zeroing := false, broadcast := true }
    (allEvexBinOpGeneral.all fun op => allVecWidth.all fun w =>
      roundTripsCheck (.evexBin op w .zmm19 .zmm23 (.reg .zmm30) mK4z) &&
      roundTripsCheck (.evexBin op w .zmm21 .zmm16 (.mem m64) mK1)) &&
    (allEvexBinOpNoMask.all fun op => allVecWidth.all fun w =>
      roundTripsCheck (.evexBin op w .zmm18 .zmm24 (.reg .zmm31) {}) &&
      roundTripsCheck (.evexBin op w .zmm22 .zmm17 (.mem m64) {})) &&
    roundTripsCheck (.evexBin (.vperm .d32) .w256 .zmm19 .zmm20 (.reg .zmm21) mK4z) &&
    roundTripsCheck (.evexBin (.vperm .d32) .w512 .zmm22 .zmm23 (.mem mB4) mB) &&
    roundTripsCheck (.evexBin (.vperm .q64) .w256 .zmm24 .zmm25 (.reg .zmm26) mK1) &&
    roundTripsCheck (.evexBin (.vperm .q64) .w512 .zmm27 .zmm28 (.mem m64) mB) &&
    -- Embedded {1toN} broadcast on representative Full-tuple binary ops
    roundTripsCheck (.evexBin (.vpadd .d32) .w512 .zmm30 .zmm29 (.mem mB4) mB) &&
    roundTripsCheck (.evexBin (.vpxor true) .w512 .zmm31 .zmm16 (.mem m64) mB) &&
    -- evexBinImm
    (allVecWidth.all fun w =>
      roundTripsCheck (.evexBinImm .vpalignr w .zmm16 .zmm17 (.reg .zmm18) 5#8 mK1) &&
      roundTripsCheck (.evexBinImm (.valign false) w .zmm19 .zmm20 (.mem mB4) 3#8 mB) &&
      roundTripsCheck (.evexBinImm (.valign true) w .zmm21 .zmm22 (.reg .zmm23) 2#8 mK4z) &&
      roundTripsCheck (.evexBinImm (.vpshld .w16) w .zmm24 .zmm25 (.reg .zmm26) 4#8 mK1) &&
      roundTripsCheck (.evexBinImm (.vpshld .d32) w .zmm27 .zmm28 (.mem mB4) 7#8 mB) &&
      roundTripsCheck (.evexBinImm (.vpshld .q64) w .zmm29 .zmm30 (.reg .zmm31) 11#8 mK4z) &&
      roundTripsCheck (.evexBinImm (.vpshrd .w16) w .zmm16 .zmm25 (.mem m64) 6#8 mK1) &&
      roundTripsCheck (.evexBinImm (.vpshrd .d32) w .zmm17 .zmm26 (.reg .zmm27) 9#8 mK4z) &&
      roundTripsCheck (.evexBinImm (.vpshrd .q64) w .zmm18 .zmm28 (.mem m64) 13#8 mB) &&
      roundTripsCheck (.evexBinImm .vpclmulqdq w .zmm19 .zmm20 (.reg .zmm21) 0x11#8 {}) &&
      roundTripsCheck (.evexBinImm .vpclmulqdq w .zmm22 .zmm23 (.mem m64) 0x01#8 {}) &&
      roundTripsCheck (.evexBinImm (.vgf2p8affine .affine) w .zmm24 .zmm25 (.reg .zmm26) 0x63#8 mK4z) &&
      roundTripsCheck (.evexBinImm (.vgf2p8affine .affineInv) w .zmm27 .zmm28 (.mem m64) 0x05#8 mB)) &&
    roundTripsCheck (.evexBinImm (.vshufi false) .w256 .zmm19 .zmm20 (.reg .zmm21) 0x1B#8 mK1) &&
    roundTripsCheck (.evexBinImm (.vshufi true) .w512 .zmm22 .zmm23 (.mem m64) 0xE4#8 mB) &&
    -- evexTernary
    (allEvexTernaryOp.all fun op => allVecWidth.all fun w =>
      let imm := match op with | .vpternlog _ => 0x96#8 | _ => 0#8
      roundTripsCheck (.evexTernary op w .zmm17 .zmm23 (.reg .zmm31) imm mK4z) &&
      roundTripsCheck (.evexTernary op w .zmm20 .zmm28 (.mem m64) imm mK1)) &&
    roundTripsCheck (.evexTernary (.vpternlog false) .w512 .zmm25 .zmm26 (.mem mB4) 0xCA#8 mB) &&
    roundTripsCheck (.evexTernary (.vpmadd52 true) .w512 .zmm27 .zmm28 (.mem m64) 0#8 mB) &&
    roundTripsCheck (.evexTernary (.vpdpbusd true) .w512 .zmm29 .zmm30 (.mem mB4) 0#8 mB) &&
    -- evexCmpMask
    (allEvexCmpKind.all fun kind => allVecWidth.all fun w =>
      roundTripsCheck (.evexCmpMask kind w .k5 .zmm19 (.reg .zmm29) mK1) &&
      roundTripsCheck (.evexCmpMask kind w .k6 .zmm24 (.mem m64) {})) &&
    roundTripsCheck (.evexCmpMask (.vpcmp .d32 false 1#8) .w512 .k7 .zmm30 (.mem mB4) mB) = true := by
  decide +kernel

private theorem check_wave3b_evex_mask_bcast_lane_comp :
    let m64 : MemAddr := { base := some .rdi, disp := 64#64 }
    let m16 : MemAddr := { base := some .rsi, disp := 16#64 }
    let m32 : MemAddr := { base := some .rdx, disp := 32#64 }
    let mK1 : EvexMask := { mask := .k1, zeroing := false, broadcast := false }
    let mK2z : EvexMask := { mask := .k2, zeroing := true, broadcast := false }
    -- evexVecMaskCvt
    (allSseElemSize.all fun sz => allVecWidth.all fun w =>
      roundTripsCheck (.evexVecMaskCvt false sz w .k5 .zmm29) &&
      roundTripsCheck (.evexVecMaskCvt true sz w .k6 .zmm30)) &&
    -- evexBroadcast & evexBroadcastGpr
    (allVecWidth.all fun w =>
      (allSseElemSize.all fun sz =>
        roundTripsCheck (.evexBroadcast (.vpbroadcast sz) w .zmm19 (.reg .zmm28) mK2z) &&
        roundTripsCheck (.evexBroadcast (.vpbroadcast sz) w .zmm20 (.mem m16) mK1) &&
        roundTripsCheck (.evexBroadcastGpr sz w .zmm21 .r14 mK2z)) &&
      roundTripsCheck (.evexBroadcast .vbroadcasti32x2 w .zmm22 (.reg .zmm29) mK1) &&
      roundTripsCheck (.evexBroadcast .vbroadcasti32x2 w .zmm23 (.mem m16) mK2z)) &&
    roundTripsCheck (.evexBroadcast .vbroadcasti32x4 .w256 .zmm24 (.mem m16) mK1) &&
    roundTripsCheck (.evexBroadcast .vbroadcasti32x4 .w512 .zmm25 (.mem m16) mK2z) &&
    roundTripsCheck (.evexBroadcast .vbroadcasti64x2 .w256 .zmm26 (.mem m16) mK1) &&
    roundTripsCheck (.evexBroadcast .vbroadcasti64x2 .w512 .zmm27 (.mem m16) mK2z) &&
    roundTripsCheck (.evexBroadcast .vbroadcasti32x8 .w512 .zmm28 (.mem m32) mK1) &&
    roundTripsCheck (.evexBroadcast .vbroadcasti64x4 .w512 .zmm29 (.mem m32) mK2z) &&
    -- evexLaneXfer (insert & extract)
    roundTripsCheck (.evexLaneXfer false .i32x4 .w256 (.reg .zmm18) .zmm19 (.reg .zmm20) 1#8 mK2z) &&
    roundTripsCheck (.evexLaneXfer false .i32x4 .w512 (.reg .zmm18) .zmm19 (.mem m16) 3#8 mK1) &&
    roundTripsCheck (.evexLaneXfer true  .i32x4 .w256 (.reg .zmm21) .zmm22 (.reg .zmm0) 1#8 mK2z) &&
    roundTripsCheck (.evexLaneXfer true  .i32x4 .w512 (.mem m16)    .zmm22 (.reg .zmm0) 2#8 mK1) &&
    roundTripsCheck (.evexLaneXfer false .i64x2 .w256 (.reg .zmm23) .zmm24 (.mem m16) 1#8 mK2z) &&
    roundTripsCheck (.evexLaneXfer true  .i64x2 .w512 (.mem m16)    .zmm25 (.reg .zmm0) 3#8 mK1) &&
    roundTripsCheck (.evexLaneXfer false .i32x8 .w512 (.reg .zmm26) .zmm27 (.mem m32) 1#8 mK2z) &&
    roundTripsCheck (.evexLaneXfer true  .i32x8 .w512 (.reg .zmm28) .zmm29 (.reg .zmm0) 1#8 mK2z) &&
    roundTripsCheck (.evexLaneXfer true  .i32x8 .w512 (.mem m32)    .zmm29 (.reg .zmm0) 1#8 mK1) &&
    roundTripsCheck (.evexLaneXfer false .i64x4 .w512 (.reg .zmm30) .zmm31 (.reg .zmm16) 1#8 mK1) &&
    roundTripsCheck (.evexLaneXfer true  .i64x4 .w512 (.mem m32)    .zmm30 (.reg .zmm0) 1#8 mK1) &&
    -- evexCompressExpand
    (allSseElemSize.all fun sz => allVecWidth.all fun w =>
      roundTripsCheck (.evexCompressExpand false sz w (.reg .zmm19) (.reg .zmm28) mK2z) &&
      roundTripsCheck (.evexCompressExpand false sz w (.reg .zmm20) (.mem m64) mK1) &&
      roundTripsCheck (.evexCompressExpand true  sz w (.reg .zmm21) (.reg .zmm29) mK2z) &&
      roundTripsCheck (.evexCompressExpand true  sz w (.mem m64)    (.reg .zmm30) mK1)) = true := by
  decide +kernel

/-- Compressed `disp8*N` scaling produces 1-byte `mod = 01` displacements for exact multiples of
    the tuple scale (`64` for Full-512, `4` for `{1to16}`, `8` for `Tuple1 Scalar 8`) and falls
    back cleanly to `disp32` for non-multiples. -/
public theorem evex_compressed_disp8_roundtrip :
    let mScale64 : MemAddr := { base := some .rdi, disp := 128#64 }
    let mNeg64   : MemAddr := { base := some .rdi, disp := BitVec.ofInt 64 (-64) }
    let mNonMult : MemAddr := { base := some .rdi, disp := 12#64 }
    let mBcst4   : MemAddr := { base := some .rdi, disp := 12#64 }
    let mB : EvexMask := { mask := .k0, zeroing := false, broadcast := true }
    -- Full-512 with disp=128 compresses to 1-byte disp8=2 (total 7 bytes: 4 EVEX + 1 op + 1 modrm + 1 disp8)
    (encode (.evexBin (.vpadd .d32) .w512 .zmm0 .zmm1 (.mem mScale64) {})).map List.length = some 7 ∧
    -- Full-512 with disp=-64 compresses to 1-byte disp8=0xFF (total 7 bytes)
    (encode (.evexBin (.vpadd .d32) .w512 .zmm0 .zmm1 (.mem mNeg64) {})).map List.length = some 7 ∧
    -- Full-512 with non-multiple disp=12 uses disp32 (total 10 bytes: 4 EVEX + 1 op + 1 modrm + 4 disp32)
    (encode (.evexBin (.vpadd .d32) .w512 .zmm0 .zmm1 (.mem mNonMult) {})).map List.length = some 10 ∧
    -- {1to16} broadcast with disp=12 compresses to 1-byte disp8=3 (scale=4, total 7 bytes)
    (encode (.evexBin (.vpadd .d32) .w512 .zmm0 .zmm1 (.mem mBcst4) mB)).map List.length = some 7 ∧
    RoundTrips (.evexBin (.vpadd .d32) .w512 .zmm0 .zmm1 (.mem mScale64) {}) ∧
    RoundTrips (.evexBin (.vpadd .d32) .w512 .zmm0 .zmm1 (.mem mNeg64) {}) ∧
    RoundTrips (.evexBin (.vpadd .d32) .w512 .zmm0 .zmm1 (.mem mNonMult) {}) ∧
    RoundTrips (.evexBin (.vpadd .d32) .w512 .zmm0 .zmm1 (.mem mBcst4) mB) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
          roundTrips_of_check (by decide +kernel), roundTrips_of_check (by decide +kernel),
          roundTrips_of_check (by decide +kernel), roundTrips_of_check (by decide +kernel)⟩

public theorem roundtrip_wave3b_evex_all :
    (∀ kind ∈ allEvexMoveKind, ∀ w : VecWidth,
      let m64 : MemAddr := { base := some .rdi, disp := 64#64 }
      let mNeg : MemAddr := { base := some .rsi, disp := BitVec.ofInt 64 (-64) }
      let mK1 : EvexMask := { mask := .k1, zeroing := false, broadcast := false }
      let mK2z : EvexMask := { mask := .k2, zeroing := true, broadcast := false }
      RoundTrips (.evexMove kind w (.reg .zmm19) (.reg .zmm28) mK2z) ∧
      RoundTrips (.evexMove kind w (.reg .zmm20) (.mem m64) mK1) ∧
      RoundTrips (.evexMove kind w (.mem mNeg) (.reg .zmm31) mK1)) ∧
    (∀ op ∈ allEvexBinOpGeneral, ∀ w : VecWidth,
      let m64 : MemAddr := { base := some .rdi, disp := 64#64 }
      let mK1 : EvexMask := { mask := .k1, zeroing := false, broadcast := false }
      let mK4z : EvexMask := { mask := .k4, zeroing := true, broadcast := false }
      RoundTrips (.evexBin op w .zmm19 .zmm23 (.reg .zmm30) mK4z) ∧
      RoundTrips (.evexBin op w .zmm21 .zmm16 (.mem m64) mK1)) ∧
    (∀ op ∈ allEvexBinOpNoMask, ∀ w : VecWidth,
      let m64 : MemAddr := { base := some .rdi, disp := 64#64 }
      RoundTrips (.evexBin op w .zmm18 .zmm24 (.reg .zmm31) {}) ∧
      RoundTrips (.evexBin op w .zmm22 .zmm17 (.mem m64) {})) ∧
    (∀ op ∈ allEvexTernaryOp, ∀ w : VecWidth,
      let m64 : MemAddr := { base := some .rdi, disp := 64#64 }
      let mK1 : EvexMask := { mask := .k1, zeroing := false, broadcast := false }
      let mK4z : EvexMask := { mask := .k4, zeroing := true, broadcast := false }
      let imm := match op with | .vpternlog _ => 0x96#8 | _ => 0#8
      RoundTrips (.evexTernary op w .zmm17 .zmm23 (.reg .zmm31) imm mK4z) ∧
      RoundTrips (.evexTernary op w .zmm20 .zmm28 (.mem m64) imm mK1)) ∧
    (∀ kind ∈ allEvexCmpKind, ∀ w : VecWidth,
      let m64 : MemAddr := { base := some .rdi, disp := 64#64 }
      let mK1 : EvexMask := { mask := .k1, zeroing := false, broadcast := false }
      RoundTrips (.evexCmpMask kind w .k5 .zmm19 (.reg .zmm29) mK1) ∧
      RoundTrips (.evexCmpMask kind w .k6 .zmm24 (.mem m64) {})) ∧
    (∀ sz : SseElemSize, ∀ w : VecWidth,
      let m64 : MemAddr := { base := some .rdi, disp := 64#64 }
      let mK1 : EvexMask := { mask := .k1, zeroing := false, broadcast := false }
      let mK2z : EvexMask := { mask := .k2, zeroing := true, broadcast := false }
      RoundTrips (.evexVecMaskCvt false sz w .k5 .zmm29) ∧
      RoundTrips (.evexVecMaskCvt true sz w .k6 .zmm30) ∧
      RoundTrips (.evexCompressExpand false sz w (.reg .zmm19) (.reg .zmm28) mK2z) ∧
      RoundTrips (.evexCompressExpand false sz w (.reg .zmm20) (.mem m64) mK1) ∧
      RoundTrips (.evexCompressExpand true  sz w (.reg .zmm21) (.reg .zmm29) mK2z) ∧
      RoundTrips (.evexCompressExpand true  sz w (.mem m64)    (.reg .zmm30) mK1)) := by
  have h1 := check_wave3b_evex_moves_unary
  have h2 := check_wave3b_evex_bin_ternary_cmp
  have h3 := check_wave3b_evex_mask_bcast_lane_comp
  simp only [Bool.and_eq_true] at h1 h2 h3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro kind hkind w
    have hm := List.all_eq_true.mp (List.all_eq_true.mp h1.1.1.1.1.1.1.1.1.1.1 kind hkind) w (mem_allVecWidth w)
    simp only [Bool.and_eq_true] at hm
    exact ⟨roundTrips_of_check hm.1.1, roundTrips_of_check hm.1.2, roundTrips_of_check hm.2⟩
  · intro op hop w
    have hb := List.all_eq_true.mp (List.all_eq_true.mp h2.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1 op hop) w (mem_allVecWidth w)
    simp only [Bool.and_eq_true] at hb
    exact ⟨roundTrips_of_check hb.1, roundTrips_of_check hb.2⟩
  · intro op hop w
    have hb := List.all_eq_true.mp (List.all_eq_true.mp h2.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 op hop) w (mem_allVecWidth w)
    simp only [Bool.and_eq_true] at hb
    exact ⟨roundTrips_of_check hb.1, roundTrips_of_check hb.2⟩
  · intro op hop w
    have ht := List.all_eq_true.mp (List.all_eq_true.mp h2.1.1.1.1.1.2 op hop) w (mem_allVecWidth w)
    simp only [Bool.and_eq_true] at ht
    exact ⟨roundTrips_of_check ht.1, roundTrips_of_check ht.2⟩
  · intro kind hkind w
    have hc := List.all_eq_true.mp (List.all_eq_true.mp h2.1.2 kind hkind) w (mem_allVecWidth w)
    simp only [Bool.and_eq_true] at hc
    exact ⟨roundTrips_of_check hc.1, roundTrips_of_check hc.2⟩
  · intro sz w
    have hcv := List.all_eq_true.mp (List.all_eq_true.mp h3.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1 sz (mem_allSseElemSize sz)) w (mem_allVecWidth w)
    have hce := List.all_eq_true.mp (List.all_eq_true.mp h3.2 sz (mem_allSseElemSize sz)) w (mem_allVecWidth w)
    simp only [Bool.and_eq_true] at hcv hce
    exact ⟨roundTrips_of_check hcv.1, roundTrips_of_check hcv.2,
           roundTrips_of_check hce.1.1.1, roundTrips_of_check hce.1.1.2,
           roundTrips_of_check hce.1.2, roundTrips_of_check hce.2⟩

/-- Illegal Wave 3B VEX opmask and EVEX encodings fail closed (`decode = none`). -/
public theorem decode_rejects_illegal_wave3b :
    -- EVEX fixed-bit violations: mm=00, p0[3:2]!=00, p1[2]=0, L'L=11
    decode [0x62#8, 0xF0#8, 0x7D#8, 0x48#8, 0xFE#8, 0xC1#8] = none ∧
    decode [0x62#8, 0xF5#8, 0x7D#8, 0x48#8, 0xFE#8, 0xC1#8] = none ∧
    decode [0x62#8, 0xF1#8, 0x79#8, 0x48#8, 0xFE#8, 0xC1#8] = none ∧
    decode [0x62#8, 0xF1#8, 0x7D#8, 0x68#8, 0xFE#8, 0xC1#8] = none ∧
    -- EVEX.z = 1 with k0 (aaa = 0) -> #UD
    decode [0x62#8, 0xF1#8, 0x7D#8, 0xC8#8, 0xFE#8, 0xC1#8] = none ∧
    -- EVEX.z = 1 on memory store (VMOVDQU32 [rdi]{k1}{z}, zmm0) -> #UD
    decode [0x62#8, 0xF1#8, 0x7E#8, 0xC9#8, 0x7F#8, 0x07#8] = none ∧
    -- EVEX.b = 1 on register operand or on non-broadcast tuple (VPADDB [rdi]{1to...}) -> #UD
    decode [0x62#8, 0xF1#8, 0x7D#8, 0x58#8, 0xFE#8, 0xC1#8] = none ∧
    decode [0x62#8, 0xF1#8, 0x7D#8, 0x58#8, 0xFC#8, 0x07#8] = none ∧
    -- EVEX.aaa != 0 on unmasked op (VAESENC zmm0{k1}, zmm1, zmm2) -> #UD
    decode [0x62#8, 0xF2#8, 0x75#8, 0x49#8, 0xDC#8, 0xC2#8] = none ∧
    -- VPERMD at 128-bit (L'L=00) -> #UD
    decode [0x62#8, 0xF2#8, 0x75#8, 0x08#8, 0x36#8, 0xC2#8] = none ∧
    -- VBROADCASTI32X8 at 256-bit (L'L=01) -> #UD
    decode [0x62#8, 0xF2#8, 0x7D#8, 0x28#8, 0x5B#8, 0x07#8] = none ∧
    -- Opmask KMOVW with L=1 (7C) or KANDW with L=0 (78) or vvvv[3]=1 (3C) -> #UD
    decode [0xC4#8, 0xE1#8, 0x7C#8, 0x90#8, 0xC1#8] = none ∧
    decode [0xC4#8, 0xE1#8, 0x78#8, 0x41#8, 0xC2#8] = none ∧
    decode [0xC4#8, 0xE1#8, 0x3C#8, 0x41#8, 0xC2#8] = none := by
  decide +kernel

/-- Invalid Wave 3B AST combinations fail closed in `encode`. -/
public theorem encode_rejects_invalid_wave3b :
    encode (.evexMove (.vmovdqa .b8) .w512 (.reg .zmm0) (.reg .zmm1) {}) = none ∧
    encode (.evexBin (.vpadd .d32) .w512 .zmm0 .zmm1 (.reg .zmm2)
      { mask := .k0, zeroing := true }) = none ∧
    encode (.evexBin (.vpadd .b8) .w512 .zmm0 .zmm1 (.mem { base := some .rdi })
      { broadcast := true }) = none ∧
    encode (.evexBin (.vaes .enc) .w512 .zmm0 .zmm1 (.reg .zmm2) { mask := .k1 }) = none ∧
    encode (.evexBin (.vperm .d32) .w128 .zmm0 .zmm1 (.reg .zmm2) {}) = none ∧
    encode (.evexMove (.vmovdqu .d32) .w512 (.mem { base := some .rdi }) (.reg .zmm0)
      { mask := .k1, zeroing := true }) = none := by
  decide +kernel

end X86.Testing.Proofs
