/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.V4.L1StateRel
public import ProofLib.X86.SymExec.StepShapes
import ProofLib.Core.V4.Core.Eval
import ProofLib.Core.V4.WP.Algebra
import ProofLib.X86.Logic.Hoare
import ProofLib.X86.Sep.Tactics

/-!
# Unified x86-64 SSE2 & Scalar-FP Lowering Rules (`ProofLib.X86.Lowering.RulesSimd`)

- **Layer / Role**: Untrusted x86-64 lowering infrastructure (`prooflib-x86`, `Role::Proof`).
- **Purpose**: Single non-duplicated lowering stack for SSE2 packed-integer, XMM-GPR transfer,
  scalar move, and scalar IEEE-754 floating-point instructions over `X86.execInstPure`,
  `X86.instEffects`, and ProofLib V4 (`x86V4Arch` + extended `x86SimdIslandSpec`/`x86SimdV4Arch`):
  1. Machine single-step rules (`X86.Reaches`) for `movdqu`/`movdqa`/`movups`/`movaps`,
     `pxor`/`por`/`pand`/`pandn`, `pcmpeqb`/`padd*`/`psub*` (reg-reg & 16-byte-aligned reg-mem
     plus `#GP` fault), `pmovmskb`, `movd`/`movq`, `movsd`/`movss`, and scalar FP
     (`addsd`/`subsd`/`mulsd`/`divsd`/`ucomisd`/`cvtsi2sd`/`cvttsd2si`);
  2. `.classicCt` constant-time effect soundness (`sseInt_instEffects_ctSafe`)
     and fail-closed `.varTime` witness for scalar FP (`sseFp_instEffects_varTime`);
  3. Direct V4 L0→L1 rules (`X86L1StepSim`/`X86L1StepSimG`) for core-expressible SSE moves
     (`movdqu`/`movdqa`/`movups`/`movaps` reg-reg, `movsd`/`movss` reg-reg/load/store) and
     table-driven pure islands (`x86SimdIslandSpec`, `x86SimdV4Arch`) covering DIT-safe SSE2
     and `.erased`-only scalar FP (failing closed to `⌜False⌝` in `.traced` CT mode).
-/

set_option autoImplicit false

public section

namespace ProofLib.X86.Lowering

open ProofLib.V4 ProofLib.X86.V4 AtomSep
open _root_.X86 (Reg64 XmmReg OpSize SseMoveKind SseBitOp SsePackedIntOp SseFpBinOp SseScalarWidth
  X86Regs FpRoundMode baseDispAddr)
open scoped X86.SepNotation

/-! ## 1. Pure Semantic Helpers & Local Register/Memory Plumbing -/

/-- Pure 128-bit bitwise evaluation matching `X86.evalSseBitwise`. -/
@[expose] def evalSseBitOp (op : SseBitOp) (a b : BitVec 128) : BitVec 128 :=
  match op with
  | .xorps | .xorpd | .pxor => a ^^^ b
  | .orps  | .orpd  | .por  => a ||| b
  | .andps | .andpd | .pand => a &&& b
  | .andnps | .andnpd | .pandn => (~~~a) &&& b

/-- Pure 64-bit scalar IEEE-754 binary evaluation matching `X86.evalSseFpBin`. -/
@[expose] def evalSseFpBin64 (op : SseFpBinOp) (a b : BitVec 64) (rm : FpRoundMode) :
    BitVec 64 × BitVec 32 :=
  match op with
  | .add => X86.addsd a b rm
  | .sub => X86.subsd a b rm
  | .mul => X86.mulsd a b rm
  | .div => X86.divsd a b rm
  | .min => X86.minsd a b
  | .max => X86.maxsd a b

private theorem regFile_get_set_eq (rf : X86.RegFile) (r : Reg64) (v : BitVec 64) :
    (rf.set r v).get r = v := by cases r <;> rfl

private theorem regFile_get_set_ne (rf : X86.RegFile) {r r' : Reg64} (hne : r' ≠ r) (v : BitVec 64) :
    (rf.set r v).get r' = rf.get r' := by
  cases r <;> cases r' <;> first | exact absurd rfl hne | rfl

private theorem xmmFile_get_set_eq (xf : X86.XmmRegFile) (r : XmmReg) (v : BitVec 128) :
    (xf.set r v).get r = v := by cases r <;> rfl

private theorem xmmFile_get_set_ne (xf : X86.XmmRegFile) {r r' : XmmReg} (hne : r' ≠ r) (v : BitVec 128) :
    (xf.set r v).get r' = xf.get r' := by
  cases r <;> cases r' <;> first | exact absurd rfl hne | rfl

private theorem evalAddr_baseDisp {OsExt VmExt : Type} (s : X86.CpuState OsExt VmExt)
    (base : Reg64) (disp : BitVec 64) (n : Nat) :
    X86.evalAddr s (baseDispAddr base disp) n = s.readReg64 base + disp := by
  simp [X86.evalAddr, X86.evalEffectiveOffset, baseDispAddr]

private theorem x86LocEnv_writeReg64_ne (rb : X86Regs) (r : Reg64) (v : BitVec 64)
    {l : X86Loc} (hne : l ≠ .gpr r) :
    x86LocEnv (rb.writeReg64 r v) l = x86LocEnv rb l := by
  cases l with
  | gpr r' => simp [x86LocEnv, X86Regs.readReg64, X86Regs.writeReg64,
      regFile_get_set_ne _ (fun h => hne (congrArg X86Loc.gpr h))]
  | xmm _ | ymmHi _ => rfl
  | flag f => cases f <;> rfl

private theorem x86LocEnv_writeXmm_ne (rb : X86Regs) (x : XmmReg) (v : BitVec 128)
    {l : X86Loc} (hne : l ≠ .xmm x) :
    x86LocEnv (rb.writeXmm x v) l = x86LocEnv rb l := by
  cases l with
  | gpr _ | ymmHi _ => rfl
  | flag f => cases f <;> rfl
  | xmm x' => simp [x86LocEnv, X86Regs.readXmm, X86Regs.writeXmm,
      xmmFile_get_set_ne _ (fun h => hne (congrArg X86Loc.xmm h))]

private theorem regFile_eq_of_agreeExcept_zero {rf1 rf2 : X86.RegFile}
    (h : X86.RegFile.agreeExcept 0#16 rf1 rf2) : rf2 = rf1 := by
  have h0 : ∀ r : Reg64, rf2.get r = rf1.get r := fun r => (h r (by simp)).symm
  exact X86.RegFile.ext (h0 .rax) (h0 .rcx) (h0 .rdx) (h0 .rbx) (h0 .rsp) (h0 .rbp) (h0 .rsi)
    (h0 .rdi) (h0 .r8) (h0 .r9) (h0 .r10) (h0 .r11) (h0 .r12) (h0 .r13) (h0 .r14) (h0 .r15)

private theorem rflags_eq_of_agreeExcept_none {f1 f2 : X86.RFlags}
    (h : X86.RFlags.agreeExcept X86.RFlagsMask.none f1 f2) : f2 = f1 := by
  rcases h with ⟨hcf, hpf, haf, hzf, hsf, hof, hdf⟩
  exact X86.RFlags.ext (hcf rfl).symm (hpf rfl).symm (haf rfl).symm
    (hzf rfl).symm (hsf rfl).symm (hof rfl).symm hdf.symm

private theorem read32_of_memBs {m : X86.Memory} {addr : BitVec 64} {memBs : List (BitVec 8)}
    (hlen : memBs.length = 4)
    (hread : ∀ (i : Nat) (hi : i < memBs.length), m.read8 (addr + BitVec.ofNat 64 i) = memBs[i]'hi) :
    m.read32 addr = AsmCore.word32OfBytesLE memBs 0 := by
  rcases memBs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩ <;> try simp at hlen
  simp only [AsmCore.Mem.read32, AsmCore.word32OfBytesLE]
  rw [hread 0 (by simp), hread 1 (by simp), hread 2 (by simp), hread 3 (by simp)]; rfl

private theorem read64_of_memBs {m : X86.Memory} {addr : BitVec 64} {memBs : List (BitVec 8)}
    (hlen : memBs.length = 8)
    (hread : ∀ (i : Nat) (hi : i < memBs.length), m.read8 (addr + BitVec.ofNat 64 i) = memBs[i]'hi) :
    m.read64 addr = AsmCore.word64OfBytesLE memBs 0 := by
  rcases memBs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try simp at hlen
  simp only [AsmCore.Mem.read64, AsmCore.word64OfBytesLE, AsmCore.word32OfBytesLE,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  rw [hread 0 (by simp), hread 1 (by simp), hread 2 (by simp), hread 3 (by simp),
      hread 4 (by simp), hread 5 (by simp), hread 6 (by simp), hread 7 (by simp)]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hc : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) ∨
      (32 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 48) ∨ (48 ≤ i ∧ i < 56) ∨ (56 ≤ i ∧ i < 64) := by omega
  rcases hc with h | h | h | h | h | h | h | h <;>
    (simp only [BitVec.getLsbD_append, List.getElem_cons_zero, List.getElem_cons_succ]
     repeat first | rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))] | rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
     try first | rfl | (congr 1; omega))

private theorem read128_of_memBs {m : X86.Memory} {addr : BitVec 64} {memBs : List (BitVec 8)}
    (hlen : memBs.length = 16)
    (hread : ∀ (i : Nat) (hi : i < memBs.length), m.read8 (addr + BitVec.ofNat 64 i) = memBs[i]'hi) :
    m.read128 addr = AsmCore.word128OfBytesLE memBs 0 := by
  have hlo : m.read64 addr = AsmCore.word64OfBytesLE (memBs.take 8) 0 :=
    read64_of_memBs (by simp [hlen]) fun i hi => by
      simpa [List.getElem_take] using hread i (by simp [hlen] at hi; omega)
  have hhi : m.read64 (addr + 8#64) = AsmCore.word64OfBytesLE (memBs.drop 8) 0 :=
    read64_of_memBs (by simp [hlen]) fun i hi => by
      have ha : addr + 8#64 + BitVec.ofNat 64 i = addr + BitVec.ofNat 64 (8 + i) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp
      rw [ha, hread (8 + i) (by simp [hlen] at hi; omega)]; simp [List.getElem_drop]
  have hT : ∀ j, j < 8 → (memBs.take 8).getD j 0#8 = memBs.getD j 0#8 := fun j hj => by simp [List.getD, hj]
  have hD : ∀ j, (memBs.drop 8).getD j 0#8 = memBs.getD (8 + j) 0#8 := fun j => by simp [List.getD, List.getElem?_drop]
  rw [AsmCore.Mem.read128, hlo, hhi]
  simp only [AsmCore.word128OfBytesLE, AsmCore.word64OfBytesLE, AsmCore.word32OfBytesLE, Nat.zero_add,
    hT 0 (by decide), hT 1 (by decide), hT 2 (by decide), hT 3 (by decide),
    hT 4 (by decide), hT 5 (by decide), hT 6 (by decide), hT 7 (by decide),
    hD 0, hD 1, hD 2, hD 3, hD 4, hD 5, hD 6, hD 7]

private theorem reaches_strip_agreeExcept {cfg : X86.RunCfg} {pc nextPc : BitVec 64}
    {P R : X86.SepProp} {rb' : X86Regs}
    (h : X86.Reaches cfg pc P
      (fun pc' => ⌜pc' = nextPc⌝ ∗ (∃ₛ rbF, ⌜X86Regs.agreeExcept 0#16 X86.RFlagsMask.none rb' rbF⌝ ∗ X86.regsOwn rbF) ∗ R)) :
    X86.Reaches cfg pc P (fun pc' => ⌜pc' = nextPc⌝ ∗ X86.regsOwn rb' ∗ R) := by
  apply X86.reaches_conseq X86.Entails.rfl _ h
  intro pc'; apply X86.sepConj_mono_right; apply X86.sepConj_mono_left
  apply X86.sepExists_elim; intro rbF; apply X86.pure_sepConj_elim_left; intro hag
  rw [X86Regs.agreeExcept_zero_iff.mp hag]; exact X86.Entails.rfl

private theorem bvInsertBits_low64_128 (old src : BitVec 128) :
    bvInsertBits 0 64 old src = X86.mergeLow64 old (src.extractLsb' 0 64) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hm : (0xffffffffffffffff#128).getLsbD i = decide (i < 64) := by
    have h1 : (BitVec.ofNat 128 (2 ^ 64 - 1)).getLsbD i = decide (i < 64) := by
      rw [BitVec.getLsbD_ofNat]; simp only [hi, decide_true, Bool.true_and, Nat.testBit_two_pow_sub_one]
    exact h1
  simp only [bvInsertBits, X86.mergeLow64, BitVec.shiftLeft_zero, BitVec.getLsbD_or,
    BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb',
    hi, decide_true, Bool.true_and, Nat.zero_add,
    show BitVec.ofNat 128 (2 ^ 64 - 1) = 0xffffffffffffffff#128 from rfl, hm]
  by_cases hlt : i < 64 <;> simp [hlt]

private theorem bvInsertBits_low32_128 (old src : BitVec 128) :
    bvInsertBits 0 32 old src = X86.mergeLow32 old (src.extractLsb' 0 32) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hm : (0xffffffff#128).getLsbD i = decide (i < 32) := by
    have h1 : (BitVec.ofNat 128 (2 ^ 32 - 1)).getLsbD i = decide (i < 32) := by
      rw [BitVec.getLsbD_ofNat]; simp only [hi, decide_true, Bool.true_and, Nat.testBit_two_pow_sub_one]
    exact h1
  simp only [bvInsertBits, X86.mergeLow32, BitVec.shiftLeft_zero, BitVec.getLsbD_or,
    BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb',
    hi, decide_true, Bool.true_and, Nat.zero_add,
    show BitVec.ofNat 128 (2 ^ 32 - 1) = 0xffffffff#128 from rfl, hm]
  by_cases hlt : i < 32 <;> simp [hlt]

private theorem step_mem_write_uninit_det {cfg : X86.RunCfg} {pc nextPc addr : BitVec 64} {n : Nat}
    {bs : List (BitVec 8)} {inst : X86.Instr} {rb rb' : X86Regs} {bsNew : List (BitVec 8)}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length)) (hn : bsNew.length = n) (hbound : n ≤ 2 ^ 64)
    (heval : ∀ s : X86.State, s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
      s.mem.canWrite addr n = true →
      (let res := X86.execInstPure inst bs.length s
       res.state.status = .Running ∧ res.state.rip = nextPc ∧ X86Regs.ofState res.state = rb' ∧
       res.state.mem = s.mem.writeBytes addr bsNew ∧ res.state.fsBase = s.fsBase ∧
       res.state.gsBase = s.gsBase ∧ res.state.os = s.os ∧ res.undefGpr = 0#16 ∧
       res.undefFlags = X86.RFlagsMask.none))
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl)
    (hnoLdmxcsr : X86.isLdmxcsr inst = false := by rfl) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToUninit addr n)
      (fun pc' => ⌜pc' = nextPc⌝ ∗ X86.regsOwn rb' ∗ X86.ptsTo addr .full bsNew) := by
  subst hn
  exact reaches_strip_agreeExcept (X86.Reaches.step_mem_write_uninit hext hpos hle15 hdec (fun s h1 h2 h3 h4 => by
    have ⟨a1, a2, a3, am, a4, a5, a6, a7, a8⟩ := heval s h1 h2 h3 h4
    exact ⟨a1, a2, a3, fun a => am ▸ X86.mem_writeBytes_perm s.mem addr bsNew a,
      fun a => am ▸ X86.mem_writeBytes_anon s.mem addr bsNew a,
      fun i hi => am ▸ X86.mem_writeBytes_in s.mem addr bsNew hbound i hi,
      fun a ho => am ▸ X86.mem_writeBytes_cells_out s.mem addr bsNew hbound ho,
      a4, a5, a6, a7, a8⟩) hdet hnoHi32 hnoLdmxcsr)

private theorem step_mem_read_det {cfg : X86.RunCfg} {pc nextPc addr : BitVec 64}
    {bs memBs : List (BitVec 8)} {inst : X86.Instr} {rb rb' : X86Regs} {q : Dfrac}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (heval : ∀ s : X86.State, s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
      s.mem.canRead addr memBs.length = true →
      (∀ (i : Nat) (hi : i < memBs.length), s.mem.read8 (addr + BitVec.ofNat 64 i) = memBs[i]'hi) →
      (let res := X86.execInstPure inst bs.length s
       res.state.status = .Running ∧ res.state.rip = nextPc ∧ X86Regs.ofState res.state = rb' ∧
       res.state.mem = s.mem ∧ res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧
       res.state.os = s.os ∧ res.undefGpr = 0#16 ∧ res.undefFlags = X86.RFlagsMask.none))
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl)
    (hnoLdmxcsr : X86.isLdmxcsr inst = false := by rfl) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsTo addr q memBs)
      (fun pc' => ⌜pc' = nextPc⌝ ∗ X86.regsOwn rb' ∗ X86.ptsTo addr q memBs) :=
  reaches_strip_agreeExcept (X86.Reaches.step_mem_read hext hpos hle15 hdec heval hdet hnoHi32 hnoLdmxcsr)

/-! ## 2. Machine Single-Step Rules (`X86.Reaches`): SSE2 & Scalar FP -/

/-- `movdqu`/`movdqa`/`movups`/`movaps xmm, xmm` single step. -/
theorem step_sse_move128_reg {cfg : X86.RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {kind : SseMoveKind} {dst src : XmmReg} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.sseMove128 kind (.xmm dst) (.xmm src), bs.length)) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗ X86.regsOwn (rb.writeXmm dst (rb.readXmm src))) :=
  X86.reaches_step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => by
    subst hrb; (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalSseMove128, X86.readXmmRm128, X86.EvalResult.pure,
      X86.CpuState.writeXmm, X86.CpuState.readXmm, X86.CpuState.setRip, X86Regs.ofState, X86Regs.writeXmm, X86Regs.readXmm, hrun, hrip])

/-- `pxor`/`por`/`pand`/`pandn` (and `xorps`..`andnpd`) register-register single step. -/
theorem step_sse_bitwise_reg {cfg : X86.RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {op : SseBitOp} {dst src : XmmReg} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.sseBitwise op dst (.xmm src), bs.length)) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeXmm dst (evalSseBitOp op (rb.readXmm dst) (rb.readXmm src)))) :=
  X86.reaches_step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => by
    subst hrb; cases op <;> (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalSseBitwise, evalSseBitOp, X86.readXmmRm128,
      X86.EvalResult.pure, X86.CpuState.writeXmm, X86.CpuState.readXmm, X86.CpuState.setRip, X86Regs.ofState, X86Regs.writeXmm, X86Regs.readXmm, hrun, hrip])

/-- `pxor`/`por`/`pand`/`pandn` aligned memory-operand single step. -/
theorem step_sse_bitwise_mem {cfg : X86.RunCfg} {pc disp : BitVec 64} {bs memBs : List (BitVec 8)}
    {op : SseBitOp} {dst : XmmReg} {base : Reg64} {rb : X86Regs} {q : Dfrac}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.sseBitwise op dst (.mem (baseDispAddr base disp)), bs.length))
    (hlen : memBs.length = 16) (halign : ((rb.readReg64 base + disp) &&& 0xf#64) = 0#64) :
    let addr := rb.readReg64 base + disp; let v := AsmCore.word128OfBytesLE memBs 0
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsTo addr q memBs)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeXmm dst (evalSseBitOp op (rb.readXmm dst) v)) ∗ X86.ptsTo addr q memBs) :=
  step_mem_read_det hext hpos hle15 hdec fun s hrun hrip hrb hcan hread => by
    subst hrb; have hcan16 : s.mem.canRead (s.regs.get base + disp) 16 = true := by simpa [hlen, X86Regs.ofState, X86Regs.readReg64] using hcan
    have halign' : ((s.regs.get base + disp) &&& 0xf#64) = 0#64 := halign
    have hrm : X86.readXmmRm128 s (.mem (baseDispAddr base disp)) bs.length true = .ok (AsmCore.word128OfBytesLE memBs 0) := by
      simp [X86.readXmmRm128, X86.readMem128, evalAddr_baseDisp, X86.CpuState.readReg64, halign', hcan16, read128_of_memBs hlen (by simpa [X86Regs.ofState, X86Regs.readReg64] using hread)]
    cases op <;> (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalSseBitwise, evalSseBitOp, hrm, X86.EvalResult.pure,
      X86.CpuState.writeXmm, X86.CpuState.readXmm, X86.CpuState.setRip, X86Regs.ofState, X86Regs.writeXmm, X86Regs.readXmm, hrun, hrip])

/-- Packed integer SSE2 (`pcmpeqb`, `paddb`/`paddd`/`paddq`, `psubb`, ...) reg-reg single step. -/
theorem step_sse_packedInt_reg {cfg : X86.RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {op : SsePackedIntOp} {dst src : XmmReg} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.ssePackedInt op dst (.xmm src), bs.length)) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeXmm dst (X86.computePackedInt op (rb.readXmm dst) (rb.readXmm src)))) :=
  X86.reaches_step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => by
    subst hrb; (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalSsePackedInt, X86.readXmmRm128, X86.EvalResult.pure,
      X86.CpuState.writeXmm, X86.CpuState.readXmm, X86.CpuState.setRip, X86Regs.ofState, X86Regs.writeXmm, X86Regs.readXmm, hrun, hrip])

/-- Packed integer SSE2 (`pcmpeqb`, `padd*`, `psub*`, ...) aligned memory-operand single step. -/
theorem step_sse_packedInt_mem {cfg : X86.RunCfg} {pc disp : BitVec 64} {bs memBs : List (BitVec 8)}
    {op : SsePackedIntOp} {dst : XmmReg} {base : Reg64} {rb : X86Regs} {q : Dfrac}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.ssePackedInt op dst (.mem (baseDispAddr base disp)), bs.length))
    (hlen : memBs.length = 16) (halign : ((rb.readReg64 base + disp) &&& 0xf#64) = 0#64) :
    let addr := rb.readReg64 base + disp; let v := AsmCore.word128OfBytesLE memBs 0
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsTo addr q memBs)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeXmm dst (X86.computePackedInt op (rb.readXmm dst) v)) ∗ X86.ptsTo addr q memBs) :=
  step_mem_read_det hext hpos hle15 hdec fun s hrun hrip hrb hcan hread => by
    subst hrb; have hcan16 : s.mem.canRead (s.regs.get base + disp) 16 = true := by simpa [hlen, X86Regs.ofState, X86Regs.readReg64] using hcan
    have halign' : ((s.regs.get base + disp) &&& 0xf#64) = 0#64 := halign
    have hrm : X86.readXmmRm128 s (.mem (baseDispAddr base disp)) bs.length true = .ok (AsmCore.word128OfBytesLE memBs 0) := by
      simp [X86.readXmmRm128, X86.readMem128, evalAddr_baseDisp, X86.CpuState.readReg64, halign', hcan16, read128_of_memBs hlen (by simpa [X86Regs.ofState, X86Regs.readReg64] using hread)]
    (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalSsePackedInt, hrm, X86.EvalResult.pure,
      X86.CpuState.writeXmm, X86.CpuState.readXmm, X86.CpuState.setRip, X86Regs.ofState, X86Regs.writeXmm, X86Regs.readXmm, hrun, hrip])

/-- `pmovmskb r64, xmm` single step (16-bit byte-MSB mask extraction). -/
theorem step_pmovmskb {cfg : X86.RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst : Reg64} {src : XmmReg} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.pmovmskb dst src, bs.length)) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeReg64 dst (X86.computePmovmskbAux (rb.readXmm src) 16 0#64))) :=
  X86.reaches_step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => by
    subst hrb; (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.EvalResult.pure, X86.CpuState.writeReg64,
      X86.CpuState.readXmm, X86.CpuState.setRip, X86Regs.ofState, X86Regs.writeReg64, X86Regs.readXmm, hrun, hrip])

/-- `movd xmm, r32` single step (zero-extends low 32 bits of GPR into 128-bit XMM). -/
theorem step_movd_to_xmm_reg {cfg : X86.RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst : XmmReg} {src : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.movdToXmm dst (.reg src), bs.length)) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeXmm dst (((rb.readReg32 src).zeroExtend 64).zeroExtend 128))) :=
  X86.reaches_step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => by
    subst hrb; (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.readRmOperand, X86.CpuState.readRegSize, X86.CpuState.readReg32,
      X86.CpuState.writeXmm, X86.CpuState.setRip, X86.EvalResult.pure, X86Regs.ofState, X86Regs.writeXmm, X86Regs.readReg32, hrun, hrip])

/-- `movd r32, xmm` single step (zero-extends low 32 bits of XMM into 64-bit GPR). -/
theorem step_movd_from_xmm_reg {cfg : X86.RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst : Reg64} {src : XmmReg} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.movdFromXmm (.reg dst) src, bs.length)) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeReg32 dst ((rb.readXmm src).extractLsb' 0 32))) :=
  X86.reaches_step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => by
    subst hrb; (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.writeRmOperand, X86.CpuState.writeRegSize, X86.CpuState.writeReg32,
      X86.CpuState.readXmm, X86.CpuState.setRip, X86.EvalResult.pure, X86Regs.ofState, X86Regs.writeReg32, X86Regs.readXmm, hrun, hrip])

/-- `movq xmm, r64` single step (zero-extends 64-bit GPR into 128-bit XMM). -/
theorem step_movq_to_xmm_reg {cfg : X86.RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst : XmmReg} {src : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.movqToXmm dst (.reg src), bs.length)) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeXmm dst ((rb.readReg64 src).zeroExtend 128))) :=
  X86.reaches_step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => by
    subst hrb; (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.readRmOperand, X86.CpuState.readRegSize, X86.CpuState.readReg64,
      X86.CpuState.writeXmm, X86.CpuState.setRip, X86.EvalResult.pure, X86Regs.ofState, X86Regs.writeXmm, X86Regs.readReg64, hrun, hrip])

/-- `movq r64, xmm` single step (extracts low 64 bits of XMM into 64-bit GPR). -/
theorem step_movq_from_xmm_reg {cfg : X86.RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst : Reg64} {src : XmmReg} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.movqFromXmm (.reg dst) src, bs.length)) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeReg64 dst ((rb.readXmm src).extractLsb' 0 64))) :=
  X86.reaches_step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => by
    subst hrb; (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.writeRmOperand, X86.CpuState.writeRegSize, X86.CpuState.writeReg64,
      X86.CpuState.readXmm, X86.CpuState.setRip, X86.EvalResult.pure, X86Regs.ofState, X86Regs.writeReg64, X86Regs.readXmm, hrun, hrip])

/-- `movsd xmm, xmm` single step (merges low 64 bits, preserving `[127:64]`). -/
theorem step_movsd_reg {cfg : X86.RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst src : XmmReg} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.movsd (.xmm dst) (.xmm src), bs.length)) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeXmm dst (X86.mergeLow64 (rb.readXmm dst) ((rb.readXmm src).extractLsb' 0 64)))) :=
  X86.reaches_step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => by
    subst hrb; (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalMovScalar, X86.EvalResult.pure,
      X86.CpuState.writeXmm, X86.CpuState.readXmm, X86.CpuState.setRip, X86Regs.ofState, X86Regs.writeXmm, X86Regs.readXmm, hrun, hrip])

/-- `movss xmm, xmm` single step (merges low 32 bits, preserving `[127:32]`). -/
theorem step_movss_reg {cfg : X86.RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst src : XmmReg} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.movss (.xmm dst) (.xmm src), bs.length)) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeXmm dst (X86.mergeLow32 (rb.readXmm dst) ((rb.readXmm src).extractLsb' 0 32)))) :=
  X86.reaches_step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => by
    subst hrb; (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalMovScalar, X86.EvalResult.pure,
      X86.CpuState.writeXmm, X86.CpuState.readXmm, X86.CpuState.setRip, X86Regs.ofState, X86Regs.writeXmm, X86Regs.readXmm, hrun, hrip])

/-- `movsd xmm, [base + disp]` single step (loads 64 bits and zeroes `[127:64]`). -/
theorem step_movsd_load {cfg : X86.RunCfg} {pc disp : BitVec 64} {bs memBs : List (BitVec 8)}
    {dst : XmmReg} {base : Reg64} {rb : X86Regs} {q : Dfrac}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.movsd (.xmm dst) (.mem (baseDispAddr base disp)), bs.length)) (hlen : memBs.length = 8) :
    let addr := rb.readReg64 base + disp; let v := AsmCore.word64OfBytesLE memBs 0
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsTo addr q memBs)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeXmm dst (v.zeroExtend 128)) ∗ X86.ptsTo addr q memBs) :=
  step_mem_read_det hext hpos hle15 hdec fun s hrun hrip hrb hcan hread => by
    subst hrb; have hcan8 : s.mem.canRead (s.regs.get base + disp) 8 = true := by simpa [hlen, X86Regs.ofState, X86Regs.readReg64] using hcan
    (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalMovScalar, evalAddr_baseDisp, X86.readOpSize,
      X86.CpuState.readReg64, hcan8, read64_of_memBs hlen (by simpa [X86Regs.ofState, X86Regs.readReg64] using hread), X86.EvalResult.pure, X86.CpuState.writeXmm, X86.CpuState.setRip,
      X86Regs.ofState, X86Regs.writeXmm, hrun, hrip])

/-- `movss xmm, [base + disp]` single step (loads 32 bits and zeroes `[127:32]`). -/
theorem step_movss_load {cfg : X86.RunCfg} {pc disp : BitVec 64} {bs memBs : List (BitVec 8)}
    {dst : XmmReg} {base : Reg64} {rb : X86Regs} {q : Dfrac}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.movss (.xmm dst) (.mem (baseDispAddr base disp)), bs.length)) (hlen : memBs.length = 4) :
    let addr := rb.readReg64 base + disp; let v := AsmCore.word32OfBytesLE memBs 0
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsTo addr q memBs)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeXmm dst ((v.zeroExtend 64).zeroExtend 128)) ∗ X86.ptsTo addr q memBs) :=
  step_mem_read_det hext hpos hle15 hdec fun s hrun hrip hrb hcan hread => by
    subst hrb; have hcan4 : s.mem.canRead (s.regs.get base + disp) 4 = true := by simpa [hlen, X86Regs.ofState, X86Regs.readReg64] using hcan
    (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalMovScalar, evalAddr_baseDisp, X86.readOpSize,
      X86.CpuState.readReg64, hcan4, read32_of_memBs hlen (by simpa [X86Regs.ofState, X86Regs.readReg64] using hread), X86.EvalResult.pure, X86.CpuState.writeXmm, X86.CpuState.setRip,
      X86Regs.ofState, X86Regs.writeXmm, hrun, hrip])

/-- `movsd [base + disp], xmm` single step (stores low 64 bits to memory). -/
theorem step_movsd_store {cfg : X86.RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {base : Reg64} {src : XmmReg} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.movsd (.mem (baseDispAddr base disp)) (.xmm src), bs.length)) :
    let addr := rb.readReg64 base + disp; let bsNew := AsmCore.leBytes64 ((rb.readXmm src).extractLsb' 0 64)
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToUninit addr 8)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗ X86.regsOwn rb ∗ X86.ptsTo addr .full bsNew) :=
  step_mem_write_uninit_det hext hpos hle15 hdec (by simp [AsmCore.leBytes64]) (by decide) fun s hrun hrip hrb hcan => by
    subst hrb; have hcan8 : s.mem.canWrite (s.regs.get base + disp) 8 = true := hcan
    (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalMovScalar, evalAddr_baseDisp, X86.writeOpSize,
      X86.CpuState.readReg64, X86.CpuState.readXmm, hcan8, X86.mem_write64_eq_writeBytes, X86.EvalResult.pure,
      X86.CpuState.setMem, X86.CpuState.setRip, X86Regs.ofState, X86Regs.readReg64, X86Regs.readXmm, hrun, hrip])

/-- `movss [base + disp], xmm` single step (stores low 32 bits to memory). -/
theorem step_movss_store {cfg : X86.RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {base : Reg64} {src : XmmReg} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.movss (.mem (baseDispAddr base disp)) (.xmm src), bs.length)) :
    let addr := rb.readReg64 base + disp; let bsNew := AsmCore.leBytes32 ((rb.readXmm src).extractLsb' 0 32)
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToUninit addr 4)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗ X86.regsOwn rb ∗ X86.ptsTo addr .full bsNew) :=
  step_mem_write_uninit_det hext hpos hle15 hdec (by simp [AsmCore.leBytes32]) (by decide) fun s hrun hrip hrb hcan => by
    subst hrb; have hcan4 : s.mem.canWrite (s.regs.get base + disp) 4 = true := hcan
    (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalMovScalar, evalAddr_baseDisp, X86.writeOpSize,
      X86.CpuState.readReg64, X86.CpuState.readXmm, hcan4, X86.mem_write32_eq_writeBytes, X86.EvalResult.pure,
      X86.CpuState.setMem, X86.CpuState.setRip, X86Regs.ofState, X86Regs.readReg64, X86Regs.readXmm, hrun, hrip])

/-- Scalar f64 binary FP (`addsd`/`subsd`/`mulsd`/`divsd`/`minsd`/`maxsd`) reg-reg single step. -/
theorem step_sse_fpBin_f64_reg {cfg : X86.RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {op : SseFpBinOp} {dst src : XmmReg} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.sseFpBin op .f64 dst (.xmm src), bs.length))
    (hmx : X86.mxcsrModeSupported rb.mxcsr = true) :
    let old := rb.readXmm dst
    let (res, fl) := evalSseFpBin64 op (old.extractLsb' 0 64) ((rb.readXmm src).extractLsb' 0 64) (FpRoundMode.ofMxcsr rb.mxcsr)
    let rb' : X86Regs := { rb.writeXmm dst (X86.mergeLow64 old res) with mxcsr := rb.mxcsr ||| fl }
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗ X86.regsOwn rb') :=
  X86.reaches_step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => by
    subst hrb; dsimp only [X86Regs.ofState] at hmx
    cases op <;> (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalSseFpBin, hmx, X86.readXmmRm64,
      X86.EvalResult.pure, X86.CpuState.writeXmm, X86.CpuState.readXmm, X86.CpuState.setMxcsr, X86.CpuState.setRip,
      X86Regs.ofState, X86Regs.writeXmm, X86Regs.readXmm, hrun, hrip])

/-- `ucomisd` / `comisd` reg-reg single step. -/
theorem step_sse_fpCmp_f64_reg {cfg : X86.RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {ordered : Bool} {lhs rhs : XmmReg} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.sseFpCmp ordered .f64 lhs (.xmm rhs), bs.length))
    (hmx : X86.mxcsrModeSupported rb.mxcsr = true) :
    let a := (rb.readXmm lhs).extractLsb' 0 64; let b := (rb.readXmm rhs).extractLsb' 0 64
    let r := if ordered then X86.comisd a b else X86.ucomisd a b
    let rf : X86.RFlags := { cf := r.cf, pf := r.pf, af := false, zf := r.zf, sf := false, of := false, df := rb.rflags.df }
    let rb' : X86Regs := { rb.setRFlags rf with mxcsr := rb.mxcsr ||| r.mxcsrFlags }
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗ X86.regsOwn rb') :=
  X86.reaches_step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => by
    subst hrb; dsimp only [X86Regs.ofState] at hmx
    dsimp only [X86.execInstPure, X86.execInstWithSvc]
    simp [X86.evalSseFpCmp, hmx, X86.readXmmRm64, X86.EvalResult.pure,
      X86.CpuState.readXmm, X86.CpuState.setRFlags, X86.CpuState.setMxcsr, X86.CpuState.setRip,
      X86Regs.ofState, X86Regs.setRFlags, X86Regs.readXmm, hrun, hrip]

/-- `cvtsi2sd xmm, r64/r32` single step. -/
theorem step_cvtsi2sd_reg {cfg : X86.RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {srcSz : OpSize} {dst : XmmReg} {src : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.cvtsi2s .f64 srcSz dst (.reg src), bs.length))
    (hmx : X86.mxcsrModeSupported rb.mxcsr = true) :
    let rm := FpRoundMode.ofMxcsr rb.mxcsr; let v := rb.readRegSize srcSz src
    let (res, fl) := if srcSz == .Q64 then X86.cvtsi2sd64 v rm else X86.cvtsi2sd32 (v.truncate 32) rm
    let rb' : X86Regs := { rb.writeXmm dst (X86.mergeLow64 (rb.readXmm dst) res) with mxcsr := rb.mxcsr ||| fl }
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗ X86.regsOwn rb') :=
  X86.reaches_step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => by
    subst hrb; dsimp only [X86Regs.ofState] at hmx
    cases srcSz <;> ((dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalCvtSi2S, hmx, X86.readRmOperand,
      X86.EvalResult.pure, X86.CpuState.readRegSize, X86.CpuState.readReg64, X86.CpuState.readReg32, X86.CpuState.readReg16, X86.CpuState.readReg8,
      X86.CpuState.writeXmm, X86.CpuState.readXmm, X86.CpuState.setMxcsr, X86.CpuState.setRip,
      X86Regs.ofState, X86Regs.readRegSize, X86Regs.readReg64, X86Regs.readReg32, X86Regs.readReg8, X86Regs.writeXmm, X86Regs.readXmm,
      show (OpSize.B8 == OpSize.Q64) = false from rfl, show (OpSize.W16 == OpSize.Q64) = false from rfl,
      show (OpSize.D32 == OpSize.Q64) = false from rfl, show (OpSize.Q64 == OpSize.Q64) = true from rfl, hrun, hrip]); exact ⟨rfl, rfl⟩)

/-- `cvttsd2si r64/r32, xmm` single step (truncating toward zero). -/
theorem step_cvttsd2si_reg {cfg : X86.RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dstSz : OpSize} {dst : Reg64} {src : XmmReg} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.cvtts2si .f64 dstSz dst (.xmm src), bs.length))
    (hmx : X86.mxcsrModeSupported rb.mxcsr = true) :
    let v := (rb.readXmm src).extractLsb' 0 64
    let (out64, fl) :=
      if dstSz == .Q64 then X86.cvtsd2si64 v .RTZ
      else let (r32, f) := X86.cvtsd2si32 v .RTZ; (r32.zeroExtend 64, f)
    let rb' : X86Regs := { rb.writeRegSize dstSz dst out64 with mxcsr := rb.mxcsr ||| fl }
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗ X86.regsOwn rb') :=
  X86.reaches_step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => by
    subst hrb; dsimp only [X86Regs.ofState] at hmx
    cases dstSz <;> (
      dsimp only [X86.execInstPure, X86.execInstWithSvc]
      simp [X86.evalCvtS2Si, hmx, X86.readXmmRm64, X86.EvalResult.pure,
        X86.CpuState.writeRegSize, X86.CpuState.writeReg64, X86.CpuState.writeReg32,
        X86.CpuState.writeReg16, X86.CpuState.writeReg8, X86.CpuState.setMxcsr,
        X86.CpuState.setRip, X86.CpuState.readXmm, X86Regs.ofState, X86Regs.readXmm,
        X86Regs.writeRegSize, X86Regs.writeReg64, X86Regs.writeReg32, X86Regs.writeReg8,
        hrun, hrip]
      exact ⟨rfl, rfl⟩)

/-! ## 3. `.classicCt` Constant-Time Effect Soundness & `.varTime` Fail-Closed Proofs -/

private theorem ctTrace?_memList {es : List X86.Effect}
    (h : ∀ e ∈ es, (∃ a n, e = .memRead a n) ∨ (∃ a n, e = .memWrite a n)) :
    AsmCore.ctTrace? es = some es := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    have he := h e (List.Mem.head rest)
    have hrest : List.mapM AsmCore.ctEffect? rest = some rest :=
      ih (fun x hx => h x (List.Mem.tail e hx))
    unfold AsmCore.ctTrace?
    rw [List.mapM_cons]
    rcases he with ⟨a, n, rfl⟩ | ⟨a, n, rfl⟩ <;> simp [AsmCore.ctEffect?, hrest]

private theorem xmmReadEff_mem_only (s : X86.State) (len n : Nat) (al : Bool) (op : X86.XmmRm) :
    ∀ e ∈ X86.xmmReadEff s len n al op, ∃ a k, e = .memRead a k := by
  intro e he; cases op with
  | xmm _ => simp [X86.xmmReadEff] at he
  | mem addr =>
    simp only [X86.xmmReadEff, X86.memReadEff] at he
    split at he
    · cases he
    · split at he
      · simp only [List.mem_singleton] at he; exact ⟨_, _, he⟩
      · cases he

private theorem xmmWriteEff_mem_only (s : X86.State) (len n : Nat) (al : Bool) (op : X86.XmmRm) :
    ∀ e ∈ X86.xmmWriteEff s len n al op, ∃ a k, e = .memWrite a k := by
  intro e he; cases op with
  | xmm _ => simp [X86.xmmWriteEff] at he
  | mem addr =>
    simp only [X86.xmmWriteEff, X86.memWriteEff] at he
    split at he
    · cases he
    · split at he
      · simp only [List.mem_singleton] at he; exact ⟨_, _, he⟩
      · cases he

private theorem rmReadEff_mem_only (s : X86.State) (len n : Nat) (op : X86.RmOperand) :
    ∀ e ∈ X86.rmReadEff s len n op, ∃ a k, e = .memRead a k := by
  intro e he; cases op with
  | reg _ | reg8 _ => simp [X86.rmReadEff] at he
  | mem addr =>
    simp only [X86.rmReadEff, X86.memReadEff] at he
    split at he
    · simp only [List.mem_singleton] at he; exact ⟨_, _, he⟩
    · cases he

private theorem rmWriteEff_mem_only (s : X86.State) (len n : Nat) (op : X86.RmOperand) :
    ∀ e ∈ X86.rmWriteEff s len n op, ∃ a k, e = .memWrite a k := by
  intro e he; cases op with
  | reg _ | reg8 _ => simp [X86.rmWriteEff] at he
  | mem addr =>
    simp only [X86.rmWriteEff, X86.memWriteEff] at he
    split at he
    · simp only [List.mem_singleton] at he; exact ⟨_, _, he⟩
    · cases he

/-- Integer SSE2 & XMM move instructions (`movdqu`/`movdqa`/`pxor`/`por`/`pand`/`pandn`/
    `pcmpeqb`/`padd*`/`psub*`/`pmovmskb`/`movd`/`movq`/`movsd`/`movss`) produce constant-time-safe
    `X86.instEffects` under `.classicCt` (zero `.nonDit`, zero `.varTime`). -/
theorem sseInt_instEffects_ctSafe (s s' : X86.State) (inst : X86.Instr) (len : Nat)
    (hinst :
      (∃ k d r, inst = .sseMove128 k d r) ∨
      (∃ op d r, inst = .sseBitwise op d r) ∨
      (∃ op d r, inst = .ssePackedInt op d r) ∨
      (∃ d r, inst = .pmovmskb d r) ∨
      (∃ d r, inst = .movdToXmm d r) ∨
      (∃ d r, inst = .movdFromXmm d r) ∨
      (∃ d r, inst = .movqToXmm d r) ∨
      (∃ d r, inst = .movqFromXmm d r) ∨
      (∃ d r, inst = .movsd d r) ∨
      (∃ d r, inst = .movss d r)) :
    X86.classicCtLeakVals s inst len = [] ∧
    AsmCore.ctTrace? (X86.instEffects s s' inst len) = some (X86.instEffects s s' inst len) := by
  rcases hinst with ⟨k, d, r, rfl⟩ | ⟨op, d, r, rfl⟩ | ⟨op, d, r, rfl⟩ | ⟨d, r, rfl⟩ |
      ⟨d, r, rfl⟩ | ⟨d, r, rfl⟩ | ⟨d, r, rfl⟩ | ⟨d, r, rfl⟩ | ⟨d, r, rfl⟩ | ⟨d, r, rfl⟩
  all_goals refine ⟨rfl, ?_⟩
  all_goals (unfold X86.instEffects X86.classicCtLeakVals; dsimp only [])
  · apply ctTrace?_memList; intro e he
    unfold X86.instEffectsBase at he; dsimp only [] at he
    cases d <;> cases r
    · dsimp only at he; exact Or.inr (xmmWriteEff_mem_only _ _ _ _ _ e he)
    · dsimp only at he
      split at he
      · rcases List.mem_cons.mp he with rfl | hrest
        · exact Or.inl ⟨_, _, rfl⟩
        · exact Or.inr (xmmWriteEff_mem_only _ _ _ _ _ e hrest)
      · cases he
    · dsimp only at he; exact Or.inr (xmmWriteEff_mem_only _ _ _ _ _ e he)
    · cases he
  · exact ctTrace?_memList fun e he => Or.inl (xmmReadEff_mem_only _ _ _ _ _ e he)
  · exact ctTrace?_memList fun e he => Or.inl (xmmReadEff_mem_only _ _ _ _ _ e he)
  · rfl
  · exact ctTrace?_memList fun e he => Or.inl (rmReadEff_mem_only _ _ _ _ e he)
  · exact ctTrace?_memList fun e he => Or.inr (rmWriteEff_mem_only _ _ _ _ e he)
  · exact ctTrace?_memList fun e he => Or.inl (rmReadEff_mem_only _ _ _ _ e he)
  · exact ctTrace?_memList fun e he => Or.inr (rmWriteEff_mem_only _ _ _ _ e he)
  · apply ctTrace?_memList; intro e he; unfold X86.instEffectsBase at he; dsimp only [] at he
    cases d <;> cases r <;> try cases he
    all_goals
      dsimp only at he
      rcases List.mem_append.mp he with h1 | h2
      · exact Or.inl (xmmReadEff_mem_only _ _ _ _ _ e h1)
      · exact Or.inr (xmmWriteEff_mem_only _ _ _ _ _ e h2)
  · apply ctTrace?_memList; intro e he; unfold X86.instEffectsBase at he; dsimp only [] at he
    cases d <;> cases r <;> try cases he
    all_goals
      dsimp only at he
      rcases List.mem_append.mp he with h1 | h2
      · exact Or.inl (xmmReadEff_mem_only _ _ _ _ _ e h1)
      · exact Or.inr (xmmWriteEff_mem_only _ _ _ _ _ e h2)

private theorem ctTrace?_none_of_mem_varTime {es : List X86.Effect} (h : X86.Effect.varTime ∈ es) :
    AsmCore.ctTrace? es = none := by
  induction es with
  | nil => cases h
  | cons e rest ih =>
    rcases List.mem_cons.mp h with rfl | hrest
    · unfold AsmCore.ctTrace?; rw [List.mapM_cons]; rfl
    · have ih' : List.mapM AsmCore.ctEffect? rest = none := ih hrest
      unfold AsmCore.ctTrace?; rw [List.mapM_cons]
      cases hEff : AsmCore.ctEffect? e with
      | none => simp
      | some _ => simp [ih']

/-- Scalar floating-point instructions (`addsd`/`subsd`/`mulsd`/`divsd`, `ucomisd`/`comisd`,
    `cvtsi2sd`, `cvttsd2si`) always emit `.varTime` in `X86.instEffects` and fail closed under
    `AsmCore.ctTrace?`. -/
theorem sseFp_instEffects_varTime (s s' : X86.State) (inst : X86.Instr) (len : Nat)
    (hinst :
      (∃ op w d r, inst = .sseFpBin op w d r) ∨
      (∃ ord w l r, inst = .sseFpCmp ord w l r) ∨
      (∃ w sz d r, inst = .cvtsi2s w sz d r) ∨
      (∃ w sz d r, inst = .cvtts2si w sz d r)) :
    X86.Effect.varTime ∈ X86.instEffects s s' inst len ∧
    AsmCore.ctTrace? (X86.instEffects s s' inst len) = none := by
  have hmem : X86.Effect.varTime ∈ X86.instEffects s s' inst len := by
    rcases hinst with ⟨op, w, d, r, rfl⟩ | ⟨ord, w, l, r, rfl⟩ | ⟨w, sz, d, r, rfl⟩ | ⟨w, sz, d, r, rfl⟩ <;>
      (unfold X86.instEffects X86.instEffectsBase X86.classicCtLeakVals; dsimp only []; simp)
  exact ⟨hmem, ctTrace?_none_of_mem_varTime hmem⟩

/-! ## 4. Direct Core-V4 L0 → L1 Lifting Rules (`x86V4ArchWith` / `x86V4Arch`) -/

/-- `movdqu`/`movdqa`/`movups`/`movaps xmm, xmm` L0 → L1 rule (zero IR ops: pure locMap alias). -/
theorem l1_rule_sse_move128_reg {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A) {pc : BitVec 64}
    {bs : List (BitVec 8)} {kind : SseMoveKind} {dst src : XmmReg} {locMap : X86LocMap} {vSrc : VarId}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.sseMove128 kind (.xmm dst) (.xmm src), bs.length))
    (hSrc : locMap (.xmm src) = some vSrc) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length)
      locMap (setLocMap locMap (.xmm dst) vSrc) [] := by
  intro rb env k _; refine l1_start fun hag => ?_
  have hS := x86EnvAgrees_lookup_xmm hag hSrc
  have hStep := step_sse_move128_reg (cfg := ctx.runCfg) (rb := rb) hext hpos hle15 hdec
  refine reaches_lift_det (env' := env) hStep ?_ rfl
  intro l v hl; simp only [setLocMap] at hl; split at hl
  · rename_i heq; subst heq; injection hl with hv; subst hv
    rw [hS]; simp [x86LocEnv, X86Regs.readXmm, X86Regs.writeXmm, xmmFile_get_set_eq]
  · rename_i hne; rw [x86LocEnv_writeXmm_ne rb dst _ hne]; exact hag l v hl

/-- `movsd xmm, xmm` L0 → L1 rule via `CorePureOp.insertLane128 0 64` (zero `RawId` needed). -/
theorem l1_rule_movsd_reg {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A) {pc : BitVec 64}
    {bs : List (BitVec 8)} {dst src : XmmReg} {locMap : X86LocMap} {vDst vSrc : VarId}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.movsd (.xmm dst) (.xmm src), bs.length))
    (hDst : locMap (.xmm dst) = some vDst) (hSrc : locMap (.xmm src) = some vSrc) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length)
      locMap (pushBindLoc locMap (.xmm dst)) [.pure (.insertLane128 0 64) [vDst, vSrc]] := by
  intro rb env k _; refine l1_start fun hag => ?_
  have hD := x86EnvAgrees_lookup_xmm hag hDst; have hS := x86EnvAgrees_lookup_xmm hag hSrc
  have hStep := step_movsd_reg (cfg := ctx.runCfg) (rb := rb) hext hpos hle15 hdec
  have hwp : wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit
      [.pure (.insertLane128 0 64) [vDst, vSrc]] env k =
      k (.v128 (X86.mergeLow64 (rb.readXmm dst) ((rb.readXmm src).extractLsb' 0 64)) :: env) := by
    rw [wpOps, wpOp_pure_nonDiv_eq _ _ _ _ _ _ _ _ _ _ rfl]
    simp only [wpOps, evalCorePureOp, envGetList, List.map, hD, hS, argAt, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as128,
      bvInsertBits_low64_128]
  rw [hwp]
  refine reaches_lift_det hStep ?_ rfl
  exact x86EnvAgrees_pushBind hag
    (by simp [x86LocEnv, X86Regs.readXmm, X86Regs.writeXmm, xmmFile_get_set_eq])
    (fun l' hne _ => x86LocEnv_writeXmm_ne rb dst _ hne)

/-- `movss xmm, xmm` L0 → L1 rule via `CorePureOp.insertLane128 0 32` (zero `RawId` needed). -/
theorem l1_rule_movss_reg {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A) {pc : BitVec 64}
    {bs : List (BitVec 8)} {dst src : XmmReg} {locMap : X86LocMap} {vDst vSrc : VarId}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.movss (.xmm dst) (.xmm src), bs.length))
    (hDst : locMap (.xmm dst) = some vDst) (hSrc : locMap (.xmm src) = some vSrc) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length)
      locMap (pushBindLoc locMap (.xmm dst)) [.pure (.insertLane128 0 32) [vDst, vSrc]] := by
  intro rb env k _; refine l1_start fun hag => ?_
  have hD := x86EnvAgrees_lookup_xmm hag hDst; have hS := x86EnvAgrees_lookup_xmm hag hSrc
  have hStep := step_movss_reg (cfg := ctx.runCfg) (rb := rb) hext hpos hle15 hdec
  have hwp : wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit
      [.pure (.insertLane128 0 32) [vDst, vSrc]] env k =
      k (.v128 (X86.mergeLow32 (rb.readXmm dst) ((rb.readXmm src).extractLsb' 0 32)) :: env) := by
    rw [wpOps, wpOp_pure_nonDiv_eq _ _ _ _ _ _ _ _ _ _ rfl]
    simp only [wpOps, evalCorePureOp, envGetList, List.map, hD, hS, argAt, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as128,
      bvInsertBits_low32_128]
  rw [hwp]
  refine reaches_lift_det hStep ?_ rfl
  exact x86EnvAgrees_pushBind hag
    (by simp [x86LocEnv, X86Regs.readXmm, X86Regs.writeXmm, xmmFile_get_set_eq])
    (fun l' hne _ => x86LocEnv_writeXmm_ne rb dst _ hne)

/-- `movsd [base + disp], xmm` L0 → L1 store rule (`Op.store .w64`, using low 64 bits via `Val.as64`)
    over `x86V4Arch` in `.erased` mode. -/
theorem l1_rule_movsd_store (ctx : X86L1Ctx x86V4Arch) (hlm : ctx.lm = .erased)
    {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {base : Reg64} {src : XmmReg} {locMap : X86LocMap} {vBase vSrc : VarId}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.movsd (.mem (baseDispAddr base disp)) (.xmm src), bs.length))
    (hBase : locMap (.gpr base) = some vBase) (hSrc : locMap (.xmm src) = some vSrc) :
    let ops : List Op :=
      [.pure (.const .w64 disp) [], .pure (.bin .add .w64) [vBase + 1, 0], .store .w64 0 (vSrc + 2)]
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length)
      locMap (shiftLocMap 2 locMap) ops := by
  dsimp only
  intro rb env k _; refine l1_start fun hag => ?_
  have hB := x86EnvAgrees_lookup_gpr hag hBase; have hS := x86EnvAgrees_lookup_xmm hag hSrc
  have hStep := step_movsd_store (cfg := ctx.runCfg) (rb := rb) hext hpos hle15 hdec
  have htrunc : (rb.readXmm src).truncate 64 = (rb.readXmm src).extractLsb' 0 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  have hwp : wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit
      [.pure (.const .w64 disp) [], .pure (.bin .add .w64) [vBase + 1, 0], .store .w64 0 (vSrc + 2)] env k =
      (x86V4Arch.emitLeak ctx.lm (.memWrite (rb.readReg64 base + disp) .w64) ∗
        |==> (wpWritable x86IpmLogic (rb.readReg64 base + disp) 8 ∗
          (X86.ptsTo (rb.readReg64 base + disp) .full (AsmCore.leBytes64 ((rb.readXmm src).extractLsb' 0 64)) -∗
            k (.int .w64 (rb.readReg64 base + disp) :: .int .w64 disp :: env)))) := by
    rw [hlm, wpOps, wpOp_pure_nonDiv_eq _ _ _ _ _ _ _ _ _ _ rfl,
        wpOps, wpOp_pure_nonDiv_eq _ _ _ _ _ _ _ _ _ _ rfl, wpOps]
    simp only [wpOps, wpOp, evalCorePureOp, evalBinOp, envGetList, List.map, envGet_cons_succ, hB, hS,
      argAt, Val.asInt, Val.as64, Val.encodeLE, MemW.bytes, x86V4Arch, x86V4ArchWith, htrunc]
    rfl
  rw [hwp]
  refine reaches_lift_store hStep ?_ rfl
  simpa [setLocsMap] using x86EnvAgrees_update hag
    (xs := [.int .w64 (rb.readReg64 base + disp), .int .w64 disp]) (us := []) (rb' := rb)
    (fun _ _ hm => nomatch hm) (fun _ _ _ => rfl)

/-! ## 5. Extended SSE2 & Scalar-FP Pure Island Spec (`x86SimdIslandSpec`, `x86SimdV4Arch`) -/

@[expose] def rawPor        : RawId := 3
@[expose] def rawPand       : RawId := 4
@[expose] def rawPandn      : RawId := 5
@[expose] def rawPcmpeqb    : RawId := 6
@[expose] def rawPaddb      : RawId := 7
@[expose] def rawPaddd      : RawId := 8
@[expose] def rawPaddq      : RawId := 9
@[expose] def rawPsubb      : RawId := 10
@[expose] def rawPmovmskb   : RawId := 11
@[expose] def rawMovdToXmm  : RawId := 12
@[expose] def rawMovdFromXmm : RawId := 13
@[expose] def rawMovqToXmm  : RawId := 14
@[expose] def rawMovqFromXmm : RawId := 15
@[expose] def rawSubsd      : RawId := 16
@[expose] def rawMulsd      : RawId := 17
@[expose] def rawDivsd      : RawId := 18
@[expose] def rawUcomisd    : RawId := 19
@[expose] def rawCvtsi2sd64 : RawId := 20
@[expose] def rawCvtsi2sd32 : RawId := 21
@[expose] def rawCvttsd2si64 : RawId := 22
@[expose] def rawCvttsd2si32 : RawId := 23

/-- Extended `RawId` table preserving `0..2` from `x86RawTable` and adding constant-time SSE2 (`3..15`)
    plus fail-closed `.varTime` scalar FP (`16..23`). -/
@[expose] def x86SimdRawTable : RawId → Option (RawEffect × RawTiming × List Ty)
  | 0 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 12 | 14 => some (.pureDet, .ditSafe, [.v128])
  | 11 | 13 | 15 => some (.pureDet, .ditSafe, [.int .w64])
  | 1 => some (.pureUndef, .leakInputs, [.int .w64, .bool, .bool, .bool, .bool, .bool, .bool])
  | 2 | 16 | 17 | 18 | 20 | 21 => some (.pureDet, .varTime, [.v128])
  | 19 => some (.pureDet, .varTime, [.bool, .bool, .bool, .bool, .bool, .bool])
  | 22 | 23 => some (.pureDet, .varTime, [.int .w64])
  | _ => none

/-- Extended pure-island input-output relation matching `X86.execInstPure`. -/
@[expose] def x86SimdRawRel (cfg : X86CallCfg) (r : RawId) (ins outs : List Val) : Prop :=
  match r with
  | 0  => outs = [.v128 ((argAt ins 0).as128 ^^^ (argAt ins 1).as128)]
  | 1  => x86RawRel cfg 1 ins outs
  | 2  =>
    let old := (argAt ins 0).as128
    let (res, _) := X86.addsd (old.extractLsb' 0 64) ((argAt ins 1).as128.extractLsb' 0 64)
      (FpRoundMode.ofMxcsr cfg.mxcsr)
    outs = [.v128 (X86.mergeLow64 old res)]
  | 3  => outs = [.v128 ((argAt ins 0).as128 ||| (argAt ins 1).as128)]
  | 4  => outs = [.v128 ((argAt ins 0).as128 &&& (argAt ins 1).as128)]
  | 5  => outs = [.v128 ((~~~(argAt ins 0).as128) &&& (argAt ins 1).as128)]
  | 6  => outs = [.v128 (X86.computePackedInt (.pcmpeq .b8) (argAt ins 0).as128 (argAt ins 1).as128)]
  | 7  => outs = [.v128 (X86.computePackedInt (.padd .b8) (argAt ins 0).as128 (argAt ins 1).as128)]
  | 8  => outs = [.v128 (X86.computePackedInt (.padd .d32) (argAt ins 0).as128 (argAt ins 1).as128)]
  | 9  => outs = [.v128 (X86.computePackedInt (.padd .q64) (argAt ins 0).as128 (argAt ins 1).as128)]
  | 10 => outs = [.v128 (X86.computePackedInt (.psub .b8) (argAt ins 0).as128 (argAt ins 1).as128)]
  | 11 => outs = [.int .w64 (X86.computePmovmskbAux (argAt ins 0).as128 16 0#64)]
  | 12 => outs = [.v128 (((argAt ins 0).as64.truncate 32).zeroExtend 64 |>.zeroExtend 128)]
  | 13 => outs = [.int .w64 (((argAt ins 0).as128.extractLsb' 0 32).zeroExtend 64)]
  | 14 => outs = [.v128 ((argAt ins 0).as64.zeroExtend 128)]
  | 15 => outs = [.int .w64 ((argAt ins 0).as128.extractLsb' 0 64)]
  | 16 =>
    let old := (argAt ins 0).as128
    let (res, _) := X86.subsd (old.extractLsb' 0 64) ((argAt ins 1).as128.extractLsb' 0 64)
      (FpRoundMode.ofMxcsr cfg.mxcsr)
    outs = [.v128 (X86.mergeLow64 old res)]
  | 17 =>
    let old := (argAt ins 0).as128
    let (res, _) := X86.mulsd (old.extractLsb' 0 64) ((argAt ins 1).as128.extractLsb' 0 64)
      (FpRoundMode.ofMxcsr cfg.mxcsr)
    outs = [.v128 (X86.mergeLow64 old res)]
  | 18 =>
    let old := (argAt ins 0).as128
    let (res, _) := X86.divsd (old.extractLsb' 0 64) ((argAt ins 1).as128.extractLsb' 0 64)
      (FpRoundMode.ofMxcsr cfg.mxcsr)
    outs = [.v128 (X86.mergeLow64 old res)]
  | 19 =>
    let c := X86.ucomisd ((argAt ins 0).as128.extractLsb' 0 64) ((argAt ins 1).as128.extractLsb' 0 64)
    outs = [.bool c.cf, .bool c.pf, .bool false, .bool c.zf, .bool false, .bool false]
  | 20 =>
    let old := (argAt ins 0).as128
    let (res, _) := X86.cvtsi2sd64 (argAt ins 1).as64 (FpRoundMode.ofMxcsr cfg.mxcsr)
    outs = [.v128 (X86.mergeLow64 old res)]
  | 21 =>
    let old := (argAt ins 0).as128
    let (res, _) := X86.cvtsi2sd32 ((argAt ins 1).as64.truncate 32) (FpRoundMode.ofMxcsr cfg.mxcsr)
    outs = [.v128 (X86.mergeLow64 old res)]
  | 22 =>
    let (res, _) := X86.cvtsd2si64 ((argAt ins 0).as128.extractLsb' 0 64) .RTZ
    outs = [.int .w64 res]
  | 23 =>
    let (res, _) := X86.cvtsd2si32 ((argAt ins 0).as128.extractLsb' 0 64) .RTZ
    outs = [.int .w64 (res.zeroExtend 64)]
  | _ => False

/-- `V4Arch X86.SepProp` extending `x86V4ArchWith` with the full SSE2 & scalar-FP `RawId` table. -/
@[expose] def x86SimdV4ArchWith (emitLeakTraced : LeakEvent → X86.SepProp) : V4Arch X86.SepProp :=
  { x86V4ArchWith emitLeakTraced with
    rawTable := x86SimdRawTable
    rawRel := x86SimdRawRel }

/-- Concrete SSE2/FP-enabled `V4Arch X86.SepProp` inheriting real CPS `x86EmitLeakTraced` from
    `x86V4Arch` (`.erased` = zero overhead, `.traced` = CPS trace-advancing CT & fail-closed on
    `.rawVarTime`). -/
@[expose] def x86SimdV4Arch : V4Arch X86.SepProp :=
  { x86V4Arch with
    rawTable := x86SimdRawTable
    rawRel := x86SimdRawRel }

/-- `StaticLeakModel` instance for `x86SimdV4ArchWith`. -/
instance instStaticLeakModelX86SimdWith (emitLeakTraced : LeakEvent → X86.SepProp) (lm : LeakModel) :
    StaticLeakModel (x86SimdV4ArchWith emitLeakTraced) lm where
  stepLeak_eq _ev _k := by cases lm <;> rfl

/-- Map supported bitwise SSE op to its `x86SimdRawTable` `RawId`. -/
@[expose] def sseBitRawId : SseBitOp → RawId
  | .pxor | .xorps | .xorpd => rawPxor
  | .por  | .orps  | .orpd  => rawPor
  | .pand | .andps | .andpd => rawPand
  | .pandn | .andnps | .andnpd => rawPandn

/-- Map core packed-integer SSE2 ops (`pcmpeqb`/`paddb`/`paddd`/`paddq`/`psubb`) to `RawId`. -/
@[expose] def ssePackedRawId? : SsePackedIntOp → Option RawId
  | .pcmpeq .b8 => some rawPcmpeqb
  | .padd .b8   => some rawPaddb
  | .padd .d32  => some rawPaddd
  | .padd .q64  => some rawPaddq
  | .psub .b8   => some rawPsubb
  | _           => none

/-- Map core scalar f64 binary FP ops (`addsd`/`subsd`/`mulsd`/`divsd`) to `RawId`. -/
@[expose] def sseFpBin64RawId? : SseFpBinOp → Option RawId
  | .add => some rawAddsd
  | .sub => some rawSubsd
  | .mul => some rawMulsd
  | .div => some rawDivsd
  | _    => none

private theorem wpOp_isaRaw_ditSafe_elim
    (ctx : X86L1Ctx x86SimdV4Arch) (id : RawId) (retTys : List Ty)
    (args : List VarId) (env : List Val) (k : List Val → X86.SepProp) (outs : List Val)
    (hTab : x86SimdRawTable id = some (.pureDet, .ditSafe, retTys))
    (hRel : x86SimdRawRel ctx.v4Cfg id (envGetList env args) outs) (hLen : outs.length = retTys.length) :
    wpOps x86SimdV4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit
      [.isaRaw id args] env k ⊢ k (outs.reverse ++ env) := by
  simp only [wpOps, wpOp, x86SimdV4Arch, x86V4Arch, x86V4ArchWith, hTab]
  exact X86.Entails.trans (X86.sepConj_elim_right _ _) (X86.Entails.trans (X86.sepForall_elim _ outs)
    (X86.Entails.trans (X86.pure_sepConj_intro_left ⟨hRel, hLen⟩ (X86.Entails.refl _)) (X86.sepImp_mp_symm _ _)))

private theorem wpOp_isaRaw_erased_elim (ctx : X86L1Ctx x86SimdV4Arch) (hlm : ctx.lm = .erased)
    (id : RawId) (retTys : List Ty) (args : List VarId) (env : List Val) (k : List Val → X86.SepProp) (outs : List Val)
    (hTab : x86SimdRawTable id = some (.pureDet, .varTime, retTys))
    (hRel : x86SimdRawRel ctx.v4Cfg id (envGetList env args) outs) (hLen : outs.length = retTys.length) :
    wpOps x86SimdV4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit [.isaRaw id args] env k ⊢ k (outs.reverse ++ env) := by
  rw [hlm, wpOps, wpOp_isaRaw_erased_eq x86SimdV4Arch _ _ _ _ id .pureDet .varTime retTys _ _ _ hTab]
  exact X86.Entails.trans (X86.sepForall_elim _ outs)
    (X86.Entails.trans (X86.pure_sepConj_intro_left ⟨hRel, hLen⟩ (X86.Entails.refl _)) (X86.sepImp_mp_symm _ _))

private theorem l1_rule_isaRaw_ditSafe_push
    (ctx : X86L1Ctx x86SimdV4Arch) {pc : BitVec 64} {bs : List (BitVec 8)}
    {id : RawId} {ty : Ty} {args : List VarId} {locMap : X86LocMap} {loc : X86Loc}
    {rb' : X86Regs → X86Regs} {outVal : X86Regs → Val}
    (hStep : ∀ rb, X86.Reaches ctx.runCfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗ X86.regsOwn (rb' rb)))
    (hTab : x86SimdRawTable id = some (.pureDet, .ditSafe, [ty]))
    (hEq : ∀ rb, x86LocEnv (rb' rb) loc = outVal rb)
    (hNe : ∀ rb l', l' ≠ loc → x86LocEnv (rb' rb) l' = x86LocEnv rb l')
    (hRel : ∀ rb env, x86EnvAgrees locMap env rb → x86SimdRawRel ctx.v4Cfg id (envGetList env args) [outVal rb]) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length)
      locMap (pushBindLoc locMap loc) [.isaRaw id args] := fun rb env k _ =>
  l1_start fun hag => X86.Reaches.mono_pre
    (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (wpOp_isaRaw_ditSafe_elim ctx id [ty] args env k [outVal rb] hTab (hRel rb env hag) rfl))))
    (reaches_lift_det (hStep rb) (x86EnvAgrees_pushBind hag (hEq rb).symm (fun l' hne _ => hNe rb l' hne)) rfl)

/-- DIT-safe L0 → L1 rule for `pxor`/`por`/`pand`/`pandn` (and `xorps`..`andnpd`) reg-reg over
    real CPS `x86SimdV4Arch` (both `.erased` and `.traced` modes). -/
theorem l1_rule_sse_bitwise_reg
    (ctx : X86L1Ctx x86SimdV4Arch) {pc : BitVec 64} {bs : List (BitVec 8)}
    {op : SseBitOp} {dst src : XmmReg} {locMap : X86LocMap} {vDst vSrc : VarId}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.sseBitwise op dst (.xmm src), bs.length))
    (hDst : locMap (.xmm dst) = some vDst) (hSrc : locMap (.xmm src) = some vSrc) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length)
      locMap (pushBindLoc locMap (.xmm dst)) [.isaRaw (sseBitRawId op) [vDst, vSrc]] :=
  l1_rule_isaRaw_ditSafe_push ctx (ty := .v128) (outVal := fun rb => .v128 (evalSseBitOp op (rb.readXmm dst) (rb.readXmm src)))
    (fun rb => step_sse_bitwise_reg hext hpos hle15 hdec) (by cases op <;> rfl)
    (fun rb => by simp [x86LocEnv, X86Regs.readXmm, X86Regs.writeXmm, xmmFile_get_set_eq])
    (fun rb l' hne => x86LocEnv_writeXmm_ne rb dst _ hne)
    (fun rb env hag => by cases op <;> simp only [sseBitRawId, rawPxor, rawPor, rawPand, rawPandn, x86SimdRawRel, evalSseBitOp,
      envGetList, List.map, x86EnvAgrees_lookup_xmm hag hDst, x86EnvAgrees_lookup_xmm hag hSrc, argAt, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as128])

/-- DIT-safe L0 → L1 rule for `pcmpeqb`, `paddb`, `paddd`, `paddq`, `psubb` (reg-reg) over real
    CPS `x86SimdV4Arch` (both `.erased` and `.traced` modes). -/
theorem l1_rule_sse_packedInt_reg
    (ctx : X86L1Ctx x86SimdV4Arch) {pc : BitVec 64} {bs : List (BitVec 8)}
    {op : SsePackedIntOp} {rid : RawId} {dst src : XmmReg} {locMap : X86LocMap} {vDst vSrc : VarId}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.ssePackedInt op dst (.xmm src), bs.length))
    (hrid : ssePackedRawId? op = some rid) (hDst : locMap (.xmm dst) = some vDst) (hSrc : locMap (.xmm src) = some vSrc) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length)
      locMap (pushBindLoc locMap (.xmm dst)) [.isaRaw rid [vDst, vSrc]] :=
  l1_rule_isaRaw_ditSafe_push ctx (ty := .v128) (outVal := fun rb => .v128 (X86.computePackedInt op (rb.readXmm dst) (rb.readXmm src)))
    (fun rb => step_sse_packedInt_reg hext hpos hle15 hdec)
    (by cases op with | pcmpeq sz | padd sz | psub sz => cases sz <;> simp only [ssePackedRawId?, Option.some.injEq, reduceCtorEq] at hrid; all_goals subst hrid; rfl | _ => simp [ssePackedRawId?] at hrid)
    (fun rb => by simp [x86LocEnv, X86Regs.readXmm, X86Regs.writeXmm, xmmFile_get_set_eq])
    (fun rb l' hne => x86LocEnv_writeXmm_ne rb dst _ hne)
    (fun rb env hag => by cases op with
      | pcmpeq sz | padd sz | psub sz =>
        cases sz <;> simp only [ssePackedRawId?, Option.some.injEq, reduceCtorEq] at hrid
        all_goals subst hrid; simp only [rawPcmpeqb, rawPaddb, rawPaddd, rawPaddq, rawPsubb, x86SimdRawRel, envGetList, List.map,
          x86EnvAgrees_lookup_xmm hag hDst, x86EnvAgrees_lookup_xmm hag hSrc, argAt, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as128]
      | _ => simp [ssePackedRawId?] at hrid)

/-- DIT-safe L0 → L1 rule for `pcmpeqb` / `padd*` / `psubb` with 16-byte-aligned memory operand
    (`Op.assert (align16)` + `Op.load .w128` + `Op.isaRaw rid`) over `x86SimdV4Arch` in `.erased`
    mode. -/
theorem l1_rule_sse_packedInt_mem
    (ctx : X86L1Ctx x86SimdV4Arch) (hlm : ctx.lm = .erased)
    {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {op : SsePackedIntOp} {rid : RawId} {dst : XmmReg} {base : Reg64}
    {locMap : X86LocMap} {vDst vBase : VarId}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.ssePackedInt op dst (.mem (baseDispAddr base disp)), bs.length))
    (hrid : ssePackedRawId? op = some rid)
    (hDst : locMap (.xmm dst) = some vDst) (hBase : locMap (.gpr base) = some vBase) :
    let ops : List Op :=
      [ .pure (.const .w64 disp) [],
        .pure (.bin .add .w64) [vBase + 1, 0],
        .pure (.const .w64 0xf#64) [],
        .pure (.bin .and .w64) [1, 0],
        .pure (.const .w64 0#64) [],
        .pure (.cmp .eq .w64) [1, 0],
        .assert 0,
        .load .w128 4,
        .isaRaw rid [vDst + 7, 0] ]
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length)
      locMap (setLocMap (shiftLocMap 8 locMap) (.xmm dst) 0) ops := by
  dsimp only
  intro rb env k _; refine l1_start fun hag => ?_
  have hD := x86EnvAgrees_lookup_xmm hag hDst; have hB := x86EnvAgrees_lookup_gpr hag hBase
  let addr := rb.readReg64 base + disp
  let preVals : List Val :=
    [ .bool ((addr &&& 0xf#64) == 0#64), .int .w64 0#64, .int .w64 (addr &&& 0xf#64),
      .int .w64 0xf#64, .int .w64 addr, .int .w64 disp ]
  have hTab : x86SimdRawTable rid = some (.pureDet, .ditSafe, [.v128]) := by
    cases op with
    | pcmpeq sz | padd sz | psub sz =>
      cases sz <;> simp only [ssePackedRawId?, Option.some.injEq, reduceCtorEq] at hrid
      all_goals subst hrid; rfl
    | _ => simp [ssePackedRawId?] at hrid
  have hwp : wpOps x86SimdV4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit
      [ .pure (.const .w64 disp) [], .pure (.bin .add .w64) [vBase + 1, 0],
        .pure (.const .w64 0xf#64) [], .pure (.bin .and .w64) [1, 0],
        .pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0],
        .assert 0, .load .w128 4, .isaRaw rid [vDst + 7, 0] ] env k =
      (⌜((addr &&& 0xf#64) == 0#64) = true⌝ ∗
        wpOps x86SimdV4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit
          [.load .w128 4, .isaRaw rid [vDst + 7, 0]] (preVals ++ env) k) := by
    repeat (rw [wpOps, wpOp_pure_nonDiv_eq _ _ _ _ _ _ _ _ _ _ rfl])
    simp only [wpOps, wpOp, evalCorePureOp, evalBinOp, evalCmpPred, envGetList, List.map,
      envGet_cons_succ, hB, argAt, Val.asInt, Val.asBool, x86SimdV4Arch, x86V4Arch, x86V4ArchWith,
      preVals, addr, List.cons_append, List.nil_append]
    rfl
  rw [hwp]
  refine X86.Reaches.mono_pre
    (P' := ⌜((addr &&& 0xf#64) == 0#64) = true⌝ ∗
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ x86SimdV4Arch.ditInv ctx.lm ∗
        wpOps x86SimdV4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit
          [.load .w128 4, .isaRaw rid [vDst + 7, 0]] (preVals ++ env) k))
    (by sep_perm) (X86.Reaches.pure_left fun hAlB => ?_)
  have halign : (addr &&& 0xf#64) = 0#64 := beq_iff_eq.mp hAlB
  have hwpLoad : wpOps x86SimdV4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit
      [.load .w128 4, .isaRaw rid [vDst + 7, 0]] (preVals ++ env) k ⊢
      (x86SimdV4Arch.emitLeak ctx.lm (.memRead addr .w128) ∗
        uninitBupd x86IpmLogic
          ((∃ₛ dq : Dfrac, ∃ₛ memBs : List (BitVec 8),
              ⌜memBs.length = 16⌝ ∗ X86.ptsTo addr dq memBs ∗
              (X86.ptsTo addr dq memBs -∗
                wpOps x86SimdV4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit
                  [.isaRaw rid [vDst + 7, 0]] (.v128 (AsmCore.word128OfBytesLE memBs 0) :: (preVals ++ env)) k)) ∨ₛ
            (X86.ptsToUninit addr 16 ∗
              ∀ₛ memBs : List (BitVec 8), ⌜memBs.length = 16⌝ -∗ X86.ptsTo addr .full memBs -∗
                wpOps x86SimdV4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit
                  [.isaRaw rid [vDst + 7, 0]] (.v128 (AsmCore.word128OfBytesLE memBs 0) :: (preVals ++ env)) k))) := by
    rw [hlm]
    simp only [wpOps, wpOp, envGet_cons_succ, preVals, List.cons_append, Val.as64, MemW.bytes,
      Val.decodeLE, x86SimdV4Arch, x86V4Arch, x86V4ArchWith]
    exact X86.Entails.refl _
  refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ hwpLoad))) ?_
  refine reaches_lift_load fun dq memBs hlen => ?_
  let v := AsmCore.word128OfBytesLE memBs 0
  let res := X86.computePackedInt op (rb.readXmm dst) v
  refine ⟨pc + BitVec.ofNat 64 bs.length, rb.writeXmm dst res,
    .v128 res :: .v128 v :: (preVals ++ env),
    step_sse_packedInt_mem (cfg := ctx.runCfg) (rb := rb) hext hpos hle15 hdec hlen halign, ?_, ?_, rfl⟩
  · have hRel : x86SimdRawRel ctx.v4Cfg rid
        (envGetList (.v128 v :: (preVals ++ env)) [vDst + 7, 0]) [.v128 res] := by
      have hDv : envGet (.v128 v :: (preVals ++ env)) (vDst + 7) = .v128 (rb.readXmm dst) := by
        simpa [preVals, List.cons_append, envGet_cons_succ] using hD
      cases op with
      | pcmpeq sz | padd sz | psub sz =>
        cases sz <;> simp only [ssePackedRawId?, Option.some.injEq, reduceCtorEq] at hrid
        all_goals subst hrid; simp only [rawPcmpeqb, rawPaddb, rawPaddd, rawPaddq, rawPsubb,
          x86SimdRawRel, envGetList, List.map, hDv, argAt, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some, Val.as128, res, v]
      | _ => simp [ssePackedRawId?] at hrid
    exact wpOp_isaRaw_ditSafe_elim ctx rid [.v128] [vDst + 7, 0]
      (.v128 v :: (preVals ++ env)) k [.v128 res] hTab hRel rfl
  · simpa [setLocsMap, List.cons_append, preVals] using
      x86EnvAgrees_update hag (xs := .v128 res :: .v128 v :: preVals) (us := [(.xmm dst, 0)])
        (rb' := rb.writeXmm dst res)
        (fun l w hm => by
          simp only [List.mem_singleton, Prod.mk.injEq] at hm
          rcases hm with ⟨rfl, rfl⟩
          simp [x86LocEnv, X86Regs.readXmm, X86Regs.writeXmm, xmmFile_get_set_eq])
        (fun l hn _ => x86LocEnv_writeXmm_ne rb dst res (fun h => hn 0 (by simp [h])))

/-- DIT-safe L0 → L1 rule for `pmovmskb dst, src` (16-bit byte-MSB mask extraction) over real CPS
    `x86SimdV4Arch` (both `.erased` and `.traced` modes). -/
theorem l1_rule_pmovmskb
    (ctx : X86L1Ctx x86SimdV4Arch) {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst : Reg64} {src : XmmReg} {locMap : X86LocMap} {vSrc : VarId}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.pmovmskb dst src, bs.length)) (hSrc : locMap (.xmm src) = some vSrc) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length)
      locMap (pushBindLoc locMap (.gpr dst)) [.isaRaw rawPmovmskb [vSrc]] :=
  l1_rule_isaRaw_ditSafe_push ctx (ty := .int .w64) (outVal := fun rb => .int .w64 (X86.computePmovmskbAux (rb.readXmm src) 16 0#64))
    (fun rb => step_pmovmskb hext hpos hle15 hdec) rfl
    (fun rb => by simp [x86LocEnv, X86Regs.readReg64, X86Regs.writeReg64, regFile_get_set_eq])
    (fun rb l' hne => x86LocEnv_writeReg64_ne rb dst _ hne)
    (fun rb env hag => by simp only [rawPmovmskb, x86SimdRawRel, envGetList, List.map, x86EnvAgrees_lookup_xmm hag hSrc, argAt, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as128])

/-- DIT-safe L0 → L1 rules for `movd`/`movq` GPR ↔ XMM transfers over real CPS `x86SimdV4Arch`
    (both `.erased` and `.traced` modes). -/
theorem l1_rule_movq_to_xmm_reg
    (ctx : X86L1Ctx x86SimdV4Arch) {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst : XmmReg} {src : Reg64} {locMap : X86LocMap} {vSrc : VarId}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.movqToXmm dst (.reg src), bs.length)) (hSrc : locMap (.gpr src) = some vSrc) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length)
      locMap (pushBindLoc locMap (.xmm dst)) [.isaRaw rawMovqToXmm [vSrc]] :=
  l1_rule_isaRaw_ditSafe_push ctx (ty := .v128) (outVal := fun rb => .v128 ((rb.readReg64 src).zeroExtend 128))
    (fun rb => step_movq_to_xmm_reg hext hpos hle15 hdec) rfl
    (fun rb => by simp [x86LocEnv, X86Regs.readXmm, X86Regs.writeXmm, xmmFile_get_set_eq])
    (fun rb l' hne => x86LocEnv_writeXmm_ne rb dst _ hne)
    (fun rb env hag => by simp only [rawMovqToXmm, x86SimdRawRel, envGetList, List.map, x86EnvAgrees_lookup_gpr hag hSrc, argAt, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64])

theorem l1_rule_movq_from_xmm_reg
    (ctx : X86L1Ctx x86SimdV4Arch) {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst : Reg64} {src : XmmReg} {locMap : X86LocMap} {vSrc : VarId}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.movqFromXmm (.reg dst) src, bs.length)) (hSrc : locMap (.xmm src) = some vSrc) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length)
      locMap (pushBindLoc locMap (.gpr dst)) [.isaRaw rawMovqFromXmm [vSrc]] :=
  l1_rule_isaRaw_ditSafe_push ctx (ty := .int .w64) (outVal := fun rb => .int .w64 ((rb.readXmm src).extractLsb' 0 64))
    (fun rb => step_movq_from_xmm_reg hext hpos hle15 hdec) rfl
    (fun rb => by simp [x86LocEnv, X86Regs.readReg64, X86Regs.writeReg64, regFile_get_set_eq])
    (fun rb l' hne => x86LocEnv_writeReg64_ne rb dst _ hne)
    (fun rb env hag => by simp only [rawMovqFromXmm, x86SimdRawRel, envGetList, List.map, x86EnvAgrees_lookup_xmm hag hSrc, argAt, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as128])

theorem l1_rule_movd_to_xmm_reg
    (ctx : X86L1Ctx x86SimdV4Arch) {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst : XmmReg} {src : Reg64} {locMap : X86LocMap} {vSrc : VarId}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.movdToXmm dst (.reg src), bs.length)) (hSrc : locMap (.gpr src) = some vSrc) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length)
      locMap (pushBindLoc locMap (.xmm dst)) [.isaRaw rawMovdToXmm [vSrc]] :=
  l1_rule_isaRaw_ditSafe_push ctx (ty := .v128) (outVal := fun rb => .v128 (((rb.readReg32 src).zeroExtend 64).zeroExtend 128))
    (fun rb => step_movd_to_xmm_reg hext hpos hle15 hdec) rfl
    (fun rb => by simp [x86LocEnv, X86Regs.readXmm, X86Regs.writeXmm, xmmFile_get_set_eq])
    (fun rb l' hne => x86LocEnv_writeXmm_ne rb dst _ hne)
    (fun rb env hag => by simp only [rawMovdToXmm, x86SimdRawRel, envGetList, List.map, x86EnvAgrees_lookup_gpr hag hSrc, argAt, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64, X86Regs.readReg32, X86Regs.readReg64])

theorem l1_rule_movd_from_xmm_reg
    (ctx : X86L1Ctx x86SimdV4Arch) {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst : Reg64} {src : XmmReg} {locMap : X86LocMap} {vSrc : VarId}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.movdFromXmm (.reg dst) src, bs.length)) (hSrc : locMap (.xmm src) = some vSrc) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length)
      locMap (pushBindLoc locMap (.gpr dst)) [.isaRaw rawMovdFromXmm [vSrc]] :=
  l1_rule_isaRaw_ditSafe_push ctx (ty := .int .w64) (outVal := fun rb => .int .w64 (((rb.readXmm src).extractLsb' 0 32).zeroExtend 64))
    (fun rb => step_movd_from_xmm_reg hext hpos hle15 hdec) rfl
    (fun rb => by simp [x86LocEnv, X86Regs.readReg64, X86Regs.writeReg32, regFile_get_set_eq])
    (fun rb l' hne => by simpa [X86Regs.writeReg32, X86Regs.writeReg64] using x86LocEnv_writeReg64_ne rb dst _ hne)
    (fun rb env hag => by simp only [rawMovdFromXmm, x86SimdRawRel, envGetList, List.map, x86EnvAgrees_lookup_xmm hag hSrc, argAt, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as128])

/-- Clean `.erased`-mode L0 → L1 rule for scalar f64 binary FP (`addsd`/`subsd`/`mulsd`/`divsd`)
    under matching MXCSR rounding mode (`FpRoundMode.ofMxcsr rb.mxcsr = FpRoundMode.ofMxcsr ctx.v4Cfg.mxcsr`). -/
theorem l1_rule_sse_fpBin_f64_reg_erased (ctx : X86L1Ctx x86SimdV4Arch)
    (hlm : ctx.lm = .erased) {pc : BitVec 64} {bs : List (BitVec 8)}
    {op : SseFpBinOp} {rid : RawId} {dst src : XmmReg} {locMap : X86LocMap} {vDst vSrc : VarId}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.sseFpBin op .f64 dst (.xmm src), bs.length))
    (hrid : sseFpBin64RawId? op = some rid) (hDst : locMap (.xmm dst) = some vDst) (hSrc : locMap (.xmm src) = some vSrc) :
    X86L1StepSimG ctx (X86.codeAt pc bs) pc
      (fun rb _ => X86.mxcsrModeSupported rb.mxcsr = true ∧ FpRoundMode.ofMxcsr rb.mxcsr = FpRoundMode.ofMxcsr ctx.v4Cfg.mxcsr)
      (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) locMap (pushBindLoc locMap (.xmm dst)) [.isaRaw rid [vDst, vSrc]] := by
  intro rb env k ⟨hmx, hrm⟩; refine l1_start fun hag => ?_
  let old := rb.readXmm dst; let pair := evalSseFpBin64 op (old.extractLsb' 0 64) ((rb.readXmm src).extractLsb' 0 64) (FpRoundMode.ofMxcsr rb.mxcsr)
  have hTabRel : x86SimdRawTable rid = some (.pureDet, .varTime, [.v128]) ∧
      x86SimdRawRel ctx.v4Cfg rid (envGetList env [vDst, vSrc]) [.v128 (X86.mergeLow64 old pair.1)] := by
    cases op <;> simp only [sseFpBin64RawId?, Option.some.injEq, reduceCtorEq] at hrid
    all_goals subst hrid; exact ⟨rfl, by simp only [rawAddsd, rawSubsd, rawMulsd, rawDivsd, x86SimdRawRel, evalSseFpBin64, envGetList, List.map,
      x86EnvAgrees_lookup_xmm hag hDst, x86EnvAgrees_lookup_xmm hag hSrc, argAt, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as128, old, pair, hrm]⟩
  refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
    (wpOp_isaRaw_erased_elim ctx hlm rid [.v128] [vDst, vSrc] env k _ hTabRel.1 hTabRel.2 rfl))))
    (reaches_lift_det (step_sse_fpBin_f64_reg hext hpos hle15 hdec hmx) (x86EnvAgrees_pushBind hag
      (by simp [x86LocEnv, X86Regs.readXmm, X86Regs.writeXmm, xmmFile_get_set_eq, old, pair, evalSseFpBin64])
      (fun l' hne _ => by cases l' with | gpr _ | ymmHi _ => rfl | flag f => cases f <;> rfl | xmm x => simp [x86LocEnv, X86Regs.readXmm, X86Regs.writeXmm, xmmFile_get_set_ne _ (fun h => hne (congrArg X86Loc.xmm h))])) rfl)

/-- Clean `.erased`-mode L0 → L1 rule for `ucomisd xmm, xmm` (updates `cf, pf, af, zf, sf, of`). -/
theorem l1_rule_ucomisd_reg_erased (ctx : X86L1Ctx x86SimdV4Arch) (hlm : ctx.lm = .erased)
    {pc : BitVec 64} {bs : List (BitVec 8)} {lhs rhs : XmmReg} {locMap : X86LocMap} {vLhs vRhs : VarId}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.sseFpCmp false .f64 lhs (.xmm rhs), bs.length))
    (hLhs : locMap (.xmm lhs) = some vLhs) (hRhs : locMap (.xmm rhs) = some vRhs) :
    let locMap' := setLocsMap (shiftLocMap 6 locMap)
      [(.flag .of, 0), (.flag .sf, 1), (.flag .zf, 2), (.flag .af, 3), (.flag .pf, 4), (.flag .cf, 5)]
    X86L1StepSimG ctx (X86.codeAt pc bs) pc (fun rb _ => X86.mxcsrModeSupported rb.mxcsr = true)
      (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length)
      locMap locMap' [.isaRaw rawUcomisd [vLhs, vRhs]] := by
  dsimp only; intro rb env k hmx; refine l1_start fun hag => ?_
  let c := X86.ucomisd ((rb.readXmm lhs).extractLsb' 0 64) ((rb.readXmm rhs).extractLsb' 0 64)
  let outs : List Val := [.bool c.cf, .bool c.pf, .bool false, .bool c.zf, .bool false, .bool false]
  have hRel : x86SimdRawRel ctx.v4Cfg rawUcomisd (envGetList env [vLhs, vRhs]) outs := by
    simp only [rawUcomisd, x86SimdRawRel, envGetList, List.map, x86EnvAgrees_lookup_xmm hag hLhs, x86EnvAgrees_lookup_xmm hag hRhs,
      argAt, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as128, outs, c]
  refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
    (wpOp_isaRaw_erased_elim ctx hlm rawUcomisd _ [vLhs, vRhs] env k outs rfl hRel rfl))))
    (reaches_lift_det (step_sse_fpCmp_f64_reg hext hpos hle15 hdec hmx) (x86EnvAgrees_update hag (xs := outs.reverse)
      (us := [(.flag .of, 0), (.flag .sf, 1), (.flag .zf, 2), (.flag .af, 3), (.flag .pf, 4), (.flag .cf, 5)])
      (fun l w hm => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
        rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [outs, x86LocEnv, X86Regs.setRFlags, envGet, c])
      (fun l hn _ => by cases l with | gpr _ | xmm _ | ymmHi _ => rfl | flag f => cases f <;> first | rfl | (exfalso; first | (apply hn 5; simp; done) | (apply hn 4; simp; done) | (apply hn 3; simp; done) | (apply hn 2; simp; done) | (apply hn 1; simp; done) | (apply hn 0; simp; done)))) rfl)

/-- Clean `.erased`-mode L0 → L1 rule for `cvtsi2sd xmm, r64` (under matching MXCSR rounding mode). -/
theorem l1_rule_cvtsi2sd64_reg_erased (ctx : X86L1Ctx x86SimdV4Arch) (hlm : ctx.lm = .erased)
    {pc : BitVec 64} {bs : List (BitVec 8)} {dst : XmmReg} {src : Reg64} {locMap : X86LocMap} {vDst vSrc : VarId}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.cvtsi2s .f64 .Q64 dst (.reg src), bs.length))
    (hDst : locMap (.xmm dst) = some vDst) (hSrc : locMap (.gpr src) = some vSrc) :
    X86L1StepSimG ctx (X86.codeAt pc bs) pc
      (fun rb _ => X86.mxcsrModeSupported rb.mxcsr = true ∧ FpRoundMode.ofMxcsr rb.mxcsr = FpRoundMode.ofMxcsr ctx.v4Cfg.mxcsr)
      (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) locMap (pushBindLoc locMap (.xmm dst)) [.isaRaw rawCvtsi2sd64 [vDst, vSrc]] := by
  intro rb env k ⟨hmx, hrm⟩; refine l1_start fun hag => ?_
  have hStep := step_cvtsi2sd_reg (cfg := ctx.runCfg) (rb := rb) hext hpos hle15 hdec hmx
  simp only [show (OpSize.Q64 == OpSize.Q64) = true from rfl, ↓reduceIte] at hStep
  let pair := X86.cvtsi2sd64 (rb.readReg64 src) (FpRoundMode.ofMxcsr rb.mxcsr)
  have hRel : x86SimdRawRel ctx.v4Cfg rawCvtsi2sd64 (envGetList env [vDst, vSrc]) [.v128 (X86.mergeLow64 (rb.readXmm dst) pair.1)] := by
    simp only [rawCvtsi2sd64, x86SimdRawRel, envGetList, List.map, x86EnvAgrees_lookup_xmm hag hDst, x86EnvAgrees_lookup_gpr hag hSrc,
      argAt, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as128, Val.as64, pair, hrm]
  refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
    (wpOp_isaRaw_erased_elim ctx hlm rawCvtsi2sd64 [.v128] [vDst, vSrc] env k _ rfl hRel rfl))))
    (reaches_lift_det hStep (x86EnvAgrees_pushBind hag
      (by simp [x86LocEnv, X86Regs.readXmm, X86Regs.writeXmm, X86Regs.readRegSize, xmmFile_get_set_eq, pair])
      (fun l' hne _ => by cases l' with | gpr _ | ymmHi _ => rfl | flag f => cases f <;> rfl | xmm x => simp [x86LocEnv, X86Regs.readXmm, X86Regs.writeXmm, xmmFile_get_set_ne _ (fun h => hne (congrArg X86Loc.xmm h))])) rfl)

/-- Clean `.erased`-mode L0 → L1 rule for `cvttsd2si r64, xmm` (always RTZ, independent of MXCSR). -/
theorem l1_rule_cvttsd2si64_reg_erased (ctx : X86L1Ctx x86SimdV4Arch) (hlm : ctx.lm = .erased)
    {pc : BitVec 64} {bs : List (BitVec 8)} {dst : Reg64} {src : XmmReg} {locMap : X86LocMap} {vSrc : VarId}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.cvtts2si .f64 .Q64 dst (.xmm src), bs.length)) (hSrc : locMap (.xmm src) = some vSrc) :
    X86L1StepSimG ctx (X86.codeAt pc bs) pc (fun rb _ => X86.mxcsrModeSupported rb.mxcsr = true)
      (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length)
      locMap (pushBindLoc locMap (.gpr dst)) [.isaRaw rawCvttsd2si64 [vSrc]] := by
  intro rb env k hmx; refine l1_start fun hag => ?_
  have hStep := step_cvttsd2si_reg (cfg := ctx.runCfg) (rb := rb) hext hpos hle15 hdec hmx
  simp only [show (OpSize.Q64 == OpSize.Q64) = true from rfl, ↓reduceIte] at hStep
  let pair := X86.cvtsd2si64 ((rb.readXmm src).extractLsb' 0 64) .RTZ
  have hRel : x86SimdRawRel ctx.v4Cfg rawCvttsd2si64 (envGetList env [vSrc]) [.int .w64 pair.1] := by
    simp only [rawCvttsd2si64, x86SimdRawRel, envGetList, List.map, x86EnvAgrees_lookup_xmm hag hSrc, argAt, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as128, pair]
  refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
    (wpOp_isaRaw_erased_elim ctx hlm rawCvttsd2si64 [.int .w64] [vSrc] env k _ rfl hRel rfl))))
    (reaches_lift_det hStep (x86EnvAgrees_pushBind hag
      (by simp [x86LocEnv, X86Regs.readReg64, X86Regs.writeRegSize, X86Regs.writeReg64, regFile_get_set_eq, pair])
      (fun l' hne _ => by cases l' with | xmm _ | ymmHi _ => rfl | flag f => cases f <;> rfl | gpr r => simp [x86LocEnv, X86Regs.readReg64, X86Regs.writeRegSize, X86Regs.writeReg64, regFile_get_set_ne _ (fun h => hne (congrArg X86Loc.gpr h))])) rfl)

/-- Under `x86SimdV4Arch` in `.traced` CT mode, every `.varTime` scalar FP `RawId` fails closed
    to `X86.pure False`. -/
theorem l1_rule_sse_fp_traced_fails_closed (envCtx : X86EnvCtx) (v4Cfg : X86CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect X86.X86DivW) → Prop)
    (rid : RawId) (eff : RawEffect) (retTys : List Ty)
    (hTab : x86SimdRawTable rid = some (eff, .varTime, retTys))
    (args : List VarId) (env : List Val) (k : List Val → X86.SepProp) :
    wpOp x86SimdV4Arch .traced envCtx v4Cfg ab onExit (.isaRaw rid args) env k = X86.pure False := by
  simp only [wpOp, x86SimdV4Arch, x86V4Arch, hTab]
  exact x86EmitLeakTraced_rawVarTime rid _

end ProofLib.X86.Lowering

end
