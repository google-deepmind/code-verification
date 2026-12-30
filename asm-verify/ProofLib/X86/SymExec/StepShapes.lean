/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.Logic.Hoare

/-!
# Minimal x86-64 Adversarial Stepper Shape Rules (`ProofLib.X86.SymExec.StepShapes`)

- **Layer / Role**: Untrusted verification infrastructure (`ProofLib.X86:Proof`, zero `Iris` imports).
- **Purpose**: Provides direct single-step Hoare rules over `X86.Reaches` covering the 8 core
  x86-64 architectural shapes:
  1. RMW memory-ALU (`add [base + disp], reg32`, e.g., `add [rdi], eax`).
  2. Partial-register 8-bit (`mov dst8, src8`, e.g., `mov al, bl`) preserving enclosing upper bits.
  3. Flag tri-state (`inc` preserving `CF`; `imul`/`bsf` undefined flag masks; `shl` count=0
     preserving all flags vs. nonzero count updating flags with `undefFlags`).
  4. Self-looping string instruction (`rep movsq`: `rcx = 0` exit and `rcx ≠ 0` single-step copy
     + self-loop).
  5. Implicit stack operations (`push`, `pop`, `call rel32`, `ret` on `[rsp]`).
  6. Faulting 128/64 unsigned division (`div r64`: valid quotient/remainder step, `#DE` on zero
     divisor, `#DE` on quotient overflow).
  7. 16-byte aligned 128-bit SSE moves (`movaps`/`movdqa`: aligned load/store steps and unaligned
     `#GP` fault steps).
  8. `syscall` (`0F 05`): 6-argument ABI (`rdi, rsi, rdx, r10, r8, r9`), hardware clobbers
     `rcx := pc + 2` and `r11 := rflags.toBitVec64`, and `rax := ret`.
-/

set_option autoImplicit false

public section

namespace X86

open AtomSep (Dfrac)
open scoped X86.SepNotation

/-! ## 0. Little-Endian Word Memory, Address, & Register-Width Helpers -/

/-- Simple base + displacement flat memory address (`seg = .none`, no SIB index, non-RIP-relative). -/
@[expose] def baseDispAddr (base : Reg64) (disp : BitVec 64 := 0#64) : MemAddr :=
  { base := some base, disp := disp }

/-- Sized GPR read on an `X86Regs` bundle (mirrors `CpuState.readRegSize`). -/
@[expose] def X86Regs.readRegSize (rb : X86Regs) (sz : OpSize) (r : Reg64) : BitVec 64 :=
  match sz with
  | .B8  => (rb.readReg8 (Reg8.lowOfReg64 r)).zeroExtend 64
  | .W16 => ((rb.regs.get r).truncate 16).zeroExtend 64
  | .D32 => (rb.readReg32 r).zeroExtend 64
  | .Q64 => rb.readReg64 r

/-- Sized GPR write on an `X86Regs` bundle (mirrors `CpuState.writeRegSize`). -/
@[expose] def X86Regs.writeRegSize (rb : X86Regs) (sz : OpSize) (r : Reg64) (v : BitVec 64) : X86Regs :=
  match sz with
  | .B8  => rb.writeReg8 (Reg8.lowOfReg64 r) (v.truncate 8)
  | .W16 =>
    { rb with regs := rb.regs.set r ((rb.regs.get r &&& 0xffffffffffff0000#64) ||| (v.truncate 16).zeroExtend 64) }
  | .D32 => rb.writeReg32 r (v.truncate 32)
  | .Q64 => rb.writeReg64 r v

private theorem leBytes32_len (v : BitVec 32) : (AsmCore.leBytes32 v).length = 4 := rfl
private theorem leBytes64_len (v : BitVec 64) : (AsmCore.leBytes64 v).length = 8 := rfl
private theorem leBytes128_len (v : BitVec 128) : (AsmCore.leBytes128 v).length = 16 := rfl

private theorem le_pow64_of_le16 {n : Nat} (h : n ≤ 16) : n ≤ 2 ^ 64 :=
  Nat.le_trans h (Nat.le_trans (show 16 ≤ 2 ^ 4 by decide) (Nat.pow_le_pow_right (by decide) (by decide)))

private theorem evalAddr_baseDisp {s : X86.State} {base : Reg64} {disp : BitVec 64} {len : Nat} :
    evalAddr s (baseDispAddr base disp) len = s.readReg64 base + disp := by
  simp only [evalAddr, evalEffectiveOffset, baseDispAddr, Bool.false_eq_true, ↓reduceIte,
    BitVec.add_zero]

private theorem read32_of_leBytes {m : X86.Memory} {addr : BitVec 64} {v : BitVec 32}
    (h : ∀ (i : Nat) (hi : i < (AsmCore.leBytes32 v).length),
      m.read8 (addr + BitVec.ofNat 64 i) = (AsmCore.leBytes32 v)[i]'hi) :
    m.read32 addr = v := by
  have h0 := h 0 (by rw [leBytes32_len]; omega)
  have h1 := h 1 (by rw [leBytes32_len]; omega)
  have h2 := h 2 (by rw [leBytes32_len]; omega)
  have h3 := h 3 (by rw [leBytes32_len]; omega)
  simp only [AsmCore.leBytes32, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2 h3
  unfold AsmCore.Mem.read32
  rw [h0, h1, h2, h3]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases c0 : i < 8
  · simp [c0]
  · by_cases c1 : i < 16
    · simp [c0, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]
    · by_cases c2 : i < 24
      · simp [c0, show ¬ i - 8 < 8 by omega, show i - 8 - 8 < 8 by omega,
              show 16 + (i - 8 - 8) = i by omega]
      · simp [c0, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega,
              show i - 8 - 8 - 8 < 8 by omega, show 24 + (i - 8 - 8 - 8) = i by omega]

private theorem read64_of_leBytes {m : X86.Memory} {addr : BitVec 64} {v : BitVec 64}
    (h : ∀ (i : Nat) (hi : i < (AsmCore.leBytes64 v).length),
      m.read8 (addr + BitVec.ofNat 64 i) = (AsmCore.leBytes64 v)[i]'hi) :
    m.read64 addr = v := by
  have h0 := h 0 (by rw [leBytes64_len]; omega); have h1 := h 1 (by rw [leBytes64_len]; omega)
  have h2 := h 2 (by rw [leBytes64_len]; omega); have h3 := h 3 (by rw [leBytes64_len]; omega)
  have h4 := h 4 (by rw [leBytes64_len]; omega); have h5 := h 5 (by rw [leBytes64_len]; omega)
  have h6 := h 6 (by rw [leBytes64_len]; omega); have h7 := h 7 (by rw [leBytes64_len]; omega)
  simp only [AsmCore.leBytes64, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2 h3 h4 h5 h6 h7
  unfold AsmCore.Mem.read64
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases c0 : i < 8
  · simp [c0]
  · by_cases c1 : i < 16
    · simp [c0, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]
    · by_cases c2 : i < 24
      · simp [c0, show ¬ i - 8 < 8 by omega, show i - 8 - 8 < 8 by omega,
              show 16 + (i - 8 - 8) = i by omega]
      · by_cases c3 : i < 32
        · simp [c0, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega,
                show i - 8 - 8 - 8 < 8 by omega, show 24 + (i - 8 - 8 - 8) = i by omega]
        · by_cases c4 : i < 40
          · simp [c0, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega,
                  show ¬ i - 8 - 8 - 8 < 8 by omega, show i - 8 - 8 - 8 - 8 < 8 by omega,
                  show 32 + (i - 8 - 8 - 8 - 8) = i by omega]
          · by_cases c5 : i < 48
            · simp [c0, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega,
                    show ¬ i - 8 - 8 - 8 < 8 by omega, show ¬ i - 8 - 8 - 8 - 8 < 8 by omega,
                    show i - 8 - 8 - 8 - 8 - 8 < 8 by omega,
                    show 40 + (i - 8 - 8 - 8 - 8 - 8) = i by omega]
            · by_cases c6 : i < 56
              · simp [c0, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega,
                      show ¬ i - 8 - 8 - 8 < 8 by omega, show ¬ i - 8 - 8 - 8 - 8 < 8 by omega,
                      show ¬ i - 8 - 8 - 8 - 8 - 8 < 8 by omega,
                      show i - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega,
                      show 48 + (i - 8 - 8 - 8 - 8 - 8 - 8) = i by omega]
              · simp [c0, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega,
                      show ¬ i - 8 - 8 - 8 < 8 by omega, show ¬ i - 8 - 8 - 8 - 8 < 8 by omega,
                      show ¬ i - 8 - 8 - 8 - 8 - 8 < 8 by omega,
                      show ¬ i - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega,
                      show i - 8 - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega,
                      show 56 + (i - 8 - 8 - 8 - 8 - 8 - 8 - 8) = i by omega]

private theorem read128_of_leBytes {m : X86.Memory} {addr : BitVec 64} {v : BitVec 128}
    (h : ∀ (i : Nat) (hi : i < (AsmCore.leBytes128 v).length),
      m.read8 (addr + BitVec.ofNat 64 i) = (AsmCore.leBytes128 v)[i]'hi) :
    m.read128 addr = v := by
  have hlo : m.read64 addr = v.extractLsb' 0 64 := by
    refine read64_of_leBytes fun i hi => ?_
    have hi16 : i < (AsmCore.leBytes128 v).length := by rw [leBytes128_len]; rw [leBytes64_len] at hi; omega
    rw [h i hi16]; unfold AsmCore.leBytes128
    exact List.getElem_append_left hi
  have hhi : m.read64 (addr + 8#64) = v.extractLsb' 64 64 := by
    refine read64_of_leBytes fun i hi => ?_
    have hi8 : i < 8 := by rw [leBytes64_len] at hi; exact hi
    have hi16 : 8 + i < (AsmCore.leBytes128 v).length := by rw [leBytes128_len]; omega
    have hadd : addr + 8#64 + BitVec.ofNat 64 i = addr + BitVec.ofNat 64 (8 + i) := by
      rw [BitVec.add_assoc]; congr 1
      change BitVec.ofNat 64 8 + BitVec.ofNat 64 i = BitVec.ofNat 64 (8 + i)
      rw [← BitVec.ofNat_add]
    rw [hadd, h (8 + i) hi16]
    have hge : (AsmCore.leBytes64 (v.extractLsb' 0 64)).length ≤ 8 + i := by rw [leBytes64_len]; omega
    have hget : (AsmCore.leBytes128 v)[8 + i]'hi16 =
        (AsmCore.leBytes64 (v.extractLsb' 64 64))[(8 + i) - (AsmCore.leBytes64 (v.extractLsb' 0 64)).length]'(by
          rw [leBytes64_len]; omega) :=
      List.getElem_append_right hge
    rw [hget]; congr 1; rw [leBytes64_len]; omega
  unfold AsmCore.Mem.read128
  rw [hlo, hhi]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases c0 : i < 64
  · simp [c0]
  · simp [c0, show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega]

private theorem state_readReg64_eq {s : X86.State} {rb : X86Regs} (hrb : X86Regs.ofState s = rb)
    (r : Reg64) : s.readReg64 r = rb.readReg64 r := by
  change (X86Regs.ofState s).regs.get r = rb.regs.get r; rw [hrb]

private theorem state_readReg8_eq {s : X86.State} {rb : X86Regs} (hrb : X86Regs.ofState s = rb)
    (r : Reg8) : s.readReg8 r = rb.readReg8 r := by
  rw [← hrb]; rfl

private theorem state_readXmm_eq {s : X86.State} {rb : X86Regs} (hrb : X86Regs.ofState s = rb)
    (r : XmmReg) : s.readXmm r = rb.readXmm r := by
  change (X86Regs.ofState s).xmms.get r = rb.xmms.get r; rw [hrb]

private theorem state_rflags_eq {s : X86.State} {rb : X86Regs} (hrb : X86Regs.ofState s = rb) :
    s.rflags = rb.rflags := by
  change (X86Regs.ofState s).rflags = rb.rflags; rw [hrb]

private theorem readRegSize_ofState {s : X86.State} {rb : X86Regs} (hrb : X86Regs.ofState s = rb)
    (sz : OpSize) (r : Reg64) : s.readRegSize sz r = rb.readRegSize sz r := by
  cases sz <;> (rw [← hrb]; rfl)

private theorem elim_agreeExcept_zero {P Q : SepProp} {rb : X86Regs} :
    (P ∗ (∃ₛ rbF : X86Regs, ⌜X86Regs.agreeExcept 0#16 RFlagsMask.none rb rbF⌝ ∗ regsOwn rbF) ∗ Q) ⊢
      (P ∗ regsOwn rb ∗ Q) :=
  sepConj_mono_right _ (sepConj_mono_left _ (sepExists_elim fun _ =>
    pure_sepConj_elim_left fun hag => by rw [X86Regs.agreeExcept_zero_iff.mp hag]; exact Entails.rfl))

/-! ## Shape 1: RMW Memory-ALU (`add [base + disp], reg32`, e.g., `add [rdi], eax`) -/

/-- Single-step rule for 32-bit read-modify-write `add [base + disp], src` (e.g., `add [rdi], eax`),
    updating `ptsToU32 (rb.readReg64 base + disp) .full vOld` in place and updating `rflags`
    deterministically (`undefFlags = .none`, `undefGpr = 0`). -/
theorem step_add_mem32_reg32 {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {base src : Reg64} {rb : X86Regs} {vOld : BitVec 32}
    (hext : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .add .D32 (.mem (baseDispAddr base disp)) (.reg src), bs.length)) :
    let addr := rb.readReg64 base + disp
    let af := computeAdd .D32 (vOld.zeroExtend 64) ((rb.readReg32 src).zeroExtend 64) false rb.rflags.df
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb ∗ ptsToU32 addr .full vOld)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn (rb.setRFlags af.2) ∗ ptsToU32 addr .full (af.1.truncate 32)) := by
  intro addr af
  refine Reaches.mono_post (fun _ => elim_agreeExcept_zero)
    (Reaches.step_mem_write_ptsTo (nextPc := pc + BitVec.ofNat 64 bs.length)
      (rb' := rb.setRFlags af.2) (bsOld := AsmCore.leBytes32 vOld)
      (bsNew := AsmCore.leBytes32 (af.1.truncate 32))
      (ug := 0#16) (uf := RFlagsMask.none)
      hext hpos hle15 hdec rfl fun s hrun hrip hrb hcw hcr hbytes => ?_)
  have haddr : evalAddr s (baseDispAddr base disp) bs.length = addr := by
    rw [evalAddr_baseDisp, state_readReg64_eq hrb]
  have hr32 : s.mem.read32 addr = vOld := read32_of_leBytes hbytes
  have hsrc : s.readRegSize .D32 src = (rb.readReg32 src).zeroExtend 64 := readRegSize_ofState hrb .D32 src
  have hdf : s.rflags.df = rb.rflags.df := by rw [state_rflags_eq hrb]
  have hcw4 : s.mem.canWrite addr 4 = true := hcw
  have hcr4 : s.mem.canRead addr 4 = true := hcr
  have hres : X86.execInstPure (.alu .add .D32 (.mem (baseDispAddr base disp)) (.reg src)) bs.length s =
      { state := ((s.setMem (s.mem.writeBytes addr (AsmCore.leBytes32 (af.1.truncate 32)))).setRFlags af.2).setRip
          (pc + BitVec.ofNat 64 bs.length)
        undefFlags := RFlagsMask.none } := by
    dsimp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand, readOpSize,
      writeRmOperand, writeOpSize]
    rw [haddr, hcr4, hr32, hsrc, hdf, hcw4, hrip]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, mem_write32_eq_writeBytes]
    rfl
  dsimp only; rw [hres]
  have hlen4 : (AsmCore.leBytes32 (af.1.truncate 32)).length ≤ 2 ^ 64 :=
    le_pow64_of_le16 (by rw [leBytes32_len]; decide)
  refine ⟨hrun, rfl, ?_, fun a => mem_writeBytes_perm _ _ _ a,
    fun a => mem_writeBytes_anon _ _ _ a,
    mem_writeBytes_in _ _ _ hlen4,
    fun a hout => mem_writeBytes_cells_out _ _ _ hlen4 hout,
    rfl, rfl, rfl, rfl, rfl⟩
  rw [← hrb]; rfl

/-! ## Shape 2: Partial-Register 8-Bit Move (`mov dst8, src8`, e.g., `mov al, bl`) -/

/-- Single-step rule for 8-bit register-to-register `mov dst8, src8` (e.g., `mov al, bl`),
    merging bits `[7:0]` (or `[15:8]` for `ah..bh`) while preserving all remaining bits of
    `dst8.toReg64` and all flags. -/
theorem step_mov_reg8_reg8 {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst src : Reg8} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .B8 (.reg8 dst) (.reg8 src), bs.length)) :
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn (rb.writeReg8 dst (rb.readReg8 src))) := by
  refine Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  have htrunc : ((s.readReg8 src).zeroExtend 64).truncate 8 = s.readReg8 src := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  dsimp only [execInstPure, execInstWithSvc, readOperand, writeRmOperand, EvalResult.pure]
  rw [htrunc, hrip]
  refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [← hrb]; rfl

/-! ## Shape 3: Flag Tri-State (`inc` Preserves `CF`, `imul`/`bsf` Undef Flags, `shl` Count=0) -/

/-- Single-step rule for register `inc dst` (`sz`): preserves `rb.rflags.cf` while updating
    `PF, AF, ZF, SF, OF` deterministically (`undefFlags = .none`). -/
theorem step_inc_reg {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {sz : OpSize} {dst : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.unary .inc sz (.reg dst), bs.length)) :
    let rf := computeAdd sz (rb.readRegSize sz dst) 1#64 false rb.rflags.df
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn ((rb.writeRegSize sz dst rf.1).setRFlags { rf.2 with cf := rb.rflags.cf })) := by
  intro rf
  refine Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  have ha : s.readRegSize sz dst = rb.readRegSize sz dst := readRegSize_ofState hrb sz dst
  have hf : s.rflags = rb.rflags := state_rflags_eq hrb
  have hres : X86.execInstPure (.unary .inc sz (.reg dst)) bs.length s =
      EvalResult.pure (((s.writeRegSize sz dst rf.1).setRFlags { rf.2 with cf := rb.rflags.cf }).setRip
        (pc + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, evalUnary, readRmOperand, writeRmOperand, EvalResult.pure]
    rw [ha, hf, hrip]
  dsimp only; rw [hres]
  cases sz <;>
    exact ⟨hrun, rfl, by rw [← hrb]; rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Single-step rule for 2-operand `imul dst, src` (`sz`): computes exact product and `CF`/`OF`,
    exposing architecturally undefined `mulUndefFlags` (`SF, ZF, AF, PF`) via `agreeExcept`. -/
theorem step_imul2_reg {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {sz : OpSize} {dst src : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.imul2 sz dst (.reg src), bs.length)) :
    let prod : Int := sInt sz (rb.readRegSize sz dst) * sInt sz (rb.readRegSize sz src)
    let res : BitVec 64 := BitVec.ofInt 64 prod &&& opSizeMask sz
    let ovf : Bool := prod != sInt sz res
    let rb' := (rb.writeRegSize sz dst res).setRFlags { rb.rflags with cf := ovf, of := ovf }
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        ∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept 0#16 mulUndefFlags rb' rbFinal⌝ ∗ regsOwn rbFinal) := by
  intro prod res ovf rb'
  refine Reaches.step_pure hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  have ha : s.readRegSize sz dst = rb.readRegSize sz dst := readRegSize_ofState hrb sz dst
  have hb : s.readRegSize sz src = rb.readRegSize sz src := readRegSize_ofState hrb sz src
  have hf : s.rflags = rb.rflags := state_rflags_eq hrb
  have hres : X86.execInstPure (.imul2 sz dst (.reg src)) bs.length s =
      { state := ((s.writeRegSize sz dst res).setRFlags { rb.rflags with cf := ovf, of := ovf }).setRip
          (pc + BitVec.ofNat 64 bs.length)
        undefFlags := mulUndefFlags } := by
    dsimp only [execInstPure, execInstWithSvc, evalImul2, evalImulBin, readRmOperand]
    rw [ha, hb, hf, hrip]
  dsimp only; rw [hres]
  cases sz <;>
    exact ⟨hrun, rfl, by dsimp only [rb']; rw [← hrb]; rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Single-step rule for register `bsf dst, src` (`sz ≠ .D32`): computes exact `ZF` and `dst`
    (preserving `dst` when `src = 0`) while leaving `bsfBsrUndefFlags` (`CF, OF, SF, AF, PF`)
    arbitrary. (For 32-bit `bsf`, `dst[63:32]` is architecturally undefined when `src = 0`.) -/
theorem step_bsf_reg {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {sz : OpSize} {dst src : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.bsf sz dst (.reg src), bs.length))
    (hsz : sz ≠ .D32 := by decide) :
    let rb' := match lowestSetBitAux (rb.readRegSize sz src) sz.bits sz.bits with
      | none     => rb.setRFlags { rb.rflags with zf := true }
      | some idx => (rb.writeRegSize sz dst (BitVec.ofNat 64 idx)).setRFlags { rb.rflags with zf := false }
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        ∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept 0#16 bsfBsrUndefFlags rb' rbFinal⌝ ∗ regsOwn rbFinal) := by
  intro rb'
  have hnoHi32 : (Instr.bsf sz dst (.reg src)).mayUndefGprHi32 = false := by
    cases sz <;> first | exact absurd rfl hsz | rfl
  have hne32 : (sz == .D32) = false := by
    cases sz <;> first | exact absurd rfl hsz | rfl
  refine Reaches.step_pure hext hpos hle15 hdec (fun s hrun hrip hrb => ?_) (hnoHi32 := hnoHi32)
  have hv : s.readRegSize sz src = rb.readRegSize sz src := readRegSize_ofState hrb sz src
  have hf : s.rflags = rb.rflags := state_rflags_eq hrb
  cases hfound : lowestSetBitAux (rb.readRegSize sz src) sz.bits sz.bits with
  | none =>
    have hres : X86.execInstPure (.bsf sz dst (.reg src)) bs.length s =
        { state := (s.setRFlags { rb.rflags with zf := true }).setRip (pc + BitVec.ofNat 64 bs.length)
          undefFlags := bsfBsrUndefFlags, undefGpr := 0#16, undefGprHi32 := 0#16 } := by
      dsimp only [execInstPure, execInstWithSvc, evalBitScan, readRmOperand]
      rw [hv, hrip, hf]
      simp only [Bool.false_eq_true, ↓reduceIte, hfound, hne32]
    dsimp only; rw [hres]
    refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    dsimp only [rb']; rw [hfound, ← hrb]; rfl
  | some idx =>
    have hres : X86.execInstPure (.bsf sz dst (.reg src)) bs.length s =
        { state := ((s.writeRegSize sz dst (BitVec.ofNat 64 idx)).setRFlags { rb.rflags with zf := false }).setRip
            (pc + BitVec.ofNat 64 bs.length)
          undefFlags := bsfBsrUndefFlags } := by
      dsimp only [execInstPure, execInstWithSvc, evalBitScan, readRmOperand]
      rw [hv, hrip, hf]
      simp only [Bool.false_eq_true, ↓reduceIte, hfound]
    dsimp only; rw [hres]
    cases sz <;>
      exact ⟨hrun, rfl, by dsimp only [rb']; rw [hfound, ← hrb]; rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Single-step rule for `shl dst, cl` (`Q64`) when masked shift count `(cl &&& 63) = 0`:
    leaves `dst` and ALL flags completely unchanged (`undefFlags = .none`). -/
theorem step_shl64_reg_cl_zero {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.shift .shl .Q64 (.reg dst) .cl, bs.length))
    (hcnt0 : ((rb.readReg8 .cl).toNat &&& 63) = 0) :
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗ regsOwn rb) := by
  refine Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  have hcl : s.readReg8 .cl = rb.readReg8 .cl := state_readReg8_eq hrb .cl
  have hq64 : (OpSize.Q64 == OpSize.Q64) = true := rfl
  have hres : X86.execInstPure (.shift .shl .Q64 (.reg dst) .cl) bs.length s =
      EvalResult.pure ((s.writeReg64 dst (s.readReg64 dst)).setRip (pc + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, evalShift, readRmOperand, readShiftCount,
      writeRmOperand, CpuState.readRegSize, CpuState.writeRegSize]
    rw [hcl, hq64, hrip]
    simp only [↓reduceIte, hcnt0, beq_self_eq_true]
  dsimp only; rw [hres]
  refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [← hrb]
  apply X86Regs.ext <;> try rfl
  apply RegFile.ext <;> (cases dst <;> rfl)

/-- Single-step rule for `shl dst, cl` (`Q64`) when masked shift count `c := (cl &&& 63) ≠ 0`:
    shifts `dst` left by `c`, sets `CF/PF/ZF/SF/OF`, and exposes `undefFlags = { cf := c ≥ 64,
    af := true, of := c != 1 }`. -/
theorem step_shl64_reg_cl_nonzero {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.shift .shl .Q64 (.reg dst) .cl, bs.length))
    (hcntNz : ((rb.readReg8 .cl).toNat &&& 63) ≠ 0) :
    let count := (rb.readReg8 .cl).toNat &&& 63
    let a := rb.readReg64 dst
    let r := if count ≥ 64 then 0#64 else (a <<< count) &&& opSizeMask .Q64
    let cf := if count ≤ 64 then a.getLsbD (64 - count) else false
    let of := if count == 1 then (r.getLsbD 63 != cf) else false
    let flags : RFlags :=
      { cf, pf := parity8 (r.truncate 8), af := false, zf := r == 0#64,
        sf := r.getLsbD 63, of, df := rb.rflags.df }
    let uf : RFlagsMask := { cf := count ≥ 64, af := true, of := count != 1 }
    let rb' := (rb.writeReg64 dst r).setRFlags flags
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        ∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept 0#16 uf rb' rbFinal⌝ ∗ regsOwn rbFinal) := by
  intro count a r cf of flags uf rb'
  refine Reaches.step_pure hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  have hcl : s.readReg8 .cl = rb.readReg8 .cl := state_readReg8_eq hrb .cl
  have ha : s.readReg64 dst = a := state_readReg64_eq hrb dst
  have hdf : s.rflags.df = rb.rflags.df := by rw [state_rflags_eq hrb]
  have hq64 : (OpSize.Q64 == OpSize.Q64) = true := rfl
  have hbeq : (((rb.readReg8 .cl).toNat &&& 63) == 0) = false := beq_false_of_ne hcntNz
  have hres : X86.execInstPure (.shift .shl .Q64 (.reg dst) .cl) bs.length s =
      { state := ((s.writeReg64 dst r).setRFlags flags).setRip (pc + BitVec.ofNat 64 bs.length)
        undefFlags := uf } := by
    dsimp only [execInstPure, execInstWithSvc, evalShift, readRmOperand, readShiftCount,
      writeRmOperand, CpuState.readRegSize, CpuState.writeRegSize, OpSize.bits]
    rw [hcl, hq64, ha, hdf, hrip]
    simp only [↓reduceIte, hbeq, Bool.false_eq_true]
    rfl
  dsimp only; rw [hres]
  refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  dsimp only [rb']; rw [← hrb]; rfl

/-! ## Shape 4: Self-Looping String Op (`rep movsq`) -/

/-- Canonical 3-byte `rep movsq` encoding (`F3 48 A5`). -/
@[expose] def repMovsqBytes : List (BitVec 8) := [0xF3#8, 0x48#8, 0xA5#8]

theorem decode_repMovsqBytes : X86.decode repMovsqBytes = some (.movs .Q64 .rep, 3) := by decide

/-- Zero-count `rep movsq` (`rcx = 0`): exits immediately to `pc + 3` without touching memory. -/
theorem step_rep_movsq_zero {cfg : RunCfg} {pc : BitVec 64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none)
    (hrcx : rb.readReg64 .rcx = 0#64) :
    Reaches cfg pc (codeAt pc repMovsqBytes ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + 3#64⌝ ∗ regsOwn rb) := by
  refine Reaches.step_pure_det hext (by decide) (by decide) decode_repMovsqBytes
    fun s hrun hrip hrb => ?_
  have hrcxS : s.readReg64 .rcx = 0#64 := (state_readReg64_eq hrb .rcx).trans hrcx
  dsimp only [execInstPure, execInstWithSvc, EvalResult.pure]
  rw [hrcxS, hrip]
  exact ⟨hrun, rfl, hrb, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Single-iteration forward (`df = false`) `rep movsq` (`rcx ≠ 0`): copies 8 bytes from `[rsi]` to
    `[rdi]`, advances `rsi += 8` and `rdi += 8`, decrements `rcx -= 1`, and self-loops to `pc`
    when `rcx - 1 ≠ 0` or exits to `pc + 3` when `rcx - 1 = 0`. -/
theorem step_rep_movsq_step {cfg : RunCfg} {pc : BitVec 64} {rb : X86Regs}
    {q : Dfrac} {val oldDst : BitVec 64}
    (hext : cfg.prog.externAt? pc = none)
    (hdf : rb.rflags.df = false)
    (hrcx : rb.readReg64 .rcx ≠ 0#64) :
    let rsi := rb.readReg64 .rsi
    let rdi := rb.readReg64 .rdi
    let rcx' := rb.readReg64 .rcx - 1#64
    let nextPc := if rcx' == 0#64 then pc + 3#64 else pc
    let rb' := ((rb.writeReg64 .rsi (rsi + 8#64)).writeReg64 .rdi (rdi + 8#64)).writeReg64 .rcx rcx'
    Reaches cfg pc (codeAt pc repMovsqBytes ∗ regsOwn rb ∗ ptsToU64 rsi q val ∗ ptsToU64 rdi .full oldDst)
      (fun pc' => ⌜pc' = nextPc⌝ ∗ regsOwn rb' ∗ ptsToU64 rsi q val ∗ ptsToU64 rdi .full val) := by
  intro rsi rdi rcx' nextPc rb'
  refine Reaches.mono_post (fun _ => elim_agreeExcept_zero)
    (Reaches.step_mem_read_write_ptsTo (nextPc := nextPc) (rb' := rb')
      (readAddr := rsi) (writeAddr := rdi)
      (readBs := AsmCore.leBytes64 val) (bsOld := AsmCore.leBytes64 oldDst)
      (bsNew := AsmCore.leBytes64 val) (ug := 0#16) (uf := RFlagsMask.none)
      hext (by decide) (by decide) decode_repMovsqBytes rfl
      fun s hrun hrip hrb hcrR hbytesR _ hcwW _ => ?_)
  have hrcxS : s.readReg64 .rcx = rb.readReg64 .rcx := state_readReg64_eq hrb .rcx
  have hrsiS : s.readReg64 .rsi = rsi := state_readReg64_eq hrb .rsi
  have hrdiS : s.readReg64 .rdi = rdi := state_readReg64_eq hrb .rdi
  have hdfS : s.rflags.df = false := (state_rflags_eq hrb ▸ hdf)
  have hne0 : (rb.readReg64 .rcx == 0#64) = false := beq_false_of_ne hrcx
  have hr64 : s.mem.read64 rsi = val := read64_of_leBytes hbytesR
  have hcr8 : s.mem.canRead rsi 8 = true := hcrR
  have hcw8 : s.mem.canWrite rdi 8 = true := hcwW
  have hrcxKeep : ∀ m', (((s.setMem m').writeReg64 .rsi (rsi + 8#64)).writeReg64 .rdi (rdi + 8#64)).readReg64 .rcx =
      rb.readReg64 .rcx := fun _ => by
    simpa [CpuState.setMem, CpuState.writeReg64, CpuState.readReg64, RegFile.get, RegFile.set] using hrcxS
  have hres : X86.execInstPure (.movs .Q64 .rep) repMovsqBytes.length s =
      EvalResult.pure (((((s.setMem (s.mem.writeBytes rdi (AsmCore.leBytes64 val))).writeReg64 .rsi
        (rsi + 8#64)).writeReg64 .rdi (rdi + 8#64)).writeReg64 .rcx rcx').setRip nextPc) := by
    dsimp only [execInstPure, execInstWithSvc, readOpSize, writeOpSize, repMovsqBytes, List.length_cons,
      List.length_nil]
    rw [hrcxS, hne0, hrsiS, hrdiS, hcr8, hr64, hcw8, hdfS, hrip]
    simp only [Bool.false_eq_true, Bool.and_false, Bool.not_true, ↓reduceIte,
      show (RepPrefix.rep != RepPrefix.none) = true from rfl,
      show stringStepDelta .Q64 false = 8#64 from rfl, hrcxKeep, mem_write64_eq_writeBytes]
    rfl
  dsimp only; rw [hres]
  have hlen8 : (AsmCore.leBytes64 val).length ≤ 2 ^ 64 := le_pow64_of_le16 (by rw [leBytes64_len]; decide)
  refine ⟨hrun, rfl, ?_, fun a => mem_writeBytes_perm _ _ _ a,
    fun a => mem_writeBytes_anon _ _ _ a,
    mem_writeBytes_in _ _ _ hlen8,
    fun a hout => mem_writeBytes_cells_out _ _ _ hlen8 hout,
    rfl, rfl, rfl, rfl, rfl⟩
  dsimp only [rb']; rw [← hrb]; rfl

/-! ## Shape 5: Implicit Stack Operations (`push`, `pop`, `call rel32`, `ret`) -/

/-- Single-step rule for 64-bit `push src` into `ptsToUninit (rsp - 8) 8`. -/
theorem step_push_reg64 {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {src : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.push .Q64 (.reg src), bs.length)) :
    let newRsp := rb.readReg64 .rsp - 8#64
    let v := rb.readReg64 src
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb ∗ ptsToUninit newRsp 8)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn (rb.writeReg64 .rsp newRsp) ∗ ptsToU64 newRsp .full v) := by
  intro newRsp v
  refine Reaches.mono_post (fun _ => elim_agreeExcept_zero)
    (Reaches.step_mem_write_uninit (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := newRsp) (rb' := rb.writeReg64 .rsp newRsp) (bsNew := AsmCore.leBytes64 v)
      (ug := 0#16) (uf := RFlagsMask.none)
      hext hpos hle15 hdec fun s hrun hrip hrb hcw => ?_)
  have hrsp : s.readReg64 .rsp = rb.readReg64 .rsp := state_readReg64_eq hrb .rsp
  have hsrc : s.readReg64 src = v := state_readReg64_eq hrb src
  have hcw8 : s.mem.canWrite newRsp 8 = true := hcw
  have hres : X86.execInstPure (.push .Q64 (.reg src)) bs.length s =
      EvalResult.pure (((s.setMem (s.mem.writeBytes newRsp (AsmCore.leBytes64 v))).writeReg64 .rsp
        newRsp).setRip (pc + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readOperand, CpuState.readRegSize, writeOpSize, OpSize.bytes]
    rw [hsrc, hrsp, hcw8, hrip]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, mem_write64_eq_writeBytes]
    rfl
  dsimp only; rw [hres]
  have hlen8 : (AsmCore.leBytes64 v).length ≤ 2 ^ 64 := le_pow64_of_le16 (by rw [leBytes64_len]; decide)
  refine ⟨hrun, rfl, ?_, fun a => mem_writeBytes_perm _ _ _ a,
    fun a => mem_writeBytes_anon _ _ _ a,
    mem_writeBytes_in _ _ _ hlen8,
    fun a hout => mem_writeBytes_cells_out _ _ _ hlen8 hout,
    rfl, rfl, rfl, rfl, rfl⟩
  rw [← hrb]; rfl

/-- Single-step rule for 64-bit `pop dst` from `ptsToU64 rsp q v` (handles `pop rsp` accurately). -/
theorem step_pop_reg64 {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst : Reg64} {rb : X86Regs} {q : Dfrac} {v : BitVec 64}
    (hext : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.pop .Q64 (.reg dst), bs.length)) :
    let rsp := rb.readReg64 .rsp
    let rb' := (rb.writeReg64 .rsp (rsp + 8#64)).writeReg64 dst v
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb ∗ ptsToU64 rsp q v)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn rb' ∗ ptsToU64 rsp q v) := by
  intro rsp rb'
  refine Reaches.mono_post (fun _ => elim_agreeExcept_zero)
    (Reaches.step_mem_read (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := rsp) (rb' := rb') (q := q) (memBs := AsmCore.leBytes64 v)
      (ug := 0#16) (uf := RFlagsMask.none)
      hext hpos hle15 hdec fun s hrun hrip hrb hcr hbytes => ?_)
  have hrsp : s.readReg64 .rsp = rsp := state_readReg64_eq hrb .rsp
  have hr64 : s.mem.read64 rsp = v := read64_of_leBytes hbytes
  have hcr8 : s.mem.canRead rsp 8 = true := hcr
  have hres : X86.execInstPure (.pop .Q64 (.reg dst)) bs.length s =
      EvalResult.pure (((s.writeReg64 .rsp (rsp + 8#64)).writeReg64 dst v).setRip
        (pc + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readOpSize, writeRmOperand, CpuState.writeRegSize, OpSize.bytes]
    rw [hrsp, hcr8, hr64, hrip]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  dsimp only; rw [hres]
  refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  dsimp only [rb']; rw [← hrb]; rfl

/-- Single-step rule for relative `call rel32` pushing return address `pc + bs.length` to
    `ptsToUninit (rsp - 8) 8`. -/
theorem step_call_rel {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.callRel disp, bs.length)) :
    let nextRip := pc + BitVec.ofNat 64 bs.length
    let newRsp := rb.readReg64 .rsp - 8#64
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb ∗ ptsToUninit newRsp 8)
      (fun pc' => ⌜pc' = nextRip + disp⌝ ∗
        regsOwn (rb.writeReg64 .rsp newRsp) ∗ ptsToU64 newRsp .full nextRip) := by
  intro nextRip newRsp
  refine Reaches.mono_post (fun _ => elim_agreeExcept_zero)
    (Reaches.step_mem_write_uninit (nextPc := nextRip + disp)
      (addr := newRsp) (rb' := rb.writeReg64 .rsp newRsp) (bsNew := AsmCore.leBytes64 nextRip)
      (ug := 0#16) (uf := RFlagsMask.none)
      hext hpos hle15 hdec fun s hrun hrip hrb hcw => ?_)
  have hrsp : s.readReg64 .rsp = rb.readReg64 .rsp := state_readReg64_eq hrb .rsp
  have hcw8 : s.mem.canWrite newRsp 8 = true := hcw
  have hres : X86.execInstPure (.callRel disp) bs.length s =
      EvalResult.pure (((s.setMem (s.mem.writeBytes newRsp (AsmCore.leBytes64 nextRip))).writeReg64
        .rsp newRsp).setRip (nextRip + disp)) := by
    dsimp only [execInstPure, execInstWithSvc, writeOpSize]
    rw [hrsp, hrip, hcw8]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, mem_write64_eq_writeBytes]
    rfl
  dsimp only; rw [hres]
  have hlen8 : (AsmCore.leBytes64 nextRip).length ≤ 2 ^ 64 := le_pow64_of_le16 (by rw [leBytes64_len]; decide)
  refine ⟨hrun, rfl, ?_, fun a => mem_writeBytes_perm _ _ _ a,
    fun a => mem_writeBytes_anon _ _ _ a,
    mem_writeBytes_in _ _ _ hlen8,
    fun a hout => mem_writeBytes_cells_out _ _ _ hlen8 hout,
    rfl, rfl, rfl, rfl, rfl⟩
  rw [← hrb]; rfl

/-- Single-step rule for 1-byte `ret` (`0xC3`) popping `retAddr` from `ptsToU64 rsp q retAddr`. -/
theorem step_ret {cfg : RunCfg} {pc retAddr : BitVec 64} {rb : X86Regs} {q : Dfrac}
    (hext : cfg.prog.externAt? pc = none) :
    let rsp := rb.readReg64 .rsp
    Reaches cfg pc (codeAt pc [0xC3#8] ∗ regsOwn rb ∗ ptsToU64 rsp q retAddr)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ regsOwn (rb.writeReg64 .rsp (rsp + 8#64)) ∗ ptsToU64 rsp q retAddr) := by
  intro rsp
  have hdec : X86.decode [0xC3#8] = some (.ret 0#16, 1) := by decide
  refine Reaches.mono_post (fun _ => elim_agreeExcept_zero)
    (Reaches.step_mem_read (nextPc := retAddr) (addr := rsp)
      (rb' := rb.writeReg64 .rsp (rsp + 8#64)) (q := q) (memBs := AsmCore.leBytes64 retAddr)
      (ug := 0#16) (uf := RFlagsMask.none)
      hext (by decide) (by decide) hdec fun s hrun _ hrb hcr hbytes => ?_)
  have hrsp : s.readReg64 .rsp = rsp := state_readReg64_eq hrb .rsp
  have hr64 : s.mem.read64 rsp = retAddr := read64_of_leBytes hbytes
  have hcr8 : s.mem.canRead rsp 8 = true := hcr
  have hres : X86.execInstPure (.ret 0#16) [0xC3#8].length s =
      EvalResult.pure ((s.writeReg64 .rsp (rsp + 8#64)).setRip retAddr) := by
    dsimp only [execInstPure, execInstWithSvc, readOpSize]
    rw [hrsp, hcr8, hr64]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      show (0#16 : BitVec 16).zeroExtend 64 = 0#64 from rfl, BitVec.add_zero]
  dsimp only; rw [hres]
  refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [← hrb]; rfl

/-! ## Shape 6: Faulting 128/64 Unsigned Division (`div r64`) -/

/-- Valid 128/64 unsigned division `div src` (`d ≠ 0` and quotient `< 2^64`): sets
    `rax := (rdx:rax) / d`, `rdx := (rdx:rax) % d`, and marks all status flags undefined
    (`undefFlags = RFlagsMask.all`). -/
theorem step_div_reg64_ok {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {src : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mulDiv .div .Q64 (.reg src), bs.length))
    (hne0 : rb.readReg64 src ≠ 0#64)
    (hnoOvf : (((rb.readReg64 .rdx).toNat <<< 64) ||| (rb.readReg64 .rax).toNat) /
        (rb.readReg64 src).toNat < 2 ^ 64) :
    let dividend : Nat := ((rb.readReg64 .rdx).toNat <<< 64) ||| (rb.readReg64 .rax).toNat
    let d : Nat := (rb.readReg64 src).toNat
    let rb' := (rb.writeReg64 .rax (BitVec.ofNat 64 (dividend / d))).writeReg64 .rdx
      (BitVec.ofNat 64 (dividend % d))
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        ∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept 0#16 RFlagsMask.all rb' rbFinal⌝ ∗ regsOwn rbFinal) := by
  intro dividend d rb'
  refine Reaches.step_pure hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  have hsrc : s.readReg64 src = rb.readReg64 src := state_readReg64_eq hrb src
  have hrax : s.readReg64 .rax = rb.readReg64 .rax := state_readReg64_eq hrb .rax
  have hrdx : s.readReg64 .rdx = rb.readReg64 .rdx := state_readReg64_eq hrb .rdx
  have hbeq : (rb.readReg64 src == 0#64) = false := beq_false_of_ne hne0
  have hnotGe : ¬ ((((rb.readReg64 .rdx).toNat <<< 64) ||| (rb.readReg64 .rax).toNat) /
      (rb.readReg64 src).toNat ≥ 2 ^ 64) := Nat.not_le.mpr hnoOvf
  have hres : X86.execInstPure (.mulDiv .div .Q64 (.reg src)) bs.length s =
      { state := ((s.writeReg64 .rax (BitVec.ofNat 64 (dividend / d))).writeReg64 .rdx
          (BitVec.ofNat 64 (dividend % d))).setRip (pc + BitVec.ofNat 64 bs.length)
        undefFlags := RFlagsMask.all } := by
    dsimp only [execInstPure, execInstWithSvc, evalMulDiv, readRmOperand, CpuState.readRegSize, OpSize.bits]
    rw [hsrc, hbeq, hrax, hrdx, hrip]
    simp only [Bool.false_eq_true, show (1 <<< 64 : Nat) = 2 ^ 64 from rfl, hnotGe, ↓reduceIte]
    rfl
  dsimp only; rw [hres]
  refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  dsimp only [rb']; rw [← hrb]; rfl

/-- Faulting 128/64 unsigned division `div src` when `src = 0`: transitions deterministically to
    `.Exception "#DE: division by zero"`. -/
theorem step_div_reg64_zero_fault {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {src : Reg64} {rb : X86Regs} {post : BitVec 64 → SepProp}
    (hext : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mulDiv .div .Q64 (.reg src), bs.length))
    (hzero : rb.readReg64 src = 0#64)
    (hfault : cfg.onFault "#DE: division by zero") :
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb) post := by
  refine Reaches.step_fault hext hpos hle15 hdec (by simp) (fun s _ _ hrb => ?_) hfault
  have hsrc : s.readReg64 src = 0#64 := (state_readReg64_eq hrb src).trans hzero
  dsimp only [execInstPure, execInstWithSvc, evalMulDiv, readRmOperand, CpuState.readRegSize]
  rw [hsrc]; rfl

/-- Faulting 128/64 unsigned division `div src` when `src ≠ 0` and `(rdx:rax) / src ≥ 2^64`:
    transitions deterministically to `.Exception "#DE: unsigned division quotient overflow"`. -/
theorem step_div_reg64_overflow_fault {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {src : Reg64} {rb : X86Regs} {post : BitVec 64 → SepProp}
    (hext : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mulDiv .div .Q64 (.reg src), bs.length))
    (hne0 : rb.readReg64 src ≠ 0#64)
    (hovf : (((rb.readReg64 .rdx).toNat <<< 64) ||| (rb.readReg64 .rax).toNat) /
        (rb.readReg64 src).toNat ≥ 2 ^ 64)
    (hfault : cfg.onFault "#DE: unsigned division quotient overflow") :
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb) post := by
  refine Reaches.step_fault hext hpos hle15 hdec (by simp) (fun s _ _ hrb => ?_) hfault
  have hsrc : s.readReg64 src = rb.readReg64 src := state_readReg64_eq hrb src
  have hrax : s.readReg64 .rax = rb.readReg64 .rax := state_readReg64_eq hrb .rax
  have hrdx : s.readReg64 .rdx = rb.readReg64 .rdx := state_readReg64_eq hrb .rdx
  have hbeq : (rb.readReg64 src == 0#64) = false := beq_false_of_ne hne0
  dsimp only [execInstPure, execInstWithSvc, evalMulDiv, readRmOperand, CpuState.readRegSize, OpSize.bits]
  rw [hsrc, hbeq, hrax, hrdx]
  simp only [Bool.false_eq_true, show (1 <<< 64 : Nat) = 2 ^ 64 from rfl, hovf, ↓reduceIte]
  rfl

/-! ## Shape 7: 16-Byte Aligned 128-Bit SSE Load & Store (`movaps` / `movdqa`) -/

/-- Aligned 128-bit SSE load (`movaps`/`movdqa` `dst, [base + disp]`): requires 16-byte alignment
    `(addr &&& 0xf#64) = 0#64` and `ptsToU128 addr q v`, writing `v` into `dst`. -/
theorem step_sse_load128_aligned {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {kind : SseMoveKind} {dst : XmmReg} {base : Reg64} {rb : X86Regs} {q : Dfrac} {v : BitVec 128}
    (hext : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.sseMove128 kind (.xmm dst) (.mem (baseDispAddr base disp)), bs.length))
    (halign : ((rb.readReg64 base + disp) &&& 0xf#64) = 0#64) :
    let addr := rb.readReg64 base + disp
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb ∗ ptsToU128 addr q v)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn (rb.writeXmm dst v) ∗ ptsToU128 addr q v) := by
  intro addr
  refine Reaches.mono_post (fun _ => elim_agreeExcept_zero)
    (Reaches.step_mem_read (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb.writeXmm dst v) (q := q) (memBs := AsmCore.leBytes128 v)
      (ug := 0#16) (uf := RFlagsMask.none)
      hext hpos hle15 hdec fun s hrun hrip hrb hcr hbytes => ?_)
  have haddr : evalAddr s (baseDispAddr base disp) bs.length = addr := by
    rw [evalAddr_baseDisp, state_readReg64_eq hrb]
  have hr128 : s.mem.read128 addr = v := read128_of_leBytes hbytes
  rw [leBytes128_len] at hcr
  have hres : X86.execInstPure (.sseMove128 kind (.xmm dst) (.mem (baseDispAddr base disp))) bs.length s =
      EvalResult.pure ((s.writeXmm dst v).setRip (pc + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, evalSseMove128, readXmmRm128, readMem128]
    rw [haddr, halign, hcr, hr128, hrip]
    simp only [bne_self_eq_false, Bool.and_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  dsimp only; rw [hres]
  refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [← hrb]; rfl

/-- Unaligned 128-bit SSE load (`movaps`/`movdqa`) when `(addr &&& 0xf#64) ≠ 0#64`: faults with
    `.Exception "#GP: unaligned 128-bit SSE memory load"` before checking memory permissions. -/
theorem step_sse_load128_unaligned_fault {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {kind : SseMoveKind} {dst : XmmReg} {base : Reg64} {rb : X86Regs} {post : BitVec 64 → SepProp}
    (hext : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.sseMove128 kind (.xmm dst) (.mem (baseDispAddr base disp)), bs.length))
    (hkind : kind = .movaps ∨ kind = .movdqa)
    (hunalign : ((rb.readReg64 base + disp) &&& 0xf#64) ≠ 0#64)
    (hfault : cfg.onFault "#GP: unaligned 128-bit SSE memory load") :
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb) post := by
  refine Reaches.step_fault hext hpos hle15 hdec (by simp) (fun s _ _ hrb => ?_) hfault
  have haddr : evalAddr s (baseDispAddr base disp) bs.length = rb.readReg64 base + disp := by
    rw [evalAddr_baseDisp, state_readReg64_eq hrb]
  have hreq : (kind == .movaps || kind == .movdqa) = true := by
    rcases hkind with rfl | rfl <;> rfl
  have hbne : (((rb.readReg64 base + disp) &&& 0xf#64) != 0#64) = true := bne_iff_ne.mpr hunalign
  dsimp only [execInstPure, execInstWithSvc, evalSseMove128, readXmmRm128, readMem128]
  rw [haddr, hreq, hbne]; rfl

private theorem mem_write_pure_obligations {s : X86.State} {nextPc addr : BitVec 64}
    {rb' : X86Regs} {bs : List (BitVec 8)}
    (hrun : s.status = .Running)
    (hreg : X86Regs.ofState s = rb')
    (hlen : bs.length ≤ 2 ^ 64) :
    let res := EvalResult.pure ((s.setMem (s.mem.writeBytes addr bs)).setRip nextPc)
    res.state.status = .Running ∧ res.state.rip = nextPc ∧
    X86Regs.ofState res.state = rb' ∧
    (∀ a, res.state.mem.perm a = s.mem.perm a) ∧
    (∀ a, res.state.mem.isAnon a = s.mem.isAnon a) ∧
    (∀ (i : Nat) (hi : i < bs.length),
      res.state.mem.isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
      res.state.mem.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi) ∧
    (∀ a, ¬ (a - addr).toNat < bs.length → res.state.mem.cells a = s.mem.cells a) ∧
    res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧
    res.state.os = s.os ∧ res.undefGpr = 0#16 ∧ res.undefFlags = RFlagsMask.none :=
  ⟨hrun, rfl, hreg, fun a => mem_writeBytes_perm s.mem addr bs a,
   fun a => mem_writeBytes_anon s.mem addr bs a,
   mem_writeBytes_in s.mem addr bs hlen,
   fun _ hout => mem_writeBytes_cells_out s.mem addr bs hlen hout,
   rfl, rfl, rfl, rfl, rfl⟩

/-- Aligned 128-bit SSE store (`movaps`/`movdqa` `[base + disp], src`) overwriting `ptsToU128`. -/
theorem step_sse_store128_aligned_ptsTo {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {kind : SseMoveKind} {base : Reg64} {src : XmmReg} {rb : X86Regs} {vOld : BitVec 128}
    (hext : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.sseMove128 kind (.mem (baseDispAddr base disp)) (.xmm src), bs.length))
    (halign : ((rb.readReg64 base + disp) &&& 0xf#64) = 0#64) :
    let addr := rb.readReg64 base + disp
    let v := rb.readXmm src
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb ∗ ptsToU128 addr .full vOld)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗ regsOwn rb ∗ ptsToU128 addr .full v) := by
  intro addr v
  refine Reaches.mono_post (fun _ => elim_agreeExcept_zero)
    (Reaches.step_mem_write_ptsTo (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb) (bsOld := AsmCore.leBytes128 vOld) (bsNew := AsmCore.leBytes128 v)
      (ug := 0#16) (uf := RFlagsMask.none)
      hext hpos hle15 hdec (by rw [leBytes128_len, leBytes128_len]) fun s hrun hrip hrb hcw _ _ => ?_)
  have haddr : evalAddr s (baseDispAddr base disp) bs.length = addr := by
    rw [evalAddr_baseDisp, state_readReg64_eq hrb]
  have hsrc : s.readXmm src = v := state_readXmm_eq hrb src
  rw [leBytes128_len] at hcw
  have hres : X86.execInstPure (.sseMove128 kind (.mem (baseDispAddr base disp)) (.xmm src)) bs.length s =
      EvalResult.pure ((s.setMem (s.mem.writeBytes addr (AsmCore.leBytes128 v))).setRip
        (pc + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, evalSseMove128, readXmmRm128, writeMem128]
    rw [hsrc, haddr, halign, hcw, hrip]
    simp only [bne_self_eq_false, Bool.and_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      mem_write128_eq_writeBytes]
  dsimp only; rw [hres]
  exact mem_write_pure_obligations hrun hrb (le_pow64_of_le16 (by rw [leBytes128_len]; decide))

/-- Aligned 128-bit SSE store (`movaps`/`movdqa` `[base + disp], src`) initializing `ptsToUninit addr 16`. -/
theorem step_sse_store128_aligned_uninit {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {kind : SseMoveKind} {base : Reg64} {src : XmmReg} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.sseMove128 kind (.mem (baseDispAddr base disp)) (.xmm src), bs.length))
    (halign : ((rb.readReg64 base + disp) &&& 0xf#64) = 0#64) :
    let addr := rb.readReg64 base + disp
    let v := rb.readXmm src
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb ∗ ptsToUninit addr 16)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗ regsOwn rb ∗ ptsToU128 addr .full v) := by
  intro addr v
  rw [← leBytes128_len v]
  refine Reaches.mono_post (fun _ => elim_agreeExcept_zero)
    (Reaches.step_mem_write_uninit (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb) (bsNew := AsmCore.leBytes128 v)
      (ug := 0#16) (uf := RFlagsMask.none)
      hext hpos hle15 hdec fun s hrun hrip hrb hcw => ?_)
  have haddr : evalAddr s (baseDispAddr base disp) bs.length = addr := by
    rw [evalAddr_baseDisp, state_readReg64_eq hrb]
  have hsrc : s.readXmm src = v := state_readXmm_eq hrb src
  rw [leBytes128_len] at hcw
  have hres : X86.execInstPure (.sseMove128 kind (.mem (baseDispAddr base disp)) (.xmm src)) bs.length s =
      EvalResult.pure ((s.setMem (s.mem.writeBytes addr (AsmCore.leBytes128 v))).setRip
        (pc + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, evalSseMove128, readXmmRm128, writeMem128]
    rw [hsrc, haddr, halign, hcw, hrip]
    simp only [bne_self_eq_false, Bool.and_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      mem_write128_eq_writeBytes]
  dsimp only; rw [hres]
  exact mem_write_pure_obligations hrun hrb (le_pow64_of_le16 (by rw [leBytes128_len]; decide))

/-- Unaligned 128-bit SSE store (`movaps`/`movdqa`) when `(addr &&& 0xf#64) ≠ 0#64`: faults with
    `.Exception "#GP: unaligned 128-bit SSE memory store"`. -/
theorem step_sse_store128_unaligned_fault {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {kind : SseMoveKind} {base : Reg64} {src : XmmReg} {rb : X86Regs} {post : BitVec 64 → SepProp}
    (hext : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.sseMove128 kind (.mem (baseDispAddr base disp)) (.xmm src), bs.length))
    (hkind : kind = .movaps ∨ kind = .movdqa)
    (hunalign : ((rb.readReg64 base + disp) &&& 0xf#64) ≠ 0#64)
    (hfault : cfg.onFault "#GP: unaligned 128-bit SSE memory store") :
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb) post := by
  refine Reaches.step_fault hext hpos hle15 hdec (by simp) (fun s _ _ hrb => ?_) hfault
  have haddr : evalAddr s (baseDispAddr base disp) bs.length = rb.readReg64 base + disp := by
    rw [evalAddr_baseDisp, state_readReg64_eq hrb]
  have hreq : (kind == .movaps || kind == .movdqa) = true := by
    rcases hkind with rfl | rfl <;> rfl
  have hbne : (((rb.readReg64 base + disp) &&& 0xf#64) != 0#64) = true := bne_iff_ne.mpr hunalign
  dsimp only [execInstPure, execInstWithSvc, evalSseMove128, readXmmRm128, writeMem128]
  rw [haddr, hreq, hbne]; rfl

/-! ## Shape 8: `SYSCALL` Clobbering `rcx`/`r11` + 6 Args → `rax` Result -/

/-- Pure specification of x86-64 `SYSCALL`/`SYSRETQ` register effects: sets `rax := ret` and
    kernel-clobbered `rcx := rcx'` and `r11 := r11'`, and preserves all 6 syscall argument
    registers (`rdi, rsi, rdx, r10, r8, r9`), `rsp`, `rflags`, `xmms`, and `mxcsr`. -/
theorem afterSyscallRegs_effects (rb : X86Regs) (rcx' r11' ret : BitVec 64) :
    let rb' := Reaches.afterSyscallRegs rb rcx' r11' ret
    rb'.readReg64 .rax = ret ∧
    rb'.readReg64 .rcx = rcx' ∧
    rb'.readReg64 .r11 = r11' ∧
    rb'.readReg64 .rdi = rb.readReg64 .rdi ∧
    rb'.readReg64 .rsi = rb.readReg64 .rsi ∧
    rb'.readReg64 .rdx = rb.readReg64 .rdx ∧
    rb'.readReg64 .r10 = rb.readReg64 .r10 ∧
    rb'.readReg64 .r8  = rb.readReg64 .r8  ∧
    rb'.readReg64 .r9  = rb.readReg64 .r9  ∧
    rb'.readReg64 .rsp = rb.readReg64 .rsp ∧
    rb'.rflags = rb.rflags ∧
    rb'.xmms = rb.xmms ∧
    rb'.mxcsr = rb.mxcsr :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Single-step rule for a 6-argument `syscall` (`0F 05`) dispatched through a pure handler `h`
    receiving `(rdi, rsi, rdx, r10, r8, r9, rsp)` and returning `ret` in `rax`, nondeterministically
    havocing `rcx` and `r11`. -/
theorem step_syscall_6arg_ret {cfg : RunCfg} {pc : BitVec 64} {rb : X86Regs}
    {h : AsmCore.SyscallHandler} {ret : BitVec 64}
    (hext : cfg.prog.externAt? pc = none)
    (hsvc : ∀ s : X86.State,
      s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
      ∀ sRaw : X86.State, cfg.prog.svc (X86.syscallPreState 2 s) sRaw ↔
        sRaw = X86.liftHandler h (X86.syscallPreState 2 s))
    (hret : ∀ s : X86.State,
      s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
      h X86.x86Abi
        { a0 := rb.readReg64 .rdi, a1 := rb.readReg64 .rsi, a2 := rb.readReg64 .rdx,
          a3 := rb.readReg64 .r10, a4 := rb.readReg64 .r8,  a5 := rb.readReg64 .r9,
          sp := rb.readReg64 .rsp }
        s.mem s.os = AsmCore.SyscallResult.retVal s.mem s.os ret) :
    Reaches cfg pc (codeAt pc Reaches.syscallBytes ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + 2#64⌝ ∗ Reaches.afterSyscallRegsOwn rb ret) := by
  refine Reaches.step_syscall hext fun s hrun hrip hrb sRaw => ?_
  rw [hsvc s hrun hrip hrb sRaw]
  unfold X86.liftHandler
  have hargs : X86.x86Args (X86.syscallPreState 2 s) =
      { a0 := rb.readReg64 .rdi, a1 := rb.readReg64 .rsi, a2 := rb.readReg64 .rdx,
        a3 := rb.readReg64 .r10, a4 := rb.readReg64 .r8,  a5 := rb.readReg64 .r9,
        sp := rb.readReg64 .rsp } := by
    unfold X86.x86Args X86.syscallPreState
    simp only [CpuState.readReg64, CpuState.writeReg64, RegFile.get, RegFile.set]
    cases hrb; rfl
  have hmem : (X86.syscallPreState 2 s).mem = s.mem := rfl
  have hos : (X86.syscallPreState 2 s).os = s.os := rfl
  rw [hargs, hmem, hos, hret s hrun hrip hrb]

/-! ## Shape 9: Hardware-Nondeterministic Feature Queries (`CPUID`, `XGETBV`) -/

private theorem bit32_and_true (b : Bool) (n : Nat) :
    (CpuProfile.bit32 b n &&& CpuProfile.bit32 true n) = CpuProfile.bit32 b n := by
  cases b <;> simp [CpuProfile.bit32]

private theorem bit32_and_or_subset {a b c d : BitVec 32}
    (h1 : (a &&& c) = a) (h2 : (b &&& d) = b) :
    ((a ||| b) &&& (c ||| d)) = (a ||| b) := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  have h1i := congrArg (fun v : BitVec 32 => v[i]) h1
  have h2i := congrArg (fun v : BitVec 32 => v[i]) h2
  simp only [BitVec.getElem_and] at h1i h2i
  simp only [BitVec.getElem_and, BitVec.getElem_or]
  cases ha : a[i] <;> cases hb : b[i] <;> cases hc : c[i] <;> cases hd : d[i] <;> simp_all

/-- The reference `CpuProfile.cpuidLeaf` output always satisfies `CpuProfile.cpuidAgrees`, providing
    a concrete progress witness for `NondetHwStep .cpuid`. -/
theorem cpuidAgrees_cpuidLeaf (c : CpuProfile) (leaf subleaf : BitVec 32) :
    let (eax, ebx, ecx, edx) := c.cpuidLeaf leaf subleaf
    c.cpuidAgrees leaf subleaf eax ebx ecx edx := by
  dsimp only [CpuProfile.cpuidAgrees, CpuProfile.cpuidLeaf]
  split
  · simp only
    cases c.vendor <;> simp
  · simp only
    refine ⟨?_, by decide⟩
    simp only [CpuProfile.cpuidLeaf1EcxMask]
    repeat (first | apply bit32_and_or_subset | exact bit32_and_true _ _)
  · simp only
    split
    · simp only
      refine ⟨?_, ?_, ?_⟩
      · simp only [CpuProfile.cpuidLeaf7EbxMask]
        repeat (first | apply bit32_and_or_subset | exact bit32_and_true _ _)
      · simp only [CpuProfile.cpuidLeaf7EcxMask]
        repeat (first | apply bit32_and_or_subset | exact bit32_and_true _ _)
      · simp only [CpuProfile.cpuidLeaf7EdxMask]
        exact bit32_and_true _ _
    · trivial
  · simp only; decide
  · simp only
    refine ⟨?_, ?_⟩
    · simp only [CpuProfile.cpuidExt1EcxMask]
      repeat (first | apply bit32_and_or_subset | exact bit32_and_true _ _)
    · simp only [CpuProfile.cpuidExt1EdxMask]
      repeat (first | apply bit32_and_or_subset | exact bit32_and_true _ _)
  · trivial

/-- The reference `CpuProfile.xcr0Value` always satisfies `CpuProfile.xcr0Agrees`, providing a
    concrete progress witness for `NondetHwStep .xgetbv`. -/
theorem xcr0Agrees_xcr0Value (c : CpuProfile) : c.xcr0Agrees c.xcr0Value := by
  unfold CpuProfile.xcr0Agrees CpuProfile.xcr0Value
  cases c.osAvx <;> cases c.osAvx512 <;> decide

/-- Single-step rule for `CPUID` (`0F A2`) reading `cpuOwn c`: returns an existentially quantified
    `(eax, ebx, ecx, edx)` satisfying `c.cpuidAgrees (rb.readReg32 .rax) (rb.readReg32 .rcx)` and
    writes those 32-bit zero-extended results into `rax, rbx, rcx, rdx`. -/
theorem step_cpuid {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {rb : X86Regs} {c : CpuProfile}
    (hext : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.cpuid, bs.length)) :
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb ∗ cpuOwn c)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        (∃ₛ eax : BitVec 32, ∃ₛ ebx : BitVec 32, ∃ₛ ecx : BitVec 32, ∃ₛ edx : BitVec 32,
          ⌜c.cpuidAgrees (rb.readReg32 .rax) (rb.readReg32 .rcx) eax ebx ecx edx⌝ ∗
          regsOwn ((((rb.writeReg32 .rax eax).writeReg32 .rbx ebx).writeReg32 .rcx ecx).writeReg32 .rdx edx)) ∗
        cpuOwn c) := by
  let Ppost : X86Regs → Prop := fun rb' =>
    ∃ eax ebx ecx edx : BitVec 32,
      c.cpuidAgrees (rb.readReg32 .rax) (rb.readReg32 .rcx) eax ebx ecx edx ∧
      rb' = (((rb.writeReg32 .rax eax).writeReg32 .rbx ebx).writeReg32 .rcx ecx).writeReg32 .rdx edx
  have hraw : Reaches cfg pc (codeAt pc bs ∗ regsOwn rb ∗ cpuOwn c)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        (∃ₛ rbFinal : X86Regs, ⌜Ppost rbFinal⌝ ∗ regsOwn rbFinal) ∗ cpuOwn c) := by
    refine Reaches.step_nondet_hw hext hpos hle15 hdec rfl fun s _ hrip hrb hcpu => ?_
    have hrax : s.readReg32 .rax = rb.readReg32 .rax := by subst hrb; rfl
    have hrcx : s.readReg32 .rcx = rb.readReg32 .rcx := by subst hrb; rfl
    constructor
    · have hleaf := cpuidAgrees_cpuidLeaf c (rb.readReg32 .rax) (rb.readReg32 .rcx)
      rcases hval : c.cpuidLeaf (rb.readReg32 .rax) (rb.readReg32 .rcx) with ⟨eax, ebx, ecx, edx⟩
      rw [hval] at hleaf
      refine ⟨((((s.writeReg32 .rax eax).writeReg32 .rbx ebx).writeReg32 .rcx ecx).writeReg32 .rdx edx).setRip
        (s.rip + BitVec.ofNat 64 bs.length), ?_⟩
      exact ⟨eax, ebx, ecx, edx, by rw [hcpu, hrax, hrcx]; exact hleaf, rfl⟩
    · intro s' hhw
      rcases hhw with ⟨eax, ebx, ecx, edx, hag, rfl⟩
      refine ⟨by simp [CpuState.setRip, hrip], eax, ebx, ecx, edx, ?_, ?_⟩
      · rw [hcpu, hrax, hrcx] at hag; exact hag
      · subst hrb; rfl
  refine Reaches.mono_post (fun pc' => ?_) hraw
  refine sepConj_mono_right _ (sepConj_mono_left _ ?_)
  refine sepExists_elim fun rbFinal => pure_sepConj_elim_left fun ⟨eax, ebx, ecx, edx, hag, hEq⟩ => ?_
  subst hEq
  refine Entails.trans (pure_sepConj_intro_left hag Entails.rfl) ?_
  exact Entails.trans (sepExists_intro (Φ := fun edx' => ⌜c.cpuidAgrees (rb.readReg32 .rax) (rb.readReg32 .rcx) eax ebx ecx edx'⌝ ∗ regsOwn ((((rb.writeReg32 .rax eax).writeReg32 .rbx ebx).writeReg32 .rcx ecx).writeReg32 .rdx edx')) edx)
    (Entails.trans (sepExists_intro (Φ := fun ecx' => ∃ₛ edx' : BitVec 32, ⌜c.cpuidAgrees (rb.readReg32 .rax) (rb.readReg32 .rcx) eax ebx ecx' edx'⌝ ∗ regsOwn ((((rb.writeReg32 .rax eax).writeReg32 .rbx ebx).writeReg32 .rcx ecx').writeReg32 .rdx edx')) ecx)
      (Entails.trans (sepExists_intro (Φ := fun ebx' => ∃ₛ ecx' : BitVec 32, ∃ₛ edx' : BitVec 32, ⌜c.cpuidAgrees (rb.readReg32 .rax) (rb.readReg32 .rcx) eax ebx' ecx' edx'⌝ ∗ regsOwn ((((rb.writeReg32 .rax eax).writeReg32 .rbx ebx').writeReg32 .rcx ecx').writeReg32 .rdx edx')) ebx)
        (sepExists_intro (Φ := fun eax' => ∃ₛ ebx' : BitVec 32, ∃ₛ ecx' : BitVec 32, ∃ₛ edx' : BitVec 32, ⌜c.cpuidAgrees (rb.readReg32 .rax) (rb.readReg32 .rcx) eax' ebx' ecx' edx'⌝ ∗ regsOwn ((((rb.writeReg32 .rax eax').writeReg32 .rbx ebx').writeReg32 .rcx ecx').writeReg32 .rdx edx')) eax)))

/-- Single-step rule for `XGETBV` (`0F 01 D0`) reading `cpuOwn c`: requires `c.Valid`,
    `c.osxsave = true` (which implies `c.xsave = true` via `c.Valid`), and `ecx = 0`, and returns an
    existentially quantified `xcr0 : BitVec 64` satisfying `c.xcr0Agrees xcr0` in `edx:eax`. -/
theorem step_xgetbv {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {rb : X86Regs} {c : CpuProfile}
    (hext : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.xgetbv, bs.length))
    (hvalid : c.Valid)
    (hosxsave : c.osxsave = true)
    (hrcx : rb.readReg32 .rcx = 0#32) :
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb ∗ cpuOwn c)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        (∃ₛ xcr0 : BitVec 64, ⌜c.xcr0Agrees xcr0⌝ ∗
          regsOwn ((rb.writeReg32 .rax (xcr0.extractLsb' 0 32)).writeReg32 .rdx
            (xcr0.extractLsb' 32 32))) ∗
        cpuOwn c) := by
  have hxsave : c.xsave = true := hvalid.1 hosxsave
  let Ppost : X86Regs → Prop := fun rb' =>
    ∃ xcr0 : BitVec 64, c.xcr0Agrees xcr0 ∧
      rb' = (rb.writeReg32 .rax (xcr0.extractLsb' 0 32)).writeReg32 .rdx (xcr0.extractLsb' 32 32)
  have hraw : Reaches cfg pc (codeAt pc bs ∗ regsOwn rb ∗ cpuOwn c)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        (∃ₛ rbFinal : X86Regs, ⌜Ppost rbFinal⌝ ∗ regsOwn rbFinal) ∗ cpuOwn c) := by
    refine Reaches.step_nondet_hw hext hpos hle15 hdec rfl fun s _ hrip hrb hcpu => ?_
    have hrcxS : s.readReg32 .rcx = 0#32 := by subst hrb; exact hrcx
    constructor
    · refine ⟨((s.writeReg32 .rax (c.xcr0Value.extractLsb' 0 32)).writeReg32 .rdx
        (c.xcr0Value.extractLsb' 32 32)).setRip (s.rip + BitVec.ofNat 64 bs.length), ?_⟩
      exact ⟨by rw [hcpu]; exact hxsave, by rw [hcpu]; exact hosxsave, hrcxS,
        c.xcr0Value, by rw [hcpu]; exact xcr0Agrees_xcr0Value c, rfl⟩
    · intro s' hhw
      rcases hhw with ⟨_, _, _, xcr0, hag, rfl⟩
      refine ⟨by simp [CpuState.setRip, hrip], xcr0, ?_, ?_⟩
      · rw [hcpu] at hag; exact hag
      · subst hrb; rfl
  refine Reaches.mono_post (fun pc' => ?_) hraw
  refine sepConj_mono_right _ (sepConj_mono_left _ ?_)
  refine sepExists_elim fun rbFinal => pure_sepConj_elim_left fun ⟨xcr0, hag, hEq⟩ => ?_
  subst hEq
  exact Entails.trans (pure_sepConj_intro_left hag Entails.rfl)
    (sepExists_intro (Φ := fun xcr0' : BitVec 64 => ⌜c.xcr0Agrees xcr0'⌝ ∗
      regsOwn ((rb.writeReg32 .rax (xcr0'.extractLsb' 0 32)).writeReg32 .rdx
        (xcr0'.extractLsb' 32 32))) xcr0)

end X86
