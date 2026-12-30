/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Ryu.Generated.RyuCliMainX86Atoms
public import ProofLib.X86.ABI.Contract
public import ProofLib.X86.Object.ObjUnit
public import ProofLib.X86.Lowering.Placement
public import ProofLib.X86.Lowering.RulesSimd
public import ProofLib.X86.SymExec.StepShapes

/-!
# Stepping Combinators for `CaseStudies.Ryu.Proofs.X86.Main`

Provides single-instruction stepping lemmas, persistent-code `Reaches` combinators,
`plt32` call dispatch, and 88-byte stack-frame carve/reclaim helpers used by
`CaseStudies.Ryu.Proofs.X86.Main`.
-/

set_option autoImplicit false

namespace CaseStudies.Ryu.X86

open AtomSep (Dfrac)
open _root_.X86 (X86Regs X86_USER_VA_LIMIT Reg64 XmmReg OpSize AluOp CondCode RFlagsMask
  MemAddr RmOperand Operand XmmRm baseDispAddr)
open _root_.X86.ObjLink (LinkPlacement CodeAtomLoaded RelocSite codeAtomRealizesSlice codeAtomRealizesSlice_bounds)
open ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open scoped X86.SepNotation

private theorem regs_ofState_eq {s : X86.State} {rb : X86Regs} (h : X86Regs.ofState s = rb) :
    s.regs = rb.regs ∧ s.xmms = rb.xmms ∧ s.rflags = rb.rflags ∧ s.mxcsr = rb.mxcsr ∧ s.vecHi = rb.vecHi := by
  subst h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem regFile_ext_of_agree {ug : BitVec 16} {uf : RFlagsMask} {rb rbF : X86Regs}
    (hug : ug = 0#16) (h : X86Regs.agreeExcept ug uf rb rbF) : rbF.regs = rb.regs := by
  subst hug
  have hget : ∀ r : Reg64, rbF.regs.get r = rb.regs.get r := fun r =>
    (h.1 r (BitVec.getLsbD_zero)).symm
  cases r1 : rbF.regs; cases r2 : rb.regs
  have h0 := hget .rax; have h1 := hget .rcx; have h2 := hget .rdx; have h3 := hget .rbx
  have h4 := hget .rsp; have h5 := hget .rbp; have h6 := hget .rsi; have h7 := hget .rdi
  have h8 := hget .r8; have h9 := hget .r9; have h10 := hget .r10; have h11 := hget .r11
  have h12 := hget .r12; have h13 := hget .r13; have h14 := hget .r14; have h15 := hget .r15
  simp only [r1, r2, X86.RegFile.get] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  subst h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15; rfl

private theorem agreeExcept_zero_eq {rb rbF : X86Regs}
    (h : X86Regs.agreeExcept 0#16 RFlagsMask.none rb rbF) : rbF = rb := by
  apply X86Regs.ext
  · exact regFile_ext_of_agree rfl h
  · exact h.2.1
  · cases hf1 : rbF.rflags; cases hf2 : rb.rflags
    have hfl := h.2.2.1
    simp only [hf1, hf2, RFlagsMask.none] at hfl
    rcases hfl with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact congrArg (fun x => x) (by
      have c1 := h1 rfl; have c2 := h2 rfl; have c3 := h3 rfl; have c4 := h4 rfl
      have c5 := h5 rfl; have c6 := h6 rfl
      simp only at c1 c2 c3 c4 c5 c6 h7
      subst c1 c2 c3 c4 c5 c6 h7; rfl)
  · exact h.2.2.2.1
  · exact h.2.2.2.2

private theorem computeAdd_q64_val (a b : BitVec 64) (df : Bool) :
    (X86.computeAdd .Q64 a b false df).1 = a + b := by
  simp only [X86.computeAdd, X86.opSizeMask, X86.OpSize.bits]
  rw [show (18446744073709551615#64 : BitVec 64) = BitVec.allOnes 64 from rfl]
  simp only [BitVec.and_allOnes, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  apply BitVec.eq_of_toNat_eq; simp

private theorem computeSub_q64_val (a b : BitVec 64) (df : Bool) :
    (X86.computeSub .Q64 a b false df).1 = a - b := by
  simp only [X86.computeSub, X86.opSizeMask, X86.OpSize.bits]
  rw [show (18446744073709551615#64 : BitVec 64) = BitVec.allOnes 64 from rfl]
  simp only [BitVec.and_allOnes, Bool.false_eq_true, ↓reduceIte, BitVec.sub_zero]

private theorem decode_call_rel5 (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0xe8#8, b0, b1, b2, b3] =
      some (.callRel ((b3 ++ b2 ++ b1 ++ b0).signExtend 64), 5) := rfl

private theorem bv32_append_eq_word32 (b0 b1 b2 b3 : BitVec 8) :
    b3 ++ b2 ++ b1 ++ b0 = X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0 := by
  simp [X86.Obj.word32OfBytesLE]

public section

theorem step_nop {cfg : X86.RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.nop, bs.length)) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗ X86.regsOwn rb) := by
  refine X86.Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  rcases regs_ofState_eq hrb with ⟨hr, hx, hf, hm, hvh⟩
  simp [X86.execInstPure, X86.execInstWithSvc, X86.EvalResult.pure, X86.CpuState.setRip,
    X86Regs.ofState, hrun, hrip, hr, hx, hf, hm, hvh]

theorem step_mov_rr64 {cfg : X86.RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst src : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .Q64 (.reg dst) (.reg src), bs.length)) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeReg64 dst (rb.readReg64 src))) := by
  refine X86.Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  rcases regs_ofState_eq hrb with ⟨hr, hx, hf, hm, hvh⟩
  simp [X86.execInstPure, X86.execInstWithSvc, X86.readOperand, X86.writeRmOperand,
    X86.CpuState.readRegSize, X86.CpuState.writeRegSize, X86.EvalResult.pure, X86.CpuState.setRip,
    X86Regs.ofState, X86Regs.writeReg64, X86Regs.readReg64, X86.CpuState.writeReg64, X86.CpuState.readReg64,
    hr, hx, hf, hm, hvh, hrun, hrip]

theorem step_mov_rr32 {cfg : X86.RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst src : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .D32 (.reg dst) (.reg src), bs.length)) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeReg64 dst (((rb.readReg64 src).truncate 32).zeroExtend 64))) := by
  refine X86.Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  rcases regs_ofState_eq hrb with ⟨hr, hx, hf, hm, hvh⟩
  simp [X86.execInstPure, X86.execInstWithSvc, X86.readOperand, X86.writeRmOperand,
    X86.CpuState.readRegSize, X86.CpuState.writeRegSize, X86.EvalResult.pure, X86.CpuState.setRip,
    X86Regs.ofState, X86Regs.writeReg64, X86Regs.readReg64, X86.CpuState.writeReg32, X86.CpuState.readReg32,
    hr, hx, hf, hm, hvh, hrun, hrip]

theorem step_mov_imm32 {cfg : X86.RunCfg} {pc imm : BitVec 64} {bs : List (BitVec 8)}
    {dst : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .D32 (.reg dst) (.imm imm), bs.length)) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeReg64 dst ((imm.truncate 32).zeroExtend 64))) := by
  refine X86.Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  rcases regs_ofState_eq hrb with ⟨hr, hx, hf, hm, hvh⟩
  have hmask : (imm &&& X86.opSizeMask .D32).truncate 32 = imm.truncate 32 := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_and, hk, decide_true, Bool.true_and,
      X86.opSizeMask]
    have : ∀ j < 32, (0xffffffff#64 : BitVec 64).getLsbD j = true := by decide
    simp [this k hk]
  simp [X86.execInstPure, X86.execInstWithSvc, X86.readOperand, X86.writeRmOperand,
    X86.CpuState.writeRegSize, X86.EvalResult.pure, X86.CpuState.setRip,
    X86Regs.ofState, X86Regs.writeReg64, X86.CpuState.writeReg32, hmask, hr, hx, hf, hm, hvh, hrun, hrip]

theorem step_lea {cfg : X86.RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst : Reg64} {addr : MemAddr} {rb : X86Regs} {val : BitVec 64}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.lea .Q64 dst addr, bs.length))
    (hval : ∀ s : X86.State, X86Regs.ofState s = rb → X86.evalEffectiveOffset s addr bs.length = val) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeReg64 dst val)) := by
  refine X86.Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  have hv := hval s hrb
  rcases regs_ofState_eq hrb with ⟨hr, hx, hf, hm, hvh⟩
  simp [X86.execInstPure, X86.execInstWithSvc, X86.CpuState.writeRegSize,
    X86.EvalResult.pure, X86.CpuState.setRip, hv,
    X86Regs.ofState, X86Regs.writeReg64, X86.CpuState.writeReg64, hr, hx, hf, hm, hvh, hrun, hrip]

theorem step_xor_self32 {cfg : X86.RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .xor .D32 (.reg dst) (.reg dst), bs.length)) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜rb'.regs = (rb.writeReg64 dst 0#64).regs ∧ rb'.xmms = rb.xmms ∧ rb'.rflags.df = rb.rflags.df⌝ ∗
          X86.regsOwn rb') := by
  let fl := (X86.computeLogicFlags .D32 0#64 rb.rflags.df).1
  let rb' : X86Regs := { rb with regs := rb.regs.set dst 0#64, rflags := fl }
  refine X86.Reaches.mono_post (fun pc' => ?_)
    (X86.Reaches.step_pure (nextPc := pc + BitVec.ofNat 64 bs.length) (rb' := rb')
      (ug := 0#16) (uf := { af := true }) hext hpos hle15 hdec fun s hrun hrip hrb => ?_)
  · refine X86.sepConj_mono_right _ (X86.sepExists_elim fun rbFinal =>
      X86.pure_sepConj_elim_left fun hag =>
        X86.Entails.trans (X86.pure_sepConj_intro_left ?_ X86.Entails.rfl)
          (X86.sepExists_intro (fun rb' : X86Regs =>
            ⌜rb'.regs = (rb.writeReg64 dst 0#64).regs ∧ rb'.xmms = rb.xmms ∧ rb'.rflags.df = rb.rflags.df⌝ ∗
            X86.regsOwn rb') rbFinal))
    have hregs := regFile_ext_of_agree rfl hag
    have hxmms : rbFinal.xmms = rb.xmms := hag.2.1
    have hdf := hag.2.2.1.2.2.2.2.2.2
    exact ⟨hregs, hxmms, by simpa [rb', fl, X86.computeLogicFlags] using hdf.symm⟩
  · rcases regs_ofState_eq hrb with ⟨hr, hx, hf, hm, hvh⟩
    have hxor : ((rb.regs.get dst).truncate 32).zeroExtend 64 ^^^ ((rb.regs.get dst).truncate 32).zeroExtend 64 = 0#64 :=
      BitVec.xor_self
    simp [X86.execInstPure, X86.execInstWithSvc, X86.evalAlu, X86.readRmOperand, X86.readOperand,
      X86.writeRmOperand, X86.CpuState.readRegSize, X86.CpuState.writeRegSize, X86.CpuState.readReg32,
      X86.CpuState.writeReg32, X86.CpuState.setRFlags, X86.CpuState.setRip, X86.computeLogicFlags,
      hr, hx, hf, hm, hvh, hxor, hrun, hrip, rb', fl, X86Regs.ofState]

theorem step_alu_imm64 {cfg : X86.RunCfg} {pc imm : BitVec 64} {bs : List (BitVec 8)}
    {op : AluOp} {dst : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu op .Q64 (.reg dst) (.imm imm), bs.length))
    (hop : op = .add ∨ op = .sub) :
    let v := rb.readReg64 dst
    let res := if op = .add then v + imm else v - imm
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜rb'.regs = (rb.writeReg64 dst res).regs ∧ rb'.xmms = rb.xmms ∧ rb'.rflags.df = rb.rflags.df⌝ ∗
          X86.regsOwn rb') := by
  intro v res
  rcases hop with rfl | rfl
  · let pf := X86.computeAdd .Q64 v imm false rb.rflags.df
    let rb' : X86Regs := { rb with regs := rb.regs.set dst pf.1, rflags := pf.2 }
    have hpf1 : pf.1 = v + imm := computeAdd_q64_val v imm rb.rflags.df
    have hpfDf : pf.2.df = rb.rflags.df := rfl
    refine X86.Reaches.mono_post (fun pc' => ?_)
      (X86.Reaches.step_pure_det (nextPc := pc + BitVec.ofNat 64 bs.length) (rb' := rb')
        hext hpos hle15 hdec fun s hrun hrip hrb => ?_)
    · refine X86.sepConj_mono_right _ (X86.Entails.trans
        (X86.pure_sepConj_intro_left ⟨by simp [rb', hpf1, X86Regs.writeReg64, res], rfl, hpfDf⟩ X86.Entails.rfl)
        (X86.sepExists_intro (fun rb0 : X86Regs =>
          ⌜rb0.regs = (rb.writeReg64 dst res).regs ∧ rb0.xmms = rb.xmms ∧ rb0.rflags.df = rb.rflags.df⌝ ∗
          X86.regsOwn rb0) rb'))
    · rcases regs_ofState_eq hrb with ⟨hr, hx, hf, hm, hvh⟩
      simp [X86.execInstPure, X86.execInstWithSvc, X86.evalAlu, X86.readRmOperand, X86.readOperand,
        X86.writeRmOperand, X86.CpuState.readRegSize, X86.CpuState.writeRegSize, X86.CpuState.readReg64,
        X86.CpuState.writeReg64, X86.CpuState.setRFlags, X86.CpuState.setRip, X86.opSizeMask,
        hr, hx, hf, hm, hvh, hrun, hrip, rb', pf, v, X86Regs.ofState, X86Regs.readReg64]
      rw [show (18446744073709551615#64 : BitVec 64) = BitVec.allOnes 64 from rfl, BitVec.and_allOnes]
      exact ⟨rfl, rfl⟩
  · let pf := X86.computeSub .Q64 v imm false rb.rflags.df
    let rb' : X86Regs := { rb with regs := rb.regs.set dst pf.1, rflags := pf.2 }
    have hpf1 : pf.1 = v - imm := computeSub_q64_val v imm rb.rflags.df
    have hpfDf : pf.2.df = rb.rflags.df := rfl
    refine X86.Reaches.mono_post (fun pc' => ?_)
      (X86.Reaches.step_pure_det (nextPc := pc + BitVec.ofNat 64 bs.length) (rb' := rb')
        hext hpos hle15 hdec fun s hrun hrip hrb => ?_)
    · refine X86.sepConj_mono_right _ (X86.Entails.trans
        (X86.pure_sepConj_intro_left ⟨by simp [rb', hpf1, X86Regs.writeReg64, res], rfl, hpfDf⟩ X86.Entails.rfl)
        (X86.sepExists_intro (fun rb0 : X86Regs =>
          ⌜rb0.regs = (rb.writeReg64 dst res).regs ∧ rb0.xmms = rb.xmms ∧ rb0.rflags.df = rb.rflags.df⌝ ∗
          X86.regsOwn rb0) rb'))
    · rcases regs_ofState_eq hrb with ⟨hr, hx, hf, hm, hvh⟩
      simp [X86.execInstPure, X86.execInstWithSvc, X86.evalAlu, X86.readRmOperand, X86.readOperand,
        X86.writeRmOperand, X86.CpuState.readRegSize, X86.CpuState.writeRegSize, X86.CpuState.readReg64,
        X86.CpuState.writeReg64, X86.CpuState.setRFlags, X86.CpuState.setRip, X86.opSizeMask,
        hr, hx, hf, hm, hvh, hrun, hrip, rb', pf, v, X86Regs.ofState, X86Regs.readReg64]
      rw [show (18446744073709551615#64 : BitVec 64) = BitVec.allOnes 64 from rfl, BitVec.and_allOnes]
      exact ⟨rfl, rfl⟩

theorem step_add_rr64 {cfg : X86.RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst src : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .add .Q64 (.reg dst) (.reg src), bs.length)) :
    let pf := X86.computeAdd .Q64 (rb.readReg64 dst) (rb.readReg64 src) false rb.rflags.df
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn { rb with regs := rb.regs.set dst (rb.readReg64 dst + rb.readReg64 src), rflags := pf.2 }) := by
  intro pf
  refine X86.Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  rcases regs_ofState_eq hrb with ⟨hr, hx, hf, hm, hvh⟩
  simp [X86.execInstPure, X86.execInstWithSvc, X86.evalAlu, X86.readRmOperand, X86.readOperand,
    X86.writeRmOperand, X86.CpuState.readRegSize, X86.CpuState.writeRegSize, X86.CpuState.readReg64,
    X86.CpuState.writeReg64, X86.CpuState.setRFlags, X86.CpuState.setRip,
    hr, hx, hf, hm, hvh, hrun, hrip, X86Regs.ofState, X86Regs.readReg64]
  exact ⟨by rw [computeAdd_q64_val], rfl⟩

theorem step_sub_rr64 {cfg : X86.RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst src : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .sub .Q64 (.reg dst) (.reg src), bs.length)) :
    let pf := X86.computeSub .Q64 (rb.readReg64 dst) (rb.readReg64 src) false rb.rflags.df
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn { rb with regs := rb.regs.set dst (rb.readReg64 dst - rb.readReg64 src), rflags := pf.2 }) := by
  intro pf
  refine X86.Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  rcases regs_ofState_eq hrb with ⟨hr, hx, hf, hm, hvh⟩
  simp [X86.execInstPure, X86.execInstWithSvc, X86.evalAlu, X86.readRmOperand, X86.readOperand,
    X86.writeRmOperand, X86.CpuState.readRegSize, X86.CpuState.writeRegSize, X86.CpuState.readReg64,
    X86.CpuState.writeReg64, X86.CpuState.setRFlags, X86.CpuState.setRip,
    hr, hx, hf, hm, hvh, hrun, hrip, X86Regs.ofState, X86Regs.readReg64]
  exact ⟨by rw [computeSub_q64_val], rfl⟩

theorem step_test_self64 {cfg : X86.RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {r : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.test .Q64 (.reg r) (.reg r), bs.length)) :
    let v := rb.readReg64 r
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜rb'.regs = rb.regs ∧ rb'.xmms = rb.xmms ∧ rb'.rflags.df = rb.rflags.df ∧
           rb'.rflags.zf = (v == 0#64) ∧ rb'.rflags.sf = v.msb ∧ rb'.rflags.of = false ∧
           rb'.rflags.cf = false⌝ ∗
          X86.regsOwn rb') := by
  intro v
  let fl := (X86.computeLogicFlags .Q64 v rb.rflags.df).1
  let rb' : X86Regs := { rb with rflags := fl }
  refine X86.Reaches.mono_post (fun pc' => ?_)
    (X86.Reaches.step_pure (nextPc := pc + BitVec.ofNat 64 bs.length) (rb' := rb')
      (ug := 0#16) (uf := { af := true }) hext hpos hle15 hdec fun s hrun hrip hrb => ?_)
  · refine X86.sepConj_mono_right _ (X86.sepExists_elim fun rbFinal =>
      X86.pure_sepConj_elim_left fun hag =>
        X86.Entails.trans (X86.pure_sepConj_intro_left ?_ X86.Entails.rfl)
          (X86.sepExists_intro (fun rb0 : X86Regs =>
            ⌜rb0.regs = rb.regs ∧ rb0.xmms = rb.xmms ∧ rb0.rflags.df = rb.rflags.df ∧
             rb0.rflags.zf = (v == 0#64) ∧ rb0.rflags.sf = v.msb ∧ rb0.rflags.of = false ∧
             rb0.rflags.cf = false⌝ ∗ X86.regsOwn rb0) rbFinal))
    have hregs : rbFinal.regs = rb'.regs := regFile_ext_of_agree rfl hag
    have hfl := hag.2.2.1
    have hcf := (hfl.1 rfl).symm
    have hzf := (hfl.2.2.2.1 rfl).symm
    have hsf := (hfl.2.2.2.2.1 rfl).symm
    have hof := (hfl.2.2.2.2.2.1 rfl).symm
    have hdf := hfl.2.2.2.2.2.2.symm
    exact ⟨hregs, hag.2.1, by simpa [rb', fl, X86.computeLogicFlags] using hdf,
      by simp only [rb', fl, X86.computeLogicFlags, X86.opSizeMask] at hzf
         rw [show (18446744073709551615#64 : BitVec 64) = BitVec.allOnes 64 from rfl, BitVec.and_allOnes] at hzf
         exact hzf,
      by simpa [rb', fl, X86.computeLogicFlags, X86.opSizeMask, X86.OpSize.bits,
        show (18446744073709551615#64 : BitVec 64) = BitVec.allOnes 64 from rfl, BitVec.and_allOnes,
        BitVec.msb_eq_getLsbD_last] using hsf,
      by simpa [rb', fl, X86.computeLogicFlags] using hof,
      by simpa [rb', fl, X86.computeLogicFlags] using hcf⟩
  · rcases regs_ofState_eq hrb with ⟨hr, hx, hf, hm, hvh⟩
    simp [X86.execInstPure, X86.execInstWithSvc, X86.evalTest, X86.readRmOperand, X86.readOperand,
      X86.CpuState.readRegSize, X86.CpuState.readReg64, X86.CpuState.setRFlags, X86.CpuState.setRip,
      X86.opSizeMask, hr, hx, hf, hm, hvh, hrun, hrip, BitVec.and_self, rb', fl, v,
      X86Regs.ofState, X86Regs.readReg64]
    rw [show (18446744073709551615#64 : BitVec 64) = BitVec.allOnes 64 from rfl, BitVec.and_allOnes]
    exact ⟨rfl, rfl⟩

theorem step_cmp_imm64 {cfg : X86.RunCfg} {pc imm : BitVec 64} {bs : List (BitVec 8)}
    {r : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .cmp .Q64 (.reg r) (.imm imm), bs.length)) :
    let pf := X86.computeSub .Q64 (rb.readReg64 r) imm false rb.rflags.df
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn { rb with rflags := pf.2 }) := by
  refine X86.Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  rcases regs_ofState_eq hrb with ⟨hr, hx, hf, hm, hvh⟩
  simp [X86.execInstPure, X86.execInstWithSvc, X86.evalAlu, X86.readRmOperand, X86.readOperand,
    X86.CpuState.readRegSize, X86.CpuState.readReg64, X86.CpuState.setRFlags, X86.CpuState.setRip,
    X86.opSizeMask, hr, hx, hf, hm, hvh, hrun, hrip, X86Regs.ofState, X86Regs.readReg64]
  rw [show (18446744073709551615#64 : BitVec 64) = BitVec.allOnes 64 from rfl, BitVec.and_allOnes]

theorem step_cmp_imm32 {cfg : X86.RunCfg} {pc imm : BitVec 64} {bs : List (BitVec 8)}
    {r : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .cmp .D32 (.reg r) (.imm imm), bs.length)) :
    let v := ((rb.readReg64 r).truncate 32).zeroExtend 64
    let rhs := imm &&& X86.opSizeMask .D32
    let pf := X86.computeSub .D32 v rhs false rb.rflags.df
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn { rb with rflags := pf.2 }) := by
  refine X86.Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  rcases regs_ofState_eq hrb with ⟨hr, hx, hf, hm, hvh⟩
  simp [X86.execInstPure, X86.execInstWithSvc, X86.evalAlu, X86.readRmOperand, X86.readOperand,
    X86.CpuState.readRegSize, X86.CpuState.readReg32, X86.CpuState.setRFlags, X86.CpuState.setRip,
    hr, hx, hf, hm, hvh, hrun, hrip, X86Regs.ofState, X86Regs.readReg64]

theorem step_jcc {cfg : X86.RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {cc : CondCode} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.jccRel cc disp, bs.length)) :
    let nextRip := pc + BitVec.ofNat 64 bs.length
    let target := if X86.evalCond cc rb.rflags then nextRip + disp else nextRip
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = target⌝ ∗ X86.regsOwn rb) := by
  refine X86.Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  rcases regs_ofState_eq hrb with ⟨hr, hx, hf, hm, hvh⟩
  simp [X86.execInstPure, X86.execInstWithSvc, X86.EvalResult.pure, X86.CpuState.setRip,
    hr, hx, hf, hm, hvh, hrun, hrip, X86Regs.ofState]

theorem step_jmp {cfg : X86.RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.jmpRel disp, bs.length)) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length + disp⌝ ∗ X86.regsOwn rb) := by
  refine X86.Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  rcases regs_ofState_eq hrb with ⟨hr, hx, hf, hm, hvh⟩
  simp [X86.execInstPure, X86.execInstWithSvc, X86.EvalResult.pure, X86.CpuState.setRip,
    hr, hx, hf, hm, hvh, hrun, hrip, X86Regs.ofState]

theorem step_store8_imm_uninit {cfg : X86.RunCfg} {pc disp imm : BitVec 64}
    {bs : List (BitVec 8)} {base : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .B8 (.mem (baseDispAddr base disp)) (.imm imm), bs.length)) :
    let addr := rb.readReg64 base + disp
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToUninit addr 1)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn rb ∗ X86.ptsTo addr .full [imm.truncate 8]) := by
  intro addr
  refine X86.Reaches.mono_post (fun pc' => ?_)
    (X86.Reaches.step_mem_write_uninit (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb) (bsNew := [imm.truncate 8])
      (ug := 0#16) (uf := RFlagsMask.none) hext hpos hle15 hdec fun s hrun hrip hrb hcw => ?_)
  · refine X86.sepConj_mono_right _ (X86.sepConj_mono_left _ (X86.sepExists_elim fun rbF =>
      X86.pure_sepConj_elim_left fun hag => by rw [agreeExcept_zero_eq hag]; exact X86.Entails.rfl))
  · rcases regs_ofState_eq hrb with ⟨hr, hx, hf, hm, hvh⟩
    have haddr : X86.evalAddr s (baseDispAddr base disp) bs.length = addr := by
      simp [X86.evalAddr, X86.evalEffectiveOffset, baseDispAddr, X86.CpuState.readReg64, hr, addr, X86Regs.readReg64]
    have hcw1 : s.mem.canWrite addr 1 = true := hcw
    have hmask : (imm &&& X86.opSizeMask .B8).truncate 8 = imm.truncate 8 := by
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      simp only [BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_and, hk, decide_true, Bool.true_and,
        X86.opSizeMask]
      have : ∀ j < 8, (0xff#64 : BitVec 64).getLsbD j = true := by decide
      simp [this k hk]
    have hw1 : s.mem.write8 addr (imm.truncate 8) = s.mem.writeBytes addr [imm.truncate 8] := by
      simp [AsmCore.Mem.writeBytes, AsmCore.Mem.write8]
    have hres : X86.execInstPure (.mov .B8 (.mem (baseDispAddr base disp)) (.imm imm)) bs.length s =
        X86.EvalResult.pure ((s.setMem (s.mem.writeBytes addr [imm.truncate 8])).setRip
          (pc + BitVec.ofNat 64 bs.length)) := by
      simp only [X86.execInstPure, X86.execInstWithSvc, X86.readOperand, X86.writeRmOperand,
        X86.writeOpSize, X86.OpSize.bytes, haddr, hcw1, hmask, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        hw1, hrip]
    dsimp only; rw [hres]
    have hlen1 : ([imm.truncate 8] : List (BitVec 8)).length ≤ 2 ^ 64 := by
      simp only [List.length_cons, List.length_nil]; decide
    refine ⟨hrun, rfl, ?_, fun a => X86.mem_writeBytes_perm _ _ _ a,
      fun a => X86.mem_writeBytes_anon _ _ _ a,
      X86.mem_writeBytes_in _ _ _ hlen1,
      fun a hout => X86.mem_writeBytes_cells_out _ _ _ hlen1 hout,
      rfl, rfl, rfl, rfl, rfl⟩
    rw [← hrb]; rfl

theorem step_movzx8_load {cfg : X86.RunCfg} {pc disp : BitVec 64}
    {bs : List (BitVec 8)} {dst base : Reg64} {rb : X86Regs} {q : Dfrac} {b : BitVec 8}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.movzx .D32 .B8 dst (.mem (baseDispAddr base disp)), bs.length)) :
    let addr := rb.readReg64 base + disp
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsTo addr q [b])
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeReg64 dst (b.zeroExtend 64)) ∗ X86.ptsTo addr q [b]) := by
  intro addr
  refine X86.Reaches.mono_post (fun pc' => ?_)
    (X86.Reaches.step_mem_read (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb.writeReg64 dst (b.zeroExtend 64)) (q := q) (memBs := [b])
      (ug := 0#16) (uf := RFlagsMask.none) hext hpos hle15 hdec fun s hrun hrip hrb hcr hread => ?_)
  · refine X86.sepConj_mono_right _ (X86.sepConj_mono_left _ (X86.sepExists_elim fun rbF =>
      X86.pure_sepConj_elim_left fun hag => by rw [agreeExcept_zero_eq hag]; exact X86.Entails.rfl))
  · rcases regs_ofState_eq hrb with ⟨hr, hx, hf, hm, hvh⟩
    have haddr : X86.evalAddr s (baseDispAddr base disp) bs.length = addr := by
      simp [X86.evalAddr, X86.evalEffectiveOffset, baseDispAddr, X86.CpuState.readReg64, hr, addr, X86Regs.readReg64]
    have hcr1 : s.mem.canRead addr 1 = true := hcr
    have hb0 : s.mem.read8 addr = b := by
      simpa using hread 0 (by simp)
    simp [X86.execInstPure, X86.execInstWithSvc, X86.readRmOperand, X86.readOpSize,
      X86.CpuState.writeRegSize, X86.CpuState.writeReg32, X86.OpSize.bytes, haddr, hcr1, hb0,
      X86.EvalResult.pure, X86.CpuState.setRip,
      X86Regs.ofState, X86Regs.writeReg64, hr, hx, hf, hm, hvh, hrun, hrip]

theorem pers_extract {C A : X86.SepProp} [X86.SepPersistent C] (h : C ⊢ A) : C ⊢ (A ∗ C) :=
  X86.Entails.trans (by rw [← X86.pers_dup C]; exact X86.Entails.rfl) (X86.sepConj_mono_left C h)

/-- Extract an unrelocated instruction slice from `X86.codeAt (pl.atomAddr mainAtom.id) linkedBytes ∗ ctx`. -/
theorem main_code_slice {pl : LinkPlacement} {linkedBytes : List (BitVec 8)}
    {ctx : X86.SepProp} (off len : Nat) (bs : List (BitVec 8))
    (hReal : codeAtomRealizesSlice mainAtom pl linkedBytes = true)
    (hNoRel : sliceHasNoReloc mainAtom.relocs off len = true)
    (hEq : (mainAtom.bytes.drop off).take len = bs)
    (hLen : off + len ≤ mainAtom.bytes.length) :
    (X86.codeAt (pl.atomAddr mainAtom.id) linkedBytes ∗ ctx) ⊢
      X86.codeAt (pl.atomAddr mainAtom.id + BitVec.ofNat 64 off) bs := by
  have hBnd := codeAtomRealizesSlice_bounds hReal
  have hSlEq := codeAtomRealizesSlice_slice_eq_of_bool hReal (off := off) (len := len) hNoRel
  have hSub : X86.codeAt (pl.atomAddr mainAtom.id) linkedBytes ⊢
      X86.codeAt (pl.atomAddr mainAtom.id + BitVec.ofNat 64 off) ((linkedBytes.drop off).take len) :=
    codeAt_subslice (by omega) (by omega)
  rw [hSlEq, hEq] at hSub
  exact X86.Entails.trans (X86.sepConj_elim_left _ _) hSub

theorem reaches_step_det {cfg : X86.RunCfg} {pc pc1 : BitVec 64} {bs : List (BitVec 8)}
    {rb rb' : X86Regs} {C F : X86.SepProp} [X86.SepPersistent C] {Q : BitVec 64 → X86.SepProp}
    (hCode : C ⊢ X86.codeAt pc bs)
    (hStep : X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc1⌝ ∗ X86.regsOwn rb'))
    (hCont : X86.Reaches cfg pc1 (X86.regsOwn rb' ∗ C ∗ F) Q) :
    X86.Reaches cfg pc (X86.regsOwn rb ∗ C ∗ F) Q := by
  refine X86.Reaches.mono_pre (P' := (X86.codeAt pc bs ∗ X86.regsOwn rb) ∗ (C ∗ F))
    (X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ (pers_extract hCode))) (by sep_perm)) ?_
  refine X86.Reaches.trans (X86.Reaches.frame _ hStep) fun pc' => ?_
  refine X86.Reaches.mono_pre (P' := ⌜pc' = pc1⌝ ∗ (X86.regsOwn rb' ∗ C ∗ F)) (by sep_perm) ?_
  exact X86.Reaches.pure_left fun h => h ▸ hCont

theorem reaches_step_ex {cfg : X86.RunCfg} {pc pc1 : BitVec 64} {bs : List (BitVec 8)}
    {rb : X86Regs} {Φ : X86Regs → Prop} {C F : X86.SepProp} [X86.SepPersistent C] {Q : BitVec 64 → X86.SepProp}
    (hCode : C ⊢ X86.codeAt pc bs)
    (hStep : X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc1⌝ ∗ ∃ₛ rb' : X86Regs, ⌜Φ rb'⌝ ∗ X86.regsOwn rb'))
    (hCont : ∀ rb', Φ rb' → X86.Reaches cfg pc1 (X86.regsOwn rb' ∗ C ∗ F) Q) :
    X86.Reaches cfg pc (X86.regsOwn rb ∗ C ∗ F) Q := by
  refine X86.Reaches.mono_pre (P' := (X86.codeAt pc bs ∗ X86.regsOwn rb) ∗ (C ∗ F))
    (X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ (pers_extract hCode))) (by sep_perm)) ?_
  refine X86.Reaches.trans (X86.Reaches.frame _ hStep) fun pc' => ?_
  refine X86.Reaches.mono_pre (P' := ⌜pc' = pc1⌝ ∗ ((∃ₛ rb' : X86Regs, ⌜Φ rb'⌝ ∗ X86.regsOwn rb') ∗ (C ∗ F))) (by sep_perm) ?_
  refine X86.Reaches.pure_left fun hpc => hpc ▸ ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.Reaches.exists_left fun rb' => ?_
  refine X86.Reaches.mono_pre (P' := ⌜Φ rb'⌝ ∗ (X86.regsOwn rb' ∗ C ∗ F)) (by sep_perm) ?_
  exact X86.Reaches.pure_left (hCont rb')

theorem reaches_step_mem {cfg : X86.RunCfg} {pc pc1 : BitVec 64} {bs : List (BitVec 8)}
    {rb rb' : X86Regs} {M M' C F : X86.SepProp} [X86.SepPersistent C] {Q : BitVec 64 → X86.SepProp}
    (hCode : C ⊢ X86.codeAt pc bs)
    (hStep : X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ M)
      (fun pc' => ⌜pc' = pc1⌝ ∗ X86.regsOwn rb' ∗ M'))
    (hCont : X86.Reaches cfg pc1 (X86.regsOwn rb' ∗ M' ∗ C ∗ F) Q) :
    X86.Reaches cfg pc (X86.regsOwn rb ∗ M ∗ C ∗ F) Q := by
  refine X86.Reaches.mono_pre (P' := (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ M) ∗ (C ∗ F))
    (X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ (pers_extract hCode)))) (by sep_perm)) ?_
  refine X86.Reaches.trans (X86.Reaches.frame _ hStep) fun pc' => ?_
  refine X86.Reaches.mono_pre (P' := ⌜pc' = pc1⌝ ∗ (X86.regsOwn rb' ∗ M' ∗ C ∗ F)) (by sep_perm) ?_
  exact X86.Reaches.pure_left fun h => h ▸ hCont

theorem reaches_call_plt32 {runCfg : X86.RunCfg} {pl : LinkPlacement}
    {linkedBytes : List (BitVec 8)} {callOff : Nat} {symName : String}
    {ctx : X86.SepProp} [X86.SepPersistent ctx] {fnSpec : FnSpec}
    {rb : X86Regs} {cap : Nat} {F : X86.SepProp} {Q : BitVec 64 → X86.SepProp}
    (hReal : codeAtomRealizesSlice mainAtom pl linkedBytes = true)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hOpE8 : mainAtom.bytes[callOff]? = some 0xe8#8)
    (hNoRelE8 : sliceHasNoReloc mainAtom.relocs callOff 1 = true)
    (hRelMem : ({ offset := callOff + 1, kind := .plt32, target := .sym symName false, addend := (-4) } : RelocSite) ∈ mainAtom.relocs)
    (hDef : pl.isUndefWeakTarget (.sym symName false) = false)
    (hLm : fnSpec.lm = .erased)
    (hNoRsp : X86Loc.gpr .rsp ∉ fnSpec.cc.argLocs)
    (hAlign : X86.rspAligned16 (rb.readReg64 .rsp))
    (hRspGe : 8 ≤ (rb.readReg64 .rsp).toNat)
    (hDf : rb.rflags.df = false)
    (hCap : fnSpec.stackNeed + 8 ≤ cap)
    (hCallee : FnSpecAt runCfg (pl.symAddr symName) ctx fnSpec)
    (hCont : ∀ rb' : X86Regs,
      rb'.readReg64 .rsp = rb.readReg64 .rsp →
      SysvPreserved fnSpec.cc (rb.writeReg64 .rsp (rb.readReg64 .rsp - 8#64)) rb' →
      X86.Reaches runCfg (pl.atomAddr mainAtom.id + BitVec.ofNat 64 (callOff + 5))
        (X86.regsOwn rb' ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
          fnSpec.spec.post (readCallConvArgs fnSpec.cc rb) (readCallConvRets fnSpec.cc rb') ∗
          (X86.codeAt (pl.atomAddr mainAtom.id) linkedBytes ∗ ctx) ∗ F) Q) :
    X86.Reaches runCfg (pl.atomAddr mainAtom.id + BitVec.ofNat 64 callOff)
      (X86.regsOwn rb ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
        tlsRes fnSpec.tls ∗ fnSpec.spec.pre (readCallConvArgs fnSpec.cc rb) ∗
        (X86.codeAt (pl.atomAddr mainAtom.id) linkedBytes ∗ ctx) ∗ F) Q := by
  let base := pl.atomAddr mainAtom.id
  let r : RelocSite := { offset := callOff + 1, kind := .plt32, target := .sym symName false, addend := (-4) }
  have hNotTls : notTlsPaired mainAtom.relocs r := by
    have hAll : ∀ r1 ∈ mainAtom.relocs, r1.kind ≠ .tlsgd ∧ r1.kind ≠ .tlsld := by decide
    intro r1 hr1; have := hAll r1 hr1
    exact ⟨fun h => absurd h this.1, fun h => absurd h this.2⟩
  have hPlt := codeAtomRealizesSlice_pc32_plt32 hReal hRelMem (Or.inr rfl) hNotTls
  have hTgt := codeAtomRealizesSlice_pc32_plt32_targetBase hReal hRelMem (Or.inr rfl) hNotTls hDef (callOff + 5)
  have hLen5 : callOff + 5 ≤ linkedBytes.length := by have := hPlt.1; omega
  have hTakeLen : ((linkedBytes.drop callOff).take 5).length = 5 := by
    simp only [List.length_take, List.length_drop]; omega
  have hB0 : linkedBytes[callOff]'(by omega) = 0xe8#8 := by
    have hEq := codeAtomRealizesSlice_slice_eq_of_bool hReal (off := callOff) (len := 1) hNoRelE8
    have h0 : ((linkedBytes.drop callOff).take 1)[0]? = ((mainAtom.bytes.drop callOff).take 1)[0]? :=
      congrArg (·[0]?) hEq
    simp only [List.getElem?_take_of_lt (by decide : 0 < 1), List.getElem?_drop, Nat.add_zero] at h0
    rw [hOpE8, List.getElem?_eq_getElem (by omega : callOff < linkedBytes.length)] at h0
    exact Option.some.inj h0
  let b1 := linkedBytes[callOff + 1]'(by omega)
  let b2 := linkedBytes[callOff + 2]'(by omega)
  let b3 := linkedBytes[callOff + 3]'(by omega)
  let b4 := linkedBytes[callOff + 4]'(by omega)
  have hBs : (linkedBytes.drop callOff).take 5 = [0xe8#8, b1, b2, b3, b4] := by
    apply List.ext_getElem (by simp [hTakeLen]) fun i hi1 _ => by
      simp only [List.getElem_take, List.getElem_drop]
      have : i < 5 := by simpa [hTakeLen] using hi1
      match i with
      | 0 => exact hB0
      | 1 => rfl
      | 2 => rfl
      | 3 => rfl
      | 4 => rfl
  have hWord : X86.Obj.word32OfBytesLE linkedBytes (callOff + 1) = X86.Obj.word32OfBytesLE [b1, b2, b3, b4] 0 := by
    simp [X86.Obj.word32OfBytesLE, List.getD,
      List.getElem?_eq_getElem (by omega : callOff + 1 < linkedBytes.length),
      List.getElem?_eq_getElem (by omega : callOff + 2 < linkedBytes.length),
      List.getElem?_eq_getElem (by omega : callOff + 3 < linkedBytes.length),
      List.getElem?_eq_getElem (by omega : callOff + 4 < linkedBytes.length), b1, b2, b3, b4]
  have hDec : X86.decode [0xe8#8, b1, b2, b3, b4] =
      some (.callRel ((X86.Obj.word32OfBytesLE linkedBytes (callOff + 1)).signExtend 64), 5) := by
    rw [hWord, ← bv32_append_eq_word32]; exact decode_call_rel5 b1 b2 b3 b4
  have hPc5 : base + BitVec.ofNat 64 callOff + BitVec.ofNat 64 5 = base + BitVec.ofNat 64 (callOff + 5) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hCallee' : FnSpecAt runCfg
      (base + BitVec.ofNat 64 callOff + BitVec.ofNat 64 [0xe8#8, b1, b2, b3, b4].length +
        (X86.Obj.word32OfBytesLE linkedBytes (callOff + 1)).signExtend 64) ctx fnSpec := by
    simp only [List.length_cons, List.length_nil]
    rw [hPc5]
    have hT : base + BitVec.ofNat 64 (callOff + 5) +
        (X86.Obj.word32OfBytesLE linkedBytes (callOff + 1)).signExtend 64 = pl.symAddr symName := by
      simpa [base, r, X86.ObjLink.LinkPlacement.targetBase, show (-4 : Int) + ((callOff + 5 : Int) - (callOff + 1 : Int)) = 0 by omega] using hTgt
    rw [hT]; exact hCallee
  have hStep := FnSpecAt.call_rel (runCfg := runCfg) (pc := base + BitVec.ofNat 64 callOff)
    (disp := (X86.Obj.word32OfBytesLE linkedBytes (callOff + 1)).signExtend 64)
    (bs := [0xe8#8, b1, b2, b3, b4]) (rb := rb) (cap := cap)
    (hNoExt _) (by simp only [List.length_cons, List.length_nil]; omega)
    (by simp only [List.length_cons, List.length_nil]; omega) hDec hNoRsp hAlign hRspGe hDf hCap hCallee'
  have hSlice : X86.codeAt base linkedBytes ⊢ X86.codeAt (base + BitVec.ofNat 64 callOff) [0xe8#8, b1, b2, b3, b4] := by
    rw [← hBs]; exact codeAt_subslice hLen5 (by have := codeAtomRealizesSlice_bounds hReal; omega)
  have hDitEq : ProofLib.X86.V4.x86V4Arch.ditInv fnSpec.lm = X86.emp := by
    rw [hLm]; rfl
  refine X86.Reaches.mono_pre
    (P' := (X86.codeAt (base + BitVec.ofNat 64 callOff) [0xe8#8, b1, b2, b3, b4] ∗ ctx ∗ tlsRes fnSpec.tls ∗
      ProofLib.X86.V4.x86V4Arch.ditInv fnSpec.lm ∗ X86.regsOwn rb ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
      fnSpec.spec.pre (readCallConvArgs fnSpec.cc rb)) ∗ ((X86.codeAt base linkedBytes ∗ ctx) ∗ F))
    (by
      have h1 : (X86.codeAt base linkedBytes ∗ ctx) ⊢
          (X86.codeAt (base + BitVec.ofNat 64 callOff) [0xe8#8, b1, b2, b3, b4] ∗ ctx) ∗
            (X86.codeAt base linkedBytes ∗ ctx) :=
        pers_extract (X86.sepConj_mono_left ctx hSlice)
      rw [hDitEq]
      refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ h1))))) ?_
      sep_perm) ?_
  refine X86.Reaches.trans (X86.Reaches.frame _ hStep) fun pc' => ?_
  dsimp only [List.length_cons, List.length_nil]
  rw [hPc5]
  refine X86.Reaches.mono_pre
    (P' := ⌜pc' = base + BitVec.ofNat 64 (callOff + 5)⌝ ∗
      ((∃ₛ rb' : X86Regs,
        ⌜rb'.readReg64 .rsp = rb.readReg64 .rsp ∧
          SysvPreserved fnSpec.cc (rb.writeReg64 .rsp (rb.readReg64 .rsp - 8#64)) rb'⌝ ∗
        X86.regsOwn rb' ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
        fnSpec.spec.post (readCallConvArgs fnSpec.cc rb) (readCallConvRets fnSpec.cc rb')) ∗
        ((X86.codeAt base linkedBytes ∗ ctx) ∗ F))) (by sep_perm) ?_
  refine X86.Reaches.pure_left fun hpc => hpc ▸ ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.Reaches.exists_left fun rb' => ?_
  refine X86.Reaches.mono_pre
    (P' := ⌜rb'.readReg64 .rsp = rb.readReg64 .rsp ∧
      SysvPreserved fnSpec.cc (rb.writeReg64 .rsp (rb.readReg64 .rsp - 8#64)) rb'⌝ ∗
      (X86.regsOwn rb' ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
        fnSpec.spec.post (readCallConvArgs fnSpec.cc rb) (readCallConvRets fnSpec.cc rb') ∗
        (X86.codeAt base linkedBytes ∗ ctx) ∗ F)) (by sep_perm) ?_
  exact X86.Reaches.pure_left fun ⟨hrsp, hpres⟩ => hCont rb' hrsp hpres

/-- Carve an 88-byte `main` stack frame `[rbp - 80, rbp + 8)` (`rbp = rsp0 - 8`) into its 11 disjoint slots. -/
theorem stack88_carve (rbp : BitVec 64) :
    X86.ptsToUninit (rbp - 80#64) 88 =
      (X86.ptsToUninit (rbp - 80#64) 24 ∗ X86.ptsToUninit (rbp - 56#64) 8 ∗
       X86.ptsToUninit (rbp - 48#64) 6 ∗ X86.ptsToUninit (rbp - 42#64) 1 ∗
       X86.ptsToUninit (rbp - 41#64) 1 ∗ X86.ptsToUninit (rbp - 40#64) 8 ∗
       X86.ptsToUninit (rbp - 32#64) 8 ∗ X86.ptsToUninit (rbp - 24#64) 8 ∗
       X86.ptsToUninit (rbp - 16#64) 8 ∗ X86.ptsToUninit (rbp - 8#64) 8 ∗
       X86.ptsToUninit rbp 8) := by
  have split1 : ∀ (a : BitVec 64) (n m : Nat), n + m ≤ 88 →
      X86.ptsToUninit a (n + m) = (X86.ptsToUninit a n ∗ X86.ptsToUninit (a + BitVec.ofNat 64 n) m) :=
    fun a n m h => X86.ptsToUninit_add (by omega)
  have h1 : X86.ptsToUninit (rbp - 80#64) 88 =
      (X86.ptsToUninit (rbp - 80#64) 24 ∗ X86.ptsToUninit (rbp - 56#64) 64) := by
    simpa [show (rbp - 80#64) + 24#64 = rbp - 56#64 by bv_omega] using split1 (rbp - 80#64) 24 64 (by omega)
  have h2 : X86.ptsToUninit (rbp - 56#64) 64 =
      (X86.ptsToUninit (rbp - 56#64) 8 ∗ X86.ptsToUninit (rbp - 48#64) 56) := by
    simpa [show (rbp - 56#64) + 8#64 = rbp - 48#64 by bv_omega] using split1 (rbp - 56#64) 8 56 (by omega)
  have h3 : X86.ptsToUninit (rbp - 48#64) 56 =
      (X86.ptsToUninit (rbp - 48#64) 6 ∗ X86.ptsToUninit (rbp - 42#64) 50) := by
    simpa [show (rbp - 48#64) + 6#64 = rbp - 42#64 by bv_omega] using split1 (rbp - 48#64) 6 50 (by omega)
  have h4 : X86.ptsToUninit (rbp - 42#64) 50 =
      (X86.ptsToUninit (rbp - 42#64) 1 ∗ X86.ptsToUninit (rbp - 41#64) 49) := by
    simpa [show (rbp - 42#64) + 1#64 = rbp - 41#64 by bv_omega] using split1 (rbp - 42#64) 1 49 (by omega)
  have h5 : X86.ptsToUninit (rbp - 41#64) 49 =
      (X86.ptsToUninit (rbp - 41#64) 1 ∗ X86.ptsToUninit (rbp - 40#64) 48) := by
    simpa [show (rbp - 41#64) + 1#64 = rbp - 40#64 by bv_omega] using split1 (rbp - 41#64) 1 48 (by omega)
  have h6 : X86.ptsToUninit (rbp - 40#64) 48 =
      (X86.ptsToUninit (rbp - 40#64) 8 ∗ X86.ptsToUninit (rbp - 32#64) 40) := by
    simpa [show (rbp - 40#64) + 8#64 = rbp - 32#64 by bv_omega] using split1 (rbp - 40#64) 8 40 (by omega)
  have h7 : X86.ptsToUninit (rbp - 32#64) 40 =
      (X86.ptsToUninit (rbp - 32#64) 8 ∗ X86.ptsToUninit (rbp - 24#64) 32) := by
    simpa [show (rbp - 32#64) + 8#64 = rbp - 24#64 by bv_omega] using split1 (rbp - 32#64) 8 32 (by omega)
  have h8 : X86.ptsToUninit (rbp - 24#64) 32 =
      (X86.ptsToUninit (rbp - 24#64) 8 ∗ X86.ptsToUninit (rbp - 16#64) 24) := by
    simpa [show (rbp - 24#64) + 8#64 = rbp - 16#64 by bv_omega] using split1 (rbp - 24#64) 8 24 (by omega)
  have h9 : X86.ptsToUninit (rbp - 16#64) 24 =
      (X86.ptsToUninit (rbp - 16#64) 8 ∗ X86.ptsToUninit (rbp - 8#64) 16) := by
    simpa [show (rbp - 16#64) + 8#64 = rbp - 8#64 by bv_omega] using split1 (rbp - 16#64) 8 16 (by omega)
  have h10 : X86.ptsToUninit (rbp - 8#64) 16 =
      (X86.ptsToUninit (rbp - 8#64) 8 ∗ X86.ptsToUninit rbp 8) := by
    simpa [show (rbp - 8#64) + 8#64 = rbp by bv_omega] using split1 (rbp - 8#64) 8 8 (by omega)
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]

theorem ptsToU64_to_uninit (addr v : BitVec 64) :
    X86.ptsToU64 addr .full v ⊢ |==> X86.ptsToUninit addr 8 := by
  simpa [X86.ptsToU64] using X86.ptsTo_to_uninit addr (AsmCore.leBytes64 v)

/-- Reclaim the 11 initialized/uninitialized slots of `main`'s 88-byte frame back into `ptsToUninit (rbp - 80) 88`. -/
theorem stack88_reclaim (rbp vB v12 v13 v14 v15 vP : BitVec 64) (bufBs : List (BitVec 8))
    (hBufLen : bufBs.length = 24) :
    (X86.ptsTo (rbp - 80#64) .full bufBs ∗ X86.ptsToUninit (rbp - 56#64) 8 ∗
     X86.ptsToUninit (rbp - 48#64) 6 ∗ X86.ptsToUninit (rbp - 42#64) 1 ∗
     X86.ptsTo (rbp - 41#64) .full [0x0a#8] ∗ X86.ptsToU64 (rbp - 40#64) .full vB ∗
     X86.ptsToU64 (rbp - 32#64) .full v12 ∗ X86.ptsToU64 (rbp - 24#64) .full v13 ∗
     X86.ptsToU64 (rbp - 16#64) .full v14 ∗ X86.ptsToU64 (rbp - 8#64) .full v15 ∗
     X86.ptsToU64 rbp .full vP) ⊢ |==> X86.ptsToUninit (rbp - 80#64) 88 := by
  have hb : X86.ptsTo (rbp - 80#64) .full bufBs ⊢ |==> X86.ptsToUninit (rbp - 80#64) 24 := by
    rw [← hBufLen]; exact X86.ptsTo_to_uninit _ _
  have hnl : X86.ptsTo (rbp - 41#64) .full [0x0a#8] ⊢ |==> X86.ptsToUninit (rbp - 41#64) 1 :=
    X86.ptsTo_to_uninit _ _
  have combine : ∀ {A B A' B' : X86.SepProp},
      (A ⊢ |==> A') → (B ⊢ |==> B') → (A ∗ B) ⊢ |==> (A' ∗ B') := fun hA hB =>
    X86.Entails.trans (X86.sepConj_mono hA hB) (X86.bupd_sepConj _ _)
  have hAll :
      (X86.ptsTo (rbp - 80#64) .full bufBs ∗ X86.ptsToUninit (rbp - 56#64) 8 ∗
       X86.ptsToUninit (rbp - 48#64) 6 ∗ X86.ptsToUninit (rbp - 42#64) 1 ∗
       X86.ptsTo (rbp - 41#64) .full [0x0a#8] ∗ X86.ptsToU64 (rbp - 40#64) .full vB ∗
       X86.ptsToU64 (rbp - 32#64) .full v12 ∗ X86.ptsToU64 (rbp - 24#64) .full v13 ∗
       X86.ptsToU64 (rbp - 16#64) .full v14 ∗ X86.ptsToU64 (rbp - 8#64) .full v15 ∗
       X86.ptsToU64 rbp .full vP) ⊢
      |==> (X86.ptsToUninit (rbp - 80#64) 24 ∗ X86.ptsToUninit (rbp - 56#64) 8 ∗
       X86.ptsToUninit (rbp - 48#64) 6 ∗ X86.ptsToUninit (rbp - 42#64) 1 ∗
       X86.ptsToUninit (rbp - 41#64) 1 ∗ X86.ptsToUninit (rbp - 40#64) 8 ∗
       X86.ptsToUninit (rbp - 32#64) 8 ∗ X86.ptsToUninit (rbp - 24#64) 8 ∗
       X86.ptsToUninit (rbp - 16#64) 8 ∗ X86.ptsToUninit (rbp - 8#64) 8 ∗
       X86.ptsToUninit rbp 8) :=
    combine hb (combine (X86.bupd_intro _) (combine (X86.bupd_intro _) (combine (X86.bupd_intro _)
      (combine hnl (combine (ptsToU64_to_uninit _ _) (combine (ptsToU64_to_uninit _ _)
      (combine (ptsToU64_to_uninit _ _) (combine (ptsToU64_to_uninit _ _)
      (combine (ptsToU64_to_uninit _ _) (ptsToU64_to_uninit _ _))))))))))
  rwa [← stack88_carve rbp] at hAll

end

end CaseStudies.Ryu.X86
