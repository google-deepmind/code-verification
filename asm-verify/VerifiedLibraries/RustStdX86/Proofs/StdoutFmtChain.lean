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
public import VerifiedLibraries.RustStdX86.Proofs.FmtWrite

import ProofLib.X86.Lowering.Cert
import VerifiedLibraries.RustStdX86.Proofs.OnceCallTail
import VerifiedLibraries.RustStdX86.Proofs.StepHelpers
import VerifiedLibraries.RustStdX86.Proofs.StepExtras
import VerifiedLibraries.RustStdX86.Proofs.StepExtrasW5

/-!
# Verified `Formatter::pad_integral` Chain (`VerifiedLibraries.RustStdX86.Proofs.StdoutFmtChain`)

Placement-generic tight-stack proofs for the `core::fmt::Formatter::pad_integral` chain:
1. `padIntegralWritePrefix_fast_fnSpecAt` (`Formatter::pad_integral::write_prefix`, 18 insns, 0 relocs, `stackNeed = 48`).
2. `padIntegral_default_fnSpecAt` (`Formatter::pad_integral`, 45 insns fast path `0x0..0xb6`, tail-jumping `[vtable + 0x18]`, `stackNeed = max 176 writeStrStackNeed`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStdX86

open AtomSep (Dfrac)
open X86 X86.ObjLink
open ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open VerifiedLibraries.RustStdX86.Helpers
open scoped X86.SepNotation

-- ═════════════════════════════════════════════════════════════════════════════
-- 1. Public Specifications
-- ═════════════════════════════════════════════════════════════════════════════

public section

/-- Alias for `core::fmt::Formatter::pad_integral::write_prefix` (`86` bytes, 0 relocs). -/
abbrev writePrefixAtom : CodeAtom :=
  rNvNvMsa_NtCs9L9tuJX2du2_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom

/-- Alias for `core::fmt::Formatter::pad_integral` (`1265` bytes). -/
abbrev padIntegralAtom : CodeAtom :=
  rNvMsa_NtCs9L9tuJX2du2_4core3fmtNtB5_9Formatter12pad_integralAtom

/-- Fast-path `FnSpec` for `core::fmt::Formatter::pad_integral::write_prefix`
    when `sign = None` (`edx = 0xffffffff`) and `prefix = ""` (`rcx = 0`). -/
@[expose] def padIntegralWritePrefixFastFnSpec (outputData outputVtable : BitVec 64)
    (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := 48
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 a0 :: .int .w64 a1 :: .int .w64 a2 :: .int .w64 a3 :: _ =>
          ⌜a0 = outputData ∧ a1 = outputVtable ∧ a2.truncate 32 = 0xffffffff#32 ∧ a3 = 0#64⌝
        | _ => ⌜False⌝
      post := fun _ rets => ⌜rets = [.int .w64 0#64]⌝ }

/-- Fast-path `FnSpec` for `core::fmt::Formatter::pad_integral` on a default `Formatter`
    (`flags = 0x60000020`, `width = 0`, `is_nonnegative = true`, `prefix = ""`). -/
@[expose] def padIntegralDefaultFnSpec
    (fmtPtr outputData outputVtable writeStrFn digitsPtr digitsLen : BitVec 64)
    (qVt : Dfrac) (P Q : X86.SepProp) (writeStrStackNeed : Nat)
    (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := Nat.max 176 writeStrStackNeed
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | [.int .w64 a0, .int .w64 a1, .int .w64 _, .int .w64 a3, .int .w64 a4, .int .w64 a5] =>
          ⌜a0 = fmtPtr ∧ a1.truncate 32 = 1#32 ∧ a3 = 0#64 ∧ a4 = digitsPtr ∧ a5 = digitsLen⌝ ∗
          defaultFormatterAt fmtPtr outputData outputVtable ∗
          X86.ptsToU64 (outputVtable + 0x18#64) qVt writeStrFn ∗ P
        | _ => ⌜False⌝
      post := fun _ rets =>
        match rets with
        | [.int .w64 r] =>
          ⌜r.truncate 8 = 0#8⌝ ∗
          defaultFormatterAt fmtPtr outputData outputVtable ∗
          X86.ptsToU64 (outputVtable + 0x18#64) qVt writeStrFn ∗ Q
        | _ => ⌜False⌝ }

end

-- ═════════════════════════════════════════════════════════════════════════════
-- 2. Private Step Helpers & Arithmetic Lemmas
-- ═════════════════════════════════════════════════════════════════════════════

private theorem elim_agreeExcept_zero_sfc {rb : X86Regs} {P : X86.SepProp} :
    ((∃ₛ rb' : X86Regs, ⌜X86Regs.agreeExcept 0#16 RFlagsMask.none rb rb'⌝ ∗ X86.regsOwn rb') ∗ P) ⊢
      (X86.regsOwn rb ∗ P) := by
  refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
  refine X86.sepExists_elim fun rb' => ?_
  refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) ?_
  refine X86.pure_sepConj_elim_left fun hAg => ?_
  rw [← X86Regs.agreeExcept_zero_iff.mp hAg]
  exact X86.Entails.rfl

private theorem computeSub_d32_neg1_zf (df : Bool) :
    (computeSub .D32 0xffffffff#64 0xffffffff#64 false df).2.zf = true := by
  cases df <;> decide

private theorem bv64_sub_sub (x a b : BitVec 64) : x - a - b = x - (a + b) := by bv_omega

private theorem bv64_sub_add (x a b : BitVec 64) : x - a + b = x - (a - b) := by bv_omega

private theorem bv64_sub_add_self (x a : BitVec 64) : x - a + a = x := by bv_omega

private theorem r64_write_eq (rb : X86Regs) (r1 r2 : Reg64) (v : BitVec 64) :
    (rb.writeReg64 r1 v).readReg64 r2 = if r1 = r2 then v else rb.readReg64 r2 := by
  by_cases h : r1 = r2
  · subst h; simp [readReg64_writeReg64_self]
  · simp [readReg64_writeReg64_of_ne _ h, h]

private theorem rflags_df_writeReg64 (rb : X86Regs) (r : Reg64) (v : BitVec 64) :
    (rb.writeReg64 r v).rflags.df = rb.rflags.df := rfl

private theorem rflags_df_setRFlags (rb : X86Regs) (rf : RFlags) :
    (rb.setRFlags rf).rflags.df = rf.df := rfl

private theorem computeSub_df (sz : OpSize) (a b : BitVec 64) (c df : Bool) :
    (computeSub sz a b c df).2.df = df := by
  simp [computeSub]

private theorem computeAdd_df (sz : OpSize) (a b : BitVec 64) (c df : Bool) :
    (computeAdd sz a b c df).2.df = df := by
  simp [computeAdd]

private theorem computeLogicFlags_df (sz : OpSize) (v : BitVec 64) (df : Bool) :
    (computeLogicFlags sz v df).1.df = df := by
  simp [computeLogicFlags]

private theorem computeSub_d32_0_0_true_val (df : Bool) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (computeSub .D32 0#64 0#64 true df).1) = 0xffffffff#64 := by
  cases df <;> decide

private theorem readReg64_writeReg8_al_ne (rb : X86Regs) {r : Reg64} (v : BitVec 8) (h : r ≠ .rax) :
    (rb.writeReg8 .al v).readReg64 r = rb.readReg64 r := by
  cases rb with | mk regs xmms rf mx =>
  cases regs; cases r <;> first | exact absurd rfl h | rfl

private theorem reaches_done {cfg : RunCfg} {pc : BitVec 64} {P : X86.SepProp}
    {post : BitVec 64 → X86.SepProp} (h : P ⊢ post pc) : X86.Reaches cfg pc P post :=
  X86.Reaches.mono_post (fun _ => X86.pure_sepConj_elim_left fun heq => heq ▸ h)
    (X86.Reaches.refl cfg pc P)

private theorem bupd_bind_sfc {P Q R : X86.SepProp} (h1 : P ⊢ |==> Q) (h2 : Q ⊢ |==> R) :
    P ⊢ |==> R := by
  have h := X86.Entails.trans h1 (X86.bupd_mono h2)
  rwa [X86.bupd_trans] at h

private theorem bupd_ptsToU64_head_sfc {a v : BitVec 64} {F R : X86.SepProp}
    (h : X86.ptsToUninit a 8 ∗ F ⊢ |==> R) :
    X86.ptsToU64 a .full v ∗ F ⊢ |==> R :=
  bupd_bind_sfc (X86.Entails.trans (X86.sepConj_mono_left F (ptsToU64_to_uninit a v))
    (X86.bupd_frame_r _ F)) h

/-- Like `step_bind`, keeping the persistent code proposition `C` strictly outside `F` so
    `sep_perm` never duplicates `C` across consecutive instruction steps. -/
private theorem step_bind_c {cfg : RunCfg} {pc nextPc : BitVec 64} {C P Q R F Rest : X86.SepProp}
    {post : BitVec 64 → X86.SepProp} [X86.SepPersistent C]
    (hcode : C ⊢ P)
    (hstep : X86.Reaches cfg pc (P ∗ R) (fun pc' => ⌜pc' = nextPc⌝ ∗ Q))
    (hpre : Rest ⊢ (R ∗ F))
    (hcont : X86.Reaches cfg nextPc (C ∗ Q ∗ F) post) :
    X86.Reaches cfg pc (C ∗ Rest) post :=
  step_bind hcode hstep (X86.sepConj_mono_right _ hpre) hcont

/-- Like `step_bind_exists_pure`, keeping persistent `C` strictly outside `F`. -/
private theorem step_bind_exists_pure_c {cfg : RunCfg} {pc pcNext : BitVec 64} {α : Type}
    {C Csub P F Rest : X86.SepProp} {p : α → Prop} {Q : α → X86.SepProp}
    {post : BitVec 64 → X86.SepProp} [X86.SepPersistent C]
    (hc : C ⊢ Csub)
    (hstep : X86.Reaches cfg pc (Csub ∗ P) (fun pc' => ⌜pc' = pcNext⌝ ∗ ∃ₛ x : α, ⌜p x⌝ ∗ Q x))
    (hpre : Rest ⊢ P ∗ F)
    (hk : ∀ x : α, p x → X86.Reaches cfg pcNext (C ∗ Q x ∗ F) post) :
    X86.Reaches cfg pc (C ∗ Rest) post :=
  step_bind_exists_pure hc hstep (X86.sepConj_mono_right _ hpre) hk

private theorem computeSub_d32_0_1_cf (df : Bool) :
    (computeSub .D32 0#64 1#64 false df).2.cf = true := by
  cases df <;> decide

private theorem computeSub_d32_0_0_cf1_val (df : Bool) :
    ((computeSub .D32 0#64 0#64 true df).1.truncate 32).zeroExtend 64 = 0xffffffff#64 := by
  cases df <;> decide

private theorem computeSub_q64_x_0_cf (x : BitVec 64) (df : Bool) :
    (computeSub .Q64 x 0#64 false df).2.cf = false := by
  simp [computeSub, opSizeMask]

private theorem computeLogicFlags_q64_zero_zf (df : Bool) :
    (computeLogicFlags .Q64 0#64 df).1.zf = true := by
  cases df <;> decide

private theorem computeLogicFlags_d32_zero_zf (df : Bool) :
    (computeLogicFlags .D32 0#64 df).1.zf = true := by
  cases df <;> decide

private theorem computeLogicFlags_d32_one_zf (df : Bool) :
    (computeLogicFlags .D32 1#64 df).1.zf = false := by
  cases df <;> decide

private theorem computeLogicFlags_b8_zero_zf (df : Bool) :
    (computeLogicFlags .B8 0#64 df).1.zf = true := by
  cases df <;> decide

private theorem step_sbb_reg32_self {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {r : Reg64} {rb : X86Regs}
    (hNoExt : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .sbb .D32 (.reg r) (.reg r), bs.length)) :
    let v := ((rb.readReg64 r).truncate 32).zeroExtend 64
    let res := ((computeSub .D32 v v rb.rflags.cf rb.rflags.df).1.truncate 32).zeroExtend 64
    let rf := (computeSub .D32 v v rb.rflags.cf rb.rflags.df).2
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn ((rb.writeReg64 r res).setRFlags rf)) := by
  intro v res rf
  refine X86.Reaches.step_pure_det (nextPc := pc + BitVec.ofNat 64 bs.length)
    (rb' := (rb.writeReg64 r res).setRFlags rf) hNoExt hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  have hres : X86.execInstPure (.alu .sbb .D32 (.reg r) (.reg r)) bs.length s =
      EvalResult.pure (((s.writeReg64 r res).setRFlags rf).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand, writeRmOperand,
      CpuState.readRegSize, CpuState.writeRegSize]
    rfl
  dsimp only; rw [hres]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem step_shr_reg32_imm21_zero {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst : Reg64} {rb : X86Regs}
    (hNoExt : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.shift .shr .D32 (.reg dst) (.imm 0x15#8), bs.length))
    (hZero : (rb.readReg64 dst).truncate 32 = 0#32) :
    let rf : RFlags := { cf := false, pf := true, af := false, zf := true, sf := false, of := false, df := rb.rflags.df }
    let rb' := (rb.writeReg64 dst 0#64).setRFlags rf
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        ∃ₛ rbOut : X86Regs, ⌜X86Regs.agreeExcept 0#16 { af := true, of := true } rb' rbOut⌝ ∗
          X86.regsOwn rbOut) := by
  intro rf rb'
  refine X86.Reaches.step_pure (nextPc := pc + BitVec.ofNat 64 bs.length)
    (rb' := rb') (ug := 0#16) (uf := { af := true, of := true })
    hNoExt hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  have hz : s.readReg32 dst = 0#32 := hZero
  dsimp only [execInstPure, execInstWithSvc, evalShift, readRmOperand, writeRmOperand,
    readShiftCount, CpuState.readRegSize, CpuState.writeRegSize, OpSize.bits, opSizeMask]
  rw [hz]
  have hc21 : (((0x15#8 : BitVec 8).toNat &&& if (OpSize.D32 == OpSize.Q64) = true then 63 else 31) : Nat) = 21 := rfl
  simp only [hc21, show (21 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    show ¬(21 ≥ 32) by decide, show (21 == 1) = false from rfl, show (21 != 1) = true from rfl]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, trivial, rfl⟩

private theorem bv32_trunc_zext64_sfc (v : BitVec 32) :
    (v.zeroExtend 64).truncate 32 = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.truncate, BitVec.zeroExtend, hi]

private theorem step_cmovcc_reg32_reg32_true {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {cc : CondCode} {dst src : Reg64} {rb : X86Regs}
    (hNoExt : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.cmovcc cc .D32 dst (.reg src), bs.length))
    (hCond : X86.evalCond cc rb.rflags = true) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeReg64 dst (((rb.readReg64 src).truncate 32).zeroExtend 64))) := by
  refine X86.Reaches.step_pure_det (nextPc := pc + BitVec.ofNat 64 bs.length)
    (rb' := rb.writeReg64 dst (((rb.readReg64 src).truncate 32).zeroExtend 64))
    hNoExt hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  have hres : X86.execInstPure (.cmovcc cc .D32 dst (.reg src)) bs.length s =
      EvalResult.pure ((s.writeReg32 dst (s.readReg32 src)).setRip
        (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readRmOperand, readOperand,
      CpuState.readRegSize, CpuState.writeRegSize]
    have hCond' : X86.evalCond cc s.rflags = true := hCond
    rw [hCond']
    simp only [↓reduceIte, bv32_trunc_zext64_sfc]
  dsimp only; rw [hres]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem step_test_reg32_imm {cfg : RunCfg} {pc imm : BitVec 64} {bs : List (BitVec 8)}
    {src : Reg64} {rb : X86Regs}
    (hNoExt : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.test .D32 (.reg src) (.imm imm), bs.length)) :
    let res := ((rb.readReg64 src).truncate 32).zeroExtend 64 &&& (imm &&& 0xffffffff#64)
    let pair := computeLogicFlags .D32 (res &&& 0xffffffff#64) rb.rflags.df
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        ∃ₛ rb' : X86Regs, ⌜X86Regs.agreeExcept 0#16 pair.2 (rb.setRFlags pair.1) rb'⌝ ∗
          X86.regsOwn rb') := by
  intro res pair
  refine X86.Reaches.step_pure (nextPc := pc + BitVec.ofNat 64 bs.length)
    (rb' := rb.setRFlags pair.1) (ug := 0#16) (uf := pair.2)
    hNoExt hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, readRmOperand, readOperand,
    CpuState.readRegSize, opSizeMask]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem mem_read16_of_zero {m : X86.Memory} {addr : BitVec 64}
    (h : ∀ (i : Nat) (hi : i < ([0#8, 0#8] : List (BitVec 8)).length),
      m.read8 (addr + BitVec.ofNat 64 i) = ([0#8, 0#8] : List (BitVec 8))[i]'hi) :
    m.read16 addr = 0#16 := by
  have h0 : m.read8 (addr + 0#64) = 0#8 := h 0 (by decide)
  have h1 : m.read8 (addr + 1#64) = 0#8 := h 1 (by decide)
  simp only [AsmCore.Mem.read16, h0, h1]; rfl

private theorem step_movzx_reg32_mem16_zero {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {dst base : Reg64} {rb : X86Regs} {q : Dfrac}
    (hNoExt : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.movzx .D32 .W16 dst (.mem (baseDispAddr base disp)), bs.length)) :
    let addr := rb.readReg64 base + disp
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsTo addr q [0#8, 0#8])
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeReg64 dst 0#64) ∗ X86.ptsTo addr q [0#8, 0#8]) := by
  intro addr
  refine X86.Reaches.mono_post (fun _ => by
    refine X86.pure_sepConj_elim_left fun hpc => X86.pure_sepConj_intro_left hpc ?_
    exact elim_agreeExcept_zero_sfc)
    (X86.Reaches.step_mem_read (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb.writeReg64 dst 0#64) (q := q)
      (memBs := [0#8, 0#8]) (ug := 0#16) (uf := RFlagsMask.none)
      hNoExt hpos hle15 hdec fun s hrun hrip hrb hRd hRdBs => ?_)
  subst hrb; subst hrip
  have hRd2 : s.mem.canRead addr 2 = true := hRd
  have hVal : s.mem.read16 addr = 0#16 := mem_read16_of_zero hRdBs
  have hres : X86.execInstPure (.movzx .D32 .W16 dst (.mem (baseDispAddr base disp))) bs.length s =
      EvalResult.pure ((s.writeReg64 dst 0#64).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readRmOperand, readOperand,
      evalAddr, evalEffectiveOffset, baseDispAddr, readOpSize, OpSize.bytes, CpuState.writeRegSize]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
    have hRd2' : s.mem.canRead (s.readReg64 base + disp) 2 = true := hRd2
    have hVal' : s.mem.read16 (s.readReg64 base + disp) = 0#16 := hVal
    rw [hRd2', hVal']; rfl
  dsimp only; rw [hres]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem ptsToU64_defaultFlags_split (addr : BitVec 64) :
    X86.ptsToU64 addr .full 0x60000020#64 =
      (X86.ptsToU32 addr .full 0x60000020#32 ∗
       X86.ptsTo (addr + 4#64) .full [0#8, 0#8] ∗
       X86.ptsTo (addr + 6#64) .full [0#8, 0#8]) := by
  have h1 := X86.ptsTo_append (addr := addr) (q := .full)
    (bs1 := AsmCore.leBytes32 0x60000020#32) (bs2 := [0#8, 0#8, 0#8, 0#8]) (by decide)
  have h2 := X86.ptsTo_append (addr := addr + 4#64) (q := .full)
    (bs1 := [0#8, 0#8]) (bs2 := [0#8, 0#8]) (by decide)
  rw [show ([0#8, 0#8] : List (BitVec 8)).length = 2 from rfl,
    BitVec.add_assoc, show (4#64 : BitVec 64) + 2#64 = 6#64 from rfl] at h2
  rw [show (AsmCore.leBytes32 0x60000020#32).length = 4 from rfl] at h1
  have hEq : AsmCore.leBytes64 0x60000020#64 =
      AsmCore.leBytes32 0x60000020#32 ++ [0#8, 0#8, 0#8, 0#8] := by decide
  change X86.ptsTo addr .full (AsmCore.leBytes64 0x60000020#64) = _
  rw [hEq, h1, show ([0#8, 0#8, 0#8, 0#8] : List (BitVec 8)) = [0#8, 0#8] ++ [0#8, 0#8] from rfl, h2]
  rfl

-- ═════════════════════════════════════════════════════════════════════════════
-- 3. `Formatter::pad_integral::write_prefix` Fast Path (18 insns, 0 relocs)
-- ═════════════════════════════════════════════════════════════════════════════

public section

/-- Placement-generic proof of `core::fmt::Formatter::pad_integral::write_prefix`
    on the empty-sign, empty-prefix fast path (`stackNeed = 48`). -/
theorem padIntegralWritePrefix_fast_fnSpecAt {runCfg : RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (outputData outputVtable : BitVec 64)
    (hCode : ctx ⊢ CodeAtomLoaded writePrefixAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none) :
    FnSpecAt runCfg (pl.atomAddr writePrefixAtom.id) ctx
      (padIntegralWritePrefixFastFnSpec outputData outputVtable tls) := by
  intro rb0 retAddr cap hAlign hDf0 hCap
  dsimp only [padIntegralWritePrefixFastFnSpec] at hCap ⊢
  rw [Helpers.readCallConvArgs_sysv6]
  dsimp only
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (ctx ∗ ⌜rb0.readReg64 .rdi = outputData ∧ rb0.readReg64 .rsi = outputVtable ∧
          (rb0.readReg64 .rdx).truncate 32 = 0xffffffff#32 ∧ rb0.readReg64 .rcx = 0#64⌝ ∗
          X86.stackBytes (rb0.readReg64 .rsp) cap ∗ X86.regsOwn rb0 ∗
          X86.retSlot (rb0.readReg64 .rsp) retAddr ∗
          tlsRes tls ∗ x86V4Arch.ditInv .erased)) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _
    (X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup ctx)) (X86.sepConj_mono_left _ hCode))) ?_
  refine X86.Reaches.mono_pre (by sep_perm) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (⌜rb0.readReg64 .rdi = outputData ∧ rb0.readReg64 .rsi = outputVtable ∧
          (rb0.readReg64 .rdx).truncate 32 = 0xffffffff#32 ∧ rb0.readReg64 .rcx = 0#64⌝ ∗
          X86.codeAt (pl.atomAddr writePrefixAtom.id) slice ∗ ctx ∗
          X86.stackBytes (rb0.readReg64 .rsp) cap ∗ X86.regsOwn rb0 ∗
          X86.retSlot (rb0.readReg64 .rsp) retAddr ∗
          tlsRes tls ∗ x86V4Arch.ditInv .erased)) ?_
  refine X86.reaches_pure_elim fun ⟨_, _, hSign, hPref⟩ => ?_
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (X86.stackBytes (rb0.readReg64 .rsp) cap ∗
          X86.codeAt (pl.atomAddr writePrefixAtom.id) slice ∗ ctx ∗
          X86.regsOwn rb0 ∗ X86.retSlot (rb0.readReg64 .rsp) retAddr ∗
          tlsRes tls ∗ x86V4Arch.ditInv .erased)) ?_
  refine reaches_stackBytes_bounds fun hRspCap hCapLe64 => ?_
  have hRsp40 : 40 ≤ (rb0.readReg64 .rsp).toNat := by omega
  let base := pl.atomAddr writePrefixAtom.id
  let rsp0 := rb0.readReg64 .rsp
  -- Carve 40 bytes (5 pushed regs: rbp, r15, r14, r12, rbx)
  have hStackSplit : X86.stackBytes rsp0 cap =
      (X86.stackBytes (rsp0 - 40#64) (cap - 40) ∗
       X86.ptsToUninit (rsp0 - 40#64) 8 ∗ X86.ptsToUninit (rsp0 - 32#64) 8 ∗
       X86.ptsToUninit (rsp0 - 24#64) 8 ∗ X86.ptsToUninit (rsp0 - 16#64) 8 ∗
       X86.ptsToUninit (rsp0 - 8#64) 8) := by
    have h1 := X86.stackBytes_split_eq (rsp := rsp0) (cap := cap) (frame := 40) (by omega) hCapLe64
    have ha := X86.ptsToUninit_add (addr := rsp0 - 40#64) (n := 8) (m := 32) (by decide)
    have hb := X86.ptsToUninit_add (addr := rsp0 - 32#64) (n := 8) (m := 24) (by decide)
    have hc := X86.ptsToUninit_add (addr := rsp0 - 24#64) (n := 8) (m := 16) (by decide)
    have hd := X86.ptsToUninit_add (addr := rsp0 - 16#64) (n := 8) (m := 8) (by decide)
    rw [bv64_sub_add, show (40#64 : BitVec 64) - 8#64 = 32#64 from rfl] at ha
    rw [bv64_sub_add, show (32#64 : BitVec 64) - 8#64 = 24#64 from rfl] at hb
    rw [bv64_sub_add, show (24#64 : BitVec 64) - 8#64 = 16#64 from rfl] at hc
    rw [bv64_sub_add, show (16#64 : BitVec 64) - 8#64 = 8#64 from rfl] at hd
    rw [h1, show (40 : Nat) = 8 + 32 from rfl, ha, show (32 : Nat) = 8 + 24 from rfl, hb,
      show (24 : Nat) = 8 + 16 from rfl, hc, show (16 : Nat) = 8 + 8 from rfl, hd]
  have hSub : ∀ (off len : Nat) (sub : List (BitVec 8)),
      off + len ≤ writePrefixAtom.bytes.length →
      sliceHasNoReloc writePrefixAtom.relocs off len = true →
      (writePrefixAtom.bytes.drop off).take len = sub →
      X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 off) sub :=
    fun off len sub h hnr heq => codeAt_atom_noReloc_eq hreal hnr h heq
  -- Step 0x00..0x1a: prologue + 4 movs + cmp edx, -1 + je 0x2e
  have h1 : X86.Reaches runCfg base
      (X86.codeAt base slice ∗ X86.regsOwn rb0 ∗
        X86.ptsToUninit (rsp0 - 8#64) 8 ∗ X86.ptsToUninit (rsp0 - 16#64) 8 ∗
        X86.ptsToUninit (rsp0 - 24#64) 8 ∗ X86.ptsToUninit (rsp0 - 32#64) 8 ∗
        X86.ptsToUninit (rsp0 - 40#64) 8)
      (fun pc' => ⌜pc' = base + 0x2e#64⌝ ∗
        ∃ₛ rb1 : X86Regs,
          ⌜rb1.readReg64 .rsp = rsp0 - 40#64 ∧ rb1.readReg64 .rbp = rsp0 - 8#64 ∧
           rb1.readReg64 .r13 = rb0.readReg64 .r13 ∧
           rb1.readReg64 .r14 = 0#64 ∧ rb1.rflags.df = false⌝ ∗
          X86.codeAt base slice ∗ X86.regsOwn rb1 ∗
          X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
          X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r15) ∗
          X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .r14) ∗
          X86.ptsToU64 (rsp0 - 32#64) .full (rb0.readReg64 .r12) ∗
          X86.ptsToU64 (rsp0 - 40#64) .full (rb0.readReg64 .rbx)) := by
    have s00 := step_push_reg64 (cfg := runCfg) (pc := base) (bs := [0x55#8])
      (src := .rbp) (rb := rb0) (hNoExt _) (by decide) (by decide) rfl
    have hc00 := hSub 0x00 1 [0x55#8] (by decide) (by decide) (by decide)
    rw [BitVec.add_zero] at hc00
    refine step_bind_c hc00 s00 (by sep_perm) ?_
    let rb01 := rb0.writeReg64 .rsp (rsp0 - 8#64)
    have s01 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 1#64) (bs := [0x48#8, 0x89#8, 0xe5#8])
      (dst := .rbp) (src := .rsp) (rb := rb01) (hNoExt _) (by decide) (by decide) rfl
    rw [show rb01.readReg64 .rsp = rsp0 - 8#64 from readReg64_writeReg64_self _ _ _] at s01
    refine step_bind_c (hSub 0x01 3 [0x48#8, 0x89#8, 0xe5#8] (by decide) (by decide) (by decide)) s01 (by sep_perm) ?_
    rw [BitVec.add_assoc, show (1#64 : BitVec 64) + BitVec.ofNat 64 [0x48#8, 0x89#8, 0xe5#8].length = 4#64 from rfl]
    let rb04 := rb01.writeReg64 .rbp (rsp0 - 8#64)
    have s04 := step_push_reg64 (cfg := runCfg) (pc := base + 4#64) (bs := [0x41#8, 0x57#8])
      (src := .r15) (rb := rb04) (hNoExt _) (by decide) (by decide) rfl
    rw [show rb04.readReg64 .rsp = rsp0 - 8#64 by simp [rb04, rb01, r64_write_eq],
        bv64_sub_sub, show (8#64 : BitVec 64) + 8#64 = 16#64 from rfl,
        show rb04.readReg64 .r15 = rb0.readReg64 .r15 by simp [rb04, rb01, r64_write_eq]] at s04
    refine step_bind_c (hSub 0x04 2 [0x41#8, 0x57#8] (by decide) (by decide) (by decide)) s04 (by sep_perm) ?_
    rw [BitVec.add_assoc, show (4#64 : BitVec 64) + BitVec.ofNat 64 [0x41#8, 0x57#8].length = 6#64 from rfl]
    let rb06 := rb04.writeReg64 .rsp (rsp0 - 16#64)
    have s06 := step_push_reg64 (cfg := runCfg) (pc := base + 6#64) (bs := [0x41#8, 0x56#8])
      (src := .r14) (rb := rb06) (hNoExt _) (by decide) (by decide) rfl
    rw [show rb06.readReg64 .rsp = rsp0 - 16#64 from readReg64_writeReg64_self _ _ _,
        bv64_sub_sub, show (16#64 : BitVec 64) + 8#64 = 24#64 from rfl,
        show rb06.readReg64 .r14 = rb0.readReg64 .r14 by simp [rb06, rb04, rb01, r64_write_eq]] at s06
    refine step_bind_c (hSub 0x06 2 [0x41#8, 0x56#8] (by decide) (by decide) (by decide)) s06 (by sep_perm) ?_
    rw [BitVec.add_assoc, show (6#64 : BitVec 64) + BitVec.ofNat 64 [0x41#8, 0x56#8].length = 8#64 from rfl]
    let rb08 := rb06.writeReg64 .rsp (rsp0 - 24#64)
    have s08 := step_push_reg64 (cfg := runCfg) (pc := base + 8#64) (bs := [0x41#8, 0x54#8])
      (src := .r12) (rb := rb08) (hNoExt _) (by decide) (by decide) rfl
    rw [show rb08.readReg64 .rsp = rsp0 - 24#64 from readReg64_writeReg64_self _ _ _,
        bv64_sub_sub, show (24#64 : BitVec 64) + 8#64 = 32#64 from rfl,
        show rb08.readReg64 .r12 = rb0.readReg64 .r12 by simp [rb08, rb06, rb04, rb01, r64_write_eq]] at s08
    refine step_bind_c (hSub 0x08 2 [0x41#8, 0x54#8] (by decide) (by decide) (by decide)) s08 (by sep_perm) ?_
    rw [BitVec.add_assoc, show (8#64 : BitVec 64) + BitVec.ofNat 64 [0x41#8, 0x54#8].length = 0xa#64 from rfl]
    let rb0a := rb08.writeReg64 .rsp (rsp0 - 32#64)
    have s0a := step_push_reg64 (cfg := runCfg) (pc := base + 0xa#64) (bs := [0x53#8])
      (src := .rbx) (rb := rb0a) (hNoExt _) (by decide) (by decide) rfl
    rw [show rb0a.readReg64 .rsp = rsp0 - 32#64 from readReg64_writeReg64_self _ _ _,
        bv64_sub_sub, show (32#64 : BitVec 64) + 8#64 = 40#64 from rfl,
        show rb0a.readReg64 .rbx = rb0.readReg64 .rbx by simp [rb0a, rb08, rb06, rb04, rb01, r64_write_eq]] at s0a
    refine step_bind_c (hSub 0x0a 1 [0x53#8] (by decide) (by decide) (by decide)) s0a (by sep_perm) ?_
    rw [BitVec.add_assoc, show (0xa#64 : BitVec 64) + BitVec.ofNat 64 [0x53#8].length = 0xb#64 from rfl]
    let rb0b := rb0a.writeReg64 .rsp (rsp0 - 40#64)
    have s0b := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0xb#64) (bs := [0x4c#8, 0x89#8, 0xc3#8])
      (dst := .rbx) (src := .r8) (rb := rb0b) (hNoExt _) (by decide) (by decide) rfl
    refine step_bind_c (hSub 0x0b 3 [0x4c#8, 0x89#8, 0xc3#8] (by decide) (by decide) (by decide)) s0b (by sep_perm) ?_
    rw [BitVec.add_assoc, show (0xb#64 : BitVec 64) + BitVec.ofNat 64 [0x4c#8, 0x89#8, 0xc3#8].length = 0xe#64 from rfl]
    let rb0e := rb0b.writeReg64 .rbx (rb0b.readReg64 .r8)
    have s0e := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0xe#64) (bs := [0x49#8, 0x89#8, 0xce#8])
      (dst := .r14) (src := .rcx) (rb := rb0e) (hNoExt _) (by decide) (by decide) rfl
    refine step_bind_c (hSub 0x0e 3 [0x49#8, 0x89#8, 0xce#8] (by decide) (by decide) (by decide)) s0e (by sep_perm) ?_
    rw [BitVec.add_assoc, show (0xe#64 : BitVec 64) + BitVec.ofNat 64 [0x49#8, 0x89#8, 0xce#8].length = 0x11#64 from rfl]
    let rb11 := rb0e.writeReg64 .r14 (rb0e.readReg64 .rcx)
    have s11 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x11#64) (bs := [0x49#8, 0x89#8, 0xf4#8])
      (dst := .r12) (src := .rsi) (rb := rb11) (hNoExt _) (by decide) (by decide) rfl
    refine step_bind_c (hSub 0x11 3 [0x49#8, 0x89#8, 0xf4#8] (by decide) (by decide) (by decide)) s11 (by sep_perm) ?_
    rw [BitVec.add_assoc, show (0x11#64 : BitVec 64) + BitVec.ofNat 64 [0x49#8, 0x89#8, 0xf4#8].length = 0x14#64 from rfl]
    let rb14 := rb11.writeReg64 .r12 (rb11.readReg64 .rsi)
    have s14 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x14#64) (bs := [0x49#8, 0x89#8, 0xff#8])
      (dst := .r15) (src := .rdi) (rb := rb14) (hNoExt _) (by decide) (by decide) rfl
    refine step_bind_c (hSub 0x14 3 [0x49#8, 0x89#8, 0xff#8] (by decide) (by decide) (by decide)) s14 (by sep_perm) ?_
    rw [BitVec.add_assoc, show (0x14#64 : BitVec 64) + BitVec.ofNat 64 [0x49#8, 0x89#8, 0xff#8].length = 0x17#64 from rfl]
    let rb17 := rb14.writeReg64 .r15 (rb14.readReg64 .rdi)
    have hRdx17 : (rb17.readReg64 .rdx).truncate 32 = 0xffffffff#32 := by
      rw [show rb17.readReg64 .rdx = rb0.readReg64 .rdx by
        simp [rb17, rb14, rb11, rb0e, rb0b, rb0a, rb08, rb06, rb04, rb01, r64_write_eq]]
      exact hSign
    have s17 := step_cmp_reg32_imm (cfg := runCfg) (pc := base + 0x17#64) (bs := [0x83#8, 0xfa#8, 0xff#8])
      (r := .rdx) (imm := 0xffffffffffffffff#64) (rb := rb17) (hNoExt _) (by decide) (by decide) rfl
    refine step_bind_c (hSub 0x17 3 [0x83#8, 0xfa#8, 0xff#8] (by decide) (by decide) (by decide)) s17 (by sep_perm) ?_
    rw [BitVec.add_assoc, show (0x17#64 : BitVec 64) + BitVec.ofNat 64 [0x83#8, 0xfa#8, 0xff#8].length = 0x1a#64 from rfl]
    let rb1a := rb17.setRFlags (computeSub .D32 (BitVec.zeroExtend 64 ((rb17.readReg64 .rdx).truncate 32))
      (0xffffffffffffffff#64 &&& 0xffffffff#64) false rb17.rflags.df).2
    have hZf1a : rb1a.rflags.zf = true := by
      dsimp only [rb1a]
      rw [hRdx17]
      exact computeSub_d32_neg1_zf rb17.rflags.df
    have s1a := step_jcc_rel (cfg := runCfg) (pc := base + 0x1a#64) (bs := [0x74#8, 0x12#8])
      (cc := .e) (disp := 0x12#64) (rb := rb1a) (hNoExt _) (by decide) (by decide) rfl
    refine step_bind_c (hSub 0x1a 2 [0x74#8, 0x12#8] (by decide) (by decide) (by decide)) s1a (by sep_perm) ?_
    have hCond1a : X86.evalCond .e rb1a.rflags = true := hZf1a
    rw [hCond1a]
    simp only [↓reduceIte]
    rw [BitVec.add_assoc, BitVec.add_assoc,
      show (0x1a#64 : BitVec 64) + (BitVec.ofNat 64 [0x74#8, 0x12#8].length + 0x12#64) = 0x2e#64 from rfl]
    refine reaches_done ?_
    refine X86.pure_sepConj_intro_left rfl ?_
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb1a)
    refine X86.pure_sepConj_intro_left ⟨?_, ?_, ?_, ?_, ?_⟩ (by sep_perm)
    · simp [rb1a, rb17, rb14, rb11, rb0e, rb0b, readReg64_setRFlags, r64_write_eq]
    · simp [rb1a, rb17, rb14, rb11, rb0e, rb0b, rb0a, rb08, rb06, rb04, readReg64_setRFlags, r64_write_eq]
    · simp [rb1a, rb17, rb14, rb11, rb0e, rb0b, rb0a, rb08, rb06, rb04, rb01, readReg64_setRFlags, r64_write_eq]
    · rw [show rb1a.readReg64 .r14 = rb0.readReg64 .rcx by
        simp [rb1a, rb17, rb14, rb11, rb0e, rb0b, rb0a, rb08, rb06, rb04, rb01, readReg64_setRFlags, r64_write_eq]]
      exact hPref
    · simp only [rb1a, rflags_df_setRFlags, computeSub_df, rb17, rb14, rb11, rb0e, rb0b, rb0a, rb08, rb06, rb04, rb01, rflags_df_writeReg64]
      exact hDf0
  -- Step 0x2e..0x55: test r14, r14; je 0x4b; xor eax, eax; pop rbx..rbp; ret
  refine X86.Reaches.mono_pre (by rw [hStackSplit]; sep_perm) ?_
  refine step_call_bind_frame_w5 (PFrame := ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv .erased ∗
      X86.retSlot rsp0 retAddr ∗ X86.stackBytes (rsp0 - 40#64) (cap - 40))
    (by sep_perm) h1 fun rb1 => ?_
  refine X86.Reaches.mono_pre (by sep_perm) ?_
  refine X86.reaches_pure_elim fun ⟨hRsp1, _, hR13_1, hR14_1, hDf1⟩ => ?_
  have s2e := step_test_reg64_reg64 (cfg := runCfg) (pc := base + 0x2e#64) (bs := [0x4d#8, 0x85#8, 0xf6#8])
    (r1 := .r14) (r2 := .r14) (rb := rb1) (hNoExt _) (by decide) (by decide) rfl
  refine step_bind_exists_pure_c (hSub 0x2e 3 [0x4d#8, 0x85#8, 0xf6#8] (by decide) (by decide) (by decide)) s2e (by sep_perm) fun rb31 hAg31 => ?_
  rw [BitVec.add_assoc, show (0x2e#64 : BitVec 64) + BitVec.ofNat 64 [0x4d#8, 0x85#8, 0xf6#8].length = 0x31#64 from rfl]
  have hZf31 : rb31.rflags.zf = true := by
    rw [← rflags_zf_of_agree_af hAg31, hR14_1]
    exact computeLogicFlags_q64_zero_zf rb1.rflags.df
  have hDf31 : rb31.rflags.df = false := by
    rw [← rflags_df_of_agree_af hAg31]; exact hDf1
  have hRsp31 : rb31.readReg64 .rsp = rsp0 - 40#64 := by
    rw [← readReg64_of_agree0 hAg31]; exact hRsp1
  have s31 := step_jcc_rel (cfg := runCfg) (pc := base + 0x31#64) (bs := [0x74#8, 0x18#8])
    (cc := .e) (disp := 0x18#64) (rb := rb31) (hNoExt _) (by decide) (by decide) rfl
  refine step_bind_c (hSub 0x31 2 [0x74#8, 0x18#8] (by decide) (by decide) (by decide)) s31 (by sep_perm) ?_
  rw [show X86.evalCond .e rb31.rflags = true from hZf31]
  simp only [↓reduceIte]
  rw [BitVec.add_assoc, BitVec.add_assoc,
    show (0x31#64 : BitVec 64) + (BitVec.ofNat 64 [0x74#8, 0x18#8].length + 0x18#64) = 0x4b#64 from rfl]
  have s4b := step_xor_reg32_self (cfg := runCfg) (pc := base + 0x4b#64) (bs := [0x31#8, 0xc0#8])
    (r := .rax) (rb := rb31) (hNoExt _) (by decide) (by decide) rfl
  refine step_bind_exists_pure_c (hSub 0x4b 2 [0x31#8, 0xc0#8] (by decide) (by decide) (by decide)) s4b (by sep_perm) fun rb4d hAg4d => ?_
  rw [BitVec.add_assoc, show (0x4b#64 : BitVec 64) + BitVec.ofNat 64 [0x31#8, 0xc0#8].length = 0x4d#64 from rfl]
  have hRax4d : rb4d.readReg64 .rax = 0#64 := by
    rw [← readReg64_of_agree0 hAg4d, readReg64_setRFlags, readReg64_writeReg64_self]
  have hRsp4d : rb4d.readReg64 .rsp = rsp0 - 40#64 := by
    rw [← readReg64_of_agree0 hAg4d, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide)]
    exact hRsp31
  have hDf4d : rb4d.rflags.df = false := by rw [← rflags_df_of_agree_af hAg4d]; exact hDf31
  have s4d := step_pop_reg64 (cfg := runCfg) (pc := base + 0x4d#64) (bs := [0x5b#8])
    (dst := .rbx) (rb := rb4d) (q := .full) (v := rb0.readReg64 .rbx) (hNoExt _) (by decide) (by decide) rfl
  rw [hRsp4d] at s4d
  refine step_bind_c (hSub 0x4d 1 [0x5b#8] (by decide) (by decide) (by decide)) s4d (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0x4d#64 : BitVec 64) + BitVec.ofNat 64 [0x5b#8].length = 0x4e#64 from rfl]
  let rb4e := (rb4d.writeReg64 .rsp (rsp0 - 32#64)).writeReg64 .rbx (rb0.readReg64 .rbx)
  have hEq4e : (rb4d.writeReg64 .rsp (rsp0 - 40#64 + 8#64)).writeReg64 .rbx (rb0.readReg64 .rbx) = rb4e := by
    rw [bv64_sub_add]; rfl
  rw [hEq4e]
  have s4e := step_pop_reg64 (cfg := runCfg) (pc := base + 0x4e#64) (bs := [0x41#8, 0x5c#8])
    (dst := .r12) (rb := rb4e) (q := .full) (v := rb0.readReg64 .r12) (hNoExt _) (by decide) (by decide) rfl
  rw [show rb4e.readReg64 .rsp = rsp0 - 32#64 by simp [rb4e, r64_write_eq]] at s4e
  refine step_bind_c (hSub 0x4e 2 [0x41#8, 0x5c#8] (by decide) (by decide) (by decide)) s4e (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0x4e#64 : BitVec 64) + BitVec.ofNat 64 [0x41#8, 0x5c#8].length = 0x50#64 from rfl]
  let rb50 := (rb4e.writeReg64 .rsp (rsp0 - 24#64)).writeReg64 .r12 (rb0.readReg64 .r12)
  have hEq50 : (rb4e.writeReg64 .rsp (rsp0 - 32#64 + 8#64)).writeReg64 .r12 (rb0.readReg64 .r12) = rb50 := by
    rw [bv64_sub_add]; rfl
  rw [hEq50]
  have s50 := step_pop_reg64 (cfg := runCfg) (pc := base + 0x50#64) (bs := [0x41#8, 0x5e#8])
    (dst := .r14) (rb := rb50) (q := .full) (v := rb0.readReg64 .r14) (hNoExt _) (by decide) (by decide) rfl
  rw [show rb50.readReg64 .rsp = rsp0 - 24#64 by simp [rb50, r64_write_eq]] at s50
  refine step_bind_c (hSub 0x50 2 [0x41#8, 0x5e#8] (by decide) (by decide) (by decide)) s50 (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0x50#64 : BitVec 64) + BitVec.ofNat 64 [0x41#8, 0x5e#8].length = 0x52#64 from rfl]
  let rb52 := (rb50.writeReg64 .rsp (rsp0 - 16#64)).writeReg64 .r14 (rb0.readReg64 .r14)
  have hEq52 : (rb50.writeReg64 .rsp (rsp0 - 24#64 + 8#64)).writeReg64 .r14 (rb0.readReg64 .r14) = rb52 := by
    rw [bv64_sub_add]; rfl
  rw [hEq52]
  have s52 := step_pop_reg64 (cfg := runCfg) (pc := base + 0x52#64) (bs := [0x41#8, 0x5f#8])
    (dst := .r15) (rb := rb52) (q := .full) (v := rb0.readReg64 .r15) (hNoExt _) (by decide) (by decide) rfl
  rw [show rb52.readReg64 .rsp = rsp0 - 16#64 by simp [rb52, r64_write_eq]] at s52
  refine step_bind_c (hSub 0x52 2 [0x41#8, 0x5f#8] (by decide) (by decide) (by decide)) s52 (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0x52#64 : BitVec 64) + BitVec.ofNat 64 [0x41#8, 0x5f#8].length = 0x54#64 from rfl]
  let rb54 := (rb52.writeReg64 .rsp (rsp0 - 8#64)).writeReg64 .r15 (rb0.readReg64 .r15)
  have hEq54 : (rb52.writeReg64 .rsp (rsp0 - 16#64 + 8#64)).writeReg64 .r15 (rb0.readReg64 .r15) = rb54 := by
    rw [bv64_sub_add]; rfl
  rw [hEq54]
  have s54 := step_pop_reg64 (cfg := runCfg) (pc := base + 0x54#64) (bs := [0x5d#8])
    (dst := .rbp) (rb := rb54) (q := .full) (v := rb0.readReg64 .rbp) (hNoExt _) (by decide) (by decide) rfl
  rw [show rb54.readReg64 .rsp = rsp0 - 8#64 by simp [rb54, r64_write_eq]] at s54
  refine step_bind_c (hSub 0x54 1 [0x5d#8] (by decide) (by decide) (by decide)) s54 (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0x54#64 : BitVec 64) + BitVec.ofNat 64 [0x5d#8].length = 0x55#64 from rfl]
  let rb55 := (rb54.writeReg64 .rsp rsp0).writeReg64 .rbp (rb0.readReg64 .rbp)
  have hEq55 : (rb54.writeReg64 .rsp (rsp0 - 8#64 + 8#64)).writeReg64 .rbp (rb0.readReg64 .rbp) = rb55 := by
    rw [bv64_sub_add_self]
  rw [hEq55]
  have s55 := step_ret (cfg := runCfg) (pc := base + 0x55#64)
    (rb := rb55) (retAddr := retAddr) (q := .full) (hNoExt _)
  rw [show rb55.readReg64 .rsp = rsp0 by simp [rb55, r64_write_eq]] at s55
  refine step_bind_c (hSub 0x55 1 [0xc3#8] (by decide) (by decide) (by decide)) s55
    (by change _ ⊢ _; simp only [X86.retSlot]; sep_perm) ?_
  have hReclaim :
      (X86.ptsToU64 (rsp0 - 40#64) .full (rb0.readReg64 .rbx) ∗
       X86.ptsToU64 (rsp0 - 32#64) .full (rb0.readReg64 .r12) ∗
       X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .r14) ∗
       X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r15) ∗
       X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
       X86.stackBytes (rsp0 - 40#64) (cap - 40)) ⊢ |==> X86.stackBytes rsp0 cap := by
    refine bupd_ptsToU64_head_sfc ?_
    refine X86.Entails.trans (by sep_perm : _ ⊢ X86.ptsToU64 (rsp0 - 32#64) .full (rb0.readReg64 .r12) ∗ _) (bupd_ptsToU64_head_sfc ?_)
    refine X86.Entails.trans (by sep_perm : _ ⊢ X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .r14) ∗ _) (bupd_ptsToU64_head_sfc ?_)
    refine X86.Entails.trans (by sep_perm : _ ⊢ X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r15) ∗ _) (bupd_ptsToU64_head_sfc ?_)
    refine X86.Entails.trans (by sep_perm : _ ⊢ X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗ _) (bupd_ptsToU64_head_sfc ?_)
    exact X86.Entails.trans (by rw [hStackSplit]; sep_perm) (X86.bupd_intro _)
  refine X86.Reaches.bupd_left
    (X86.Entails.trans (by change _ ⊢ _; simp only [X86.retSlot]; sep_perm :
      _ ⊢ ((X86.ptsToU64 (rsp0 - 40#64) .full (rb0.readReg64 .rbx) ∗
            X86.ptsToU64 (rsp0 - 32#64) .full (rb0.readReg64 .r12) ∗
            X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .r14) ∗
            X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r15) ∗
            X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
            X86.stackBytes (rsp0 - 40#64) (cap - 40)) ∗
           (X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv .erased ∗
            X86.regsOwn (rb55.writeReg64 .rsp (rsp0 + 8#64)) ∗ X86.retSlot rsp0 retAddr)))
      (X86.Entails.trans (X86.sepConj_mono_left _ hReclaim) (X86.bupd_frame_r _ _))) ?_
  refine reaches_done ?_
  refine finish_fnSpec_post (rb' := rb55.writeReg64 .rsp (rsp0 + 8#64))
    (Drop := X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv .erased) ?_ ?_
  · refine sysvPreserved_of_same_calleeSaved (by simp [r64_write_eq, rsp0]) ?_
      (by simp [rb55, rb54, rb52, rb50, rb4e, r64_write_eq])
      (by simp [rb55, r64_write_eq])
      (by simp [rb55, rb54, rb52, rb50, r64_write_eq])
      ?_
      (by simp [rb55, rb54, rb52, r64_write_eq])
      (by simp [rb55, rb54, r64_write_eq])
    · simp only [rb55, rb54, rb52, rb50, rb4e, rflags_df_writeReg64]
      rw [hDf4d, hDf0]
    · have h13_31 : rb31.readReg64 .r13 = rb0.readReg64 .r13 := by
        rw [← readReg64_of_agree0 hAg31]; exact hR13_1
      have h13_4d : rb4d.readReg64 .r13 = rb0.readReg64 .r13 := by
        rw [← readReg64_of_agree0 hAg4d, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide)]
        exact h13_31
      simp only [rb55, rb54, rb52, rb50, rb4e, r64_write_eq, reduceCtorEq, ↓reduceIte]
      exact h13_4d
  · rw [Helpers.readCallConvRets_sysv6]
    have hRaxRet : (rb55.writeReg64 .rsp (rsp0 + 8#64)).readReg64 .rax = 0#64 := by
      simp only [rb55, rb54, rb52, rb50, rb4e, r64_write_eq, reduceCtorEq, ↓reduceIte]
      exact hRax4d
    rw [hRaxRet]
    exact X86.Entails.trans
      (X86.pure_sepConj_intro_left (rfl : retAddr = retAddr)
        (X86.pure_sepConj_intro_left (rfl : [Val.int .w64 0#64] = [Val.int .w64 0#64]) X86.Entails.rfl))
      (by sep_perm)

end

-- ═════════════════════════════════════════════════════════════════════════════
-- 4. `Formatter::pad_integral` Default-Formatter Fast Path
-- ═════════════════════════════════════════════════════════════════════════════

private theorem rflags_writeReg64_sfc (rb : X86Regs) (r : Reg64) (v : BitVec 64) :
    (rb.writeReg64 r v).rflags = rb.rflags := rfl

private theorem sysvPreserved_of_same_entry {rb0 rbTail rbOut : X86Regs}
    (hrsp : rbTail.readReg64 .rsp = rb0.readReg64 .rsp)
    (hdf : rbTail.rflags.df = rb0.rflags.df)
    (hrbx : rbTail.readReg64 .rbx = rb0.readReg64 .rbx)
    (hrbp : rbTail.readReg64 .rbp = rb0.readReg64 .rbp)
    (hr12 : rbTail.readReg64 .r12 = rb0.readReg64 .r12)
    (hr13 : rbTail.readReg64 .r13 = rb0.readReg64 .r13)
    (hr14 : rbTail.readReg64 .r14 = rb0.readReg64 .r14)
    (hr15 : rbTail.readReg64 .r15 = rb0.readReg64 .r15)
    (hOut : SysvPreserved sysv6Cc rbTail rbOut) :
    SysvPreserved sysv6Cc rb0 rbOut := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hOut.1, hrsp]
  · rw [hOut.2.1, hdf]
  · intro loc hmem
    have h := hOut.2.2 loc hmem
    simp only [sysv6Cc, mkX86Cc, x86PreservedLocs, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
    · simpa [x86LocEnv, hrbx] using h
    · simpa [x86LocEnv, hrbp] using h
    · simpa [x86LocEnv, hr12] using h
    · simpa [x86LocEnv, hr13] using h
    · simpa [x86LocEnv, hr14] using h
    · simpa [x86LocEnv, hr15] using h

private theorem padIntegral_reloc_8a_mem :
    ({ offset := 0x8a, kind := .plt32, target := .atom writePrefixAtom.id 0, addend := -4 } : RelocSite) ∈
      padIntegralAtom.relocs := by
  decide +kernel

private theorem padIntegral_reloc_8a_notTls :
    notTlsPaired padIntegralAtom.relocs
      { offset := 0x8a, kind := .plt32, target := .atom writePrefixAtom.id 0, addend := -4 } := by
  intro r' hr'
  revert r' hr'
  decide +kernel

private theorem padIntegral_part1a_00_3a {runCfg : RunCfg} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {rb0 : X86Regs} {fmtPtr digitsPtr digitsLen : BitVec 64}
    (hreal : codeAtomRealizesSlice padIntegralAtom pl slice = true)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hRdi : rb0.readReg64 .rdi = fmtPtr)
    (hRsi : (rb0.readReg64 .rsi).truncate 32 = 1#32)
    (hRcx : rb0.readReg64 .rcx = 0#64)
    (hR8 : rb0.readReg64 .r8 = digitsPtr)
    (hR9 : rb0.readReg64 .r9 = digitsLen)
    (hDf0 : rb0.rflags.df = false) :
    let base := pl.atomAddr padIntegralAtom.id
    let rsp0 := rb0.readReg64 .rsp
    X86.Reaches runCfg base
      (X86.codeAt base slice ∗ X86.regsOwn rb0 ∗
        X86.ptsToU32 (fmtPtr + 16#64) .full 0x60000020#32 ∗
        X86.ptsToUninit (rsp0 - 8#64) 8 ∗ X86.ptsToUninit (rsp0 - 16#64) 8 ∗
        X86.ptsToUninit (rsp0 - 24#64) 8 ∗ X86.ptsToUninit (rsp0 - 32#64) 8 ∗
        X86.ptsToUninit (rsp0 - 40#64) 8 ∗ X86.ptsToUninit (rsp0 - 48#64) 8 ∗
        X86.ptsToUninit (rsp0 - 80#64) 8)
      (fun pc' => ⌜pc' = base + 0x3a#64⌝ ∗
        ∃ₛ rb1 : X86Regs,
          ⌜rb1.readReg64 .rsp = rsp0 - 120#64 ∧ rb1.readReg64 .rbp = rsp0 - 8#64 ∧
           rb1.readReg64 .rax = 0#64 ∧ rb1.readReg64 .rcx = 0xffffffff#64 ∧
           (rb1.readReg64 .rsi).truncate 32 = 1#32 ∧ rb1.readReg64 .r9 = digitsLen ∧
           rb1.readReg64 .r12 = fmtPtr ∧ rb1.readReg64 .r13 = 0#64 ∧
           rb1.readReg64 .r14 = digitsLen ∧ rb1.readReg64 .r15 = 0x60000020#64 ∧
           rb1.rflags.df = false⌝ ∗
          X86.codeAt base slice ∗ X86.regsOwn rb1 ∗
          X86.ptsToU32 (fmtPtr + 16#64) .full 0x60000020#32 ∗
          X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
          X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r15) ∗
          X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .r14) ∗
          X86.ptsToU64 (rsp0 - 32#64) .full (rb0.readReg64 .r13) ∗
          X86.ptsToU64 (rsp0 - 40#64) .full (rb0.readReg64 .r12) ∗
          X86.ptsToU64 (rsp0 - 48#64) .full (rb0.readReg64 .rbx) ∗
          X86.ptsToU64 (rsp0 - 80#64) .full digitsPtr) := by
  intro base rsp0
  have hSub : ∀ (off len : Nat) (sub : List (BitVec 8)),
      off + len ≤ padIntegralAtom.bytes.length →
      sliceHasNoReloc padIntegralAtom.relocs off len = true →
      (padIntegralAtom.bytes.drop off).take len = sub →
      X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 off) sub :=
    fun off len sub h hnr heq => codeAt_atom_noReloc_eq hreal hnr h heq
  -- 0x00..0x0d: 6 pushes + mov rbp, rsp + sub rsp, 0x48
  have s00 := step_push_reg64 (cfg := runCfg) (pc := base) (bs := [0x55#8])
    (src := .rbp) (rb := rb0) (hNoExt _) (by decide) (by decide) rfl
  have hc00 := hSub 0x00 1 [0x55#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [BitVec.add_zero] at hc00
  refine step_bind_c hc00 s00 (by sep_perm) ?_
  let rb01 := rb0.writeReg64 .rsp (rsp0 - 8#64)
  have s01 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 1#64) (bs := [0x48#8, 0x89#8, 0xe5#8])
    (dst := .rbp) (src := .rsp) (rb := rb01) (hNoExt _) (by decide) (by decide) rfl
  rw [show rb01.readReg64 .rsp = rsp0 - 8#64 from readReg64_writeReg64_self _ _ _] at s01
  refine step_bind_c (hSub 0x01 3 [0x48#8, 0x89#8, 0xe5#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) s01 (by sep_perm) ?_
  rw [BitVec.add_assoc, show (1#64 : BitVec 64) + BitVec.ofNat 64 [0x48#8, 0x89#8, 0xe5#8].length = 4#64 from rfl]
  let rb04 := rb01.writeReg64 .rbp (rsp0 - 8#64)
  have s04 := step_push_reg64 (cfg := runCfg) (pc := base + 4#64) (bs := [0x41#8, 0x57#8])
    (src := .r15) (rb := rb04) (hNoExt _) (by decide) (by decide) rfl
  rw [show rb04.readReg64 .rsp = rsp0 - 8#64 by simp [rb04, rb01, r64_write_eq],
      bv64_sub_sub, show (8#64 : BitVec 64) + 8#64 = 16#64 from rfl,
      show rb04.readReg64 .r15 = rb0.readReg64 .r15 by simp [rb04, rb01, r64_write_eq]] at s04
  refine step_bind_c (hSub 0x04 2 [0x41#8, 0x57#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) s04 (by sep_perm) ?_
  rw [BitVec.add_assoc, show (4#64 : BitVec 64) + BitVec.ofNat 64 [0x41#8, 0x57#8].length = 6#64 from rfl]
  let rb06 := rb04.writeReg64 .rsp (rsp0 - 16#64)
  have s06 := step_push_reg64 (cfg := runCfg) (pc := base + 6#64) (bs := [0x41#8, 0x56#8])
    (src := .r14) (rb := rb06) (hNoExt _) (by decide) (by decide) rfl
  rw [show rb06.readReg64 .rsp = rsp0 - 16#64 from readReg64_writeReg64_self _ _ _,
      bv64_sub_sub, show (16#64 : BitVec 64) + 8#64 = 24#64 from rfl,
      show rb06.readReg64 .r14 = rb0.readReg64 .r14 by simp [rb06, rb04, rb01, r64_write_eq]] at s06
  refine step_bind_c (hSub 0x06 2 [0x41#8, 0x56#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) s06 (by sep_perm) ?_
  rw [BitVec.add_assoc, show (6#64 : BitVec 64) + BitVec.ofNat 64 [0x41#8, 0x56#8].length = 8#64 from rfl]
  let rb08 := rb06.writeReg64 .rsp (rsp0 - 24#64)
  have s08 := step_push_reg64 (cfg := runCfg) (pc := base + 8#64) (bs := [0x41#8, 0x55#8])
    (src := .r13) (rb := rb08) (hNoExt _) (by decide) (by decide) rfl
  rw [show rb08.readReg64 .rsp = rsp0 - 24#64 from readReg64_writeReg64_self _ _ _,
      bv64_sub_sub, show (24#64 : BitVec 64) + 8#64 = 32#64 from rfl,
      show rb08.readReg64 .r13 = rb0.readReg64 .r13 by simp [rb08, rb06, rb04, rb01, r64_write_eq]] at s08
  refine step_bind_c (hSub 0x08 2 [0x41#8, 0x55#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) s08 (by sep_perm) ?_
  rw [BitVec.add_assoc, show (8#64 : BitVec 64) + BitVec.ofNat 64 [0x41#8, 0x55#8].length = 0xa#64 from rfl]
  let rb0a := rb08.writeReg64 .rsp (rsp0 - 32#64)
  have s0a := step_push_reg64 (cfg := runCfg) (pc := base + 0xa#64) (bs := [0x41#8, 0x54#8])
    (src := .r12) (rb := rb0a) (hNoExt _) (by decide) (by decide) rfl
  rw [show rb0a.readReg64 .rsp = rsp0 - 32#64 from readReg64_writeReg64_self _ _ _,
      bv64_sub_sub, show (32#64 : BitVec 64) + 8#64 = 40#64 from rfl,
      show rb0a.readReg64 .r12 = rb0.readReg64 .r12 by simp [rb0a, rb08, rb06, rb04, rb01, r64_write_eq]] at s0a
  refine step_bind_c (hSub 0x0a 2 [0x41#8, 0x54#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) s0a (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0xa#64 : BitVec 64) + BitVec.ofNat 64 [0x41#8, 0x54#8].length = 0xc#64 from rfl]
  let rb0c := rb0a.writeReg64 .rsp (rsp0 - 40#64)
  have s0c := step_push_reg64 (cfg := runCfg) (pc := base + 0xc#64) (bs := [0x53#8])
    (src := .rbx) (rb := rb0c) (hNoExt _) (by decide) (by decide) rfl
  rw [show rb0c.readReg64 .rsp = rsp0 - 40#64 from readReg64_writeReg64_self _ _ _,
      bv64_sub_sub, show (40#64 : BitVec 64) + 8#64 = 48#64 from rfl,
      show rb0c.readReg64 .rbx = rb0.readReg64 .rbx by simp [rb0c, rb0a, rb08, rb06, rb04, rb01, r64_write_eq]] at s0c
  refine step_bind_c (hSub 0x0c 1 [0x53#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) s0c (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0xc#64 : BitVec 64) + BitVec.ofNat 64 [0x53#8].length = 0xd#64 from rfl]
  let rb0d := rb0c.writeReg64 .rsp (rsp0 - 48#64)
  have s0d := step_sub_reg64_imm (cfg := runCfg) (pc := base + 0xd#64) (bs := [0x48#8, 0x83#8, 0xec#8, 0x48#8])
    (r := .rsp) (imm := 0x48#64) (rb := rb0d) (hNoExt _) (by decide) (by decide) rfl
  rw [show rb0d.readReg64 .rsp = rsp0 - 48#64 from readReg64_writeReg64_self _ _ _,
      bv64_sub_sub, show (48#64 : BitVec 64) + 0x48#64 = 120#64 from rfl] at s0d
  refine step_bind_c (hSub 0x0d 4 [0x48#8, 0x83#8, 0xec#8, 0x48#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) s0d (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0xd#64 : BitVec 64) + BitVec.ofNat 64 [0x48#8, 0x83#8, 0xec#8, 0x48#8].length = 0x11#64 from rfl]
  let rb11 := (rb0d.writeReg64 .rsp (rsp0 - 120#64)).setRFlags
    (computeSub .Q64 (rsp0 - 48#64) 0x48#64 false rb0d.rflags.df).2
  -- 0x11..0x22: mov r14,r9; mov [rbp-0x48],r8; mov r13,rcx; mov r12,rdi; mov r15d,[rdi+0x10]; mov eax,r15d
  have s11 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x11#64) (bs := [0x4d#8, 0x89#8, 0xce#8])
    (dst := .r14) (src := .r9) (rb := rb11) (hNoExt _) (by decide) (by decide) rfl
  rw [show rb11.readReg64 .r9 = digitsLen by simp [rb11, rb0d, rb0c, rb0a, rb08, rb06, rb04, rb01, readReg64_setRFlags, r64_write_eq, hR9]] at s11
  refine step_bind_c (hSub 0x11 3 [0x4d#8, 0x89#8, 0xce#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) s11 (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0x11#64 : BitVec 64) + BitVec.ofNat 64 [0x4d#8, 0x89#8, 0xce#8].length = 0x14#64 from rfl]
  let rb14 := rb11.writeReg64 .r14 digitsLen
  have s14 := step_mov_mem64_reg64_uninit (cfg := runCfg) (pc := base + 0x14#64) (disp := 0xffffffffffffffb8#64)
    (bs := [0x4c#8, 0x89#8, 0x45#8, 0xb8#8]) (base := .rbp) (src := .r8) (rb := rb14)
    (hNoExt _) (by decide) (by decide) rfl
  rw [show rb14.readReg64 .rbp + 0xffffffffffffffb8#64 = rsp0 - 80#64 by
        rw [show rb14.readReg64 .rbp = rsp0 - 8#64 by simp [rb14, rb11, rb0d, rb0c, rb0a, rb08, rb06, rb04, readReg64_setRFlags, r64_write_eq]]
        bv_omega,
      show rb14.readReg64 .r8 = digitsPtr by simp [rb14, rb11, rb0d, rb0c, rb0a, rb08, rb06, rb04, rb01, readReg64_setRFlags, r64_write_eq, hR8]] at s14
  refine step_bind_c (hSub 0x14 4 [0x4c#8, 0x89#8, 0x45#8, 0xb8#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) s14 (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0x14#64 : BitVec 64) + BitVec.ofNat 64 [0x4c#8, 0x89#8, 0x45#8, 0xb8#8].length = 0x18#64 from rfl]
  have s18 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x18#64) (bs := [0x49#8, 0x89#8, 0xcd#8])
    (dst := .r13) (src := .rcx) (rb := rb14) (hNoExt _) (by decide) (by decide) rfl
  rw [show rb14.readReg64 .rcx = 0#64 by simp [rb14, rb11, rb0d, rb0c, rb0a, rb08, rb06, rb04, rb01, readReg64_setRFlags, r64_write_eq, hRcx]] at s18
  refine step_bind_c (hSub 0x18 3 [0x49#8, 0x89#8, 0xcd#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) s18 (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0x18#64 : BitVec 64) + BitVec.ofNat 64 [0x49#8, 0x89#8, 0xcd#8].length = 0x1b#64 from rfl]
  let rb1b := rb14.writeReg64 .r13 0#64
  have s1b := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x1b#64) (bs := [0x49#8, 0x89#8, 0xfc#8])
    (dst := .r12) (src := .rdi) (rb := rb1b) (hNoExt _) (by decide) (by decide) rfl
  rw [show rb1b.readReg64 .rdi = fmtPtr by simp [rb1b, rb14, rb11, rb0d, rb0c, rb0a, rb08, rb06, rb04, rb01, readReg64_setRFlags, r64_write_eq, hRdi]] at s1b
  refine step_bind_c (hSub 0x1b 3 [0x49#8, 0x89#8, 0xfc#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) s1b (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0x1b#64 : BitVec 64) + BitVec.ofNat 64 [0x49#8, 0x89#8, 0xfc#8].length = 0x1e#64 from rfl]
  let rb1e := rb1b.writeReg64 .r12 fmtPtr
  have s1e := step_mov_reg32_mem32_w5 (cfg := runCfg) (pc := base + 0x1e#64) (disp := 16#64)
    (bs := [0x44#8, 0x8b#8, 0x7f#8, 0x10#8]) (dst := .r15) (base := .rdi) (rb := rb1e)
    (dq := .full) (v := 0x60000020#32) (hNoExt _) (by decide) (by decide) rfl
  rw [show rb1e.readReg64 .rdi = fmtPtr by simp [rb1e, rb1b, rb14, rb11, rb0d, rb0c, rb0a, rb08, rb06, rb04, rb01, readReg64_setRFlags, r64_write_eq, hRdi]] at s1e
  refine step_bind_c (hSub 0x1e 4 [0x44#8, 0x8b#8, 0x7f#8, 0x10#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) s1e (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0x1e#64 : BitVec 64) + BitVec.ofNat 64 [0x44#8, 0x8b#8, 0x7f#8, 0x10#8].length = 0x22#64 from rfl]
  let rb22 := rb1e.writeReg64 .r15 0x60000020#64
  have s22 := step_mov_reg32_reg32 (cfg := runCfg) (pc := base + 0x22#64) (bs := [0x44#8, 0x89#8, 0xf8#8])
    (dst := .rax) (src := .r15) (rb := rb22) (hNoExt _) (by decide) (by decide) rfl
  rw [show rb22.readReg64 .r15 = 0x60000020#64 from readReg64_writeReg64_self _ _ _] at s22
  refine step_bind_c (hSub 0x22 3 [0x44#8, 0x89#8, 0xf8#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) s22 (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0x22#64 : BitVec 64) + BitVec.ofNat 64 [0x44#8, 0x89#8, 0xf8#8].length = 0x25#64 from rfl]
  let rb25 := rb22.writeReg64 .rax 0x60000020#64
  -- 0x25..0x3a: and eax,0x200000; cmp eax,1; mov ecx,0; sbb ecx,ecx; or ecx,0x2b; shr eax,0x15
  have s25 := step_and_reg32_imm (cfg := runCfg) (pc := base + 0x25#64) (imm := 0x200000#64)
    (bs := [0x25#8, 0x00#8, 0x00#8, 0x20#8, 0x00#8]) (r := .rax) (rb := rb25) (hNoExt _) (by decide) (by decide) rfl
  rw [show rb25.readReg64 .rax = 0x60000020#64 from readReg64_writeReg64_self _ _ _] at s25
  refine step_bind_exists_pure_c (hSub 0x25 5 [0x25#8, 0x00#8, 0x00#8, 0x20#8, 0x00#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) s25 (by sep_perm) fun rb2a hAg2a => ?_
  rw [BitVec.add_assoc, show (0x25#64 : BitVec 64) + BitVec.ofNat 64 [0x25#8, 0x00#8, 0x00#8, 0x20#8, 0x00#8].length = 0x2a#64 from rfl]
  have hRax2a : rb2a.readReg64 .rax = 0#64 := by
    rw [← readReg64_of_agree0 hAg2a, readReg64_setRFlags, readReg64_writeReg64_self]; rfl
  have hDf2a : rb2a.rflags.df = false := by
    rw [← rflags_df_of_agree_af hAg2a]
    simp only [computeLogicFlags_df, rb25, rb22, rb1e, rb1b, rb14, rb11, rb0d, rb0c, rb0a, rb08, rb06, rb04, rb01,
      rflags_df_writeReg64, rflags_df_setRFlags, computeSub_df, hDf0]
  have s2a := step_cmp_reg32_imm (cfg := runCfg) (pc := base + 0x2a#64) (imm := 1#64)
    (bs := [0x83#8, 0xf8#8, 0x01#8]) (r := .rax) (rb := rb2a) (hNoExt _) (by decide) (by decide) rfl
  rw [hRax2a] at s2a
  refine step_bind_c (hSub 0x2a 3 [0x83#8, 0xf8#8, 0x01#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) s2a (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0x2a#64 : BitVec 64) + BitVec.ofNat 64 [0x83#8, 0xf8#8, 0x01#8].length = 0x2d#64 from rfl]
  let rb2d := rb2a.setRFlags (computeSub .D32 0#64 1#64 false rb2a.rflags.df).2
  have hCf2d : rb2d.rflags.cf = true := computeSub_d32_0_1_cf rb2a.rflags.df
  have s2d := step_mov_reg32_imm (cfg := runCfg) (pc := base + 0x2d#64) (imm := 0#64)
    (bs := [0xb9#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .rcx) (rb := rb2d) (hNoExt _) (by decide) (by decide) rfl
  refine step_bind_c (hSub 0x2d 5 [0xb9#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) s2d (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0x2d#64 : BitVec 64) + BitVec.ofNat 64 [0xb9#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8].length = 0x32#64 from rfl]
  let rb32 := rb2d.writeReg64 .rcx 0#64
  have s32 := step_sbb_reg32_self (cfg := runCfg) (pc := base + 0x32#64) (bs := [0x19#8, 0xc9#8])
    (r := .rcx) (rb := rb32) (hNoExt _) (by decide) (by decide) rfl
  rw [show rb32.readReg64 .rcx = 0#64 from readReg64_writeReg64_self _ _ _,
      show BitVec.zeroExtend 64 (BitVec.truncate 32 (0#64 : BitVec 64)) = 0#64 from rfl,
      show rb32.rflags.cf = true from hCf2d] at s32
  dsimp only at s32
  rw [computeSub_d32_0_0_true_val] at s32
  refine step_bind_c (hSub 0x32 2 [0x19#8, 0xc9#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) s32 (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0x32#64 : BitVec 64) + BitVec.ofNat 64 [0x19#8, 0xc9#8].length = 0x34#64 from rfl]
  let rb34 := (rb32.writeReg64 .rcx 0xffffffff#64).setRFlags
    (computeSub .D32 0#64 0#64 true rb32.rflags.df).2
  have s34 := step_or_reg32_imm_w5 (cfg := runCfg) (pc := base + 0x34#64) (imm := 0x2b#64)
    (bs := [0x83#8, 0xc9#8, 0x2b#8]) (dst := .rcx) (rb := rb34) (hNoExt _) (by decide) (by decide) rfl
  rw [show rb34.readReg64 .rcx = 0xffffffff#64 by simp [rb34, readReg64_setRFlags, r64_write_eq]] at s34
  refine step_bind_exists_pure_c (hSub 0x34 3 [0x83#8, 0xc9#8, 0x2b#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) s34 (by sep_perm) fun rb37 hAg37 => ?_
  rw [BitVec.add_assoc, show (0x34#64 : BitVec 64) + BitVec.ofNat 64 [0x83#8, 0xc9#8, 0x2b#8].length = 0x37#64 from rfl]
  have hRax37 : rb37.readReg64 .rax = 0#64 := by
    rw [← readReg64_of_agree0 hAg37, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide)]
    simpa [rb34, rb32, rb2d, readReg64_setRFlags, r64_write_eq] using hRax2a
  have s37 := step_shr_reg32_imm21_zero (cfg := runCfg) (pc := base + 0x37#64)
    (bs := [0xc1#8, 0xe8#8, 0x15#8]) (dst := .rax) (rb := rb37) (hNoExt _) (by decide) (by decide) rfl
    (by rw [hRax37]; rfl)
  refine step_bind_exists_pure_c (hSub 0x37 3 [0xc1#8, 0xe8#8, 0x15#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) s37 (by sep_perm) fun rb3a hAg3a => ?_
  rw [BitVec.add_assoc, show (0x37#64 : BitVec 64) + BitVec.ofNat 64 [0xc1#8, 0xe8#8, 0x15#8].length = 0x3a#64 from rfl]
  have hEqReg : ∀ r : Reg64, r ≠ .rax → r ≠ .rcx → rb3a.readReg64 r = rb25.readReg64 r := by
    intro r hra hrc
    rw [← readReg64_of_agree0 hAg3a, readReg64_setRFlags, readReg64_writeReg64_of_ne _ hra.symm,
        ← readReg64_of_agree0 hAg37, readReg64_setRFlags, readReg64_writeReg64_of_ne _ hrc.symm,
        show rb34.readReg64 r = rb32.readReg64 r by rw [readReg64_setRFlags, readReg64_writeReg64_of_ne _ hrc.symm],
        show rb32.readReg64 r = rb2d.readReg64 r by rw [readReg64_writeReg64_of_ne _ hrc.symm],
        show rb2d.readReg64 r = rb2a.readReg64 r by rw [readReg64_setRFlags],
        ← readReg64_of_agree0 hAg2a, readReg64_setRFlags, readReg64_writeReg64_of_ne _ hra.symm]
  refine reaches_done ?_
  refine X86.pure_sepConj_intro_left rfl ?_
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb3a)
  refine X86.pure_sepConj_intro_left ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ (by sep_perm)
  · rw [hEqReg .rsp (by decide) (by decide)]; simp [rb25, rb22, rb1e, rb1b, rb14, rb11, readReg64_setRFlags, r64_write_eq]
  · rw [hEqReg .rbp (by decide) (by decide)]; simp [rb25, rb22, rb1e, rb1b, rb14, rb11, rb0d, rb0c, rb0a, rb08, rb06, rb04, readReg64_setRFlags, r64_write_eq]
  · rw [← readReg64_of_agree0 hAg3a, readReg64_setRFlags, readReg64_writeReg64_self]
  · rw [← readReg64_of_agree0 hAg3a, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
        ← readReg64_of_agree0 hAg37, readReg64_setRFlags, readReg64_writeReg64_self]; rfl
  · rw [hEqReg .rsi (by decide) (by decide)]; simp [rb25, rb22, rb1e, rb1b, rb14, rb11, rb0d, rb0c, rb0a, rb08, rb06, rb04, rb01, readReg64_setRFlags, r64_write_eq, hRsi]
  · rw [hEqReg .r9 (by decide) (by decide)]; simp [rb25, rb22, rb1e, rb1b, rb14, rb11, rb0d, rb0c, rb0a, rb08, rb06, rb04, rb01, readReg64_setRFlags, r64_write_eq, hR9]
  · rw [hEqReg .r12 (by decide) (by decide)]; simp [rb25, rb22, rb1e, r64_write_eq]
  · rw [hEqReg .r13 (by decide) (by decide)]; simp [rb25, rb22, rb1e, rb1b, r64_write_eq]
  · rw [hEqReg .r14 (by decide) (by decide)]; simp [rb25, rb22, rb1e, rb1b, rb14, r64_write_eq]
  · rw [hEqReg .r15 (by decide) (by decide)]; simp [rb25, rb22, r64_write_eq]
  · rw [← hAg3a.2.2.1.2.2.2.2.2.2]
    change rb37.rflags.df = false
    rw [← rflags_df_of_agree_af hAg37]
    simpa [computeLogicFlags_df, rb34, rb32, rb2d, rflags_df_setRFlags, rflags_df_writeReg64, computeSub_df] using hDf2a

private theorem padIntegral_part1b_3a_70 {runCfg : RunCfg} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {rb1 : X86Regs} {rsp0 fmtPtr digitsLen : BitVec 64}
    (hreal : codeAtomRealizesSlice padIntegralAtom pl slice = true)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hRsp : rb1.readReg64 .rsp = rsp0 - 120#64)
    (hRbp : rb1.readReg64 .rbp = rsp0 - 8#64)
    (hRax : rb1.readReg64 .rax = 0#64)
    (hRcx : rb1.readReg64 .rcx = 0xffffffff#64)
    (hRsi : (rb1.readReg64 .rsi).truncate 32 = 1#32)
    (hR12 : rb1.readReg64 .r12 = fmtPtr)
    (hR13 : rb1.readReg64 .r13 = 0#64)
    (hR14 : rb1.readReg64 .r14 = digitsLen)
    (hR15 : rb1.readReg64 .r15 = 0x60000020#64)
    (hDf1 : rb1.rflags.df = false) :
    let base := pl.atomAddr padIntegralAtom.id
    X86.Reaches runCfg (base + 0x3a#64)
      (X86.codeAt base slice ∗ X86.regsOwn rb1 ∗
        X86.ptsTo (fmtPtr + 20#64) .full [0#8, 0#8] ∗
        X86.ptsToUninit (rsp0 - 88#64) 8)
      (fun pc' => ⌜pc' = base + 0x70#64⌝ ∗
        ∃ₛ rb2 : X86Regs,
          ⌜rb2.readReg64 .rsp = rsp0 - 120#64 ∧ rb2.readReg64 .rbp = rsp0 - 8#64 ∧
           rb2.readReg64 .rsi = 0#64 ∧ (rb2.readReg64 .r8).truncate 32 = 0xffffffff#32 ∧
           rb2.readReg64 .r12 = fmtPtr ∧ rb2.readReg64 .r14 = digitsLen ∧
           rb2.rflags.df = false⌝ ∗
          X86.codeAt base slice ∗ X86.regsOwn rb2 ∗
          X86.ptsTo (fmtPtr + 20#64) .full [0#8, 0#8] ∗
          X86.ptsToU64 (rsp0 - 88#64) .full 0#64) := by
  intro base
  have hSub : ∀ (off len : Nat) (sub : List (BitVec 8)),
      off + len ≤ padIntegralAtom.bytes.length →
      sliceHasNoReloc padIntegralAtom.relocs off len = true →
      (padIntegralAtom.bytes.drop off).take len = sub →
      X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 off) sub :=
    fun off len sub h hnr heq => codeAt_atom_noReloc_eq hreal hnr h heq
  -- 0x3a: test esi, esi (zf = false)
  have s3a := step_test_reg32_reg32 (cfg := runCfg) (pc := base + 0x3a#64) (bs := [0x85#8, 0xf6#8])
    (r1 := .rsi) (r2 := .rsi) (rb := rb1) (hNoExt _) (by decide) (by decide) rfl
  refine step_bind_exists_pure_c (hSub 0x3a 2 [0x85#8, 0xf6#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) s3a (by sep_perm) fun rb3c hAg3c => ?_
  rw [BitVec.add_assoc, show (0x3a#64 : BitVec 64) + BitVec.ofNat 64 [0x85#8, 0xf6#8].length = 0x3c#64 from rfl]
  have hZf3c : rb3c.rflags.zf = false := by
    rw [← rflags_zf_of_agree_af hAg3c, hRsi]
    exact computeLogicFlags_d32_one_zf rb1.rflags.df
  have hDf3c : rb3c.rflags.df = false := by rw [← rflags_df_of_agree_af hAg3c]; exact hDf1
  -- 0x3c: mov r8d, 0x2d
  have s3c := step_mov_reg32_imm (cfg := runCfg) (pc := base + 0x3c#64) (imm := 0x2d#64)
    (bs := [0x41#8, 0xb8#8, 0x2d#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .r8) (rb := rb3c) (hNoExt _) (by decide) (by decide) rfl
  refine step_bind_c (hSub 0x3c 6 [0x41#8, 0xb8#8, 0x2d#8, 0x00#8, 0x00#8, 0x00#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) s3c (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0x3c#64 : BitVec 64) + BitVec.ofNat 64 [0x41#8, 0xb8#8, 0x2d#8, 0x00#8, 0x00#8, 0x00#8].length = 0x42#64 from rfl]
  let rb42 := rb3c.writeReg64 .r8 0x2d#64
  -- 0x42: cmovne r8d, ecx (r8 = 0xffffffff#64)
  have s42 := step_cmovcc_reg32_reg32_true (cfg := runCfg) (pc := base + 0x42#64)
    (bs := [0x44#8, 0x0f#8, 0x45#8, 0xc1#8]) (cc := .ne) (dst := .r8) (src := .rcx) (rb := rb42)
    (hNoExt _) (by decide) (by decide) rfl (by simp [X86.evalCond, rb42, rflags_writeReg64_sfc, hZf3c])
  rw [show rb42.readReg64 .rcx = 0xffffffff#64 by
    rw [show rb42.readReg64 .rcx = rb3c.readReg64 .rcx by simp [rb42, r64_write_eq],
        ← readReg64_of_agree0 hAg3c, readReg64_setRFlags, hRcx]] at s42
  refine step_bind_c (hSub 0x42 4 [0x44#8, 0x0f#8, 0x45#8, 0xc1#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) s42 (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0x42#64 : BitVec 64) + BitVec.ofNat 64 [0x44#8, 0x0f#8, 0x45#8, 0xc1#8].length = 0x46#64 from rfl]
  let rb46 := rb42.writeReg64 .r8 0xffffffff#64
  -- 0x46: mov ebx, 1
  have s46 := step_mov_reg32_imm (cfg := runCfg) (pc := base + 0x46#64) (imm := 1#64)
    (bs := [0xbb#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .rbx) (rb := rb46) (hNoExt _) (by decide) (by decide) rfl
  refine step_bind_c (hSub 0x46 5 [0xbb#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) s46 (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0x46#64 : BitVec 64) + BitVec.ofNat 64 [0xbb#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8].length = 0x4b#64 from rfl]
  let rb4b := rb46.writeReg64 .rbx 1#64
  -- 0x4b: cmovne rbx, rax (rbx = 0#64)
  have s4b := step_cmovcc_reg64_reg64 (cfg := runCfg) (pc := base + 0x4b#64)
    (bs := [0x48#8, 0x0f#8, 0x45#8, 0xd8#8]) (cc := .ne) (dst := .rbx) (src := .rax) (rb := rb4b)
    (hNoExt _) (by decide) (by decide) rfl
  rw [show X86.evalCond .ne rb4b.rflags = true by simp [X86.evalCond, rb4b, rb46, rb42, rflags_writeReg64_sfc, hZf3c],
      show rb4b.readReg64 .rax = 0#64 by
        rw [show rb4b.readReg64 .rax = rb3c.readReg64 .rax by simp [rb4b, rb46, rb42, r64_write_eq],
            ← readReg64_of_agree0 hAg3c, readReg64_setRFlags, hRax]] at s4b
  simp only [↓reduceIte] at s4b
  refine step_bind_c (hSub 0x4b 4 [0x48#8, 0x0f#8, 0x45#8, 0xd8#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) s4b (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0x4b#64 : BitVec 64) + BitVec.ofNat 64 [0x48#8, 0x0f#8, 0x45#8, 0xd8#8].length = 0x4f#64 from rfl]
  let rb4f := rb4b.writeReg64 .rbx 0#64
  -- 0x4f: add rbx, r9 (rbx = digitsLen)
  have s4f := step_add_reg64_reg64 (cfg := runCfg) (pc := base + 0x4f#64)
    (bs := [0x4c#8, 0x01#8, 0xcb#8]) (dst := .rbx) (src := .r9) (rb := rb4f)
    (hNoExt _) (by decide) (by decide) rfl
  rw [show rb4f.readReg64 .rbx = 0#64 from readReg64_writeReg64_self _ _ _, BitVec.zero_add] at s4f
  refine step_bind_c (hSub 0x4f 3 [0x4c#8, 0x01#8, 0xcb#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) s4f (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0x4f#64 : BitVec 64) + BitVec.ofNat 64 [0x4c#8, 0x01#8, 0xcb#8].length = 0x52#64 from rfl]
  let rb52 := (rb4f.writeReg64 .rbx (rb4f.readReg64 .r9)).setRFlags
    (computeAdd .Q64 0#64 (rb4f.readReg64 .r9) false rb4f.rflags.df).2
  have hR15_52 : rb52.readReg64 .r15 = 0x60000020#64 := by
    rw [show rb52.readReg64 .r15 = rb3c.readReg64 .r15 by simp [rb52, rb4f, rb4b, rb46, rb42, readReg64_setRFlags, r64_write_eq],
        ← readReg64_of_agree0 hAg3c, readReg64_setRFlags, hR15]
  -- 0x52: test r15d, 0x800000 (zf = true)
  have s52 := step_test_reg32_imm (cfg := runCfg) (pc := base + 0x52#64) (imm := 0x800000#64)
    (bs := [0x41#8, 0xf7#8, 0xc7#8, 0x00#8, 0x00#8, 0x80#8, 0x00#8]) (src := .r15) (rb := rb52)
    (hNoExt _) (by decide) (by decide) rfl
  rw [hR15_52] at s52
  refine step_bind_exists_pure_c (hSub 0x52 7 [0x41#8, 0xf7#8, 0xc7#8, 0x00#8, 0x00#8, 0x80#8, 0x00#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) s52 (by sep_perm) fun rb59 hAg59 => ?_
  rw [BitVec.add_assoc, show (0x52#64 : BitVec 64) + BitVec.ofNat 64 [0x41#8, 0xf7#8, 0xc7#8, 0x00#8, 0x00#8, 0x80#8, 0x00#8].length = 0x59#64 from rfl]
  have hZf59 : rb59.rflags.zf = true := by
    rw [← rflags_zf_of_agree_af hAg59]
    exact computeLogicFlags_d32_zero_zf rb52.rflags.df
  have hDf59 : rb59.rflags.df = false := by
    rw [← rflags_df_of_agree_af hAg59]
    simp only [computeLogicFlags_df, rb52, rflags_df_setRFlags, computeAdd_df, rb4f, rb4b, rb46, rb42, rflags_df_writeReg64]
    exact hDf3c
  -- 0x59: mov [rbp - 0x50], r13
  have s59 := step_mov_mem64_reg64_uninit (cfg := runCfg) (pc := base + 0x59#64) (disp := 0xffffffffffffffb0#64)
    (bs := [0x4c#8, 0x89#8, 0x6d#8, 0xb0#8]) (base := .rbp) (src := .r13) (rb := rb59)
    (hNoExt _) (by decide) (by decide) rfl
  rw [show rb59.readReg64 .rbp + 0xffffffffffffffb0#64 = rsp0 - 88#64 by
        rw [← readReg64_of_agree0 hAg59, readReg64_setRFlags,
            show rb52.readReg64 .rbp = rb3c.readReg64 .rbp by simp [rb52, rb4f, rb4b, rb46, rb42, readReg64_setRFlags, r64_write_eq],
            ← readReg64_of_agree0 hAg3c, readReg64_setRFlags, hRbp]
        bv_omega,
      show rb59.readReg64 .r13 = 0#64 by
        rw [← readReg64_of_agree0 hAg59, readReg64_setRFlags,
            show rb52.readReg64 .r13 = rb3c.readReg64 .r13 by simp [rb52, rb4f, rb4b, rb46, rb42, readReg64_setRFlags, r64_write_eq],
            ← readReg64_of_agree0 hAg3c, readReg64_setRFlags, hR13]] at s59
  refine step_bind_c (hSub 0x59 4 [0x4c#8, 0x89#8, 0x6d#8, 0xb0#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) s59 (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0x59#64 : BitVec 64) + BitVec.ofNat 64 [0x4c#8, 0x89#8, 0x6d#8, 0xb0#8].length = 0x5d#64 from rfl]
  -- 0x5d: jne 0xb8 (not taken)
  have s5d := step_jcc_rel (cfg := runCfg) (pc := base + 0x5d#64) (bs := [0x75#8, 0x59#8])
    (cc := .ne) (disp := 0x59#64) (rb := rb59) (hNoExt _) (by decide) (by decide) rfl
  refine step_bind_c (hSub 0x5d 2 [0x75#8, 0x59#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) s5d (by sep_perm) ?_
  rw [show X86.evalCond .ne rb59.rflags = false by simp [X86.evalCond, hZf59]]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [BitVec.add_assoc, show (0x5d#64 : BitVec 64) + BitVec.ofNat 64 [0x75#8, 0x59#8].length = 0x5f#64 from rfl]
  -- 0x5f: xor esi, esi
  have s5f := step_xor_reg32_self (cfg := runCfg) (pc := base + 0x5f#64) (bs := [0x31#8, 0xf6#8])
    (r := .rsi) (rb := rb59) (hNoExt _) (by decide) (by decide) rfl
  refine step_bind_exists_pure_c (hSub 0x5f 2 [0x31#8, 0xf6#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) s5f (by sep_perm) fun rb61 hAg61 => ?_
  rw [BitVec.add_assoc, show (0x5f#64 : BitVec 64) + BitVec.ofNat 64 [0x31#8, 0xf6#8].length = 0x61#64 from rfl]
  have hR12_61 : rb61.readReg64 .r12 = fmtPtr := by
    rw [← readReg64_of_agree0 hAg61, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
        ← readReg64_of_agree0 hAg59, readReg64_setRFlags,
        show rb52.readReg64 .r12 = rb3c.readReg64 .r12 by simp [rb52, rb4f, rb4b, rb46, rb42, readReg64_setRFlags, r64_write_eq],
        ← readReg64_of_agree0 hAg3c, readReg64_setRFlags, hR12]
  -- 0x61: movzx r13d, WORD [r12 + 0x14] (r13 = 0#64)
  have s61 := step_movzx_reg32_mem16_zero (cfg := runCfg) (pc := base + 0x61#64) (disp := 20#64)
    (bs := [0x45#8, 0x0f#8, 0xb7#8, 0x6c#8, 0x24#8, 0x14#8]) (dst := .r13) (base := .r12) (rb := rb61)
    (q := .full) (hNoExt _) (by decide) (by decide) rfl
  rw [hR12_61] at s61
  refine step_bind_c (hSub 0x61 6 [0x45#8, 0x0f#8, 0xb7#8, 0x6c#8, 0x24#8, 0x14#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) s61 (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0x61#64 : BitVec 64) + BitVec.ofNat 64 [0x45#8, 0x0f#8, 0xb7#8, 0x6c#8, 0x24#8, 0x14#8].length = 0x67#64 from rfl]
  let rb67 := rb61.writeReg64 .r13 0#64
  -- 0x67: cmp rbx, r13 (cf = false)
  have s67 := step_cmp_reg64_reg64 (cfg := runCfg) (pc := base + 0x67#64) (bs := [0x4c#8, 0x39#8, 0xeb#8])
    (r1 := .rbx) (r2 := .r13) (rb := rb67) (hNoExt _) (by decide) (by decide) rfl
  rw [show rb67.readReg64 .r13 = 0#64 from readReg64_writeReg64_self _ _ _] at s67
  refine step_bind_c (hSub 0x67 3 [0x4c#8, 0x39#8, 0xeb#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) s67 (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0x67#64 : BitVec 64) + BitVec.ofNat 64 [0x4c#8, 0x39#8, 0xeb#8].length = 0x6a#64 from rfl]
  let rb6a := rb67.setRFlags (computeSub .Q64 (rb67.readReg64 .rbx) 0#64 false rb67.rflags.df).2
  -- 0x6a: jb 0x35f (cf = false, not taken -> 0x70)
  have s6a := step_jcc_rel (cfg := runCfg) (pc := base + 0x6a#64) (bs := [0x0f#8, 0x82#8, 0xef#8, 0x02#8, 0x00#8, 0x00#8])
    (cc := .b) (disp := 0x2ef#64) (rb := rb6a) (hNoExt _) (by decide) (by decide) rfl
  refine step_bind_c (hSub 0x6a 6 [0x0f#8, 0x82#8, 0xef#8, 0x02#8, 0x00#8, 0x00#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) s6a (by sep_perm) ?_
  rw [show X86.evalCond .b rb6a.rflags = false from computeSub_q64_x_0_cf _ _]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [BitVec.add_assoc, show (0x6a#64 : BitVec 64) + BitVec.ofNat 64 [0x0f#8, 0x82#8, 0xef#8, 0x02#8, 0x00#8, 0x00#8].length = 0x70#64 from rfl]
  have hSame : ∀ r : Reg64, r ≠ .r13 → r ≠ .rsi → r ≠ .rbx → r ≠ .r8 → rb6a.readReg64 r = rb1.readReg64 r := by
    intro r h13 hsi hbx hr8
    rw [show rb6a.readReg64 r = rb61.readReg64 r by rw [readReg64_setRFlags, readReg64_writeReg64_of_ne _ h13.symm],
        ← readReg64_of_agree0 hAg61, readReg64_setRFlags, readReg64_writeReg64_of_ne _ hsi.symm,
        ← readReg64_of_agree0 hAg59, readReg64_setRFlags,
        show rb52.readReg64 r = rb3c.readReg64 r by
          rw [readReg64_setRFlags, readReg64_writeReg64_of_ne _ hbx.symm,
              show rb4f.readReg64 r = rb4b.readReg64 r by rw [readReg64_writeReg64_of_ne _ hbx.symm],
              show rb4b.readReg64 r = rb46.readReg64 r by rw [readReg64_writeReg64_of_ne _ hbx.symm],
              show rb46.readReg64 r = rb42.readReg64 r by rw [readReg64_writeReg64_of_ne _ hr8.symm],
              show rb42.readReg64 r = rb3c.readReg64 r by rw [readReg64_writeReg64_of_ne _ hr8.symm]],
        ← readReg64_of_agree0 hAg3c, readReg64_setRFlags]
  refine reaches_done ?_
  refine X86.pure_sepConj_intro_left rfl ?_
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb6a)
  refine X86.pure_sepConj_intro_left ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ (by sep_perm)
  · rw [hSame .rsp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)]; exact hRsp
  · rw [hSame .rbp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)]; exact hRbp
  · rw [show rb6a.readReg64 .rsi = rb61.readReg64 .rsi by rw [readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide)],
        ← readReg64_of_agree0 hAg61, readReg64_setRFlags, readReg64_writeReg64_self]
  · rw [show rb6a.readReg64 .r8 = rb61.readReg64 .r8 by rw [readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide)],
        ← readReg64_of_agree0 hAg61, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
        ← readReg64_of_agree0 hAg59, readReg64_setRFlags,
        show rb52.readReg64 .r8 = 0xffffffff#64 by simp [rb52, rb4f, rb4b, rb46, r64_write_eq, readReg64_setRFlags]]; rfl
  · rw [hSame .r12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)]; exact hR12
  · rw [hSame .r14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)]; exact hR14
  · rw [show rb6a.rflags.df = rb61.rflags.df by simp [rb6a, rb67, rflags_df_setRFlags, rflags_df_writeReg64, computeSub_df],
        ← rflags_df_of_agree_af hAg61]; exact hDf59

public section

/-- Placement-generic proof of `core::fmt::Formatter::pad_integral` on the default-formatter
    fast path (`flags = 0x60000020`, `width = 0`, `is_nonnegative = true`, `prefix = ""`).
    Calls `write_prefix` and tail-jumps to `[outputVtable + 0x18]`. -/
theorem padIntegral_default_fnSpecAt {runCfg : RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (fmtPtr outputData outputVtable writeStrFn digitsPtr digitsLen : BitVec 64)
    (qVt : Dfrac) (P Q : X86.SepProp) (writeStrStackNeed : Nat)
    (hCodePad : ctx ⊢ CodeAtomLoaded padIntegralAtom pl)
    (hCodePref : ctx ⊢ CodeAtomLoaded writePrefixAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hWriteStr : FnSpecAt runCfg writeStrFn ctx
      (dynWriteStrOkFnSpec outputData digitsPtr digitsLen P Q writeStrStackNeed tls)) :
    FnSpecAt runCfg (pl.atomAddr padIntegralAtom.id) ctx
      (padIntegralDefaultFnSpec fmtPtr outputData outputVtable writeStrFn digitsPtr digitsLen
        qVt P Q writeStrStackNeed tls) := by
  intro rb0 retAddr cap hAlign hDf0 hCap
  dsimp only [padIntegralDefaultFnSpec] at hCap ⊢
  rw [Helpers.readCallConvArgs_sysv6]
  dsimp only
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (ctx ∗ ⌜rb0.readReg64 .rdi = fmtPtr ∧ (rb0.readReg64 .rsi).truncate 32 = 1#32 ∧
          rb0.readReg64 .rcx = 0#64 ∧ rb0.readReg64 .r8 = digitsPtr ∧ rb0.readReg64 .r9 = digitsLen⌝ ∗
          X86.stackBytes (rb0.readReg64 .rsp) cap ∗ defaultFormatterAt fmtPtr outputData outputVtable ∗
          X86.ptsToU64 (outputVtable + 0x18#64) qVt writeStrFn ∗ P ∗
          X86.regsOwn rb0 ∗ X86.retSlot (rb0.readReg64 .rsp) retAddr ∗
          tlsRes tls ∗ x86V4Arch.ditInv .erased)) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _
    (X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup ctx)) (X86.sepConj_mono_left _ hCodePad))) ?_
  refine X86.Reaches.mono_pre (by sep_perm) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (⌜rb0.readReg64 .rdi = fmtPtr ∧ (rb0.readReg64 .rsi).truncate 32 = 1#32 ∧
          rb0.readReg64 .rcx = 0#64 ∧ rb0.readReg64 .r8 = digitsPtr ∧ rb0.readReg64 .r9 = digitsLen⌝ ∗
          X86.stackBytes (rb0.readReg64 .rsp) cap ∗
          X86.codeAt (pl.atomAddr padIntegralAtom.id) slice ∗ ctx ∗
          defaultFormatterAt fmtPtr outputData outputVtable ∗
          X86.ptsToU64 (outputVtable + 0x18#64) qVt writeStrFn ∗ P ∗
          X86.regsOwn rb0 ∗ X86.retSlot (rb0.readReg64 .rsp) retAddr ∗
          tlsRes tls ∗ x86V4Arch.ditInv .erased)) ?_
  refine X86.reaches_pure_elim fun ⟨hRdi, hRsi, hRcx, hR8, hR9⟩ => ?_
  refine reaches_stackBytes_bounds fun hRspCap hCapLe64 => ?_
  have hCap176 : 176 ≤ cap := Nat.le_trans (Nat.le_max_left _ _) hCap
  have hCapWs : writeStrStackNeed ≤ cap := Nat.le_trans (Nat.le_max_right _ _) hCap
  let base := pl.atomAddr padIntegralAtom.id
  let rsp0 := rb0.readReg64 .rsp
  -- Carve 120 bytes: 32 + 8([rbp-0x50]) + 8([rbp-0x48]) + 24 + 6*8(saved regs)
  have hStackSplit : X86.stackBytes rsp0 cap =
      (X86.stackBytes (rsp0 - 120#64) (cap - 120) ∗
       X86.ptsToUninit (rsp0 - 120#64) 32 ∗
       X86.ptsToUninit (rsp0 - 88#64) 8 ∗ X86.ptsToUninit (rsp0 - 80#64) 8 ∗
       X86.ptsToUninit (rsp0 - 72#64) 24 ∗
       X86.ptsToUninit (rsp0 - 48#64) 8 ∗ X86.ptsToUninit (rsp0 - 40#64) 8 ∗
       X86.ptsToUninit (rsp0 - 32#64) 8 ∗ X86.ptsToUninit (rsp0 - 24#64) 8 ∗
       X86.ptsToUninit (rsp0 - 16#64) 8 ∗ X86.ptsToUninit (rsp0 - 8#64) 8) := by
    have h1 := X86.stackBytes_split_eq (rsp := rsp0) (cap := cap) (frame := 120) (by omega) hCapLe64
    have h2 := X86.ptsToUninit_add (addr := rsp0 - 120#64) (n := 32) (m := 88) (by decide)
    have h3 := X86.ptsToUninit_add (addr := rsp0 - 88#64) (n := 8) (m := 80) (by decide)
    have h4 := X86.ptsToUninit_add (addr := rsp0 - 80#64) (n := 8) (m := 72) (by decide)
    have h5 := X86.ptsToUninit_add (addr := rsp0 - 72#64) (n := 24) (m := 48) (by decide)
    have h6 := X86.ptsToUninit_add (addr := rsp0 - 48#64) (n := 8) (m := 40) (by decide)
    have h7 := X86.ptsToUninit_add (addr := rsp0 - 40#64) (n := 8) (m := 32) (by decide)
    have h8 := X86.ptsToUninit_add (addr := rsp0 - 32#64) (n := 8) (m := 24) (by decide)
    have h9 := X86.ptsToUninit_add (addr := rsp0 - 24#64) (n := 8) (m := 16) (by decide)
    have h10 := X86.ptsToUninit_add (addr := rsp0 - 16#64) (n := 8) (m := 8) (by decide)
    rw [bv64_sub_add, show (120#64 : BitVec 64) - 32#64 = 88#64 from rfl] at h2
    rw [bv64_sub_add, show (88#64 : BitVec 64) - 8#64 = 80#64 from rfl] at h3
    rw [bv64_sub_add, show (80#64 : BitVec 64) - 8#64 = 72#64 from rfl] at h4
    rw [bv64_sub_add, show (72#64 : BitVec 64) - 24#64 = 48#64 from rfl] at h5
    rw [bv64_sub_add, show (48#64 : BitVec 64) - 8#64 = 40#64 from rfl] at h6
    rw [bv64_sub_add, show (40#64 : BitVec 64) - 8#64 = 32#64 from rfl] at h7
    rw [bv64_sub_add, show (32#64 : BitVec 64) - 8#64 = 24#64 from rfl] at h8
    rw [bv64_sub_add, show (24#64 : BitVec 64) - 8#64 = 16#64 from rfl] at h9
    rw [bv64_sub_add, show (16#64 : BitVec 64) - 8#64 = 8#64 from rfl] at h10
    rw [h1, show (120 : Nat) = 32 + 88 from rfl, h2, show (88 : Nat) = 8 + 80 from rfl, h3,
      show (80 : Nat) = 8 + 72 from rfl, h4, show (72 : Nat) = 24 + 48 from rfl, h5,
      show (48 : Nat) = 8 + 40 from rfl, h6, show (40 : Nat) = 8 + 32 from rfl, h7,
      show (32 : Nat) = 8 + 24 from rfl, h8, show (24 : Nat) = 8 + 16 from rfl, h9,
      show (16 : Nat) = 8 + 8 from rfl, h10]
  have hFmtSplit : defaultFormatterAt fmtPtr outputData outputVtable =
      (X86.ptsToU64 fmtPtr .full outputData ∗
       X86.ptsToU64 (fmtPtr + 8#64) .full outputVtable ∗
       X86.ptsToU32 (fmtPtr + 16#64) .full 0x60000020#32 ∗
       X86.ptsTo (fmtPtr + 20#64) .full [0#8, 0#8] ∗
       X86.ptsTo (fmtPtr + 22#64) .full [0#8, 0#8]) := by
    dsimp only [defaultFormatterAt]
    rw [ptsToU64_defaultFlags_split (fmtPtr + 16#64)]
    rw [BitVec.add_assoc, show (16#64 : BitVec 64) + 4#64 = 20#64 from rfl,
        BitVec.add_assoc, show (16#64 : BitVec 64) + 6#64 = 22#64 from rfl]
  refine X86.Reaches.mono_pre (by rw [hStackSplit, hFmtSplit]; sep_perm) ?_
  -- Part 1a: 0x00..0x3a
  have hp1a := padIntegral_part1a_00_3a hreal hNoExt hRdi hRsi hRcx hR8 hR9 hDf0
  refine step_call_bind_frame_w5 (PFrame := ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv .erased ∗
      X86.ptsToU64 fmtPtr .full outputData ∗ X86.ptsToU64 (fmtPtr + 8#64) .full outputVtable ∗
      X86.ptsTo (fmtPtr + 20#64) .full [0#8, 0#8] ∗ X86.ptsTo (fmtPtr + 22#64) .full [0#8, 0#8] ∗
      X86.ptsToU64 (outputVtable + 0x18#64) qVt writeStrFn ∗ P ∗ X86.retSlot rsp0 retAddr ∗
      X86.stackBytes (rsp0 - 120#64) (cap - 120) ∗ X86.ptsToUninit (rsp0 - 120#64) 32 ∗
      X86.ptsToUninit (rsp0 - 88#64) 8 ∗ X86.ptsToUninit (rsp0 - 72#64) 24)
    (by sep_perm) hp1a fun rb1 => ?_
  refine X86.Reaches.mono_pre (by sep_perm) ?_
  refine X86.reaches_pure_elim fun ⟨hRsp1, hRbp1, hRax1, hRcx1, hRsi1, _, hR12_1, hR13_1, hR14_1, hR15_1, hDf1⟩ => ?_
  -- Part 1b: 0x3a..0x70
  have hp1b := padIntegral_part1b_3a_70 hreal hNoExt hRsp1 hRbp1 hRax1 hRcx1 hRsi1 hR12_1 hR13_1 hR14_1 hR15_1 hDf1
  refine step_call_bind_frame_w5 (PFrame := ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv .erased ∗
      X86.ptsToU64 fmtPtr .full outputData ∗ X86.ptsToU64 (fmtPtr + 8#64) .full outputVtable ∗
      X86.ptsToU32 (fmtPtr + 16#64) .full 0x60000020#32 ∗ X86.ptsTo (fmtPtr + 22#64) .full [0#8, 0#8] ∗
      X86.ptsToU64 (outputVtable + 0x18#64) qVt writeStrFn ∗ P ∗ X86.retSlot rsp0 retAddr ∗
      X86.stackBytes (rsp0 - 120#64) (cap - 120) ∗ X86.ptsToUninit (rsp0 - 120#64) 32 ∗
      X86.ptsToUninit (rsp0 - 72#64) 24 ∗
      X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
      X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r15) ∗
      X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .r14) ∗
      X86.ptsToU64 (rsp0 - 32#64) .full (rb0.readReg64 .r13) ∗
      X86.ptsToU64 (rsp0 - 40#64) .full (rb0.readReg64 .r12) ∗
      X86.ptsToU64 (rsp0 - 48#64) .full (rb0.readReg64 .rbx) ∗
      X86.ptsToU64 (rsp0 - 80#64) .full digitsPtr)
    (by sep_perm) hp1b fun rb2 => ?_
  refine X86.Reaches.mono_pre (by sep_perm) ?_
  refine X86.reaches_pure_elim fun ⟨hRsp2, hRbp2, hRsi2, hR8_2, hR12_2, hR14_2, hDf2⟩ => ?_
  -- Part 2: 0x70..0xb6 (arg setup, call write_prefix, check ok, tail-jmp write_str)
  have hSub : ∀ (off len : Nat) (sub : List (BitVec 8)),
      off + len ≤ padIntegralAtom.bytes.length →
      sliceHasNoReloc padIntegralAtom.relocs off len = true →
      (padIntegralAtom.bytes.drop off).take len = sub →
      X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 off) sub :=
    fun off len sub h hnr heq => codeAt_atom_noReloc_eq hreal hnr h heq
  -- 0x70: mov rbx, [r12]
  have s70 := step_mov_reg64_mem64 (cfg := runCfg) (pc := base + 0x70#64) (disp := 0#64)
    (bs := [0x49#8, 0x8b#8, 0x1c#8, 0x24#8]) (dst := .rbx) (base := .r12) (rb := rb2)
    (q := .full) (v := outputData) (hNoExt _) (by decide) (by decide) rfl
  rw [hR12_2, BitVec.add_zero] at s70
  refine step_bind_c (hSub 0x70 4 [0x49#8, 0x8b#8, 0x1c#8, 0x24#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) s70 (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0x70#64 : BitVec 64) + BitVec.ofNat 64 [0x49#8, 0x8b#8, 0x1c#8, 0x24#8].length = 0x74#64 from rfl]
  let rb74 := rb2.writeReg64 .rbx outputData
  -- 0x74: mov r15, [r12 + 8]
  have s74 := step_mov_reg64_mem64 (cfg := runCfg) (pc := base + 0x74#64) (disp := 8#64)
    (bs := [0x4d#8, 0x8b#8, 0x7c#8, 0x24#8, 0x08#8]) (dst := .r15) (base := .r12) (rb := rb74)
    (q := .full) (v := outputVtable) (hNoExt _) (by decide) (by decide) rfl
  rw [show rb74.readReg64 .r12 = fmtPtr by simp [rb74, r64_write_eq, hR12_2]] at s74
  refine step_bind_c (hSub 0x74 5 [0x4d#8, 0x8b#8, 0x7c#8, 0x24#8, 0x08#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) s74 (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0x74#64 : BitVec 64) + BitVec.ofNat 64 [0x4d#8, 0x8b#8, 0x7c#8, 0x24#8, 0x08#8].length = 0x79#64 from rfl]
  let rb79 := rb74.writeReg64 .r15 outputVtable
  -- 0x79..0x85: mov rcx,rsi; mov rdi,rbx; mov rsi,r15; mov edx,r8d; mov r8,[rbp-0x50]
  have s79 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x79#64) (bs := [0x48#8, 0x89#8, 0xf1#8])
    (dst := .rcx) (src := .rsi) (rb := rb79) (hNoExt _) (by decide) (by decide) rfl
  rw [show rb79.readReg64 .rsi = 0#64 by simp [rb79, rb74, r64_write_eq, hRsi2]] at s79
  refine step_bind_c (hSub 0x79 3 [0x48#8, 0x89#8, 0xf1#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) s79 (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0x79#64 : BitVec 64) + BitVec.ofNat 64 [0x48#8, 0x89#8, 0xf1#8].length = 0x7c#64 from rfl]
  let rb7c := rb79.writeReg64 .rcx 0#64
  have s7c := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x7c#64) (bs := [0x48#8, 0x89#8, 0xdf#8])
    (dst := .rdi) (src := .rbx) (rb := rb7c) (hNoExt _) (by decide) (by decide) rfl
  rw [show rb7c.readReg64 .rbx = outputData by simp [rb7c, rb79, rb74, r64_write_eq]] at s7c
  refine step_bind_c (hSub 0x7c 3 [0x48#8, 0x89#8, 0xdf#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) s7c (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0x7c#64 : BitVec 64) + BitVec.ofNat 64 [0x48#8, 0x89#8, 0xdf#8].length = 0x7f#64 from rfl]
  let rb7f := rb7c.writeReg64 .rdi outputData
  have s7f := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x7f#64) (bs := [0x4c#8, 0x89#8, 0xfe#8])
    (dst := .rsi) (src := .r15) (rb := rb7f) (hNoExt _) (by decide) (by decide) rfl
  rw [show rb7f.readReg64 .r15 = outputVtable by simp [rb7f, rb7c, rb79, r64_write_eq]] at s7f
  refine step_bind_c (hSub 0x7f 3 [0x4c#8, 0x89#8, 0xfe#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) s7f (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0x7f#64 : BitVec 64) + BitVec.ofNat 64 [0x4c#8, 0x89#8, 0xfe#8].length = 0x82#64 from rfl]
  let rb82 := rb7f.writeReg64 .rsi outputVtable
  have s82 := step_mov_reg32_reg32 (cfg := runCfg) (pc := base + 0x82#64) (bs := [0x44#8, 0x89#8, 0xc2#8])
    (dst := .rdx) (src := .r8) (rb := rb82) (hNoExt _) (by decide) (by decide) rfl
  rw [show (rb82.readReg64 .r8).truncate 32 = 0xffffffff#32 by
    rw [show rb82.readReg64 .r8 = rb2.readReg64 .r8 by simp [rb82, rb7f, rb7c, rb79, rb74, r64_write_eq]]; exact hR8_2] at s82
  refine step_bind_c (hSub 0x82 3 [0x44#8, 0x89#8, 0xc2#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) s82 (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0x82#64 : BitVec 64) + BitVec.ofNat 64 [0x44#8, 0x89#8, 0xc2#8].length = 0x85#64 from rfl]
  let rb85 := rb82.writeReg64 .rdx 0xffffffff#64
  have s85 := step_mov_reg64_mem64 (cfg := runCfg) (pc := base + 0x85#64) (disp := 0xffffffffffffffb0#64)
    (bs := [0x4c#8, 0x8b#8, 0x45#8, 0xb0#8]) (dst := .r8) (base := .rbp) (rb := rb85)
    (q := .full) (v := 0#64) (hNoExt _) (by decide) (by decide) rfl
  rw [show rb85.readReg64 .rbp + 0xffffffffffffffb0#64 = rsp0 - 88#64 by
        have hrbp : rb85.readReg64 .rbp = rsp0 - 8#64 := by
          simp [rb85, rb82, rb7f, rb7c, rb79, rb74, r64_write_eq, hRbp2, rsp0]
        rw [hrbp]; bv_omega] at s85
  refine step_bind_c (hSub 0x85 4 [0x4c#8, 0x8b#8, 0x45#8, 0xb0#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) s85 (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0x85#64 : BitVec 64) + BitVec.ofNat 64 [0x4c#8, 0x8b#8, 0x45#8, 0xb0#8].length = 0x89#64 from rfl]
  let rb89 := rb85.writeReg64 .r8 0#64
  -- 0x89: call write_prefix (plt32 at 0x8a)
  have hPc32 := codeAt_pc32_bytes hreal padIntegral_reloc_8a_mem (Or.inr rfl) padIntegral_reloc_8a_notTls
    (off := 0x89) (len := 5) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (Or.inl rfl)
  obtain ⟨hwLen, hTgt89, hCode89⟩ := hPc32
  have hw4 : ∃ b0 b1 b2 b3, (slice.drop 0x8a).take 4 = [b0, b1, b2, b3] := by
    match h : (slice.drop 0x8a).take 4, hwLen with
    | [b0, b1, b2, b3], _ => exact ⟨b0, b1, b2, b3, rfl⟩
  obtain ⟨b0, b1, b2, b3, hwEq⟩ := hw4
  rw [hwEq] at hTgt89 hCode89
  have hPre89 : (padIntegralAtom.bytes.drop 0x89).take (0x8a - 0x89) = [0xe8#8] := by decide +kernel
  have hSuf89 : (padIntegralAtom.bytes.drop (0x8a + 4)).take (0x89 + 5 - (0x8a + 4)) = [] := by decide +kernel
  rw [hPre89, hSuf89, List.append_nil, List.cons_append, List.nil_append] at hCode89
  have hLen5 : ([0xe8#8, b0, b1, b2, b3] : List (BitVec 8)).length = 5 := rfl
  have hCallTgt : base + 0x89#64 + BitVec.ofNat 64 ([0xe8#8, b0, b1, b2, b3] : List (BitVec 8)).length +
      (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 = pl.atomAddr writePrefixAtom.id := by
    rw [hLen5, BitVec.add_assoc base 0x89#64 5#64, show (0x89#64 : BitVec 64) + 5#64 = 0x8e#64 from rfl]
    simpa [base, X86.ObjLink.LinkPlacement.codeTargetBase, X86.ObjLink.LinkPlacement.targetBase,
      X86.ObjLink.LinkPlacement.isUndefWeakTarget] using hTgt89
  have hRsp89 : rb89.readReg64 .rsp = rsp0 - 120#64 := by
    simp [rb89, rb85, rb82, rb7f, rb7c, rb79, rb74, r64_write_eq, hRsp2, rsp0]
  have hRspGe176 : 176 ≤ rsp0.toNat := by dsimp only [rsp0]; omega
  have hAlign89 : X86.rspAligned16 (rb89.readReg64 .rsp) := by
    rw [hRsp89, show rsp0 - 120#64 = (rsp0 - 8#64) - 112#64 by bv_omega]
    have h8 : X86.rspAligned16 (rsp0 - 8#64) := rspAlignedEntry_sub8_aligned16 hAlign (by omega)
    exact rspAligned16_sub_aligned16 h8 (by decide) (by rw [bv64_toNat_sub_of_le (by omega)]; omega)
  have hPrefSpec := padIntegralWritePrefix_fast_fnSpecAt (runCfg := runCfg) (tls := tls)
    outputData outputVtable hCodePref hNoExt
  have hCall89 := FnSpecAt.call_rel
    (pc := base + 0x89#64) (disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64)
    (bs := [0xe8#8, b0, b1, b2, b3])
    (fnSpec := padIntegralWritePrefixFastFnSpec outputData outputVtable tls)
    (rb := rb89) (cap := cap - 120)
    (hNoExt _) (by simp) (by simp) (decode_call_rel32 b0 b1 b2 b3)
    (by dsimp only [padIntegralWritePrefixFastFnSpec, sysv6Cc, mkX86Cc]; simp)
    hAlign89 (by rw [hRsp89, bv64_toNat_sub_of_le (by omega)]; omega)
    (by simpa [rb89, rb85, rb82, rb7f, rb7c, rb79, rb74, rflags_df_writeReg64] using hDf2)
    (by change 48 + 8 ≤ cap - 120; omega)
    (by rw [hCallTgt]; exact hPrefSpec)
  dsimp only [padIntegralWritePrefixFastFnSpec] at hCall89
  rw [hLen5, hRsp89, BitVec.add_assoc, show (0x89#64 : BitVec 64) + BitVec.ofNat 64 5 = 0x8e#64 from rfl] at hCall89
  refine step_call_bind_frame_w5 (PFrame := X86.codeAt base slice ∗ ctx ∗
      tlsRes tls ∗ x86V4Arch.ditInv .erased ∗
      X86.ptsToU64 fmtPtr .full outputData ∗ X86.ptsToU64 (fmtPtr + 8#64) .full outputVtable ∗
      X86.ptsToU32 (fmtPtr + 16#64) .full 0x60000020#32 ∗
      X86.ptsTo (fmtPtr + 20#64) .full [0#8, 0#8] ∗ X86.ptsTo (fmtPtr + 22#64) .full [0#8, 0#8] ∗
      X86.ptsToU64 (outputVtable + 0x18#64) qVt writeStrFn ∗ P ∗ X86.retSlot rsp0 retAddr ∗
      X86.ptsToUninit (rsp0 - 120#64) 32 ∗ X86.ptsToUninit (rsp0 - 72#64) 24 ∗
      X86.ptsToU64 (rsp0 - 88#64) .full 0#64 ∗ X86.ptsToU64 (rsp0 - 80#64) .full digitsPtr ∗
      X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
      X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r15) ∗
      X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .r14) ∗
      X86.ptsToU64 (rsp0 - 32#64) .full (rb0.readReg64 .r13) ∗
      X86.ptsToU64 (rsp0 - 40#64) .full (rb0.readReg64 .r12) ∗
      X86.ptsToU64 (rsp0 - 48#64) .full (rb0.readReg64 .rbx))
    (by
      refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.Entails.of_eq (X86.pers_dup _))) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ hCode89)) ?_
      refine X86.Entails.trans (X86.pure_sepConj_intro_left (φ :=
          rb89.readReg64 .rdi = outputData ∧ rb89.readReg64 .rsi = outputVtable ∧
          (rb89.readReg64 .rdx).truncate 32 = 0xffffffff#32 ∧ rb89.readReg64 .rcx = 0#64)
        ⟨by simp [rb89, rb85, rb82, rb7f, r64_write_eq],
         by simp [rb89, rb85, rb82, r64_write_eq],
         by simp [rb89, rb85, r64_write_eq],
         by simp [rb89, rb85, rb82, rb7f, rb7c, r64_write_eq]⟩ X86.Entails.rfl) ?_
      rw [Helpers.readCallConvArgs_sysv6]; dsimp only
      refine X86.Entails.trans (by sep_perm : _ ⊢ (ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv .erased ∗ _)) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.Entails.of_eq (X86.pers_dup ctx))) ?_
      refine X86.Entails.trans (by sep_perm : _ ⊢ (tlsRes tls ∗ _)) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.Entails.of_eq (X86.pers_dup (tlsRes tls)))) ?_
      have hDitDup : x86V4Arch.ditInv .erased = (x86V4Arch.ditInv .erased ∗ x86V4Arch.ditInv .erased) := by
        change X86.emp = (X86.emp ∗ X86.emp); simp
      refine X86.Entails.trans (by sep_perm : _ ⊢ (x86V4Arch.ditInv .erased ∗ _)) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.Entails.of_eq hDitDup)) ?_
      sep_perm)
    hCall89 fun rb3 => ?_
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (⌜rb3.readReg64 .rsp = rsp0 - 120#64 ∧
          SysvPreserved sysv6Cc (rb89.writeReg64 .rsp (rsp0 - 120#64 - 8#64)) rb3⌝ ∗
         ⌜readCallConvRets sysv6Cc rb3 = [Val.int .w64 0#64]⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun ⟨hRsp3, hPres3⟩ => ?_
  refine X86.reaches_pure_elim fun hRet3 => ?_
  rw [Helpers.readCallConvRets_sysv6] at hRet3
  have hRax3 : rb3.readReg64 .rax = 0#64 := by
    have := List.cons.inj hRet3
    injection this.1
  have hRbp3 : rb3.readReg64 .rbp = rsp0 - 8#64 := by
    have := hPres3.2.2 (.gpr .rbp) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs]); dsimp only [x86LocEnv] at this
    have h := (Val.int.inj this).2; rw [eq_of_heq h]; simp [rb89, rb85, rb82, rb7f, rb7c, rb79, rb74, r64_write_eq, hRbp2, rsp0]
  have hRbx3 : rb3.readReg64 .rbx = outputData := by
    have := hPres3.2.2 (.gpr .rbx) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs]); dsimp only [x86LocEnv] at this
    have h := (Val.int.inj this).2; rw [eq_of_heq h]; simp [rb89, rb85, rb82, rb7f, rb7c, rb79, rb74, r64_write_eq]
  have hR14_3 : rb3.readReg64 .r14 = digitsLen := by
    have := hPres3.2.2 (.gpr .r14) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs]); dsimp only [x86LocEnv] at this
    have h := (Val.int.inj this).2; rw [eq_of_heq h]; simp [rb89, rb85, rb82, rb7f, rb7c, rb79, rb74, r64_write_eq, hR14_2]
  have hR15_3 : rb3.readReg64 .r15 = outputVtable := by
    have := hPres3.2.2 (.gpr .r15) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs]); dsimp only [x86LocEnv] at this
    have h := (Val.int.inj this).2; rw [eq_of_heq h]; simp [rb89, rb85, rb82, rb7f, rb7c, rb79, r64_write_eq]
  have hDf3 : rb3.rflags.df = false := by
    rw [hPres3.2.1]; simpa [rb89, rb85, rb82, rb7f, rb7c, rb79, rb74, rflags_df_writeReg64] using hDf2
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.codeAt base slice ∗ _)) ?_
  -- 0x8e..0x94: mov ecx,eax; mov al,1; test cl,cl; jne 0x4e2 (not taken)
  have s8e := step_mov_reg32_reg32 (cfg := runCfg) (pc := base + 0x8e#64) (bs := [0x89#8, 0xc1#8])
    (dst := .rcx) (src := .rax) (rb := rb3) (hNoExt _) (by decide) (by decide) rfl
  rw [hRax3] at s8e
  refine step_bind_c (hSub 0x8e 2 [0x89#8, 0xc1#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) s8e (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0x8e#64 : BitVec 64) + BitVec.ofNat 64 [0x89#8, 0xc1#8].length = 0x90#64 from rfl]
  let rb90 := rb3.writeReg64 .rcx 0#64
  have s90 := step_mov_reg8_imm (cfg := runCfg) (pc := base + 0x90#64) (imm := 1#64)
    (bs := [0xb0#8, 0x01#8]) (dst := .al) (rb := rb90) (hNoExt _) (by decide) (by decide) rfl
  refine step_bind_c (hSub 0x90 2 [0xb0#8, 0x01#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) s90 (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0x90#64 : BitVec 64) + BitVec.ofNat 64 [0xb0#8, 0x01#8].length = 0x92#64 from rfl]
  let rb92 := rb90.writeReg8 .al 1#8
  have s92 := step_test_reg8_reg8 (cfg := runCfg) (pc := base + 0x92#64) (bs := [0x84#8, 0xc9#8])
    (r1 := .cl) (r2 := .cl) (rb := rb92) (hNoExt _) (by decide) (by decide) rfl
  refine step_bind_exists_pure_c (hSub 0x92 2 [0x84#8, 0xc9#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) s92 (by sep_perm) fun rb94 hAg94 => ?_
  rw [BitVec.add_assoc, show (0x92#64 : BitVec 64) + BitVec.ofNat 64 [0x84#8, 0xc9#8].length = 0x94#64 from rfl]
  have hCl92 : rb92.readReg8 .cl = 0#8 := by
    change (rb92.readReg64 .rcx).truncate 8 = 0#8
    rw [show rb92.readReg64 .rcx = 0#64 by
      rw [readReg64_writeReg8_al_ne _ _ (by decide), readReg64_writeReg64_self]]
    rfl
  have hZf94 : rb94.rflags.zf = true := by
    rw [← rflags_zf_of_agree_af hAg94, hCl92]
    exact computeLogicFlags_b8_zero_zf rb92.rflags.df
  have hDf94 : rb94.rflags.df = false := by
    rw [← rflags_df_of_agree_af hAg94, rflags_df_setRFlags, computeLogicFlags_df]
    exact hDf3
  have s94 := step_jcc_rel (cfg := runCfg) (pc := base + 0x94#64)
    (bs := [0x0f#8, 0x85#8, 0x48#8, 0x04#8, 0x00#8, 0x00#8]) (cc := .ne) (disp := 0x448#64) (rb := rb94)
    (hNoExt _) (by decide) (by decide) rfl
  refine step_bind_c (hSub 0x94 6 [0x0f#8, 0x85#8, 0x48#8, 0x04#8, 0x00#8, 0x00#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) s94 (by sep_perm) ?_
  rw [show X86.evalCond .ne rb94.rflags = false by simp [X86.evalCond, hZf94]]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [BitVec.add_assoc, show (0x94#64 : BitVec 64) + BitVec.ofNat 64 [0x0f#8, 0x85#8, 0x48#8, 0x04#8, 0x00#8, 0x00#8].length = 0x9a#64 from rfl]
  have hReg94 : ∀ r : Reg64, r ≠ .rax → r ≠ .rcx → rb94.readReg64 r = rb3.readReg64 r := by
    intro r hra hrc
    rw [← readReg64_of_agree0 hAg94, readReg64_setRFlags,
        readReg64_writeReg8_al_ne _ _ hra, readReg64_writeReg64_of_ne _ hrc.symm]
  -- 0x9a..0xa8: mov rax,[r15+0x18]; mov rdi,rbx; mov rsi,[rbp-0x48]; mov rdx,r14; add rsp,0x48
  have s9a := step_mov_reg64_mem64 (cfg := runCfg) (pc := base + 0x9a#64) (disp := 0x18#64)
    (bs := [0x49#8, 0x8b#8, 0x47#8, 0x18#8]) (dst := .rax) (base := .r15) (rb := rb94)
    (q := qVt) (v := writeStrFn) (hNoExt _) (by decide) (by decide) rfl
  rw [hReg94 .r15 (by decide) (by decide), hR15_3] at s9a
  refine step_bind_c (hSub 0x9a 4 [0x49#8, 0x8b#8, 0x47#8, 0x18#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) s9a (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0x9a#64 : BitVec 64) + BitVec.ofNat 64 [0x49#8, 0x8b#8, 0x47#8, 0x18#8].length = 0x9e#64 from rfl]
  let rb9e := rb94.writeReg64 .rax writeStrFn
  have s9e := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x9e#64) (bs := [0x48#8, 0x89#8, 0xdf#8])
    (dst := .rdi) (src := .rbx) (rb := rb9e) (hNoExt _) (by decide) (by decide) rfl
  rw [show rb9e.readReg64 .rbx = outputData by rw [readReg64_writeReg64_of_ne _ (by decide), hReg94 .rbx (by decide) (by decide), hRbx3]] at s9e
  refine step_bind_c (hSub 0x9e 3 [0x48#8, 0x89#8, 0xdf#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) s9e (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0x9e#64 : BitVec 64) + BitVec.ofNat 64 [0x48#8, 0x89#8, 0xdf#8].length = 0xa1#64 from rfl]
  let rba1 := rb9e.writeReg64 .rdi outputData
  have sa1 := step_mov_reg64_mem64 (cfg := runCfg) (pc := base + 0xa1#64) (disp := 0xffffffffffffffb8#64)
    (bs := [0x48#8, 0x8b#8, 0x75#8, 0xb8#8]) (dst := .rsi) (base := .rbp) (rb := rba1)
    (q := .full) (v := digitsPtr) (hNoExt _) (by decide) (by decide) rfl
  rw [show rba1.readReg64 .rbp + 0xffffffffffffffb8#64 = rsp0 - 80#64 by
        rw [show rba1.readReg64 .rbp = rsp0 - 8#64 by
              rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
                  hReg94 .rbp (by decide) (by decide), hRbp3]]
        bv_omega] at sa1
  refine step_bind_c (hSub 0xa1 4 [0x48#8, 0x8b#8, 0x75#8, 0xb8#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) sa1 (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0xa1#64 : BitVec 64) + BitVec.ofNat 64 [0x48#8, 0x8b#8, 0x75#8, 0xb8#8].length = 0xa5#64 from rfl]
  let rba5 := rba1.writeReg64 .rsi digitsPtr
  have sa5 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0xa5#64) (bs := [0x4c#8, 0x89#8, 0xf2#8])
    (dst := .rdx) (src := .r14) (rb := rba5) (hNoExt _) (by decide) (by decide) rfl
  rw [show rba5.readReg64 .r14 = digitsLen by
        rw [show rba5.readReg64 .r14 = rb94.readReg64 .r14 by simp [rba5, rba1, rb9e, r64_write_eq],
            hReg94 .r14 (by decide) (by decide), hR14_3]] at sa5
  refine step_bind_c (hSub 0xa5 3 [0x4c#8, 0x89#8, 0xf2#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) sa5 (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0xa5#64 : BitVec 64) + BitVec.ofNat 64 [0x4c#8, 0x89#8, 0xf2#8].length = 0xa8#64 from rfl]
  let rba8 := rba5.writeReg64 .rdx digitsLen
  have hRspA8 : rba8.readReg64 .rsp = rsp0 - 120#64 := by
    rw [show rba8.readReg64 .rsp = rb94.readReg64 .rsp by simp [rba8, rba5, rba1, rb9e, r64_write_eq],
        hReg94 .rsp (by decide) (by decide), hRsp3]
  have sa8 := step_add_reg64_imm (cfg := runCfg) (pc := base + 0xa8#64) (imm := 0x48#64)
    (bs := [0x48#8, 0x83#8, 0xc4#8, 0x48#8]) (r := .rsp) (rb := rba8) (hNoExt _) (by decide) (by decide) rfl
  rw [hRspA8, bv64_sub_add, show (120#64 : BitVec 64) - 0x48#64 = 48#64 from rfl] at sa8
  refine step_bind_c (hSub 0xa8 4 [0x48#8, 0x83#8, 0xc4#8, 0x48#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) sa8 (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0xa8#64 : BitVec 64) + BitVec.ofNat 64 [0x48#8, 0x83#8, 0xc4#8, 0x48#8].length = 0xac#64 from rfl]
  let rbac := (rba8.writeReg64 .rsp (rsp0 - 48#64)).setRFlags
    (computeAdd .Q64 (rsp0 - 120#64) 0x48#64 false rba8.rflags.df).2
  -- 0xac..0xb5: pop rbx, r12, r13, r14, r15, rbp
  have sac := step_pop_reg64 (cfg := runCfg) (pc := base + 0xac#64) (bs := [0x5b#8])
    (dst := .rbx) (rb := rbac) (q := .full) (v := rb0.readReg64 .rbx) (hNoExt _) (by decide) (by decide) rfl
  rw [show rbac.readReg64 .rsp = rsp0 - 48#64 by simp [rbac, readReg64_setRFlags, r64_write_eq]] at sac
  refine step_bind_c (hSub 0xac 1 [0x5b#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) sac (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0xac#64 : BitVec 64) + BitVec.ofNat 64 [0x5b#8].length = 0xad#64 from rfl]
  let rbad := (rbac.writeReg64 .rsp (rsp0 - 40#64)).writeReg64 .rbx (rb0.readReg64 .rbx)
  rw [show (rbac.writeReg64 .rsp (rsp0 - 48#64 + 8#64)).writeReg64 .rbx (rb0.readReg64 .rbx) = rbad by rw [bv64_sub_add]; rfl]
  have sad := step_pop_reg64 (cfg := runCfg) (pc := base + 0xad#64) (bs := [0x41#8, 0x5c#8])
    (dst := .r12) (rb := rbad) (q := .full) (v := rb0.readReg64 .r12) (hNoExt _) (by decide) (by decide) rfl
  rw [show rbad.readReg64 .rsp = rsp0 - 40#64 by simp [rbad, r64_write_eq]] at sad
  refine step_bind_c (hSub 0xad 2 [0x41#8, 0x5c#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) sad (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0xad#64 : BitVec 64) + BitVec.ofNat 64 [0x41#8, 0x5c#8].length = 0xaf#64 from rfl]
  let rbaf := (rbad.writeReg64 .rsp (rsp0 - 32#64)).writeReg64 .r12 (rb0.readReg64 .r12)
  rw [show (rbad.writeReg64 .rsp (rsp0 - 40#64 + 8#64)).writeReg64 .r12 (rb0.readReg64 .r12) = rbaf by rw [bv64_sub_add]; rfl]
  have saf := step_pop_reg64 (cfg := runCfg) (pc := base + 0xaf#64) (bs := [0x41#8, 0x5d#8])
    (dst := .r13) (rb := rbaf) (q := .full) (v := rb0.readReg64 .r13) (hNoExt _) (by decide) (by decide) rfl
  rw [show rbaf.readReg64 .rsp = rsp0 - 32#64 by simp [rbaf, r64_write_eq]] at saf
  refine step_bind_c (hSub 0xaf 2 [0x41#8, 0x5d#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) saf (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0xaf#64 : BitVec 64) + BitVec.ofNat 64 [0x41#8, 0x5d#8].length = 0xb1#64 from rfl]
  let rbb1 := (rbaf.writeReg64 .rsp (rsp0 - 24#64)).writeReg64 .r13 (rb0.readReg64 .r13)
  rw [show (rbaf.writeReg64 .rsp (rsp0 - 32#64 + 8#64)).writeReg64 .r13 (rb0.readReg64 .r13) = rbb1 by rw [bv64_sub_add]; rfl]
  have sb1 := step_pop_reg64 (cfg := runCfg) (pc := base + 0xb1#64) (bs := [0x41#8, 0x5e#8])
    (dst := .r14) (rb := rbb1) (q := .full) (v := rb0.readReg64 .r14) (hNoExt _) (by decide) (by decide) rfl
  rw [show rbb1.readReg64 .rsp = rsp0 - 24#64 by simp [rbb1, r64_write_eq]] at sb1
  refine step_bind_c (hSub 0xb1 2 [0x41#8, 0x5e#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) sb1 (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0xb1#64 : BitVec 64) + BitVec.ofNat 64 [0x41#8, 0x5e#8].length = 0xb3#64 from rfl]
  let rbb3 := (rbb1.writeReg64 .rsp (rsp0 - 16#64)).writeReg64 .r14 (rb0.readReg64 .r14)
  rw [show (rbb1.writeReg64 .rsp (rsp0 - 24#64 + 8#64)).writeReg64 .r14 (rb0.readReg64 .r14) = rbb3 by rw [bv64_sub_add]; rfl]
  have sb3 := step_pop_reg64 (cfg := runCfg) (pc := base + 0xb3#64) (bs := [0x41#8, 0x5f#8])
    (dst := .r15) (rb := rbb3) (q := .full) (v := rb0.readReg64 .r15) (hNoExt _) (by decide) (by decide) rfl
  rw [show rbb3.readReg64 .rsp = rsp0 - 16#64 by simp [rbb3, r64_write_eq]] at sb3
  refine step_bind_c (hSub 0xb3 2 [0x41#8, 0x5f#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) sb3 (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0xb3#64 : BitVec 64) + BitVec.ofNat 64 [0x41#8, 0x5f#8].length = 0xb5#64 from rfl]
  let rbb5 := (rbb3.writeReg64 .rsp (rsp0 - 8#64)).writeReg64 .r15 (rb0.readReg64 .r15)
  rw [show (rbb3.writeReg64 .rsp (rsp0 - 16#64 + 8#64)).writeReg64 .r15 (rb0.readReg64 .r15) = rbb5 by rw [bv64_sub_add]; rfl]
  have sb5 := step_pop_reg64 (cfg := runCfg) (pc := base + 0xb5#64) (bs := [0x5d#8])
    (dst := .rbp) (rb := rbb5) (q := .full) (v := rb0.readReg64 .rbp) (hNoExt _) (by decide) (by decide) rfl
  rw [show rbb5.readReg64 .rsp = rsp0 - 8#64 by simp [rbb5, r64_write_eq]] at sb5
  refine step_bind_c (hSub 0xb5 1 [0x5d#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) sb5 (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0xb5#64 : BitVec 64) + BitVec.ofNat 64 [0x5d#8].length = 0xb6#64 from rfl]
  let rbTail := (rbb5.writeReg64 .rsp rsp0).writeReg64 .rbp (rb0.readReg64 .rbp)
  rw [show (rbb5.writeReg64 .rsp (rsp0 - 8#64 + 8#64)).writeReg64 .rbp (rb0.readReg64 .rbp) = rbTail by rw [bv64_sub_add_self]]
  -- 0xb6: jmp rax (tail-call to writeStrFn)
  have sb6 := step_jmp_reg64 (cfg := runCfg) (pc := base + 0xb6#64) (bs := [0xff#8, 0xe0#8])
    (r := .rax) (rb := rbTail) (hNoExt _) (by decide) (by decide) rfl
  have hRaxTail : rbTail.readReg64 .rax = writeStrFn := by
    simp [rbTail, rbb5, rbb3, rbb1, rbaf, rbad, rbac, rba8, rba5, rba1, rb9e, readReg64_setRFlags, r64_write_eq]
  rw [hRaxTail] at sb6
  refine step_bind_c (hSub 0xb6 2 [0xff#8, 0xe0#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) sb6 (by sep_perm) ?_
  -- Reclaim 120-byte frame back into X86.stackBytes rsp0 cap
  have hReclaim :
      (X86.ptsToU64 (rsp0 - 88#64) .full 0#64 ∗ X86.ptsToU64 (rsp0 - 80#64) .full digitsPtr ∗
       X86.ptsToU64 (rsp0 - 48#64) .full (rb0.readReg64 .rbx) ∗
       X86.ptsToU64 (rsp0 - 40#64) .full (rb0.readReg64 .r12) ∗
       X86.ptsToU64 (rsp0 - 32#64) .full (rb0.readReg64 .r13) ∗
       X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .r14) ∗
       X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r15) ∗
       X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
       X86.ptsToUninit (rsp0 - 120#64) 32 ∗ X86.ptsToUninit (rsp0 - 72#64) 24 ∗
       X86.stackBytes (rsp0 - 120#64) (cap - 120)) ⊢ |==> X86.stackBytes rsp0 cap := by
    refine bupd_ptsToU64_head_sfc ?_
    refine X86.Entails.trans (by sep_perm : _ ⊢ X86.ptsToU64 (rsp0 - 80#64) .full digitsPtr ∗ _) (bupd_ptsToU64_head_sfc ?_)
    refine X86.Entails.trans (by sep_perm : _ ⊢ X86.ptsToU64 (rsp0 - 48#64) .full (rb0.readReg64 .rbx) ∗ _) (bupd_ptsToU64_head_sfc ?_)
    refine X86.Entails.trans (by sep_perm : _ ⊢ X86.ptsToU64 (rsp0 - 40#64) .full (rb0.readReg64 .r12) ∗ _) (bupd_ptsToU64_head_sfc ?_)
    refine X86.Entails.trans (by sep_perm : _ ⊢ X86.ptsToU64 (rsp0 - 32#64) .full (rb0.readReg64 .r13) ∗ _) (bupd_ptsToU64_head_sfc ?_)
    refine X86.Entails.trans (by sep_perm : _ ⊢ X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .r14) ∗ _) (bupd_ptsToU64_head_sfc ?_)
    refine X86.Entails.trans (by sep_perm : _ ⊢ X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r15) ∗ _) (bupd_ptsToU64_head_sfc ?_)
    refine X86.Entails.trans (by sep_perm : _ ⊢ X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗ _) (bupd_ptsToU64_head_sfc ?_)
    exact X86.Entails.trans (by rw [hStackSplit]; sep_perm) (X86.bupd_intro _)
  refine X86.Reaches.bupd_left
    (X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.ptsToU64 (rsp0 - 88#64) .full 0#64 ∗ X86.ptsToU64 (rsp0 - 80#64) .full digitsPtr ∗
            X86.ptsToU64 (rsp0 - 48#64) .full (rb0.readReg64 .rbx) ∗
            X86.ptsToU64 (rsp0 - 40#64) .full (rb0.readReg64 .r12) ∗
            X86.ptsToU64 (rsp0 - 32#64) .full (rb0.readReg64 .r13) ∗
            X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .r14) ∗
            X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r15) ∗
            X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
            X86.ptsToUninit (rsp0 - 120#64) 32 ∗ X86.ptsToUninit (rsp0 - 72#64) 24 ∗
            X86.stackBytes (rsp0 - 120#64) (cap - 120)) ∗
           (X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv .erased ∗
            X86.ptsToU64 fmtPtr .full outputData ∗ X86.ptsToU64 (fmtPtr + 8#64) .full outputVtable ∗
            X86.ptsToU32 (fmtPtr + 16#64) .full 0x60000020#32 ∗
            X86.ptsTo (fmtPtr + 20#64) .full [0#8, 0#8] ∗ X86.ptsTo (fmtPtr + 22#64) .full [0#8, 0#8] ∗
            X86.ptsToU64 (outputVtable + 0x18#64) qVt writeStrFn ∗ P ∗
            X86.regsOwn rbTail ∗ X86.retSlot rsp0 retAddr)))
      (X86.Entails.trans (X86.sepConj_mono_left _ hReclaim) (X86.bupd_frame_r _ _))) ?_
  -- Invoke tail-callee hWriteStr at writeStrFn with full stackBytes rsp0 cap
  have hRspTail : rbTail.readReg64 .rsp = rsp0 := by simp [rbTail, r64_write_eq]
  have hDfTail : rbTail.rflags.df = false := by
    simp only [rbTail, rbb5, rbb3, rbb1, rbaf, rbad, rbac, rflags_df_writeReg64, rflags_df_setRFlags,
      computeAdd_df, rba8, rba5, rba1, rb9e]
    exact hDf94
  have hTailCall := hWriteStr rbTail retAddr cap (by rw [hRspTail]; exact hAlign) hDfTail hCapWs
  dsimp only [dynWriteStrOkFnSpec] at hTailCall
  rw [Helpers.readCallConvArgs_sysv6, hRspTail] at hTailCall
  dsimp only at hTailCall
  have hFrame := X86.Reaches.frame
    (X86.codeAt base slice ∗ defaultFormatterAt fmtPtr outputData outputVtable ∗
     X86.ptsToU64 (outputVtable + 0x18#64) qVt writeStrFn) hTailCall
  refine X86.Reaches.conseq ?_ (fun pc' => ?_) hFrame
  · refine X86.Entails.trans (by rw [hFmtSplit]; sep_perm :
      _ ⊢ ((ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv .erased ∗ X86.regsOwn rbTail ∗
            X86.retSlot rsp0 retAddr ∗ X86.stackBytes rsp0 cap ∗ P) ∗
           (X86.codeAt base slice ∗ defaultFormatterAt fmtPtr outputData outputVtable ∗
            X86.ptsToU64 (outputVtable + 0x18#64) qVt writeStrFn))) ?_
    refine X86.sepConj_mono_left _ ?_
    refine X86.Entails.trans (X86.pure_sepConj_intro_left (φ :=
        rbTail.readReg64 .rdi = outputData ∧ rbTail.readReg64 .rsi = digitsPtr ∧ rbTail.readReg64 .rdx = digitsLen)
      ⟨by simp [rbTail, rbb5, rbb3, rbb1, rbaf, rbad, rbac, rba8, rba5, rba1, readReg64_setRFlags, r64_write_eq],
       by simp [rbTail, rbb5, rbb3, rbb1, rbaf, rbad, rbac, rba8, rba5, readReg64_setRFlags, r64_write_eq],
       by simp [rbTail, rbb5, rbb3, rbb1, rbaf, rbad, rbac, rba8, readReg64_setRFlags, r64_write_eq]⟩
      X86.Entails.rfl) (by sep_perm)
  · refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) ?_
    refine X86.pure_sepConj_elim_left fun hpc => X86.pure_sepConj_intro_left hpc ?_
    rw [X86.sepExists_sepConj_left]
    refine X86.sepExists_elim fun rbOut => X86.Entails.trans ?_ (X86.sepExists_intro _ rbOut)
    refine X86.Entails.trans (by sep_perm : _ ⊢ ⌜SysvPreserved sysv6Cc rbTail rbOut⌝ ∗ _) ?_
    refine X86.pure_sepConj_elim_left fun hPresOut => ?_
    refine X86.pure_sepConj_intro_left (sysvPreserved_of_same_entry hRspTail (by rw [hDfTail, hDf0])
      (by simp [rbTail, rbb5, rbb3, rbb1, rbaf, rbad, r64_write_eq])
      (by simp [rbTail, r64_write_eq])
      (by simp [rbTail, rbb5, rbb3, rbb1, rbaf, r64_write_eq])
      (by simp [rbTail, rbb5, rbb3, rbb1, r64_write_eq])
      (by simp [rbTail, rbb5, rbb3, r64_write_eq])
      (by simp [rbTail, rbb5, r64_write_eq]) hPresOut) ?_
    rw [Helpers.readCallConvRets_sysv6]
    dsimp only
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.regsOwn rbOut ∗ X86.retSlot rsp0 retAddr ∗ X86.stackBytes rsp0 cap ∗
            ⌜(rbOut.readReg64 .rax).truncate 8 = 0#8⌝ ∗
            defaultFormatterAt fmtPtr outputData outputVtable ∗
            X86.ptsToU64 (outputVtable + 0x18#64) qVt writeStrFn ∗ Q) ∗
           X86.codeAt base slice)) ?_
    exact X86.Entails.trans (X86.sepConj_elim_left _ _) (by sep_perm)

end

end VerifiedLibraries.RustStdX86
