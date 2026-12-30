/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.ABI.Contract
public import ProofLib.X86.Object.ObjUnit
public import VerifiedLibraries.MallocngX86.Proofs.Spec
public import VerifiedLibraries.MallocngX86.Proofs.Deps

import ProofLib.X86.Lowering.Placement
import ProofLib.X86.SymExec.StepShapes
import ProofLib.X86.Sep.Tactics

/-!
# Verified Machine-Code Proof of `__malloc_atfork` (`VerifiedLibraries.MallocngX86.Proofs.Atfork`)

Proves `malloc_atforkAtom` (`__malloc_atfork(int who)`, 14 instructions) over arbitrary
`pl : LinkPlacement`:
1. `malloc_atfork_pre_singlethread_fnSpecAt` (`who < 0`, single-threaded `__libc.threaded = 0`):
   reads `__libc + 3` via RIP-relative `movzbl __libc+3(%rip), %eax`, observes `0`, and returns
   cleanly with zero stack frames;
2. `malloc_atfork_child_fnSpecAt` (`who > 0`): stores `0#32` to `__malloc_lock` via RIP-relative
   `movl $0, __malloc_lock(%rip)` and returns cleanly.
-/

set_option autoImplicit false

namespace VerifiedLibraries.MallocngX86

open AtomSep (Dfrac)
open X86 X86.ObjLink ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open scoped X86.SepNotation

/-! ## 1. Canonical Contracts for `__malloc_atfork` -/

/-- System V AMD64 contract for `__malloc_atfork(who)` when `who < 0` in a single-threaded process
    (`__libc.threaded = 0`): immediate no-op return. -/
@[expose] public def mallocAtforkPreSinglethreadFnSpec (stackNeed : Nat := 0) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 who :: _ => ⌜(who.truncate 32).slt 0#32 = true⌝
        | _ => ⌜False⌝
      post := fun _ _ => X86.emp }

/-- System V AMD64 contract for `__malloc_atfork(who)` when `who > 0` (child post-fork reset):
    overwrites `__malloc_lock` with `0#32` and returns. -/
@[expose] public def mallocAtforkChildFnSpec (lockAddr : BitVec 64) (oldLock : BitVec 32)
    (stackNeed : Nat := 0) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 who :: _ =>
          ⌜(0#32).slt (who.truncate 32) = true⌝ ∗
          X86.ptsToU32 lockAddr .full oldLock
        | _ => ⌜False⌝
      post := fun _ _ => X86.ptsToU32 lockAddr .full 0#32 }

/-! ## 2. Local Helpers & Instruction Step Lemmas -/

private theorem bv32_append_eq_word32OfBytesLE (b0 b1 b2 b3 : BitVec 8) :
    b3 ++ b2 ++ b1 ++ b0 = X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0 := by
  unfold X86.Obj.word32OfBytesLE
  simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]

private theorem decode_movzbl_rip (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x0f#8, 0xb6#8, 0x05#8, b0, b1, b2, b3] =
      some (.movzx .D32 .B8 .rax
        (.mem { disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64, ripRel := true }), 7) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl

private theorem decode_movl_rip_imm0 (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0xc7#8, 0x05#8, b0, b1, b2, b3, 0x00#8, 0x00#8, 0x00#8, 0x00#8] =
      some (.mov .D32
        (.mem { disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64, ripRel := true })
        (.imm 0#64), 10) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl

private theorem reaches_of_codeAtomLoaded {cfg : RunCfg} {pc : BitVec 64}
    {atom : CodeAtom} {pl : LinkPlacement} {R : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (h : ∀ slice : List (BitVec 8), codeAtomRealizesSlice atom pl slice = true →
      X86.Reaches cfg pc (X86.codeAt (pl.atomAddr atom.id) slice ∗ R) post) :
    X86.Reaches cfg pc (CodeAtomLoaded atom pl ∗ R) post := by
  have hsub : CodeAtomLoaded atom pl ⊢
      (∃ₛ slice, ⌜codeAtomRealizesSlice atom pl slice = true⌝ ∗
        X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 0) ((slice.drop 0).take atom.bytes.length)) :=
    codeAtomLoaded_subslice (off := 0) (len := atom.bytes.length) (Nat.le_of_eq (Nat.zero_add _))
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ hsub) ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun slice => ?_
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (⌜codeAtomRealizesSlice atom pl slice = true⌝ ∗
        (X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 0) ((slice.drop 0).take atom.bytes.length) ∗ R))) ?_
  refine X86.reaches_pure_elim fun hreal => ?_
  have hb := codeAtomRealizesSlice_bounds hreal
  have htake : (slice.drop 0).take atom.bytes.length = slice := by
    rw [List.drop_zero, ← hb.1, List.take_length]
  have haddr : pl.atomAddr atom.id + BitVec.ofNat 64 0 = pl.atomAddr atom.id := BitVec.add_zero _
  rw [htake, haddr]
  exact h slice hreal

private theorem step_with_code {cfg : RunCfg} {pc nextPc : BitVec 64} {C P Q R : X86.SepProp}
    [X86.SepPersistent C] (hcode : C ⊢ P)
    (hstep : X86.Reaches cfg pc (P ∗ R) (fun pc' => ⌜pc' = nextPc⌝ ∗ Q)) :
    X86.Reaches cfg pc (C ∗ R) (fun pc' => ⌜pc' = nextPc⌝ ∗ C ∗ Q) := by
  have hdup : C ⊢ (C ∗ P) :=
    X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup C)) (X86.sepConj_mono_right _ hcode)
  refine X86.Reaches.conseq (X86.Entails.trans (X86.sepConj_mono_left _ hdup) (by sep_perm))
    (fun _ => by sep_perm) (X86.Reaches.frame C hstep)

private theorem step_bind {cfg : RunCfg} {pc nextPc : BitVec 64} {C P Q R F Pre : X86.SepProp}
    {post : BitVec 64 → X86.SepProp} [X86.SepPersistent C] (hcode : C ⊢ P)
    (hstep : X86.Reaches cfg pc (P ∗ R) (fun pc' => ⌜pc' = nextPc⌝ ∗ Q))
    (hpre : Pre ⊢ (C ∗ R ∗ F)) (hcont : X86.Reaches cfg nextPc (C ∗ Q ∗ F) post) :
    X86.Reaches cfg pc Pre post :=
  X86.Reaches.bind_at (X86.Reaches.conseq (X86.Entails.trans hpre (by sep_perm))
    (fun _ => by sep_perm) (X86.Reaches.frame F (step_with_code hcode hstep))) hcont

private theorem agreeExcept_af_preserves {rb rb' : X86Regs}
    (h : X86Regs.agreeExcept 0#16 { af := true } rb rb') :
    rb'.regs = rb.regs ∧ rb'.xmms = rb.xmms ∧ rb'.mxcsr = rb.mxcsr ∧
    rb'.rflags.df = rb.rflags.df ∧ rb'.rflags.zf = rb.rflags.zf ∧
    rb'.rflags.sf = rb.rflags.sf ∧ rb'.rflags.cf = rb.rflags.cf := by
  rcases h with ⟨hregs, hxmms, ⟨hcf, _, _, hzf, hsf, _, hdf⟩, hmx, _⟩
  refine ⟨?_, hxmms, hmx, hdf.symm, (hzf rfl).symm, (hsf rfl).symm, (hcf rfl).symm⟩
  apply RegFile.ext
  all_goals first
    | exact (hregs .rax rfl).symm | exact (hregs .rcx rfl).symm | exact (hregs .rdx rfl).symm
    | exact (hregs .rbx rfl).symm | exact (hregs .rsp rfl).symm | exact (hregs .rbp rfl).symm
    | exact (hregs .rsi rfl).symm | exact (hregs .rdi rfl).symm | exact (hregs .r8 rfl).symm
    | exact (hregs .r9 rfl).symm | exact (hregs .r10 rfl).symm | exact (hregs .r11 rfl).symm
    | exact (hregs .r12 rfl).symm | exact (hregs .r13 rfl).symm | exact (hregs .r14 rfl).symm
    | exact (hregs .r15 rfl).symm

private theorem sysvPreserved_of_same_calleeSaved {rb rb' : X86Regs}
    (hrsp : rb'.readReg64 .rsp = rb.readReg64 .rsp + 8#64) (hdf : rb'.rflags.df = rb.rflags.df)
    (hrbx : rb'.readReg64 .rbx = rb.readReg64 .rbx) (hrbp : rb'.readReg64 .rbp = rb.readReg64 .rbp)
    (hr12 : rb'.readReg64 .r12 = rb.readReg64 .r12) (hr13 : rb'.readReg64 .r13 = rb.readReg64 .r13)
    (hr14 : rb'.readReg64 .r14 = rb.readReg64 .r14) (hr15 : rb'.readReg64 .r15 = rb.readReg64 .r15) :
    SysvPreserved sysv6Cc rb rb' := by
  refine ⟨hrsp, hdf, fun loc hmem => ?_⟩
  simp only [sysv6Cc, mkX86Cc, x86PreservedLocs, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [x86LocEnv, hrbx, hrbp, hr12, hr13, hr14, hr15]

private theorem finish_fnSpec_post {rb rb' : X86Regs} {pc' retAddr : BitVec 64} {cap : Nat}
    {PostFn : X86Regs → X86.SepProp} {Drop P : X86.SepProp}
    (hpres : SysvPreserved sysv6Cc rb rb')
    (hsplit : P ⊢ (⌜pc' = retAddr⌝ ∗ X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
      X86.stackBytes (rb.readReg64 .rsp) cap ∗ PostFn rb') ∗ Drop) :
    P ⊢ (⌜pc' = retAddr⌝ ∗
      ∃ₛ rbOut : X86Regs,
        ⌜SysvPreserved sysv6Cc rb rbOut⌝ ∗
        X86.regsOwn rbOut ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗ PostFn rbOut) := by
  refine X86.Entails.trans hsplit ?_
  refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
  refine X86.sepConj_mono_right _ ?_
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb')
  refine X86.Entails.trans (X86.Entails.of_eq (X86.emp_sepConj _).symm) ?_
  exact X86.sepConj_mono_left _ (X86.pure_intro hpres)

private theorem elim_agreeExcept_zero_local {P Q : X86.SepProp} {rb : X86Regs} :
    (P ∗ (∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept 0#16 RFlagsMask.none rb rbFinal⌝ ∗
      X86.regsOwn rbFinal) ∗ Q) ⊢ (P ∗ X86.regsOwn rb ∗ Q) :=
  X86.sepConj_mono_right _ (X86.sepConj_mono_left _ (X86.sepExists_elim fun _ =>
    X86.pure_sepConj_elim_left fun hag => by rw [X86Regs.agreeExcept_zero_iff.mp hag]; exact X86.Entails.rfl))

private theorem bv_setWidth_and_D32 (x : BitVec 32) :
    BitVec.setWidth 64 x &&& opSizeMask .D32 = BitVec.setWidth 64 x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  by_cases h32 : i < 32
  · have hfin : i = (⟨i, h32⟩ : Fin 32).val := rfl
    rw [hfin]; generalize (⟨i, h32⟩ : Fin 32) = j
    have h1 : (opSizeMask .D32).getLsbD j.val = true := by revert j; decide +kernel
    simp [h1]
  · have hx0 : x.getLsbD i = false := by
      simp [BitVec.getLsbD,
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) (show 32 ≤ i by omega)))]
    simp [hx0]

private theorem bv_setWidth_and_B8 (x : BitVec 8) :
    BitVec.setWidth 64 x &&& opSizeMask .B8 = BitVec.setWidth 64 x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  by_cases h8 : i < 8
  · have hfin : i = (⟨i, h8⟩ : Fin 8).val := rfl
    rw [hfin]; generalize (⟨i, h8⟩ : Fin 8) = j
    have h1 : (opSizeMask .B8).getLsbD j.val = true := by revert j; decide +kernel
    simp [h1]
  · have hx0 : x.getLsbD i = false := by
      simp [BitVec.getLsbD,
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) (show 8 ≤ i by omega)))]
    simp [hx0]

private theorem computeLogicFlags_D32_sf (w : BitVec 32) (df : Bool) :
    (computeLogicFlags .D32 (w.zeroExtend 64) df).1.sf = w.msb := by
  simp only [computeLogicFlags, OpSize.bits, Nat.reduceSub, BitVec.zeroExtend,
    bv_setWidth_and_D32, BitVec.getLsbD_setWidth, show 31 < 64 by omega, decide_true, Bool.true_and,
    BitVec.msb_eq_getLsbD_last]

private theorem computeLogicFlags_D32_zf (w : BitVec 32) (df : Bool) :
    (computeLogicFlags .D32 (w.zeroExtend 64) df).1.zf = (w == 0#32) := by
  simp only [computeLogicFlags, BitVec.zeroExtend, bv_setWidth_and_D32]
  by_cases h0 : w = 0#32
  · subst h0; decide
  · have h64 : BitVec.setWidth 64 w ≠ 0#64 := fun heq => h0 (by
      have := congrArg (BitVec.truncate 32) heq; simpa using this)
    rw [beq_false_of_ne h64, beq_false_of_ne h0]

private theorem step_test_edi_edi {cfg : RunCfg} {pc : BitVec 64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) :
    let v : BitVec 64 := (rb.readReg32 .rdi).zeroExtend 64
    let rb' := { rb with rflags := (computeLogicFlags .D32 v rb.rflags.df).1 }
    X86.Reaches cfg pc (X86.codeAt pc [0x85#8, 0xff#8] ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + 2#64⌝ ∗
        ∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept 0#16 { af := true } rb' rbFinal⌝ ∗ X86.regsOwn rbFinal) := by
  intro v rb'
  refine X86.Reaches.step_pure hext (by decide) (by decide)
    (inst := .test .D32 (.reg .rdi) (.reg .rdi)) (by decide) fun s hst hrip hrb => ?_
  subst hrip; subst hrb
  refine ⟨hst, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp [rb', v, execInstPure, execInstWithSvc, evalTest, readOperand, readRmOperand,
    CpuState.readRegSize, CpuState.readReg32, CpuState.setRFlags, CpuState.setRip,
    X86Regs.ofState, X86Regs.readReg32, bv_setWidth_and_D32]

private theorem step_test_al_al {cfg : RunCfg} {pc : BitVec 64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) :
    let v : BitVec 64 := (rb.readReg8 .al).zeroExtend 64
    let rb' := { rb with rflags := (computeLogicFlags .B8 v rb.rflags.df).1 }
    X86.Reaches cfg pc (X86.codeAt pc [0x84#8, 0xc0#8] ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + 2#64⌝ ∗
        ∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept 0#16 { af := true } rb' rbFinal⌝ ∗ X86.regsOwn rbFinal) := by
  intro v rb'
  refine X86.Reaches.step_pure hext (by decide) (by decide)
    (inst := .test .B8 (.reg8 .al) (.reg8 .al)) (by decide) fun s hst hrip hrb => ?_
  subst hrip; subst hrb
  refine ⟨hst, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp [rb', v, execInstPure, execInstWithSvc, evalTest, readOperand, readRmOperand,
    CpuState.readReg8, CpuState.setRFlags, CpuState.setRip,
    X86Regs.ofState, X86Regs.readReg8, bv_setWidth_and_B8]

private theorem step_jcc_rel {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {cc : CondCode} {rb : X86Regs} (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length)
    (hle15 : bs.length ≤ 15) (hdec : X86.decode bs = some (.jccRel cc disp, bs.length)) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = if evalCond cc rb.rflags then pc + BitVec.ofNat 64 bs.length + disp
                         else pc + BitVec.ofNat 64 bs.length⌝ ∗ X86.regsOwn rb) :=
  X86.Reaches.step_pure_det hext hpos hle15 hdec fun _ hst hrip hrb => by
    subst hrip; subst hrb; exact ⟨hst, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem step_movzbl_eax_rip {cfg : RunCfg} {pc addr : BitVec 64} {b0 b1 b2 b3 v : BitVec 8}
    {rb : X86Regs} {q : Dfrac} (hext : cfg.prog.externAt? pc = none)
    (haddr : pc + 7#64 + (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 = addr) :
    X86.Reaches cfg pc
      (X86.codeAt pc [0x0f#8, 0xb6#8, 0x05#8, b0, b1, b2, b3] ∗ X86.regsOwn rb ∗ X86.ptsTo addr q [v])
      (fun pc' => ⌜pc' = pc + 7#64⌝ ∗
        X86.regsOwn (rb.writeReg32 .rax (v.zeroExtend 32)) ∗ X86.ptsTo addr q [v]) := by
  refine X86.Reaches.mono_post (fun _ => elim_agreeExcept_zero_local)
    (X86.Reaches.step_mem_read (nextPc := pc + 7#64) (addr := addr)
      (bs := [0x0f#8, 0xb6#8, 0x05#8, b0, b1, b2, b3]) (rb := rb)
      (rb' := rb.writeReg32 .rax (v.zeroExtend 32)) (q := q) (memBs := [v])
      (ug := 0#16) (uf := RFlagsMask.none)
      hext (by simp) (by simp) (decode_movzbl_rip b0 b1 b2 b3) fun s hrun hrip hrb hcr hbytes => ?_)
  have h0 : s.mem.read8 addr = v := by
    have := hbytes 0 (by simp); simpa using this
  have haddrEval : evalAddr s { disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64, ripRel := true } 7 = addr := by
    simp [evalAddr, evalEffectiveOffset, hrip, haddr]
  have hcr1 : s.mem.canRead addr 1 = true := hcr
  have hres : X86.execInstPure (.movzx .D32 .B8 .rax
      (.mem { disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64, ripRel := true })) 7 s =
      { state := (s.writeReg32 .rax (v.zeroExtend 32)).setRip (pc + 7#64)
        undefFlags := RFlagsMask.none } := by
    dsimp only [execInstPure, execInstWithSvc, readRmOperand, readOpSize]
    rw [haddrEval, hcr1, h0, hrip]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, CpuState.writeRegSize]
    have hsw : BitVec.truncate 32 (BitVec.zeroExtend 64 v) = v.zeroExtend 32 := by bv_omega
    rw [hsw]; rfl
  dsimp only [List.length]; rw [hres]
  refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [← hrb]; rfl

private theorem step_movl_rip_imm0 {cfg : RunCfg} {pc addr : BitVec 64} {b0 b1 b2 b3 : BitVec 8}
    {rb : X86Regs} {oldVal : BitVec 32} (hext : cfg.prog.externAt? pc = none)
    (haddr : pc + 10#64 + (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 = addr) :
    X86.Reaches cfg pc
      (X86.codeAt pc [0xc7#8, 0x05#8, b0, b1, b2, b3, 0x00#8, 0x00#8, 0x00#8, 0x00#8] ∗
        X86.regsOwn rb ∗ X86.ptsToU32 addr .full oldVal)
      (fun pc' => ⌜pc' = pc + 10#64⌝ ∗ X86.regsOwn rb ∗ X86.ptsToU32 addr .full 0#32) := by
  refine X86.Reaches.mono_post (fun _ => elim_agreeExcept_zero_local)
    (X86.Reaches.step_mem_write_ptsTo (nextPc := pc + 10#64) (addr := addr)
      (bs := [0xc7#8, 0x05#8, b0, b1, b2, b3, 0x00#8, 0x00#8, 0x00#8, 0x00#8])
      (rb := rb) (rb' := rb) (bsOld := AsmCore.leBytes32 oldVal) (bsNew := AsmCore.leBytes32 0#32)
      (ug := 0#16) (uf := RFlagsMask.none)
      hext (by simp) (by simp) (decode_movl_rip_imm0 b0 b1 b2 b3) rfl
      fun s hrun hrip hrb hcw _ _ => ?_)
  have haddrEval : evalAddr s { disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64, ripRel := true } 10 = addr := by
    simp [evalAddr, evalEffectiveOffset, hrip, haddr]
  have hcw4 : s.mem.canWrite addr 4 = true := hcw
  have hres : X86.execInstPure (.mov .D32
      (.mem { disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64, ripRel := true })
      (.imm 0#64)) 10 s =
      { state := (s.setMem (s.mem.writeBytes addr (AsmCore.leBytes32 0#32))).setRip (pc + 10#64)
        undefFlags := RFlagsMask.none } := by
    dsimp only [execInstPure, execInstWithSvc, readOperand, writeRmOperand, writeOpSize]
    rw [haddrEval, hcw4, hrip]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      show BitVec.truncate 32 (0#64 &&& opSizeMask .D32) = 0#32 from rfl,
      mem_write32_eq_writeBytes]
    rfl
  dsimp only [List.length]; rw [hres]
  have hlen4 : (AsmCore.leBytes32 0#32).length ≤ 2 ^ 64 := by decide
  refine ⟨hrun, rfl, ?_, fun a => mem_writeBytes_perm _ _ _ a,
    fun a => mem_writeBytes_anon _ _ _ a,
    mem_writeBytes_in _ _ _ hlen4,
    fun a hout => mem_writeBytes_cells_out _ _ _ hlen4 hout,
    rfl, rfl, rfl, rfl, rfl⟩
  rw [← hrb]; rfl

/-! ## 3. Relocation Extraction & Machine-Code `FnSpecAt` Proofs for `malloc_atforkAtom` -/

private theorem atfork_meta :
    malloc_atforkAtom.bytes.length = 53 := by
  decide +kernel

private theorem atfork_reloc_lock_store :
    { offset := 8, kind := .pc32, target := .sym "__malloc_lock" false, addend := -8 } ∈
      malloc_atforkAtom.relocs := by decide

private theorem atfork_reloc_libc_load :
    { offset := 20, kind := .pc32, target := .sym "__libc" false, addend := -1 } ∈
      malloc_atforkAtom.relocs := by decide

private theorem extract_slice_byte {pl : LinkPlacement} {slice : List (BitVec 8)}
    (hreal : codeAtomRealizesSlice malloc_atforkAtom pl slice = true)
    (i : Nat) (hOut : ∀ r ∈ malloc_atforkAtom.relocs, i < relocSpanStart r ∨ relocSpanEnd r ≤ i) :
    slice.getD i 0#8 = malloc_atforkAtom.bytes.getD i 0#8 :=
  codeAtomRealizesSlice_byte_outside hreal hOut

private theorem codeAt_subslice_of_eq {base : BitVec 64} {slice sub : List (BitVec 8)}
    {off : Nat} (hsub : off + sub.length ≤ slice.length) (hlen : slice.length ≤ 2 ^ 64)
    (heq : (slice.drop off).take sub.length = sub) :
    X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 off) sub := by
  have h := ProofLib.X86.Lowering.codeAt_subslice (base := base) (bs := slice) (off := off)
    (len := sub.length) hsub hlen
  rwa [heq] at h

/-- Verified `__malloc_atfork(who)` when `who < 0` in single-threaded mode (`__libc.threaded = 0`):
    reads `__libc + 3` via `movzbl __libc+3(%rip), %eax`, observes `0`, and returns immediately. -/
public theorem malloc_atfork_pre_singlethread_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement}
    {ctx : X86.SepProp} [X86.SepPersistent ctx] {q : Dfrac}
    (hprog : cfg.prog = X86.Program.pureMem)
    (hCode : ctx ⊢ CodeAtomLoaded malloc_atforkAtom pl)
    (hLibc : ctx ⊢ X86.ptsTo (pl.symAddr "__libc" + 3#64) q [0#8])
    (hLibcDef : pl.isUndefWeakTarget (.sym "__libc" false) = false)
    (sn : Nat := 0) :
    FnSpecAt cfg (pl.atomAddr malloc_atforkAtomId) ctx (mallocAtforkPreSinglethreadFnSpec sn) := by
  intro rb retAddr cap hsp hdf hcap
  let base := pl.atomAddr malloc_atforkAtomId
  let rsp := rb.readReg64 .rsp
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  have hCtxDup : ctx ⊢ (CodeAtomLoaded malloc_atforkAtom pl ∗ X86.ptsTo (pl.symAddr "__libc" + 3#64) q [0#8]) :=
    X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup ctx)) (X86.sepConj_mono hCode hLibc)
  dsimp only [mallocAtforkPreSinglethreadFnSpec, readCallConvArgs, sysv6Cc, mkX86Cc, x86LocEnv, List.map]
  refine X86.Reaches.mono_pre (X86.Entails.trans (X86.sepConj_mono_left _ hCtxDup) (by sep_perm :
    _ ⊢ (⌜((rb.readReg64 .rdi).truncate 32).slt 0#32 = true⌝ ∗
      (CodeAtomLoaded malloc_atforkAtom pl ∗ X86.ptsTo (pl.symAddr "__libc" + 3#64) q [0#8] ∗
        tlsRes none ∗ x86V4Arch.ditInv .erased ∗ X86.regsOwn rb ∗
        X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap)))) ?_
  refine X86.reaches_pure_elim fun hNeg => ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  have hLen : slice.length = 53 := by
    have hb := codeAtomRealizesSlice_bounds hreal; rw [hb.1, atfork_meta]
  have hc0 : X86.codeAt base slice ⊢ X86.codeAt base [0x85#8, 0xff#8] := by
    have h := codeAt_atom_slice_of_noReloc hreal (off := 0) (len := 2) (by decide +kernel) (by decide +kernel)
    rw [BitVec.add_zero] at h
    have hb : (malloc_atforkAtom.bytes.drop 0).take 2 = [0x85#8, 0xff#8] := by decide +kernel
    rwa [hb] at h
  have hc2 : X86.codeAt base slice ⊢ X86.codeAt (base + 2#64) [0x78#8, 0x0d#8] := by
    have h := codeAt_atom_slice_of_noReloc hreal (off := 2) (len := 2) (by decide +kernel) (by decide +kernel)
    have hb : (malloc_atforkAtom.bytes.drop 2).take 2 = [0x78#8, 0x0d#8] := by decide +kernel
    rwa [hb] at h
  have hc18 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x18#64) [0x84#8, 0xc0#8] := by
    have h := codeAt_atom_slice_of_noReloc hreal (off := 0x18) (len := 2) (by decide +kernel) (by decide +kernel)
    have hb : (malloc_atforkAtom.bytes.drop 0x18).take 2 = [0x84#8, 0xc0#8] := by decide +kernel
    rwa [hb] at h
  have hc1a : X86.codeAt base slice ⊢ X86.codeAt (base + 0x1a#64) [0x75#8, 0x01#8] := by
    have h := codeAt_atom_slice_of_noReloc hreal (off := 0x1a) (len := 2) (by decide +kernel) (by decide +kernel)
    have hb : (malloc_atforkAtom.bytes.drop 0x1a).take 2 = [0x75#8, 0x01#8] := by decide +kernel
    rwa [hb] at h
  have hc1c : X86.codeAt base slice ⊢ X86.codeAt (base + 0x1c#64) [0xc3#8] := by
    have h := codeAt_atom_slice_of_noReloc hreal (off := 0x1c) (len := 1) (by decide +kernel) (by decide +kernel)
    have hb : (malloc_atforkAtom.bytes.drop 0x1c).take 1 = [0xc3#8] := by decide +kernel
    rwa [hb] at h
  have hrelLibc := codeAtomRealizesSlice_pc32_plt32 hreal atfork_reloc_libc_load (Or.inl rfl)
    (by intro r1 hr1; revert r1 hr1; decide +kernel)
  let b0 := slice.getD 20 0#8
  let b1 := slice.getD 21 0#8
  let b2 := slice.getD 22 0#8
  let b3 := slice.getD 23 0#8
  have hc11 : X86.codeAt base slice ⊢
      X86.codeAt (base + 0x11#64) [0x0f#8, 0xb6#8, 0x05#8, b0, b1, b2, b3] := by
    refine codeAt_subslice_of_eq (by simp [hLen]) (by omega) ?_
    have h17 : slice.getD 17 0#8 = 0x0f#8 := extract_slice_byte hreal 17 (by decide +kernel)
    have h18 : slice.getD 18 0#8 = 0xb6#8 := extract_slice_byte hreal 18 (by decide +kernel)
    have h19 : slice.getD 19 0#8 = 0x05#8 := extract_slice_byte hreal 19 (by decide +kernel)
    apply List.ext_getElem
    · simp [hLen]
    · intro i hi1 hi2
      have hi7 : i < 7 := by simpa using hi2
      match i, hi7 with
      | 0, _ => simpa [List.getD_eq_getElem?_getD, hLen] using h17
      | 1, _ => simpa [List.getD_eq_getElem?_getD, hLen] using h18
      | 2, _ => simpa [List.getD_eq_getElem?_getD, hLen] using h19
      | 3, _ => simp [b0, List.getD_eq_getElem?_getD, hLen]
      | 4, _ => simp [b1, List.getD_eq_getElem?_getD, hLen]
      | 5, _ => simp [b2, List.getD_eq_getElem?_getD, hLen]
      | 6, _ => simp [b3, List.getD_eq_getElem?_getD, hLen]
  have hLibcAddr : (base + 0x11#64) + 7#64 + (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 =
      pl.symAddr "__libc" + 3#64 := by
    have haddr := hrelLibc.2.2.2 24
    simp only [LinkPlacement.codeTargetBase, hLibcDef, Bool.false_eq_true, ↓reduceIte,
      LinkPlacement.targetBase] at haddr
    have hw : X86.Obj.word32OfBytesLE slice 20 = X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0 := by
      simp [X86.Obj.word32OfBytesLE, b0, b1, b2, b3]
    rw [hw] at haddr
    have hOff : BitVec.ofInt 64 (-1 + ((24 : Nat) - (20 : Nat))) = 3#64 := by decide
    rw [hOff] at haddr
    have hsum : base + 0x11#64 + 7#64 = pl.atomAddr malloc_atforkAtom.id + 24#64 := by
      dsimp only [base]; rw [BitVec.add_assoc]; rfl
    rw [hsum]; exact haddr
  -- Step 1: test %edi, %edi
  refine step_bind hc0 (step_test_edi_edi (cfg := cfg) (pc := base) (rb := rb) (hext _))
    (by sep_perm) ?_
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ ((∃ₛ rbFinal : X86Regs,
        ⌜X86Regs.agreeExcept 0#16 { af := true }
          { rb with rflags := (computeLogicFlags .D32 ((rb.readReg32 .rdi).zeroExtend 64) rb.rflags.df).1 } rbFinal⌝ ∗
        X86.regsOwn rbFinal) ∗ _)) ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun rb1 => ?_
  rw [X86.sepConj_assoc]
  refine X86.reaches_pure_elim fun hag1 => ?_
  have hp1 := agreeExcept_af_preserves hag1
  have hsf1 : rb1.rflags.sf = true := by
    rw [hp1.2.2.2.2.2.1, show _ = (computeLogicFlags .D32 ((rb.readReg32 .rdi).zeroExtend 64) rb.rflags.df).1.sf from rfl,
      computeLogicFlags_D32_sf]
    have hlt : ((rb.readReg64 .rdi).truncate 32).toInt < (0#32 : BitVec 32).toInt :=
      BitVec.slt_iff_toInt_lt.mp hNeg
    simp only [BitVec.toInt_zero] at hlt
    rw [show rb.readReg32 .rdi = (rb.readReg64 .rdi).truncate 32 from rfl, BitVec.msb_eq_toInt]
    exact decide_eq_true hlt
  -- Step 2: js +0x0d (taken -> base + 0x11)
  have hjcc1 := step_jcc_rel (cfg := cfg) (pc := base + 2#64) (disp := 0x0d#64)
    (bs := [0x78#8, 0x0d#8]) (cc := .s) (rb := rb1) (hext _) (by decide) (by decide) (by decide)
  have hcond1 : evalCond .s rb1.rflags = true := hsf1
  simp only [hcond1, ↓reduceIte] at hjcc1
  rw [show BitVec.ofNat 64 ([0x78#8, 0x0d#8] : List (BitVec 8)).length = 2#64 from rfl,
    show base + 2#64 + 2#64 + 0x0d#64 = base + 0x11#64 by bv_omega] at hjcc1
  refine step_bind hc2 hjcc1 (by sep_perm) ?_
  -- Step 3: movzbl __libc+3(%rip), %eax
  have hmov := step_movzbl_eax_rip (cfg := cfg) (pc := base + 0x11#64) (addr := pl.symAddr "__libc" + 3#64)
    (b0 := b0) (b1 := b1) (b2 := b2) (b3 := b3) (v := 0#8) (rb := rb1) (q := q) (hext _) hLibcAddr
  rw [show base + 0x11#64 + 7#64 = base + 0x18#64 by bv_omega] at hmov
  refine step_bind hc11 hmov (by sep_perm) ?_
  -- Step 4: test %al, %al
  let rb2 := rb1.writeReg32 .rax ((0#8 : BitVec 8).zeroExtend 32)
  refine step_bind hc18 (step_test_al_al (cfg := cfg) (pc := base + 0x18#64) (rb := rb2) (hext _))
    (by sep_perm) ?_
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ ((∃ₛ rbFinal : X86Regs,
        ⌜X86Regs.agreeExcept 0#16 { af := true }
          { rb2 with rflags := (computeLogicFlags .B8 ((rb2.readReg8 .al).zeroExtend 64) rb2.rflags.df).1 } rbFinal⌝ ∗
        X86.regsOwn rbFinal) ∗ _)) ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun rb3 => ?_
  rw [X86.sepConj_assoc]
  refine X86.reaches_pure_elim fun hag3 => ?_
  have hp3 := agreeExcept_af_preserves hag3
  have hzf3 : rb3.rflags.zf = true := by
    rw [hp3.2.2.2.2.1]
    simp [rb2, X86Regs.readReg8, X86Regs.writeReg32, RegFile.get, RegFile.set, computeLogicFlags,
      Reg8.isHigh, Reg8.toReg64]
  -- Step 5: jne +1 (not taken -> base + 0x1c)
  have hjcc2 := step_jcc_rel (cfg := cfg) (pc := base + 0x1a#64) (disp := 1#64)
    (bs := [0x75#8, 0x01#8]) (cc := .ne) (rb := rb3) (hext _) (by decide) (by decide) (by decide)
  have hcond2 : evalCond .ne rb3.rflags = false := by simp [evalCond, hzf3]
  simp only [hcond2, Bool.false_eq_true, ↓reduceIte] at hjcc2
  rw [show BitVec.ofNat 64 ([0x75#8, 0x01#8] : List (BitVec 8)).length = 2#64 from rfl,
    show base + 0x1a#64 + 2#64 = base + 0x1c#64 by bv_omega] at hjcc2
  rw [show base + 0x18#64 + 2#64 = base + 0x1a#64 by bv_omega]
  refine step_bind hc1a hjcc2 (by sep_perm) ?_
  -- Step 6: ret
  have hrsp3 : rb3.readReg64 .rsp = rsp := by
    simp [X86Regs.readReg64, hp3.1, rb2, X86Regs.writeReg32, hp1.1, RegFile.get, RegFile.set, rsp]
  have hret := step_ret (cfg := cfg) (pc := base + 0x1c#64) (retAddr := retAddr) (rb := rb3) (q := .full) (hext _)
  rw [hrsp3] at hret
  refine X86.Reaches.conseq (by dsimp only [rsp, X86.retSlot]; sep_perm) (fun pc' => ?_)
    (X86.Reaches.frame
      (X86.stackBytes rsp cap ∗ X86.ptsTo (pl.symAddr "__libc" + 3#64) q [0#8] ∗
        tlsRes none ∗ x86V4Arch.ditInv .erased)
      (step_with_code hc1c hret))
  have hpres : SysvPreserved sysv6Cc rb (rb3.writeReg64 .rsp (rsp + 8#64)) := by
    refine sysvPreserved_of_same_calleeSaved rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [show (rb3.writeReg64 .rsp (rsp + 8#64)).rflags.df = rb3.rflags.df from rfl, hp3.2.2.2.1,
        show rb2.rflags.df = rb1.rflags.df from rfl, hp1.2.2.2.1]; rfl
    all_goals simp [X86Regs.readReg64, X86Regs.writeReg64, X86Regs.writeReg32, hp3.1, rb2, hp1.1,
      RegFile.get, RegFile.set]
  exact finish_fnSpec_post (PostFn := fun _ => X86.emp) hpres
    (by dsimp only [rsp, X86.retSlot]; sep_perm :
      _ ⊢ (⌜pc' = retAddr⌝ ∗ X86.regsOwn (rb3.writeReg64 .rsp (rsp + 8#64)) ∗
        X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗ X86.emp) ∗
        (X86.codeAt base slice ∗ X86.ptsTo (pl.symAddr "__libc" + 3#64) q [0#8] ∗
          tlsRes none ∗ x86V4Arch.ditInv .erased))

/-- Verified `__malloc_atfork(who)` when `who > 0` (child post-fork lock reset):
    executes `movl $0, __malloc_lock(%rip)` and returns cleanly. -/
public theorem malloc_atfork_child_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement}
    {ctx : X86.SepProp} [X86.SepPersistent ctx] {oldLock : BitVec 32}
    (hprog : cfg.prog = X86.Program.pureMem)
    (hCode : ctx ⊢ CodeAtomLoaded malloc_atforkAtom pl)
    (hLockDef : pl.isUndefWeakTarget (.sym "__malloc_lock" false) = false)
    (sn : Nat := 0) :
    FnSpecAt cfg (pl.atomAddr malloc_atforkAtomId) ctx
      (mallocAtforkChildFnSpec (pl.symAddr "__malloc_lock") oldLock sn) := by
  intro rb retAddr cap hsp hdf hcap
  let base := pl.atomAddr malloc_atforkAtomId
  let rsp := rb.readReg64 .rsp
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  dsimp only [mallocAtforkChildFnSpec, readCallConvArgs, sysv6Cc, mkX86Cc, x86LocEnv, List.map]
  refine X86.Reaches.mono_pre (X86.Entails.trans (X86.sepConj_mono_left _ hCode) (by sep_perm :
    _ ⊢ (⌜(0#32).slt ((rb.readReg64 .rdi).truncate 32) = true⌝ ∗
      (CodeAtomLoaded malloc_atforkAtom pl ∗
        X86.ptsToU32 (pl.symAddr "__malloc_lock") .full oldLock ∗
        tlsRes none ∗ x86V4Arch.ditInv .erased ∗ X86.regsOwn rb ∗
        X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap)))) ?_
  refine X86.reaches_pure_elim fun hPos => ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  have hLen : slice.length = 53 := by
    have hb := codeAtomRealizesSlice_bounds hreal; rw [hb.1, atfork_meta]
  have hc0 : X86.codeAt base slice ⊢ X86.codeAt base [0x85#8, 0xff#8] := by
    have h := codeAt_atom_slice_of_noReloc hreal (off := 0) (len := 2) (by decide +kernel) (by decide +kernel)
    rw [BitVec.add_zero] at h
    have hb : (malloc_atforkAtom.bytes.drop 0).take 2 = [0x85#8, 0xff#8] := by decide +kernel
    rwa [hb] at h
  have hc2 : X86.codeAt base slice ⊢ X86.codeAt (base + 2#64) [0x78#8, 0x0d#8] := by
    have h := codeAt_atom_slice_of_noReloc hreal (off := 2) (len := 2) (by decide +kernel) (by decide +kernel)
    have hb : (malloc_atforkAtom.bytes.drop 2).take 2 = [0x78#8, 0x0d#8] := by decide +kernel
    rwa [hb] at h
  have hc4 : X86.codeAt base slice ⊢ X86.codeAt (base + 4#64) [0x74#8, 0x23#8] := by
    have h := codeAt_atom_slice_of_noReloc hreal (off := 4) (len := 2) (by decide +kernel) (by decide +kernel)
    have hb : (malloc_atforkAtom.bytes.drop 4).take 2 = [0x74#8, 0x23#8] := by decide +kernel
    rwa [hb] at h
  have hc10 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x10#64) [0xc3#8] := by
    have h := codeAt_atom_slice_of_noReloc hreal (off := 0x10) (len := 1) (by decide +kernel) (by decide +kernel)
    have hb : (malloc_atforkAtom.bytes.drop 0x10).take 1 = [0xc3#8] := by decide +kernel
    rwa [hb] at h
  have hrelLock := codeAtomRealizesSlice_pc32_plt32 hreal atfork_reloc_lock_store (Or.inl rfl)
    (by intro r1 hr1; revert r1 hr1; decide +kernel)
  let b0 := slice.getD 8 0#8
  let b1 := slice.getD 9 0#8
  let b2 := slice.getD 10 0#8
  let b3 := slice.getD 11 0#8
  have hc6 : X86.codeAt base slice ⊢
      X86.codeAt (base + 6#64) [0xc7#8, 0x05#8, b0, b1, b2, b3, 0x00#8, 0x00#8, 0x00#8, 0x00#8] := by
    refine codeAt_subslice_of_eq (by simp [hLen]) (by omega) ?_
    have h6 : slice.getD 6 0#8 = 0xc7#8 := extract_slice_byte hreal 6 (by decide +kernel)
    have h7 : slice.getD 7 0#8 = 0x05#8 := extract_slice_byte hreal 7 (by decide +kernel)
    have h12 : slice.getD 12 0#8 = 0x00#8 := extract_slice_byte hreal 12 (by decide +kernel)
    have h13 : slice.getD 13 0#8 = 0x00#8 := extract_slice_byte hreal 13 (by decide +kernel)
    have h14 : slice.getD 14 0#8 = 0x00#8 := extract_slice_byte hreal 14 (by decide +kernel)
    have h15 : slice.getD 15 0#8 = 0x00#8 := extract_slice_byte hreal 15 (by decide +kernel)
    apply List.ext_getElem
    · simp [hLen]
    · intro i hi1 hi2
      have hi10 : i < 10 := by simpa using hi2
      match i, hi10 with
      | 0, _ => simpa [List.getD_eq_getElem?_getD, hLen] using h6
      | 1, _ => simpa [List.getD_eq_getElem?_getD, hLen] using h7
      | 2, _ => simp [b0, List.getD_eq_getElem?_getD, hLen]
      | 3, _ => simp [b1, List.getD_eq_getElem?_getD, hLen]
      | 4, _ => simp [b2, List.getD_eq_getElem?_getD, hLen]
      | 5, _ => simp [b3, List.getD_eq_getElem?_getD, hLen]
      | 6, _ => simpa [List.getD_eq_getElem?_getD, hLen] using h12
      | 7, _ => simpa [List.getD_eq_getElem?_getD, hLen] using h13
      | 8, _ => simpa [List.getD_eq_getElem?_getD, hLen] using h14
      | 9, _ => simpa [List.getD_eq_getElem?_getD, hLen] using h15
  have hLockAddr : (base + 6#64) + 10#64 + (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 =
      pl.symAddr "__malloc_lock" := by
    have haddr := hrelLock.2.2.2 16
    simp only [LinkPlacement.codeTargetBase, hLockDef, Bool.false_eq_true, ↓reduceIte,
      LinkPlacement.targetBase] at haddr
    have hw : X86.Obj.word32OfBytesLE slice 8 = X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0 := by
      simp [X86.Obj.word32OfBytesLE, b0, b1, b2, b3]
    rw [hw] at haddr
    have hOff : BitVec.ofInt 64 (-8 + ((16 : Nat) - (8 : Nat))) = 0#64 := by decide
    rw [hOff, BitVec.add_zero] at haddr
    have hsum : base + 6#64 + 10#64 = pl.atomAddr malloc_atforkAtom.id + 16#64 := by
      dsimp only [base]; rw [BitVec.add_assoc]; rfl
    rw [hsum]; exact haddr
  -- Step 1: test %edi, %edi
  refine step_bind hc0 (step_test_edi_edi (cfg := cfg) (pc := base) (rb := rb) (hext _))
    (by sep_perm) ?_
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ ((∃ₛ rbFinal : X86Regs,
        ⌜X86Regs.agreeExcept 0#16 { af := true }
          { rb with rflags := (computeLogicFlags .D32 ((rb.readReg32 .rdi).zeroExtend 64) rb.rflags.df).1 } rbFinal⌝ ∗
        X86.regsOwn rbFinal) ∗ _)) ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun rb1 => ?_
  rw [X86.sepConj_assoc]
  refine X86.reaches_pure_elim fun hag1 => ?_
  have hp1 := agreeExcept_af_preserves hag1
  have hsf1 : rb1.rflags.sf = false := by
    rw [hp1.2.2.2.2.2.1, show _ = (computeLogicFlags .D32 ((rb.readReg32 .rdi).zeroExtend 64) rb.rflags.df).1.sf from rfl,
      computeLogicFlags_D32_sf]
    have hlt : (0#32 : BitVec 32).toInt < ((rb.readReg64 .rdi).truncate 32).toInt :=
      BitVec.slt_iff_toInt_lt.mp hPos
    simp only [BitVec.toInt_zero] at hlt
    rw [show rb.readReg32 .rdi = (rb.readReg64 .rdi).truncate 32 from rfl, BitVec.msb_eq_toInt]
    exact decide_eq_false (by omega)
  have hzf1 : rb1.rflags.zf = false := by
    rw [hp1.2.2.2.2.1, show _ = (computeLogicFlags .D32 ((rb.readReg32 .rdi).zeroExtend 64) rb.rflags.df).1.zf from rfl,
      computeLogicFlags_D32_zf]
    have hNe : (rb.readReg64 .rdi).truncate 32 ≠ 0#32 := by
      intro h0; rw [h0] at hPos; exact absurd hPos (by decide)
    rw [show rb.readReg32 .rdi = (rb.readReg64 .rdi).truncate 32 from rfl]
    exact beq_false_of_ne hNe
  -- Step 2: js +0x0d (not taken -> base + 4)
  have hjcc1 := step_jcc_rel (cfg := cfg) (pc := base + 2#64) (disp := 0x0d#64)
    (bs := [0x78#8, 0x0d#8]) (cc := .s) (rb := rb1) (hext _) (by decide) (by decide) (by decide)
  have hcond1 : evalCond .s rb1.rflags = false := hsf1
  simp only [hcond1, Bool.false_eq_true, ↓reduceIte] at hjcc1
  rw [show BitVec.ofNat 64 ([0x78#8, 0x0d#8] : List (BitVec 8)).length = 2#64 from rfl,
    show base + 2#64 + 2#64 = base + 4#64 by bv_omega] at hjcc1
  refine step_bind hc2 hjcc1 (by sep_perm) ?_
  -- Step 3: je +0x23 (not taken -> base + 6)
  have hjcc2 := step_jcc_rel (cfg := cfg) (pc := base + 4#64) (disp := 0x23#64)
    (bs := [0x74#8, 0x23#8]) (cc := .e) (rb := rb1) (hext _) (by decide) (by decide) (by decide)
  have hcond2 : evalCond .e rb1.rflags = false := hzf1
  simp only [hcond2, Bool.false_eq_true, ↓reduceIte] at hjcc2
  rw [show BitVec.ofNat 64 ([0x74#8, 0x23#8] : List (BitVec 8)).length = 2#64 from rfl,
    show base + 4#64 + 2#64 = base + 6#64 by bv_omega] at hjcc2
  refine step_bind hc4 hjcc2 (by sep_perm) ?_
  -- Step 4: movl $0, __malloc_lock(%rip)
  have hst := step_movl_rip_imm0 (cfg := cfg) (pc := base + 6#64) (addr := pl.symAddr "__malloc_lock")
    (b0 := b0) (b1 := b1) (b2 := b2) (b3 := b3) (rb := rb1) (oldVal := oldLock) (hext _) hLockAddr
  rw [show base + 6#64 + 10#64 = base + 0x10#64 by bv_omega] at hst
  refine step_bind hc6 hst (by sep_perm) ?_
  -- Step 5: ret
  have hrsp1 : rb1.readReg64 .rsp = rsp := by simp [X86Regs.readReg64, hp1.1, rsp]
  have hret := step_ret (cfg := cfg) (pc := base + 0x10#64) (retAddr := retAddr) (rb := rb1) (q := .full) (hext _)
  rw [hrsp1] at hret
  refine X86.Reaches.conseq (by dsimp only [rsp, X86.retSlot]; sep_perm) (fun pc' => ?_)
    (X86.Reaches.frame
      (X86.stackBytes rsp cap ∗ X86.ptsToU32 (pl.symAddr "__malloc_lock") .full 0#32 ∗
        tlsRes none ∗ x86V4Arch.ditInv .erased)
      (step_with_code hc10 hret))
  have hpres : SysvPreserved sysv6Cc rb (rb1.writeReg64 .rsp (rsp + 8#64)) := by
    refine sysvPreserved_of_same_calleeSaved rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [show (rb1.writeReg64 .rsp (rsp + 8#64)).rflags.df = rb1.rflags.df from rfl, hp1.2.2.2.1]; rfl
    all_goals simp [X86Regs.readReg64, X86Regs.writeReg64, hp1.1, RegFile.get, RegFile.set]
  exact finish_fnSpec_post (PostFn := fun _ => X86.ptsToU32 (pl.symAddr "__malloc_lock") .full 0#32) hpres
    (by dsimp only [rsp, X86.retSlot]; sep_perm :
      _ ⊢ (⌜pc' = retAddr⌝ ∗ X86.regsOwn (rb1.writeReg64 .rsp (rsp + 8#64)) ∗
        X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
        X86.ptsToU32 (pl.symAddr "__malloc_lock") .full 0#32) ∗
        (X86.codeAt base slice ∗ tlsRes none ∗ x86V4Arch.ditInv .erased))

end VerifiedLibraries.MallocngX86
