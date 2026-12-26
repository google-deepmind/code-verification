/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.ABI.Contract
public import ProofLib.X86.Object.ObjUnit
public import VerifiedLibraries.CxxAbiX86.Proofs.StepHelpers
public import VerifiedLibraries.LibcxxX86.Proofs.StepHelpers
public import VerifiedLibraries.LibcxxX86.Proofs.SeqHelpers
public import VerifiedLibraries.LibcxxX86.Proofs.Containers.RbPtrTreeAt
import ProofLib.X86.Sep.Tactics

set_option autoImplicit false

/-!
# Shared Fused Atom-Stepping Helpers (`VerifiedLibraries.LibcxxX86.Proofs.Runtime.AtomSteps`)

Reusable, zero-`letFun` single-instruction stepping helpers and `CodeAtom` return combinators
shared across the `std::__tree` and `std::string` runtime proofs.
-/

public section

namespace VerifiedLibraries.LibcxxX86

open AtomSep (Dfrac)
open X86 X86.ObjLink ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open VerifiedLibraries.Libcxx.Pure
open VerifiedLibraries.CxxAbiX86.Helpers
open VerifiedLibraries.LibcxxX86.Helpers
open scoped X86.SepNotation

theorem finish_ret_drop_r {cfg : RunCfg} {pc retAddr : BitVec 64} {cap : Nat}
    {C Pre PostRes Drop : X86.SepProp} {postFun : X86Regs → X86.SepProp} {rb rbPre : X86Regs}
    [X86.SepPersistent C]
    (hext : cfg.prog.externAt? pc = none) (hcRet : C ⊢ X86.codeAt pc [0xc3#8])
    (hrsp : rbPre.readReg64 .rsp = rb.readReg64 .rsp)
    (hpres : SysvPreserved sysv6Cc rb (rbPre.writeReg64 .rsp (rb.readReg64 .rsp + 8#64)))
    (hpre : Pre ⊢ ((C ∗ X86.regsOwn rbPre ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
      X86.stackBytes (rb.readReg64 .rsp) cap ∗ PostRes) ∗ Drop))
    (hpost : PostRes ⊢ postFun (rbPre.writeReg64 .rsp (rb.readReg64 .rsp + 8#64))) :
    X86.Reaches cfg pc Pre
      (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
        X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗ postFun rb') :=
  finish_ret_step hext hcRet hrsp hpres (X86.Entails.trans hpre (X86.sepConj_elim_left _ _)) hpost

theorem sysvPreserved_ret_r {rb rbPre : X86Regs}
    (hdf : rbPre.rflags.df = rb.rflags.df)
    (hrbx : rbPre.readReg64 .rbx = rb.readReg64 .rbx)
    (hrbp : rbPre.readReg64 .rbp = rb.readReg64 .rbp)
    (hr12 : rbPre.readReg64 .r12 = rb.readReg64 .r12)
    (hr13 : rbPre.readReg64 .r13 = rb.readReg64 .r13)
    (hr14 : rbPre.readReg64 .r14 = rb.readReg64 .r14)
    (hr15 : rbPre.readReg64 .r15 = rb.readReg64 .r15) :
    SysvPreserved sysv6Cc rb (rbPre.writeReg64 .rsp (rb.readReg64 .rsp + 8#64)) :=
  sysvPreserved_of_same_calleeSaved (readReg64_writeReg64_eq _ _ _) hdf
    (by rw [readReg64_writeReg64_ne _ (by decide)]; exact hrbx)
    (by rw [readReg64_writeReg64_ne _ (by decide)]; exact hrbp)
    (by rw [readReg64_writeReg64_ne _ (by decide)]; exact hr12)
    (by rw [readReg64_writeReg64_ne _ (by decide)]; exact hr13)
    (by rw [readReg64_writeReg64_ne _ (by decide)]; exact hr14)
    (by rw [readReg64_writeReg64_ne _ (by decide)]; exact hr15)

theorem readRets_writeRsp_r {rbPre : X86Regs} {newRsp v : BitVec 64}
    (hrax : rbPre.readReg64 .rax = v) :
    readCallConvRets sysv6Cc (rbPre.writeReg64 .rsp newRsp) = [.int .w64 v] := by
  change [Val.int .w64 ((rbPre.writeReg64 .rsp newRsp).readReg64 .rax)] = [Val.int .w64 v]
  rw [readReg64_writeReg64_ne _ (by decide), hrax]

/-- `setcc [base + disp]` writing into a 1-byte uninitialized memory cell (`ptsToUninit addr 1`). -/
theorem step_setcc_mem8_uninit {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {cc : CondCode} {base : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.setcc cc (.mem { base := some base, disp := disp }), bs.length)) :
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToUninit (rb.readReg64 base + disp) 1)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn rb ∗
        X86.ptsToU8 (rb.readReg64 base + disp) .full (if evalCond cc rb.rflags then 1#8 else 0#8)) := by
  refine X86.Reaches.conseq (by sep_perm) (fun _ => ?_)
    (X86.Reaches.step_mem_write_uninit (cfg := cfg) (pc := pc) (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := rb.readReg64 base + disp) (bs := bs)
      (inst := .setcc cc (.mem { base := some base, disp := disp }))
      (rb := rb) (rb' := rb) (bsNew := [if evalCond cc rb.rflags then 1#8 else 0#8])
      (ug := 0#16) (uf := RFlagsMask.none) hext hpos hle15 hdec fun s hst hrip hrb hcan => ?_)
  · refine X86.sepConj_mono_right _ ?_
    rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun rbFinal => ?_
    rw [X86.sepConj_assoc]; refine X86.pure_sepConj_elim_left fun hag => ?_
    rw [X86Regs.agreeExcept_zero_iff.mp hag]; exact X86.Entails.rfl
  · subst hrip; subst hrb
    have haddr : evalAddr s { base := some base, disp := disp } bs.length = s.readReg64 base + disp := by
      simp [evalAddr, evalEffectiveOffset, CpuState.readReg64]
    have hcan1 : s.mem.canWrite (s.readReg64 base + disp) 1 = true := hcan
    have hwr : writeOpSize s.mem .B8 (s.readReg64 base + disp) (if evalCond cc s.rflags then 1#64 else 0#64) =
        some (s.mem.write8 (s.readReg64 base + disp) (if evalCond cc s.rflags then 1#8 else 0#8)) := by
      cases hc : evalCond cc s.rflags <;> simp [writeOpSize, hcan1]
    have hev : X86.execInstPure (.setcc cc (.mem { base := some base, disp := disp })) bs.length s =
        EvalResult.pure ((s.setMem (s.mem.write8 (s.readReg64 base + disp)
          (if evalCond cc s.rflags then 1#8 else 0#8))).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
      simp [execInstPure, execInstWithSvc, writeRmOperand, haddr, hwr]
    rw [hev]
    obtain ⟨hp, ha, hr, hc⟩ := write8_mem_props s.mem (s.readReg64 base + disp)
      (if evalCond cc s.rflags then 1#8 else 0#8)
    exact ⟨hst, rfl, rfl, hp, ha, hr, hc, rfl, rfl, rfl, rfl, rfl⟩

/-- `movb $imm, [base + disp]` writing into a 1-byte uninitialized memory cell (`ptsToUninit addr 1`). -/
theorem step_mov_mem8_imm_uninit {cfg : RunCfg} {pc disp imm : BitVec 64} {bs : List (BitVec 8)}
    {base : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .B8 (.mem { base := some base, disp := disp }) (.imm imm), bs.length)) :
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToUninit (rb.readReg64 base + disp) 1)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn rb ∗ X86.ptsToU8 (rb.readReg64 base + disp) .full (imm.truncate 8)) := by
  refine X86.Reaches.conseq (by sep_perm) (fun _ => ?_)
    (X86.Reaches.step_mem_write_uninit (cfg := cfg) (pc := pc) (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := rb.readReg64 base + disp) (bs := bs)
      (inst := .mov .B8 (.mem { base := some base, disp := disp }) (.imm imm))
      (rb := rb) (rb' := rb) (bsNew := [imm.truncate 8])
      (ug := 0#16) (uf := RFlagsMask.none) hext hpos hle15 hdec fun s hst hrip hrb hcan => ?_)
  · refine X86.sepConj_mono_right _ ?_
    rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun rbFinal => ?_
    rw [X86.sepConj_assoc]; refine X86.pure_sepConj_elim_left fun hag => ?_
    rw [X86Regs.agreeExcept_zero_iff.mp hag]; exact X86.Entails.rfl
  · subst hrip; subst hrb
    have haddr : evalAddr s { base := some base, disp := disp } bs.length = s.readReg64 base + disp := by
      simp [evalAddr, evalEffectiveOffset, CpuState.readReg64]
    have htr : (imm &&& opSizeMask .B8).truncate 8 = imm.truncate 8 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_and, hi, decide_true,
        Bool.true_and, opSizeMask]
      have hm : (0xff#64 : BitVec 64).getLsbD i = true := by
        rw [BitVec.getLsbD_ofNat]; simp only [show i < 64 by omega, decide_true, Bool.true_and]
        have h2 : (0xff : Nat) = 2 ^ 8 - 1 := by decide
        rw [h2, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hi
      rw [hm, Bool.and_true]
    have hcan1 : s.mem.canWrite (s.readReg64 base + disp) 1 = true := hcan
    have hwr : writeOpSize s.mem .B8 (s.readReg64 base + disp) (imm &&& opSizeMask .B8) =
        some (s.mem.write8 (s.readReg64 base + disp) (imm.truncate 8)) := by
      simp [writeOpSize, OpSize.bytes, htr, hcan1]
    have hev : X86.execInstPure (.mov .B8 (.mem { base := some base, disp := disp }) (.imm imm)) bs.length s =
        EvalResult.pure ((s.setMem (s.mem.write8 (s.readReg64 base + disp) (imm.truncate 8))).setRip
          (s.rip + BitVec.ofNat 64 bs.length)) := by
      simp [execInstPure, execInstWithSvc, readOperand, writeRmOperand, haddr, hwr]
    rw [hev]
    obtain ⟨hp, ha, hr, hc⟩ := write8_mem_props s.mem (s.readReg64 base + disp) (imm.truncate 8)
    exact ⟨hst, rfl, rfl, hp, ha, hr, hc, rfl, rfl, rfl, rfl, rfl⟩

/-- Zero-`letFun` `cmp a, b` (64-bit reg-reg). -/
theorem step_cmp_rr_clean {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {a b : Reg64} {rb : X86Regs} {va vb : BitVec 64}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .cmp .Q64 (.reg a) (.reg b), bs.length))
    (ha : rb.readReg64 a = va) (hb : rb.readReg64 b = vb) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn { rb with rflags := (computeSub .Q64 va vb false rb.rflags.df).2 }) := by
  have h := step_cmp_reg64_reg64 (cfg := cfg) (pc := pc) (bs := bs) (a := a) (b := b)
    (rb := rb) hext hpos hle15 hdec
  rw [ha, hb] at h; exact h

/-- Zero-`letFun` `cmp reg, [base + disp]` (64-bit). -/
theorem step_cmp_rm64_clean {cfg : RunCfg} {pc disp v : BitVec 64}
    {bs : List (BitVec 8)} {reg base : Reg64} {rb : X86Regs} {q : Dfrac} {vr vb : BitVec 64}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .cmp .Q64 (.reg reg) (.mem { base := some base, disp := disp }), bs.length))
    (hr : rb.readReg64 reg = vr) (hb : rb.readReg64 base = vb) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU64 (vb + disp) q v)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn { rb with rflags := (computeSub .Q64 vr v false rb.rflags.df).2 } ∗
        X86.ptsToU64 (vb + disp) q v) := by
  have h := step_cmp_reg64_mem64 (cfg := cfg) (pc := pc) (disp := disp) (v := v)
    (bs := bs) (reg := reg) (base := base) (rb := rb) (q := q) hext hpos hle15 hdec
  rw [hr, hb] at h; exact h

/-- Zero-`letFun` `cmpb $0, [base + disp]` (8-bit memory compare against 0). -/
theorem step_cmp_m8_0_clean {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {base : Reg64} {rb : X86Regs} {q : Dfrac} {vb : BitVec 64} {b : BitVec 8}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .cmp .B8 (.mem { base := some base, disp := disp }) (.imm 0#64), bs.length))
    (hb : rb.readReg64 base = vb) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU8 (vb + disp) q b)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn { rb with rflags := (computeSub .B8 (b.zeroExtend 64) 0#64 false rb.rflags.df).2 } ∗
        X86.ptsToU8 (vb + disp) q b) := by
  have h := step_cmp_mem8_imm (cfg := cfg) (pc := pc) (disp := disp) (imm := 0#64)
    (bs := bs) (base := base) (rb := rb) (q := q) (b := b) hext hpos hle15 hdec
  rw [hb] at h
  have h0 : (0#64 : BitVec 64) &&& 0xff#64 = 0#64 := rfl
  rw [h0] at h
  exact h

/-- Zero-`letFun` `cmp reg, imm` (64-bit). -/
theorem step_cmp_ri_clean {cfg : RunCfg} {pc imm : BitVec 64} {bs : List (BitVec 8)}
    {r : Reg64} {rb : X86Regs} {vr : BitVec 64}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .cmp .Q64 (.reg r) (.imm imm), bs.length))
    (hr : rb.readReg64 r = vr) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn { rb with rflags := (computeSub .Q64 vr imm false rb.rflags.df).2 }) := by
  have h := step_cmp_reg64_imm (cfg := cfg) (pc := pc) (imm := imm) (bs := bs) (r := r)
    (rb := rb) hext hpos hle15 hdec
  rw [hr] at h; exact h

/-- Zero-`letFun` `add r, imm` (64-bit). -/
theorem step_add_ri_clean {cfg : RunCfg} {pc imm : BitVec 64} {bs : List (BitVec 8)}
    {r : Reg64} {rb : X86Regs} {vr : BitVec 64}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .add .Q64 (.reg r) (.imm imm), bs.length))
    (hr : rb.readReg64 r = vr) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn { rb.writeReg64 r (vr + imm) with
          rflags := (computeAdd .Q64 vr imm false rb.rflags.df).2 }) := by
  have h := step_add_reg64_imm (cfg := cfg) (pc := pc) (imm := imm) (bs := bs) (r := r)
    (rb := rb) hext hpos hle15 hdec
  rw [hr] at h; simpa only [add64_compute_val] using h

/-- Zero-`letFun` `sub r, imm` (64-bit). -/
theorem step_sub_ri_clean {cfg : RunCfg} {pc imm : BitVec 64} {bs : List (BitVec 8)}
    {r : Reg64} {rb : X86Regs} {vr : BitVec 64}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .sub .Q64 (.reg r) (.imm imm), bs.length))
    (hr : rb.readReg64 r = vr) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn { rb.writeReg64 r (vr - imm) with
          rflags := (computeSub .Q64 vr imm false rb.rflags.df).2 }) := by
  have h := step_sub_reg64_imm (cfg := cfg) (pc := pc) (imm := imm) (bs := bs) (r := r)
    (rb := rb) hext hpos hle15 hdec
  rw [hr] at h; simpa only [sub64_compute_val] using h

/-- Zero-`letFun` `sub dst, src` (64-bit). -/
theorem step_sub_rr_clean {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst src : Reg64} {rb : X86Regs} {vd vs : BitVec 64}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .sub .Q64 (.reg dst) (.reg src), bs.length))
    (hd : rb.readReg64 dst = vd) (hs : rb.readReg64 src = vs) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn { rb.writeReg64 dst (vd - vs) with
          rflags := (computeSub .Q64 vd vs false rb.rflags.df).2 }) := by
  have h := step_sub_reg64_reg64 (cfg := cfg) (pc := pc) (bs := bs) (dst := dst) (src := src)
    (rb := rb) hext hpos hle15 hdec
  rw [hd, hs] at h; simpa only [sub64_compute_val] using h

/-- Zero-`letFun` `setcc [base + disp]` (initialized byte). -/
theorem step_setcc_m8_clean {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {cc : CondCode} {base : Reg64} {rb : X86Regs} {vb : BitVec 64} {bOld : BitVec 8}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.setcc cc (.mem { base := some base, disp := disp }), bs.length))
    (hb : rb.readReg64 base = vb) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU8 (vb + disp) .full bOld)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn rb ∗
        X86.ptsToU8 (vb + disp) .full (if evalCond cc rb.rflags then 1#8 else 0#8)) := by
  have h := step_setcc_mem8 (cfg := cfg) (pc := pc) (disp := disp) (bs := bs)
    (cc := cc) (base := base) (rb := rb) (bOld := bOld) hext hpos hle15 hdec
  rw [hb] at h; exact h

/-- Extract a duplicate `⌜RbNodeAddrWf n⌝` from `RbNodePay pay n d`. -/
theorem rbNodePay_wf_dup {α : Type} {pay : BitVec 64 → α → X86.SepProp} {n : BitVec 64} {d : α} :
    RbNodePay pay n d ⊢ ⌜RbNodeAddrWf n⌝ ∗ RbNodePay pay n d := by
  dsimp only [RbNodePay]
  refine X86.pure_sepConj_elim_left fun hwf =>
    X86.pure_sepConj_intro_left hwf (X86.pure_sepConj_intro_left hwf X86.Entails.rfl)

/-- Extract a duplicate `⌜RbNodeAddrWf n⌝` from `RbPtrTreeOwn pay par (.node n b d l r)`. -/
theorem rbPtrTreeOwn_node_wf_dup {α : Type} {pay : BitVec 64 → α → X86.SepProp}
    {par n : BitVec 64} {b : Bool} {d : α} {l r : RbPtrTree α} :
    RbPtrTreeOwn pay par (.node n b d l r) ⊢
      ⌜RbNodeAddrWf n⌝ ∗ RbPtrTreeOwn pay par (.node n b d l r) := by
  dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn]
  refine X86.Entails.trans (by sep_perm : _ ⊢ (RbNodePay pay n d ∗ _)) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ rbNodePay_wf_dup) ?_
  sep_perm

/-- Color byte helper: `if b then 1#8 else 0#8 = 0#8 ↔ b = false`. -/
theorem colorByte_eq_zero_iff (b : Bool) : ((if b then 1#8 else 0#8) = 0#8) ↔ b = false := by
  cases b <;> decide

/-- Color byte helper: `((if b then 1#8 else 0#8) ≠ 0#8) ↔ b = true`. -/
theorem colorByte_ne_zero_iff (b : Bool) : ((if b then 1#8 else 0#8) ≠ 0#8) ↔ b = true := by
  cases b <;> decide

/-- `evalCond .ne` after `cmpb $0, [mem]` on a color byte `if b then 1#8 else 0#8` equals `b`. -/
theorem evalCond_ne_colorByte (b : Bool) (df : Bool) :
    evalCond .ne (computeSub .B8 ((if b then 1#8 else 0#8).zeroExtend 64) 0#64 false df).2 = b := by
  cases b <;> cases df <;> decide

/-- `evalCond .e` after `cmpb $0, [mem]` on a color byte `if b then 1#8 else 0#8` equals `!b`. -/
theorem evalCond_e_colorByte (b : Bool) (df : Bool) :
    evalCond .e (computeSub .B8 ((if b then 1#8 else 0#8).zeroExtend 64) 0#64 false df).2 = !b := by
  cases b <;> cases df <;> decide

/-- `RbBalPost` introduction helper from a plugged zipper `zctx` and subtree `sub` satisfying
    `RbInv`, `AllPtrsNe endNode`, and preserving `toEntries`. -/
theorem rbBalPost_intro {α : Type} {pay : BitVec 64 → α → X86.SepProp}
    {endNode : BitVec 64} {refTree newTree : RbPtrTree α}
    (hent : newTree.toEntries = refTree.toEntries)
    (hinv : newTree.RbInv)
    (hne : newTree.AllPtrsNe endNode) :
    X86.ptsToU64 endNode .full newTree.rootPtr ∗ RbPtrTreeOwn pay endNode newTree ⊢
      RbBalPost pay endNode refTree := by
  unfold RbBalPost
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ newTree)
  exact X86.pure_sepConj_intro_left ⟨hent, hinv, hne⟩ X86.Entails.rfl

/-- Fold `ptsToU64 endNode .full (rbPlugZipper zctx sub).rootPtr`, `RbPtrZipperOwn`, and
    `RbPtrTreeOwn` directly into `RbBalPost` when `sub` is well-colored and has matching `bh`. -/
theorem rbBalPost_of_zipper {α : Type} {pay : BitVec 64 → α → X86.SepProp}
    {endNode : BitVec 64} {refTree sub : RbPtrTree α} {zctx : List (RbPtrStep α)} {bh : Nat}
    (hent : (rbPlugZipper zctx sub).toEntries = refTree.toEntries)
    (hsubCwf : sub.ColorWf) (hsubBh : sub.blackHeight? = some bh)
    (hcompat : RbZipperCompat zctx sub.isBlackRoot)
    (hzCwf : RbZipperColorWf zctx) (hzBh : RbZipperBh zctx bh)
    (hne : (rbPlugZipper zctx sub).AllPtrsNe endNode) :
    X86.ptsToU64 endNode .full (rbPlugZipper zctx sub).rootPtr ∗
      RbPtrZipperOwn pay endNode sub.rootPtr zctx ∗
      RbPtrTreeOwn pay (rbZipperPar endNode zctx) sub ⊢
      RbBalPost pay endNode refTree := by
  have hinv : (rbPlugZipper zctx sub).RbInv :=
    rbPlugZipper_rbInv hsubCwf hsubBh hzCwf hzBh hcompat
  refine X86.Entails.trans ?_ (rbBalPost_intro hent hinv hne)
  exact X86.sepConj_mono_right _
    (X86.Entails.trans (by sep_perm) (rbPtrZipperOwn_plug pay endNode zctx sub))

end VerifiedLibraries.LibcxxX86

end
