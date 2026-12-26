/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/


module

public import ProofLib.X86.ABI.Contract
public import ProofLib.X86.Object.ObjUnit
public import ProofLib.X86.Lowering.Placement
public import ProofLib.X86.Lowering.CertReloc
public import ProofLib.X86.SymExec.StepShapes
public import VerifiedLibraries.RustStdX86.Generated.RustStdX86Atoms
public import VerifiedLibraries.RustStdX86.Proofs.Spec
public import VerifiedLibraries.RustStdX86.Proofs.StepHelpers
public import VerifiedLibraries.RustStdX86.Proofs.StepExtras
public import VerifiedLibraries.RustStdX86.Proofs.LangStartDefs

/-!
# Shared Step, Relocation, & Stack Helpers for `std::rt::lang_start_internal`
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 2000

public section

namespace VerifiedLibraries.RustStdX86

open AtomSep (Dfrac)
open X86 X86.ObjLink
open ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open VerifiedLibraries.RustStdX86.Helpers
open scoped X86.SepNotation

/-! ## 2. Private Step, Relocation, & Calling Helpers -/

abbrev ripRelAddr (disp : BitVec 64) : MemAddr :=
  { ripRel := true, disp := disp }

abbrev sibAddr (base idx : Reg64) (sc : Scale) (disp : BitVec 64) : MemAddr :=
  { base := some base, index := some (idx, sc), disp := disp }

theorem bv64_and_mask64_ls (x : BitVec 64) : x &&& 0xffffffffffffffff#64 = x := by
  change x &&& BitVec.allOnes 64 = x; exact BitVec.and_allOnes

theorem bv64_and_mask32_trunc_ls (x : BitVec 64) :
    (x &&& 0xffffffff#64).truncate 32 = x.truncate 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hm : (0xffffffff#64 : BitVec 64) = BitVec.setWidth 64 (BitVec.allOnes 32) := rfl
  change (BitVec.setWidth 32 (x &&& 0xffffffff#64)).getLsbD i = (BitVec.setWidth 32 x).getLsbD i
  rw [hm, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_and,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
  simp [hi, show i < 64 by omega]

theorem bv64_and_mask8_trunc_ls (x : BitVec 64) :
    (x &&& 0xff#64).truncate 8 = x.truncate 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hm : (0xff#64 : BitVec 64) = BitVec.setWidth 64 (BitVec.allOnes 8) := rfl
  change (BitVec.setWidth 8 (x &&& 0xff#64)).getLsbD i = (BitVec.setWidth 8 x).getLsbD i
  rw [hm, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_and,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
  simp [hi, show i < 64 by omega]

theorem leBytes128_len_ls (v : BitVec 128) : (AsmCore.leBytes128 v).length = 16 := rfl
theorem le16_pow64_ls : 16 ≤ 2 ^ 64 :=
  Nat.le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by decide) (by decide : 4 ≤ 64))
theorem le8_pow64_ls : 8 ≤ 2 ^ 64 := Nat.le_trans (by decide : 8 ≤ 16) le16_pow64_ls
theorem le4_pow64_ls : 4 ≤ 2 ^ 64 := Nat.le_trans (by decide : 4 ≤ 16) le16_pow64_ls
theorem le1_pow64_ls : 1 ≤ 2 ^ 64 := Nat.le_trans (by decide : 1 ≤ 16) le16_pow64_ls

theorem mem_write_pure_obligations_ls {s : X86.State} {nextPc addr : BitVec 64}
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
  ⟨hrun, rfl, hreg, fun a => X86.mem_writeBytes_perm s.mem addr bs a,
   fun a => X86.mem_writeBytes_anon s.mem addr bs a,
   X86.mem_writeBytes_in s.mem addr bs hlen,
   fun _ hout => X86.mem_writeBytes_cells_out s.mem addr bs hlen hout,
   rfl, rfl, rfl, rfl, rfl⟩

theorem elim_agreeExcept_zero_ls {rb : X86Regs} {R : X86.SepProp} :
    (∃ₛ rb' : X86Regs, ⌜X86Regs.agreeExcept 0#16 .none rb rb'⌝ ∗ X86.regsOwn rb') ∗ R ⊢
      X86.regsOwn rb ∗ R := by
  refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
  refine X86.sepExists_elim fun rb' => ?_
  refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) ?_
  refine X86.pure_sepConj_elim_left fun hag => ?_
  rw [X86Regs.agreeExcept_zero_iff.mp hag]
  exact X86.Entails.rfl

theorem elim_agreeExcept_zero_pure_ls {rb : X86Regs} :
    (∃ₛ rb' : X86Regs, ⌜X86Regs.agreeExcept 0#16 .none rb rb'⌝ ∗ X86.regsOwn rb') ⊢
      X86.regsOwn rb := by
  refine X86.sepExists_elim fun rb' => X86.pure_sepConj_elim_left fun hag => ?_
  rw [X86Regs.agreeExcept_zero_iff.mp hag]
  exact X86.Entails.rfl

theorem le152_pow64_ls : 152 ≤ 2 ^ 64 :=
  Nat.le_trans (by decide : 152 ≤ 2 ^ 8) (Nat.pow_le_pow_right (by decide) (by decide : 8 ≤ 64))
theorem le232_pow64_ls : 232 ≤ 2 ^ 64 :=
  Nat.le_trans (by decide : 232 ≤ 2 ^ 8) (Nat.pow_le_pow_right (by decide) (by decide : 8 ≤ 64))

theorem ls_bytes_len : langStartInternalAtom.bytes.length = 1449 := by decide +kernel

instance : X86.SepPersistent (x86V4Arch.ditInv default) := X86.sepPersistent_emp

theorem rsp_not_mem_sysv6_argLocs : X86Loc.gpr .rsp ∉ sysv6Cc.argLocs := by
  intro h; simp [sysv6Cc, mkX86Cc] at h

theorem sysv_df_eq {rb rb' : X86Regs} {v : BitVec 64}
    (h : SysvPreserved sysv6Cc (rb.writeReg64 .rsp v) rb') (hdf : rb.rflags.df = false) :
    rb'.rflags.df = false := h.2.1.trans hdf

theorem bv64_zext32_and_mask32 (x : BitVec 32) :
    x.zeroExtend 64 &&& 0xffffffff#64 = x.zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hm : (0xffffffff#64 : BitVec 64) = BitVec.setWidth 64 (BitVec.allOnes 32) := rfl
  change (BitVec.setWidth 64 x &&& 0xffffffff#64).getLsbD i = (BitVec.setWidth 64 x).getLsbD i
  rw [hm, BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
  by_cases h32 : i < 32
  · simp [h32, hi]
  · have hlt : x.toNat < 2 ^ i := Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) (by omega))
    have hf : x.getLsbD i = false := Nat.testBit_lt_two_pow hlt
    simp [h32, hi, hf]

theorem bv64_zext8_and_mask8 (x : BitVec 8) :
    x.zeroExtend 64 &&& 0xff#64 = x.zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hm : (0xff#64 : BitVec 64) = BitVec.setWidth 64 (BitVec.allOnes 8) := rfl
  change (BitVec.setWidth 64 x &&& 0xff#64).getLsbD i = (BitVec.setWidth 64 x).getLsbD i
  rw [hm, BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
  by_cases h8 : i < 8
  · simp [h8, hi]
  · have hlt : x.toNat < 2 ^ i := Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) (by omega))
    have hf : x.getLsbD i = false := Nat.testBit_lt_two_pow hlt
    simp [h8, hi, hf]

theorem bv64_sub_fff_mask32_eq_zero (x : BitVec 32)
    (h : (x.zeroExtend 64 - 0xffffffff#64) &&& 0xffffffff#64 = 0#64) : x = 0xffffffff#32 := by
  have h32 : (x.zeroExtend 64 - 0xffffffff#64).truncate 32 = 0#32 := by
    have := congrArg (BitVec.truncate 32) h; rwa [bv64_and_mask32_trunc_ls] at this
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt
  have h1 : ((x.zeroExtend 64 - 0xffffffff#64).truncate 32).toNat = 0 := congrArg BitVec.toNat h32
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_sub,
    BitVec.toNat_ofNat] at h1 ⊢
  omega

theorem sysv_reg_eq {rb rb' : X86Regs} {v : BitVec 64}
    (h : SysvPreserved sysv6Cc (rb.writeReg64 .rsp v) rb') (reg : Reg64)
    (hmem : X86Loc.gpr reg ∈ sysv6Cc.preservedLocs := by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
    (hne : reg ≠ .rsp := by decide) :
    rb'.readReg64 reg = rb.readReg64 reg := by
  have h1 := h.2.2 (X86Loc.gpr reg) hmem
  change Val.int .w64 (rb'.readReg64 reg) = Val.int .w64 ((rb.writeReg64 .rsp v).readReg64 reg) at h1
  have h2 : rb'.readReg64 reg = (rb.writeReg64 .rsp v).readReg64 reg := by
    injection h1 with _ h2
  rwa [readReg64_writeReg64_of_ne _ hne.symm] at h2

theorem ls_noReloc {pl : LinkPlacement} {slice : List (BitVec 8)}
    (hreal : codeAtomRealizesSlice langStartInternalAtom pl slice = true)
    (off len : Nat) (sub : List (BitVec 8))
    (hno : sliceHasNoReloc langStartInternalAtom.relocs off len = true)
    (heq : (langStartInternalAtom.bytes.drop off).take len = sub)
    (hoff : off + len ≤ 1449 := by omega) :
    X86.codeAt (pl.atomAddr langStartInternalAtom.id) slice ⊢
      X86.codeAt (pl.atomAddr langStartInternalAtom.id + BitVec.ofNat 64 off) sub :=
  codeAt_atom_noReloc_eq hreal hno (by rw [ls_bytes_len]; exact hoff) heq

theorem step_call_bind_frame_ls {cfg : RunCfg} {pc nextPc : BitVec 64}
    {P0 P1 PFrame : X86.SepProp} {Q1 : X86Regs → X86.SepProp} {Q : BitVec 64 → X86.SepProp}
    (hpre : P0 ⊢ P1 ∗ PFrame)
    (hcall : X86.Reaches cfg pc P1 (fun pc' => ⌜pc' = nextPc⌝ ∗ ∃ₛ rb' : X86Regs, Q1 rb'))
    (hk : ∀ rb' : X86Regs, X86.Reaches cfg nextPc (Q1 rb' ∗ PFrame) Q) :
    X86.Reaches cfg pc P0 Q := by
  refine X86.Reaches.trans (X86.Reaches.mono_pre hpre (X86.Reaches.frame PFrame hcall)) ?_
  intro pc'
  refine X86.Reaches.mono_pre (by sep_perm :
    (⌜pc' = nextPc⌝ ∗ (∃ₛ rb' : X86Regs, Q1 rb')) ∗ PFrame ⊢
      ⌜pc' = nextPc⌝ ∗ ((∃ₛ rb' : X86Regs, Q1 rb') ∗ PFrame)) ?_
  refine X86.reaches_pure_elim fun hpc => ?_
  subst hpc
  refine X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
  exact X86.reaches_exists_elim hk

theorem mem_read64_of_leBytes64_ls {m : AsmCore.Memory} {addr v : BitVec 64}
    (h : ∀ i (hi : i < (AsmCore.leBytes64 v).length),
      m.read8 (addr + BitVec.ofNat 64 i) = (AsmCore.leBytes64 v)[i]) :
    m.read64 addr = v := by
  have hb : ∀ i : Nat, i < 8 → m.read8 (addr + BitVec.ofNat 64 i) = v.extractLsb' (8 * i) 8 := by
    intro i hi
    have := h i (by simp [AsmCore.leBytes64]; omega)
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;>
      first | (simpa [AsmCore.leBytes64] using this) | omega
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [AsmCore.Mem.read64, BitVec.add_zero,
    show m.read8 addr = v.extractLsb' 0 8 from by simpa [BitVec.add_zero] using hb 0 (by omega),
    hb 1 (by omega), hb 2 (by omega), hb 3 (by omega),
    hb 4 (by omega), hb 5 (by omega), hb 6 (by omega), hb 7 (by omega),
    BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  grind

theorem mem_read32_of_leBytes32_ls {m : AsmCore.Memory} {addr : BitVec 64} {v : BitVec 32}
    (h : ∀ i (hi : i < (AsmCore.leBytes32 v).length),
      m.read8 (addr + BitVec.ofNat 64 i) = (AsmCore.leBytes32 v)[i]) :
    m.read32 addr = v := by
  have hb : ∀ i : Nat, i < 4 → m.read8 (addr + BitVec.ofNat 64 i) = v.extractLsb' (8 * i) 8 := by
    intro i hi
    have := h i (by simp [AsmCore.leBytes32]; omega)
    rcases i with _ | _ | _ | _ | i <;>
      first | (simpa [AsmCore.leBytes32] using this) | omega
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [AsmCore.Mem.read32, BitVec.add_zero,
    show m.read8 addr = v.extractLsb' 0 8 from by simpa [BitVec.add_zero] using hb 0 (by omega),
    hb 1 (by omega), hb 2 (by omega), hb 3 (by omega),
    BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  grind

theorem step_lock_cmpxchg_rip64_eq {cfg : RunCfg} {pc disp : BitVec 64}
    {bs : List (BitVec 8)} {src : Reg64} {rb : X86Regs} {oldVal : BitVec 64}
    (hNoExt : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.lockCmpxchg .Q64 (ripRelAddr disp) (.reg src), bs.length))
    (hEq : rb.readReg64 .rax = oldVal) :
    let addr := pc + BitVec.ofNat 64 bs.length + disp
    let newVal := rb.readReg64 src
    let rf := (computeSub .Q64 oldVal oldVal false rb.rflags.df).2
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU64 addr .full oldVal)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.setRFlags rf) ∗ X86.ptsToU64 addr .full newVal) := by
  intro addr newVal rf
  have hzf : rf.zf = true := by
    simp only [rf, computeSub, opSizeMask, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    rw [BitVec.sub_self]; decide
  refine X86.Reaches.mono_post (fun _ => X86.sepConj_mono_right _ elim_agreeExcept_zero_ls)
    (X86.Reaches.step_mem_write_ptsTo (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb.setRFlags rf)
      (bsOld := AsmCore.leBytes64 oldVal) (bsNew := AsmCore.leBytes64 newVal)
      (ug := 0#16) (uf := RFlagsMask.none)
      hNoExt hpos hle15 hdec (by simp [AsmCore.leBytes64]) fun s hrun hrip hrb hWr hRd hRdBs => ?_)
  subst hrb; subst hrip
  have hVal : s.mem.read64 addr = oldVal := mem_read64_of_leBytes64_ls hRdBs
  have hres : X86.execInstPure (.lockCmpxchg .Q64 (ripRelAddr disp) (.reg src)) bs.length s =
      EvalResult.pure (((s.setMem (s.mem.writeBytes addr (AsmCore.leBytes64 newVal))).setRFlags rf).setRip
        (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, evalCmpxchg, readRmOperand, writeRmOperand,
      evalAddr, evalEffectiveOffset, ripRelAddr, readOpSize, writeOpSize,
      CpuState.readRegSize, OpSize.bytes]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hRd8 : s.mem.canRead (s.rip + BitVec.ofNat 64 bs.length + disp) 8 = true := hRd
    have hWr8 : s.mem.canWrite (s.rip + BitVec.ofNat 64 bs.length + disp) 8 = true := hWr
    have hVal' : s.mem.read64 (s.rip + BitVec.ofNat 64 bs.length + disp) = oldVal := hVal
    have hAcc : s.readReg64 .rax = oldVal := hEq
    rw [hRd8, hVal', hAcc]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    change (if rf.zf = true then _ else _) = _
    rw [hzf]; simp only [↓reduceIte, hWr8, X86.mem_write64_eq_writeBytes]; rfl
  dsimp only; rw [hres]
  have hlen8 : (AsmCore.leBytes64 newVal).length ≤ 2 ^ 64 := by simp [AsmCore.leBytes64]
  exact ⟨hrun, rfl, rfl, fun a => X86.mem_writeBytes_perm _ _ _ a,
    fun a => X86.mem_writeBytes_anon _ _ _ a,
    X86.mem_writeBytes_in _ _ _ hlen8,
    fun a hout => X86.mem_writeBytes_cells_out _ _ _ hlen8 hout,
    rfl, rfl, rfl, rfl, rfl⟩

theorem step_mov_mem64_imm_uninit {cfg : RunCfg} {pc disp imm : BitVec 64}
    {bs : List (BitVec 8)} {base : Reg64} {rb : X86Regs}
    (hNoExt : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .Q64 (.mem (baseDispAddr base disp)) (.imm imm), bs.length)) :
    let addr := rb.readReg64 base + disp
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToUninit addr 8)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn rb ∗ X86.ptsToU64 addr .full imm) := by
  intro addr
  have hlen8 : (AsmCore.leBytes64 imm).length = 8 := by simp [AsmCore.leBytes64]
  refine X86.Reaches.mono_post (fun _ => X86.sepConj_mono_right _ elim_agreeExcept_zero_ls)
    (X86.Reaches.step_mem_write_uninit (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb) (bsNew := AsmCore.leBytes64 imm)
      (ug := 0#16) (uf := RFlagsMask.none)
      hNoExt hpos hle15 hdec fun s hrun hrip hrb hWr => ?_)
  subst hrb; subst hrip
  have hWr8 : s.mem.canWrite addr 8 = true := by rwa [hlen8] at hWr
  have hres : X86.execInstPure (.mov .Q64 (.mem (baseDispAddr base disp)) (.imm imm)) bs.length s =
      EvalResult.pure ((s.setMem (s.mem.writeBytes addr (AsmCore.leBytes64 imm))).setRip
        (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readOperand, writeRmOperand, evalAddr,
      evalEffectiveOffset, baseDispAddr, writeOpSize, OpSize.bytes, opSizeMask]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero, bv64_and_mask64_ls]
    have hWr8' : s.mem.canWrite (s.readReg64 base + disp) 8 = true := hWr8
    rw [hWr8']
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, X86.mem_write64_eq_writeBytes]
    rfl
  dsimp only; rw [hres]
  exact mem_write_pure_obligations_ls hrun rfl (by rw [hlen8]; exact le8_pow64_ls)

theorem step_mov_mem32_reg32_uninit {cfg : RunCfg} {pc disp : BitVec 64}
    {bs : List (BitVec 8)} {base src : Reg64} {rb : X86Regs}
    (hNoExt : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .D32 (.mem (baseDispAddr base disp)) (.reg src), bs.length)) :
    let addr := rb.readReg64 base + disp
    let v := (rb.readReg64 src).truncate 32
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToUninit addr 4)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn rb ∗ X86.ptsToU32 addr .full v) := by
  intro addr v
  have hlen4 : (AsmCore.leBytes32 v).length = 4 := by simp [AsmCore.leBytes32]
  refine X86.Reaches.mono_post (fun _ => X86.sepConj_mono_right _ elim_agreeExcept_zero_ls)
    (X86.Reaches.step_mem_write_uninit (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb) (bsNew := AsmCore.leBytes32 v)
      (ug := 0#16) (uf := RFlagsMask.none)
      hNoExt hpos hle15 hdec fun s hrun hrip hrb hWr => ?_)
  subst hrb; subst hrip
  have hWr4 : s.mem.canWrite addr 4 = true := by rwa [hlen4] at hWr
  have htr : (((s.readReg64 src).truncate 32).zeroExtend 64).truncate 32 = (s.readReg64 src).truncate 32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    change (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (s.readReg64 src)))).getLsbD i = _
    simp [hi]
  have hres : X86.execInstPure (.mov .D32 (.mem (baseDispAddr base disp)) (.reg src)) bs.length s =
      EvalResult.pure ((s.setMem (s.mem.writeBytes addr (AsmCore.leBytes32 v))).setRip
        (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readOperand, writeRmOperand, evalAddr,
      evalEffectiveOffset, baseDispAddr, writeOpSize, CpuState.readRegSize, CpuState.readReg32,
      OpSize.bytes, opSizeMask]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
    have hWr4' : s.mem.canWrite (s.readReg64 base + disp) 4 = true := hWr4
    have htr' : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (s.regs.get src))) = v := htr
    rw [hWr4']
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, htr',
      X86.mem_write32_eq_writeBytes]
    rfl
  dsimp only; rw [hres]
  exact mem_write_pure_obligations_ls hrun rfl (by rw [hlen4]; exact le4_pow64_ls)

theorem step_mov_mem32_imm_uninit {cfg : RunCfg} {pc disp imm : BitVec 64}
    {bs : List (BitVec 8)} {base : Reg64} {rb : X86Regs}
    (hNoExt : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .D32 (.mem (baseDispAddr base disp)) (.imm imm), bs.length)) :
    let addr := rb.readReg64 base + disp
    let v := imm.truncate 32
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToUninit addr 4)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn rb ∗ X86.ptsToU32 addr .full v) := by
  intro addr v
  have hlen4 : (AsmCore.leBytes32 v).length = 4 := by simp [AsmCore.leBytes32]
  refine X86.Reaches.mono_post (fun _ => X86.sepConj_mono_right _ elim_agreeExcept_zero_ls)
    (X86.Reaches.step_mem_write_uninit (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb) (bsNew := AsmCore.leBytes32 v)
      (ug := 0#16) (uf := RFlagsMask.none)
      hNoExt hpos hle15 hdec fun s hrun hrip hrb hWr => ?_)
  subst hrb; subst hrip
  have hWr4 : s.mem.canWrite addr 4 = true := by rwa [hlen4] at hWr
  have hres : X86.execInstPure (.mov .D32 (.mem (baseDispAddr base disp)) (.imm imm)) bs.length s =
      EvalResult.pure ((s.setMem (s.mem.writeBytes addr (AsmCore.leBytes32 v))).setRip
        (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readOperand, writeRmOperand, evalAddr,
      evalEffectiveOffset, baseDispAddr, writeOpSize, OpSize.bytes, opSizeMask]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
    have hWr4' : s.mem.canWrite (s.readReg64 base + disp) 4 = true := hWr4
    rw [hWr4']
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, bv64_and_mask32_trunc_ls,
      X86.mem_write32_eq_writeBytes]
    rfl
  dsimp only; rw [hres]
  exact mem_write_pure_obligations_ls hrun rfl (by rw [hlen4]; exact le4_pow64_ls)

theorem step_mov_mem8_imm_ptsTo {cfg : RunCfg} {pc addr imm : BitVec 64}
    {m : MemAddr} {bs : List (BitVec 8)} {rb : X86Regs} {oldB : BitVec 8}
    (hNoExt : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .B8 (.mem m) (.imm imm), bs.length))
    (hAddr : ∀ s : X86.State, s.rip = pc → X86Regs.ofState s = rb → X86.evalAddr s m bs.length = addr) :
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsTo addr .full [oldB])
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn rb ∗ X86.ptsTo addr .full [imm.truncate 8]) := by
  refine X86.Reaches.mono_post (fun _ => X86.sepConj_mono_right _ elim_agreeExcept_zero_ls)
    (X86.Reaches.step_mem_write_ptsTo (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb) (bsOld := [oldB]) (bsNew := [imm.truncate 8])
      (ug := 0#16) (uf := RFlagsMask.none)
      hNoExt hpos hle15 hdec rfl fun s hrun hrip hrb hWr _ _ => ?_)
  have hEff := hAddr s hrip hrb
  subst hrb; subst hrip
  have hWr1 : s.mem.canWrite addr 1 = true := hWr
  have hres : X86.execInstPure (.mov .B8 (.mem m) (.imm imm)) bs.length s =
      EvalResult.pure ((s.setMem (s.mem.writeBytes addr [imm.truncate 8])).setRip
        (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readOperand, writeRmOperand, writeOpSize, OpSize.bytes, opSizeMask]
    rw [hEff, hWr1]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, bv64_and_mask8_trunc_ls,
      AsmCore.Mem.writeBytes]
  dsimp only; rw [hres]
  exact mem_write_pure_obligations_ls hrun rfl le1_pow64_ls

theorem step_mov_mem8_imm_uninit {cfg : RunCfg} {pc disp imm : BitVec 64}
    {bs : List (BitVec 8)} {base : Reg64} {rb : X86Regs}
    (hNoExt : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .B8 (.mem (baseDispAddr base disp)) (.imm imm), bs.length)) :
    let addr := rb.readReg64 base + disp
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToUninit addr 1)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn rb ∗ X86.ptsTo addr .full [imm.truncate 8]) := by
  intro addr
  refine X86.Reaches.mono_post (fun _ => X86.sepConj_mono_right _ elim_agreeExcept_zero_ls)
    (X86.Reaches.step_mem_write_uninit (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb) (bsNew := [imm.truncate 8])
      (ug := 0#16) (uf := RFlagsMask.none)
      hNoExt hpos hle15 hdec fun s hrun hrip hrb hWr => ?_)
  subst hrb; subst hrip
  have hWr1 : s.mem.canWrite addr 1 = true := hWr
  have hres : X86.execInstPure (.mov .B8 (.mem (baseDispAddr base disp)) (.imm imm)) bs.length s =
      EvalResult.pure ((s.setMem (s.mem.writeBytes addr [imm.truncate 8])).setRip
        (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readOperand, writeRmOperand, evalAddr,
      evalEffectiveOffset, baseDispAddr, writeOpSize, OpSize.bytes, opSizeMask]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
    have hWr1' : s.mem.canWrite (s.readReg64 base + disp) 1 = true := hWr1
    rw [hWr1']
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, bv64_and_mask8_trunc_ls,
      AsmCore.Mem.writeBytes]
    rfl
  dsimp only; rw [hres]
  exact mem_write_pure_obligations_ls hrun rfl le1_pow64_ls

theorem step_mov_reg32_mem32 {cfg : RunCfg} {pc disp : BitVec 64}
    {bs : List (BitVec 8)} {dst base : Reg64} {rb : X86Regs} {dq : Dfrac} {v : BitVec 32}
    (hNoExt : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .D32 (.reg dst) (.mem (baseDispAddr base disp)), bs.length)) :
    let addr := rb.readReg64 base + disp
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU32 addr dq v)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeReg64 dst (v.zeroExtend 64)) ∗ X86.ptsToU32 addr dq v) := by
  intro addr
  refine X86.Reaches.mono_post (fun _ => X86.sepConj_mono_right _ elim_agreeExcept_zero_ls)
    (X86.Reaches.step_mem_read (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb.writeReg64 dst (v.zeroExtend 64))
      (q := dq) (memBs := AsmCore.leBytes32 v)
      (ug := 0#16) (uf := RFlagsMask.none)
      hNoExt hpos hle15 hdec fun s hrun hrip hrb hRd hRdBs => ?_)
  subst hrb; subst hrip
  have hVal : s.mem.read32 addr = v := mem_read32_of_leBytes32_ls hRdBs
  have htr : (v.zeroExtend 64).truncate 32 = v := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    change (BitVec.setWidth 32 (BitVec.setWidth 64 v)).getLsbD i = _; simp [hi]
  have hres : X86.execInstPure (.mov .D32 (.reg dst) (.mem (baseDispAddr base disp))) bs.length s =
      EvalResult.pure ((s.writeReg64 dst (v.zeroExtend 64)).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readOperand, readRmOperand, writeRmOperand, evalAddr,
      evalEffectiveOffset, baseDispAddr, readOpSize, CpuState.writeRegSize, OpSize.bytes]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
    have hRd4' : s.mem.canRead (s.readReg64 base + disp) 4 = true := hRd
    have hVal' : s.mem.read32 (s.readReg64 base + disp) = v := hVal
    rw [hRd4', hVal']; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, htr]; rfl
  dsimp only; rw [hres]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_movaps_xmm_rip128 {cfg : RunCfg} {pc disp : BitVec 64}
    {bs : List (BitVec 8)} {dst : XmmReg} {rb : X86Regs} {dq : Dfrac} {v : BitVec 128}
    (hNoExt : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.sseMove128 .movaps (.xmm dst) (.mem (ripRelAddr disp)), bs.length))
    (hAlign : (pc + BitVec.ofNat 64 bs.length + disp).toNat % 16 = 0) :
    let addr := pc + BitVec.ofNat 64 bs.length + disp
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU128 addr dq v)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeXmm dst v) ∗ X86.ptsToU128 addr dq v) := by
  intro addr
  refine X86.Reaches.mono_post (fun _ => X86.sepConj_mono_right _ elim_agreeExcept_zero_ls)
    (X86.Reaches.step_mem_read (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb.writeXmm dst v)
      (q := dq) (memBs := AsmCore.leBytes128 v)
      (ug := 0#16) (uf := RFlagsMask.none)
      hNoExt hpos hle15 hdec fun s hrun hrip hrb hRd hRdBs => ?_)
  subst hrb; subst hrip
  rw [leBytes128_len_ls] at hRd
  have hAl : ((addr &&& 0xF#64) == 0#64) = true := by
    rw [beq_iff_eq]; apply BitVec.eq_of_toNat_eq
    have : addr.toNat % 16 = 0 := hAlign
    have hmod : addr.toNat &&& (2 ^ 4 - 1) = addr.toNat % 2 ^ 4 := Nat.and_two_pow_sub_one_eq_mod addr.toNat 4
    simpa [BitVec.toNat_and] using hmod.trans this
  have hLo : s.mem.read64 addr = v.extractLsb' 0 64 := by
    refine mem_read64_of_leBytes64_ls fun i hi => ?_
    have hi16 : i < (AsmCore.leBytes128 v).length := by rw [leBytes128_len_ls]; simp [AsmCore.leBytes64] at hi; omega
    have hbi := hRdBs i hi16
    have hget : (AsmCore.leBytes128 v)[i]'hi16 = (AsmCore.leBytes64 (v.extractLsb' 0 64))[i]'hi := by
      simp [AsmCore.leBytes128, List.getElem_append_left hi]
    exact hbi.trans hget
  have hHi : s.mem.read64 (addr + 8#64) = v.extractLsb' 64 64 := by
    refine mem_read64_of_leBytes64_ls fun i hi => ?_
    have hi8 : i < 8 := by simpa [AsmCore.leBytes64] using hi
    have hi16 : i + 8 < (AsmCore.leBytes128 v).length := by rw [leBytes128_len_ls]; omega
    have hbi := hRdBs (i + 8) hi16
    have hadd : addr + 8#64 + BitVec.ofNat 64 i = addr + BitVec.ofNat 64 (i + 8) := by bv_omega
    rw [hadd]
    have hget : (AsmCore.leBytes128 v)[i + 8]'hi16 = (AsmCore.leBytes64 (v.extractLsb' 64 64))[i]'hi := by
      have hge : (AsmCore.leBytes64 (v.extractLsb' 0 64)).length ≤ i + 8 := by simp [AsmCore.leBytes64]
      simp [AsmCore.leBytes128, AsmCore.leBytes64]
    exact hbi.trans hget
  have h128 : s.mem.read64 (addr + 8#64) ++ s.mem.read64 addr = v := by
    rw [hHi, hLo]; apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp; grind
  have hres : X86.execInstPure (.sseMove128 .movaps (.xmm dst) (.mem (ripRelAddr disp))) bs.length s =
      EvalResult.pure ((s.writeXmm dst v).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, evalSseMove128, readXmmRm128, readMem128,
      evalAddr, evalEffectiveOffset, ripRelAddr, AsmCore.Mem.read128]
    have hal : (SseMoveKind.movaps == .movaps || SseMoveKind.movaps == .movdqa) = true := by decide
    simp only [hal, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
    have hAl' : ((s.rip + BitVec.ofNat 64 bs.length + disp &&& 0xF#64) != 0#64) = false := by
      change (!((addr &&& 0xF#64) == 0#64)) = false
      rw [hAl]; rfl
    have hRd' : s.mem.canRead (s.rip + BitVec.ofNat 64 bs.length + disp) 16 = true := hRd
    have h128' : s.mem.read64 (s.rip + BitVec.ofNat 64 bs.length + disp + 8#64) ++
        s.mem.read64 (s.rip + BitVec.ofNat 64 bs.length + disp) = v := h128
    simp only [hAl', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hRd', h128']
  dsimp only; rw [hres]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_movups_mem128_uninit {cfg : RunCfg} {pc disp : BitVec 64}
    {bs : List (BitVec 8)} {base : Reg64} {src : XmmReg} {rb : X86Regs}
    (hNoExt : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.sseMove128 .movups (.mem (baseDispAddr base disp)) (.xmm src), bs.length)) :
    let addr := rb.readReg64 base + disp
    let v := rb.readXmm src
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToUninit addr 16)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn rb ∗ X86.ptsToU128 addr .full v) := by
  intro addr v
  refine X86.Reaches.mono_post (fun _ => X86.sepConj_mono_right _ elim_agreeExcept_zero_ls)
    (X86.Reaches.step_mem_write_uninit (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb) (bsNew := AsmCore.leBytes128 v)
      (ug := 0#16) (uf := RFlagsMask.none)
      hNoExt hpos hle15 hdec fun s hrun hrip hrb hWr => ?_)
  have hsrc : s.readXmm src = v := congrArg (fun r : X86Regs => r.readXmm src) hrb
  rw [leBytes128_len_ls] at hWr
  have haddrS : evalAddr s (baseDispAddr base disp) bs.length = addr := by
    have hreg : s.readReg64 base = rb.readReg64 base := congrArg (fun r : X86Regs => r.readReg64 base) hrb
    dsimp only [evalAddr, evalEffectiveOffset, baseDispAddr, addr]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero, hreg]
  have hres : X86.execInstPure (.sseMove128 .movups (.mem (baseDispAddr base disp)) (.xmm src)) bs.length s =
      EvalResult.pure ((s.setMem (s.mem.writeBytes addr (AsmCore.leBytes128 v))).setRip
        (pc + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, evalSseMove128, readXmmRm128, writeMem128]
    rw [hsrc, haddrS, hWr, hrip]
    have hnotal : (SseMoveKind.movups == .movaps || SseMoveKind.movups == .movdqa) = false := by decide
    simp only [hnotal, Bool.false_and, Bool.false_eq_true, Bool.not_true, ↓reduceIte,
      X86.mem_write128_eq_writeBytes]
  dsimp only; rw [hres]
  exact mem_write_pure_obligations_ls hrun hrb (by rw [leBytes128_len_ls]; exact le16_pow64_ls)

theorem step_movaps_mem128_uninit {cfg : RunCfg} {pc disp : BitVec 64}
    {bs : List (BitVec 8)} {base : Reg64} {src : XmmReg} {rb : X86Regs}
    (hNoExt : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.sseMove128 .movaps (.mem (baseDispAddr base disp)) (.xmm src), bs.length))
    (hAlign : (rb.readReg64 base + disp).toNat % 16 = 0) :
    let addr := rb.readReg64 base + disp
    let v := rb.readXmm src
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToUninit addr 16)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn rb ∗ X86.ptsToU128 addr .full v) := by
  intro addr v
  have hAl : ((addr &&& 0xF#64) == 0#64) = true := by
    rw [beq_iff_eq]; apply BitVec.eq_of_toNat_eq
    have : addr.toNat % 16 = 0 := hAlign
    have hmod : addr.toNat &&& (2 ^ 4 - 1) = addr.toNat % 2 ^ 4 := Nat.and_two_pow_sub_one_eq_mod addr.toNat 4
    simpa [BitVec.toNat_and] using hmod.trans this
  refine X86.Reaches.mono_post (fun _ => X86.sepConj_mono_right _ elim_agreeExcept_zero_ls)
    (X86.Reaches.step_mem_write_uninit (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb) (bsNew := AsmCore.leBytes128 v)
      (ug := 0#16) (uf := RFlagsMask.none)
      hNoExt hpos hle15 hdec fun s hrun hrip hrb hWr => ?_)
  have hsrc : s.readXmm src = v := congrArg (fun r : X86Regs => r.readXmm src) hrb
  rw [leBytes128_len_ls] at hWr
  have haddrS : evalAddr s (baseDispAddr base disp) bs.length = addr := by
    have hreg : s.readReg64 base = rb.readReg64 base := congrArg (fun r : X86Regs => r.readReg64 base) hrb
    dsimp only [evalAddr, evalEffectiveOffset, baseDispAddr, addr]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero, hreg]
  have hres : X86.execInstPure (.sseMove128 .movaps (.mem (baseDispAddr base disp)) (.xmm src)) bs.length s =
      EvalResult.pure ((s.setMem (s.mem.writeBytes addr (AsmCore.leBytes128 v))).setRip
        (pc + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, evalSseMove128, readXmmRm128, writeMem128]
    rw [hsrc, haddrS, hWr, hrip]
    have hal : (SseMoveKind.movaps == .movaps || SseMoveKind.movaps == .movdqa) = true := by decide
    have hAlNe : ((addr &&& 0xF#64) != 0#64) = false := by simp [bne, hAl]
    simp only [hal, hAlNe, Bool.true_and, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      X86.mem_write128_eq_writeBytes]
  dsimp only; rw [hres]
  exact mem_write_pure_obligations_ls hrun hrb (by rw [leBytes128_len_ls]; exact le16_pow64_ls)

theorem step_test_mem8_sib_imm {cfg : RunCfg} {pc disp imm : BitVec 64}
    {bs : List (BitVec 8)} {base idx : Reg64} {rb : X86Regs} {dq : Dfrac} {b : BitVec 8}
    (hNoExt : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.test .B8 (.mem (sibAddr base idx .s1 disp)) (.imm imm), bs.length)) :
    let addr := rb.readReg64 base + rb.readReg64 idx + disp
    let res := ((b.zeroExtend 64) &&& (imm &&& 0xff#64)) &&& 0xff#64
    let rf := (computeLogicFlags .B8 res rb.rflags.df).1
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsTo addr dq [b])
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        (∃ₛ rb' : X86Regs, ⌜X86Regs.agreeExcept 0#16 { af := true } (rb.setRFlags rf) rb'⌝ ∗
          X86.regsOwn rb') ∗ X86.ptsTo addr dq [b]) := by
  intro addr res rf
  refine X86.Reaches.step_mem_read (nextPc := pc + BitVec.ofNat 64 bs.length)
    (addr := addr) (rb' := rb.setRFlags rf) (q := dq) (memBs := [b])
    (ug := 0#16) (uf := { af := true })
    hNoExt hpos hle15 hdec fun s hrun hrip hrb hRd hRdBs => ?_
  subst hrb; subst hrip
  have hb0 : s.mem.read8 addr = b := by simpa [BitVec.add_zero] using hRdBs 0 (by simp)
  have hres : X86.execInstPure (.test .B8 (.mem (sibAddr base idx .s1 disp)) (.imm imm)) bs.length s =
      { state := (s.setRFlags rf).setRip (s.rip + BitVec.ofNat 64 bs.length)
        undefFlags := { af := true } } := by
    dsimp only [execInstPure, execInstWithSvc, evalTest, readOperand, readRmOperand, evalAddr,
      evalEffectiveOffset, sibAddr, readOpSize, opSizeMask, OpSize.bytes, Scale.shift, computeLogicFlags]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hSh0 : s.readReg64 idx <<< 0 = s.readReg64 idx := by simp
    have hRd1 : s.mem.canRead (s.readReg64 base + s.readReg64 idx + disp) 1 = true := hRd
    have hb0' : s.mem.read8 (s.readReg64 base + s.readReg64 idx + disp) = b := hb0
    rw [hSh0, hRd1, hb0']
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rfl
  dsimp only; rw [hres]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_cmp_reg8_imm {cfg : RunCfg} {pc imm : BitVec 64}
    {bs : List (BitVec 8)} {r : Reg8} {rb : X86Regs}
    (hNoExt : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .cmp .B8 (.reg8 r) (.imm imm), bs.length)) :
    let rf := (computeSub .B8 ((rb.readReg8 r).zeroExtend 64) (imm &&& 0xff#64) false rb.rflags.df).2
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗ X86.regsOwn (rb.setRFlags rf)) := by
  intro rf
  refine X86.Reaches.mono_post (fun _ => X86.sepConj_mono_right _ elim_agreeExcept_zero_pure_ls)
    (X86.reaches_step_pure (nextPc := pc + BitVec.ofNat 64 bs.length)
      (rb' := rb.setRFlags rf) (ug := 0#16) (uf := RFlagsMask.none)
      hNoExt hpos hle15 hdec fun s hrun hrip hrb => ?_)
  subst hrb; subst hrip
  have hres : X86.execInstPure (.alu .cmp .B8 (.reg8 r) (.imm imm)) bs.length s =
      EvalResult.pure ((s.setRFlags rf).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readOperand, readRmOperand, evalAlu, opSizeMask]
    rfl
  dsimp only; rw [hres]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_movzx_reg32_reg8 {cfg : RunCfg} {pc : BitVec 64}
    {bs : List (BitVec 8)} {dst : Reg64} {src : Reg8} {rb : X86Regs}
    (hNoExt : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.movzx .D32 .B8 dst (.reg8 src), bs.length)) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeReg64 dst ((rb.readReg8 src).zeroExtend 64))) := by
  refine X86.Reaches.mono_post (fun _ => X86.sepConj_mono_right _ elim_agreeExcept_zero_pure_ls)
    (X86.reaches_step_pure (nextPc := pc + BitVec.ofNat 64 bs.length)
      (rb' := rb.writeReg64 dst ((rb.readReg8 src).zeroExtend 64))
      (ug := 0#16) (uf := RFlagsMask.none)
      hNoExt hpos hle15 hdec fun s hrun hrip hrb => ?_)
  subst hrb; subst hrip
  have htr : (((s.readReg8 src).zeroExtend 64).truncate 32).zeroExtend 64 =
      (s.readReg8 src).zeroExtend 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
    by_cases h8 : i < 8
    · simp [show i < 32 by omega]
    · have hge : (s.readReg8 src).getLsbD i = false := by
        have hlt : (s.readReg8 src).toNat < 2 ^ i :=
          Nat.lt_of_lt_of_le (s.readReg8 src).isLt (Nat.pow_le_pow_right (by decide) (by omega))
        simp [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]
      simp [hge]
  have hres : X86.execInstPure (.movzx .D32 .B8 dst (.reg8 src)) bs.length s =
      EvalResult.pure ((s.writeReg64 dst ((s.readReg8 src).zeroExtend 64)).setRip
        (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readRmOperand, CpuState.writeRegSize, CpuState.writeReg32]
    rw [htr]; rfl
  dsimp only; rw [hres]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_movsxd_reg64_mem32_sib4 {cfg : RunCfg} {pc : BitVec 64}
    {bs : List (BitVec 8)} {dst base idx : Reg64} {rb : X86Regs} {dq : Dfrac} {v : BitVec 32}
    (hNoExt : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.movsxd .Q64 dst (.mem (sibAddr base idx .s4 0#64)), bs.length)) :
    let addr := rb.readReg64 base + (rb.readReg64 idx <<< 2)
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU32 addr dq v)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeReg64 dst (v.signExtend 64)) ∗ X86.ptsToU32 addr dq v) := by
  intro addr
  refine X86.Reaches.mono_post (fun _ => X86.sepConj_mono_right _ elim_agreeExcept_zero_ls)
    (X86.Reaches.step_mem_read (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb.writeReg64 dst (v.signExtend 64))
      (q := dq) (memBs := AsmCore.leBytes32 v)
      (ug := 0#16) (uf := RFlagsMask.none)
      hNoExt hpos hle15 hdec fun s hrun hrip hrb hRd hRdBs => ?_)
  subst hrb; subst hrip
  have hVal : s.mem.read32 addr = v := mem_read32_of_leBytes32_ls hRdBs
  have hsext : sext64 .D32 (v.zeroExtend 64) = v.signExtend 64 := by
    simp only [sext64]
    have htr : (v.zeroExtend 64).truncate 32 = v := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      change (BitVec.setWidth 32 (BitVec.setWidth 64 v)).getLsbD i = _; simp [hi]
    rw [htr]
  have hres : X86.execInstPure (.movsxd .Q64 dst (.mem (sibAddr base idx .s4 0#64))) bs.length s =
      EvalResult.pure ((s.writeReg64 dst (v.signExtend 64)).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readRmOperand, evalAddr, evalEffectiveOffset,
      sibAddr, readOpSize, CpuState.writeRegSize, OpSize.bytes, Scale.shift]
    simp only [show (OpSize.Q64 == OpSize.W16) = false from rfl, Bool.false_eq_true, ↓reduceIte,
      BitVec.add_zero]
    have hRd4' : s.mem.canRead (s.readReg64 base + (s.readReg64 idx <<< 2)) 4 = true := hRd
    have hVal' : s.mem.read32 (s.readReg64 base + (s.readReg64 idx <<< 2)) = v := hVal
    rw [hRd4', hVal']; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hsext]
  dsimp only; rw [hres]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_movsxd_reg64_reg32 {cfg : RunCfg} {pc : BitVec 64}
    {bs : List (BitVec 8)} {dst src : Reg64} {rb : X86Regs}
    (hNoExt : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.movsxd .Q64 dst (.reg src), bs.length)) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeReg64 dst (((rb.readReg64 src).truncate 32).signExtend 64))) := by
  refine X86.Reaches.mono_post (fun _ => X86.sepConj_mono_right _ elim_agreeExcept_zero_pure_ls)
    (X86.reaches_step_pure (nextPc := pc + BitVec.ofNat 64 bs.length)
      (rb' := rb.writeReg64 dst (((rb.readReg64 src).truncate 32).signExtend 64))
      (ug := 0#16) (uf := RFlagsMask.none)
      hNoExt hpos hle15 hdec fun s hrun hrip hrb => ?_)
  subst hrb; subst hrip
  have hsext : sext64 .D32 (((s.readReg64 src).truncate 32).zeroExtend 64) =
      ((s.readReg64 src).truncate 32).signExtend 64 := by
    simp only [sext64]
    have htr : (((s.readReg64 src).truncate 32).zeroExtend 64).truncate 32 = (s.readReg64 src).truncate 32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      change (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (s.readReg64 src)))).getLsbD i = _
      simp [hi]
    rw [htr]
  have hres : X86.execInstPure (.movsxd .Q64 dst (.reg src)) bs.length s =
      EvalResult.pure ((s.writeReg64 dst (((s.readReg64 src).truncate 32).signExtend 64)).setRip
        (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readRmOperand, CpuState.readRegSize, CpuState.readReg32,
      CpuState.writeRegSize, sext64]
    simp only [show (OpSize.Q64 == OpSize.W16) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    have htr : (((s.regs.get src).truncate 32).zeroExtend 64).truncate 32 = (s.regs.get src).truncate 32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      change (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (s.regs.get src)))).getLsbD i = _
      simp [hi]
    rw [htr]; rfl
  dsimp only; rw [hres]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_cmp_mem64_imm {cfg : RunCfg} {pc disp imm : BitVec 64}
    {bs : List (BitVec 8)} {base : Reg64} {rb : X86Regs} {dq : Dfrac} {v : BitVec 64}
    (hNoExt : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .cmp .Q64 (.mem (baseDispAddr base disp)) (.imm imm), bs.length)) :
    let addr := rb.readReg64 base + disp
    let rf := (computeSub .Q64 v imm false rb.rflags.df).2
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU64 addr dq v)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.setRFlags rf) ∗ X86.ptsToU64 addr dq v) := by
  intro addr rf
  refine X86.Reaches.mono_post (fun _ => X86.sepConj_mono_right _ elim_agreeExcept_zero_ls)
    (X86.Reaches.step_mem_read (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb.setRFlags rf) (q := dq) (memBs := AsmCore.leBytes64 v)
      (ug := 0#16) (uf := RFlagsMask.none)
      hNoExt hpos hle15 hdec fun s hrun hrip hrb hRd hRdBs => ?_)
  subst hrb; subst hrip
  have hVal : s.mem.read64 addr = v := mem_read64_of_leBytes64_ls hRdBs
  have hres : X86.execInstPure (.alu .cmp .Q64 (.mem (baseDispAddr base disp)) (.imm imm)) bs.length s =
      EvalResult.pure ((s.setRFlags rf).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readOperand, readRmOperand, evalAlu, evalAddr,
      evalEffectiveOffset, baseDispAddr, readOpSize, opSizeMask, OpSize.bytes]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero, bv64_and_mask64_ls]
    have hRd8' : s.mem.canRead (s.readReg64 base + disp) 8 = true := hRd
    have hVal' : s.mem.read64 (s.readReg64 base + disp) = v := hVal
    rw [hRd8', hVal']; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rfl
  dsimp only; rw [hres]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### Generic TLS-Safe Relocation Helpers (`codeAtomRealizesSlice_got_reloc` / `pc32_plt32`) -/

theorem codeAtomRealizesSlice_len_ls {atom : CodeAtom} {pl : LinkPlacement}
    {slice : List (BitVec 8)} (h : codeAtomRealizesSlice atom pl slice = true) :
    slice.length = atom.bytes.length := by
  unfold codeAtomRealizesSlice at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1

theorem codeAt_ls_pc32_bytes {pl : LinkPlacement} {slice : List (BitVec 8)}
    (hreal : codeAtomRealizesSlice langStartInternalAtom pl slice = true)
    {r : RelocSite} (hr : r ∈ langStartInternalAtom.relocs)
    (hkind : r.kind = .pc32 ∨ r.kind = .plt32)
    (hnotTls : notTlsPaired langStartInternalAtom.relocs r)
    {off len : Nat} (hpre : off ≤ r.offset) (hsuf : r.offset + 4 ≤ off + len)
    (hoff : off + len ≤ langStartInternalAtom.bytes.length)
    (hnoPre : sliceHasNoReloc langStartInternalAtom.relocs off (r.offset - off) = true)
    (hnoSuf : off + len = r.offset + 4 ∨
      sliceHasNoReloc langStartInternalAtom.relocs (r.offset + 4) (off + len - (r.offset + 4)) = true) :
    let pre := (langStartInternalAtom.bytes.drop off).take (r.offset - off)
    let suf := (langStartInternalAtom.bytes.drop (r.offset + 4)).take (off + len - (r.offset + 4))
    let w := (slice.drop r.offset).take 4
    w.length = 4 ∧
    (pl.atomAddr langStartInternalAtom.id + BitVec.ofNat 64 (off + len)) +
        (X86.Obj.word32OfBytesLE w 0).signExtend 64 =
      pl.codeTargetBase r.target + BitVec.ofInt 64 (r.addend + ((off + len : Int) - (r.offset : Int))) ∧
    (X86.codeAt (pl.atomAddr langStartInternalAtom.id) slice ⊢
      X86.codeAt (pl.atomAddr langStartInternalAtom.id + BitVec.ofNat 64 off) (pre ++ w ++ suf)) := by
  intro pre suf w
  have hlenS : slice.length = langStartInternalAtom.bytes.length := codeAtomRealizesSlice_len_ls hreal
  have hrel := codeAtomRealizesSlice_pc32_plt32 hreal hr hkind hnotTls
  have hwLen : w.length = 4 := by
    have := hrel.1; simp [w, List.length_take, List.length_drop, hlenS]; omega
  have hpreEq : (slice.drop off).take (r.offset - off) = pre :=
    codeAtomRealizesSlice_slice_eq_of_bool hreal hnoPre
  have hsufEq : (slice.drop (r.offset + 4)).take (off + len - (r.offset + 4)) = suf := by
    rcases hnoSuf with h0 | hno
    · simp [suf, show off + len - (r.offset + 4) = 0 by omega]
    · exact codeAtomRealizesSlice_slice_eq_of_bool hreal hno
  have hcat : (slice.drop off).take len = pre ++ w ++ suf := by
    have h1 : len = (r.offset - off) + (4 + (off + len - (r.offset + 4))) := by omega
    calc (slice.drop off).take len
        = (slice.drop off).take ((r.offset - off) + (4 + (off + len - (r.offset + 4)))) :=
          congrArg (fun n => (slice.drop off).take n) h1
      _ = pre ++ (w ++ suf) := by
          rw [List.take_add, List.drop_drop, List.take_add, List.drop_drop,
            show off + (r.offset - off) = r.offset by omega, hpreEq, hsufEq]
      _ = pre ++ w ++ suf := (List.append_assoc _ _ _).symm
  have hW0 : X86.Obj.word32OfBytesLE w 0 = X86.Obj.word32OfBytesLE slice r.offset := by
    have hget : ∀ k : Nat, k < 4 → ((slice.drop r.offset).take 4)[k]? = slice[r.offset + k]? := by
      intro k hk; simp [hk, List.getElem?_drop]
    simp only [w, X86.Obj.word32OfBytesLE, List.getD, Nat.zero_add,
      hget 0 (by omega), hget 1 (by omega), hget 2 (by omega), hget 3 (by omega)]
    rfl
  refine ⟨hwLen, ?_, ?_⟩
  · rw [hW0]; exact hrel.2.2.2 (off + len)
  · rw [← hcat]; exact codeAt_atom_subslice hreal (by omega)

theorem ls_matchVerbatimGap_spec :
    ∀ {n : Nat} {a s a' s' : List (BitVec 8)},
      matchVerbatimGap n a s = some (a', s') →
      n ≤ a.length ∧ n ≤ s.length ∧ a.take n = s.take n ∧ a' = a.drop n ∧ s' = s.drop n
  | 0, a, s, a', s', h => by
    simp only [matchVerbatimGap, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; exact ⟨Nat.zero_le _, Nat.zero_le _, rfl, rfl, rfl⟩
  | n + 1, [], _, _, _, h => by simp [matchVerbatimGap] at h
  | n + 1, _ :: _, [], _, _, h => by simp [matchVerbatimGap] at h
  | n + 1, x :: xs, y :: ys, a', s', h => by
    unfold matchVerbatimGap at h
    split at h
    · rename_i heq
      have hxy : x = y := beq_iff_eq.mp heq
      rcases ls_matchVerbatimGap_spec h with ⟨ha, hs, htk, ha', hs'⟩
      subst hxy; exact ⟨by simp; omega, by simp; omega, by simp [htk], ha', hs'⟩
    · cases h

/-- Structural extraction of the 7-byte `checkGotWindow7` predicate for any GOT relocation site
    whose preceding relocations leave a `>= 3`-byte gap before `r.offset` and contain no `.tlsld`
    (natively skipping over `.tlsgd` pairs). -/
theorem ls_got7_window_aux {pl : LinkPlacement} {base : BitVec 64}
    {aAll sAll : List (BitVec 8)} {pos : Nat} {rs : List RelocSite} {r : RelocSite}
    (h : codeAtomRealizesBytes pl base pos (aAll.drop pos) (sAll.drop pos) rs = true)
    (hr : r ∈ rs) (hgot : r.kind.isGotPcRel = true)
    (hnotTls : notTlsPaired rs r)
    (hgap : pos + 3 ≤ r.offset)
    (hclear : ∀ r1 ∈ rs, r1.offset < r.offset →
      r1.kind ≠ .tlsld ∧
      (r1.kind = .tlsgd → r1.offset + 12 + 3 ≤ r.offset) ∧
      (r1.kind ≠ .tlsgd → r1.offset + relocWidth r1.kind + 3 ≤ r.offset))
    (hsort : rs.Pairwise (fun x y => x.offset < y.offset)) :
    ∃ a0 a1 a2 s0 s1 s2 s3 s4 s5 s6 : BitVec 8,
      (aAll.drop (r.offset - 3)).take 3 = [a0, a1, a2] ∧
      (sAll.drop (r.offset - 3)).take 7 = [s0, s1, s2, s3, s4, s5, s6] ∧
      r.offset + 4 ≤ sAll.length ∧
      checkGotWindow7 r.kind (base + BitVec.ofNat 64 r.offset)
        (pl.codeTargetBase r.target) (pl.gotSlot r.target) r.addend
        a0 a1 a2 s0 s1 s2 s3 s4 s5 s6 = true := by
  match rs with
  | [] => cases hr
  | r0 :: rest =>
    have hnotTlsRest : notTlsPaired rest r := fun r1 hr1 => hnotTls r1 (List.Mem.tail r0 hr1)
    have hsortRest : rest.Pairwise (fun x y => x.offset < y.offset) := (List.pairwise_cons.mp hsort).2
    have hclearRest : ∀ r1 ∈ rest, r1.offset < r.offset →
        r1.kind ≠ .tlsld ∧
        (r1.kind = .tlsgd → r1.offset + 12 + 3 ≤ r.offset) ∧
        (r1.kind ≠ .tlsgd → r1.offset + relocWidth r1.kind + 3 ≤ r.offset) :=
      fun r1 hr1 hlt => hclear r1 (List.Mem.tail r0 hr1) hlt
    have hltOfMem : r ∈ rest → r0.offset < r.offset := fun hrRest =>
      (List.pairwise_cons.mp hsort).1 r hrRest
    unfold codeAtomRealizesBytes at h; dsimp only at h
    by_cases hGot0 : r0.kind.isGotPcRel = true
    · rw [ite_eq_left hGot0] at h
      by_cases hge3 : r0.offset ≥ 3 ∧ pos ≤ r0.offset - 3
      · rw [ite_eq_left (decide_eq_true hge3)] at h
        cases hmg : matchVerbatimGap ((r0.offset - 3) - pos) (aAll.drop pos) (sAll.drop pos) with
        | none => rw [hmg] at h; cases h
        | some p =>
          rcases p with ⟨aG, sG⟩; rw [hmg] at h
          rcases aG with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, aNext⟩⟩⟩⟩⟩⟩⟩ <;> try cases h
          rcases sG with _ | ⟨s0, _ | ⟨s1, _ | ⟨s2, _ | ⟨s3, _ | ⟨s4, _ | ⟨s5, _ | ⟨s6, sNext⟩⟩⟩⟩⟩⟩⟩ <;> try cases h
          simp only [Bool.and_eq_true] at h
          rcases ls_matchVerbatimGap_spec hmg with ⟨_, _, _, ha', hs'⟩
          rw [List.drop_drop, show pos + (r0.offset - 3 - pos) = r0.offset - 3 by omega] at ha' hs'
          rcases List.mem_cons.mp hr with rfl | hrRest
          · have hlenS : r.offset + 4 ≤ sAll.length := by
              have := congrArg List.length hs'; simp only [List.length_drop, List.length_cons] at this; omega
            refine ⟨a0, a1, a2, s0, s1, s2, s3, s4, s5, s6, ?_, ?_, hlenS, h.1⟩
            · have := congrArg (List.take 3) ha'; simpa using this.symm
            · have := congrArg (List.take 7) hs'; simpa using this.symm
          · have hlt := hltOfMem hrRest
            have hnotGd : r0.kind ≠ .tlsgd := fun h' => by simp [h', X86.Obj.RelocKind.isGotPcRel] at hGot0
            have hw : relocWidth r0.kind = 4 := by
              cases hk : r0.kind <;> simp [hk, X86.Obj.RelocKind.isGotPcRel] at hGot0; all_goals rfl
            have hgap' : r0.offset + 4 + 3 ≤ r.offset := by
              have := (hclear r0 (List.Mem.head _) hlt).2.2 hnotGd; omega
            have haN : aNext = aAll.drop (r0.offset + 4) := by
              have := congrArg (List.drop 7) ha'; simp only [List.drop_drop, List.drop_succ_cons, List.drop_zero] at this
              rw [show r0.offset - 3 + 7 = r0.offset + 4 by omega] at this; exact this
            have hsN : sNext = sAll.drop (r0.offset + 4) := by
              have := congrArg (List.drop 7) hs'; simp only [List.drop_drop, List.drop_succ_cons, List.drop_zero] at this
              rw [show r0.offset - 3 + 7 = r0.offset + 4 by omega] at this; exact this
            rw [haN, hsN] at h
            exact ls_got7_window_aux h.2 hrRest hgot hnotTlsRest (by omega) hclearRest hsortRest
      · rw [ite_eq_right (by simp [hge3])] at h
        have hne0 : r ≠ r0 := fun heq => by subst heq; omega
        have hrRest : r ∈ rest := (List.mem_cons.mp hr).resolve_left hne0
        have hlt := hltOfMem hrRest
        have hnotGd : r0.kind ≠ .tlsgd := fun h' => by simp [h', X86.Obj.RelocKind.isGotPcRel] at hGot0
        have hw : relocWidth r0.kind = 4 := by
          cases hk : r0.kind <;> simp [hk, X86.Obj.RelocKind.isGotPcRel] at hGot0; all_goals rfl
        have hgap' : r0.offset + 4 + 3 ≤ r.offset := by
          have := (hclear r0 (List.Mem.head _) hlt).2.2 hnotGd; omega
        by_cases hge2 : r0.offset ≥ 2 ∧ pos = r0.offset - 2
        · rw [ite_eq_left (decide_eq_true hge2)] at h
          rcases ha : aAll.drop pos with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, aNext⟩⟩⟩⟩⟩⟩ <;>
            (rw [ha] at h; try cases h)
          rcases hs : sAll.drop pos with _ | ⟨s1, _ | ⟨s2, _ | ⟨s3, _ | ⟨s4, _ | ⟨s5, _ | ⟨s6, sNext⟩⟩⟩⟩⟩⟩ <;>
            (rw [hs] at h; try cases h)
          simp only [Bool.and_eq_true] at h
          have haN : aNext = aAll.drop (r0.offset + 4) := by
            have := congrArg (List.drop 6) ha; simp only [List.drop_drop] at this
            simpa [show pos + 6 = r0.offset + 4 by omega] using this.symm
          have hsN : sNext = sAll.drop (r0.offset + 4) := by
            have := congrArg (List.drop 6) hs; simp only [List.drop_drop] at this
            simpa [show pos + 6 = r0.offset + 4 by omega] using this.symm
          rw [haN, hsN] at h
          exact ls_got7_window_aux h.2 hrRest hgot hnotTlsRest (by omega) hclearRest hsortRest
        · rw [ite_eq_right (by simp [hge2])] at h
          by_cases hle : pos ≤ r0.offset
          · rw [ite_eq_left (decide_eq_true hle)] at h
            cases hmg : matchVerbatimGap (r0.offset - pos) (aAll.drop pos) (sAll.drop pos) with
            | none => rw [hmg] at h; cases h
            | some p =>
              rcases p with ⟨aG, sG⟩; rw [hmg] at h
              rcases aG with _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, aNext⟩⟩⟩⟩ <;> try cases h
              rcases sG with _ | ⟨s3, _ | ⟨s4, _ | ⟨s5, _ | ⟨s6, sNext⟩⟩⟩⟩ <;> try cases h
              simp only [Bool.and_eq_true] at h
              rcases ls_matchVerbatimGap_spec hmg with ⟨_, _, _, ha', hs'⟩
              rw [List.drop_drop, show pos + (r0.offset - pos) = r0.offset by omega] at ha' hs'
              have haN : aNext = aAll.drop (r0.offset + 4) := by
                have := congrArg (List.drop 4) ha'; simp only [List.drop_drop, List.drop_succ_cons, List.drop_zero] at this; exact this
              have hsN : sNext = sAll.drop (r0.offset + 4) := by
                have := congrArg (List.drop 4) hs'; simp only [List.drop_drop, List.drop_succ_cons, List.drop_zero] at this; exact this
              rw [haN, hsN] at h
              exact ls_got7_window_aux h.2 hrRest hgot hnotTlsRest (by omega) hclearRest hsortRest
          · rw [ite_eq_right (by simp [hle])] at h; cases h
    · rw [ite_eq_right hGot0] at h
      have hne0 : r ≠ r0 := fun heq => by subst heq; exact hGot0 hgot
      have hrRest : r ∈ rest := (List.mem_cons.mp hr).resolve_left hne0
      have hlt : r0.offset < r.offset := hltOfMem hrRest
      by_cases hGd0 : r0.kind = .tlsgd
      · rw [ite_eq_left (beq_iff_eq.mpr hGd0)] at h
        cases rest with
        | nil => cases h
        | cons r2 rs' =>
          dsimp only at h
          by_cases hpair : (isTlsGetAddrCallReloc r2 && (r2.offset == r0.offset + 8) &&
              decide (r0.offset ≥ 4 ∧ pos ≤ r0.offset - 4)) = true
          · rw [ite_eq_left hpair] at h
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpair
            cases hmg : matchVerbatimGap ((r0.offset - 4) - pos) (aAll.drop pos) (sAll.drop pos) with
            | none => rw [hmg] at h; cases h
            | some p =>
              rcases p with ⟨aWin, sWin⟩; rw [hmg] at h; dsimp only at h
              by_cases h16 : 16 ≤ aWin.length ∧ 16 ≤ sWin.length
              · rw [ite_eq_left (decide_eq_true h16)] at h
                simp only [Bool.and_eq_true] at h
                rcases ls_matchVerbatimGap_spec hmg with ⟨_, _, _, ha', hs'⟩
                have hne2 : r ≠ r2 := fun heq => by
                  subst heq; exact (hnotTls r0 (List.Mem.head _)).1 hGd0 hpair.1.2
                have hr' : r ∈ rs' := (List.mem_cons.mp hrRest).resolve_left hne2
                have hgap' : r0.offset + 12 + 3 ≤ r.offset := (hclear r0 (List.Mem.head _) hlt).2.1 hGd0
                have hnotTls' : notTlsPaired rs' r := fun r1 hr1 => hnotTlsRest r1 (List.Mem.tail r2 hr1)
                have hsort' : rs'.Pairwise (fun x y => x.offset < y.offset) := (List.pairwise_cons.mp hsortRest).2
                have hclear' : ∀ r1 ∈ rs', r1.offset < r.offset →
                    r1.kind ≠ .tlsld ∧
                    (r1.kind = .tlsgd → r1.offset + 12 + 3 ≤ r.offset) ∧
                    (r1.kind ≠ .tlsgd → r1.offset + relocWidth r1.kind + 3 ≤ r.offset) :=
                  fun r1 hr1 hlt1 => hclearRest r1 (List.Mem.tail r2 hr1) hlt1
                rw [ha', hs', List.drop_drop, List.drop_drop] at h
                have h2 := h.2
                rw [List.drop_drop, List.drop_drop,
                  show pos + (r0.offset - 4 - pos) + 16 = r0.offset + 12 by omega] at h2
                exact ls_got7_window_aux h2 hr' hgot hnotTls' hgap' hclear' hsort'
              · rw [ite_eq_right (by simp [h16])] at h; cases h
          · rw [ite_eq_right hpair] at h; cases h
      · rw [ite_eq_right (by simp [hGd0])] at h
        have hNotLd : r0.kind ≠ .tlsld := (hclear r0 (List.Mem.head _) hlt).1
        rw [ite_eq_right (by rw [beq_eq_false_iff_ne.mpr hNotLd]; decide)] at h
        by_cases hle : pos ≤ r0.offset
        · rw [ite_eq_left (decide_eq_true hle)] at h
          cases hmg : matchVerbatimGap (r0.offset - pos) (aAll.drop pos) (sAll.drop pos) with
          | none => rw [hmg] at h; cases h
          | some p =>
            rcases p with ⟨aG, sG⟩; rw [hmg] at h; dsimp only at h
            by_cases hwid : relocWidth r0.kind ≤ aG.length ∧ relocWidth r0.kind ≤ sG.length
            · rw [ite_eq_left (decide_eq_true hwid)] at h
              simp only [Bool.and_eq_true] at h
              rcases ls_matchVerbatimGap_spec hmg with ⟨_, _, _, ha', hs'⟩
              have hgap' : r0.offset + relocWidth r0.kind + 3 ≤ r.offset :=
                (hclear r0 (List.Mem.head _) hlt).2.2 hGd0
              have h2 := h.2
              rw [ha', hs'] at h2
              simp only [List.drop_drop,
                show pos + (r0.offset - pos) + relocWidth r0.kind = r0.offset + relocWidth r0.kind by omega,
                ] at h2
              exact ls_got7_window_aux h2 hrRest hgot hnotTlsRest hgap' hclearRest hsortRest
            · rw [ite_eq_right (by simp [hwid])] at h; cases h
        · rw [ite_eq_right (by simp [hle])] at h; cases h

@[expose] def relocsStrictlySorted : List RelocSite → Bool
  | [] | [_] => true
  | r1 :: r2 :: rest => decide (r1.offset < r2.offset) && relocsStrictlySorted (r2 :: rest)

theorem pairwise_of_relocsStrictlySorted :
    ∀ {rs : List RelocSite}, relocsStrictlySorted rs = true →
      rs.Pairwise (fun x y => x.offset < y.offset)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.Pairwise.cons (by simp) List.Pairwise.nil
  | r1 :: r2 :: rest, h => by
    simp only [relocsStrictlySorted, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := pairwise_of_relocsStrictlySorted h.2
    refine List.Pairwise.cons (fun y hy => ?_) ih
    rcases List.mem_cons.mp hy with rfl | hrest
    · exact h.1
    · exact Nat.lt_trans h.1 ((List.pairwise_cons.mp ih).1 y hrest)

theorem ls_relocs_sorted_eq :
    sortRelocsByOffset langStartInternalAtom.relocs = langStartInternalAtom.relocs := by
  unfold sortRelocsByOffset
  exact ite_eq_left (by decide : relocsSortedByOffset langStartInternalAtom.relocs = true)

theorem ls_relocs_pairwise :
    langStartInternalAtom.relocs.Pairwise (fun x y => x.offset < y.offset) :=
  pairwise_of_relocsStrictlySorted (by decide : relocsStrictlySorted langStartInternalAtom.relocs = true)

theorem codeAtomRealizesSlice_bytes_ls {atom : CodeAtom} {pl : LinkPlacement}
    {slice : List (BitVec 8)} (h : codeAtomRealizesSlice atom pl slice = true) :
    codeAtomRealizesBytes pl (pl.atomAddr atom.id) 0 atom.bytes slice
      (sortRelocsByOffset atom.relocs) = true := by
  unfold codeAtomRealizesSlice at h; simp only [Bool.and_eq_true] at h; exact h.2

/-- Execute any 7-byte `mov dst, [rip + GOT(sym)]` in `langStartInternalAtom` (TLSGD-safe!). -/
theorem step_got_mov_ls {cfg : RunCfg} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {r : RelocSite} {rex modrm : BitVec 8} {dst : Reg64} {rb : X86Regs}
    (hNoExt : ∀ pc, cfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice langStartInternalAtom pl slice = true)
    (hr : r ∈ langStartInternalAtom.relocs) (hgot : r.kind.isGotPcRel = true)
    (hnotTls : notTlsPaired langStartInternalAtom.relocs r)
    (hclear : ∀ r1 ∈ langStartInternalAtom.relocs, r1.offset < r.offset →
      r1.kind ≠ .tlsld ∧
      (r1.kind = .tlsgd → r1.offset + 12 + 3 ≤ r.offset) ∧
      (r1.kind ≠ .tlsgd → r1.offset + relocWidth r1.kind + 3 ≤ r.offset))
    (hadd : r.addend = -4) (hdef : pl.isUndefWeakTarget r.target = false)
    (hRex : rex = 0x48#8 ∨ rex = 0x4C#8) (hMod : (modrm &&& 0xC7#8) = 0x05#8)
    (hDst : Reg64.ofRexBit (rex == 0x4C#8) ((modrm >>> 3).extractLsb' 0 3) = dst)
    (hOrig : (langStartInternalAtom.bytes.drop (r.offset - 3)).take 3 = [rex, 0x8B#8, modrm])
    (hOffGe : 3 ≤ r.offset) :
    let pc := pl.atomAddr langStartInternalAtom.id + BitVec.ofNat 64 (r.offset - 3)
    X86.Reaches cfg pc
      (X86.codeAt (pl.atomAddr langStartInternalAtom.id) slice ∗
        GotSlotFrozen pl r.target ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + 7#64⌝ ∗
        X86.regsOwn (rb.writeReg64 dst (pl.targetBase r.target))) := by
  intro pc
  have hbytes := codeAtomRealizesSlice_bytes_ls hreal
  rw [ls_relocs_sorted_eq] at hbytes
  obtain ⟨a0, a1, a2, s0, s1, s2, s3, s4, s5, s6, haTake, hsTake, hleS, hchk⟩ :=
    ls_got7_window_aux (pos := 0) (by simpa using hbytes) hr hgot hnotTls (by omega) hclear ls_relocs_pairwise
  rw [hOrig] at haTake
  injection haTake with h0 haTake1; injection haTake1 with h1 haTake2; injection haTake2 with h2 _
  subst h0; subst h1; subst h2
  have hTargetEq : pl.codeTargetBase r.target = pl.targetBase r.target := by
    simp [LinkPlacement.codeTargetBase, hdef]
  have hSub : X86.codeAt (pl.atomAddr langStartInternalAtom.id) slice ⊢
      X86.codeAt pc [s0, s1, s2, s3, s4, s5, s6] := by
    rw [← hsTake]
    exact codeAt_atom_subslice hreal (by have := codeAtomRealizesSlice_len_ls hreal; omega)
  have hNextOff : pl.atomAddr langStartInternalAtom.id + BitVec.ofNat 64 (r.offset + 4) = pc + 7#64 := by
    simp only [pc]; bv_omega
  have hRes := gotMovBytesRes_of_window (atom := langStartInternalAtom) hgot hRex hMod hsTake hchk
  cases hRes with
  | unrelaxed s3' s4' s5' s6' htake' hrng hdisp =>
    have hEq7 : [s0, s1, s2, s3, s4, s5, s6] = [rex, 0x8B#8, modrm, s3', s4', s5', s6'] :=
      hsTake.symm.trans htake'
    rw [hEq7] at hSub
    have hEff : pc + BitVec.ofNat 64 7 + (X86.Obj.word32OfBytesLE [s3', s4', s5', s6'] 0).signExtend 64 =
        pl.gotSlot r.target := by
      rw [hdisp, ← hNextOff]
      have hpcRel := pcRel_target_eq (k := r.kind) (Or.inr (Or.inr hgot))
        (base := pl.atomAddr langStartInternalAtom.id) (relocOff := r.offset) (nextOff := r.offset + 4) hrng
      have hInt : r.addend + ((↑(r.offset + 4) : Int) - (r.offset : Int)) = 0 := by omega
      rw [hInt] at hpcRel; simpa using hpcRel
    have hStep := step_gotMov_unrelaxed (cfg := cfg) (pc := pc)
      (disp := (X86.Obj.word32OfBytesLE [s3', s4', s5', s6'] 0).signExtend 64)
      (gotAddr := pl.gotSlot r.target) (val := pl.targetBase r.target)
      (bs := [rex, 0x8B#8, modrm, s3', s4', s5', s6']) (dst := dst) (rb := rb)
      (hNoExt _) (by simp) (by simp) (by rw [← hDst]; exact decode_gotMov_unrelaxed hRex hMod)
      (by simpa using hEff)
    refine X86.Reaches.conseq ?_ (fun pc' => ?_) hStep
    · refine X86.Entails.trans (X86.sepConj_mono_left _ hSub) ?_
      change _ ⊢ (X86.codeAt pc _ ∗ X86.regsOwn rb ∗ X86.ptsTo (pl.gotSlot r.target) .discarded (AsmCore.leBytes64 (pl.targetBase r.target)))
      have hbe : GotSlotFrozen pl r.target =
          X86.ptsTo (pl.gotSlot r.target) .discarded (AsmCore.leBytes64 (pl.targetBase r.target)) := rfl
      rw [hbe]; sep_perm
    · change (⌜pc' = pc + BitVec.ofNat 64 7⌝ ∗ X86.regsOwn (rb.writeReg64 dst (pl.targetBase r.target)) ∗
        X86.ptsTo (pl.gotSlot r.target) .discarded (AsmCore.leBytes64 (pl.targetBase r.target))) ⊢ _
      sep_perm
  | movToLea s3' s4' s5' s6' htake' hrng hdisp =>
    have hEq7 : [s0, s1, s2, s3, s4, s5, s6] = [rex, 0x8D#8, modrm, s3', s4', s5', s6'] :=
      hsTake.symm.trans htake'
    rw [hEq7] at hSub
    have hEff : pc + BitVec.ofNat 64 7 + (X86.Obj.word32OfBytesLE [s3', s4', s5', s6'] 0).signExtend 64 =
        pl.targetBase r.target := by
      rw [hdisp, ← hNextOff, ← hTargetEq]
      have hpcRel := pcRel_target_eq (k := .pc32) (Or.inl rfl)
        (base := pl.atomAddr langStartInternalAtom.id) (relocOff := r.offset) (nextOff := r.offset + 4) hrng
      have hInt : r.addend + ((↑(r.offset + 4) : Int) - (r.offset : Int)) = 0 := by omega
      rw [hInt] at hpcRel; simpa using hpcRel
    have hStep := step_lea_rip (cfg := cfg) (pc := pc)
      (disp := (X86.Obj.word32OfBytesLE [s3', s4', s5', s6'] 0).signExtend 64)
      (bs := [rex, 0x8D#8, modrm, s3', s4', s5', s6']) (dst := dst) (rb := rb)
      (hNoExt _) (by simp) (by simp) (by rw [← hDst]; exact decode_gotMov_lea hRex hMod)
    have hlen7 : ([rex, 0x8D#8, modrm, s3', s4', s5', s6'] : List (BitVec 8)).length = 7 := rfl
    rw [hlen7, hEff] at hStep
    refine X86.Reaches.conseq ?_ (fun _ => ?_) (X86.Reaches.frame (GotSlotFrozen pl r.target) hStep)
    · refine X86.Entails.trans (X86.sepConj_mono_left _ hSub) ?_
      sep_perm
    · sep_perm
  | movToImm32 s0' s2' s3' s4' s5' s6' htake' hRex' hMod' hrng hdisp =>
    have hEq7 : [s0, s1, s2, s3, s4, s5, s6] = [s0', 0xC7#8, s2', s3', s4', s5', s6'] :=
      hsTake.symm.trans htake'
    rw [hEq7] at hSub
    have hVal : (X86.Obj.word32OfBytesLE [s3', s4', s5', s6'] 0).signExtend 64 = pl.targetBase r.target := by
      have hImm := signExtend64_relocWord32_abs32s hrng
      have hAdd0 : r.addend + 4 = 0 := by omega
      rw [hdisp, hImm, hAdd0, hTargetEq, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    have hStep := step_gotMov_imm32 (cfg := cfg) (pc := pc)
      (val := (X86.Obj.word32OfBytesLE [s3', s4', s5', s6'] 0).signExtend 64)
      (bs := [s0', 0xC7#8, s2', s3', s4', s5', s6']) (dst := dst) (rb := rb)
      (hNoExt _) (by simp) (by simp)
      (by rw [← hDst, hRex', hMod']; exact decode_gotMov_imm32 hRex)
    have hlen7 : ([s0', 0xC7#8, s2', s3', s4', s5', s6'] : List (BitVec 8)).length = 7 := rfl
    rw [hlen7, hVal] at hStep
    refine X86.Reaches.conseq ?_ (fun _ => ?_) (X86.Reaches.frame (GotSlotFrozen pl r.target) hStep)
    · refine X86.Entails.trans (X86.sepConj_mono_left _ hSub) ?_
      sep_perm
    · sep_perm

/-- Execute any 6-byte `call QWORD [rip + GOT(sym)]` in `langStartInternalAtom` (TLSGD/TLSLD safe!). -/
theorem step_got_call_ls {runCfg : RunCfg} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {r : RelocSite} {off : Nat} {fnSpec : FnSpec} {rb : X86Regs} {cap : Nat}
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice langStartInternalAtom pl slice = true)
    (hr : r ∈ langStartInternalAtom.relocs) (hgot : r.kind.isGotPcRel = true)
    (hnotTls : notTlsPaired langStartInternalAtom.relocs r)
    (hclear : ∀ r1 ∈ langStartInternalAtom.relocs, r1.offset < r.offset →
      r1.kind ≠ .tlsld ∧
      (r1.kind = .tlsgd → r1.offset + 12 + 3 ≤ r.offset) ∧
      (r1.kind ≠ .tlsgd → r1.offset + relocWidth r1.kind + 3 ≤ r.offset))
    (hoff : r.offset = off + 2) (hOffGe : 3 ≤ r.offset)
    (hadd : r.addend = -4) (hdef : pl.isUndefWeakTarget r.target = false)
    (hOrig : (langStartInternalAtom.bytes.drop off).take 2 = [0xFF#8, 0x15#8])
    (hGotSlot : ctx ⊢ GotSlotFrozen pl r.target)
    (hNoRsp : X86Loc.gpr .rsp ∉ fnSpec.cc.argLocs)
    (hAlign : X86.rspAligned16 (rb.readReg64 .rsp))
    (hRspGe : 8 ≤ (rb.readReg64 .rsp).toNat)
    (hDf : rb.rflags.df = false)
    (hCap : fnSpec.stackNeed + 8 ≤ cap)
    (hCallee : FnSpecAt runCfg (pl.codeTargetBase r.target) ctx fnSpec) :
    let base := pl.atomAddr langStartInternalAtom.id
    let pc := base + BitVec.ofNat 64 off
    let nextRip := base + BitVec.ofNat 64 (off + 6)
    let rbEntry := rb.writeReg64 .rsp (rb.readReg64 .rsp - 8#64)
    X86.Reaches runCfg pc
      (X86.codeAt base slice ∗ ctx ∗ tlsRes fnSpec.tls ∗
        x86V4Arch.ditInv fnSpec.lm ∗ X86.regsOwn rb ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
        fnSpec.spec.pre (readCallConvArgs fnSpec.cc rb))
      (fun pc' =>
        ⌜pc' = nextRip⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜rb'.readReg64 .rsp = rb.readReg64 .rsp ∧ SysvPreserved fnSpec.cc rbEntry rb'⌝ ∗
          X86.regsOwn rb' ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
          fnSpec.spec.post (readCallConvArgs fnSpec.cc rb) (readCallConvRets fnSpec.cc rb')) := by
  intro base pc nextRip rbEntry
  have hbytes := codeAtomRealizesSlice_bytes_ls hreal
  rw [ls_relocs_sorted_eq] at hbytes
  obtain ⟨a0, a1, a2, s0, s1, s2, s3, s4, s5, s6, haTake, hsTake, hleS, hchk7⟩ :=
    ls_got7_window_aux (pos := 0) (by simpa using hbytes) hr hgot hnotTls (by omega) hclear ls_relocs_pairwise
  have ha12 : [a1, a2] = [0xFF#8, 0x15#8] := by
    have := congrArg (List.drop 1) haTake
    simp only [List.drop_take, List.drop_drop, List.drop_succ_cons, List.drop_zero] at this
    rw [show r.offset - 3 + 1 = off by omega] at this
    exact this.symm.trans hOrig
  injection ha12 with ha1 ha2'; injection ha2' with ha2 _; subst ha1; subst ha2
  have hs6 : (slice.drop off).take 6 = [s1, s2, s3, s4, s5, s6] := by
    have := congrArg (List.drop 1) hsTake
    simp only [List.drop_take, List.drop_drop, List.drop_succ_cons, List.drop_zero] at this
    rw [show r.offset - 3 + 1 = off by omega] at this; exact this
  have hchk6 : checkGotWindow6 r.kind (base + BitVec.ofNat 64 r.offset)
      (pl.codeTargetBase r.target) (pl.gotSlot r.target) r.addend
      0xFF#8 0x15#8 s1 s2 s3 s4 s5 s6 = true := by
    have hdetEq : detectGotRelaxBytes 0xFF#8 0x15#8 s1 s2 s6 (some a0) (some s0) =
        detectGotRelaxBytes 0xFF#8 0x15#8 s1 s2 s6 none none := rfl
    unfold checkGotWindow7 at hchk7
    unfold checkGotWindow6
    rw [hdetEq] at hchk7
    cases hdet : detectGotRelaxBytes 0xFF#8 0x15#8 s1 s2 s6 none none with
    | none =>
      rw [hdet] at hchk7
      simp only [Bool.and_eq_true] at hchk7 ⊢
      exact ⟨⟨⟨hchk7.1.1.1.2, hchk7.1.1.2⟩, hchk7.1.2⟩, hchk7.2⟩
    | some rk =>
      rw [hdet] at hchk7
      cases rk with
      | movToImm32 b =>
        exfalso
        unfold detectGotRelaxBytes at hdet
        simp only [show (0xFF#8 == 0x8B#8) = false from rfl, Bool.false_and,
          beq_self_eq_true, Bool.and_self, Bool.false_eq_true, ↓reduceIte] at hdet
        split at hdet
        · cases hdet
        · split at hdet <;> cases hdet
      | _ => exact (Bool.and_eq_true _ _ |>.mp hchk7).2
  have hSub : X86.codeAt base slice ⊢ X86.codeAt pc [s1, s2, s3, s4, s5, s6] := by
    rw [← hs6]
    exact codeAt_atom_subslice hreal (by have := codeAtomRealizesSlice_len_ls hreal; omega)
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ hSub) ?_
  exact step_got_call (hNoExt _) (hNoExt _) hgot hoff hadd hdef hGotSlot
    hNoRsp hAlign hRspGe hDf hCap hCallee hchk6

/-- Execute a direct 5-byte `call rel32` (`.plt32`) instruction in `langStartInternalAtom`. -/
theorem step_plt_call_ls {runCfg : RunCfg} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {r : RelocSite} {off : Nat} {fnSpec : FnSpec} {rb : X86Regs} {cap : Nat}
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice langStartInternalAtom pl slice = true)
    (hr : r ∈ langStartInternalAtom.relocs) (hkind : r.kind = .plt32)
    (hnotTls : notTlsPaired langStartInternalAtom.relocs r)
    (hoff : r.offset = off + 1) (hadd : r.addend = -4)
    (hnoPre : sliceHasNoReloc langStartInternalAtom.relocs off 1 = true)
    (hOrig : (langStartInternalAtom.bytes.drop off).take 1 = [0xE8#8])
    (hBound : off + 5 ≤ langStartInternalAtom.bytes.length)
    (hNoRsp : X86Loc.gpr .rsp ∉ fnSpec.cc.argLocs)
    (hAlign : X86.rspAligned16 (rb.readReg64 .rsp))
    (hRspGe : 8 ≤ (rb.readReg64 .rsp).toNat)
    (hDf : rb.rflags.df = false)
    (hCap : fnSpec.stackNeed + 8 ≤ cap)
    (hCallee : FnSpecAt runCfg (pl.codeTargetBase r.target) ctx fnSpec) :
    let base := pl.atomAddr langStartInternalAtom.id
    let pc := base + BitVec.ofNat 64 off
    let nextRip := base + BitVec.ofNat 64 (off + 5)
    let rbEntry := rb.writeReg64 .rsp (rb.readReg64 .rsp - 8#64)
    X86.Reaches runCfg pc
      (X86.codeAt base slice ∗ ctx ∗ tlsRes fnSpec.tls ∗
        x86V4Arch.ditInv fnSpec.lm ∗ X86.regsOwn rb ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
        fnSpec.spec.pre (readCallConvArgs fnSpec.cc rb))
      (fun pc' =>
        ⌜pc' = nextRip⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜rb'.readReg64 .rsp = rb.readReg64 .rsp ∧ SysvPreserved fnSpec.cc rbEntry rb'⌝ ∗
          X86.regsOwn rb' ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
          fnSpec.spec.post (readCallConvArgs fnSpec.cc rb) (readCallConvRets fnSpec.cc rb')) := by
  intro base pc nextRip rbEntry
  have hpc := codeAt_ls_pc32_bytes hreal hr (Or.inr hkind) hnotTls
    (off := off) (len := 5) (by omega) (by omega) hBound
    (by simpa [show r.offset - off = 1 by omega] using hnoPre)
    (Or.inl (by omega))
  obtain ⟨hwLen, hTgtEq, hCodeEnt⟩ := hpc
  rw [show r.offset - off = 1 by omega, show off + 5 - (r.offset + 4) = 0 by omega,
    hOrig, List.take_zero, List.append_nil] at hCodeEnt
  rcases hW : (slice.drop r.offset).take 4 with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩
  · rw [hW] at hwLen; simp at hwLen
  · rw [hW] at hwLen; simp at hwLen
  · rw [hW] at hwLen; simp at hwLen
  · rw [hW] at hwLen; simp at hwLen
  · cases rest with
    | cons _ _ => rw [hW] at hwLen; simp at hwLen
    | nil =>
      rw [hW] at hTgtEq hCodeEnt
      have hTgt : pc + BitVec.ofNat 64 5 + (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 =
          pl.codeTargetBase r.target := by
        have hEq0 : BitVec.ofInt 64 (r.addend + (((off : Int) + ((5 : Nat) : Int)) - (r.offset : Int))) = 0#64 := by
          rw [show r.addend + (((off : Int) + ((5 : Nat) : Int)) - (r.offset : Int)) = 0 by omega]; rfl
        rw [hEq0, BitVec.add_zero] at hTgtEq
        simpa [pc, bv64_add_ofNat] using hTgtEq
      have hCall := FnSpecAt.call_rel (runCfg := runCfg) (pc := pc)
        (disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64)
        (bs := [0xE8#8, b0, b1, b2, b3]) (ctx := ctx) (fnSpec := fnSpec) (rb := rb) (cap := cap)
        (hNoExt _) (by simp) (by simp) (decode_call_rel32 b0 b1 b2 b3)
        hNoRsp hAlign hRspGe hDf hCap
        (by rw [show ([0xE8#8, b0, b1, b2, b3] : List (BitVec 8)).length = 5 from rfl, hTgt]; exact hCallee)
      refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ hCodeEnt) ?_
      simpa [show ([0xE8#8, b0, b1, b2, b3] : List (BitVec 8)).length = 5 from rfl,
        pc, nextRip, bv64_add_ofNat] using hCall

/-- Extract entry 0 of `langStartSigpipeJtblAtom` (the `.pc32` jump-table offset for `sigpipe = 0`). -/
theorem ls_rodata_jtbl_entry0 (pl : LinkPlacement) :
    RODataAtomLoaded langStartSigpipeJtblAtom pl ⊢
      ∃ₛ disp : BitVec 32,
        ⌜pl.atomAddr langStartSigpipeJtblAtom.id + disp.signExtend 64 =
          pl.atomAddr langStartInternalAtom.id + 0x29d#64⌝ ∗
        X86.ptsToU32 (pl.atomAddr langStartSigpipeJtblAtom.id) .discarded disp := by
  unfold RODataAtomLoaded AtomSep.ObjLink.RODataAtomLoadedG
  refine X86.sepExists_elim fun slice => X86.pure_sepConj_elim_left fun hreal => ?_
  have hrel := AtomSep.ObjLink.dataAtomRealizesSliceFor_reloc (arch := x86RelocArch)
    (atom := langStartSigpipeJtblAtom) (pl := pl) (slice := slice) (off := 0)
    (r := { offset := 0, kind := .pc32, target := .atom langStartInternalAtom.id 0, addend := 669 })
    hreal (by decide) (by decide) (by decide)
  change 0 + 4 ≤ langStartSigpipeJtblAtom.size ∧
    AtomSep.ObjLink.Prel32InRangeCore (pl.atomAddr langStartSigpipeJtblAtom.id + 0#64)
      (pl.resolveTarget (.atom langStartInternalAtom.id 0) 669) ∧
    (slice.drop 0).take 4 =
      AsmCore.leBytes32 ((pl.resolveTarget (.atom langStartInternalAtom.id 0) 669 -
        (pl.atomAddr langStartSigpipeJtblAtom.id + 0#64)).setWidth 32) at hrel
  obtain ⟨_, hRange, hTake4⟩ := hrel
  have hLenS : slice.length = langStartSigpipeJtblAtom.size := by
    unfold AtomSep.ObjLink.dataAtomRealizesSliceFor at hreal
    simp only [Bool.and_eq_true, beq_iff_eq] at hreal; exact hreal.1.1.1
  let tgt := pl.atomAddr langStartInternalAtom.id + 0x29d#64
  have hTgtEq : pl.resolveTarget (.atom langStartInternalAtom.id 0) 669 = tgt := by
    change pl.atomAddr langStartInternalAtom.id + 0#64 + BitVec.ofInt 64 669 = _
    simp only [BitVec.add_zero, tgt]; rfl
  let disp : BitVec 32 := (tgt - pl.atomAddr langStartSigpipeJtblAtom.id).setWidth 32
  have hSext : disp.signExtend 64 = tgt - pl.atomAddr langStartSigpipeJtblAtom.id := by
    rw [hTgtEq, BitVec.add_zero] at hRange
    unfold AtomSep.ObjLink.Prel32InRangeCore at hRange
    dsimp only [disp]
    generalize tgt - pl.atomAddr langStartSigpipeJtblAtom.id = diff at hRange ⊢
    have hLo : -(2 ^ 31 : Int) ≤ diff.toInt := hRange.1
    have hHi : diff.toInt < (2 ^ 31 : Int) := hRange.2
    have hInR : X86.Obj.relocInRange .abs32s 0#64 diff 0 = true := by
      simp only [X86.Obj.relocInRange, X86.Obj.inSigned32Range, Int.add_zero, Bool.and_eq_true,
        decide_eq_true_eq]
      exact ⟨hLo, hHi⟩
    have hS := signExtend64_relocWord32_abs32s hInR
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at hS
    simpa [X86.Obj.relocWord32, BitVec.ofInt_toInt] using hS
  have hAddEq : pl.atomAddr langStartSigpipeJtblAtom.id + disp.signExtend 64 = tgt := by
    rw [hSext, BitVec.add_comm, BitVec.sub_add_cancel]
  have hSlice4 : X86.ptsTo (pl.atomAddr langStartSigpipeJtblAtom.id) .discarded slice ⊢
      X86.ptsToU32 (pl.atomAddr langStartSigpipeJtblAtom.id) .discarded disp := by
    have hLenLe : slice.length ≤ 2 ^ 64 := by
      rw [hLenS]; exact Nat.le_trans (by decide : langStartSigpipeJtblAtom.size ≤ 16) le16_pow64_ls
    have hsplit := X86.ptsTo_split (addr := pl.atomAddr langStartSigpipeJtblAtom.id) (q := .discarded)
      (bs := slice) (k := 4) (by rw [hLenS]; decide) hLenLe
    rw [List.drop_zero, hTgtEq, BitVec.add_zero] at hTake4
    refine X86.Entails.trans (X86.Entails.of_eq hsplit) ?_
    rw [hTake4]
    change (X86.ptsToU32 (pl.atomAddr langStartSigpipeJtblAtom.id) .discarded disp ∗
      X86.ptsTo _ .discarded _) ⊢ _
    sep_perm
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ disp)
  exact X86.pure_sepConj_intro_left hAddEq hSlice4

/-- Exact decoder for `0f 28 05 b0 b1 b2 b3` (`movaps xmm0, XMMWORD PTR [rip + disp32]`). -/
theorem decode_movaps_xmm0_rip (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x0f#8, 0x28#8, 0x05#8, b0, b1, b2, b3] =
      some (.sseMove128 .movaps (.xmm .xmm0)
        (.mem (ripRelAddr ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64))), 7) := by
  rw [← bv32_append_eq_word32OfBytesLE]
  rfl

/-- Exact decoder for `0f b6 05 b0 b1 b2 b3` (`movzx eax, BYTE PTR [rip + disp32]`). -/
theorem decode_movzx_eax_rip8 (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x0f#8, 0xb6#8, 0x05#8, b0, b1, b2, b3] =
      some (.movzx .D32 .B8 .rax
        (.mem (ripRelAddr ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64))), 7) := by
  rw [← bv32_append_eq_word32OfBytesLE]
  rfl

/-- Exact decoder for `c6 05 b0 b1 b2 b3 01` (`mov BYTE PTR [rip + disp32], 0x1`). -/
theorem decode_mov_rip8_imm1 (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0xc6#8, 0x05#8, b0, b1, b2, b3, 0x01#8] =
      some (.mov .B8 (.mem (ripRelAddr ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64)))
        (.imm 1#64), 7) := by
  rw [← bv32_append_eq_word32OfBytesLE]
  rfl

/-- Exact decoder for `f0 48 0f b1 15 b0 b1 b2 b3` (`lock cmpxchg QWORD PTR [rip + disp32], rdx`). -/
theorem decode_lock_cmpxchg_rip_rdx (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0xf0#8, 0x48#8, 0x0f#8, 0xb1#8, 0x15#8, b0, b1, b2, b3] =
      some (.lockCmpxchg .Q64
        (ripRelAddr ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64))
        (.reg .rdx), 9) := by
  rw [← bv32_append_eq_word32OfBytesLE]
  rfl

/-- Exact decoder for `f0 48 0f b1 0d b0 b1 b2 b3` (`lock cmpxchg QWORD PTR [rip + disp32], rcx`). -/
theorem decode_lock_cmpxchg_rip_rcx (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0xf0#8, 0x48#8, 0x0f#8, 0xb1#8, 0x0d#8, b0, b1, b2, b3] =
      some (.lockCmpxchg .Q64
        (ripRelAddr ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64))
        (.reg .rcx), 9) := by
  rw [← bv32_append_eq_word32OfBytesLE]
  rfl

theorem decode_mov_rax_rip64 (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x48#8, 0x8b#8, 0x05#8, b0, b1, b2, b3] =
      some (.mov .Q64 (.reg .rax)
        (.mem (ripRelAddr ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64))), 7) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl

theorem decode_mov_rip64_rdx (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x48#8, 0x89#8, 0x15#8, b0, b1, b2, b3] =
      some (.mov .Q64 (.mem (ripRelAddr ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64)))
        (.reg .rdx), 7) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl

theorem decode_mov_rip64_rax (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x48#8, 0x89#8, 0x05#8, b0, b1, b2, b3] =
      some (.mov .Q64 (.mem (ripRelAddr ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64)))
        (.reg .rax), 7) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl

theorem decode_mov_rip64_r12 (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x4c#8, 0x89#8, 0x25#8, b0, b1, b2, b3] =
      some (.mov .Q64 (.mem (ripRelAddr ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64)))
        (.reg .r12), 7) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl

theorem decode_mov_rip64_r15 (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x4c#8, 0x89#8, 0x3d#8, b0, b1, b2, b3] =
      some (.mov .Q64 (.mem (ripRelAddr ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64)))
        (.reg .r15), 7) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl

theorem decode_lea_rcx_rip (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x48#8, 0x8d#8, 0x0d#8, b0, b1, b2, b3] =
      some (.lea .Q64 .rcx (ripRelAddr ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64)), 7) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl

theorem decode_lea_rdi_rip (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x48#8, 0x8d#8, 0x3d#8, b0, b1, b2, b3] =
      some (.lea .Q64 .rdi (ripRelAddr ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64)), 7) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl

theorem decode_lea_r8_rip (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x4c#8, 0x8d#8, 0x05#8, b0, b1, b2, b3] =
      some (.lea .Q64 .r8 (ripRelAddr ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64)), 7) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl

theorem step_mov_reg64_rip_mem64_ls {cfg : RunCfg} {pc disp : BitVec 64}
    {bs : List (BitVec 8)} {dst : Reg64} {rb : X86Regs} {dq : Dfrac} {v : BitVec 64}
    (hNoExt : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .Q64 (.reg dst) (.mem (ripRelAddr disp)), bs.length)) :
    let addr := pc + BitVec.ofNat 64 bs.length + disp
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU64 addr dq v)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeReg64 dst v) ∗ X86.ptsToU64 addr dq v) := by
  intro addr
  refine X86.Reaches.mono_post (fun _ => X86.sepConj_mono_right _ elim_agreeExcept_zero_ls)
    (X86.Reaches.step_mem_read (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb.writeReg64 dst v)
      (q := dq) (memBs := AsmCore.leBytes64 v)
      (ug := 0#16) (uf := RFlagsMask.none)
      hNoExt hpos hle15 hdec fun s hrun hrip hrb hRd hRdBs => ?_)
  subst hrb; subst hrip
  have hVal : s.mem.read64 addr = v := mem_read64_of_leBytes64_ls hRdBs
  have hres : X86.execInstPure (.mov .Q64 (.reg dst) (.mem (ripRelAddr disp))) bs.length s =
      EvalResult.pure ((s.writeReg64 dst v).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readOperand, readRmOperand, writeRmOperand, evalAddr,
      evalEffectiveOffset, ripRelAddr, readOpSize, CpuState.writeRegSize, OpSize.bytes]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hRd8' : s.mem.canRead (s.rip + BitVec.ofNat 64 bs.length + disp) 8 = true := hRd
    have hVal' : s.mem.read64 (s.rip + BitVec.ofNat 64 bs.length + disp) = v := hVal
    rw [hRd8', hVal']; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  dsimp only; rw [hres]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_mov_rip_mem64_reg64_ls {cfg : RunCfg} {pc disp : BitVec 64}
    {bs : List (BitVec 8)} {src : Reg64} {rb : X86Regs} {oldVal : BitVec 64}
    (hNoExt : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .Q64 (.mem (ripRelAddr disp)) (.reg src), bs.length)) :
    let addr := pc + BitVec.ofNat 64 bs.length + disp
    let newVal := rb.readReg64 src
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU64 addr .full oldVal)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn rb ∗ X86.ptsToU64 addr .full newVal) := by
  intro addr newVal
  refine X86.Reaches.mono_post (fun _ => X86.sepConj_mono_right _ elim_agreeExcept_zero_ls)
    (X86.Reaches.step_mem_write_ptsTo (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb)
      (bsOld := AsmCore.leBytes64 oldVal) (bsNew := AsmCore.leBytes64 newVal)
      (ug := 0#16) (uf := RFlagsMask.none)
      hNoExt hpos hle15 hdec (by simp [AsmCore.leBytes64]) fun s hrun hrip hrb hWr _ _ => ?_)
  subst hrb; subst hrip
  have hWr8 : s.mem.canWrite addr 8 = true := hWr
  have hres : X86.execInstPure (.mov .Q64 (.mem (ripRelAddr disp)) (.reg src)) bs.length s =
      EvalResult.pure ((s.setMem (s.mem.writeBytes addr (AsmCore.leBytes64 newVal))).setRip
        (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readOperand, writeRmOperand, evalAddr,
      evalEffectiveOffset, ripRelAddr, writeOpSize, CpuState.readRegSize, OpSize.bytes]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hWr8' : s.mem.canWrite (s.rip + BitVec.ofNat 64 bs.length + disp) 8 = true := hWr8
    rw [hWr8']; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, X86.mem_write64_eq_writeBytes]; rfl
  dsimp only; rw [hres]
  exact mem_write_pure_obligations_ls hrun rfl (by simp [AsmCore.leBytes64])

theorem step_movzx_reg32_rip_mem8_ls {cfg : RunCfg} {pc disp : BitVec 64}
    {bs : List (BitVec 8)} {dst : Reg64} {rb : X86Regs} {dq : Dfrac} {b : BitVec 8}
    (hNoExt : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.movzx .D32 .B8 dst (.mem (ripRelAddr disp)), bs.length)) :
    let addr := pc + BitVec.ofNat 64 bs.length + disp
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsTo addr dq [b])
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeReg64 dst (b.zeroExtend 64)) ∗ X86.ptsTo addr dq [b]) := by
  intro addr
  refine X86.Reaches.mono_post (fun _ => X86.sepConj_mono_right _ elim_agreeExcept_zero_ls)
    (X86.Reaches.step_mem_read (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb.writeReg64 dst (b.zeroExtend 64))
      (q := dq) (memBs := [b]) (ug := 0#16) (uf := RFlagsMask.none)
      hNoExt hpos hle15 hdec fun s hrun hrip hrb hRd hRdBs => ?_)
  subst hrb; subst hrip
  have hb0 : s.mem.read8 addr = b := by simpa [BitVec.add_zero] using hRdBs 0 (by simp)
  have htr : ((b.zeroExtend 64).truncate 32).zeroExtend 64 = b.zeroExtend 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
    by_cases h8 : i < 8
    · simp [show i < 32 by omega]
    · have hge : b.getLsbD i = false := by
        have hlt : b.toNat < 2 ^ i := Nat.lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by decide) (by omega))
        simp [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]
      simp [hge]
  have hres : X86.execInstPure (.movzx .D32 .B8 dst (.mem (ripRelAddr disp))) bs.length s =
      EvalResult.pure ((s.writeReg64 dst (b.zeroExtend 64)).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readRmOperand, evalAddr, evalEffectiveOffset,
      ripRelAddr, readOpSize, CpuState.writeRegSize, CpuState.writeReg32, OpSize.bytes]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hRd1' : s.mem.canRead (s.rip + BitVec.ofNat 64 bs.length + disp) 1 = true := hRd
    have hb0' : s.mem.read8 (s.rip + BitVec.ofNat 64 bs.length + disp) = b := hb0
    rw [hRd1', hb0']; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, htr]; rfl
  dsimp only; rw [hres]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- 128-bit value of `langStartPollConstAtom` (`{fd=1,0,0; fd=2,0,0}`). -/
abbrev lsPollConst128 : BitVec 128 := 0x00000000000000020000000000000001#128

theorem lsPollConst_bytes_eq :
    AsmCore.leBytes128 lsPollConst128 = langStartPollConstAtom.bytes := by decide

/-- Extract `ptsToU128` and 16-byte alignment from `RODataAtomLoaded langStartPollConstAtom pl`. -/
theorem ls_rodata_poll_const (pl : LinkPlacement) :
    RODataAtomLoaded langStartPollConstAtom pl ⊢
      ⌜(pl.atomAddr langStartPollConstAtom.id).toNat % 16 = 0⌝ ∗
      X86.ptsToU128 (pl.atomAddr langStartPollConstAtom.id) .discarded lsPollConst128 := by
  unfold RODataAtomLoaded AtomSep.ObjLink.RODataAtomLoadedG
  refine X86.sepExists_elim fun slice => X86.pure_sepConj_elim_left fun hreal => ?_
  have hAlign : (pl.atomAddr langStartPollConstAtom.id).toNat % 16 = 0 := by
    unfold AtomSep.ObjLink.dataAtomRealizesSliceFor at hreal
    simp only [Bool.and_eq_true, beq_iff_eq] at hreal
    simpa [show langStartPollConstAtom.align.max 1 = 16 from by decide] using hreal.1.1.2
  have hSelf : AtomSep.ObjLink.dataAtomRealizesSliceFor x86RelocArch langStartPollConstAtom pl
      langStartPollConstAtom.bytes = true := by
    unfold AtomSep.ObjLink.dataAtomRealizesSliceFor at hreal ⊢
    simp only [Bool.and_eq_true, beq_iff_eq] at hreal ⊢
    refine ⟨⟨⟨by decide, hreal.1.1.2⟩, hreal.1.2⟩, ?_⟩
    simp [AtomSep.ObjLink.dataAtomRealizesBytesFor, x86RelocArch,
      langStartPollConstAtom, std_cst16_offf0Atom]
  have hSlice : slice = langStartPollConstAtom.bytes :=
    AtomSep.ObjLink.dataAtomRealizesSliceFor_unique hreal hSelf
  refine X86.pure_sepConj_intro_left hAlign ?_
  rw [hSlice, ← lsPollConst_bytes_eq]
  exact X86.Entails.rfl

@[expose] def notTlsPairedBool (rs : List RelocSite) (r : RelocSite) : Bool :=
  rs.all fun r1 =>
    (!(r1.kind == .tlsgd && r.offset == r1.offset + 8)) &&
    (!(r1.kind == .tlsld && (r.offset == r1.offset + 5 || r.offset == r1.offset + 6)))

theorem notTlsPaired_of_bool {rs : List RelocSite} {r : RelocSite}
    (h : notTlsPairedBool rs r = true) : notTlsPaired rs r := by
  intro r1 hr1
  have h1 := List.all_eq_true.mp h r1 hr1
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.or_eq_false_iff,
    beq_eq_false_iff_ne] at h1
  constructor
  · intro hgd hoff; rcases h1.1 with hne | hne
    · exact hne hgd
    · exact hne hoff
  · intro hld; constructor <;> intro hoff
    · rcases h1.2 with hne | hne
      · exact hne hld
      · exact hne.1 hoff
    · rcases h1.2 with hne | hne
      · exact hne hld
      · exact hne.2 hoff

@[expose] def gotClearBool (rs : List RelocSite) (r : RelocSite) : Bool :=
  rs.all fun r1 =>
    if r1.offset < r.offset then
      (r1.kind != .tlsld) &&
      (if r1.kind == .tlsgd then decide (r1.offset + 12 + 3 ≤ r.offset)
       else decide (r1.offset + relocWidth r1.kind + 3 ≤ r.offset))
    else true

theorem gotClear_of_bool {rs : List RelocSite} {r : RelocSite}
    (h : gotClearBool rs r = true) :
    ∀ r1 ∈ rs, r1.offset < r.offset →
      r1.kind ≠ .tlsld ∧
      (r1.kind = .tlsgd → r1.offset + 12 + 3 ≤ r.offset) ∧
      (r1.kind ≠ .tlsgd → r1.offset + relocWidth r1.kind + 3 ≤ r.offset) := by
  intro r1 hr1 hlt
  have h1 := List.all_eq_true.mp h r1 hr1
  rw [ite_eq_left hlt] at h1
  simp only [Bool.and_eq_true, bne_iff_ne] at h1
  refine ⟨h1.1, fun hgd => ?_, fun hngd => ?_⟩
  · have h2 := h1.2; rw [ite_eq_left (beq_iff_eq.mpr hgd)] at h2; exact of_decide_eq_true h2
  · have h2 := h1.2; rw [ite_eq_right (by rw [beq_eq_false_iff_ne.mpr hngd]; decide)] at h2; exact of_decide_eq_true h2

/-- Extract an unmodified instruction immediately preceding a 6-byte `call [GOT]` (`FF 15`)
    whose final byte overlaps the 7-byte GOT window byte `r.offset - 3`. -/
theorem ls_noReloc_before_got_call {pl : LinkPlacement} {slice : List (BitVec 8)}
    (hreal : codeAtomRealizesSlice langStartInternalAtom pl slice = true)
    (off len : Nat) (bs : List (BitVec 8)) (r : RelocSite)
    (hlen : 1 ≤ len := by omega) (hEq : r.offset = off + len + 2 := by decide)
    (hr : r ∈ langStartInternalAtom.relocs := by decide)
    (hgot : r.kind.isGotPcRel = true := by rfl)
    (hnotTls : notTlsPaired langStartInternalAtom.relocs r := by exact notTlsPaired_of_bool (by decide))
    (hclear : ∀ r1 ∈ langStartInternalAtom.relocs, r1.offset < r.offset →
      r1.kind ≠ .tlsld ∧
      (r1.kind = .tlsgd → r1.offset + 12 + 3 ≤ r.offset) ∧
      (r1.kind ≠ .tlsgd → r1.offset + relocWidth r1.kind + 3 ≤ r.offset) := by exact gotClear_of_bool (by decide))
    (hOrigGot : (langStartInternalAtom.bytes.drop (r.offset - 2)).take 2 = [0xFF#8, 0x15#8] := by decide)
    (hnoPre : sliceHasNoReloc langStartInternalAtom.relocs off (len - 1) = true := by decide)
    (hTake : (langStartInternalAtom.bytes.drop off).take len = bs := by decide)
    (hoff : off + len ≤ 1449 := by omega) :
    X86.codeAt (pl.atomAddr langStartInternalAtom.id) slice ⊢
      X86.codeAt (pl.atomAddr langStartInternalAtom.id + BitVec.ofNat 64 off) bs := by
  have hbytes := codeAtomRealizesSlice_bytes_ls hreal
  rw [ls_relocs_sorted_eq] at hbytes
  obtain ⟨a0, a1, a2, s0, s1, s2, s3, s4, s5, s6, haTake, hsTake, _, hchk7⟩ :=
    ls_got7_window_aux (pos := 0) (by simpa using hbytes) hr hgot hnotTls (by omega) hclear ls_relocs_pairwise
  have ha12 : [a1, a2] = [0xFF#8, 0x15#8] := by
    have := congrArg (List.drop 1) haTake
    simp only [List.drop_take, List.drop_drop, List.drop_succ_cons, List.drop_zero] at this
    rw [show r.offset - 3 + 1 = r.offset - 2 by omega] at this
    exact this.symm.trans hOrigGot
  injection ha12 with ha1 ha2'; injection ha2' with ha2 _; subst ha1; subst ha2
  have hs0Eq : s0 = a0 := by
    unfold checkGotWindow7 at hchk7
    cases hdet : detectGotRelaxBytes 0xFF#8 0x15#8 s1 s2 s6 (some a0) (some s0) with
    | none =>
      rw [hdet] at hchk7
      simp only [Bool.and_eq_true, beq_iff_eq] at hchk7
      exact hchk7.1.1.1.1
    | some rk =>
      rw [hdet] at hchk7
      cases rk with
      | movToImm32 b =>
        exfalso
        unfold detectGotRelaxBytes at hdet
        simp only [show (0xFF#8 == 0x8B#8) = false from rfl, Bool.false_and,
          beq_self_eq_true, Bool.and_self, Bool.false_eq_true, ↓reduceIte] at hdet
        split at hdet
        · cases hdet
        · split at hdet <;> cases hdet
      | _ =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hchk7
        exact hchk7.1
  have hPreEq : (slice.drop off).take (len - 1) = (langStartInternalAtom.bytes.drop off).take (len - 1) :=
    codeAtomRealizesSlice_slice_eq_of_bool hreal hnoPre
  have hLastEq : (slice.drop (off + (len - 1))).take 1 =
      (langStartInternalAtom.bytes.drop (off + (len - 1))).take 1 := by
    have h1 := congrArg (List.take 1) hsTake
    have h2 := congrArg (List.take 1) haTake
    simp only [List.take_take, show Nat.min 1 7 = 1 from rfl, show Nat.min 1 3 = 1 from rfl,
      List.take_succ_cons, List.take_zero] at h1 h2
    rw [show r.offset - 3 = off + (len - 1) by omega] at h1 h2
    rw [h1, h2, hs0Eq]
  have hFullEq : (slice.drop off).take len = bs := by
    have hlen' : len = (len - 1) + 1 := by omega
    have hsplitS : (slice.drop off).take len =
        (slice.drop off).take (len - 1) ++ (slice.drop (off + (len - 1))).take 1 := by
      rw [hlen', List.take_add, List.drop_drop, show len - 1 + 1 - 1 = len - 1 by omega]
    have hsplitA : (langStartInternalAtom.bytes.drop off).take len =
        (langStartInternalAtom.bytes.drop off).take (len - 1) ++
          (langStartInternalAtom.bytes.drop (off + (len - 1))).take 1 := by
      rw [hlen', List.take_add, List.drop_drop, show len - 1 + 1 - 1 = len - 1 by omega]
    rw [hsplitS, hPreEq, hLastEq, ← hsplitA, hTake]
  rw [← hFullEq]
  exact codeAt_atom_subslice hreal (by have := codeAtomRealizesSlice_len_ls hreal; omega)

/-- Generic 4-byte `.pc32` target-address extraction for `langStartInternalAtom`. -/
theorem ls_pc32_step_prep {pl : LinkPlacement} {slice : List (BitVec 8)}
    (hreal : codeAtomRealizesSlice langStartInternalAtom pl slice = true)
    (r : RelocSite) (off len : Nat) (preBytes sufBytes : List (BitVec 8)) (targetAddr : BitVec 64)
    (hr : r ∈ langStartInternalAtom.relocs := by decide)
    (hkind : r.kind = .pc32 := by rfl)
    (hnotTls : notTlsPairedBool langStartInternalAtom.relocs r = true := by decide)
    (hpre : off ≤ r.offset := by decide) (hsuf : r.offset + 4 ≤ off + len := by decide)
    (hoff : off + len ≤ 1449 := by decide)
    (hnoPre : sliceHasNoReloc langStartInternalAtom.relocs off (r.offset - off) = true := by decide)
    (hnoSuf : off + len = r.offset + 4 ∨
      sliceHasNoReloc langStartInternalAtom.relocs (r.offset + 4) (off + len - (r.offset + 4)) = true :=
      by left; decide)
    (hPreEq : (langStartInternalAtom.bytes.drop off).take (r.offset - off) = preBytes := by decide)
    (hSufEq : (langStartInternalAtom.bytes.drop (r.offset + 4)).take (off + len - (r.offset + 4)) = sufBytes := by decide)
    (hAddMatch : r.addend + (((off : Int) + (len : Int)) - (r.offset : Int)) = 0 := by decide)
    (hTarget : pl.codeTargetBase r.target = targetAddr := by
      simp [LinkPlacement.codeTargetBase, LinkPlacement.targetBase, LinkPlacement.isUndefWeakTarget, BitVec.add_zero]) :
    ∃ b0 b1 b2 b3 : BitVec 8,
      (pl.atomAddr langStartInternalAtom.id + BitVec.ofNat 64 off) + BitVec.ofNat 64 len +
          (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 = targetAddr ∧
      (X86.codeAt (pl.atomAddr langStartInternalAtom.id) slice ⊢
        X86.codeAt (pl.atomAddr langStartInternalAtom.id + BitVec.ofNat 64 off)
          (preBytes ++ [b0, b1, b2, b3] ++ sufBytes)) := by
  obtain ⟨hwLen, hTgtEq, hCodeEnt⟩ :=
    codeAt_ls_pc32_bytes hreal hr (Or.inl hkind) (notTlsPaired_of_bool hnotTls)
      hpre hsuf (by rw [ls_bytes_len]; exact hoff) hnoPre hnoSuf
  rw [hPreEq, hSufEq] at hCodeEnt
  rcases hW : (slice.drop r.offset).take 4 with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩
  · rw [hW] at hwLen; simp at hwLen
  · rw [hW] at hwLen; simp at hwLen
  · rw [hW] at hwLen; simp at hwLen
  · rw [hW] at hwLen; simp at hwLen
  · cases rest with
    | cons _ _ => rw [hW] at hwLen; simp at hwLen
    | nil =>
      rw [hW] at hTgtEq hCodeEnt
      refine ⟨b0, b1, b2, b3, ?_, hCodeEnt⟩
      have hEq0 : BitVec.ofInt 64 (r.addend + (((off : Int) + (len : Int)) - (r.offset : Int))) = 0#64 := by
        rw [hAddMatch]; rfl
      rw [hEq0, BitVec.add_zero, hTarget] at hTgtEq
      simpa [bv64_add_ofNat] using hTgtEq

/-! ## 3. Modular Stage Proofs (`ls_stage1_tid` .. `ls_stage5_main_exit`) -/

theorem step_nop_ls {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)} {rb : X86Regs}
    (hNoExt : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.nop, bs.length)) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗ X86.regsOwn rb) := by
  refine X86.Reaches.mono_post (fun _ => X86.sepConj_mono_right _ elim_agreeExcept_zero_pure_ls)
    (X86.reaches_step_pure (nextPc := pc + BitVec.ofNat 64 bs.length) (rb' := rb)
      (ug := 0#16) (uf := RFlagsMask.none) hNoExt hpos hle15 hdec fun s hrun hrip hrb => ?_)
  subst hrb; subst hrip
  have hres : X86.execInstPure .nop bs.length s =
      EvalResult.pure (s.setRip (s.rip + BitVec.ofNat 64 bs.length)) := rfl
  dsimp only; rw [hres]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem ls_bind {cfg : RunCfg} {pc nextPc : BitVec 64} {P0 P1 Q1 F : X86.SepProp}
    {Q : BitVec 64 → X86.SepProp}
    (hstep : X86.Reaches cfg pc P1 (fun pc' => ⌜pc' = nextPc⌝ ∗ Q1))
    (hpre : P0 ⊢ P1 ∗ F)
    (hcont : X86.Reaches cfg nextPc (Q1 ∗ F) Q) :
    X86.Reaches cfg pc P0 Q := by
  refine X86.Reaches.trans (X86.Reaches.mono_pre hpre (X86.Reaches.frame F hstep)) ?_
  intro pc'
  refine X86.Reaches.mono_pre (by sep_perm : (⌜pc' = nextPc⌝ ∗ Q1) ∗ F ⊢ ⌜pc' = nextPc⌝ ∗ (Q1 ∗ F)) ?_
  refine X86.reaches_pure_elim fun h => by subst h; exact hcont

theorem ls_bind_ex {cfg : RunCfg} {pc nextPc : BitVec 64} {α : Type}
    {P0 P1 F : X86.SepProp} {p : α → Prop} {Q1 : α → X86.SepProp}
    {Q : BitVec 64 → X86.SepProp}
    (hstep : X86.Reaches cfg pc P1 (fun pc' => ⌜pc' = nextPc⌝ ∗ ∃ₛ x : α, ⌜p x⌝ ∗ Q1 x))
    (hpre : P0 ⊢ P1 ∗ F)
    (hcont : ∀ x, p x → X86.Reaches cfg nextPc (Q1 x ∗ F) Q) :
    X86.Reaches cfg pc P0 Q := by
  refine X86.Reaches.trans (X86.Reaches.mono_pre hpre (X86.Reaches.frame F hstep)) ?_
  intro pc'
  refine X86.Reaches.mono_pre (by sep_perm :
    (⌜pc' = nextPc⌝ ∗ ∃ₛ x : α, ⌜p x⌝ ∗ Q1 x) ∗ F ⊢ ⌜pc' = nextPc⌝ ∗ ((∃ₛ x : α, ⌜p x⌝ ∗ Q1 x) ∗ F)) ?_
  refine X86.reaches_pure_elim fun h => ?_
  subst h
  refine X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
  refine X86.reaches_exists_elim fun x => ?_
  refine X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) ?_
  exact X86.reaches_pure_elim (hcont x)

theorem ls_bupd_ptsTo_pair {a1 a2 : BitVec 64} {bs1 bs2 : List (BitVec 8)} :
    (X86.ptsTo a1 .full bs1 ∗ X86.ptsTo a2 .full bs2) ⊢
      |==> (X86.ptsToUninit a1 bs1.length ∗ X86.ptsToUninit a2 bs2.length) :=
  X86.Entails.trans (X86.sepConj_mono (X86.ptsTo_to_uninit a1 bs1) (X86.ptsTo_to_uninit a2 bs2))
    (X86.bupd_sepConj _ _)

theorem ls_ptsToU64_to_uninit (a v : BitVec 64) :
    X86.ptsToU64 a .full v ⊢ |==> X86.ptsToUninit a 8 :=
  X86.ptsTo_to_uninit a (AsmCore.leBytes64 v)

theorem ls_ptsToU128_to_uninit (a : BitVec 64) (v : BitVec 128) :
    X86.ptsToU128 a .full v ⊢ |==> X86.ptsToUninit a 16 :=
  X86.ptsTo_to_uninit a (AsmCore.leBytes128 v)

theorem ls_ptsToU32_to_uninit (a : BitVec 64) (v : BitVec 32) :
    X86.ptsToU32 a .full v ⊢ |==> X86.ptsToUninit a 4 :=
  X86.ptsTo_to_uninit a (AsmCore.leBytes32 v)

theorem ls_bupd_step {cfg : RunCfg} {pc : BitVec 64} {P P' R : X86.SepProp}
    {Q : BitVec 64 → X86.SepProp}
    (hb : P ⊢ |==> P') (h : X86.Reaches cfg pc (P' ∗ R) Q) :
    X86.Reaches cfg pc (P ∗ R) Q :=
  X86.Reaches.bupd_left
    (X86.Entails.trans (X86.sepConj_mono_left R hb) (X86.bupd_frame_r _ _)) h

theorem ls_uninit_join {a : BitVec 64} {n m : Nat} (hle : n + m ≤ 2 ^ 64) :
    (X86.ptsToUninit a n ∗ X86.ptsToUninit (a + BitVec.ofNat 64 n) m) ⊢
      X86.ptsToUninit a (n + m) :=
  X86.Entails.of_eq (X86.ptsToUninit_add hle).symm

theorem ls_uninit_split {a : BitVec 64} {n m : Nat} (hle : n + m ≤ 2 ^ 64) :
    X86.ptsToUninit a (n + m) ⊢
      (X86.ptsToUninit a n ∗ X86.ptsToUninit (a + BitVec.ofNat 64 n) m) :=
  X86.Entails.of_eq (X86.ptsToUninit_add hle)

theorem ls_uninit152_split_poll (rbp : BitVec 64) :
    X86.ptsToUninit (rbp - 0xe0#64) 152 ⊢
      X86.ptsToUninit (rbp - 0xe0#64) 8 ∗
      X86.ptsToUninit (rbp - 0xd8#64) 16 ∗
      X86.ptsToUninit (rbp - 0xc8#64) 128 := by
  have h1 := X86.ptsToUninit_add (addr := rbp - 0xe0#64) (n := 8) (m := 144) le152_pow64_ls
  have h2 := X86.ptsToUninit_add (addr := rbp - 0xd8#64) (n := 16) (m := 128)
    (Nat.le_trans (by decide : 144 ≤ 152) le152_pow64_ls)
  rw [show (rbp - 0xe0#64) + BitVec.ofNat 64 8 = rbp - 0xd8#64 by bv_omega] at h1
  rw [show (rbp - 0xd8#64) + BitVec.ofNat 64 16 = rbp - 0xc8#64 by bv_omega] at h2
  rw [show (152 : Nat) = 8 + 144 from rfl, h1, show (144 : Nat) = 16 + 128 from rfl, h2]
  exact X86.Entails.rfl

theorem ls_poll_to_uninit152 (rbp : BitVec 64) (b0 b1 b2 : BitVec 8) :
    (X86.ptsTo (rbp - 0xe0#64) .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, b0, 0#8] ∗
     X86.ptsTo (rbp - 0xd8#64) .full [1#8, 0#8, 0#8, 0#8, 0#8, 0#8, b1, 0#8] ∗
     X86.ptsTo (rbp - 0xd0#64) .full [2#8, 0#8, 0#8, 0#8, 0#8, 0#8, b2, 0#8] ∗
     X86.ptsToUninit (rbp - 0xc8#64) 128) ⊢
      |==> X86.ptsToUninit (rbp - 0xe0#64) 152 := by
  have hb0 := X86.ptsTo_to_uninit (rbp - 0xe0#64) [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, b0, 0#8]
  have hb1 := X86.ptsTo_to_uninit (rbp - 0xd8#64) [1#8, 0#8, 0#8, 0#8, 0#8, 0#8, b1, 0#8]
  have hb2 := X86.ptsTo_to_uninit (rbp - 0xd0#64) [2#8, 0#8, 0#8, 0#8, 0#8, 0#8, b2, 0#8]
  have h1 := X86.ptsToUninit_add (addr := rbp - 0xe0#64) (n := 8) (m := 144) le152_pow64_ls
  have h2 := X86.ptsToUninit_add (addr := rbp - 0xd8#64) (n := 8) (m := 136)
    (Nat.le_trans (by decide : 144 ≤ 152) le152_pow64_ls)
  have h3 := X86.ptsToUninit_add (addr := rbp - 0xd0#64) (n := 8) (m := 128)
    (Nat.le_trans (by decide : 136 ≤ 152) le152_pow64_ls)
  rw [show (rbp - 0xe0#64) + BitVec.ofNat 64 8 = rbp - 0xd8#64 by bv_omega] at h1
  rw [show (rbp - 0xd8#64) + BitVec.ofNat 64 8 = rbp - 0xd0#64 by bv_omega] at h2
  rw [show (rbp - 0xd0#64) + BitVec.ofNat 64 8 = rbp - 0xc8#64 by bv_omega] at h3
  have hjoin :
      (X86.ptsToUninit (rbp - 0xe0#64) 8 ∗ X86.ptsToUninit (rbp - 0xd8#64) 8 ∗
       X86.ptsToUninit (rbp - 0xd0#64) 8 ∗ X86.ptsToUninit (rbp - 0xc8#64) 128) ⊢
        X86.ptsToUninit (rbp - 0xe0#64) 152 := by
    rw [show (152 : Nat) = 8 + 144 from rfl, h1, show (144 : Nat) = 8 + 136 from rfl, h2,
      show (136 : Nat) = 8 + 128 from rfl, h3]
    exact X86.Entails.rfl
  refine X86.Entails.trans (X86.sepConj_mono hb0 (X86.sepConj_mono hb1 (X86.sepConj_mono_left _ hb2))) ?_
  refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.bupd_frame_r _ _))) ?_
  refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.bupd_sepConj _ _)) ?_
  refine X86.Entails.trans (X86.bupd_sepConj _ _) ?_
  exact X86.bupd_mono hjoin

theorem ls_poll_byte6_split (a : BitVec 64) (fd b : BitVec 8) :
    X86.ptsTo a .full [fd, 0#8, 0#8, 0#8, 0#8, 0#8, b, 0#8] =
      (X86.ptsTo a .full [fd, 0#8, 0#8, 0#8, 0#8, 0#8] ∗
       X86.ptsTo (a + 6#64) .full [b] ∗
       X86.ptsTo (a + 7#64) .full [0#8]) := by
  have h1 := X86.ptsTo_append (addr := a) (q := .full)
    (bs1 := [fd, 0#8, 0#8, 0#8, 0#8, 0#8]) (bs2 := [b, 0#8]) le8_pow64_ls
  have h2 := X86.ptsTo_append (addr := a + 6#64) (q := .full)
    (bs1 := [b]) (bs2 := [0#8]) (Nat.le_trans (by decide : 2 ≤ 8) le8_pow64_ls)
  dsimp only [List.length] at h1 h2
  rw [show a + 6#64 + BitVec.ofNat 64 1 = a + 7#64 by bv_omega] at h2
  exact h1.trans (congrArg (X86.ptsTo a .full [fd, 0#8, 0#8, 0#8, 0#8, 0#8] ∗ ·) h2)


theorem ls_align16_sub {rbp : BitVec 64} (h : rbp.toNat % 16 = 0)
    (k : Nat) (hk : k % 16 = 0) :
    (rbp - BitVec.ofNat 64 k).toNat % 16 = 0 := by
  have hlt := rbp.isLt
  have hk2 : (BitVec.ofNat 64 k).toNat % 16 = 0 := by
    rw [BitVec.toNat_ofNat]
    have h16 : (16 : Nat) ∣ 2 ^ 64 := ⟨2 ^ 60, by decide⟩
    rw [Nat.mod_mod_of_dvd _ h16]; exact hk
  rw [BitVec.toNat_sub]
  omega


end VerifiedLibraries.RustStdX86
