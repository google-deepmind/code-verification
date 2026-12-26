/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.ABI.Contract
public import ProofLib.X86.Object.ObjUnit
public import VerifiedLibraries.RustStdX86.Proofs.StepHelpers
public import VerifiedLibraries.RustStdX86.Proofs.StepExtras

import ProofLib.X86.SymExec.StepShapes

/-!
# Shared Wave 5 x86-64 Symbolic-Execution Step Rules (`VerifiedLibraries.RustStdX86.Proofs.StepExtrasW5`)

Additional reusable placement-generic step rules shared across `OnceCall`, `StdoutPrintChain`,
and `LangStartDeps`:
- `step_call_bind_frame_w5`: ergonomic call/slice sequencing over a framed `SepProp`
- `step_call_mem64_w5`: indirect `call QWORD PTR [mem]` against any `FnSpecAt`
- `step_jmp_mem64_w5`: tail `jmp QWORD PTR [mem]`
- `step_movsxd_reg64_mem32_sib4_w5`: 32-bit sign-extending jump-table load
- `step_mov_reg32_mem32_w5`, `step_mov_mem32_imm_uninit_w5`, `step_mov_mem32_reg32_ptsTo_w5`,
  `step_mov_mem8_reg8_uninit_w5`, `step_mov_mem64_imm_ptsTo_w5`
- `step_or_reg32_imm_w5`, `step_test_reg8_imm_w5`, `step_lea_reg32_baseDisp_w5`, `step_push_imm_w5`
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStdX86.Helpers

open AtomSep (Dfrac)
open X86 X86.ObjLink ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open scoped X86.SepNotation

private theorem elim_agreeExcept_zero_w5 {pc' nextPc : BitVec 64} {rb : X86Regs} {M : X86.SepProp} :
    (⌜pc' = nextPc⌝ ∗ (∃ₛ rb' : X86Regs, ⌜X86Regs.agreeExcept 0#16 RFlagsMask.none rb rb'⌝ ∗
      X86.regsOwn rb') ∗ M) ⊢
    (⌜pc' = nextPc⌝ ∗ X86.regsOwn rb ∗ M) := by
  refine X86.sepConj_mono_right _ (X86.sepConj_mono_left _ ?_)
  refine X86.sepExists_elim fun rb' => X86.pure_sepConj_elim_left fun hEq => ?_
  rw [X86Regs.agreeExcept_zero_iff.mp hEq]
  exact X86.Entails.refl _

private theorem mem_read32_of_leBytes32_w5 {m : X86.Memory} {addr : BitVec 64} {v : BitVec 32}
    (h : ∀ (i : Nat) (hi : i < (AsmCore.leBytes32 v).length),
      m.read8 (addr + BitVec.ofNat 64 i) = (AsmCore.leBytes32 v)[i]'hi) :
    m.read32 addr = v := by
  have hlen : (AsmCore.leBytes32 v).length = 4 := rfl
  have h0 := h 0 (by omega); have h1 := h 1 (by omega)
  have h2 := h 2 (by omega); have h3 := h 3 (by omega)
  simp only [AsmCore.leBytes32, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2 h3
  simp only [AsmCore.Mem.read32, h0, h1, h2, h3]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases h8 : i < 8
  · simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', h8, ↓reduceIte, Nat.zero_add,
      decide_true, Bool.true_and]
  · by_cases h16 : i < 16
    · simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', h8, ↓reduceIte,
        show i - 8 < 8 by omega, decide_true, Bool.true_and, show 8 + (i - 8) = i by omega]
    · by_cases h24 : i < 24
      · simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', h8, ↓reduceIte,
          show ¬(i - 8 < 8) by omega, show i - 8 - 8 < 8 by omega, decide_true, Bool.true_and,
          show 16 + (i - 8 - 8) = i by omega]
      · simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', h8, ↓reduceIte,
          show ¬(i - 8 < 8) by omega, show ¬(i - 8 - 8 < 8) by omega, show i - 8 - 8 - 8 < 8 by omega,
          decide_true, Bool.true_and, show 24 + (i - 8 - 8 - 8) = i by omega]

private theorem mem_read64_of_leBytes64_w5 {m : X86.Memory} {addr v : BitVec 64}
    (h : ∀ (i : Nat) (hi : i < (AsmCore.leBytes64 v).length),
      m.read8 (addr + BitVec.ofNat 64 i) = (AsmCore.leBytes64 v)[i]'hi) :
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

public section

/-- SIB addressing mode `[base + idx * sc + disp]`. -/
@[expose] def sibAddrW5 (base idx : Reg64) (sc : Scale) (disp : BitVec 64) : MemAddr :=
  { base := some base, index := some (idx, sc), disp := disp }

/-- Sequence a call/slice step whose postcondition existentially quantifies the returned `X86Regs`
    over a framed `PFrame`. -/
theorem step_call_bind_frame_w5 {cfg : RunCfg} {pc nextPc : BitVec 64}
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

/-- Indirect call `call QWORD PTR [mem]` through a 64-bit function-pointer slot against `FnSpecAt`. -/
theorem step_call_mem64_w5 {runCfg : RunCfg} {pc : BitVec 64} {m : MemAddr}
    {bs : List (BitVec 8)} {ctx : X86.SepProp} {fnSpec : FnSpec} {rb : X86Regs} {cap : Nat}
    {slotAddr targetAddr : BitVec 64} {qSlot : Dfrac}
    (hext : runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.callInd (.mem m), bs.length))
    (heval : ∀ s : X86.State, X86Regs.ofState s = rb → s.rip = pc →
      X86.evalAddr s m bs.length = slotAddr)
    (hNoRsp : X86Loc.gpr .rsp ∉ fnSpec.cc.argLocs)
    (hAlign : X86.rspAligned16 (rb.readReg64 .rsp))
    (hRspGe : 8 ≤ (rb.readReg64 .rsp).toNat)
    (hDf : rb.rflags.df = false)
    (hCap : fnSpec.stackNeed + 8 ≤ cap)
    (hCallee : FnSpecAt runCfg targetAddr ctx fnSpec) :
    let nextRip := pc + BitVec.ofNat 64 bs.length
    let rbEntry := rb.writeReg64 .rsp (rb.readReg64 .rsp - 8#64)
    X86.Reaches runCfg pc
      (X86.codeAt pc bs ∗ ctx ∗ tlsRes fnSpec.tls ∗ x86V4Arch.ditInv fnSpec.lm ∗
        X86.regsOwn rb ∗ X86.ptsToU64 slotAddr qSlot targetAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗
        fnSpec.spec.pre (readCallConvArgs fnSpec.cc rb))
      (fun pc' =>
        ⌜pc' = nextRip⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜rb'.readReg64 .rsp = rb.readReg64 .rsp ∧ SysvPreserved fnSpec.cc rbEntry rb'⌝ ∗
          X86.regsOwn rb' ∗ X86.ptsToU64 slotAddr qSlot targetAddr ∗
          X86.stackBytes (rb.readReg64 .rsp) cap ∗
          fnSpec.spec.post (readCallConvArgs fnSpec.cc rb) (readCallConvRets fnSpec.cc rb')) := by
  intro nextRip rbEntry
  have h8 : 8 ≤ cap := by omega
  refine X86.Reaches.mono_pre
    (P' := ⌜cap ≤ 2 ^ 64⌝ ∗ (X86.codeAt pc bs ∗ ctx ∗ tlsRes fnSpec.tls ∗
      x86V4Arch.ditInv fnSpec.lm ∗ X86.regsOwn rb ∗ X86.ptsToU64 slotAddr qSlot targetAddr ∗
      X86.stackBytes (rb.readReg64 .rsp) cap ∗
      fnSpec.spec.pre (readCallConvArgs fnSpec.cc rb)))
    (by
      have hlen := X86.extract_pers (X86.stackBytes_length_le (rb.readReg64 .rsp) cap)
      refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
          (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ hlen))))))) ?_
      sep_perm) ?_
  refine X86.Reaches.pure_left fun h264 => ?_
  have hSplit := X86.retSlot_push_split (rsp := rb.readReg64 .rsp) h8
  have hLen8 : (AsmCore.leBytes64 nextRip).length = 8 := rfl
  have hStep : X86.Reaches runCfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗
        X86.ptsTo slotAddr qSlot (AsmCore.leBytes64 targetAddr) ∗
        X86.ptsToUninit (rb.readReg64 .rsp - 8#64) (AsmCore.leBytes64 nextRip).length)
      (fun pc1 => ⌜pc1 = targetAddr⌝ ∗
        (∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept 0#16 RFlagsMask.none rbEntry rbFinal⌝ ∗
          X86.regsOwn rbFinal) ∗
        X86.ptsTo slotAddr qSlot (AsmCore.leBytes64 targetAddr) ∗
        X86.ptsTo (rb.readReg64 .rsp - 8#64) .full (AsmCore.leBytes64 nextRip)) := by
    refine X86.Reaches.step_mem_read_write_uninit
      (nextPc := targetAddr) (readAddr := slotAddr) (q := qSlot)
      (readBs := AsmCore.leBytes64 targetAddr)
      (writeAddr := rb.readReg64 .rsp - 8#64)
      (bsNew := AsmCore.leBytes64 nextRip)
      (rb' := rbEntry) (ug := 0#16) (uf := RFlagsMask.none)
      hext hpos hle15 hdec fun s hrun hrip hrb hRd hBytes hWr => ?_
    have hev := heval s hrb hrip
    subst hrb; subst hrip
    have hRd8 : s.mem.canRead slotAddr 8 = true := hRd
    have hWr8 : s.mem.canWrite (s.readReg64 .rsp - 8#64) 8 = true := hWr
    have hTarget : s.mem.read64 slotAddr = targetAddr := mem_read64_of_leBytes64_w5 hBytes
    have hres : X86.execInstPure (.callInd (.mem m)) bs.length s =
        EvalResult.pure (((s.writeReg64 .rsp (s.readReg64 .rsp - 8#64)).setMem
          (s.mem.writeBytes (s.readReg64 .rsp - 8#64) (AsmCore.leBytes64 nextRip))).setRip targetAddr) := by
      dsimp only [execInstPure, execInstWithSvc, readRmOperand, readOpSize, writeOpSize, OpSize.bytes]
      rw [hev, hRd8, hTarget]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hWr8' : s.mem.canWrite (s.readReg64 .rsp - 8#64) 8 = true := hWr8
      rw [hWr8', X86.mem_write64_eq_writeBytes]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rfl
    dsimp only; rw [hres]
    have hlen8' : (AsmCore.leBytes64 nextRip).length ≤ 2 ^ 64 := by
      rw [AtomSep.Pure.leBytes64_length]; decide
    exact ⟨hrun, rfl, rfl, fun a => X86.mem_writeBytes_perm _ _ _ a,
      fun a => X86.mem_writeBytes_anon _ _ _ a,
      X86.mem_writeBytes_in _ _ _ hlen8',
      fun a hout => X86.mem_writeBytes_cells_out _ _ _ hlen8' hout,
      rfl, rfl, rfl, rfl, rfl⟩
  refine X86.Reaches.mono_pre
    (P' := (X86.codeAt pc bs ∗ X86.regsOwn rb ∗
        X86.ptsTo slotAddr qSlot (AsmCore.leBytes64 targetAddr) ∗
        X86.ptsToUninit (rb.readReg64 .rsp - 8#64) (AsmCore.leBytes64 nextRip).length) ∗
      (ctx ∗ tlsRes fnSpec.tls ∗ x86V4Arch.ditInv fnSpec.lm ∗
        X86.stackBytes (rb.readReg64 .rsp - 8#64) (cap - 8) ∗
        fnSpec.spec.pre (readCallConvArgs fnSpec.cc rb)))
    (by
      rw [hLen8]
      refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
          (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ hSplit))))))) ?_
      unfold X86.ptsToU64; sep_perm) ?_
  refine X86.Reaches.trans (X86.Reaches.frame _ hStep) fun pc1 => ?_
  refine X86.Reaches.mono_pre
    (P' := ⌜pc1 = targetAddr⌝ ∗
      ((ctx ∗ tlsRes fnSpec.tls ∗ x86V4Arch.ditInv fnSpec.lm ∗
        X86.regsOwn rbEntry ∗ X86.retSlot (rbEntry.readReg64 .rsp) nextRip ∗
        X86.stackBytes (rbEntry.readReg64 .rsp) (cap - 8) ∗
        fnSpec.spec.pre (readCallConvArgs fnSpec.cc rbEntry)) ∗
        X86.ptsToU64 slotAddr qSlot targetAddr))
    (by
      have hRspEntry : rbEntry.readReg64 .rsp = rb.readReg64 .rsp - 8#64 := rfl
      have hArgsEq : readCallConvArgs fnSpec.cc rbEntry = readCallConvArgs fnSpec.cc rb :=
        readCallConvArgs_writeRsp rb (rb.readReg64 .rsp - 8#64) hNoRsp
      rw [hRspEntry, hArgsEq]
      refine X86.Entails.trans (X86.sepConj_mono_left _ elim_agreeExcept_zero_w5) ?_
      unfold X86.retSlot X86.ptsToU64; sep_perm) ?_
  refine X86.Reaches.pure_left fun hpc1 => ?_
  rw [hpc1]
  have hAlignEntry : X86.rspAlignedEntry (rbEntry.readReg64 .rsp) :=
    X86.rspAligned16_sub8_entry hAlign hRspGe
  have hCall := X86.Reaches.frame (X86.ptsToU64 slotAddr qSlot targetAddr)
    (hCallee rbEntry nextRip (cap - 8) hAlignEntry hDf (by omega))
  refine X86.Reaches.bupd_post (X86.Reaches.mono_post (fun pc' => ?_) hCall)
  have hRspEntry : rbEntry.readReg64 .rsp = rb.readReg64 .rsp - 8#64 := rfl
  have hArgsEq : readCallConvArgs fnSpec.cc rbEntry = readCallConvArgs fnSpec.cc rb :=
    readCallConvArgs_writeRsp rb (rb.readReg64 .rsp - 8#64) hNoRsp
  rw [hRspEntry, hArgsEq]
  refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) ?_
  refine X86.Entails.trans (X86.sepConj_mono_right _ ?_) (X86.bupd_frame_l _ _)
  rw [X86.sepExists_sepConj_left]
  refine X86.sepExists_elim fun rb' => ?_
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (⌜SysvPreserved fnSpec.cc rbEntry rb'⌝ ∗
      ((X86.stackBytes (rb.readReg64 .rsp - 8#64) (cap - 8) ∗
        X86.retSlot (rb.readReg64 .rsp - 8#64) nextRip) ∗
       (X86.regsOwn rb' ∗ X86.ptsToU64 slotAddr qSlot targetAddr ∗
        fnSpec.spec.post (readCallConvArgs fnSpec.cc rb) (readCallConvRets fnSpec.cc rb'))))) ?_
  refine X86.pure_sepConj_elim_left fun hPres => ?_
  have hRspBack : rb'.readReg64 .rsp = rb.readReg64 .rsp := by
    have hr := hPres.rsp_eq
    rw [hRspEntry, BitVec.sub_add_cancel] at hr; exact hr
  have hRejoin := X86.retSlot_pop_join (rsp := rb.readReg64 .rsp) (retAddr := nextRip) h8 h264
  refine X86.Entails.trans (X86.sepConj_mono_left _ hRejoin) ?_
  refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb')
  exact X86.pure_sepConj_intro_left ⟨hRspBack, hPres⟩ (by sep_perm)

/-- Indirect jump `jmp QWORD PTR [mem]` through a 64-bit function-pointer slot. -/
theorem step_jmp_mem64_w5 {cfg : RunCfg} {pc : BitVec 64} {m : MemAddr}
    {bs : List (BitVec 8)} {rb : X86Regs} {slotAddr targetAddr : BitVec 64} {qSlot : Dfrac}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.jmpInd (.mem m), bs.length))
    (heval : ∀ s : X86.State, X86Regs.ofState s = rb → s.rip = pc →
      X86.evalAddr s m bs.length = slotAddr) :
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU64 slotAddr qSlot targetAddr)
      (fun pc' => ⌜pc' = targetAddr⌝ ∗ X86.regsOwn rb ∗ X86.ptsToU64 slotAddr qSlot targetAddr) := by
  refine X86.Reaches.mono_post (fun _ => elim_agreeExcept_zero_w5)
    (X86.Reaches.step_mem_read (nextPc := targetAddr) (addr := slotAddr) (rb' := rb)
      (q := qSlot) (memBs := AsmCore.leBytes64 targetAddr) (ug := 0#16) (uf := RFlagsMask.none)
      hext hpos hle15 hdec fun s hrun hrip hrb hRd hRdBs => ?_)
  have hev := heval s hrb hrip
  subst hrb; subst hrip
  have hRd8 : s.mem.canRead slotAddr 8 = true := hRd
  have hVal : s.mem.read64 slotAddr = targetAddr := mem_read64_of_leBytes64_w5 hRdBs
  have hres : X86.execInstPure (.jmpInd (.mem m)) bs.length s =
      EvalResult.pure (s.setRip targetAddr) := by
    dsimp only [execInstPure, execInstWithSvc, readRmOperand, readOpSize, OpSize.bytes]
    rw [hev, hRd8, hVal]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  dsimp only; rw [hres]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `movsxd dst, DWORD PTR [base + idx*4]` (32-bit jump-table load with sign extension). -/
theorem step_movsxd_reg64_mem32_sib4_w5 {cfg : RunCfg} {pc : BitVec 64}
    {bs : List (BitVec 8)} {dst base idx : Reg64} {rb : X86Regs} {dq : Dfrac} {v : BitVec 32}
    (hNoExt : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.movsxd .Q64 dst (.mem (sibAddrW5 base idx .s4 0#64)), bs.length)) :
    let addr := rb.readReg64 base + (rb.readReg64 idx <<< 2)
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU32 addr dq v)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeReg64 dst (v.signExtend 64)) ∗ X86.ptsToU32 addr dq v) := by
  intro addr
  refine X86.Reaches.mono_post (fun _ => elim_agreeExcept_zero_w5)
    (X86.Reaches.step_mem_read (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb.writeReg64 dst (v.signExtend 64))
      (q := dq) (memBs := AsmCore.leBytes32 v) (ug := 0#16) (uf := RFlagsMask.none)
      hNoExt hpos hle15 hdec fun s hrun hrip hrb hRd hRdBs => ?_)
  subst hrb; subst hrip
  have hVal : s.mem.read32 addr = v := mem_read32_of_leBytes32_w5 hRdBs
  have hsext : sext64 .D32 (v.zeroExtend 64) = v.signExtend 64 := by
    simp only [sext64]
    have htr : (v.zeroExtend 64).truncate 32 = v := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      change (BitVec.setWidth 32 (BitVec.setWidth 64 v)).getLsbD i = _; simp [hi]
    rw [htr]
  have hres : X86.execInstPure (.movsxd .Q64 dst (.mem (sibAddrW5 base idx .s4 0#64))) bs.length s =
      EvalResult.pure ((s.writeReg64 dst (v.signExtend 64)).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readRmOperand, evalAddr, evalEffectiveOffset,
      sibAddrW5, readOpSize, CpuState.writeRegSize, OpSize.bytes, Scale.shift]
    simp only [show (OpSize.Q64 == OpSize.W16) = false from rfl, Bool.false_eq_true, ↓reduceIte,
      BitVec.add_zero]
    have hRd4' : s.mem.canRead (s.readReg64 base + (s.readReg64 idx <<< 2)) 4 = true := hRd
    have hVal' : s.mem.read32 (s.readReg64 base + (s.readReg64 idx <<< 2)) = v := hVal
    rw [hRd4', hVal']; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hsext]
  dsimp only; rw [hres]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem bv64_and_allOnes (x : BitVec 64) : x &&& 0xffffffffffffffff#64 = x := by
  change x &&& BitVec.allOnes 64 = x; exact BitVec.and_allOnes

private theorem bv64_trunc32_and_mask32 (x : BitVec 64) :
    (x &&& 0xffffffff#64).truncate 32 = x.truncate 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hm : (0xffffffff#64 : BitVec 64) = BitVec.setWidth 64 (BitVec.allOnes 32) := rfl
  change (BitVec.setWidth 32 (x &&& 0xffffffff#64)).getLsbD i = (BitVec.setWidth 32 x).getLsbD i
  rw [hm]; simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_allOnes,
    hi, show i < 64 by omega, decide_true, Bool.true_and, Bool.and_true]

private theorem bv64_trunc8_and_mask8 (x : BitVec 64) :
    (x &&& 0xff#64).truncate 8 = x.truncate 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hm : (0xff#64 : BitVec 64) = BitVec.setWidth 64 (BitVec.allOnes 8) := rfl
  change (BitVec.setWidth 8 (x &&& 0xff#64)).getLsbD i = (BitVec.setWidth 8 x).getLsbD i
  rw [hm]; simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_allOnes,
    hi, show i < 64 by omega, decide_true, Bool.true_and, Bool.and_true]

private theorem bv64_zext_trunc32 (x : BitVec 64) :
    (x.truncate 32).zeroExtend 64 = x &&& 0xffffffff#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hm : (0xffffffff#64 : BitVec 64) = BitVec.setWidth 64 (BitVec.allOnes 32) := rfl
  change (BitVec.setWidth 64 (BitVec.setWidth 32 x)).getLsbD i = (x &&& 0xffffffff#64).getLsbD i
  rw [hm]; simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_allOnes,
    hi, decide_true, Bool.true_and]
  by_cases h32 : i < 32 <;> simp [h32]

private theorem bv64_zext_trunc8 (x : BitVec 64) :
    (x.truncate 8).zeroExtend 64 = x &&& 0xff#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hm : (0xff#64 : BitVec 64) = BitVec.setWidth 64 (BitVec.allOnes 8) := rfl
  change (BitVec.setWidth 64 (BitVec.setWidth 8 x)).getLsbD i = (x &&& 0xff#64).getLsbD i
  rw [hm]; simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_allOnes,
    hi, decide_true, Bool.true_and]
  by_cases h8 : i < 8 <;> simp [h8]

private theorem bv64_and_mask8_idem (x : BitVec 64) :
    (x &&& 0xff#64) &&& 0xff#64 = x &&& 0xff#64 := by
  rw [BitVec.and_assoc, BitVec.and_self]

private theorem bv32_trunc32_zext64 (v : BitVec 32) : (v.zeroExtend 64).truncate 32 = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi]

private theorem bv8_trunc8_zext64 (v : BitVec 8) : (v.zeroExtend 64).truncate 8 = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi]

private theorem readReg8_low_eq (s : X86.State) (r : Reg64) :
    s.readReg8 (Reg8.lowOfReg64 r) = (s.readReg64 r).truncate 8 := by
  cases r <;> rfl

private theorem mem_write8_eq_writeBytes_w5 (m : X86.Memory) (addr : BitVec 64) (b : BitVec 8) :
    m.write8 addr b = m.writeBytes addr [b] := by
  simp [AsmCore.Mem.writeBytes]

/-- `mov dst32, DWORD PTR [base + disp]` (zero-extending 32-bit load into 64-bit register). -/
theorem step_mov_reg32_mem32_w5 {cfg : RunCfg} {pc disp : BitVec 64}
    {bs : List (BitVec 8)} {dst base : Reg64} {rb : X86Regs} {dq : Dfrac} {v : BitVec 32}
    (hNoExt : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .D32 (.reg dst) (.mem (baseDispAddr base disp)), bs.length)) :
    let addr := rb.readReg64 base + disp
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU32 addr dq v)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeReg64 dst (v.zeroExtend 64)) ∗ X86.ptsToU32 addr dq v) := by
  intro addr
  refine X86.Reaches.mono_post (fun _ => elim_agreeExcept_zero_w5)
    (X86.Reaches.step_mem_read (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb.writeReg64 dst (v.zeroExtend 64))
      (q := dq) (memBs := AsmCore.leBytes32 v) (ug := 0#16) (uf := RFlagsMask.none)
      hNoExt hpos hle15 hdec fun s hrun hrip hrb hRd hRdBs => ?_)
  subst hrb; subst hrip
  have hVal : s.mem.read32 addr = v := mem_read32_of_leBytes32_w5 hRdBs
  have hres : X86.execInstPure (.mov .D32 (.reg dst) (.mem (baseDispAddr base disp))) bs.length s =
      EvalResult.pure ((s.writeReg64 dst (v.zeroExtend 64)).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readOperand, readRmOperand, writeRmOperand, evalAddr,
      evalEffectiveOffset, baseDispAddr, readOpSize, CpuState.writeRegSize, CpuState.writeReg32, OpSize.bytes]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
    have hRd4' : s.mem.canRead (s.readReg64 base + disp) 4 = true := hRd
    have hVal' : s.mem.read32 (s.readReg64 base + disp) = v := hVal
    rw [hRd4', hVal']; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, bv32_trunc32_zext64]; rfl
  dsimp only; rw [hres]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `mov DWORD PTR [base + disp], imm32` into uninitialized 4-byte memory. -/
theorem step_mov_mem32_imm_uninit_w5 {cfg : RunCfg} {pc disp imm : BitVec 64}
    {bs : List (BitVec 8)} {base : Reg64} {rb : X86Regs}
    (hNoExt : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .D32 (.mem (baseDispAddr base disp)) (.imm imm), bs.length)) :
    let addr := rb.readReg64 base + disp
    let v32 := imm.truncate 32
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToUninit addr 4)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn rb ∗ X86.ptsToU32 addr .full v32) := by
  intro addr v32
  have hLen4 : (AsmCore.leBytes32 v32).length = 4 := rfl
  refine X86.Reaches.mono_pre (by rw [hLen4]; exact X86.Entails.rfl)
    (X86.Reaches.mono_post (fun _ => elim_agreeExcept_zero_w5)
      (X86.Reaches.step_mem_write_uninit (nextPc := pc + BitVec.ofNat 64 bs.length)
        (addr := addr) (rb' := rb) (bsNew := AsmCore.leBytes32 v32)
        (ug := 0#16) (uf := RFlagsMask.none)
        hNoExt hpos hle15 hdec fun s hrun hrip hrb hWr => ?_))
  subst hrb; subst hrip
  have hWr4 : s.mem.canWrite (s.readReg64 base + disp) 4 = true := hWr
  have hres : X86.execInstPure (.mov .D32 (.mem (baseDispAddr base disp)) (.imm imm)) bs.length s =
      EvalResult.pure ((s.setMem (s.mem.writeBytes (s.readReg64 base + disp) (AsmCore.leBytes32 v32))).setRip
        (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readOperand, writeRmOperand, evalAddr,
      evalEffectiveOffset, baseDispAddr, writeOpSize, OpSize.bytes, opSizeMask]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
    rw [hWr4, bv64_trunc32_and_mask32, X86.mem_write32_eq_writeBytes]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rfl
  dsimp only; rw [hres]
  have hlen4' : (AsmCore.leBytes32 v32).length ≤ 2 ^ 64 := by rw [hLen4]; decide
  exact ⟨hrun, rfl, rfl, fun a => X86.mem_writeBytes_perm _ _ _ a,
    fun a => X86.mem_writeBytes_anon _ _ _ a,
    X86.mem_writeBytes_in _ _ _ hlen4',
    fun a hout => X86.mem_writeBytes_cells_out _ _ _ hlen4' hout,
    rfl, rfl, rfl, rfl, rfl⟩

/-- `mov BYTE PTR [base + disp], src8` into uninitialized 1-byte memory. -/
theorem step_mov_mem8_reg8_uninit_w5 {cfg : RunCfg} {pc disp : BitVec 64}
    {bs : List (BitVec 8)} {base src : Reg64} {rb : X86Regs}
    (hNoExt : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .B8 (.mem (baseDispAddr base disp)) (.reg src), bs.length)) :
    let addr := rb.readReg64 base + disp
    let b := (rb.readReg64 src).truncate 8
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToUninit addr 1)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn rb ∗ X86.ptsTo addr .full [b]) := by
  intro addr b
  have hLen1 : ([b] : List (BitVec 8)).length = 1 := rfl
  refine X86.Reaches.mono_pre (by rw [hLen1]; exact X86.Entails.rfl)
    (X86.Reaches.mono_post (fun _ => elim_agreeExcept_zero_w5)
      (X86.Reaches.step_mem_write_uninit (nextPc := pc + BitVec.ofNat 64 bs.length)
        (addr := addr) (rb' := rb) (bsNew := [b])
        (ug := 0#16) (uf := RFlagsMask.none)
        hNoExt hpos hle15 hdec fun s hrun hrip hrb hWr => ?_))
  subst hrb; subst hrip
  have hWr1 : s.mem.canWrite (s.readReg64 base + disp) 1 = true := hWr
  have hres : X86.execInstPure (.mov .B8 (.mem (baseDispAddr base disp)) (.reg src)) bs.length s =
      EvalResult.pure ((s.setMem (s.mem.writeBytes (s.readReg64 base + disp) [b])).setRip
        (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readOperand, readRmOperand, writeRmOperand, evalAddr,
      evalEffectiveOffset, baseDispAddr, CpuState.readRegSize, writeOpSize, OpSize.bytes]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero, readReg8_low_eq, bv8_trunc8_zext64]
    rw [hWr1, mem_write8_eq_writeBytes_w5]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rfl
  dsimp only; rw [hres]
  have hlen1' : ([b] : List (BitVec 8)).length ≤ 2 ^ 64 := by rw [hLen1]; decide
  exact ⟨hrun, rfl, rfl, fun a => X86.mem_writeBytes_perm _ _ _ a,
    fun a => X86.mem_writeBytes_anon _ _ _ a,
    X86.mem_writeBytes_in _ _ _ hlen1',
    fun a hout => X86.mem_writeBytes_cells_out _ _ _ hlen1' hout,
    rfl, rfl, rfl, rfl, rfl⟩

/-- `mov DWORD PTR [base + disp], src32` overwriting initialized 4-byte memory. -/
theorem step_mov_mem32_reg32_ptsTo_w5 {cfg : RunCfg} {pc disp : BitVec 64}
    {bs : List (BitVec 8)} {base src : Reg64} {rb : X86Regs} {oldV : BitVec 32}
    (hNoExt : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .D32 (.mem (baseDispAddr base disp)) (.reg src), bs.length)) :
    let addr := rb.readReg64 base + disp
    let newV := (rb.readReg64 src).truncate 32
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU32 addr .full oldV)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn rb ∗ X86.ptsToU32 addr .full newV) := by
  intro addr newV
  refine X86.Reaches.mono_post (fun _ => elim_agreeExcept_zero_w5)
    (X86.Reaches.step_mem_write_ptsTo (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb) (bsOld := AsmCore.leBytes32 oldV) (bsNew := AsmCore.leBytes32 newV)
      (ug := 0#16) (uf := RFlagsMask.none)
      hNoExt hpos hle15 hdec rfl fun s hrun hrip hrb hWr _ _ => ?_)
  subst hrb; subst hrip
  have hWr4 : s.mem.canWrite (s.readReg64 base + disp) 4 = true := hWr
  have hres : X86.execInstPure (.mov .D32 (.mem (baseDispAddr base disp)) (.reg src)) bs.length s =
      EvalResult.pure ((s.setMem (s.mem.writeBytes (s.readReg64 base + disp) (AsmCore.leBytes32 newV))).setRip
        (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readOperand, readRmOperand, writeRmOperand, evalAddr,
      evalEffectiveOffset, baseDispAddr, CpuState.readRegSize, CpuState.readReg32, writeOpSize, OpSize.bytes]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero, bv32_trunc32_zext64]
    rw [hWr4, X86.mem_write32_eq_writeBytes]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rfl
  dsimp only; rw [hres]
  have hlen4' : (AsmCore.leBytes32 newV).length ≤ 2 ^ 64 := by simp [AsmCore.leBytes32]
  exact ⟨hrun, rfl, rfl, fun a => X86.mem_writeBytes_perm _ _ _ a,
    fun a => X86.mem_writeBytes_anon _ _ _ a,
    X86.mem_writeBytes_in _ _ _ hlen4',
    fun a hout => X86.mem_writeBytes_cells_out _ _ _ hlen4' hout,
    rfl, rfl, rfl, rfl, rfl⟩

/-- `mov QWORD PTR [base + disp], imm32` overwriting initialized 8-byte memory. -/
theorem step_mov_mem64_imm_ptsTo_w5 {cfg : RunCfg} {pc disp imm : BitVec 64}
    {bs : List (BitVec 8)} {base : Reg64} {rb : X86Regs} {oldV : BitVec 64}
    (hNoExt : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .Q64 (.mem (baseDispAddr base disp)) (.imm imm), bs.length)) :
    let addr := rb.readReg64 base + disp
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU64 addr .full oldV)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn rb ∗ X86.ptsToU64 addr .full imm) := by
  intro addr
  refine X86.Reaches.mono_post (fun _ => elim_agreeExcept_zero_w5)
    (X86.Reaches.step_mem_write_ptsTo (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb) (bsOld := AsmCore.leBytes64 oldV) (bsNew := AsmCore.leBytes64 imm)
      (ug := 0#16) (uf := RFlagsMask.none)
      hNoExt hpos hle15 hdec rfl fun s hrun hrip hrb hWr _ _ => ?_)
  subst hrb; subst hrip
  have hWr8 : s.mem.canWrite (s.readReg64 base + disp) 8 = true := hWr
  have hres : X86.execInstPure (.mov .Q64 (.mem (baseDispAddr base disp)) (.imm imm)) bs.length s =
      EvalResult.pure ((s.setMem (s.mem.writeBytes (s.readReg64 base + disp) (AsmCore.leBytes64 imm))).setRip
        (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readOperand, writeRmOperand, evalAddr,
      evalEffectiveOffset, baseDispAddr, writeOpSize, OpSize.bytes, opSizeMask]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
    rw [hWr8, bv64_and_allOnes, X86.mem_write64_eq_writeBytes]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  dsimp only; rw [hres]
  have hlen8' : (AsmCore.leBytes64 imm).length ≤ 2 ^ 64 := by
    rw [AtomSep.Pure.leBytes64_length]; decide
  exact ⟨hrun, rfl, rfl, fun a => X86.mem_writeBytes_perm _ _ _ a,
    fun a => X86.mem_writeBytes_anon _ _ _ a,
    X86.mem_writeBytes_in _ _ _ hlen8',
    fun a hout => X86.mem_writeBytes_cells_out _ _ _ hlen8' hout,
    rfl, rfl, rfl, rfl, rfl⟩

/-- `or dst32, imm` (32-bit immediate OR, zero-extending into 64-bit register). -/
theorem step_or_reg32_imm_w5 {cfg : RunCfg} {pc imm : BitVec 64}
    {bs : List (BitVec 8)} {dst : Reg64} {rb : X86Regs}
    (hNoExt : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .or .D32 (.reg dst) (.imm imm), bs.length)) :
    let res := ((rb.readReg64 dst &&& 0xffffffff#64) ||| (imm &&& 0xffffffff#64)) &&& 0xffffffff#64
    let pair := computeLogicFlags .D32 res rb.rflags.df
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜X86Regs.agreeExcept 0#16 pair.2 ((rb.writeReg64 dst res).setRFlags pair.1) rb'⌝ ∗
          X86.regsOwn rb') := by
  intro res pair
  refine X86.Reaches.step_pure (nextPc := pc + BitVec.ofNat 64 bs.length)
    (rb' := (rb.writeReg64 dst res).setRFlags pair.1) (ug := 0#16) (uf := pair.2)
    hNoExt hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  have hres : X86.execInstPure (.alu .or .D32 (.reg dst) (.imm imm)) bs.length s =
      { state := ((s.writeReg64 dst res).setRFlags pair.1).setRip (s.rip + BitVec.ofNat 64 bs.length)
        undefFlags := pair.2 } := by
    dsimp only [execInstPure, execInstWithSvc, evalAlu, readOperand, readRmOperand, writeRmOperand,
      CpuState.readRegSize, CpuState.readReg32, CpuState.writeRegSize, CpuState.writeReg32, opSizeMask, res, pair]
    simp only [bv64_zext_trunc32, bv64_trunc32_and_mask32]
    rfl
  dsimp only; rw [hres]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `test reg8, imm` (8-bit immediate TEST, updating flags). -/
theorem step_test_reg8_imm_w5 {cfg : RunCfg} {pc imm : BitVec 64}
    {bs : List (BitVec 8)} {src : Reg64} {rb : X86Regs}
    (hNoExt : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.test .B8 (.reg src) (.imm imm), bs.length)) :
    let res := (rb.readReg64 src &&& 0xff#64) &&& (imm &&& 0xff#64)
    let pair := computeLogicFlags .B8 res rb.rflags.df
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜X86Regs.agreeExcept 0#16 pair.2 (rb.setRFlags pair.1) rb'⌝ ∗
          X86.regsOwn rb') := by
  intro res pair
  refine X86.Reaches.step_pure (nextPc := pc + BitVec.ofNat 64 bs.length)
    (rb' := rb.setRFlags pair.1) (ug := 0#16) (uf := pair.2)
    hNoExt hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  have hAndMask : (s.readReg64 src &&& 0xff#64) &&& (imm &&& 0xff#64) &&& 0xff#64 =
      (s.readReg64 src &&& 0xff#64) &&& (imm &&& 0xff#64) := by
    rw [BitVec.and_assoc, bv64_and_mask8_idem]
  have hres : X86.execInstPure (.test .B8 (.reg src) (.imm imm)) bs.length s =
      { state := (s.setRFlags pair.1).setRip (s.rip + BitVec.ofNat 64 bs.length)
        undefFlags := pair.2 } := by
    dsimp only [execInstPure, execInstWithSvc, evalTest, readOperand, readRmOperand,
      CpuState.readRegSize, opSizeMask, res, pair]
    simp only [readReg8_low_eq, bv64_zext_trunc8, hAndMask]
    rfl
  dsimp only; rw [hres]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `lea dst32, [base + disp]` (32-bit LEA, zero-extending into 64-bit register). -/
theorem step_lea_reg32_baseDisp_w5 {cfg : RunCfg} {pc disp : BitVec 64}
    {bs : List (BitVec 8)} {dst base : Reg64} {rb : X86Regs}
    (hNoExt : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.lea .D32 dst (baseDispAddr base disp), bs.length)) :
    let v := (rb.readReg64 base + disp) &&& 0xffffffff#64
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeReg64 dst v)) := by
  intro v
  refine X86.Reaches.mono_post (fun _ => by
      refine X86.sepConj_mono_right _ (X86.sepExists_elim fun rb' => X86.pure_sepConj_elim_left fun hEq => ?_)
      rw [X86Regs.agreeExcept_zero_iff.mp hEq]; exact X86.Entails.refl _)
    (X86.Reaches.step_pure (nextPc := pc + BitVec.ofNat 64 bs.length)
      (rb' := rb.writeReg64 dst v) (ug := 0#16) (uf := RFlagsMask.none)
      hNoExt hpos hle15 hdec fun s hrun hrip hrb => ?_)
  subst hrb; subst hrip
  have hres : X86.execInstPure (.lea .D32 dst (baseDispAddr base disp)) bs.length s =
      EvalResult.pure ((s.writeReg64 dst v).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, evalEffectiveOffset, baseDispAddr,
      CpuState.writeRegSize, CpuState.writeReg32, v]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero, bv64_zext_trunc32]; rfl
  dsimp only; rw [hres]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `push imm` (pushes 64-bit sign-extended immediate to `[rsp - 8]` and decrements `rsp` by 8). -/
theorem step_push_imm_w5 {cfg : RunCfg} {pc imm : BitVec 64}
    {bs : List (BitVec 8)} {rb : X86Regs}
    (hNoExt : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.push .Q64 (.imm imm), bs.length)) :
    let newRsp := rb.readReg64 .rsp - 8#64
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToUninit newRsp 8)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeReg64 .rsp newRsp) ∗ X86.ptsToU64 newRsp .full imm) := by
  intro newRsp
  have hLen8 : (AsmCore.leBytes64 imm).length = 8 := rfl
  refine X86.Reaches.mono_pre (by rw [hLen8]; exact X86.Entails.rfl)
    (X86.Reaches.mono_post (fun _ => elim_agreeExcept_zero_w5)
      (X86.Reaches.step_mem_write_uninit (nextPc := pc + BitVec.ofNat 64 bs.length)
        (addr := newRsp) (rb' := rb.writeReg64 .rsp newRsp) (bsNew := AsmCore.leBytes64 imm)
        (ug := 0#16) (uf := RFlagsMask.none)
        hNoExt hpos hle15 hdec fun s hrun hrip hrb hWr => ?_))
  subst hrb; subst hrip
  have hWr8 : s.mem.canWrite (s.readReg64 .rsp - 8#64) 8 = true := hWr
  have hres : X86.execInstPure (.push .Q64 (.imm imm)) bs.length s =
      EvalResult.pure (((s.writeReg64 .rsp (s.readReg64 .rsp - 8#64)).setMem
        (s.mem.writeBytes (s.readReg64 .rsp - 8#64) (AsmCore.leBytes64 imm))).setRip
        (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readOperand, writeOpSize, OpSize.bytes, opSizeMask]
    rw [hWr8, bv64_and_allOnes, X86.mem_write64_eq_writeBytes]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rfl
  dsimp only; rw [hres]
  have hlen8' : (AsmCore.leBytes64 imm).length ≤ 2 ^ 64 := by
    rw [AtomSep.Pure.leBytes64_length]; decide
  exact ⟨hrun, rfl, rfl, fun a => X86.mem_writeBytes_perm _ _ _ a,
    fun a => X86.mem_writeBytes_anon _ _ _ a,
    X86.mem_writeBytes_in _ _ _ hlen8',
    fun a hout => X86.mem_writeBytes_cells_out _ _ _ hlen8' hout,
    rfl, rfl, rfl, rfl, rfl⟩

end

end VerifiedLibraries.RustStdX86.Helpers
