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
public import VerifiedLibraries.RustStdX86.Proofs.Spec
public import VerifiedLibraries.RustStdX86.Proofs.LangStart

import ProofLib.X86.Lowering.Placement
import VerifiedLibraries.RustStdX86.Proofs.StepHelpers

/-!
# Static Local-Exec `TLSGD -> LE` Relaxation Steps (`VerifiedLibraries.RustStdX86.Proofs.TlsGd`)

Reusable 16-byte `TLSGD -> LE` symbolic-execution step rule built directly on
`ProofLib.X86.Lowering.codeAtomLoaded_tlsgd_le16` and `codeAt_tlsGdLe16_split`, plus the
turnkey discharge `langStart_tlsGdSliceSpec` for `LangStart.TlsGdSliceSpec`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStdX86

open AtomSep (Dfrac)
open X86 X86.ObjLink
open ProofLib.X86.ABI ProofLib.X86.Lowering
open VerifiedLibraries.RustStdX86.Helpers
open scoped X86.SepNotation

/-- Symbol name for `std::thread::current::id::ID` (thread-local 64-bit `ThreadId` slot). -/
public abbrev threadCurrentIdSym : String :=
  "_RNvNtNtNtCsiaXzZB6mOEP_3std6thread7current2id2ID"

private theorem read64_of_leBytes_tls {m : X86.Memory} {addr v : BitVec 64}
    (h : ∀ i (hi : i < (AsmCore.leBytes64 v).length),
      m.read8 (addr + BitVec.ofNat 64 i) = (AsmCore.leBytes64 v)[i]) :
    m.read64 addr = v := by
  have hLen : (AsmCore.leBytes64 v).length = 8 := rfl
  have hb0 : m.read8 (addr + 0#64) = (v.extractLsb' 0 8) := h 0 (by rw [hLen]; decide)
  have hb1 : m.read8 (addr + 1#64) = (v.extractLsb' 8 8) := h 1 (by rw [hLen]; decide)
  have hb2 : m.read8 (addr + 2#64) = (v.extractLsb' 16 8) := h 2 (by rw [hLen]; decide)
  have hb3 : m.read8 (addr + 3#64) = (v.extractLsb' 24 8) := h 3 (by rw [hLen]; decide)
  have hb4 : m.read8 (addr + 4#64) = (v.extractLsb' 32 8) := h 4 (by rw [hLen]; decide)
  have hb5 : m.read8 (addr + 5#64) = (v.extractLsb' 40 8) := h 5 (by rw [hLen]; decide)
  have hb6 : m.read8 (addr + 6#64) = (v.extractLsb' 48 8) := h 6 (by rw [hLen]; decide)
  have hb7 : m.read8 (addr + 7#64) = (v.extractLsb' 56 8) := h 7 (by rw [hLen]; decide)
  unfold AsmCore.Mem.read64; dsimp only
  rw [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  grind

/-- Single-step rule for 9-byte `movq %fs:0x0, %rax` (`64 48 8b 04 25 00 00 00 00`). -/
public theorem step_mov_rax_fs0_w5 {cfg : RunCfg} {pc fsVal v : BitVec 64} {rb : X86Regs}
    {dqFs q : Dfrac} (hext : cfg.prog.externAt? pc = none) :
    let bs : List (BitVec 8) := [0x64#8, 0x48#8, 0x8b#8, 0x04#8, 0x25#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8]
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.fsBaseOwnAt dqFs fsVal ∗ X86.ptsToU64 fsVal q v)
      (fun pc' => ⌜pc' = pc + 9#64⌝ ∗
        X86.regsOwn (rb.writeReg64 .rax v) ∗ X86.fsBaseOwnAt dqFs fsVal ∗ X86.ptsToU64 fsVal q v) := by
  intro bs
  have hdec : X86.decode bs = some (.mov .Q64 (.reg .rax) (.mem { seg := .fs, disp := 0#64 }), 9) := by
    decide
  have hStep := X86.Reaches.step_fs_read (cfg := cfg) (pc := pc) (nextPc := pc + 9#64)
    (addr := fsVal) (fsVal := fsVal) (bs := bs) (rb := rb)
    (rb' := rb.writeReg64 .rax v) (dqFs := dqFs) (q := q) (memBs := AsmCore.leBytes64 v)
    (ug := 0#16) (uf := RFlagsMask.none)
    hext (by decide) (by decide) hdec fun s hrun hrip hrb hfs hcr hbytes => by
      subst hrb; subst hrip; subst hfs
      have hr64 : s.mem.read64 s.fsBase = v := read64_of_leBytes_tls hbytes
      have hcr8 : s.mem.canRead s.fsBase 8 = true := hcr
      have hres : X86.execInstPure (.mov .Q64 (.reg .rax) (.mem { seg := .fs, disp := 0#64 })) bs.length s =
          EvalResult.pure ((s.writeReg64 .rax v).setRip (s.rip + 9#64)) := by
        dsimp only [execInstPure, execInstWithSvc, readOperand, evalAddr, evalEffectiveOffset,
          readOpSize, writeRmOperand, CpuState.writeRegSize, OpSize.bytes]
        simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
        change (match (match (if !(s.mem.canRead s.fsBase 8) then none else some (s.mem.read64 s.fsBase)) with
            | some v => Except.ok v | none => Except.error "#PF: unreadable memory") with
          | Except.error msg => EvalResult.fault s msg
          | Except.ok v => EvalResult.pure ((s.writeReg64 .rax v).setRip (s.rip + 9#64))) = _
        rw [hcr8, hr64]; rfl
      dsimp only; rw [hres]
      exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine X86.Reaches.mono_post (fun _ => ?_) hStep
  refine X86.pure_sepConj_elim_left fun hpc => X86.pure_sepConj_intro_left hpc ?_
  refine X86.Entails.trans (by sep_perm : _ ⊢ ((∃ₛ rbFinal : X86Regs,
    ⌜X86Regs.agreeExcept 0#16 RFlagsMask.none (rb.writeReg64 .rax v) rbFinal⌝ ∗ X86.regsOwn rbFinal) ∗ _)) ?_
  refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
  refine X86.sepExists_elim fun rbFinal => ?_
  refine X86.Entails.trans (by sep_perm : _ ⊢ (⌜X86Regs.agreeExcept 0#16 RFlagsMask.none (rb.writeReg64 .rax v) rbFinal⌝ ∗ _)) ?_
  refine X86.pure_sepConj_elim_left fun hAg => ?_
  rw [← X86Regs.agreeExcept_zero_iff.mp hAg]; sep_perm

private theorem decode_lea_rax_disp32_w5 (tpoff32 : BitVec 32) :
    X86.decode ([0x48#8, 0x8d#8, 0x80#8] ++ X86.Obj.leBytes32 tpoff32) =
      some (.lea .Q64 .rax (baseDispAddr .rax (tpoff32.signExtend 64)), 7) := by
  have hBytes : X86.Obj.leBytes32 tpoff32 =
      [tpoff32.extractLsb' 0 8, tpoff32.extractLsb' 8 8,
       tpoff32.extractLsb' 16 8, tpoff32.extractLsb' 24 8] := rfl
  rw [hBytes]
  have hSext : ((tpoff32.extractLsb' 24 8 ++ tpoff32.extractLsb' 16 8 ++
      tpoff32.extractLsb' 8 8 ++ tpoff32.extractLsb' 0 8 : BitVec 32).signExtend 64) =
      tpoff32.signExtend 64 := by
    congr 1
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    grind
  change X86.decode [0x48#8, 0x8d#8, 0x80#8,
    tpoff32.extractLsb' 0 8, tpoff32.extractLsb' 8 8,
    tpoff32.extractLsb' 16 8, tpoff32.extractLsb' 24 8] = _
  rw [← hSext]; rfl

/-- Generic 16-byte static Local-Exec `TLSGD -> LE` relaxation rule for any `CodeAtom` with a
    `RelocKind.tlsgd` site `r` (`addend = -4`, non-weak target). Given `fsBaseOwnAt dqFs tp` and
    the TCB self-pointer `ptsToU64 tp qSelf tp`, computes `rax := tp + pl.codeTargetBase r.target`
    while preserving all other GPRs and `rflags`. -/
public theorem step_tlsgd_le16_w5 {cfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {atom : CodeAtom} {r : RelocSite}
    {tp : BitVec 64} {dqFs qSelf : Dfrac} {rb : X86Regs}
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hr : r ∈ atom.relocs) (hkind : r.kind = .tlsgd) (hadd : r.addend = -4)
    (hNoExt : ∀ pc, cfg.prog.externAt? pc = none) :
    let pc := pl.atomAddr atom.id + BitVec.ofNat 64 (r.offset - 4)
    X86.Reaches cfg pc
      (ctx ∗ X86.fsBaseOwnAt dqFs tp ∗ X86.ptsToU64 tp qSelf tp ∗ X86.regsOwn rb)
      (fun pc' =>
        ⌜pc' = pc + 16#64⌝ ∗
        X86.fsBaseOwnAt dqFs tp ∗ X86.ptsToU64 tp qSelf tp ∗
        X86.regsOwn (rb.writeReg64 .rax (tp + pl.codeTargetBase r.target))) := by
  intro pc
  have hTls := X86.Entails.trans hCode (codeAtomLoaded_tlsgd_le16 hr hkind)
  let tpoff32 := X86.Obj.relocWord32 .tlsgd 0#64 (pl.codeTargetBase r.target) r.addend
  refine X86.Reaches.mono_pre
    (X86.sepConj_mono_left _ hTls) ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜4 ≤ r.offset ∧ r.offset + 12 ≤ atom.bytes.length ∧
    X86.Obj.relocInRange .tlsgd 0#64 (pl.codeTargetBase r.target) r.addend = true⌝ ∗ _)) ?_
  refine X86.Reaches.pure_left fun ⟨_, _, hRng⟩ => ?_
  have hSplit := codeAt_tlsGdLe16_split pc tpoff32
  have hDispEq : tpoff32.signExtend 64 = pl.codeTargetBase r.target := by
    have hS := signExtend64_relocWord32_tlsgd hRng
    dsimp only [tpoff32]
    rw [hS, hadd]; simp
  -- Step 1: 9-byte `movq %fs:0x0, %rax`
  have hS0 := step_mov_rax_fs0_w5 (cfg := cfg) (pc := pc) (fsVal := tp) (v := tp)
    (rb := rb) (dqFs := dqFs) (q := qSelf) (hNoExt _)
  dsimp only at hS0
  refine X86.Reaches.mono_pre (by
    rw [hSplit]
    sep_perm : _ ⊢ ((X86.codeAt pc [0x64#8, 0x48#8, 0x8b#8, 0x04#8, 0x25#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8] ∗
      X86.regsOwn rb ∗ X86.fsBaseOwnAt dqFs tp ∗ X86.ptsToU64 tp qSelf tp) ∗ _)) ?_
  refine X86.Reaches.trans (X86.Reaches.frame _ hS0) fun pc1 => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜pc1 = pc + 9#64⌝ ∗ _)) ?_
  refine X86.Reaches.pure_left fun hpc1 => ?_
  subst hpc1
  -- Step 2: 7-byte `leaq tpoff32(%rax), %rax`
  let rb1 := rb.writeReg64 .rax tp
  let leaBs := [0x48#8, 0x8d#8, 0x80#8] ++ X86.Obj.leBytes32 tpoff32
  have hLeaLen : leaBs.length = 7 := by simp [leaBs, X86.Obj.leBytes32]
  have hS1 := step_lea_baseDisp (cfg := cfg) (pc := pc + 9#64)
    (disp := tpoff32.signExtend 64) (dst := .rax) (base := .rax) (rb := rb1) (bs := leaBs)
    (hNoExt _) (by rw [hLeaLen]; decide) (by rw [hLeaLen]; decide)
    (by rw [hLeaLen]; exact decode_lea_rax_disp32_w5 tpoff32)
  have hW : rb1.writeReg64 .rax (tp + pl.codeTargetBase r.target) =
      rb.writeReg64 .rax (tp + pl.codeTargetBase r.target) := by
    cases rb; simp [rb1, X86Regs.writeReg64, RegFile.set]
  rw [hLeaLen, show rb1.readReg64 .rax = tp by simp [rb1, readReg64_writeReg64_self],
    hDispEq, show pc + 9#64 + BitVec.ofNat 64 7 = pc + 16#64 by bv_omega, hW] at hS1
  refine X86.Reaches.mono_pre
    (by sep_perm : _ ⊢ ((X86.codeAt (pc + 9#64) leaBs ∗ X86.regsOwn rb1) ∗
      (X86.fsBaseOwnAt dqFs tp ∗ X86.ptsToU64 tp qSelf tp ∗
       ⌜pc + 9#64 = pc + 9#64⌝ ∗
       ⌜4 ≤ r.offset ∧ r.offset + 12 ≤ atom.bytes.length ∧
        X86.Obj.relocInRange .tlsgd 0#64 (pl.codeTargetBase r.target) r.addend = true⌝ ∗
       X86.codeAt pc [0x64#8, 0x48#8, 0x8b#8, 0x04#8, 0x25#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8]))) ?_
  refine X86.Reaches.mono_post (fun pc2 => ?_) (X86.Reaches.frame _ hS1)
  refine X86.Entails.trans
    (by sep_perm : _ ⊢ ((⌜pc2 = pc + 16#64⌝ ∗ X86.fsBaseOwnAt dqFs tp ∗
      X86.ptsToU64 tp qSelf tp ∗ X86.regsOwn (rb.writeReg64 .rax (tp + pl.codeTargetBase r.target))) ∗ _))
    (X86.sepConj_elim_left _ _)

/-- Turnkey discharge of `LangStart.TlsGdSliceSpec` for `std::rt::lang_start_internal`
    from `CodeAtomLoaded langStartInternalAtom pl` and the static x86-64 TCB self-pointer
    `ptsToU64 tp qSelf tp`. -/
public theorem langStart_tlsGdSliceSpec {runCfg : RunCfg} {pl : LinkPlacement}
    {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (tp : BitVec 64) (qSelf : Dfrac)
    (hCode : ctx ⊢ CodeAtomLoaded langStartInternalAtom pl)
    (hDefId : pl.isUndefWeakTarget (.sym threadCurrentIdSym false) = false)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none) :
    TlsGdSliceSpec runCfg pl ctx (some tp) (X86.ptsToU64 tp qSelf tp)
      (tp + pl.symAddr threadCurrentIdSym) := by
  constructor
  intro rb hDf
  have hStep := step_tlsgd_le16_w5 (cfg := runCfg) (pl := pl) (ctx := ctx)
    (atom := langStartInternalAtom)
    (r := { offset := 0x27, kind := .tlsgd, target := .sym threadCurrentIdSym false, addend := -4 })
    (tp := tp) (dqFs := .discarded) (qSelf := qSelf) (rb := rb)
    hCode (by decide) rfl rfl hNoExt
  have hPc : pl.atomAddr langStartInternalAtom.id + BitVec.ofNat 64 (0x27 - 4) =
      pl.atomAddr langStartInternalAtom.id + 0x23#64 := rfl
  have hPcEnd : pl.atomAddr langStartInternalAtom.id + 0x23#64 + 16#64 =
      pl.atomAddr langStartInternalAtom.id + 0x33#64 := by bv_omega
  have hTarget : pl.codeTargetBase (.sym threadCurrentIdSym false) = pl.symAddr threadCurrentIdSym := by
    simp [LinkPlacement.codeTargetBase, LinkPlacement.targetBase, hDefId]
  dsimp only at hStep
  rw [hPc, hPcEnd, hTarget] at hStep
  refine X86.Reaches.mono_pre (by unfold tlsRes; sep_perm) ?_
  refine X86.Reaches.mono_post (fun pc' => ?_) hStep
  refine X86.pure_sepConj_elim_left fun hpc => X86.pure_sepConj_intro_left hpc ?_
  let rb' := rb.writeReg64 .rax (tp + pl.symAddr threadCurrentIdSym)
  have hProps :
      rb'.readReg64 .rax = tp + pl.symAddr threadCurrentIdSym ∧
      rb'.rflags.df = false ∧
      (∀ reg : Reg64,
        reg = .rsp ∨ reg = .rbp ∨ reg = .rbx ∨ reg = .r12 ∨ reg = .r13 ∨ reg = .r14 ∨ reg = .r15 →
        rb'.readReg64 reg = rb.readReg64 reg) := by
    refine ⟨by simp [rb', readReg64_writeReg64_self], by simp [rb', X86Regs.writeReg64, hDf], ?_⟩
    intro reg hreg
    rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [rb', readReg64_writeReg64_of_ne]
  refine X86.Entails.trans (X86.sepConj_elim_right (X86.fsBaseOwnAt .discarded tp) _) ?_
  exact X86.Entails.trans (X86.pure_sepConj_intro_left hProps X86.Entails.rfl)
    (X86.sepExists_intro (fun r => ⌜r.readReg64 .rax = tp + pl.symAddr threadCurrentIdSym ∧
      r.rflags.df = false ∧
      (∀ reg : Reg64,
        reg = .rsp ∨ reg = .rbp ∨ reg = .rbx ∨ reg = .r12 ∨ reg = .r13 ∨ reg = .r14 ∨ reg = .r15 →
        r.readReg64 reg = rb.readReg64 reg)⌝ ∗
      X86.ptsToU64 tp qSelf tp ∗ X86.regsOwn r) rb')

end VerifiedLibraries.RustStdX86
