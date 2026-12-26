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
public import VerifiedLibraries.RustStdX86.Proofs.PrintLeaves
public import VerifiedLibraries.RustStdX86.Proofs.OnceLeaves
public import VerifiedLibraries.RustStdX86.Proofs.OnceCallTail
public import VerifiedLibraries.RustStdX86.Proofs.TlsGd
public import VerifiedLibraries.RustStdX86.Proofs.FmtWrite
public import VerifiedLibraries.RustStdX86.Proofs.RawVecGrow
public import VerifiedLibraries.RustStdX86.Proofs.StdoutWriteChain
public import VerifiedLibraries.RustStdX86.Proofs.StdoutLockWriteAll
public import VerifiedLibraries.RustStdX86.Proofs.U64FmtInner
public import VerifiedLibraries.RustStdX86.Proofs.DisplayU64

import ProofLib.Core.ABI.RodataRelocCore
import VerifiedLibraries.RustStdX86.Proofs.DropHandler
import VerifiedLibraries.RustStdX86.Proofs.LangStartCleanupBase
import VerifiedLibraries.RustStdX86.Proofs.OnceLockInit
import VerifiedLibraries.RustStdX86.Proofs.StdoutWriteChain2
import VerifiedLibraries.RustStdX86.Proofs.StepHelpers
import VerifiedLibraries.RustStdX86.Proofs.StepExtras
import VerifiedLibraries.RustStdX86.Proofs.StepExtrasW5

/-!
# Verified `std::io::stdio` Print Chain (`VerifiedLibraries.RustStdX86.Proofs.StdoutPrintChain`)

Placement-generic tight-stack proofs closing the `std::io::stdio::_print` execution chain:
- `printToBufferCaptureUnused_fnSpecAt`: `print_to_buffer_if_capture_used` fast path (`OUTPUT_CAPTURE_USED = 0`).
- `stdoutRefWriteFmt_fast_fnSpecAt`: `(&Stdout as io::Write)::write_fmt` uncontended lock + `core::fmt::write` path.
- `stdioPrint_tight_fnSpecAt`: unified warm/cold `std::io::stdio::_print` with tight stack budget.
- Turnkey `stdioPrint_{lit,u64}_{warm,cold,end_to_end}_fnSpecAt` theorems.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStdX86

open AtomSep (Dfrac)
open X86 X86.ObjLink
open ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open VerifiedLibraries.RustStdX86.Helpers
open scoped X86.SepNotation

-- ═════════════════════════════════════════════════════════════════════════════
-- 1. Private Step, Reloc-Peeling, and Stack Helpers
-- ═════════════════════════════════════════════════════════════════════════════

public abbrev printCaptureAtom : CodeAtom :=
  rNvNtNtCsiaXzZB6mOEP_3std2io5stdio31print_to_buffer_if_capture_usedAtom

public abbrev stdoutRefWriteFmtAtom : CodeAtom :=
  rNvXsf_NtNtCsiaXzZB6mOEP_3std2io5stdioRNtB5_6StdoutNtB7_5Write9write_fmtAtom

public abbrev stdioPrintAtom : CodeAtom :=
  rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6_printAtom

public abbrev stdoutLockFmtVtableAtom : ObjDataAtom :=
  lanon_0563f8ce440dee261f897387ebbb08db_54Atom

private theorem r64_write_eq_spc (rb : X86Regs) (r1 r2 : Reg64) (v : BitVec 64) :
    (rb.writeReg64 r1 v).readReg64 r2 = if r1 = r2 then v else rb.readReg64 r2 := by
  by_cases h : r1 = r2
  · subst h; simp [readReg64_writeReg64_self]
  · simp [h, readReg64_writeReg64_of_ne _ h]

private theorem rflags_df_writeReg64_spc (rb : X86Regs) (r : Reg64) (v : BitVec 64) :
    (rb.writeReg64 r v).rflags.df = rb.rflags.df := rfl

private theorem rflags_df_setRFlags_spc (rb : X86Regs) (fl : RFlags) :
    (rb.setRFlags fl).rflags.df = fl.df := rfl

private theorem computeSub_df_spc (sz : OpSize) (a b : BitVec 64) (cf df : Bool) :
    (computeSub sz a b cf df).2.df = df := by unfold computeSub; rfl

private theorem computeAdd_df_spc (sz : OpSize) (a b : BitVec 64) (cf df : Bool) :
    (computeAdd sz a b cf df).2.df = df := by unfold computeAdd; rfl

private theorem computeLogicFlags_df_spc (sz : OpSize) (res : BitVec 64) (df : Bool) :
    (computeLogicFlags sz res df).1.df = df := by simp [computeLogicFlags]

private theorem reaches_done_spc {cfg : RunCfg} {pc : BitVec 64} {P : X86.SepProp}
    {post : BitVec 64 → X86.SepProp} (h : P ⊢ post pc) : X86.Reaches cfg pc P post :=
  X86.Reaches.mono_post (fun _ => X86.pure_sepConj_elim_left fun heq => heq ▸ h)
    (X86.Reaches.refl cfg pc P)

private theorem bv64_sub_sub_spc (x a b : BitVec 64) : x - a - b = x - (a + b) := by bv_omega

private theorem bupd_bind_spc {P Q R : X86.SepProp}
    (h1 : P ⊢ |==> Q) (h2 : Q ⊢ |==> R) : P ⊢ |==> R :=
  X86.Entails.trans h1 (X86.Entails.trans (X86.bupd_mono h2) (X86.bupd_idemp _))

private theorem bupd_ptsToU64_head_spc (addr v : BitVec 64) {R : X86.SepProp} :
    (X86.ptsToU64 addr .full v ∗ R) ⊢ |==> (X86.ptsToUninit addr 8 ∗ R) := by
  have h := X86.ptsTo_to_uninit addr (AsmCore.leBytes64 v)
  rw [show (AsmCore.leBytes64 v).length = 8 from rfl] at h
  exact X86.Entails.trans (X86.sepConj_mono_left R h) (X86.bupd_frame_r _ _)

private theorem step_bind_c_spc {cfg : RunCfg} {pc nextPc : BitVec 64}
    {C Cstep Rest R Q F : X86.SepProp} {Post : BitVec 64 → X86.SepProp}
    [X86.SepPersistent C]
    (hcode : C ⊢ Cstep)
    (hstep : X86.Reaches cfg pc (Cstep ∗ R) (fun pc' => ⌜pc' = nextPc⌝ ∗ Q))
    (hpre : Rest ⊢ R ∗ F)
    (hcont : X86.Reaches cfg nextPc (C ∗ Q ∗ F) Post) :
    X86.Reaches cfg pc (C ∗ Rest) Post := by
  refine X86.Reaches.trans (X86.Reaches.mono_pre ?_ (X86.Reaches.frame (C ∗ F) hstep)) ?_
  · refine X86.Entails.trans (X86.sepConj_mono_left Rest (X86.Entails.of_eq (X86.pers_dup C))) ?_
    refine X86.Entails.trans (X86.sepConj_mono (X86.sepConj_mono_left C hcode) hpre) ?_
    sep_perm
  · intro pc'
    refine X86.Reaches.mono_pre (by sep_perm : (⌜pc' = nextPc⌝ ∗ Q) ∗ (C ∗ F) ⊢ ⌜pc' = nextPc⌝ ∗ (C ∗ Q ∗ F)) ?_
    refine X86.reaches_pure_elim fun hpc => ?_; subst hpc; exact hcont

private theorem step_bind_exists_pure_c_spc {cfg : RunCfg} {pc nextPc : BitVec 64}
    {C Cstep Rest R F : X86.SepProp} {φ : X86Regs → Prop} {Q : X86Regs → X86.SepProp}
    {Post : BitVec 64 → X86.SepProp}
    [X86.SepPersistent C]
    (hcode : C ⊢ Cstep)
    (hstep : X86.Reaches cfg pc (Cstep ∗ R)
      (fun pc' => ⌜pc' = nextPc⌝ ∗ ∃ₛ rb' : X86Regs, ⌜φ rb'⌝ ∗ Q rb'))
    (hpre : Rest ⊢ R ∗ F)
    (hcont : ∀ rb' : X86Regs, φ rb' → X86.Reaches cfg nextPc (C ∗ Q rb' ∗ F) Post) :
    X86.Reaches cfg pc (C ∗ Rest) Post := by
  refine X86.Reaches.trans (X86.Reaches.mono_pre ?_ (X86.Reaches.frame (C ∗ F) hstep)) ?_
  · refine X86.Entails.trans (X86.sepConj_mono_left Rest (X86.Entails.of_eq (X86.pers_dup C))) ?_
    refine X86.Entails.trans (X86.sepConj_mono (X86.sepConj_mono_left C hcode) hpre) ?_
    sep_perm
  · intro pc'
    refine X86.Reaches.mono_pre (by sep_perm :
      (⌜pc' = nextPc⌝ ∗ ∃ₛ rb' : X86Regs, ⌜φ rb'⌝ ∗ Q rb') ∗ (C ∗ F) ⊢
        ⌜pc' = nextPc⌝ ∗ ((∃ₛ rb' : X86Regs, ⌜φ rb'⌝ ∗ Q rb') ∗ (C ∗ F))) ?_
    refine X86.reaches_pure_elim fun hpc => ?_; subst hpc
    rw [X86.sepExists_sepConj_left]
    refine X86.reaches_exists_elim fun rb' => ?_
    refine X86.Reaches.mono_pre (by sep_perm :
      (⌜φ rb'⌝ ∗ Q rb') ∗ (C ∗ F) ⊢ ⌜φ rb'⌝ ∗ (C ∗ Q rb' ∗ F)) ?_
    exact X86.reaches_pure_elim (hcont rb')

private theorem mem_write32_eq_writeBytes_spc (m : AsmCore.Mem LinuxVmMeta)
    (addr : BitVec 64) (v : BitVec 32) :
    m.write32 addr v = m.writeBytes addr (AsmCore.leBytes32 v) := by
  simp only [AsmCore.Mem.write32, AsmCore.Mem.writeBytes, AsmCore.leBytes32,
    BitVec.add_zero, BitVec.add_assoc]
  rfl

private theorem step_mov_mem32_imm_ptsTo_spc {cfg : RunCfg} {pc disp imm : BitVec 64}
    {bs : List (BitVec 8)} {base : Reg64} {rb : X86Regs} {oldV : BitVec 32}
    (hNoExt : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .D32 (.mem (baseDispAddr base disp)) (.imm imm), bs.length)) :
    let addr := rb.readReg64 base + disp
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU32 addr .full oldV)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn rb ∗ X86.ptsToU32 addr .full (imm.truncate 32)) := by
  intro addr
  have h1 := X86.Reaches.step_mem_write_ptsTo (cfg := cfg) (pc := pc)
    (nextPc := pc + BitVec.ofNat 64 bs.length) (addr := addr) (bs := bs)
    (inst := .mov .D32 (.mem (baseDispAddr base disp)) (.imm imm))
    (rb := rb) (rb' := rb) (bsOld := AsmCore.leBytes32 oldV)
    (bsNew := AsmCore.leBytes32 (imm.truncate 32))
    (ug := 0#16) (uf := RFlagsMask.none)
    hNoExt hpos hle15 hdec rfl fun s hrun hrip hrb hcw _ _ => by
    subst hrb; subst hrip
    have hEa : X86.evalAddr s (baseDispAddr base disp) bs.length = addr := by
      simp [X86.evalAddr, X86.evalEffectiveOffset, baseDispAddr, addr]; rfl
    have hCw4 : s.mem.canWrite addr 4 = true := hcw
    have hWr : X86.writeOpSize s.mem .D32 addr (imm &&& opSizeMask .D32) =
        some (s.mem.writeBytes addr (AsmCore.leBytes32 (imm.truncate 32))) := by
      have hT : (imm &&& opSizeMask .D32).truncate 32 = imm.truncate 32 := by
        rw [opSizeMask]; simp only [BitVec.truncate, BitVec.setWidth_and]
        change imm.setWidth 32 &&& 0xffffffff#32 = imm.setWidth 32
        exact BitVec.and_allOnes
      simp [X86.writeOpSize, OpSize.bytes, hCw4, mem_write32_eq_writeBytes_spc, hT]
    have hExec : X86.execInstPure (.mov .D32 (.mem (baseDispAddr base disp)) (.imm imm)) bs.length s =
        EvalResult.pure ((s.setMem (s.mem.writeBytes addr (AsmCore.leBytes32 (imm.truncate 32)))).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
      simp only [execInstPure, execInstWithSvc, writeRmOperand, readOperand, hEa, hWr]
    rw [hExec]
    exact mem_write_pure_obligations_lsd hrun rfl (by simp)
  refine X86.Reaches.mono_post (fun pc' => ?_) h1
  refine X86.pure_sepConj_elim_left fun hpc => X86.pure_sepConj_intro_left hpc ?_
  exact elim_agree0_lsd

private theorem step_dec_mem32_one_spc {cfg : RunCfg} {pc disp : BitVec 64}
    {bs : List (BitVec 8)} {base : Reg64} {rb : X86Regs}
    (hNoExt : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.unary .dec .D32 (.mem (baseDispAddr base disp)), bs.length)) :
    let addr := rb.readReg64 base + disp
    let rf : RFlags := { (computeSub .D32 1#64 1#64 false rb.rflags.df).2 with cf := rb.rflags.cf }
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU32 addr .full 1#32)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.setRFlags rf) ∗ X86.ptsToU32 addr .full 0#32) := by
  intro addr rf
  have h1 := X86.Reaches.step_mem_write_ptsTo (cfg := cfg) (pc := pc)
    (nextPc := pc + BitVec.ofNat 64 bs.length) (addr := addr) (bs := bs)
    (inst := .unary .dec .D32 (.mem (baseDispAddr base disp)))
    (rb := rb) (rb' := rb.setRFlags rf) (bsOld := AsmCore.leBytes32 1#32)
    (bsNew := AsmCore.leBytes32 0#32) (ug := 0#16) (uf := RFlagsMask.none)
    hNoExt hpos hle15 hdec rfl fun s hrun hrip hrb hcw hcr hbytes => by
    subst hrb; subst hrip
    have hEa : X86.evalAddr s (baseDispAddr base disp) bs.length = addr := by
      simp [X86.evalAddr, X86.evalEffectiveOffset, baseDispAddr, addr]; rfl
    have hCr4 : s.mem.canRead addr 4 = true := hcr
    have hCw4 : s.mem.canWrite addr 4 = true := hcw
    have hRd : s.mem.read32 addr = 1#32 := mem_read32_of_leBytes32_lsd hbytes
    have hRdOp : X86.readOpSize s.mem .D32 addr = some 1#64 := by
      simp [X86.readOpSize, OpSize.bytes, hCr4, hRd]
    have hSub : (computeSub .D32 1#64 1#64 false s.rflags.df).1 = 0#64 := by
      cases s.rflags.df <;> decide
    have hWr : X86.writeOpSize s.mem .D32 addr 0#64 =
        some (s.mem.writeBytes addr (AsmCore.leBytes32 0#32)) := by
      simp [X86.writeOpSize, OpSize.bytes, hCw4, mem_write32_eq_writeBytes_spc]
    have hExec : X86.execInstPure (.unary .dec .D32 (.mem (baseDispAddr base disp))) bs.length s =
        EvalResult.pure (((s.setRFlags rf).setMem (s.mem.writeBytes addr (AsmCore.leBytes32 0#32))).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
      simp only [execInstPure, execInstWithSvc, evalUnary, readRmOperand, writeRmOperand, hEa, hRdOp, hSub, hWr, rf,
        CpuState.setMem, CpuState.setRFlags, CpuState.setRip, X86Regs.ofState]
    rw [hExec]
    exact mem_write_pure_obligations_lsd (s := s.setRFlags rf) hrun rfl (by decide)
  refine X86.Reaches.mono_post (fun pc' => ?_) h1
  refine X86.pure_sepConj_elim_left fun hpc => X86.pure_sepConj_intro_left hpc ?_
  exact elim_agree0_lsd

private theorem dec_rf_zf_spc (df cf : Bool) :
    ({ (computeSub .D32 1#64 1#64 false df).2 with cf := cf } : RFlags).zf = true := by
  cases df <;> cases cf <;> decide

private theorem dec_rf_df_spc (df cf : Bool) :
    ({ (computeSub .D32 1#64 1#64 false df).2 with cf := cf } : RFlags).df = df := by
  cases df <;> cases cf <;> decide

private theorem matchVerbatimGap_eq_drop_spc :
    ∀ (n : Nat) (a s a' s' : List (BitVec 8)),
      matchVerbatimGap n a s = some (a', s') →
      a' = a.drop n ∧ s' = s.drop n ∧ a.take n = s.take n
  | 0, a, s, a', s', h => by
    simp only [matchVerbatimGap, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨h.1.symm, h.2.symm, rfl⟩
  | n + 1, [], _, _, _, h => by simp [matchVerbatimGap] at h
  | n + 1, _ :: _, [], _, _, h => by simp [matchVerbatimGap] at h
  | n + 1, x :: xs, y :: ys, a', s', h => by
    simp only [matchVerbatimGap] at h
    split at h
    · rename_i hxy
      have heq : x = y := beq_iff_eq.mp hxy
      obtain ⟨h1, h2, h3⟩ := matchVerbatimGap_eq_drop_spc n xs ys a' s' h
      exact ⟨h1, h2, by simp [heq, h3]⟩
    · cases h

private theorem codeAtomRealizesBytes_peel_pc32_spc {pl : LinkPlacement} {base : BitVec 64}
    {pos : Nat} {a s : List (BitVec 8)} {r : RelocSite} {rs : List RelocSite}
    (h : codeAtomRealizesBytes pl base pos a s (r :: rs) = true)
    (hnotGot : r.kind.isGotPcRel = false)
    (hnotGd : (r.kind == .tlsgd) = false) (hnotLd : (r.kind == .tlsld) = false)
    (hpos : pos ≤ r.offset) :
    codeAtomRealizesBytes pl base (r.offset + relocWidth r.kind)
      (a.drop (r.offset - pos + relocWidth r.kind))
      (s.drop (r.offset - pos + relocWidth r.kind)) rs = true := by
  unfold codeAtomRealizesBytes at h
  simp only [hnotGot, Bool.false_eq_true, ↓reduceIte, hnotGd, hnotLd, hpos, decide_true] at h
  cases hm : matchVerbatimGap (r.offset - pos) a s with
  | none => simp [hm] at h
  | some p =>
    rcases p with ⟨aAt, sAt⟩
    simp only [hm] at h
    split at h
    · obtain ⟨ha, hs, _⟩ := matchVerbatimGap_eq_drop_spc _ _ _ _ _ hm
      simp only [Bool.and_eq_true] at h
      rw [ha, hs, List.drop_drop, List.drop_drop] at h
      simpa [Nat.add_comm] using h.2
    · cases h

private theorem codeAtomRealizesBytes_peel_tlsgd_spc {pl : LinkPlacement} {base : BitVec 64}
    {pos : Nat} {a s : List (BitVec 8)} {r r2 : RelocSite} {rs : List RelocSite}
    (h : codeAtomRealizesBytes pl base pos a s (r :: r2 :: rs) = true)
    (hgd : r.kind = .tlsgd) :
    codeAtomRealizesBytes pl base (r.offset + 12)
      (a.drop ((r.offset - 4 - pos) + 16))
      (s.drop ((r.offset - 4 - pos) + 16)) rs = true := by
  unfold codeAtomRealizesBytes at h
  have hng : r.kind.isGotPcRel = false := by rw [hgd]; rfl
  have hgdB : (r.kind == .tlsgd) = true := by rw [hgd]; rfl
  simp only [hng, Bool.false_eq_true, ↓reduceIte, hgdB] at h
  split at h
  · cases hm : matchVerbatimGap (r.offset - 4 - pos) a s with
    | none => simp [hm] at h
    | some p =>
      rcases p with ⟨aWin, sWin⟩
      simp only [hm] at h
      split at h
      · obtain ⟨ha, hs, _⟩ := matchVerbatimGap_eq_drop_spc _ _ _ _ _ hm
        simp only [Bool.and_eq_true] at h
        rw [ha, hs, List.drop_drop, List.drop_drop] at h
        simpa [Nat.add_comm] using h.2
      · cases h
  · cases h

private theorem codeAtomRealizesBytes_peel_tlsld12_spc {pl : LinkPlacement} {base : BitVec 64}
    {pos : Nat} {a s : List (BitVec 8)} {r r2 : RelocSite} {rs : List RelocSite}
    (h : codeAtomRealizesBytes pl base pos a s (r :: r2 :: rs) = true)
    (hld : r.kind = .tlsld) (h2off : r2.offset = r.offset + 5) (h2k : r2.kind = .plt32) :
    codeAtomRealizesBytes pl base (r.offset + 9)
      (a.drop ((r.offset - 3 - pos) + 12))
      (s.drop ((r.offset - 3 - pos) + 12)) rs = true := by
  unfold codeAtomRealizesBytes at h
  have hng : r.kind.isGotPcRel = false := by rw [hld]; rfl
  have hngd : (r.kind == .tlsgd) = false := by rw [hld]; rfl
  have hldB : (r.kind == .tlsld) = true := by rw [hld]; rfl
  simp only [hng, Bool.false_eq_true, ↓reduceIte, hngd, hldB] at h
  split at h
  · cases hm : matchVerbatimGap (r.offset - 3 - pos) a s with
    | none => simp [hm] at h
    | some p =>
      rcases p with ⟨aWin, sWin⟩
      simp only [hm] at h
      have h2eq : (r2.offset == r.offset + 5) = true := beq_iff_eq.mpr h2off
      have h2ne6 : (r2.offset == r.offset + 6) = false := beq_false_of_ne (by omega)
      have h2kB : (r2.kind == .plt32) = true := beq_iff_eq.mpr h2k
      simp only [h2eq, h2ne6, h2kB, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · obtain ⟨ha, hs, _⟩ := matchVerbatimGap_eq_drop_spc _ _ _ _ _ hm
        simp only [Bool.and_eq_true] at h
        rw [ha, hs, List.drop_drop, List.drop_drop] at h
        simpa [Nat.add_comm] using h.2
      · cases h
  · cases h

private theorem codeAtomRealizesBytes_got7_head_spc {pl : LinkPlacement} {base : BitVec 64}
    {pos : Nat} {a s : List (BitVec 8)} {r : RelocSite} {rs : List RelocSite}
    (h : codeAtomRealizesBytes pl base pos a s (r :: rs) = true)
    (hgot : r.kind.isGotPcRel = true) (hgap : 3 ≤ r.offset) (hpos : pos ≤ r.offset - 3)
    {a0 a2 : BitVec 8} (ha2 : a2 = 0x15#8 ∨ a2 = 0x25#8)
    (hOrig : (a.drop (r.offset - 3 - pos)).take 3 = [a0, 0xff#8, a2]) :
    (s.drop (r.offset - 3 - pos)).take 1 = [a0] ∧
    ∃ s1 s2 s3 s4 s5 s6,
      (s.drop (r.offset - 2 - pos)).take 6 = [s1, s2, s3, s4, s5, s6] ∧
      checkGotWindow6 r.kind (base + BitVec.ofNat 64 r.offset)
        (pl.codeTargetBase r.target) (pl.gotSlot r.target) r.addend
        0xff#8 a2 s1 s2 s3 s4 s5 s6 = true := by
  unfold codeAtomRealizesBytes at h
  have hc : decide (r.offset ≥ 3 ∧ pos ≤ r.offset - 3) = true := decide_eq_true ⟨hgap, hpos⟩
  simp only [hgot, ↓reduceIte, hc] at h
  split at h
  · rename_i x0 x1 x2 _ _ _ _ aNext y0 y1 y2 y3 y4 y5 y6 sNext hm
    obtain ⟨ha, hs, _⟩ := matchVerbatimGap_eq_drop_spc _ _ _ _ _ hm
    simp only [Bool.and_eq_true] at h
    have hOrig' : [x0, x1, x2] = [a0, 0xff#8, a2] := by
      rw [← ha] at hOrig; simpa using hOrig
    injection hOrig' with hx0 hrest; injection hrest with hx1 hrest2; injection hrest2 with hx2 _
    subst x0; subst x1; subst x2
    have h7 := h.1
    have hDet : detectGotRelaxBytes 0xff#8 a2 y1 y2 y6 (some a0) (some y0) =
        detectGotRelaxBytes 0xff#8 a2 y1 y2 y6 none none ∧
        detectGotRelaxBytes 0xff#8 a2 y1 y2 y6 none none ≠ some (.movToImm32 true) := by
      rcases ha2 with rfl | rfl <;>
      · unfold detectGotRelaxBytes
        simp [show ((0xff#8 : BitVec 8) == 0x8b#8) = false by decide]
        split <;> simp
    have hEq6 : y0 = a0 ∧ checkGotWindow6 r.kind (base + BitVec.ofNat 64 r.offset)
        (pl.codeTargetBase r.target) (pl.gotSlot r.target) r.addend
        0xff#8 a2 y1 y2 y3 y4 y5 y6 = true := by
      unfold checkGotWindow7 at h7
      unfold checkGotWindow6
      rw [hDet.1] at h7
      cases hdk : detectGotRelaxBytes 0xff#8 a2 y1 y2 y6 none none with
      | none =>
        rw [hdk] at h7
        simp only [Bool.and_eq_true, beq_iff_eq] at h7 ⊢
        exact ⟨h7.1.1.1.1, ⟨⟨⟨h7.1.1.1.2, h7.1.1.2⟩, h7.1.2⟩, h7.2⟩⟩
      | some rk =>
        rw [hdk] at h7
        cases rk with
        | movToImm32 b =>
          cases b
          · simp only [Bool.and_eq_true, beq_iff_eq] at h7; exact h7
          · exact absurd hdk hDet.2
        | _ =>
          simp only [Bool.and_eq_true, beq_iff_eq] at h7; exact h7
    have hs0 : (s.drop (r.offset - 3 - pos)).take 1 = [a0] := by
      rw [← hs, hEq6.1]; rfl
    have hs6 : (s.drop (r.offset - 2 - pos)).take 6 = [y1, y2, y3, y4, y5, y6] := by
      have hidx : r.offset - 2 - pos = (r.offset - 3 - pos) + 1 := by omega
      rw [hidx, ← List.drop_drop, ← hs]; rfl
    exact ⟨hs0, y1, y2, y3, y4, y5, y6, hs6, hEq6.2⟩
  · cases h

private theorem roData_vtable_writeStr_spc (pl : LinkPlacement) :
    RODataAtomLoaded stdoutLockFmtVtableAtom pl ⊢
      X86.ptsToU64 (pl.atomAddr stdoutLockFmtVtableAtom.id + 0x18#64) .discarded
        (pl.atomAddr rNvXNvNtCsiaXzZB6mOEP_3std2io17default_write_fmtINtB2_7AdapterNtNtB4_5stdio10StdoutLockENtNtCs9L9tuJX2du2_4core3fmt5Write9write_strB6AtomId) := by
  have h := AtomSep.ObjLink.roDataAtomLoadedG_extract_abs64 (L := instIpmLogicX86)
    x86RelocArch stdoutLockFmtVtableAtom pl 0x18 .abs64
    (.atom rNvXNvNtCsiaXzZB6mOEP_3std2io17default_write_fmtINtB2_7AdapterNtNtB4_5stdio10StdoutLockENtNtCs9L9tuJX2du2_4core3fmt5Write9write_strB6AtomId 0)
    0 rfl (by decide) (by decide)
  have hTgt : pl.resolveTarget
      (.atom rNvXNvNtCsiaXzZB6mOEP_3std2io17default_write_fmtINtB2_7AdapterNtNtB4_5stdio10StdoutLockENtNtCs9L9tuJX2du2_4core3fmt5Write9write_strB6AtomId 0) 0 =
      pl.atomAddr rNvXNvNtCsiaXzZB6mOEP_3std2io17default_write_fmtINtB2_7AdapterNtNtB4_5stdio10StdoutLockENtNtCs9L9tuJX2du2_4core3fmt5Write9write_strB6AtomId := by
    simp [X86.ObjLink.LinkPlacement.resolveTarget, X86.ObjLink.LinkPlacement.targetBase]
  rw [hTgt] at h
  exact h

-- ═════════════════════════════════════════════════════════════════════════════
-- 2. `print_to_buffer_if_capture_used` Fast Path (`OUTPUT_CAPTURE_USED = 0`)
-- ═════════════════════════════════════════════════════════════════════════════

private theorem cap_relocs_sorted_eq :
    sortRelocsByOffset printCaptureAtom.relocs = printCaptureAtom.relocs := by decide +kernel

private theorem cap_reloc14_notTls :
    notTlsPaired printCaptureAtom.relocs
      { offset := 0x14, kind := .pc32,
        target := .atom rNvNtNtCsiaXzZB6mOEP_3std2io5stdio19OUTPUT_CAPTURE_USED_0AtomId 0,
        addend := -4 } := by
  intro r' hr'; revert r' hr'; decide

private theorem cap_code15d {pl : LinkPlacement} {slice : List (BitVec 8)}
    (hReal : codeAtomRealizesSlice printCaptureAtom pl slice = true) :
    X86.codeAt (pl.atomAddr printCaptureAtom.id) slice ⊢
      X86.codeAt (pl.atomAddr printCaptureAtom.id + 0x15d#64) [0xc3#8] := by
  have hBytes : codeAtomRealizesBytes pl (pl.atomAddr printCaptureAtom.id) 0
      printCaptureAtom.bytes slice printCaptureAtom.relocs = true := by
    unfold codeAtomRealizesSlice at hReal
    rw [cap_relocs_sorted_eq] at hReal
    simp only [Bool.and_eq_true] at hReal; exact hReal.2
  have h1 := codeAtomRealizesBytes_peel_pc32_spc hBytes (by decide) (by decide) (by decide) (by decide)
  have h2 := codeAtomRealizesBytes_peel_tlsld12_spc h1 rfl rfl rfl
  simp only [List.drop_drop] at h2
  have hSub := codeAtomRealizesBytes_got7_s0 (pl := pl) (base := pl.atomAddr printCaptureAtom.id)
    (pos := 0x32) (a := printCaptureAtom.bytes.drop 0x32) (s := slice.drop 0x32)
    (rs := printCaptureAtom.relocs.drop 3) h2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (r := { offset := 0x160, kind := .gotpcrel,
            target := .sym "_RNvMNtNtNtNtCsiaXzZB6mOEP_3std3sys4sync5mutex5futexNtB2_5Mutex14lock_contended" false,
            addend := -4 })
    (by decide +kernel) rfl (a2 := 0x15#8) (Or.inl rfl) (by decide +kernel)
  rw [List.drop_drop, List.drop_drop] at hSub
  have hOrig : (printCaptureAtom.bytes.drop (0x32 + (0x160 - 3 - 0x32))).take 1 = [0xc3#8] := by decide +kernel
  rw [hOrig] at hSub
  have hSub' : (slice.drop 0x15d).take 1 = [0xc3#8] := by simpa using hSub
  have hCode := codeAt_atom_subslice hReal (off := 0x15d) (len := 1) (by decide +kernel)
  rw [hSub'] at hCode; exact hCode

private theorem dec_push_rbp : X86.decode [0x55#8] = some (.push .Q64 (.reg .rbp), 1) := by decide
private theorem dec_mov_rbp_rsp : X86.decode [0x48#8, 0x89#8, 0xe5#8] = some (.mov .Q64 (.reg .rbp) (.reg .rsp), 3) := by decide
private theorem dec_push_r15 : X86.decode [0x41#8, 0x57#8] = some (.push .Q64 (.reg .r15), 2) := by decide
private theorem dec_push_r14 : X86.decode [0x41#8, 0x56#8] = some (.push .Q64 (.reg .r14), 2) := by decide
private theorem dec_push_r13 : X86.decode [0x41#8, 0x55#8] = some (.push .Q64 (.reg .r13), 2) := by decide
private theorem dec_push_r12 : X86.decode [0x41#8, 0x54#8] = some (.push .Q64 (.reg .r12), 2) := by decide
private theorem dec_push_rbx : X86.decode [0x53#8] = some (.push .Q64 (.reg .rbx), 1) := by decide
private theorem dec_sub_rsp_18 : X86.decode [0x48#8, 0x83#8, 0xec#8, 0x18#8] = some (.alu .sub .Q64 (.reg .rsp) (.imm 0x18#64), 4) := by decide
private theorem dec_test_al_al : X86.decode [0x84#8, 0xc0#8] = some (.test .B8 (.reg8 .al) (.reg8 .al), 2) := by decide
private theorem dec_je_12d : X86.decode [0x0f#8, 0x84#8, 0x2d#8, 0x01#8, 0x00#8, 0x00#8] = some (.jccRel .e 0x12d#64, 6) := by decide
private theorem dec_xor_eax_eax : X86.decode [0x31#8, 0xc0#8] = some (.alu .xor .D32 (.reg .rax) (.reg .rax), 2) := by decide
private theorem dec_add_rsp_18 : X86.decode [0x48#8, 0x83#8, 0xc4#8, 0x18#8] = some (.alu .add .Q64 (.reg .rsp) (.imm 0x18#64), 4) := by decide
private theorem dec_pop_rbx : X86.decode [0x5b#8] = some (.pop .Q64 (.reg .rbx), 1) := by decide
private theorem dec_pop_r12 : X86.decode [0x41#8, 0x5c#8] = some (.pop .Q64 (.reg .r12), 2) := by decide
private theorem dec_pop_r13 : X86.decode [0x41#8, 0x5d#8] = some (.pop .Q64 (.reg .r13), 2) := by decide
private theorem dec_pop_r14 : X86.decode [0x41#8, 0x5e#8] = some (.pop .Q64 (.reg .r14), 2) := by decide
private theorem dec_pop_r15 : X86.decode [0x41#8, 0x5f#8] = some (.pop .Q64 (.reg .r15), 2) := by decide
private theorem dec_pop_rbp : X86.decode [0x5d#8] = some (.pop .Q64 (.reg .rbp), 1) := by decide
private theorem dec_ret : X86.decode [0xc3#8] = some (.ret 0#16, 1) := by decide

private theorem decode_movzx_eax_rip8_spc (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x0f#8, 0xb6#8, 0x05#8, b0, b1, b2, b3] =
      some (.movzx .D32 .B8 .rax (.mem (ripAddrDh ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64))), 7) := by
  rfl

private theorem cap_sub_00_11 :
    sliceHasNoReloc printCaptureAtom.relocs 0 0x11 = true ∧
    0x11 ≤ printCaptureAtom.bytes.length ∧
    (printCaptureAtom.bytes.drop 0).take 0x11 =
      [0x55#8, 0x48#8, 0x89#8, 0xe5#8, 0x41#8, 0x57#8, 0x41#8, 0x56#8,
       0x41#8, 0x55#8, 0x41#8, 0x54#8, 0x53#8, 0x48#8, 0x83#8, 0xec#8, 0x18#8] := by decide +kernel

private theorem cap_sub_18_20 :
    sliceHasNoReloc printCaptureAtom.relocs 0x18 8 = true ∧
    0x18 + 8 ≤ printCaptureAtom.bytes.length ∧
    (printCaptureAtom.bytes.drop 0x18).take 8 =
      [0x84#8, 0xc0#8, 0x0f#8, 0x84#8, 0x2d#8, 0x01#8, 0x00#8, 0x00#8] := by decide +kernel

private theorem cap_sub_14d_15d :
    sliceHasNoReloc printCaptureAtom.relocs 0x14d 0x10 = true ∧
    0x14d + 0x10 ≤ printCaptureAtom.bytes.length ∧
    (printCaptureAtom.bytes.drop 0x14d).take 0x10 =
      [0x31#8, 0xc0#8, 0x48#8, 0x83#8, 0xc4#8, 0x18#8, 0x5b#8, 0x41#8,
       0x5c#8, 0x41#8, 0x5d#8, 0x41#8, 0x5e#8, 0x41#8, 0x5f#8, 0x5d#8] := by decide +kernel

private theorem cap_pc32_11_ok :
    0x11 + 7 ≤ printCaptureAtom.bytes.length ∧
    sliceHasNoReloc printCaptureAtom.relocs 0x11 (0x14 - 0x11) = true := by decide +kernel

private theorem codeAt_slice_sub_spc {base : BitVec 64} {full sub : List (BitVec 8)}
    {off len : Nat} (hsub : off + len ≤ full.length)
    (heq : (full.drop off).take len = sub) (hlen : full.length ≤ 2 ^ 64 := by decide) :
    X86.codeAt base full ⊢ X86.codeAt (base + BitVec.ofNat 64 off) sub := by
  rw [← heq]; exact X86.ObjLink.codeAt_subslice hsub hlen

private theorem stack_split_72_spc (rsp0 : BitVec 64) (cap : Nat)
    (hGe : 72 ≤ cap) (hLe64 : cap ≤ 2 ^ 64) :
    X86.stackBytes rsp0 cap =
      (X86.ptsToUninit (rsp0 - 8#64) 8 ∗ X86.ptsToUninit (rsp0 - 16#64) 8 ∗
       X86.ptsToUninit (rsp0 - 24#64) 8 ∗ X86.ptsToUninit (rsp0 - 32#64) 8 ∗
       X86.ptsToUninit (rsp0 - 40#64) 8 ∗ X86.ptsToUninit (rsp0 - 48#64) 8 ∗
       X86.ptsToUninit (rsp0 - 72#64) 24 ∗ X86.stackBytes (rsp0 - 72#64) (cap - 72)) := by
  rw [X86.stackBytes_split_eq (rsp := rsp0) (cap := cap) (frame := 72) hGe hLe64]
  have h1 := X86.ptsToUninit_add (addr := rsp0 - 72#64) (n := 24) (m := 48) (by decide)
  have h2 := X86.ptsToUninit_add (addr := rsp0 - 48#64) (n := 8) (m := 40) (by decide)
  have h3 := X86.ptsToUninit_add (addr := rsp0 - 40#64) (n := 8) (m := 32) (by decide)
  have h4 := X86.ptsToUninit_add (addr := rsp0 - 32#64) (n := 8) (m := 24) (by decide)
  have h5 := X86.ptsToUninit_add (addr := rsp0 - 24#64) (n := 8) (m := 16) (by decide)
  have h6 := X86.ptsToUninit_add (addr := rsp0 - 16#64) (n := 8) (m := 8) (by decide)
  rw [show rsp0 - 72#64 + 24#64 = rsp0 - 48#64 by bv_omega] at h1
  rw [show rsp0 - 48#64 + 8#64 = rsp0 - 40#64 by bv_omega] at h2
  rw [show rsp0 - 40#64 + 8#64 = rsp0 - 32#64 by bv_omega] at h3
  rw [show rsp0 - 32#64 + 8#64 = rsp0 - 24#64 by bv_omega] at h4
  rw [show rsp0 - 24#64 + 8#64 = rsp0 - 16#64 by bv_omega] at h5
  rw [show rsp0 - 16#64 + 8#64 = rsp0 - 8#64 by bv_omega] at h6
  rw [h1, h2, h3, h4, h5, h6]
  exact X86.Entails.antisymm (by sep_perm) (by sep_perm)

private theorem cap_prologue_00_11 {runCfg : RunCfg} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {rb0 : X86Regs}
    (hReal : codeAtomRealizesSlice printCaptureAtom pl slice = true)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hDf0 : rb0.rflags.df = false) :
    let base := pl.atomAddr printCaptureAtom.id
    let rsp0 := rb0.readReg64 .rsp
    X86.Reaches runCfg base
      (X86.codeAt base slice ∗ X86.regsOwn rb0 ∗
       X86.ptsToUninit (rsp0 - 8#64) 8 ∗ X86.ptsToUninit (rsp0 - 16#64) 8 ∗
       X86.ptsToUninit (rsp0 - 24#64) 8 ∗ X86.ptsToUninit (rsp0 - 32#64) 8 ∗
       X86.ptsToUninit (rsp0 - 40#64) 8 ∗ X86.ptsToUninit (rsp0 - 48#64) 8)
      (fun pc' =>
        ⌜pc' = base + 0x11#64⌝ ∗
        ∃ₛ rb1 : X86Regs,
          ⌜rb1.readReg64 .rsp = rsp0 - 72#64 ∧ rb1.rflags.df = false⌝ ∗
          X86.codeAt base slice ∗ X86.regsOwn rb1 ∗
          X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
          X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r15) ∗
          X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .r14) ∗
          X86.ptsToU64 (rsp0 - 32#64) .full (rb0.readReg64 .r13) ∗
          X86.ptsToU64 (rsp0 - 40#64) .full (rb0.readReg64 .r12) ∗
          X86.ptsToU64 (rsp0 - 48#64) .full (rb0.readReg64 .rbx)) := by
  intro base rsp0
  have hB : X86.codeAt base slice ⊢ X86.codeAt base
      [0x55#8, 0x48#8, 0x89#8, 0xe5#8, 0x41#8, 0x57#8, 0x41#8, 0x56#8,
       0x41#8, 0x55#8, 0x41#8, 0x54#8, 0x53#8, 0x48#8, 0x83#8, 0xec#8, 0x18#8] := by
    simpa [BitVec.add_zero] using codeAt_atom_noReloc_eq hReal cap_sub_00_11.1 cap_sub_00_11.2.1 cap_sub_00_11.2.2
  have s00 := step_push_reg64 (cfg := runCfg) (pc := base) (bs := [0x55#8]) (src := .rbp) (rb := rb0)
    (hNoExt _) (by decide) (by decide) dec_push_rbp
  refine step_bind_c_spc (X86.Entails.trans hB (by
    have h0 := codeAt_slice_sub_spc (base := base) (full := [0x55#8, 0x48#8, 0x89#8, 0xe5#8, 0x41#8, 0x57#8, 0x41#8, 0x56#8,
      0x41#8, 0x55#8, 0x41#8, 0x54#8, 0x53#8, 0x48#8, 0x83#8, 0xec#8, 0x18#8]) (off := 0) (len := 1) (by decide) rfl
    simpa [BitVec.add_zero] using h0)) s00 (by sep_perm) ?_
  let rb01 := rb0.writeReg64 .rsp (rsp0 - 8#64)
  have s01 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 1#64) (bs := [0x48#8, 0x89#8, 0xe5#8])
    (dst := .rbp) (src := .rsp) (rb := rb01) (hNoExt _) (by decide) (by decide) dec_mov_rbp_rsp
  rw [show rb01.readReg64 .rsp = rsp0 - 8#64 by simp [rb01, r64_write_eq_spc]] at s01
  refine step_bind_c_spc (X86.Entails.trans hB (codeAt_slice_sub_spc (off := 1) (len := 3) (by decide) rfl)) s01 (by sep_perm) ?_
  rw [BitVec.add_assoc, show (1#64 : BitVec 64) + BitVec.ofNat 64 [0x48#8, 0x89#8, 0xe5#8].length = 4#64 from rfl]
  let rb04 := rb01.writeReg64 .rbp (rsp0 - 8#64)
  have s04 := step_push_reg64 (cfg := runCfg) (pc := base + 4#64) (bs := [0x41#8, 0x57#8])
    (src := .r15) (rb := rb04) (hNoExt _) (by decide) (by decide) dec_push_r15
  rw [show rb04.readReg64 .rsp = rsp0 - 8#64 by simp [rb04, rb01, r64_write_eq_spc],
      bv64_sub_sub_spc, show (8#64 : BitVec 64) + 8#64 = 16#64 from rfl,
      show rb04.readReg64 .r15 = rb0.readReg64 .r15 by simp [rb04, rb01, r64_write_eq_spc]] at s04
  refine step_bind_c_spc (X86.Entails.trans hB (codeAt_slice_sub_spc (off := 4) (len := 2) (by decide) rfl)) s04 (by sep_perm) ?_
  rw [BitVec.add_assoc, show (4#64 : BitVec 64) + BitVec.ofNat 64 [0x41#8, 0x57#8].length = 6#64 from rfl]
  let rb06 := rb04.writeReg64 .rsp (rsp0 - 16#64)
  have s06 := step_push_reg64 (cfg := runCfg) (pc := base + 6#64) (bs := [0x41#8, 0x56#8])
    (src := .r14) (rb := rb06) (hNoExt _) (by decide) (by decide) dec_push_r14
  rw [show rb06.readReg64 .rsp = rsp0 - 16#64 by simp [rb06, r64_write_eq_spc],
      bv64_sub_sub_spc, show (16#64 : BitVec 64) + 8#64 = 24#64 from rfl,
      show rb06.readReg64 .r14 = rb0.readReg64 .r14 by simp [rb06, rb04, rb01, r64_write_eq_spc]] at s06
  refine step_bind_c_spc (X86.Entails.trans hB (codeAt_slice_sub_spc (off := 6) (len := 2) (by decide) rfl)) s06 (by sep_perm) ?_
  rw [BitVec.add_assoc, show (6#64 : BitVec 64) + BitVec.ofNat 64 [0x41#8, 0x56#8].length = 8#64 from rfl]
  let rb08 := rb06.writeReg64 .rsp (rsp0 - 24#64)
  have s08 := step_push_reg64 (cfg := runCfg) (pc := base + 8#64) (bs := [0x41#8, 0x55#8])
    (src := .r13) (rb := rb08) (hNoExt _) (by decide) (by decide) dec_push_r13
  rw [show rb08.readReg64 .rsp = rsp0 - 24#64 by simp [rb08, r64_write_eq_spc],
      bv64_sub_sub_spc, show (24#64 : BitVec 64) + 8#64 = 32#64 from rfl,
      show rb08.readReg64 .r13 = rb0.readReg64 .r13 by simp [rb08, rb06, rb04, rb01, r64_write_eq_spc]] at s08
  refine step_bind_c_spc (X86.Entails.trans hB (codeAt_slice_sub_spc (off := 8) (len := 2) (by decide) rfl)) s08 (by sep_perm) ?_
  rw [BitVec.add_assoc, show (8#64 : BitVec 64) + BitVec.ofNat 64 [0x41#8, 0x55#8].length = 0xa#64 from rfl]
  let rb0a := rb08.writeReg64 .rsp (rsp0 - 32#64)
  have s0a := step_push_reg64 (cfg := runCfg) (pc := base + 0xa#64) (bs := [0x41#8, 0x54#8])
    (src := .r12) (rb := rb0a) (hNoExt _) (by decide) (by decide) dec_push_r12
  rw [show rb0a.readReg64 .rsp = rsp0 - 32#64 by simp [rb0a, r64_write_eq_spc],
      bv64_sub_sub_spc, show (32#64 : BitVec 64) + 8#64 = 40#64 from rfl,
      show rb0a.readReg64 .r12 = rb0.readReg64 .r12 by simp [rb0a, rb08, rb06, rb04, rb01, r64_write_eq_spc]] at s0a
  refine step_bind_c_spc (X86.Entails.trans hB (codeAt_slice_sub_spc (off := 0xa) (len := 2) (by decide) rfl)) s0a (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0xa#64 : BitVec 64) + BitVec.ofNat 64 [0x41#8, 0x54#8].length = 0xc#64 from rfl]
  let rb0c := rb0a.writeReg64 .rsp (rsp0 - 40#64)
  have s0c := step_push_reg64 (cfg := runCfg) (pc := base + 0xc#64) (bs := [0x53#8])
    (src := .rbx) (rb := rb0c) (hNoExt _) (by decide) (by decide) dec_push_rbx
  rw [show rb0c.readReg64 .rsp = rsp0 - 40#64 by simp [rb0c, r64_write_eq_spc],
      bv64_sub_sub_spc, show (40#64 : BitVec 64) + 8#64 = 48#64 from rfl,
      show rb0c.readReg64 .rbx = rb0.readReg64 .rbx by simp [rb0c, rb0a, rb08, rb06, rb04, rb01, r64_write_eq_spc]] at s0c
  refine step_bind_c_spc (X86.Entails.trans hB (codeAt_slice_sub_spc (off := 0xc) (len := 1) (by decide) rfl)) s0c (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0xc#64 : BitVec 64) + BitVec.ofNat 64 [0x53#8].length = 0xd#64 from rfl]
  let rb0d := rb0c.writeReg64 .rsp (rsp0 - 48#64)
  have s0d := step_sub_reg64_imm (cfg := runCfg) (pc := base + 0xd#64) (imm := 0x18#64)
    (bs := [0x48#8, 0x83#8, 0xec#8, 0x18#8]) (r := .rsp) (rb := rb0d) (hNoExt _) (by decide) (by decide) dec_sub_rsp_18
  rw [show rb0d.readReg64 .rsp = rsp0 - 48#64 by simp [rb0d, r64_write_eq_spc],
      show rb0d.rflags.df = false by simpa [rb0d, rb0c, rb0a, rb08, rb06, rb04, rb01, rflags_df_writeReg64_spc] using hDf0,
      bv64_sub_sub_spc, show (48#64 : BitVec 64) + 0x18#64 = 72#64 from rfl] at s0d
  generalize hrf : (computeSub .Q64 (rsp0 - 48#64) 0x18#64 false false).2 = rf at s0d
  have hrfDf : rf.df = false := by rw [← hrf]; exact computeSub_df_spc _ _ _ _ _
  refine step_bind_c_spc (X86.Entails.trans hB (codeAt_slice_sub_spc (off := 0xd) (len := 4) (by decide) rfl)) s0d (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0xd#64 : BitVec 64) + BitVec.ofNat 64 [0x48#8, 0x83#8, 0xec#8, 0x18#8].length = 0x11#64 from rfl]
  let rb1 := (rb0d.writeReg64 .rsp (rsp0 - 72#64)).setRFlags rf
  refine reaches_done_spc ?_
  refine X86.pure_sepConj_intro_left rfl ?_
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb1)
  exact X86.pure_sepConj_intro_left
    ⟨by simp [rb1, readReg64_setRFlags, r64_write_eq_spc],
     by simp [rb1, rflags_df_setRFlags_spc, hrfDf]⟩
    (by sep_perm)

private theorem cap_epilogue_14d_ret {runCfg : RunCfg} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {rb1 : X86Regs}
    {rsp0 retAddr sRbp sR15 sR14 sR13 sR12 sRbx : BitVec 64}
    (hReal : codeAtomRealizesSlice printCaptureAtom pl slice = true)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hRsp1 : rb1.readReg64 .rsp = rsp0 - 72#64)
    (hDf1 : rb1.rflags.df = false) :
    let base := pl.atomAddr printCaptureAtom.id
    X86.Reaches runCfg (base + 0x14d#64)
      (X86.codeAt base slice ∗ X86.regsOwn rb1 ∗ X86.retSlot rsp0 retAddr ∗
       X86.ptsToU64 (rsp0 - 8#64) .full sRbp ∗ X86.ptsToU64 (rsp0 - 16#64) .full sR15 ∗
       X86.ptsToU64 (rsp0 - 24#64) .full sR14 ∗ X86.ptsToU64 (rsp0 - 32#64) .full sR13 ∗
       X86.ptsToU64 (rsp0 - 40#64) .full sR12 ∗ X86.ptsToU64 (rsp0 - 48#64) .full sRbx)
      (fun pc' =>
        ⌜pc' = retAddr⌝ ∗
        ∃ₛ rbOut : X86Regs,
          ⌜rbOut.readReg64 .rsp = rsp0 + 8#64 ∧ rbOut.readReg64 .rax = 0#64 ∧
           rbOut.readReg64 .rbx = sRbx ∧ rbOut.readReg64 .rbp = sRbp ∧
           rbOut.readReg64 .r12 = sR12 ∧ rbOut.readReg64 .r13 = sR13 ∧
           rbOut.readReg64 .r14 = sR14 ∧ rbOut.readReg64 .r15 = sR15 ∧
           rbOut.rflags.df = false⌝ ∗
          X86.regsOwn rbOut ∗ X86.retSlot rsp0 retAddr ∗
          X86.ptsToUninit (rsp0 - 8#64) 8 ∗ X86.ptsToUninit (rsp0 - 16#64) 8 ∗
          X86.ptsToUninit (rsp0 - 24#64) 8 ∗ X86.ptsToUninit (rsp0 - 32#64) 8 ∗
          X86.ptsToUninit (rsp0 - 40#64) 8 ∗ X86.ptsToUninit (rsp0 - 48#64) 8) := by
  intro base
  have hB : X86.codeAt base slice ⊢ X86.codeAt (base + 0x14d#64)
      [0x31#8, 0xc0#8, 0x48#8, 0x83#8, 0xc4#8, 0x18#8, 0x5b#8, 0x41#8,
       0x5c#8, 0x41#8, 0x5d#8, 0x41#8, 0x5e#8, 0x41#8, 0x5f#8, 0x5d#8] :=
    codeAt_atom_noReloc_eq hReal cap_sub_14d_15d.1 cap_sub_14d_15d.2.1 cap_sub_14d_15d.2.2
  have hSliceAt : ∀ (d len : Nat) (sub : List (BitVec 8)),
      d + len ≤ 16 → ([0x31#8, 0xc0#8, 0x48#8, 0x83#8, 0xc4#8, 0x18#8, 0x5b#8, 0x41#8,
        0x5c#8, 0x41#8, 0x5d#8, 0x41#8, 0x5e#8, 0x41#8, 0x5f#8, 0x5d#8].drop d).take len = sub →
      X86.codeAt base slice ⊢ X86.codeAt (base + (0x14d#64 + BitVec.ofNat 64 d)) sub := fun d len sub hle heq => by
    rw [← BitVec.add_assoc]; exact X86.Entails.trans hB (codeAt_slice_sub_spc hle heq)
  have s14d := step_xor_reg32_self (cfg := runCfg) (pc := base + 0x14d#64) (bs := [0x31#8, 0xc0#8])
    (r := .rax) (rb := rb1) (hNoExt _) (by decide) (by decide) dec_xor_eax_eax
  rw [hDf1] at s14d
  refine step_bind_exists_pure_c_spc (by simpa [BitVec.add_zero] using hSliceAt 0 2 [0x31#8, 0xc0#8] (by decide) rfl) s14d (by sep_perm) fun rb14f hAg => ?_
  rw [BitVec.add_assoc, show (0x14d#64 : BitVec 64) + BitVec.ofNat 64 [0x31#8, 0xc0#8].length = 0x14f#64 from rfl]
  have hReg : ∀ r, rb14f.readReg64 r = (rb1.writeReg64 .rax 0#64).readReg64 r := fun r => by
    rw [← readReg64_of_agree0 hAg, readReg64_setRFlags]
  have hDf14f : rb14f.rflags.df = false := by
    rw [← rflags_df_of_agree_af hAg, rflags_df_setRFlags_spc, computeLogicFlags_df_spc]
  have s14f := step_add_reg64_imm (cfg := runCfg) (pc := base + 0x14f#64) (imm := 0x18#64)
    (bs := [0x48#8, 0x83#8, 0xc4#8, 0x18#8]) (r := .rsp) (rb := rb14f) (hNoExt _) (by decide) (by decide) dec_add_rsp_18
  rw [hReg .rsp, show (rb1.writeReg64 .rax 0#64).readReg64 .rsp = rsp0 - 72#64 by simp [r64_write_eq_spc, hRsp1],
      hDf14f, show rsp0 - 72#64 + 0x18#64 = rsp0 - 48#64 by bv_omega] at s14f
  generalize hrf : (computeAdd .Q64 (rsp0 - 72#64) 0x18#64 false false).2 = rf at s14f
  have hrfDf : rf.df = false := by rw [← hrf]; exact computeAdd_df_spc _ _ _ _ _
  refine step_bind_c_spc (hSliceAt 2 4 [0x48#8, 0x83#8, 0xc4#8, 0x18#8] (by decide) rfl) s14f (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0x14f#64 : BitVec 64) + BitVec.ofNat 64 [0x48#8, 0x83#8, 0xc4#8, 0x18#8].length = 0x153#64 from rfl]
  let rb53 := (rb14f.writeReg64 .rsp (rsp0 - 48#64)).setRFlags rf
  have s53 := step_pop_reg64 (cfg := runCfg) (pc := base + 0x153#64) (bs := [0x5b#8]) (dst := .rbx) (rb := rb53) (q := .full) (v := sRbx)
    (hNoExt _) (by decide) (by decide) dec_pop_rbx
  dsimp only at s53
  rw [show rb53.readReg64 .rsp = rsp0 - 48#64 by simp [rb53, readReg64_setRFlags, r64_write_eq_spc],
      show rsp0 - 48#64 + 8#64 = rsp0 - 40#64 by bv_omega] at s53
  refine step_bind_c_spc (hSliceAt 6 1 [0x5b#8] (by decide) rfl) s53 (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0x153#64 : BitVec 64) + BitVec.ofNat 64 [0x5b#8].length = 0x154#64 from rfl]
  let rb54 := (rb53.writeReg64 .rsp (rsp0 - 40#64)).writeReg64 .rbx sRbx
  have s54 := step_pop_reg64 (cfg := runCfg) (pc := base + 0x154#64) (bs := [0x41#8, 0x5c#8]) (dst := .r12) (rb := rb54) (q := .full) (v := sR12)
    (hNoExt _) (by decide) (by decide) dec_pop_r12
  dsimp only at s54
  rw [show rb54.readReg64 .rsp = rsp0 - 40#64 by simp [rb54, r64_write_eq_spc],
      show rsp0 - 40#64 + 8#64 = rsp0 - 32#64 by bv_omega] at s54
  refine step_bind_c_spc (hSliceAt 7 2 [0x41#8, 0x5c#8] (by decide) rfl) s54 (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0x154#64 : BitVec 64) + BitVec.ofNat 64 [0x41#8, 0x5c#8].length = 0x156#64 from rfl]
  let rb56 := (rb54.writeReg64 .rsp (rsp0 - 32#64)).writeReg64 .r12 sR12
  have s56 := step_pop_reg64 (cfg := runCfg) (pc := base + 0x156#64) (bs := [0x41#8, 0x5d#8]) (dst := .r13) (rb := rb56) (q := .full) (v := sR13)
    (hNoExt _) (by decide) (by decide) dec_pop_r13
  dsimp only at s56
  rw [show rb56.readReg64 .rsp = rsp0 - 32#64 by simp [rb56, r64_write_eq_spc],
      show rsp0 - 32#64 + 8#64 = rsp0 - 24#64 by bv_omega] at s56
  refine step_bind_c_spc (hSliceAt 9 2 [0x41#8, 0x5d#8] (by decide) rfl) s56 (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0x156#64 : BitVec 64) + BitVec.ofNat 64 [0x41#8, 0x5d#8].length = 0x158#64 from rfl]
  let rb58 := (rb56.writeReg64 .rsp (rsp0 - 24#64)).writeReg64 .r13 sR13
  have s58 := step_pop_reg64 (cfg := runCfg) (pc := base + 0x158#64) (bs := [0x41#8, 0x5e#8]) (dst := .r14) (rb := rb58) (q := .full) (v := sR14)
    (hNoExt _) (by decide) (by decide) dec_pop_r14
  dsimp only at s58
  rw [show rb58.readReg64 .rsp = rsp0 - 24#64 by simp [rb58, r64_write_eq_spc],
      show rsp0 - 24#64 + 8#64 = rsp0 - 16#64 by bv_omega] at s58
  refine step_bind_c_spc (hSliceAt 11 2 [0x41#8, 0x5e#8] (by decide) rfl) s58 (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0x158#64 : BitVec 64) + BitVec.ofNat 64 [0x41#8, 0x5e#8].length = 0x15a#64 from rfl]
  let rb5a := (rb58.writeReg64 .rsp (rsp0 - 16#64)).writeReg64 .r14 sR14
  have s5a := step_pop_reg64 (cfg := runCfg) (pc := base + 0x15a#64) (bs := [0x41#8, 0x5f#8]) (dst := .r15) (rb := rb5a) (q := .full) (v := sR15)
    (hNoExt _) (by decide) (by decide) dec_pop_r15
  dsimp only at s5a
  rw [show rb5a.readReg64 .rsp = rsp0 - 16#64 by simp [rb5a, r64_write_eq_spc],
      show rsp0 - 16#64 + 8#64 = rsp0 - 8#64 by bv_omega] at s5a
  refine step_bind_c_spc (hSliceAt 13 2 [0x41#8, 0x5f#8] (by decide) rfl) s5a (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0x15a#64 : BitVec 64) + BitVec.ofNat 64 [0x41#8, 0x5f#8].length = 0x15c#64 from rfl]
  let rb5c := (rb5a.writeReg64 .rsp (rsp0 - 8#64)).writeReg64 .r15 sR15
  have s5c := step_pop_reg64 (cfg := runCfg) (pc := base + 0x15c#64) (bs := [0x5d#8]) (dst := .rbp) (rb := rb5c) (q := .full) (v := sRbp)
    (hNoExt _) (by decide) (by decide) dec_pop_rbp
  dsimp only at s5c
  rw [show rb5c.readReg64 .rsp = rsp0 - 8#64 by simp [rb5c, r64_write_eq_spc],
      show rsp0 - 8#64 + 8#64 = rsp0 by bv_omega] at s5c
  refine step_bind_c_spc (hSliceAt 15 1 [0x5d#8] (by decide) rfl) s5c (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0x15c#64 : BitVec 64) + BitVec.ofNat 64 [0x5d#8].length = 0x15d#64 from rfl]
  let rb5d := (rb5c.writeReg64 .rsp rsp0).writeReg64 .rbp sRbp
  have s5d := step_ret (cfg := runCfg) (pc := base + 0x15d#64) (rb := rb5d) (retAddr := retAddr) (q := .full) (hNoExt _)
  rw [show rb5d.readReg64 .rsp = rsp0 by simp [rb5d, r64_write_eq_spc]] at s5d
  refine step_bind_c_spc (cap_code15d hReal) s5d (by unfold X86.retSlot; sep_perm) ?_
  let rbOut := rb5d.writeReg64 .rsp (rsp0 + 8#64)
  refine X86.Reaches.bupd_left (bupd_bind_spc
    (X86.Entails.trans (by sep_perm) (bupd_ptsToU64_head_spc (rsp0 - 8#64) sRbp))
    (bupd_bind_spc (X86.Entails.trans (by sep_perm) (bupd_ptsToU64_head_spc (rsp0 - 16#64) sR15))
    (bupd_bind_spc (X86.Entails.trans (by sep_perm) (bupd_ptsToU64_head_spc (rsp0 - 24#64) sR14))
    (bupd_bind_spc (X86.Entails.trans (by sep_perm) (bupd_ptsToU64_head_spc (rsp0 - 32#64) sR13))
    (bupd_bind_spc (X86.Entails.trans (by sep_perm) (bupd_ptsToU64_head_spc (rsp0 - 40#64) sR12))
      (X86.Entails.trans (by sep_perm) (bupd_ptsToU64_head_spc (rsp0 - 48#64) sRbx))))))) ?_
  refine reaches_done_spc ?_
  refine X86.pure_sepConj_intro_left rfl ?_
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rbOut)
  refine X86.pure_sepConj_intro_left
    ⟨by simp [rbOut, r64_write_eq_spc],
     by simp [rbOut, rb5d, rb5c, rb5a, rb58, rb56, rb54, rb53, readReg64_setRFlags, r64_write_eq_spc, hReg .rax],
     by simp [rbOut, rb5d, rb5c, rb5a, rb58, rb56, rb54, r64_write_eq_spc],
     by simp [rbOut, rb5d, r64_write_eq_spc],
     by simp [rbOut, rb5d, rb5c, rb5a, rb58, rb56, r64_write_eq_spc],
     by simp [rbOut, rb5d, rb5c, rb5a, rb58, r64_write_eq_spc],
     by simp [rbOut, rb5d, rb5c, rb5a, r64_write_eq_spc],
     by simp [rbOut, rb5d, rb5c, r64_write_eq_spc],
     by simp [rbOut, rb5d, rb5c, rb5a, rb58, rb56, rb54, rb53, rflags_df_writeReg64_spc, rflags_df_setRFlags_spc, hrfDf]⟩
    ?_
  refine X86.Entails.trans (by unfold X86.retSlot; sep_perm :
    _ ⊢ (X86.regsOwn rbOut ∗ X86.retSlot rsp0 retAddr ∗
         X86.ptsToUninit (rsp0 - 8#64) 8 ∗ X86.ptsToUninit (rsp0 - 16#64) 8 ∗
         X86.ptsToUninit (rsp0 - 24#64) 8 ∗ X86.ptsToUninit (rsp0 - 32#64) 8 ∗
         X86.ptsToUninit (rsp0 - 40#64) 8 ∗ X86.ptsToUninit (rsp0 - 48#64) 8) ∗
         X86.codeAt base slice) (X86.sepConj_elim_left _ _)

public section

/-- Placement-generic proof of `std::io::stdio::print_to_buffer_if_capture_used` on the
    uncaptured fast path (`OUTPUT_CAPTURE_USED = 0`, returning `0#64 = false`, stack budget `96`). -/
theorem printToBufferCaptureUnused_fnSpecAt {runCfg : RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (args0 args1 : BitVec 64) (qCap : Dfrac)
    (hCode : ctx ⊢ CodeAtomLoaded printCaptureAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none) :
    FnSpecAt runCfg (pl.atomAddr printCaptureAtom.id) ctx
      (printCaptureFalseFnSpec args0 args1
        (X86.ptsTo (outputCaptureUsedAddr pl) qCap [0#8]) 96 tls) := by
  let base := pl.atomAddr printCaptureAtom.id
  intro rb0 retAddr cap hAlign0 hDf0 hCap
  dsimp only [printCaptureFalseFnSpec] at hCap ⊢
  rw [Helpers.readCallConvArgs_sysv6]; dsimp only
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (ctx ∗ ⌜rb0.readReg64 .rdi = args0 ∧ rb0.readReg64 .rsi = args1⌝ ∗ _)) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ (X86.Entails.of_eq (X86.pers_dup ctx))) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ hCode)) ?_
  refine X86.Reaches.mono_pre (by sep_perm) ?_
  refine reaches_of_codeAtomLoaded fun slice hReal => ?_
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (⌜rb0.readReg64 .rdi = args0 ∧ rb0.readReg64 .rsi = args1⌝ ∗
         X86.stackBytes (rb0.readReg64 .rsp) cap ∗
         X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv .erased ∗
         X86.regsOwn rb0 ∗ X86.retSlot (rb0.readReg64 .rsp) retAddr ∗
         X86.ptsTo (outputCaptureUsedAddr pl) qCap [0#8])) ?_
  refine X86.reaches_pure_elim fun ⟨_, _⟩ => ?_
  refine reaches_stackBytes_bounds fun _ hCapLe64 => ?_
  let rsp0 := rb0.readReg64 .rsp
  have hCapGe72 : 72 ≤ cap := by omega
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ (X86.Entails.of_eq (stack_split_72_spc rsp0 cap hCapGe72 hCapLe64))) ?_
  have hp1 := cap_prologue_00_11 hReal hNoExt hDf0
  refine step_call_bind_frame_w5 (PFrame := ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv .erased ∗
      X86.retSlot rsp0 retAddr ∗ X86.ptsTo (outputCaptureUsedAddr pl) qCap [0#8] ∗
      X86.ptsToUninit (rsp0 - 72#64) 24 ∗ X86.stackBytes (rsp0 - 72#64) (cap - 72))
    (by sep_perm) hp1 fun rb1 => ?_
  refine X86.Reaches.mono_pre (by sep_perm) ?_
  refine X86.reaches_pure_elim fun ⟨hRsp1, hDf1⟩ => ?_
  -- 0x11..0x18: movzx eax, BYTE PTR [rip + OUTPUT_CAPTURE_USED_0]
  let rCap : RelocSite :=
    { offset := 0x14, kind := .pc32,
      target := .atom rNvNtNtCsiaXzZB6mOEP_3std2io5stdio19OUTPUT_CAPTURE_USED_0AtomId 0, addend := -4 }
  have hPc := codeAt_pc32_bytes hReal (r := rCap) List.mem_cons_self (Or.inl rfl) cap_reloc14_notTls
    (off := 0x11) (len := 7) (by decide) (by decide) cap_pc32_11_ok.1 cap_pc32_11_ok.2 (Or.inl rfl)
  obtain ⟨hwLen, hTgt, hCode11⟩ := hPc
  have hw4 : ∃ b0 b1 b2 b3, (slice.drop 0x14).take 4 = [b0, b1, b2, b3] := by
    match h : (slice.drop 0x14).take 4, hwLen with
    | [b0, b1, b2, b3], _ => exact ⟨b0, b1, b2, b3, rfl⟩
  obtain ⟨b0, b1, b2, b3, hwEq⟩ := hw4
  rw [hwEq] at hTgt hCode11
  have hPre11 : (printCaptureAtom.bytes.drop 0x11).take (0x14 - 0x11) = [0x0f#8, 0xb6#8, 0x05#8] := by decide +kernel
  have hSuf11 : (printCaptureAtom.bytes.drop (0x14 + 4)).take (0x11 + 7 - (0x14 + 4)) = [] := by decide +kernel
  rw [hPre11, hSuf11, List.append_nil, List.cons_append, List.cons_append, List.cons_append, List.nil_append] at hCode11
  have hCapAddr : base + 0x11#64 + BitVec.ofNat 64 ([0x0f#8, 0xb6#8, 0x05#8, b0, b1, b2, b3] : List (BitVec 8)).length +
      (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 = outputCaptureUsedAddr pl := by
    rw [show ([0x0f#8, 0xb6#8, 0x05#8, b0, b1, b2, b3] : List (BitVec 8)).length = 7 from rfl,
        BitVec.add_assoc base 0x11#64 7#64, show (0x11#64 : BitVec 64) + 7#64 = 0x18#64 from rfl]
    simpa [base, rCap, outputCaptureUsedAddr, X86.ObjLink.LinkPlacement.codeTargetBase,
      X86.ObjLink.LinkPlacement.targetBase, X86.ObjLink.LinkPlacement.isUndefWeakTarget] using hTgt
  have s11 := step_movzx_reg32_rip_mem8_w5 (cfg := runCfg) (pc := base + 0x11#64)
    (disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64)
    (bs := [0x0f#8, 0xb6#8, 0x05#8, b0, b1, b2, b3]) (dst := .rax) (rb := rb1) (dq := qCap) (b := 0#8)
    (hNoExt _) (by simp) (by simp) (decode_movzx_eax_rip8_spc b0 b1 b2 b3)
  rw [hCapAddr] at s11
  refine step_bind_c_spc hCode11 s11 (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0x11#64 : BitVec 64) + BitVec.ofNat 64 ([0x0f#8, 0xb6#8, 0x05#8, b0, b1, b2, b3] : List (BitVec 8)).length = 0x18#64 from rfl]
  let rb18 := rb1.writeReg64 .rax 0#64
  have hB18 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x18#64)
      [0x84#8, 0xc0#8, 0x0f#8, 0x84#8, 0x2d#8, 0x01#8, 0x00#8, 0x00#8] :=
    codeAt_atom_noReloc_eq hReal cap_sub_18_20.1 cap_sub_18_20.2.1 cap_sub_18_20.2.2
  have s18 := step_test_reg8_reg8 (cfg := runCfg) (pc := base + 0x18#64) (bs := [0x84#8, 0xc0#8])
    (r1 := .al) (r2 := .al) (rb := rb18) (hNoExt _) (by decide) (by decide) dec_test_al_al
  rw [show rb18.readReg8 .al = 0#8 by
        change (rb18.readReg64 .rax).extractLsb' 0 8 = 0#8
        rw [show rb18.readReg64 .rax = 0#64 from readReg64_writeReg64_self _ _ _]; rfl,
      show rb18.rflags.df = false by simpa [rb18, rflags_df_writeReg64_spc] using hDf1] at s18
  refine step_bind_exists_pure_c_spc (X86.Entails.trans hB18 (by
    have h0 := codeAt_slice_sub_spc (base := base + 0x18#64) (full := [0x84#8, 0xc0#8, 0x0f#8, 0x84#8, 0x2d#8, 0x01#8, 0x00#8, 0x00#8]) (off := 0) (len := 2) (by decide) rfl
    simpa [BitVec.add_zero] using h0)) s18 (by sep_perm) fun rb1a hAg1a => ?_
  rw [BitVec.add_assoc, show (0x18#64 : BitVec 64) + BitVec.ofNat 64 [0x84#8, 0xc0#8].length = 0x1a#64 from rfl]
  have hZf1a : rb1a.rflags.zf = true := by
    rw [← rflags_zf_of_agree_af_lsd hAg1a]; simp [X86Regs.setRFlags, computeLogicFlags]
  have hDf1a : rb1a.rflags.df = false := by
    rw [← rflags_df_of_agree_af_lsd hAg1a]; simp [X86Regs.setRFlags, computeLogicFlags]
  have hRsp1a : rb1a.readReg64 .rsp = rsp0 - 72#64 := by
    rw [← readReg64_of_agree0_lsd hAg1a, readReg64_setRFlags]; simp [rb18, rsp0, r64_write_eq_spc, hRsp1]
  have s1a := step_jcc_rel (cfg := runCfg) (pc := base + 0x1a#64) (cc := .e) (disp := 0x12d#64)
    (bs := [0x0f#8, 0x84#8, 0x2d#8, 0x01#8, 0x00#8, 0x00#8]) (rb := rb1a)
    (hNoExt _) (by decide) (by decide) dec_je_12d
  rw [show evalCond .e rb1a.rflags = true by simp [evalCond, hZf1a], ite_eq_left rfl,
      BitVec.add_assoc base 0x1a#64 _, BitVec.add_assoc base _ 0x12d#64,
      show (0x1a#64 : BitVec 64) + BitVec.ofNat 64 [0x0f#8, 0x84#8, 0x2d#8, 0x01#8, 0x00#8, 0x00#8].length + 0x12d#64 = 0x14d#64 from rfl] at s1a
  refine step_bind_c_spc (X86.Entails.trans hB18 (by
    have h2 := codeAt_slice_sub_spc (base := base + 0x18#64) (full := [0x84#8, 0xc0#8, 0x0f#8, 0x84#8, 0x2d#8, 0x01#8, 0x00#8, 0x00#8]) (off := 2) (len := 6) (by decide) rfl
    rw [BitVec.add_assoc, show (0x18#64 : BitVec 64) + BitVec.ofNat 64 2 = 0x1a#64 from rfl] at h2; exact h2)) s1a (by sep_perm) ?_
  have hp2 := cap_epilogue_14d_ret (retAddr := retAddr)
    (sRbp := rb0.readReg64 .rbp) (sR15 := rb0.readReg64 .r15) (sR14 := rb0.readReg64 .r14)
    (sR13 := rb0.readReg64 .r13) (sR12 := rb0.readReg64 .r12) (sRbx := rb0.readReg64 .rbx)
    hReal hNoExt hRsp1a hDf1a
  refine step_call_bind_frame_w5 (PFrame := ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv .erased ∗
      X86.ptsTo (outputCaptureUsedAddr pl) qCap [0#8] ∗
      X86.ptsToUninit (rsp0 - 72#64) 24 ∗ X86.stackBytes (rsp0 - 72#64) (cap - 72))
    (by sep_perm) hp2 fun rbOut => ?_
  refine X86.Reaches.mono_pre (by sep_perm) ?_
  refine X86.reaches_pure_elim fun ⟨hRspOut, hRaxOut, hRbxOut, hRbpOut, hR12Out, hR13Out, hR14Out, hR15Out, hDfOut⟩ => ?_
  have hPres : SysvPreserved sysv6Cc rb0 rbOut :=
    sysvPreserved_of_same_calleeSaved hRspOut (by rw [hDfOut, hDf0])
      hRbxOut hRbpOut hR12Out hR13Out hR14Out hR15Out
  refine reaches_done_spc ?_
  refine X86.pure_sepConj_intro_left rfl ?_
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rbOut)
  refine X86.pure_sepConj_intro_left hPres ?_
  rw [Helpers.readCallConvRets_sysv6]
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ ((X86.ptsToUninit (rsp0 - 8#64) 8 ∗ X86.ptsToUninit (rsp0 - 16#64) 8 ∗
          X86.ptsToUninit (rsp0 - 24#64) 8 ∗ X86.ptsToUninit (rsp0 - 32#64) 8 ∗
          X86.ptsToUninit (rsp0 - 40#64) 8 ∗ X86.ptsToUninit (rsp0 - 48#64) 8 ∗
          X86.ptsToUninit (rsp0 - 72#64) 24 ∗ X86.stackBytes (rsp0 - 72#64) (cap - 72)) ∗
         (X86.regsOwn rbOut ∗ X86.retSlot rsp0 retAddr ∗
          X86.ptsTo (outputCaptureUsedAddr pl) qCap [0#8]) ∗
         (ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv .erased))) ?_
  rw [← stack_split_72_spc rsp0 cap hCapGe72 hCapLe64]
  refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_elim_left _ _)) ?_
  refine X86.Entails.trans (X86.pure_sepConj_intro_left
    (φ := [Val.int .w64 (rbOut.readReg64 .rax)] = [Val.int .w64 0#64]) (by rw [hRaxOut]) X86.Entails.rfl) ?_
  sep_perm

end -- public section

-- ═════════════════════════════════════════════════════════════════════════════
-- 3. `(&Stdout as io::Write)::write_fmt` Uncontended Fast Path
-- ═════════════════════════════════════════════════════════════════════════════

private theorem wf_relocs_sorted_eq :
    sortRelocsByOffset stdoutRefWriteFmtAtom.relocs = stdoutRefWriteFmtAtom.relocs := by decide +kernel

private theorem wf_reloc_b9_notTls :
    notTlsPaired stdoutRefWriteFmtAtom.relocs
      { offset := 0xb9, kind := .pc32, target := .atom stdoutLockFmtVtableAtom.id 0, addend := -4 } := by
  intro r' hr'; revert r' hr'; decide

private theorem wf_reloc_c9 {pl : LinkPlacement} {slice : List (BitVec 8)}
    (hReal : codeAtomRealizesSlice stdoutRefWriteFmtAtom pl slice = true) :
    let base := pl.atomAddr stdoutRefWriteFmtAtom.id
    let rC9 : RelocSite := { offset := 0xc9, kind := .gotpcrel, target := .sym coreFmtWriteSym false, addend := -4 }
    (slice.drop 0xc6).take 1 = [0xd9#8] ∧
    ∃ s1 s2 s3 s4 s5 s6,
      (slice.drop 0xc7).take 6 = [s1, s2, s3, s4, s5, s6] ∧
      checkGotWindow6 rC9.kind (base + BitVec.ofNat 64 rC9.offset)
        (pl.codeTargetBase rC9.target) (pl.gotSlot rC9.target) rC9.addend
        0xff#8 0x15#8 s1 s2 s3 s4 s5 s6 = true := by
  have hBytes : codeAtomRealizesBytes pl (pl.atomAddr stdoutRefWriteFmtAtom.id) 0
      stdoutRefWriteFmtAtom.bytes slice stdoutRefWriteFmtAtom.relocs = true := by
    unfold codeAtomRealizesSlice at hReal
    rw [wf_relocs_sorted_eq] at hReal
    simp only [Bool.and_eq_true] at hReal; exact hReal.2
  have h1 := codeAtomRealizesBytes_peel_tlsgd_spc hBytes rfl
  have h2 := codeAtomRealizesBytes_peel_pc32_spc h1 (by decide) (by decide) (by decide) (by decide)
  have h3 := codeAtomRealizesBytes_peel_pc32_spc h2 (by decide) (by decide) (by decide) (by decide)
  have h4 := codeAtomRealizesBytes_peel_pc32_spc h3 (by decide) (by decide) (by decide) (by decide)
  simp only [List.drop_drop] at h4
  have hGot := codeAtomRealizesBytes_got7_head_spc h4 rfl (by decide) (by decide)
    (a0 := 0xd9#8) (a2 := 0x15#8) (Or.inl rfl) (by decide +kernel)
  dsimp only [relocWidth] at hGot
  simp only [List.drop_drop] at hGot
  exact hGot

private theorem wf_sub_00_1b :
    sliceHasNoReloc stdoutRefWriteFmtAtom.relocs 0 0x1b = true ∧
    0x1b ≤ stdoutRefWriteFmtAtom.bytes.length ∧
    (stdoutRefWriteFmtAtom.bytes.drop 0).take 0x1b =
      [0x55#8, 0x48#8, 0x89#8, 0xe5#8, 0x41#8, 0x57#8, 0x41#8, 0x56#8, 0x41#8, 0x54#8,
       0x53#8, 0x48#8, 0x83#8, 0xec#8, 0x30#8, 0x48#8, 0x89#8, 0xd3#8, 0x49#8, 0x89#8,
       0xf6#8, 0x48#8, 0x8b#8, 0x07#8, 0x4c#8, 0x8b#8, 0x38#8] := by decide +kernel

private theorem wf_sub_2b_3b :
    sliceHasNoReloc stdoutRefWriteFmtAtom.relocs 0x2b 0x10 = true ∧
    0x2b + 0x10 ≤ stdoutRefWriteFmtAtom.bytes.length ∧
    (stdoutRefWriteFmtAtom.bytes.drop 0x2b).take 0x10 =
      [0x4c#8, 0x8b#8, 0x20#8, 0x4d#8, 0x85#8, 0xe4#8, 0x74#8, 0x1d#8,
       0x49#8, 0x8b#8, 0x07#8, 0x49#8, 0x39#8, 0xc4#8, 0x75#8, 0x49#8] := by decide +kernel

private theorem wf_sub_84_b6 :
    sliceHasNoReloc stdoutRefWriteFmtAtom.relocs 0x84 0x32 = true ∧
    0x84 + 0x32 ≤ stdoutRefWriteFmtAtom.bytes.length ∧
    (stdoutRefWriteFmtAtom.bytes.drop 0x84).take 0x32 =
      [0xb9#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8, 0x31#8, 0xc0#8, 0xf0#8, 0x41#8, 0x0f#8,
       0xb1#8, 0x4f#8, 0x08#8, 0x0f#8, 0x85#8, 0xc7#8, 0x00#8, 0x00#8, 0x00#8, 0x4d#8,
       0x89#8, 0x27#8, 0x41#8, 0xc7#8, 0x47#8, 0x0c#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8,
       0x4c#8, 0x89#8, 0x7d#8, 0xd8#8, 0x48#8, 0x8d#8, 0x45#8, 0xd8#8, 0x48#8, 0x89#8,
       0x45#8, 0xc8#8, 0x48#8, 0xc7#8, 0x45#8, 0xd0#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8] := by decide +kernel

private theorem wf_sub_bd_c6 :
    sliceHasNoReloc stdoutRefWriteFmtAtom.relocs 0xbd 9 = true ∧
    0xbd + 9 ≤ stdoutRefWriteFmtAtom.bytes.length ∧
    (stdoutRefWriteFmtAtom.bytes.drop 0xbd).take 9 =
      [0x48#8, 0x8d#8, 0x7d#8, 0xc8#8, 0x4c#8, 0x89#8, 0xf2#8, 0x48#8, 0x89#8] := by decide +kernel

private theorem wf_sub_cd_d7 :
    sliceHasNoReloc stdoutRefWriteFmtAtom.relocs 0xcd 10 = true ∧
    0xcd + 10 ≤ stdoutRefWriteFmtAtom.bytes.length ∧
    (stdoutRefWriteFmtAtom.bytes.drop 0xcd).take 10 =
      [0x89#8, 0xc1#8, 0x48#8, 0x8b#8, 0x45#8, 0xd0#8, 0x84#8, 0xc9#8, 0x74#8, 0x14#8] := by decide +kernel

private theorem wf_sub_eb_f0 :
    sliceHasNoReloc stdoutRefWriteFmtAtom.relocs 0xeb 5 = true ∧
    0xeb + 5 ≤ stdoutRefWriteFmtAtom.bytes.length ∧
    (stdoutRefWriteFmtAtom.bytes.drop 0xeb).take 5 =
      [0x48#8, 0x85#8, 0xc0#8, 0x74#8, 0x27#8] := by decide +kernel

private theorem wf_sub_117_140 :
    sliceHasNoReloc stdoutRefWriteFmtAtom.relocs 0x117 0x29 = true ∧
    0x117 + 0x29 ≤ stdoutRefWriteFmtAtom.bytes.length ∧
    (stdoutRefWriteFmtAtom.bytes.drop 0x117).take 0x29 =
      [0x31#8, 0xc0#8, 0x48#8, 0x8b#8, 0x75#8, 0xd8#8, 0xff#8, 0x4e#8, 0x0c#8, 0x75#8,
       0x11#8, 0x48#8, 0xc7#8, 0x06#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x31#8, 0xc9#8,
       0x87#8, 0x4e#8, 0x08#8, 0x83#8, 0xf9#8, 0x02#8, 0x74#8, 0x55#8, 0x48#8, 0x83#8,
       0xc4#8, 0x30#8, 0x5b#8, 0x41#8, 0x5c#8, 0x41#8, 0x5e#8, 0x41#8, 0x5f#8, 0x5d#8,
       0xc3#8] := by decide +kernel

private theorem wf_pc32_b6_ok :
    0xb6 + 7 ≤ stdoutRefWriteFmtAtom.bytes.length ∧
    sliceHasNoReloc stdoutRefWriteFmtAtom.relocs 0xb6 (0xb9 - 0xb6) = true ∧
    { offset := 0xb9, kind := .pc32, target := .atom stdoutLockFmtVtableAtom.id 0, addend := -4 } ∈ stdoutRefWriteFmtAtom.relocs ∧
    (stdoutRefWriteFmtAtom.bytes.drop 0xb6).take (0xb9 - 0xb6) = [0x48#8, 0x8d#8, 0x35#8] ∧
    (stdoutRefWriteFmtAtom.bytes.drop (0xb9 + 4)).take (0xb6 + 7 - (0xb9 + 4)) = [] := by decide +kernel

private theorem wf_code_c4 {pl : LinkPlacement} {slice : List (BitVec 8)}
    (hReal : codeAtomRealizesSlice stdoutRefWriteFmtAtom pl slice = true) :
    X86.codeAt (pl.atomAddr stdoutRefWriteFmtAtom.id) slice ⊢
      X86.codeAt (pl.atomAddr stdoutRefWriteFmtAtom.id + 0xc4#64) [0x48#8, 0x89#8, 0xd9#8] := by
  have hB : X86.codeAt (pl.atomAddr stdoutRefWriteFmtAtom.id) slice ⊢
      X86.codeAt (pl.atomAddr stdoutRefWriteFmtAtom.id + 0xbd#64)
        [0x48#8, 0x8d#8, 0x7d#8, 0xc8#8, 0x4c#8, 0x89#8, 0xf2#8, 0x48#8, 0x89#8] :=
    codeAt_atom_noReloc_eq hReal wf_sub_bd_c6.1 wf_sub_bd_c6.2.1 wf_sub_bd_c6.2.2
  have h1 : X86.codeAt (pl.atomAddr stdoutRefWriteFmtAtom.id) slice ⊢
      X86.codeAt (pl.atomAddr stdoutRefWriteFmtAtom.id + 0xc4#64) [0x48#8, 0x89#8] := by
    refine X86.Entails.trans hB ?_
    have hSub := codeAt_slice_sub_spc (base := pl.atomAddr stdoutRefWriteFmtAtom.id + 0xbd#64)
      (full := [0x48#8, 0x8d#8, 0x7d#8, 0xc8#8, 0x4c#8, 0x89#8, 0xf2#8, 0x48#8, 0x89#8])
      (off := 7) (len := 2) (by decide) rfl
    rw [BitVec.add_assoc, show (0xbd#64 : BitVec 64) + 7#64 = 0xc4#64 from rfl] at hSub
    exact hSub
  have h2 : X86.codeAt (pl.atomAddr stdoutRefWriteFmtAtom.id) slice ⊢
      X86.codeAt (pl.atomAddr stdoutRefWriteFmtAtom.id + 0xc6#64) [0xd9#8] := by
    have hSub := codeAt_atom_subslice hReal (off := 0xc6) (len := 1) (by decide +kernel)
    rw [(wf_reloc_c9 hReal).1] at hSub; exact hSub
  have hCat : X86.codeAt (pl.atomAddr stdoutRefWriteFmtAtom.id + 0xc4#64) [0x48#8, 0x89#8, 0xd9#8] =
      (X86.codeAt (pl.atomAddr stdoutRefWriteFmtAtom.id + 0xc4#64) [0x48#8, 0x89#8] ∗
       X86.codeAt (pl.atomAddr stdoutRefWriteFmtAtom.id + 0xc6#64) [0xd9#8]) := by
    have h := X86.codeAt_append (addr := pl.atomAddr stdoutRefWriteFmtAtom.id + 0xc4#64)
      (bs1 := [0x48#8, 0x89#8]) (bs2 := [0xd9#8]) (by decide)
    rw [BitVec.add_assoc, show (0xc4#64 : BitVec 64) + BitVec.ofNat 64 [0x48#8, 0x89#8].length = 0xc6#64 from rfl] at h
    exact h
  rw [hCat]
  refine X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup _)) ?_
  exact X86.sepConj_mono h1 h2

private theorem dec_sub_rsp_30 : X86.decode [0x48#8, 0x83#8, 0xec#8, 0x30#8] = some (.alu .sub .Q64 (.reg .rsp) (.imm 0x30#64), 4) := by decide
private theorem dec_mov_rbx_rdx : X86.decode [0x48#8, 0x89#8, 0xd3#8] = some (.mov .Q64 (.reg .rbx) (.reg .rdx), 3) := by decide
private theorem dec_mov_r14_rsi : X86.decode [0x49#8, 0x89#8, 0xf6#8] = some (.mov .Q64 (.reg .r14) (.reg .rsi), 3) := by decide
private theorem dec_mov_rax_rdi0 : X86.decode [0x48#8, 0x8b#8, 0x07#8] = some (.mov .Q64 (.reg .rax) (.mem (baseDispAddr .rdi 0#64)), 3) := by decide
private theorem dec_mov_r15_rax0 : X86.decode [0x4c#8, 0x8b#8, 0x38#8] = some (.mov .Q64 (.reg .r15) (.mem (baseDispAddr .rax 0#64)), 3) := by decide
private theorem dec_mov_r12_rax0 : X86.decode [0x4c#8, 0x8b#8, 0x20#8] = some (.mov .Q64 (.reg .r12) (.mem (baseDispAddr .rax 0#64)), 3) := by decide
private theorem dec_test_r12_r12 : X86.decode [0x4d#8, 0x85#8, 0xe4#8] = some (.test .Q64 (.reg .r12) (.reg .r12), 3) := by decide
private theorem dec_je_1d : X86.decode [0x74#8, 0x1d#8] = some (.jccRel .e 0x1d#64, 2) := by decide
private theorem dec_mov_rax_r150 : X86.decode [0x49#8, 0x8b#8, 0x07#8] = some (.mov .Q64 (.reg .rax) (.mem (baseDispAddr .r15 0#64)), 3) := by decide
private theorem dec_cmp_r12_rax : X86.decode [0x49#8, 0x39#8, 0xc4#8] = some (.alu .cmp .Q64 (.reg .r12) (.reg .rax), 3) := by decide
private theorem dec_jne_49 : X86.decode [0x75#8, 0x49#8] = some (.jccRel .ne 0x49#64, 2) := by decide
private theorem dec_mov_ecx_1 : X86.decode [0xb9#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8] = some (.mov .D32 (.reg .rcx) (.imm 1#64), 5) := by decide
private theorem dec_cmpxchg_r15_8 : X86.decode [0xf0#8, 0x41#8, 0x0f#8, 0xb1#8, 0x4f#8, 0x08#8] = some (.lockCmpxchg .D32 (baseDispAddr .r15 8#64) (.reg .rcx), 6) := by decide
private theorem dec_jne_c7 : X86.decode [0x0f#8, 0x85#8, 0xc7#8, 0x00#8, 0x00#8, 0x00#8] = some (.jccRel .ne 0xc7#64, 6) := by decide
private theorem dec_mov_r150_r12 : X86.decode [0x4d#8, 0x89#8, 0x27#8] = some (.mov .Q64 (.mem (baseDispAddr .r15 0#64)) (.reg .r12), 3) := by decide
private theorem dec_mov_r15c_1 : X86.decode [0x41#8, 0xc7#8, 0x47#8, 0x0c#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8] = some (.mov .D32 (.mem (baseDispAddr .r15 0xc#64)) (.imm 1#64), 8) := by decide
private theorem dec_mov_rbp28_r15 : X86.decode [0x4c#8, 0x89#8, 0x7d#8, 0xd8#8] = some (.mov .Q64 (.mem (baseDispAddr .rbp 0xffffffffffffffd8#64)) (.reg .r15), 4) := by decide
private theorem dec_lea_rax_rbp28 : X86.decode [0x48#8, 0x8d#8, 0x45#8, 0xd8#8] = some (.lea .Q64 .rax (baseDispAddr .rbp 0xffffffffffffffd8#64), 4) := by decide
private theorem dec_mov_rbp38_rax : X86.decode [0x48#8, 0x89#8, 0x45#8, 0xc8#8] = some (.mov .Q64 (.mem (baseDispAddr .rbp 0xffffffffffffffc8#64)) (.reg .rax), 4) := by decide
private theorem dec_mov_rbp30_0 : X86.decode [0x48#8, 0xc7#8, 0x45#8, 0xd0#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8] = some (.mov .Q64 (.mem (baseDispAddrDh .rbp 0xffffffffffffffd0#64)) (.imm 0#64), 8) := by decide
private theorem dec_lea_rdi_rbp38 : X86.decode [0x48#8, 0x8d#8, 0x7d#8, 0xc8#8] = some (.lea .Q64 .rdi (baseDispAddr .rbp 0xffffffffffffffc8#64), 4) := by decide
private theorem dec_mov_rdx_r14 : X86.decode [0x4c#8, 0x89#8, 0xf2#8] = some (.mov .Q64 (.reg .rdx) (.reg .r14), 3) := by decide
private theorem dec_mov_rcx_rbx : X86.decode [0x48#8, 0x89#8, 0xd9#8] = some (.mov .Q64 (.reg .rcx) (.reg .rbx), 3) := by decide
private theorem dec_mov_ecx_eax : X86.decode [0x89#8, 0xc1#8] = some (.mov .D32 (.reg .rcx) (.reg .rax), 2) := by decide
private theorem dec_mov_rax_rbp30 : X86.decode [0x48#8, 0x8b#8, 0x45#8, 0xd0#8] = some (.mov .Q64 (.reg .rax) (.mem (baseDispAddr .rbp 0xffffffffffffffd0#64)), 4) := by decide
private theorem dec_test_cl_cl : X86.decode [0x84#8, 0xc9#8] = some (.test .B8 (.reg8 .cl) (.reg8 .cl), 2) := by decide
private theorem dec_je_14 : X86.decode [0x74#8, 0x14#8] = some (.jccRel .e 0x14#64, 2) := by decide
private theorem dec_test_rax_rax : X86.decode [0x48#8, 0x85#8, 0xc0#8] = some (.test .Q64 (.reg .rax) (.reg .rax), 3) := by decide
private theorem dec_je_27 : X86.decode [0x74#8, 0x27#8] = some (.jccRel .e 0x27#64, 2) := by decide
private theorem dec_mov_rsi_rbp28 : X86.decode [0x48#8, 0x8b#8, 0x75#8, 0xd8#8] = some (.mov .Q64 (.reg .rsi) (.mem (baseDispAddr .rbp 0xffffffffffffffd8#64)), 4) := by decide
private theorem dec_dec_rsic : X86.decode [0xff#8, 0x4e#8, 0x0c#8] = some (.unary .dec .D32 (.mem (baseDispAddr .rsi 0xc#64)), 3) := by decide
private theorem dec_jne_11 : X86.decode [0x75#8, 0x11#8] = some (.jccRel .ne 0x11#64, 2) := by decide
private theorem dec_mov_rsi0_0 : X86.decode [0x48#8, 0xc7#8, 0x06#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8] = some (.mov .Q64 (.mem (baseDispAddr .rsi 0#64)) (.imm 0#64), 7) := by decide
private theorem dec_xor_ecx_ecx : X86.decode [0x31#8, 0xc9#8] = some (.alu .xor .D32 (.reg .rcx) (.reg .rcx), 2) := by decide
private theorem dec_xchg_rsi8_ecx : X86.decode [0x87#8, 0x4e#8, 0x08#8] = some (.xchgMem .D32 (baseDispAddr .rsi 8#64) (.reg .rcx), 3) := by decide
private theorem dec_cmp_ecx_2 : X86.decode [0x83#8, 0xf9#8, 0x02#8] = some (.alu .cmp .D32 (.reg .rcx) (.imm 2#64), 3) := by decide
private theorem dec_je_55 : X86.decode [0x74#8, 0x55#8] = some (.jccRel .e 0x55#64, 2) := by decide
private theorem dec_add_rsp_30 : X86.decode [0x48#8, 0x83#8, 0xc4#8, 0x30#8] = some (.alu .add .Q64 (.reg .rsp) (.imm 0x30#64), 4) := by decide

private theorem decode_lea_rsi_rip_spc (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x48#8, 0x8d#8, 0x35#8, b0, b1, b2, b3] =
      some (.lea .Q64 .rsi { ripRel := true, disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 }, 7) := by
  rfl

private theorem stack_split_88_wf_spc (rsp0 : BitVec 64) (cap : Nat)
    (hGe : 88 ≤ cap) (hLe64 : cap ≤ 2 ^ 64) :
    X86.stackBytes rsp0 cap =
      (X86.ptsToUninit (rsp0 - 8#64) 8 ∗ X86.ptsToUninit (rsp0 - 16#64) 8 ∗
       X86.ptsToUninit (rsp0 - 24#64) 8 ∗ X86.ptsToUninit (rsp0 - 32#64) 8 ∗
       X86.ptsToUninit (rsp0 - 40#64) 8 ∗ X86.ptsToUninit (rsp0 - 48#64) 8 ∗
       X86.ptsToUninit (rsp0 - 56#64) 8 ∗ X86.ptsToUninit (rsp0 - 64#64) 8 ∗
       X86.ptsToUninit (rsp0 - 88#64) 24 ∗ X86.stackBytes (rsp0 - 88#64) (cap - 88)) := by
  rw [X86.stackBytes_split_eq (rsp := rsp0) (cap := cap) (frame := 88) hGe hLe64]
  have h1 := X86.ptsToUninit_add (addr := rsp0 - 88#64) (n := 24) (m := 64) (by decide)
  have h2 := X86.ptsToUninit_add (addr := rsp0 - 64#64) (n := 8) (m := 56) (by decide)
  have h3 := X86.ptsToUninit_add (addr := rsp0 - 56#64) (n := 8) (m := 48) (by decide)
  have h4 := X86.ptsToUninit_add (addr := rsp0 - 48#64) (n := 8) (m := 40) (by decide)
  have h5 := X86.ptsToUninit_add (addr := rsp0 - 40#64) (n := 8) (m := 32) (by decide)
  have h6 := X86.ptsToUninit_add (addr := rsp0 - 32#64) (n := 8) (m := 24) (by decide)
  have h7 := X86.ptsToUninit_add (addr := rsp0 - 24#64) (n := 8) (m := 16) (by decide)
  have h8 := X86.ptsToUninit_add (addr := rsp0 - 16#64) (n := 8) (m := 8) (by decide)
  rw [show rsp0 - 88#64 + 24#64 = rsp0 - 64#64 by bv_omega] at h1
  rw [show rsp0 - 64#64 + 8#64 = rsp0 - 56#64 by bv_omega] at h2
  rw [show rsp0 - 56#64 + 8#64 = rsp0 - 48#64 by bv_omega] at h3
  rw [show rsp0 - 48#64 + 8#64 = rsp0 - 40#64 by bv_omega] at h4
  rw [show rsp0 - 40#64 + 8#64 = rsp0 - 32#64 by bv_omega] at h5
  rw [show rsp0 - 32#64 + 8#64 = rsp0 - 24#64 by bv_omega] at h6
  rw [show rsp0 - 24#64 + 8#64 = rsp0 - 16#64 by bv_omega] at h7
  rw [show rsp0 - 16#64 + 8#64 = rsp0 - 8#64 by bv_omega] at h8
  rw [h1, h2, h3, h4, h5, h6, h7, h8]
  exact X86.Entails.antisymm (by sep_perm) (by sep_perm)

private theorem bv64_rbp_disp_spc (rsp0 : BitVec 64) :
    (rsp0 - 8#64) + 0xffffffffffffffd8#64 = rsp0 - 48#64 ∧
    (rsp0 - 8#64) + 0xffffffffffffffd0#64 = rsp0 - 56#64 ∧
    (rsp0 - 8#64) + 0xffffffffffffffc8#64 = rsp0 - 64#64 := by
  exact ⟨by bv_omega, by bv_omega, by bv_omega⟩

private theorem wf_part1_00_1b {runCfg : RunCfg} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {rb0 : X86Regs}
    {stdoutRefPtr stdoutHandlePtr stdoutGlobal args0 args1 : BitVec 64}
    (hReal : codeAtomRealizesSlice stdoutRefWriteFmtAtom pl slice = true)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hRdi : rb0.readReg64 .rdi = stdoutRefPtr)
    (hRsi : rb0.readReg64 .rsi = args0)
    (hRdx : rb0.readReg64 .rdx = args1)
    (hDf0 : rb0.rflags.df = false) :
    let base := pl.atomAddr stdoutRefWriteFmtAtom.id
    let rsp0 := rb0.readReg64 .rsp
    X86.Reaches runCfg base
      (X86.codeAt base slice ∗ X86.regsOwn rb0 ∗
       X86.ptsToU64 stdoutRefPtr .full stdoutHandlePtr ∗
       X86.ptsToU64 stdoutHandlePtr .full stdoutGlobal ∗
       X86.ptsToUninit (rsp0 - 8#64) 8 ∗ X86.ptsToUninit (rsp0 - 16#64) 8 ∗
       X86.ptsToUninit (rsp0 - 24#64) 8 ∗ X86.ptsToUninit (rsp0 - 32#64) 8 ∗
       X86.ptsToUninit (rsp0 - 40#64) 8)
      (fun pc' =>
        ⌜pc' = base + 0x1b#64⌝ ∗
        ∃ₛ rb1 : X86Regs,
          ⌜rb1.readReg64 .rsp = rsp0 - 88#64 ∧ rb1.readReg64 .rbp = rsp0 - 8#64 ∧
           rb1.readReg64 .rbx = args1 ∧ rb1.readReg64 .r14 = args0 ∧
           rb1.readReg64 .r15 = stdoutGlobal ∧ rb1.readReg64 .r13 = rb0.readReg64 .r13 ∧
           rb1.rflags.df = false⌝ ∗
          X86.codeAt base slice ∗ X86.regsOwn rb1 ∗
          X86.ptsToU64 stdoutRefPtr .full stdoutHandlePtr ∗
          X86.ptsToU64 stdoutHandlePtr .full stdoutGlobal ∗
          X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
          X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r15) ∗
          X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .r14) ∗
          X86.ptsToU64 (rsp0 - 32#64) .full (rb0.readReg64 .r12) ∗
          X86.ptsToU64 (rsp0 - 40#64) .full (rb0.readReg64 .rbx)) := by
  intro base rsp0
  have hB : X86.codeAt base slice ⊢ X86.codeAt base
      [0x55#8, 0x48#8, 0x89#8, 0xe5#8, 0x41#8, 0x57#8, 0x41#8, 0x56#8, 0x41#8, 0x54#8,
       0x53#8, 0x48#8, 0x83#8, 0xec#8, 0x30#8, 0x48#8, 0x89#8, 0xd3#8, 0x49#8, 0x89#8,
       0xf6#8, 0x48#8, 0x8b#8, 0x07#8, 0x4c#8, 0x8b#8, 0x38#8] := by
    simpa [BitVec.add_zero] using codeAt_atom_noReloc_eq hReal wf_sub_00_1b.1 wf_sub_00_1b.2.1 wf_sub_00_1b.2.2
  have hAt : ∀ (off len : Nat) (sub : List (BitVec 8)), off + len ≤ 27 →
      ([0x55#8, 0x48#8, 0x89#8, 0xe5#8, 0x41#8, 0x57#8, 0x41#8, 0x56#8, 0x41#8, 0x54#8,
        0x53#8, 0x48#8, 0x83#8, 0xec#8, 0x30#8, 0x48#8, 0x89#8, 0xd3#8, 0x49#8, 0x89#8,
        0xf6#8, 0x48#8, 0x8b#8, 0x07#8, 0x4c#8, 0x8b#8, 0x38#8].drop off).take len = sub →
      X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 off) sub := fun off len sub hle heq =>
    X86.Entails.trans hB (codeAt_slice_sub_spc hle heq)
  have s00 := step_push_reg64 (cfg := runCfg) (pc := base) (bs := [0x55#8]) (src := .rbp) (rb := rb0) (hNoExt _) (by decide) (by decide) dec_push_rbp
  refine step_bind_c_spc (by simpa [BitVec.add_zero] using hAt 0 1 [0x55#8] (by decide) rfl) s00 (by sep_perm) ?_
  let rb01 := rb0.writeReg64 .rsp (rsp0 - 8#64)
  have s01 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 1#64) (bs := [0x48#8, 0x89#8, 0xe5#8]) (dst := .rbp) (src := .rsp) (rb := rb01) (hNoExt _) (by decide) (by decide) dec_mov_rbp_rsp
  rw [show rb01.readReg64 .rsp = rsp0 - 8#64 by simp [rb01, r64_write_eq_spc]] at s01
  refine step_bind_c_spc (hAt 1 3 [0x48#8, 0x89#8, 0xe5#8] (by decide) rfl) s01 (by sep_perm) ?_
  rw [BitVec.add_assoc, show (1#64 : BitVec 64) + BitVec.ofNat 64 [0x48#8, 0x89#8, 0xe5#8].length = 4#64 from rfl]
  let rb04 := rb01.writeReg64 .rbp (rsp0 - 8#64)
  have s04 := step_push_reg64 (cfg := runCfg) (pc := base + 4#64) (bs := [0x41#8, 0x57#8]) (src := .r15) (rb := rb04) (hNoExt _) (by decide) (by decide) dec_push_r15
  rw [show rb04.readReg64 .rsp = rsp0 - 8#64 by simp [rb04, rb01, r64_write_eq_spc], bv64_sub_sub_spc, show (8#64 : BitVec 64) + 8#64 = 16#64 from rfl,
      show rb04.readReg64 .r15 = rb0.readReg64 .r15 by simp [rb04, rb01, r64_write_eq_spc]] at s04
  refine step_bind_c_spc (hAt 4 2 [0x41#8, 0x57#8] (by decide) rfl) s04 (by sep_perm) ?_
  rw [BitVec.add_assoc, show (4#64 : BitVec 64) + BitVec.ofNat 64 [0x41#8, 0x57#8].length = 6#64 from rfl]
  let rb06 := rb04.writeReg64 .rsp (rsp0 - 16#64)
  have s06 := step_push_reg64 (cfg := runCfg) (pc := base + 6#64) (bs := [0x41#8, 0x56#8]) (src := .r14) (rb := rb06) (hNoExt _) (by decide) (by decide) dec_push_r14
  rw [show rb06.readReg64 .rsp = rsp0 - 16#64 by simp [rb06, r64_write_eq_spc], bv64_sub_sub_spc, show (16#64 : BitVec 64) + 8#64 = 24#64 from rfl,
      show rb06.readReg64 .r14 = rb0.readReg64 .r14 by simp [rb06, rb04, rb01, r64_write_eq_spc]] at s06
  refine step_bind_c_spc (hAt 6 2 [0x41#8, 0x56#8] (by decide) rfl) s06 (by sep_perm) ?_
  rw [BitVec.add_assoc, show (6#64 : BitVec 64) + BitVec.ofNat 64 [0x41#8, 0x56#8].length = 8#64 from rfl]
  let rb08 := rb06.writeReg64 .rsp (rsp0 - 24#64)
  have s08 := step_push_reg64 (cfg := runCfg) (pc := base + 8#64) (bs := [0x41#8, 0x54#8]) (src := .r12) (rb := rb08) (hNoExt _) (by decide) (by decide) dec_push_r12
  rw [show rb08.readReg64 .rsp = rsp0 - 24#64 by simp [rb08, r64_write_eq_spc], bv64_sub_sub_spc, show (24#64 : BitVec 64) + 8#64 = 32#64 from rfl,
      show rb08.readReg64 .r12 = rb0.readReg64 .r12 by simp [rb08, rb06, rb04, rb01, r64_write_eq_spc]] at s08
  refine step_bind_c_spc (hAt 8 2 [0x41#8, 0x54#8] (by decide) rfl) s08 (by sep_perm) ?_
  rw [BitVec.add_assoc, show (8#64 : BitVec 64) + BitVec.ofNat 64 [0x41#8, 0x54#8].length = 0xa#64 from rfl]
  let rb0a := rb08.writeReg64 .rsp (rsp0 - 32#64)
  have s0a := step_push_reg64 (cfg := runCfg) (pc := base + 0xa#64) (bs := [0x53#8]) (src := .rbx) (rb := rb0a) (hNoExt _) (by decide) (by decide) dec_push_rbx
  rw [show rb0a.readReg64 .rsp = rsp0 - 32#64 by simp [rb0a, r64_write_eq_spc], bv64_sub_sub_spc, show (32#64 : BitVec 64) + 8#64 = 40#64 from rfl,
      show rb0a.readReg64 .rbx = rb0.readReg64 .rbx by simp [rb0a, rb08, rb06, rb04, rb01, r64_write_eq_spc]] at s0a
  refine step_bind_c_spc (hAt 0xa 1 [0x53#8] (by decide) rfl) s0a (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0xa#64 : BitVec 64) + BitVec.ofNat 64 [0x53#8].length = 0xb#64 from rfl]
  let rb0b := rb0a.writeReg64 .rsp (rsp0 - 40#64)
  have s0b := step_sub_reg64_imm (cfg := runCfg) (pc := base + 0xb#64) (imm := 0x30#64) (bs := [0x48#8, 0x83#8, 0xec#8, 0x30#8]) (r := .rsp) (rb := rb0b) (hNoExt _) (by decide) (by decide) dec_sub_rsp_30
  rw [show rb0b.readReg64 .rsp = rsp0 - 40#64 by simp [rb0b, r64_write_eq_spc],
      show rb0b.rflags.df = false by simpa [rb0b, rb0a, rb08, rb06, rb04, rb01, rflags_df_writeReg64_spc] using hDf0,
      bv64_sub_sub_spc, show (40#64 : BitVec 64) + 0x30#64 = 88#64 from rfl] at s0b
  generalize hrf : (computeSub .Q64 (rsp0 - 40#64) 0x30#64 false false).2 = rf at s0b
  have hrfDf : rf.df = false := by rw [← hrf]; exact computeSub_df_spc _ _ _ _ _
  refine step_bind_c_spc (hAt 0xb 4 [0x48#8, 0x83#8, 0xec#8, 0x30#8] (by decide) rfl) s0b (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0xb#64 : BitVec 64) + BitVec.ofNat 64 [0x48#8, 0x83#8, 0xec#8, 0x30#8].length = 0xf#64 from rfl]
  let rb0f := (rb0b.writeReg64 .rsp (rsp0 - 88#64)).setRFlags rf
  have s0f := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0xf#64) (bs := [0x48#8, 0x89#8, 0xd3#8]) (dst := .rbx) (src := .rdx) (rb := rb0f) (hNoExt _) (by decide) (by decide) dec_mov_rbx_rdx
  rw [show rb0f.readReg64 .rdx = args1 by simp [rb0f, rb0b, rb0a, rb08, rb06, rb04, rb01, readReg64_setRFlags, r64_write_eq_spc, hRdx]] at s0f
  refine step_bind_c_spc (hAt 0xf 3 [0x48#8, 0x89#8, 0xd3#8] (by decide) rfl) s0f (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0xf#64 : BitVec 64) + BitVec.ofNat 64 [0x48#8, 0x89#8, 0xd3#8].length = 0x12#64 from rfl]
  let rb12 := rb0f.writeReg64 .rbx args1
  have s12 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x12#64) (bs := [0x49#8, 0x89#8, 0xf6#8]) (dst := .r14) (src := .rsi) (rb := rb12) (hNoExt _) (by decide) (by decide) dec_mov_r14_rsi
  rw [show rb12.readReg64 .rsi = args0 by simp [rb12, rb0f, rb0b, rb0a, rb08, rb06, rb04, rb01, readReg64_setRFlags, r64_write_eq_spc, hRsi]] at s12
  refine step_bind_c_spc (hAt 0x12 3 [0x49#8, 0x89#8, 0xf6#8] (by decide) rfl) s12 (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0x12#64 : BitVec 64) + BitVec.ofNat 64 [0x49#8, 0x89#8, 0xf6#8].length = 0x15#64 from rfl]
  let rb15 := rb12.writeReg64 .r14 args0
  have s15 := step_mov_reg64_mem64 (cfg := runCfg) (pc := base + 0x15#64) (disp := 0#64) (bs := [0x48#8, 0x8b#8, 0x07#8]) (dst := .rax) (base := .rdi) (rb := rb15) (q := .full) (v := stdoutHandlePtr) (hNoExt _) (by decide) (by decide) dec_mov_rax_rdi0
  rw [show rb15.readReg64 .rdi + 0#64 = stdoutRefPtr by rw [BitVec.add_zero]; simp [rb15, rb12, rb0f, rb0b, rb0a, rb08, rb06, rb04, rb01, readReg64_setRFlags, r64_write_eq_spc, hRdi]] at s15
  refine step_bind_c_spc (hAt 0x15 3 [0x48#8, 0x8b#8, 0x07#8] (by decide) rfl) s15 (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0x15#64 : BitVec 64) + BitVec.ofNat 64 [0x48#8, 0x8b#8, 0x07#8].length = 0x18#64 from rfl]
  let rb18 := rb15.writeReg64 .rax stdoutHandlePtr
  have s18 := step_mov_reg64_mem64 (cfg := runCfg) (pc := base + 0x18#64) (disp := 0#64) (bs := [0x4c#8, 0x8b#8, 0x38#8]) (dst := .r15) (base := .rax) (rb := rb18) (q := .full) (v := stdoutGlobal) (hNoExt _) (by decide) (by decide) dec_mov_r15_rax0
  rw [show rb18.readReg64 .rax + 0#64 = stdoutHandlePtr by rw [BitVec.add_zero]; simp [rb18, r64_write_eq_spc]] at s18
  refine step_bind_c_spc (hAt 0x18 3 [0x4c#8, 0x8b#8, 0x38#8] (by decide) rfl) s18 (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0x18#64 : BitVec 64) + BitVec.ofNat 64 [0x4c#8, 0x8b#8, 0x38#8].length = 0x1b#64 from rfl]
  let rb1b := rb18.writeReg64 .r15 stdoutGlobal
  refine reaches_done_spc ?_
  refine X86.pure_sepConj_intro_left rfl ?_
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb1b)
  exact X86.pure_sepConj_intro_left
    ⟨by simp [rb1b, rb18, rb15, rb12, rb0f, readReg64_setRFlags, r64_write_eq_spc],
     by simp [rb1b, rb18, rb15, rb12, rb0f, rb0b, rb0a, rb08, rb06, rb04, readReg64_setRFlags, r64_write_eq_spc],
     by simp [rb1b, rb18, rb15, rb12, r64_write_eq_spc],
     by simp [rb1b, rb18, rb15, r64_write_eq_spc],
     by simp [rb1b, r64_write_eq_spc],
     by simp [rb1b, rb18, rb15, rb12, rb0f, rb0b, rb0a, rb08, rb06, rb04, rb01, readReg64_setRFlags, r64_write_eq_spc],
     by simp [rb1b, rb18, rb15, rb12, rb0f, rflags_df_writeReg64_spc, rflags_df_setRFlags_spc, hrfDf]⟩
    (by sep_perm)

private theorem wf_part2_2b_84 {runCfg : RunCfg} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {rb1 : X86Regs} {tidSlot stdoutGlobal tid : BitVec 64} {qTid : Dfrac}
    (hReal : codeAtomRealizesSlice stdoutRefWriteFmtAtom pl slice = true)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hRax : rb1.readReg64 .rax = tidSlot)
    (hR15 : rb1.readReg64 .r15 = stdoutGlobal)
    (hDf1 : rb1.rflags.df = false)
    (hTidNe : tid ≠ 0#64) :
    let base := pl.atomAddr stdoutRefWriteFmtAtom.id
    X86.Reaches runCfg (base + 0x2b#64)
      (X86.codeAt base slice ∗ X86.regsOwn rb1 ∗
       X86.ptsToU64 tidSlot qTid tid ∗ X86.ptsToU64 stdoutGlobal .full 0#64)
      (fun pc' =>
        ⌜pc' = base + 0x84#64⌝ ∗
        ∃ₛ rb2 : X86Regs,
          ⌜rb2.readReg64 .rsp = rb1.readReg64 .rsp ∧ rb2.readReg64 .rbp = rb1.readReg64 .rbp ∧
           rb2.readReg64 .rbx = rb1.readReg64 .rbx ∧ rb2.readReg64 .r12 = tid ∧
           rb2.readReg64 .r13 = rb1.readReg64 .r13 ∧ rb2.readReg64 .r14 = rb1.readReg64 .r14 ∧
           rb2.readReg64 .r15 = stdoutGlobal ∧ rb2.rflags.df = false⌝ ∗
          X86.codeAt base slice ∗ X86.regsOwn rb2 ∗
          X86.ptsToU64 tidSlot qTid tid ∗ X86.ptsToU64 stdoutGlobal .full 0#64) := by
  intro base
  have hB : X86.codeAt base slice ⊢ X86.codeAt (base + 0x2b#64)
      [0x4c#8, 0x8b#8, 0x20#8, 0x4d#8, 0x85#8, 0xe4#8, 0x74#8, 0x1d#8,
       0x49#8, 0x8b#8, 0x07#8, 0x49#8, 0x39#8, 0xc4#8, 0x75#8, 0x49#8] :=
    codeAt_atom_noReloc_eq hReal wf_sub_2b_3b.1 wf_sub_2b_3b.2.1 wf_sub_2b_3b.2.2
  have hAt : ∀ (d len : Nat) (sub : List (BitVec 8)), d + len ≤ 16 →
      ([0x4c#8, 0x8b#8, 0x20#8, 0x4d#8, 0x85#8, 0xe4#8, 0x74#8, 0x1d#8,
        0x49#8, 0x8b#8, 0x07#8, 0x49#8, 0x39#8, 0xc4#8, 0x75#8, 0x49#8].drop d).take len = sub →
      X86.codeAt base slice ⊢ X86.codeAt (base + (0x2b#64 + BitVec.ofNat 64 d)) sub := fun d len sub hle heq => by
    rw [← BitVec.add_assoc]; exact X86.Entails.trans hB (codeAt_slice_sub_spc hle heq)
  have s2b := step_mov_reg64_mem64 (cfg := runCfg) (pc := base + 0x2b#64) (disp := 0#64) (bs := [0x4c#8, 0x8b#8, 0x20#8]) (dst := .r12) (base := .rax) (rb := rb1) (q := qTid) (v := tid) (hNoExt _) (by decide) (by decide) dec_mov_r12_rax0
  rw [hRax, BitVec.add_zero] at s2b
  refine step_bind_c_spc (by simpa [BitVec.add_zero] using hAt 0 3 [0x4c#8, 0x8b#8, 0x20#8] (by decide) rfl) s2b (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0x2b#64 : BitVec 64) + BitVec.ofNat 64 [0x4c#8, 0x8b#8, 0x20#8].length = 0x2e#64 from rfl]
  let rb2e := rb1.writeReg64 .r12 tid
  have s2e := step_test_reg64_reg64 (cfg := runCfg) (pc := base + 0x2e#64) (bs := [0x4d#8, 0x85#8, 0xe4#8]) (r1 := .r12) (r2 := .r12) (rb := rb2e) (hNoExt _) (by decide) (by decide) dec_test_r12_r12
  rw [show rb2e.readReg64 .r12 = tid by simp [rb2e, r64_write_eq_spc],
      show rb2e.rflags.df = false by simpa [rb2e, rflags_df_writeReg64_spc] using hDf1] at s2e
  refine step_bind_exists_pure_c_spc (hAt 3 3 [0x4d#8, 0x85#8, 0xe4#8] (by decide) rfl) s2e (by sep_perm) fun rb31 hAg31 => ?_
  rw [BitVec.add_assoc, show (0x2e#64 : BitVec 64) + BitVec.ofNat 64 [0x4d#8, 0x85#8, 0xe4#8].length = 0x31#64 from rfl]
  have hZf31 : rb31.rflags.zf = false := by
    rw [← rflags_zf_of_agree_af_lsd hAg31]
    simp only [X86Regs.setRFlags, computeLogicFlags, opSizeMask, BitVec.and_self]
    change ((tid &&& BitVec.allOnes 64) == 0#64) = false
    rw [BitVec.and_allOnes]; exact beq_false_of_ne hTidNe
  have hDf31 : rb31.rflags.df = false := by
    rw [← rflags_df_of_agree_af_lsd hAg31]; simp [X86Regs.setRFlags, computeLogicFlags]
  have hReg31 : ∀ r, rb31.readReg64 r = rb2e.readReg64 r := fun r => by
    rw [← readReg64_of_agree0_lsd hAg31, readReg64_setRFlags]
  have s31 := step_jcc_rel (cfg := runCfg) (pc := base + 0x31#64) (cc := .e) (disp := 0x1d#64) (bs := [0x74#8, 0x1d#8]) (rb := rb31) (hNoExt _) (by decide) (by decide) dec_je_1d
  rw [show evalCond .e rb31.rflags = false by simp [evalCond, hZf31], ite_eq_right (fun h => absurd h Bool.false_ne_true),
      BitVec.add_assoc, show (0x31#64 : BitVec 64) + BitVec.ofNat 64 [0x74#8, 0x1d#8].length = 0x33#64 from rfl] at s31
  refine step_bind_c_spc (hAt 6 2 [0x74#8, 0x1d#8] (by decide) rfl) s31 (by sep_perm) ?_
  have s33 := step_mov_reg64_mem64 (cfg := runCfg) (pc := base + 0x33#64) (disp := 0#64) (bs := [0x49#8, 0x8b#8, 0x07#8]) (dst := .rax) (base := .r15) (rb := rb31) (q := .full) (v := 0#64) (hNoExt _) (by decide) (by decide) dec_mov_rax_r150
  rw [hReg31 .r15, show rb2e.readReg64 .r15 + 0#64 = stdoutGlobal by rw [BitVec.add_zero]; simp [rb2e, r64_write_eq_spc, hR15]] at s33
  refine step_bind_c_spc (hAt 8 3 [0x49#8, 0x8b#8, 0x07#8] (by decide) rfl) s33 (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0x33#64 : BitVec 64) + BitVec.ofNat 64 [0x49#8, 0x8b#8, 0x07#8].length = 0x36#64 from rfl]
  let rb36 := rb31.writeReg64 .rax 0#64
  have s36 := step_cmp_reg64_reg64 (cfg := runCfg) (pc := base + 0x36#64) (bs := [0x49#8, 0x39#8, 0xc4#8]) (r1 := .r12) (r2 := .rax) (rb := rb36) (hNoExt _) (by decide) (by decide) dec_cmp_r12_rax
  rw [show rb36.readReg64 .r12 = tid by simp [rb36, r64_write_eq_spc, hReg31 .r12, rb2e],
      show rb36.readReg64 .rax = 0#64 by simp [rb36, r64_write_eq_spc],
      show rb36.rflags.df = false by simpa [rb36, rflags_df_writeReg64_spc] using hDf31] at s36
  generalize hrf39 : (computeSub .Q64 tid 0#64 false false).2 = rf39 at s36
  have hrf39_zf : rf39.zf = false := by
    rw [← hrf39]; unfold computeSub
    simp only [opSizeMask, Bool.false_eq_true, ↓reduceIte]
    change (((tid &&& BitVec.allOnes 64) - (0#64 &&& BitVec.allOnes 64) - 0#64) &&& BitVec.allOnes 64 == 0#64) = false
    rw [BitVec.and_allOnes, BitVec.and_allOnes, BitVec.and_allOnes, BitVec.sub_zero, BitVec.sub_zero]
    exact beq_false_of_ne hTidNe
  have hrf39_df : rf39.df = false := by rw [← hrf39]; exact computeSub_df_spc _ _ _ _ _
  refine step_bind_c_spc (hAt 11 3 [0x49#8, 0x39#8, 0xc4#8] (by decide) rfl) s36 (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0x36#64 : BitVec 64) + BitVec.ofNat 64 [0x49#8, 0x39#8, 0xc4#8].length = 0x39#64 from rfl]
  let rb39 := rb36.setRFlags rf39
  have s39 := step_jcc_rel (cfg := runCfg) (pc := base + 0x39#64) (cc := .ne) (disp := 0x49#64) (bs := [0x75#8, 0x49#8]) (rb := rb39) (hNoExt _) (by decide) (by decide) dec_jne_49
  rw [show evalCond .ne rb39.rflags = true by simp [evalCond, rb39, X86Regs.setRFlags, hrf39_zf], ite_eq_left rfl,
      BitVec.add_assoc base 0x39#64 _, BitVec.add_assoc base _ 0x49#64,
      show (0x39#64 : BitVec 64) + BitVec.ofNat 64 [0x75#8, 0x49#8].length + 0x49#64 = 0x84#64 from rfl] at s39
  refine step_bind_c_spc (hAt 14 2 [0x75#8, 0x49#8] (by decide) rfl) s39 (by sep_perm) ?_
  refine reaches_done_spc ?_
  refine X86.pure_sepConj_intro_left rfl ?_
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb39)
  exact X86.pure_sepConj_intro_left
    ⟨by simp [rb39, rb36, readReg64_setRFlags, r64_write_eq_spc, hReg31 .rsp, rb2e],
     by simp [rb39, rb36, readReg64_setRFlags, r64_write_eq_spc, hReg31 .rbp, rb2e],
     by simp [rb39, rb36, readReg64_setRFlags, r64_write_eq_spc, hReg31 .rbx, rb2e],
     by simp [rb39, rb36, readReg64_setRFlags, r64_write_eq_spc, hReg31 .r12, rb2e],
     by simp [rb39, rb36, readReg64_setRFlags, r64_write_eq_spc, hReg31 .r13, rb2e],
     by simp [rb39, rb36, readReg64_setRFlags, r64_write_eq_spc, hReg31 .r14, rb2e],
     by simp [rb39, rb36, readReg64_setRFlags, r64_write_eq_spc, hReg31 .r15, rb2e, hR15],
     by simp [rb39, rflags_df_setRFlags_spc, hrf39_df]⟩
    (by sep_perm)

private theorem wf_part3_84_b6 {runCfg : RunCfg} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {rb2 : X86Regs} {rsp0 stdoutGlobal tid : BitVec 64}
    (hReal : codeAtomRealizesSlice stdoutRefWriteFmtAtom pl slice = true)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hRsp : rb2.readReg64 .rsp = rsp0 - 88#64)
    (hRbp : rb2.readReg64 .rbp = rsp0 - 8#64)
    (hR12 : rb2.readReg64 .r12 = tid)
    (hR15 : rb2.readReg64 .r15 = stdoutGlobal)
    (hDf2 : rb2.rflags.df = false) :
    let base := pl.atomAddr stdoutRefWriteFmtAtom.id
    X86.Reaches runCfg (base + 0x84#64)
      (X86.codeAt base slice ∗ X86.regsOwn rb2 ∗
       X86.ptsToU64 stdoutGlobal .full 0#64 ∗
       X86.ptsToU32 (stdoutGlobal + 8#64) .full 0#32 ∗
       X86.ptsToU32 (stdoutGlobal + 0xc#64) .full 0#32 ∗
       X86.ptsToUninit (rsp0 - 48#64) 8 ∗
       X86.ptsToUninit (rsp0 - 56#64) 8 ∗
       X86.ptsToUninit (rsp0 - 64#64) 8)
      (fun pc' =>
        ⌜pc' = base + 0xb6#64⌝ ∗
        ∃ₛ rb3 : X86Regs,
          ⌜rb3.readReg64 .rsp = rsp0 - 88#64 ∧ rb3.readReg64 .rbp = rsp0 - 8#64 ∧
           rb3.readReg64 .rbx = rb2.readReg64 .rbx ∧ rb3.readReg64 .r12 = tid ∧
           rb3.readReg64 .r13 = rb2.readReg64 .r13 ∧ rb3.readReg64 .r14 = rb2.readReg64 .r14 ∧
           rb3.readReg64 .r15 = stdoutGlobal ∧ rb3.rflags.df = false⌝ ∗
          X86.codeAt base slice ∗ X86.regsOwn rb3 ∗
          X86.ptsToU64 stdoutGlobal .full tid ∗
          X86.ptsToU32 (stdoutGlobal + 8#64) .full 1#32 ∗
          X86.ptsToU32 (stdoutGlobal + 0xc#64) .full 1#32 ∗
          X86.ptsToU64 (rsp0 - 48#64) .full stdoutGlobal ∗
          X86.ptsToU64 (rsp0 - 56#64) .full 0#64 ∗
          X86.ptsToU64 (rsp0 - 64#64) .full (rsp0 - 48#64)) := by
  intro base
  have hB : X86.codeAt base slice ⊢ X86.codeAt (base + 0x84#64)
      [0xb9#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8, 0x31#8, 0xc0#8, 0xf0#8, 0x41#8, 0x0f#8,
       0xb1#8, 0x4f#8, 0x08#8, 0x0f#8, 0x85#8, 0xc7#8, 0x00#8, 0x00#8, 0x00#8, 0x4d#8,
       0x89#8, 0x27#8, 0x41#8, 0xc7#8, 0x47#8, 0x0c#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8,
       0x4c#8, 0x89#8, 0x7d#8, 0xd8#8, 0x48#8, 0x8d#8, 0x45#8, 0xd8#8, 0x48#8, 0x89#8,
       0x45#8, 0xc8#8, 0x48#8, 0xc7#8, 0x45#8, 0xd0#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8] :=
    codeAt_atom_noReloc_eq hReal wf_sub_84_b6.1 wf_sub_84_b6.2.1 wf_sub_84_b6.2.2
  have hAt : ∀ (d len : Nat) (sub : List (BitVec 8)), d + len ≤ 50 →
      ([0xb9#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8, 0x31#8, 0xc0#8, 0xf0#8, 0x41#8, 0x0f#8,
        0xb1#8, 0x4f#8, 0x08#8, 0x0f#8, 0x85#8, 0xc7#8, 0x00#8, 0x00#8, 0x00#8, 0x4d#8,
        0x89#8, 0x27#8, 0x41#8, 0xc7#8, 0x47#8, 0x0c#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8,
        0x4c#8, 0x89#8, 0x7d#8, 0xd8#8, 0x48#8, 0x8d#8, 0x45#8, 0xd8#8, 0x48#8, 0x89#8,
        0x45#8, 0xc8#8, 0x48#8, 0xc7#8, 0x45#8, 0xd0#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8].drop d).take len = sub →
      X86.codeAt base slice ⊢ X86.codeAt (base + (0x84#64 + BitVec.ofNat 64 d)) sub := fun d len sub hle heq => by
    rw [← BitVec.add_assoc]; exact X86.Entails.trans hB (codeAt_slice_sub_spc hle heq)
  have s84 := step_mov_reg32_imm (cfg := runCfg) (pc := base + 0x84#64) (imm := 1#64) (bs := [0xb9#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .rcx) (rb := rb2) (hNoExt _) (by decide) (by decide) dec_mov_ecx_1
  rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 (1#64 : BitVec 64)) = 1#64 from rfl] at s84
  refine step_bind_c_spc (by simpa [BitVec.add_zero] using hAt 0 5 [0xb9#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8] (by decide) rfl) s84 (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0x84#64 : BitVec 64) + BitVec.ofNat 64 [0xb9#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8].length = 0x89#64 from rfl]
  let rb89 := rb2.writeReg64 .rcx 1#64
  have s89 := step_xor_reg32_self (cfg := runCfg) (pc := base + 0x89#64) (bs := [0x31#8, 0xc0#8]) (r := .rax) (rb := rb89) (hNoExt _) (by decide) (by decide) dec_xor_eax_eax
  rw [show rb89.rflags.df = false by simpa [rb89, rflags_df_writeReg64_spc] using hDf2] at s89
  refine step_bind_exists_pure_c_spc (hAt 5 2 [0x31#8, 0xc0#8] (by decide) rfl) s89 (by sep_perm) fun rb8b hAg8b => ?_
  rw [BitVec.add_assoc, show (0x89#64 : BitVec 64) + BitVec.ofNat 64 [0x31#8, 0xc0#8].length = 0x8b#64 from rfl]
  have hReg8b : ∀ r, rb8b.readReg64 r = (rb89.writeReg64 .rax 0#64).readReg64 r := fun r => by
    rw [← readReg64_of_agree0_lsd hAg8b, readReg64_setRFlags]
  have hDf8b : rb8b.rflags.df = false := by
    rw [← rflags_df_of_agree_af_lsd hAg8b]; simp [X86Regs.setRFlags, computeLogicFlags]
  have s8b := step_lock_cmpxchg_mem32_eq (cfg := runCfg) (pc := base + 0x8b#64) (disp := 8#64)
    (bs := [0xf0#8, 0x41#8, 0x0f#8, 0xb1#8, 0x4f#8, 0x08#8]) (base := .r15) (src := .rcx) (rb := rb8b) (oldVal := 0#32)
    (hNoExt _) (by decide) (by decide) dec_cmpxchg_r15_8
    (by rw [hReg8b .rax]; simp [r64_write_eq_spc])
  dsimp only at s8b
  rw [hReg8b .r15, hReg8b .rcx, hDf8b,
      show (rb89.writeReg64 .rax 0#64).readReg64 .r15 = stdoutGlobal by simp [rb89, r64_write_eq_spc, hR15],
      show ((rb89.writeReg64 .rax 0#64).readReg64 .rcx).truncate 32 = 1#32 by simp [rb89, r64_write_eq_spc],
      show (0#32 : BitVec 32).zeroExtend 64 = 0#64 from rfl] at s8b
  generalize hrf91 : (computeSub .D32 0#64 0#64 false false).2 = rf91 at s8b
  have hrf91_zf : rf91.zf = true := by rw [← hrf91]; decide
  have hrf91_df : rf91.df = false := by rw [← hrf91]; decide
  refine step_bind_c_spc (hAt 7 6 [0xf0#8, 0x41#8, 0x0f#8, 0xb1#8, 0x4f#8, 0x08#8] (by decide) rfl) s8b (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0x8b#64 : BitVec 64) + BitVec.ofNat 64 [0xf0#8, 0x41#8, 0x0f#8, 0xb1#8, 0x4f#8, 0x08#8].length = 0x91#64 from rfl]
  let rb91 := rb8b.setRFlags rf91
  have s91 := step_jcc_rel (cfg := runCfg) (pc := base + 0x91#64) (cc := .ne) (disp := 0xc7#64)
    (bs := [0x0f#8, 0x85#8, 0xc7#8, 0x00#8, 0x00#8, 0x00#8]) (rb := rb91) (hNoExt _) (by decide) (by decide) dec_jne_c7
  rw [show evalCond .ne rb91.rflags = false by simp [evalCond, rb91, X86Regs.setRFlags, hrf91_zf], ite_eq_right (fun h => absurd h Bool.false_ne_true),
      BitVec.add_assoc, show (0x91#64 : BitVec 64) + BitVec.ofNat 64 [0x0f#8, 0x85#8, 0xc7#8, 0x00#8, 0x00#8, 0x00#8].length = 0x97#64 from rfl] at s91
  refine step_bind_c_spc (hAt 13 6 [0x0f#8, 0x85#8, 0xc7#8, 0x00#8, 0x00#8, 0x00#8] (by decide) rfl) s91 (by sep_perm) ?_
  have s97 := step_mov_mem64_reg64_ptsTo (cfg := runCfg) (pc := base + 0x97#64) (disp := 0#64)
    (bs := [0x4d#8, 0x89#8, 0x27#8]) (base := .r15) (src := .r12) (rb := rb91) (vOld := 0#64)
    (hNoExt _) (by decide) (by decide) dec_mov_r150_r12
  dsimp only at s97
  rw [show rb91.readReg64 .r15 + 0#64 = stdoutGlobal by rw [BitVec.add_zero]; simp [rb91, readReg64_setRFlags, hReg8b .r15, rb89, r64_write_eq_spc, hR15],
      show rb91.readReg64 .r12 = tid by simp [rb91, readReg64_setRFlags, hReg8b .r12, rb89, r64_write_eq_spc, hR12]] at s97
  refine step_bind_c_spc (hAt 19 3 [0x4d#8, 0x89#8, 0x27#8] (by decide) rfl) s97 (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0x97#64 : BitVec 64) + BitVec.ofNat 64 [0x4d#8, 0x89#8, 0x27#8].length = 0x9a#64 from rfl]
  have s9a := step_mov_mem32_imm_ptsTo_spc (cfg := runCfg) (pc := base + 0x9a#64) (disp := 0xc#64) (imm := 1#64)
    (bs := [0x41#8, 0xc7#8, 0x47#8, 0x0c#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8]) (base := .r15) (rb := rb91) (oldV := 0#32)
    (hNoExt _) (by decide) (by decide) dec_mov_r15c_1
  dsimp only at s9a
  rw [show rb91.readReg64 .r15 = stdoutGlobal by simp [rb91, readReg64_setRFlags, hReg8b .r15, rb89, r64_write_eq_spc, hR15],
      show (1#64 : BitVec 64).truncate 32 = 1#32 from rfl] at s9a
  refine step_bind_c_spc (hAt 22 8 [0x41#8, 0xc7#8, 0x47#8, 0x0c#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8] (by decide) rfl) s9a (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0x9a#64 : BitVec 64) + BitVec.ofNat 64 [0x41#8, 0xc7#8, 0x47#8, 0x0c#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8].length = 0xa2#64 from rfl]
  have hRbp91 : rb91.readReg64 .rbp = rsp0 - 8#64 := by
    simp [rb91, readReg64_setRFlags, hReg8b .rbp, rb89, r64_write_eq_spc, hRbp]
  have hDisp := bv64_rbp_disp_spc rsp0
  have sa2 := step_mov_mem64_reg64_uninit (cfg := runCfg) (pc := base + 0xa2#64) (disp := 0xffffffffffffffd8#64)
    (bs := [0x4c#8, 0x89#8, 0x7d#8, 0xd8#8]) (base := .rbp) (src := .r15) (rb := rb91)
    (hNoExt _) (by decide) (by decide) dec_mov_rbp28_r15
  dsimp only at sa2
  rw [hRbp91, hDisp.1, show rb91.readReg64 .r15 = stdoutGlobal by simp [rb91, readReg64_setRFlags, hReg8b .r15, rb89, r64_write_eq_spc, hR15]] at sa2
  refine step_bind_c_spc (hAt 30 4 [0x4c#8, 0x89#8, 0x7d#8, 0xd8#8] (by decide) rfl) sa2 (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0xa2#64 : BitVec 64) + BitVec.ofNat 64 [0x4c#8, 0x89#8, 0x7d#8, 0xd8#8].length = 0xa6#64 from rfl]
  have sa6 := step_lea_baseDisp (cfg := runCfg) (pc := base + 0xa6#64) (disp := 0xffffffffffffffd8#64)
    (bs := [0x48#8, 0x8d#8, 0x45#8, 0xd8#8]) (dst := .rax) (base := .rbp) (rb := rb91)
    (hNoExt _) (by decide) (by decide) dec_lea_rax_rbp28
  rw [hRbp91, hDisp.1] at sa6
  refine step_bind_c_spc (hAt 34 4 [0x48#8, 0x8d#8, 0x45#8, 0xd8#8] (by decide) rfl) sa6 (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0xa6#64 : BitVec 64) + BitVec.ofNat 64 [0x48#8, 0x8d#8, 0x45#8, 0xd8#8].length = 0xaa#64 from rfl]
  let rbaa := rb91.writeReg64 .rax (rsp0 - 48#64)
  have saa := step_mov_mem64_reg64_uninit (cfg := runCfg) (pc := base + 0xaa#64) (disp := 0xffffffffffffffc8#64)
    (bs := [0x48#8, 0x89#8, 0x45#8, 0xc8#8]) (base := .rbp) (src := .rax) (rb := rbaa)
    (hNoExt _) (by decide) (by decide) dec_mov_rbp38_rax
  dsimp only at saa
  rw [show rbaa.readReg64 .rbp = rsp0 - 8#64 by simp [rbaa, r64_write_eq_spc, hRbp91], hDisp.2.2,
      show rbaa.readReg64 .rax = rsp0 - 48#64 by simp [rbaa, r64_write_eq_spc]] at saa
  refine step_bind_c_spc (hAt 38 4 [0x48#8, 0x89#8, 0x45#8, 0xc8#8] (by decide) rfl) saa (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0xaa#64 : BitVec 64) + BitVec.ofNat 64 [0x48#8, 0x89#8, 0x45#8, 0xc8#8].length = 0xae#64 from rfl]
  have sae := step_mov_mem64_imm_uninit_w5 (cfg := runCfg) (pc := base + 0xae#64) (disp := 0xffffffffffffffd0#64) (imm := 0#64)
    (bs := [0x48#8, 0xc7#8, 0x45#8, 0xd0#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8]) (base := .rbp) (rb := rbaa)
    (hNoExt _) (by decide) (by decide) dec_mov_rbp30_0
  dsimp only at sae
  rw [show rbaa.readReg64 .rbp = rsp0 - 8#64 by simp [rbaa, r64_write_eq_spc, hRbp91], hDisp.2.1] at sae
  refine step_bind_c_spc (hAt 42 8 [0x48#8, 0xc7#8, 0x45#8, 0xd0#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8] (by decide) rfl) sae (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0xae#64 : BitVec 64) + BitVec.ofNat 64 [0x48#8, 0xc7#8, 0x45#8, 0xd0#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8].length = 0xb6#64 from rfl]
  refine reaches_done_spc ?_
  refine X86.pure_sepConj_intro_left rfl ?_
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rbaa)
  exact X86.pure_sepConj_intro_left
    ⟨by simp [rbaa, rb91, readReg64_setRFlags, r64_write_eq_spc, hReg8b .rsp, rb89, hRsp],
     by simp [rbaa, r64_write_eq_spc, hRbp91],
     by simp [rbaa, rb91, readReg64_setRFlags, r64_write_eq_spc, hReg8b .rbx, rb89],
     by simp [rbaa, rb91, readReg64_setRFlags, r64_write_eq_spc, hReg8b .r12, rb89, hR12],
     by simp [rbaa, rb91, readReg64_setRFlags, r64_write_eq_spc, hReg8b .r13, rb89],
     by simp [rbaa, rb91, readReg64_setRFlags, r64_write_eq_spc, hReg8b .r14, rb89],
     by simp [rbaa, rb91, readReg64_setRFlags, r64_write_eq_spc, hReg8b .r15, rb89, hR15],
     by simp [rbaa, rb91, rflags_df_writeReg64_spc, rflags_df_setRFlags_spc, hrf91_df]⟩
    (by sep_perm)

private theorem wf_part4_cd_140 {runCfg : RunCfg} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {rb4 : X86Regs}
    {rsp0 retAddr stdoutGlobal tid sRbp sR15 sR14 sR12 sRbx : BitVec 64}
    (hReal : codeAtomRealizesSlice stdoutRefWriteFmtAtom pl slice = true)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hRsp : rb4.readReg64 .rsp = rsp0 - 88#64)
    (hRbp : rb4.readReg64 .rbp = rsp0 - 8#64)
    (hRax : rb4.readReg64 .rax = 0#64)
    (hDf4 : rb4.rflags.df = false) :
    let base := pl.atomAddr stdoutRefWriteFmtAtom.id
    X86.Reaches runCfg (base + 0xcd#64)
      (X86.codeAt base slice ∗ X86.regsOwn rb4 ∗ X86.retSlot rsp0 retAddr ∗
       X86.ptsToU64 stdoutGlobal .full tid ∗
       X86.ptsToU32 (stdoutGlobal + 8#64) .full 1#32 ∗
       X86.ptsToU32 (stdoutGlobal + 0xc#64) .full 1#32 ∗
       X86.ptsToU64 (rsp0 - 48#64) .full stdoutGlobal ∗
       X86.ptsToU64 (rsp0 - 56#64) .full 0#64 ∗
       X86.ptsToU64 (rsp0 - 64#64) .full (rsp0 - 48#64) ∗
       X86.ptsToU64 (rsp0 - 8#64) .full sRbp ∗ X86.ptsToU64 (rsp0 - 16#64) .full sR15 ∗
       X86.ptsToU64 (rsp0 - 24#64) .full sR14 ∗ X86.ptsToU64 (rsp0 - 32#64) .full sR12 ∗
       X86.ptsToU64 (rsp0 - 40#64) .full sRbx)
      (fun pc' =>
        ⌜pc' = retAddr⌝ ∗
        ∃ₛ rbOut : X86Regs,
          ⌜rbOut.readReg64 .rsp = rsp0 + 8#64 ∧ rbOut.readReg64 .rax = 0#64 ∧
           rbOut.readReg64 .rbx = sRbx ∧ rbOut.readReg64 .rbp = sRbp ∧
           rbOut.readReg64 .r12 = sR12 ∧ rbOut.readReg64 .r13 = rb4.readReg64 .r13 ∧
           rbOut.readReg64 .r14 = sR14 ∧ rbOut.readReg64 .r15 = sR15 ∧
           rbOut.rflags.df = false⌝ ∗
          X86.regsOwn rbOut ∗ X86.retSlot rsp0 retAddr ∗
          X86.ptsToU64 stdoutGlobal .full 0#64 ∗
          X86.ptsToU32 (stdoutGlobal + 8#64) .full 0#32 ∗
          X86.ptsToU32 (stdoutGlobal + 0xc#64) .full 0#32 ∗
          X86.ptsToUninit (rsp0 - 8#64) 8 ∗ X86.ptsToUninit (rsp0 - 16#64) 8 ∗
          X86.ptsToUninit (rsp0 - 24#64) 8 ∗ X86.ptsToUninit (rsp0 - 32#64) 8 ∗
          X86.ptsToUninit (rsp0 - 40#64) 8 ∗ X86.ptsToUninit (rsp0 - 48#64) 8 ∗
          X86.ptsToUninit (rsp0 - 56#64) 8 ∗ X86.ptsToUninit (rsp0 - 64#64) 8) := by
  intro base
  have hBcd : X86.codeAt base slice ⊢ X86.codeAt (base + 0xcd#64)
      [0x89#8, 0xc1#8, 0x48#8, 0x8b#8, 0x45#8, 0xd0#8, 0x84#8, 0xc9#8, 0x74#8, 0x14#8] :=
    codeAt_atom_noReloc_eq hReal wf_sub_cd_d7.1 wf_sub_cd_d7.2.1 wf_sub_cd_d7.2.2
  have hBeb : X86.codeAt base slice ⊢ X86.codeAt (base + 0xeb#64) [0x48#8, 0x85#8, 0xc0#8, 0x74#8, 0x27#8] :=
    codeAt_atom_noReloc_eq hReal wf_sub_eb_f0.1 wf_sub_eb_f0.2.1 wf_sub_eb_f0.2.2
  have hB117 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x117#64)
      [0x31#8, 0xc0#8, 0x48#8, 0x8b#8, 0x75#8, 0xd8#8, 0xff#8, 0x4e#8, 0x0c#8, 0x75#8,
       0x11#8, 0x48#8, 0xc7#8, 0x06#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x31#8, 0xc9#8,
       0x87#8, 0x4e#8, 0x08#8, 0x83#8, 0xf9#8, 0x02#8, 0x74#8, 0x55#8, 0x48#8, 0x83#8,
       0xc4#8, 0x30#8, 0x5b#8, 0x41#8, 0x5c#8, 0x41#8, 0x5e#8, 0x41#8, 0x5f#8, 0x5d#8,
       0xc3#8] :=
    codeAt_atom_noReloc_eq hReal wf_sub_117_140.1 wf_sub_117_140.2.1 wf_sub_117_140.2.2
  have hAtCd : ∀ (d len : Nat) (sub : List (BitVec 8)), d + len ≤ 10 →
      ([0x89#8, 0xc1#8, 0x48#8, 0x8b#8, 0x45#8, 0xd0#8, 0x84#8, 0xc9#8, 0x74#8, 0x14#8].drop d).take len = sub →
      X86.codeAt base slice ⊢ X86.codeAt (base + (0xcd#64 + BitVec.ofNat 64 d)) sub := fun d len sub hle heq => by
    rw [← BitVec.add_assoc]; exact X86.Entails.trans hBcd (codeAt_slice_sub_spc hle heq)
  have hAt117 : ∀ (d len : Nat) (sub : List (BitVec 8)), d + len ≤ 41 →
      ([0x31#8, 0xc0#8, 0x48#8, 0x8b#8, 0x75#8, 0xd8#8, 0xff#8, 0x4e#8, 0x0c#8, 0x75#8,
        0x11#8, 0x48#8, 0xc7#8, 0x06#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x31#8, 0xc9#8,
        0x87#8, 0x4e#8, 0x08#8, 0x83#8, 0xf9#8, 0x02#8, 0x74#8, 0x55#8, 0x48#8, 0x83#8,
        0xc4#8, 0x30#8, 0x5b#8, 0x41#8, 0x5c#8, 0x41#8, 0x5e#8, 0x41#8, 0x5f#8, 0x5d#8,
        0xc3#8].drop d).take len = sub →
      X86.codeAt base slice ⊢ X86.codeAt (base + (0x117#64 + BitVec.ofNat 64 d)) sub := fun d len sub hle heq => by
    rw [← BitVec.add_assoc]; exact X86.Entails.trans hB117 (codeAt_slice_sub_spc hle heq)
  have hDisp := bv64_rbp_disp_spc rsp0
  have scd := step_mov_reg32_reg32 (cfg := runCfg) (pc := base + 0xcd#64) (bs := [0x89#8, 0xc1#8]) (dst := .rcx) (src := .rax) (rb := rb4) (hNoExt _) (by decide) (by decide) dec_mov_ecx_eax
  rw [hRax, show BitVec.zeroExtend 64 (BitVec.truncate 32 (0#64 : BitVec 64)) = 0#64 from rfl] at scd
  refine step_bind_c_spc (by simpa [BitVec.add_zero] using hAtCd 0 2 [0x89#8, 0xc1#8] (by decide) rfl) scd (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0xcd#64 : BitVec 64) + BitVec.ofNat 64 [0x89#8, 0xc1#8].length = 0xcf#64 from rfl]
  let rbcf := rb4.writeReg64 .rcx 0#64
  have scf := step_mov_reg64_mem64 (cfg := runCfg) (pc := base + 0xcf#64) (disp := 0xffffffffffffffd0#64) (bs := [0x48#8, 0x8b#8, 0x45#8, 0xd0#8]) (dst := .rax) (base := .rbp) (rb := rbcf) (q := .full) (v := 0#64) (hNoExt _) (by decide) (by decide) dec_mov_rax_rbp30
  rw [show rbcf.readReg64 .rbp = rsp0 - 8#64 by simp [rbcf, r64_write_eq_spc, hRbp], hDisp.2.1] at scf
  refine step_bind_c_spc (hAtCd 2 4 [0x48#8, 0x8b#8, 0x45#8, 0xd0#8] (by decide) rfl) scf (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0xcf#64 : BitVec 64) + BitVec.ofNat 64 [0x48#8, 0x8b#8, 0x45#8, 0xd0#8].length = 0xd3#64 from rfl]
  let rbd3 := rbcf.writeReg64 .rax 0#64
  have sd3 := step_test_reg8_reg8 (cfg := runCfg) (pc := base + 0xd3#64) (bs := [0x84#8, 0xc9#8]) (r1 := .cl) (r2 := .cl) (rb := rbd3) (hNoExt _) (by decide) (by decide) dec_test_cl_cl
  rw [show rbd3.readReg8 .cl = 0#8 by
        change (rbd3.readReg64 .rcx).extractLsb' 0 8 = 0#8
        rw [show rbd3.readReg64 .rcx = 0#64 by simp [rbd3, rbcf, r64_write_eq_spc]]; rfl,
      show rbd3.rflags.df = false by simpa [rbd3, rbcf, rflags_df_writeReg64_spc] using hDf4] at sd3
  refine step_bind_exists_pure_c_spc (hAtCd 6 2 [0x84#8, 0xc9#8] (by decide) rfl) sd3 (by sep_perm) fun rbd5 hAgd5 => ?_
  rw [BitVec.add_assoc, show (0xd3#64 : BitVec 64) + BitVec.ofNat 64 [0x84#8, 0xc9#8].length = 0xd5#64 from rfl]
  have hRegd5 : ∀ r, rbd5.readReg64 r = rbd3.readReg64 r := fun r => by rw [← readReg64_of_agree0_lsd hAgd5, readReg64_setRFlags]
  have hZfd5 : rbd5.rflags.zf = true := by rw [← rflags_zf_of_agree_af_lsd hAgd5]; simp [X86Regs.setRFlags, computeLogicFlags]
  have hDfd5 : rbd5.rflags.df = false := by rw [← rflags_df_of_agree_af_lsd hAgd5]; simp [X86Regs.setRFlags, computeLogicFlags]
  have sd5 := step_jcc_rel (cfg := runCfg) (pc := base + 0xd5#64) (cc := .e) (disp := 0x14#64) (bs := [0x74#8, 0x14#8]) (rb := rbd5) (hNoExt _) (by decide) (by decide) dec_je_14
  rw [show evalCond .e rbd5.rflags = true by simp [evalCond, hZfd5], ite_eq_left rfl,
      BitVec.add_assoc base 0xd5#64 _, BitVec.add_assoc base _ 0x14#64,
      show (0xd5#64 : BitVec 64) + BitVec.ofNat 64 [0x74#8, 0x14#8].length + 0x14#64 = 0xeb#64 from rfl] at sd5
  refine step_bind_c_spc (hAtCd 8 2 [0x74#8, 0x14#8] (by decide) rfl) sd5 (by sep_perm) ?_
  have seb := step_test_reg64_reg64 (cfg := runCfg) (pc := base + 0xeb#64) (bs := [0x48#8, 0x85#8, 0xc0#8]) (r1 := .rax) (r2 := .rax) (rb := rbd5) (hNoExt _) (by decide) (by decide) dec_test_rax_rax
  rw [hRegd5 .rax, show rbd3.readReg64 .rax = 0#64 by simp [rbd3, r64_write_eq_spc], hDfd5] at seb
  refine step_bind_exists_pure_c_spc (X86.Entails.trans hBeb (by
    have h0 := codeAt_slice_sub_spc (base := base + 0xeb#64) (full := [0x48#8, 0x85#8, 0xc0#8, 0x74#8, 0x27#8]) (off := 0) (len := 3) (by decide) rfl
    simpa [BitVec.add_zero] using h0)) seb (by sep_perm) fun rbee hAgee => ?_
  rw [BitVec.add_assoc, show (0xeb#64 : BitVec 64) + BitVec.ofNat 64 [0x48#8, 0x85#8, 0xc0#8].length = 0xee#64 from rfl]
  have hRegee : ∀ r, rbee.readReg64 r = rbd3.readReg64 r := fun r => by rw [← readReg64_of_agree0_lsd hAgee, readReg64_setRFlags, hRegd5]
  have hZfee : rbee.rflags.zf = true := by rw [← rflags_zf_of_agree_af_lsd hAgee]; simp [X86Regs.setRFlags, computeLogicFlags]
  have hDfee : rbee.rflags.df = false := by rw [← rflags_df_of_agree_af_lsd hAgee]; simp [X86Regs.setRFlags, computeLogicFlags]
  have see := step_jcc_rel (cfg := runCfg) (pc := base + 0xee#64) (cc := .e) (disp := 0x27#64) (bs := [0x74#8, 0x27#8]) (rb := rbee) (hNoExt _) (by decide) (by decide) dec_je_27
  rw [show evalCond .e rbee.rflags = true by simp [evalCond, hZfee], ite_eq_left rfl,
      BitVec.add_assoc base 0xee#64 _, BitVec.add_assoc base _ 0x27#64,
      show (0xee#64 : BitVec 64) + BitVec.ofNat 64 [0x74#8, 0x27#8].length + 0x27#64 = 0x117#64 from rfl] at see
  refine step_bind_c_spc (X86.Entails.trans hBeb (by
    have h3 := codeAt_slice_sub_spc (base := base + 0xeb#64) (full := [0x48#8, 0x85#8, 0xc0#8, 0x74#8, 0x27#8]) (off := 3) (len := 2) (by decide) rfl
    rw [BitVec.add_assoc, show (0xeb#64 : BitVec 64) + 3#64 = 0xee#64 from rfl] at h3; exact h3)) see (by sep_perm) ?_
  -- 0x117..0x140: unlock ReentrantLock + epilogue + ret
  have s117 := step_xor_reg32_self (cfg := runCfg) (pc := base + 0x117#64) (bs := [0x31#8, 0xc0#8]) (r := .rax) (rb := rbee) (hNoExt _) (by decide) (by decide) dec_xor_eax_eax
  rw [hDfee] at s117
  refine step_bind_exists_pure_c_spc (by simpa [BitVec.add_zero] using hAt117 0 2 [0x31#8, 0xc0#8] (by decide) rfl) s117 (by sep_perm) fun rb119 hAg119 => ?_
  rw [BitVec.add_assoc, show (0x117#64 : BitVec 64) + BitVec.ofNat 64 [0x31#8, 0xc0#8].length = 0x119#64 from rfl]
  have hReg119 : ∀ r, rb119.readReg64 r = (rbee.writeReg64 .rax 0#64).readReg64 r := fun r => by rw [← readReg64_of_agree0_lsd hAg119, readReg64_setRFlags]
  have hDf119 : rb119.rflags.df = false := by rw [← rflags_df_of_agree_af_lsd hAg119]; simp [X86Regs.setRFlags, computeLogicFlags]
  have s119 := step_mov_reg64_mem64 (cfg := runCfg) (pc := base + 0x119#64) (disp := 0xffffffffffffffd8#64) (bs := [0x48#8, 0x8b#8, 0x75#8, 0xd8#8]) (dst := .rsi) (base := .rbp) (rb := rb119) (q := .full) (v := stdoutGlobal) (hNoExt _) (by decide) (by decide) dec_mov_rsi_rbp28
  rw [hReg119 .rbp, show (rbee.writeReg64 .rax 0#64).readReg64 .rbp = rsp0 - 8#64 by simp [r64_write_eq_spc, hRegee .rbp, rbd3, rbcf, hRbp], hDisp.1] at s119
  refine step_bind_c_spc (hAt117 2 4 [0x48#8, 0x8b#8, 0x75#8, 0xd8#8] (by decide) rfl) s119 (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0x119#64 : BitVec 64) + BitVec.ofNat 64 [0x48#8, 0x8b#8, 0x75#8, 0xd8#8].length = 0x11d#64 from rfl]
  let rb11d := rb119.writeReg64 .rsi stdoutGlobal
  have s11d := step_dec_mem32_one_spc (cfg := runCfg) (pc := base + 0x11d#64) (disp := 0xc#64) (bs := [0xff#8, 0x4e#8, 0x0c#8]) (base := .rsi) (rb := rb11d) (hNoExt _) (by decide) (by decide) dec_dec_rsic
  dsimp only at s11d
  rw [show rb11d.readReg64 .rsi = stdoutGlobal by simp [rb11d, r64_write_eq_spc],
      show rb11d.rflags.df = false by simpa [rb11d, rflags_df_writeReg64_spc] using hDf119] at s11d
  generalize hrf120 : ({ (computeSub .D32 1#64 1#64 false false).2 with cf := rb11d.rflags.cf } : RFlags) = rf120 at s11d
  have hrf120_zf : rf120.zf = true := by rw [← hrf120]; exact dec_rf_zf_spc false _
  have hrf120_df : rf120.df = false := by rw [← hrf120]; exact dec_rf_df_spc false _
  refine step_bind_c_spc (hAt117 6 3 [0xff#8, 0x4e#8, 0x0c#8] (by decide) rfl) s11d (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0x11d#64 : BitVec 64) + BitVec.ofNat 64 [0xff#8, 0x4e#8, 0x0c#8].length = 0x120#64 from rfl]
  let rb120 := rb11d.setRFlags rf120
  have s120 := step_jcc_rel (cfg := runCfg) (pc := base + 0x120#64) (cc := .ne) (disp := 0x11#64) (bs := [0x75#8, 0x11#8]) (rb := rb120) (hNoExt _) (by decide) (by decide) dec_jne_11
  rw [show evalCond .ne rb120.rflags = false by simp [evalCond, rb120, X86Regs.setRFlags, hrf120_zf], ite_eq_right (fun h => absurd h Bool.false_ne_true),
      BitVec.add_assoc, show (0x120#64 : BitVec 64) + BitVec.ofNat 64 [0x75#8, 0x11#8].length = 0x122#64 from rfl] at s120
  refine step_bind_c_spc (hAt117 9 2 [0x75#8, 0x11#8] (by decide) rfl) s120 (by sep_perm) ?_
  have s122 := step_mov_mem64_imm_ptsTo_w5 (cfg := runCfg) (pc := base + 0x122#64) (disp := 0#64) (imm := 0#64)
    (bs := [0x48#8, 0xc7#8, 0x06#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8]) (base := .rsi) (rb := rb120) (oldV := tid) (hNoExt _) (by decide) (by decide) dec_mov_rsi0_0
  dsimp only at s122
  rw [show rb120.readReg64 .rsi + 0#64 = stdoutGlobal by rw [BitVec.add_zero]; simp [rb120, readReg64_setRFlags, rb11d, r64_write_eq_spc]] at s122
  refine step_bind_c_spc (hAt117 11 7 [0x48#8, 0xc7#8, 0x06#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8] (by decide) rfl) s122 (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0x122#64 : BitVec 64) + BitVec.ofNat 64 [0x48#8, 0xc7#8, 0x06#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8].length = 0x129#64 from rfl]
  have s129 := step_xor_reg32_self (cfg := runCfg) (pc := base + 0x129#64) (bs := [0x31#8, 0xc9#8]) (r := .rcx) (rb := rb120) (hNoExt _) (by decide) (by decide) dec_xor_ecx_ecx
  rw [show rb120.rflags.df = false by simp [rb120, rflags_df_setRFlags_spc, hrf120_df]] at s129
  refine step_bind_exists_pure_c_spc (hAt117 18 2 [0x31#8, 0xc9#8] (by decide) rfl) s129 (by sep_perm) fun rb12b hAg12b => ?_
  rw [BitVec.add_assoc, show (0x129#64 : BitVec 64) + BitVec.ofNat 64 [0x31#8, 0xc9#8].length = 0x12b#64 from rfl]
  have hReg12b : ∀ r, rb12b.readReg64 r = (rb120.writeReg64 .rcx 0#64).readReg64 r := fun r => by rw [← readReg64_of_agree0_lsd hAg12b, readReg64_setRFlags]
  have hDf12b : rb12b.rflags.df = false := by rw [← rflags_df_of_agree_af_lsd hAg12b]; simp [X86Regs.setRFlags, computeLogicFlags]
  have s12b := step_xchg_mem32_reg32 (cfg := runCfg) (pc := base + 0x12b#64) (disp := 8#64) (bs := [0x87#8, 0x4e#8, 0x08#8]) (base := .rsi) (r := .rcx) (rb := rb12b) (oldVal := 1#32) (hNoExt _) (by decide) (by decide) dec_xchg_rsi8_ecx
  dsimp only at s12b
  rw [hReg12b .rsi, hReg12b .rcx,
      show (rb120.writeReg64 .rcx 0#64).readReg64 .rsi = stdoutGlobal by simp [rb120, readReg64_setRFlags, rb11d, r64_write_eq_spc],
      show ((rb120.writeReg64 .rcx 0#64).readReg64 .rcx).truncate 32 = 0#32 by simp [r64_write_eq_spc],
      show (1#32 : BitVec 32).zeroExtend 64 = 1#64 from rfl] at s12b
  refine step_bind_c_spc (hAt117 20 3 [0x87#8, 0x4e#8, 0x08#8] (by decide) rfl) s12b (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0x12b#64 : BitVec 64) + BitVec.ofNat 64 [0x87#8, 0x4e#8, 0x08#8].length = 0x12e#64 from rfl]
  let rb12e := rb12b.writeReg64 .rcx 1#64
  have s12e := step_cmp_reg32_imm (cfg := runCfg) (pc := base + 0x12e#64) (imm := 2#64) (bs := [0x83#8, 0xf9#8, 0x02#8]) (r := .rcx) (rb := rb12e) (hNoExt _) (by decide) (by decide) dec_cmp_ecx_2
  rw [show rb12e.readReg64 .rcx = 1#64 by simp [rb12e, r64_write_eq_spc],
      show rb12e.rflags.df = false by simpa [rb12e, rflags_df_writeReg64_spc] using hDf12b,
      show ((1#64 : BitVec 64).truncate 32).zeroExtend 64 = 1#64 from rfl,
      show (2#64 &&& 4294967295#64 : BitVec 64) = 2#64 from rfl] at s12e
  generalize hrf131 : (computeSub .D32 1#64 2#64 false false).2 = rf131 at s12e
  have hrf131_zf : rf131.zf = false := by rw [← hrf131]; decide
  have hrf131_df : rf131.df = false := by rw [← hrf131]; decide
  refine step_bind_c_spc (hAt117 23 3 [0x83#8, 0xf9#8, 0x02#8] (by decide) rfl) s12e (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0x12e#64 : BitVec 64) + BitVec.ofNat 64 [0x83#8, 0xf9#8, 0x02#8].length = 0x131#64 from rfl]
  let rb131 := rb12e.setRFlags rf131
  have s131 := step_jcc_rel (cfg := runCfg) (pc := base + 0x131#64) (cc := .e) (disp := 0x55#64) (bs := [0x74#8, 0x55#8]) (rb := rb131) (hNoExt _) (by decide) (by decide) dec_je_55
  rw [show evalCond .e rb131.rflags = false by simp [evalCond, rb131, X86Regs.setRFlags, hrf131_zf], ite_eq_right (fun h => absurd h Bool.false_ne_true),
      BitVec.add_assoc, show (0x131#64 : BitVec 64) + BitVec.ofNat 64 [0x74#8, 0x55#8].length = 0x133#64 from rfl] at s131
  refine step_bind_c_spc (hAt117 26 2 [0x74#8, 0x55#8] (by decide) rfl) s131 (by sep_perm) ?_
  have s133 := step_add_reg64_imm (cfg := runCfg) (pc := base + 0x133#64) (imm := 0x30#64) (bs := [0x48#8, 0x83#8, 0xc4#8, 0x30#8]) (r := .rsp) (rb := rb131) (hNoExt _) (by decide) (by decide) dec_add_rsp_30
  rw [show rb131.readReg64 .rsp = rsp0 - 88#64 by simp [rb131, rb12e, readReg64_setRFlags, r64_write_eq_spc, hReg12b .rsp, rb120, rb11d, hReg119 .rsp, hRegee .rsp, rbd3, rbcf, hRsp],
      show rb131.rflags.df = false by simp [rb131, rflags_df_setRFlags_spc, hrf131_df],
      show rsp0 - 88#64 + 0x30#64 = rsp0 - 40#64 by bv_omega] at s133
  generalize hrf137 : (computeAdd .Q64 (rsp0 - 88#64) 0x30#64 false false).2 = rf137 at s133
  have hrf137_df : rf137.df = false := by rw [← hrf137]; exact computeAdd_df_spc _ _ _ _ _
  refine step_bind_c_spc (hAt117 28 4 [0x48#8, 0x83#8, 0xc4#8, 0x30#8] (by decide) rfl) s133 (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0x133#64 : BitVec 64) + BitVec.ofNat 64 [0x48#8, 0x83#8, 0xc4#8, 0x30#8].length = 0x137#64 from rfl]
  let rb37 := (rb131.writeReg64 .rsp (rsp0 - 40#64)).setRFlags rf137
  have s37 := step_pop_reg64 (cfg := runCfg) (pc := base + 0x137#64) (bs := [0x5b#8]) (dst := .rbx) (rb := rb37) (q := .full) (v := sRbx) (hNoExt _) (by decide) (by decide) dec_pop_rbx
  dsimp only at s37; rw [show rb37.readReg64 .rsp = rsp0 - 40#64 by simp [rb37, readReg64_setRFlags, r64_write_eq_spc], show rsp0 - 40#64 + 8#64 = rsp0 - 32#64 by bv_omega] at s37
  refine step_bind_c_spc (hAt117 32 1 [0x5b#8] (by decide) rfl) s37 (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0x137#64 : BitVec 64) + BitVec.ofNat 64 [0x5b#8].length = 0x138#64 from rfl]
  let rb38 := (rb37.writeReg64 .rsp (rsp0 - 32#64)).writeReg64 .rbx sRbx
  have s38 := step_pop_reg64 (cfg := runCfg) (pc := base + 0x138#64) (bs := [0x41#8, 0x5c#8]) (dst := .r12) (rb := rb38) (q := .full) (v := sR12) (hNoExt _) (by decide) (by decide) dec_pop_r12
  dsimp only at s38; rw [show rb38.readReg64 .rsp = rsp0 - 32#64 by simp [rb38, r64_write_eq_spc], show rsp0 - 32#64 + 8#64 = rsp0 - 24#64 by bv_omega] at s38
  refine step_bind_c_spc (hAt117 33 2 [0x41#8, 0x5c#8] (by decide) rfl) s38 (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0x138#64 : BitVec 64) + BitVec.ofNat 64 [0x41#8, 0x5c#8].length = 0x13a#64 from rfl]
  let rb3a := (rb38.writeReg64 .rsp (rsp0 - 24#64)).writeReg64 .r12 sR12
  have s3a := step_pop_reg64 (cfg := runCfg) (pc := base + 0x13a#64) (bs := [0x41#8, 0x5e#8]) (dst := .r14) (rb := rb3a) (q := .full) (v := sR14) (hNoExt _) (by decide) (by decide) dec_pop_r14
  dsimp only at s3a; rw [show rb3a.readReg64 .rsp = rsp0 - 24#64 by simp [rb3a, r64_write_eq_spc], show rsp0 - 24#64 + 8#64 = rsp0 - 16#64 by bv_omega] at s3a
  refine step_bind_c_spc (hAt117 35 2 [0x41#8, 0x5e#8] (by decide) rfl) s3a (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0x13a#64 : BitVec 64) + BitVec.ofNat 64 [0x41#8, 0x5e#8].length = 0x13c#64 from rfl]
  let rb3c := (rb3a.writeReg64 .rsp (rsp0 - 16#64)).writeReg64 .r14 sR14
  have s3c := step_pop_reg64 (cfg := runCfg) (pc := base + 0x13c#64) (bs := [0x41#8, 0x5f#8]) (dst := .r15) (rb := rb3c) (q := .full) (v := sR15) (hNoExt _) (by decide) (by decide) dec_pop_r15
  dsimp only at s3c; rw [show rb3c.readReg64 .rsp = rsp0 - 16#64 by simp [rb3c, r64_write_eq_spc], show rsp0 - 16#64 + 8#64 = rsp0 - 8#64 by bv_omega] at s3c
  refine step_bind_c_spc (hAt117 37 2 [0x41#8, 0x5f#8] (by decide) rfl) s3c (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0x13c#64 : BitVec 64) + BitVec.ofNat 64 [0x41#8, 0x5f#8].length = 0x13e#64 from rfl]
  let rb3e := (rb3c.writeReg64 .rsp (rsp0 - 8#64)).writeReg64 .r15 sR15
  have s3e := step_pop_reg64 (cfg := runCfg) (pc := base + 0x13e#64) (bs := [0x5d#8]) (dst := .rbp) (rb := rb3e) (q := .full) (v := sRbp) (hNoExt _) (by decide) (by decide) dec_pop_rbp
  dsimp only at s3e; rw [show rb3e.readReg64 .rsp = rsp0 - 8#64 by simp [rb3e, r64_write_eq_spc], show rsp0 - 8#64 + 8#64 = rsp0 by bv_omega] at s3e
  refine step_bind_c_spc (hAt117 39 1 [0x5d#8] (by decide) rfl) s3e (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0x13e#64 : BitVec 64) + BitVec.ofNat 64 [0x5d#8].length = 0x13f#64 from rfl]
  let rb3f := (rb3e.writeReg64 .rsp rsp0).writeReg64 .rbp sRbp
  have s3f := step_ret (cfg := runCfg) (pc := base + 0x13f#64) (rb := rb3f) (retAddr := retAddr) (q := .full) (hNoExt _)
  rw [show rb3f.readReg64 .rsp = rsp0 by simp [rb3f, r64_write_eq_spc]] at s3f
  refine step_bind_c_spc (hAt117 40 1 [0xc3#8] (by decide) rfl) s3f (by unfold X86.retSlot; sep_perm) ?_
  let rbOut := rb3f.writeReg64 .rsp (rsp0 + 8#64)
  refine X86.Reaches.bupd_left (bupd_bind_spc
    (X86.Entails.trans (by sep_perm) (bupd_ptsToU64_head_spc (rsp0 - 8#64) sRbp))
    (bupd_bind_spc (X86.Entails.trans (by sep_perm) (bupd_ptsToU64_head_spc (rsp0 - 16#64) sR15))
    (bupd_bind_spc (X86.Entails.trans (by sep_perm) (bupd_ptsToU64_head_spc (rsp0 - 24#64) sR14))
    (bupd_bind_spc (X86.Entails.trans (by sep_perm) (bupd_ptsToU64_head_spc (rsp0 - 32#64) sR12))
    (bupd_bind_spc (X86.Entails.trans (by sep_perm) (bupd_ptsToU64_head_spc (rsp0 - 40#64) sRbx))
    (bupd_bind_spc (X86.Entails.trans (by sep_perm) (bupd_ptsToU64_head_spc (rsp0 - 48#64) stdoutGlobal))
    (bupd_bind_spc (X86.Entails.trans (by sep_perm) (bupd_ptsToU64_head_spc (rsp0 - 56#64) 0#64))
      (X86.Entails.trans (by sep_perm) (bupd_ptsToU64_head_spc (rsp0 - 64#64) (rsp0 - 48#64)))))))))) ?_
  refine reaches_done_spc ?_
  refine X86.pure_sepConj_intro_left rfl ?_
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rbOut)
  refine X86.pure_sepConj_intro_left
    ⟨by simp [rbOut, r64_write_eq_spc],
     by simp [rbOut, rb3f, rb3e, rb3c, rb3a, rb38, rb37, rb131, rb12e, readReg64_setRFlags, r64_write_eq_spc, hReg12b .rax, rb120, rb11d, hReg119 .rax],
     by simp [rbOut, rb3f, rb3e, rb3c, rb3a, rb38, r64_write_eq_spc],
     by simp [rbOut, rb3f, r64_write_eq_spc],
     by simp [rbOut, rb3f, rb3e, rb3c, rb3a, r64_write_eq_spc],
     by simp [rbOut, rb3f, rb3e, rb3c, rb3a, rb38, rb37, rb131, rb12e, readReg64_setRFlags, r64_write_eq_spc, hReg12b .r13, rb120, rb11d, hReg119 .r13, hRegee .r13, rbd3, rbcf],
     by simp [rbOut, rb3f, rb3e, rb3c, r64_write_eq_spc],
     by simp [rbOut, rb3f, rb3e, r64_write_eq_spc],
     by simp [rbOut, rb3f, rb3e, rb3c, rb3a, rb38, rb37, rflags_df_writeReg64_spc, rflags_df_setRFlags_spc, hrf137_df]⟩
    ?_
  refine X86.Entails.trans (by unfold X86.retSlot; sep_perm :
    _ ⊢ (X86.regsOwn rbOut ∗ X86.retSlot rsp0 retAddr ∗
         X86.ptsToU64 stdoutGlobal .full 0#64 ∗ X86.ptsToU32 (stdoutGlobal + 8#64) .full 0#32 ∗
         X86.ptsToU32 (stdoutGlobal + 0xc#64) .full 0#32 ∗
         X86.ptsToUninit (rsp0 - 8#64) 8 ∗ X86.ptsToUninit (rsp0 - 16#64) 8 ∗
         X86.ptsToUninit (rsp0 - 24#64) 8 ∗ X86.ptsToUninit (rsp0 - 32#64) 8 ∗
         X86.ptsToUninit (rsp0 - 40#64) 8 ∗ X86.ptsToUninit (rsp0 - 48#64) 8 ∗
         X86.ptsToUninit (rsp0 - 56#64) 8 ∗ X86.ptsToUninit (rsp0 - 64#64) 8) ∗
         X86.codeAt base slice) (X86.sepConj_elim_left _ _)

public section

/-- Callee `FnSpec` for `core::fmt::write(adapterPtr, vtablePtr, args0, args1)` returning `0` (`Ok`),
    preserving `adapterPtr ↦ holderPtr`, `adapterPtr + 8 ↦ 0`, and `holderPtr ↦ stdoutGlobal`. -/
@[expose] def coreFmtWriteStdoutOkFnSpec (adapterPtr holderPtr vtablePtr stdoutGlobal args0 args1 : BitVec 64)
    (P Q : X86.SepProp) (stackNeed : Nat) (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | [.int .w64 a0, .int .w64 a1, .int .w64 a2, .int .w64 a3, _, _] =>
          ⌜a0 = adapterPtr ∧ a1 = vtablePtr ∧ a2 = args0 ∧ a3 = args1⌝ ∗
          X86.ptsToU64 adapterPtr .full holderPtr ∗
          X86.ptsToU64 (adapterPtr + 8#64) .full 0#64 ∗
          X86.ptsToU64 holderPtr .full stdoutGlobal ∗ P
        | _ => ⌜False⌝
      post := fun _ rets =>
        ⌜rets = [.int .w64 0#64]⌝ ∗
        X86.ptsToU64 adapterPtr .full holderPtr ∗
        X86.ptsToU64 (adapterPtr + 8#64) .full 0#64 ∗
        X86.ptsToU64 holderPtr .full stdoutGlobal ∗ Q }

set_option maxHeartbeats 400000 in
/-- Placement-generic proof of `(&Stdout as io::Write)::write_fmt` on the uncontended fast path
    (initialized non-zero thread ID, unlocked `ReentrantLock`, `core::fmt::write` returns `Ok`). -/
theorem stdoutRefWriteFmt_fast_fnSpecAt {runCfg : RunCfg}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (stdoutRefPtr stdoutHandlePtr stdoutGlobal args0 args1 tp tid : BitVec 64)
    (qSelf qTid : Dfrac) (P Q : X86.SepProp)
    (fmtWriteStackNeed stackNeed : Nat)
    (hTidNe : tid ≠ 0#64)
    (hStackMin : 112 ≤ stackNeed)
    (hFmtWriteStack : fmtWriteStackNeed + 96 ≤ stackNeed)
    (hCode : ctx ⊢ CodeAtomLoaded stdoutRefWriteFmtAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hDefId : pl.isUndefWeakTarget (.sym threadCurrentIdSym false) = false)
    (hFmtDef : pl.isUndefWeakTarget (.sym coreFmtWriteSym false) = false)
    (hFmtGot : ctx ⊢ GotSlotFrozen pl (.sym coreFmtWriteSym false))
    (hFmtWrite : ∀ (adapterPtr holderPtr : BitVec 64),
      FnSpecAt runCfg (pl.symAddr coreFmtWriteSym) ctx
        (coreFmtWriteStdoutOkFnSpec adapterPtr holderPtr
          (pl.atomAddr stdoutLockFmtVtableAtom.id) stdoutGlobal args0 args1
          (X86.ptsToU64 tp qSelf tp ∗ X86.ptsToU64 (tp + pl.symAddr threadCurrentIdSym) qTid tid ∗ P)
          (X86.ptsToU64 tp qSelf tp ∗ X86.ptsToU64 (tp + pl.symAddr threadCurrentIdSym) qTid tid ∗ Q)
          fmtWriteStackNeed (some tp))) :
    FnSpecAt runCfg (pl.atomAddr stdoutRefWriteFmtAtom.id) ctx
      (stdoutRefWriteFmtOkFnSpec stdoutRefPtr stdoutHandlePtr stdoutGlobal args0 args1
        (X86.ptsToU64 tp qSelf tp ∗ X86.ptsToU64 (tp + pl.symAddr threadCurrentIdSym) qTid tid ∗
         X86.ptsToU64 stdoutGlobal .full 0#64 ∗ X86.ptsToU32 (stdoutGlobal + 8#64) .full 0#32 ∗
         X86.ptsToU32 (stdoutGlobal + 0xc#64) .full 0#32 ∗ P)
        (X86.ptsToU64 tp qSelf tp ∗ X86.ptsToU64 (tp + pl.symAddr threadCurrentIdSym) qTid tid ∗
         X86.ptsToU64 stdoutGlobal .full 0#64 ∗ X86.ptsToU32 (stdoutGlobal + 8#64) .full 0#32 ∗
         X86.ptsToU32 (stdoutGlobal + 0xc#64) .full 0#32 ∗ Q)
        stackNeed (some tp)) := by
  let base := pl.atomAddr stdoutRefWriteFmtAtom.id
  intro rb0 retAddr cap hAlign0 hDf0 hCap
  dsimp only [stdoutRefWriteFmtOkFnSpec] at hCap ⊢
  rw [Helpers.readCallConvArgs_sysv6]; dsimp only
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (ctx ∗ ⌜rb0.readReg64 .rdi = stdoutRefPtr ∧ rb0.readReg64 .rsi = args0 ∧ rb0.readReg64 .rdx = args1⌝ ∗ _)) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ (X86.Entails.of_eq (X86.pers_dup ctx))) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ hCode)) ?_
  refine X86.Reaches.mono_pre (by sep_perm) ?_
  refine reaches_of_codeAtomLoaded fun slice hReal => ?_
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (⌜rb0.readReg64 .rdi = stdoutRefPtr ∧ rb0.readReg64 .rsi = args0 ∧ rb0.readReg64 .rdx = args1⌝ ∗
         X86.stackBytes (rb0.readReg64 .rsp) cap ∗
         X86.codeAt base slice ∗ ctx ∗ tlsRes (some tp) ∗ x86V4Arch.ditInv .erased ∗
         X86.regsOwn rb0 ∗ X86.retSlot (rb0.readReg64 .rsp) retAddr ∗
         X86.ptsToU64 stdoutRefPtr .full stdoutHandlePtr ∗
         X86.ptsToU64 stdoutHandlePtr .full stdoutGlobal ∗
         X86.ptsToU64 tp qSelf tp ∗ X86.ptsToU64 (tp + pl.symAddr threadCurrentIdSym) qTid tid ∗
         X86.ptsToU64 stdoutGlobal .full 0#64 ∗ X86.ptsToU32 (stdoutGlobal + 8#64) .full 0#32 ∗
         X86.ptsToU32 (stdoutGlobal + 0xc#64) .full 0#32 ∗ P)) ?_
  refine X86.reaches_pure_elim fun ⟨hRdi0, hRsi0, hRdx0⟩ => ?_
  refine reaches_stackBytes_bounds fun hRspCap hCapLe64 => ?_
  let rsp0 := rb0.readReg64 .rsp
  have hCapGe88 : 88 ≤ cap := by omega
  have hRspGe96 : 96 ≤ rsp0.toNat := by dsimp only [rsp0]; omega
  have hAlign16_88 : X86.rspAligned16 (rsp0 - 88#64) := by
    rw [show rsp0 - 88#64 = (rsp0 - 8#64) - 80#64 by bv_omega]
    have h8 := rspAlignedEntry_sub8_aligned16 hAlign0 (by omega)
    exact rspAligned16_sub_aligned16 h8 (by decide) (by rw [bv64_toNat_sub_of_le (by omega)]; omega)
  have hRspGe8_88 : 8 ≤ (rsp0 - 88#64).toNat := by rw [bv64_toNat_sub_of_le (by omega)]; omega
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ (X86.Entails.of_eq (stack_split_88_wf_spc rsp0 cap hCapGe88 hCapLe64))) ?_
  -- Part 1 (0x00..0x1b)
  have hp1 := wf_part1_00_1b (stdoutHandlePtr := stdoutHandlePtr) (stdoutGlobal := stdoutGlobal)
    hReal hNoExt hRdi0 hRsi0 hRdx0 hDf0
  refine step_call_bind_frame_w5 (PFrame := ctx ∗ tlsRes (some tp) ∗ x86V4Arch.ditInv .erased ∗
      X86.retSlot rsp0 retAddr ∗ X86.ptsToU64 tp qSelf tp ∗
      X86.ptsToU64 (tp + pl.symAddr threadCurrentIdSym) qTid tid ∗
      X86.ptsToU64 stdoutGlobal .full 0#64 ∗ X86.ptsToU32 (stdoutGlobal + 8#64) .full 0#32 ∗
      X86.ptsToU32 (stdoutGlobal + 0xc#64) .full 0#32 ∗ P ∗
      X86.ptsToUninit (rsp0 - 48#64) 8 ∗ X86.ptsToUninit (rsp0 - 56#64) 8 ∗
      X86.ptsToUninit (rsp0 - 64#64) 8 ∗ X86.ptsToUninit (rsp0 - 88#64) 24 ∗
      X86.stackBytes (rsp0 - 88#64) (cap - 88))
    (by sep_perm) hp1 fun rb1 => ?_
  refine X86.Reaches.mono_pre (by sep_perm) ?_
  refine X86.reaches_pure_elim fun ⟨hRsp1, hRbp1, hRbx1, hR14_1, hR15_1, hR13_1, hDf1⟩ => ?_
  -- TLSGD (0x1b..0x2b)
  let rTls : RelocSite := { offset := 0x1f, kind := .tlsgd, target := .sym threadCurrentIdSym false, addend := -4 }
  have hTls := step_tlsgd_le16_w5 (cfg := runCfg) (pl := pl) (ctx := ctx) (atom := stdoutRefWriteFmtAtom)
    (r := rTls) (tp := tp) (dqFs := .discarded) (qSelf := qSelf) (rb := rb1)
    hCode List.mem_cons_self rfl rfl hNoExt
  dsimp only at hTls
  have hTlsTgt : pl.codeTargetBase rTls.target = pl.symAddr threadCurrentIdSym := by
    simp [rTls, X86.ObjLink.LinkPlacement.codeTargetBase, X86.ObjLink.LinkPlacement.targetBase, hDefId]
  rw [show (BitVec.ofNat 64 (rTls.offset - 4) : BitVec 64) = 0x1b#64 from rfl,
      BitVec.add_assoc, show (0x1b#64 : BitVec 64) + 16#64 = 0x2b#64 from rfl, hTlsTgt] at hTls
  dsimp only [tlsRes]
  refine X86.Reaches.mono_pre
    (X86.Entails.trans (by sep_perm : _ ⊢ ctx ∗ _)
      (X86.Entails.trans (X86.sepConj_mono_left _ (X86.Entails.of_eq (X86.pers_dup ctx))) (by sep_perm)))
    (X86.Reaches.trans (X86.Reaches.frame
      (R := ctx ∗ X86.codeAt base slice ∗ X86.ptsToU64 stdoutRefPtr .full stdoutHandlePtr ∗
        X86.ptsToU64 stdoutHandlePtr .full stdoutGlobal ∗
        X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
        X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r15) ∗
        X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .r14) ∗
        X86.ptsToU64 (rsp0 - 32#64) .full (rb0.readReg64 .r12) ∗
        X86.ptsToU64 (rsp0 - 40#64) .full (rb0.readReg64 .rbx) ∗
        x86V4Arch.ditInv .erased ∗ X86.retSlot rsp0 retAddr ∗
        X86.ptsToU64 (tp + pl.symAddr threadCurrentIdSym) qTid tid ∗
        X86.ptsToU64 stdoutGlobal .full 0#64 ∗ X86.ptsToU32 (stdoutGlobal + 8#64) .full 0#32 ∗
        X86.ptsToU32 (stdoutGlobal + 0xc#64) .full 0#32 ∗ P ∗
        X86.ptsToUninit (rsp0 - 48#64) 8 ∗ X86.ptsToUninit (rsp0 - 56#64) 8 ∗
        X86.ptsToUninit (rsp0 - 64#64) 8 ∗ X86.ptsToUninit (rsp0 - 88#64) 24 ∗
        X86.stackBytes (rsp0 - 88#64) (cap - 88)) hTls)
      fun _ => X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
        (X86.reaches_pure_elim fun hpc => ?_))
  subst hpc
  let rb2b := rb1.writeReg64 .rax (tp + pl.symAddr threadCurrentIdSym)
  -- Part 2 (0x2b..0x84)
  have hp2 := wf_part2_2b_84 (rb1 := rb2b) (tidSlot := tp + pl.symAddr threadCurrentIdSym)
    (stdoutGlobal := stdoutGlobal) (qTid := qTid) hReal hNoExt
    (by simp [rb2b, r64_write_eq_spc]) (by simp [rb2b, r64_write_eq_spc, hR15_1])
    (by simpa [rb2b, rflags_df_writeReg64_spc] using hDf1) hTidNe
  refine step_call_bind_frame_w5 (PFrame := ctx ∗ X86.fsBaseOwnAt .discarded tp ∗ x86V4Arch.ditInv .erased ∗
      X86.retSlot rsp0 retAddr ∗ X86.ptsToU64 stdoutRefPtr .full stdoutHandlePtr ∗
      X86.ptsToU64 stdoutHandlePtr .full stdoutGlobal ∗ X86.ptsToU64 tp qSelf tp ∗
      X86.ptsToU32 (stdoutGlobal + 8#64) .full 0#32 ∗ X86.ptsToU32 (stdoutGlobal + 0xc#64) .full 0#32 ∗ P ∗
      X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗ X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r15) ∗
      X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .r14) ∗ X86.ptsToU64 (rsp0 - 32#64) .full (rb0.readReg64 .r12) ∗
      X86.ptsToU64 (rsp0 - 40#64) .full (rb0.readReg64 .rbx) ∗
      X86.ptsToUninit (rsp0 - 48#64) 8 ∗ X86.ptsToUninit (rsp0 - 56#64) 8 ∗
      X86.ptsToUninit (rsp0 - 64#64) 8 ∗ X86.ptsToUninit (rsp0 - 88#64) 24 ∗
      X86.stackBytes (rsp0 - 88#64) (cap - 88))
    (by sep_perm) hp2 fun rb2 => ?_
  refine X86.Reaches.mono_pre (by sep_perm) ?_
  refine X86.reaches_pure_elim fun ⟨hRsp2, hRbp2, hRbx2, hR12_2, hR13_2, hR14_2, hR15_2, hDf2⟩ => ?_
  have hRsp2' : rb2.readReg64 .rsp = rsp0 - 88#64 := by rw [hRsp2]; simp [rb2b, r64_write_eq_spc, hRsp1, rsp0]
  have hRbp2' : rb2.readReg64 .rbp = rsp0 - 8#64 := by rw [hRbp2]; simp [rb2b, r64_write_eq_spc, hRbp1, rsp0]
  -- Part 3 (0x84..0xb6)
  have hp3 := wf_part3_84_b6 hReal hNoExt hRsp2' hRbp2' hR12_2 hR15_2 hDf2
  refine step_call_bind_frame_w5 (PFrame := ctx ∗ X86.fsBaseOwnAt .discarded tp ∗ x86V4Arch.ditInv .erased ∗
      X86.retSlot rsp0 retAddr ∗ X86.ptsToU64 stdoutRefPtr .full stdoutHandlePtr ∗
      X86.ptsToU64 stdoutHandlePtr .full stdoutGlobal ∗ X86.ptsToU64 tp qSelf tp ∗
      X86.ptsToU64 (tp + pl.symAddr threadCurrentIdSym) qTid tid ∗ P ∗
      X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗ X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r15) ∗
      X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .r14) ∗ X86.ptsToU64 (rsp0 - 32#64) .full (rb0.readReg64 .r12) ∗
      X86.ptsToU64 (rsp0 - 40#64) .full (rb0.readReg64 .rbx) ∗
      X86.ptsToUninit (rsp0 - 88#64) 24 ∗ X86.stackBytes (rsp0 - 88#64) (cap - 88))
    (by sep_perm) hp3 fun rb3 => ?_
  refine X86.Reaches.mono_pre (by sep_perm) ?_
  refine X86.reaches_pure_elim fun ⟨hRsp3, hRbp3, hRbx3, _, hR13_3, hR14_3, _, hDf3⟩ => ?_
  -- 0xb6..0xbd: lea rsi, [rip + vtable]
  let rVt : RelocSite := { offset := 0xb9, kind := .pc32, target := .atom stdoutLockFmtVtableAtom.id 0, addend := -4 }
  have hPcVt := codeAt_pc32_bytes hReal (r := rVt) wf_pc32_b6_ok.2.2.1 (Or.inl rfl) wf_reloc_b9_notTls
    (off := 0xb6) (len := 7) (by decide) (by decide) wf_pc32_b6_ok.1 wf_pc32_b6_ok.2.1 (Or.inl rfl)
  obtain ⟨hwLenVt, hTgtVt, hCodeB6⟩ := hPcVt
  have hw4Vt : ∃ b0 b1 b2 b3, (slice.drop 0xb9).take 4 = [b0, b1, b2, b3] := by
    match h : (slice.drop 0xb9).take 4, hwLenVt with
    | [b0, b1, b2, b3], _ => exact ⟨b0, b1, b2, b3, rfl⟩
  obtain ⟨b0, b1, b2, b3, hwEqVt⟩ := hw4Vt
  rw [hwEqVt] at hTgtVt hCodeB6
  rw [wf_pc32_b6_ok.2.2.2.1, wf_pc32_b6_ok.2.2.2.2, List.append_nil, List.cons_append, List.cons_append, List.cons_append, List.nil_append] at hCodeB6
  have hVtAddr : base + 0xb6#64 + BitVec.ofNat 64 ([0x48#8, 0x8d#8, 0x35#8, b0, b1, b2, b3] : List (BitVec 8)).length +
      (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 = pl.atomAddr stdoutLockFmtVtableAtom.id := by
    rw [show ([0x48#8, 0x8d#8, 0x35#8, b0, b1, b2, b3] : List (BitVec 8)).length = 7 from rfl,
        BitVec.add_assoc base 0xb6#64 7#64, show (0xb6#64 : BitVec 64) + 7#64 = 0xbd#64 from rfl]
    simpa [base, rVt, X86.ObjLink.LinkPlacement.codeTargetBase, X86.ObjLink.LinkPlacement.targetBase,
      X86.ObjLink.LinkPlacement.isUndefWeakTarget] using hTgtVt
  have sb6 := step_lea_rip (cfg := runCfg) (pc := base + 0xb6#64) (disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64)
    (bs := [0x48#8, 0x8d#8, 0x35#8, b0, b1, b2, b3]) (dst := .rsi) (rb := rb3) (hNoExt _) (by simp) (by simp) (decode_lea_rsi_rip_spc b0 b1 b2 b3)
  rw [hVtAddr] at sb6
  refine step_bind_c_spc hCodeB6 sb6 (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0xb6#64 : BitVec 64) + BitVec.ofNat 64 ([0x48#8, 0x8d#8, 0x35#8, b0, b1, b2, b3] : List (BitVec 8)).length = 0xbd#64 from rfl]
  let rbbd := rb3.writeReg64 .rsi (pl.atomAddr stdoutLockFmtVtableAtom.id)
  -- 0xbd..0xc7: lea rdi, [rbp-0x38]; mov rdx, r14; mov rcx, rbx
  have hBbd : X86.codeAt base slice ⊢ X86.codeAt (base + 0xbd#64) [0x48#8, 0x8d#8, 0x7d#8, 0xc8#8, 0x4c#8, 0x89#8, 0xf2#8, 0x48#8, 0x89#8] :=
    codeAt_atom_noReloc_eq hReal wf_sub_bd_c6.1 wf_sub_bd_c6.2.1 wf_sub_bd_c6.2.2
  have sbd := step_lea_baseDisp (cfg := runCfg) (pc := base + 0xbd#64) (disp := 0xffffffffffffffc8#64) (bs := [0x48#8, 0x8d#8, 0x7d#8, 0xc8#8]) (dst := .rdi) (base := .rbp) (rb := rbbd) (hNoExt _) (by decide) (by decide) dec_lea_rdi_rbp38
  rw [show rbbd.readReg64 .rbp = rsp0 - 8#64 by simp [rbbd, r64_write_eq_spc, hRbp3], (bv64_rbp_disp_spc rsp0).2.2] at sbd
  refine step_bind_c_spc (X86.Entails.trans hBbd (by
    have h0 := codeAt_slice_sub_spc (base := base + 0xbd#64) (full := [0x48#8, 0x8d#8, 0x7d#8, 0xc8#8, 0x4c#8, 0x89#8, 0xf2#8, 0x48#8, 0x89#8]) (off := 0) (len := 4) (by decide) rfl
    simpa [BitVec.add_zero] using h0)) sbd (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0xbd#64 : BitVec 64) + BitVec.ofNat 64 [0x48#8, 0x8d#8, 0x7d#8, 0xc8#8].length = 0xc1#64 from rfl]
  let rbc1 := rbbd.writeReg64 .rdi (rsp0 - 64#64)
  have sc1 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0xc1#64) (bs := [0x4c#8, 0x89#8, 0xf2#8]) (dst := .rdx) (src := .r14) (rb := rbc1) (hNoExt _) (by decide) (by decide) dec_mov_rdx_r14
  rw [show rbc1.readReg64 .r14 = args0 by simp [rbc1, rbbd, r64_write_eq_spc, hR14_3, hR14_2, rb2b, hR14_1]] at sc1
  refine step_bind_c_spc (X86.Entails.trans hBbd (by
    have h4 := codeAt_slice_sub_spc (base := base + 0xbd#64) (full := [0x48#8, 0x8d#8, 0x7d#8, 0xc8#8, 0x4c#8, 0x89#8, 0xf2#8, 0x48#8, 0x89#8]) (off := 4) (len := 3) (by decide) rfl
    rw [BitVec.add_assoc, show (0xbd#64 : BitVec 64) + 4#64 = 0xc1#64 from rfl] at h4; exact h4)) sc1 (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0xc1#64 : BitVec 64) + BitVec.ofNat 64 [0x4c#8, 0x89#8, 0xf2#8].length = 0xc4#64 from rfl]
  let rbc4 := rbc1.writeReg64 .rdx args0
  have sc4 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0xc4#64) (bs := [0x48#8, 0x89#8, 0xd9#8]) (dst := .rcx) (src := .rbx) (rb := rbc4) (hNoExt _) (by decide) (by decide) dec_mov_rcx_rbx
  rw [show rbc4.readReg64 .rbx = args1 by simp [rbc4, rbc1, rbbd, r64_write_eq_spc, hRbx3, hRbx2, rb2b, hRbx1]] at sc4
  refine step_bind_c_spc (wf_code_c4 hReal) sc4 (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0xc4#64 : BitVec 64) + BitVec.ofNat 64 [0x48#8, 0x89#8, 0xd9#8].length = 0xc7#64 from rfl]
  let rbc7 := rbc4.writeReg64 .rcx args1
  -- 0xc7..0xcd: GOT call to core::fmt::write
  obtain ⟨s1, s2, s3, s4, s5, s6, hs6, hChk6⟩ := (wf_reloc_c9 hReal).2
  have hCodeC7 : X86.codeAt base slice ⊢ X86.codeAt (base + 0xc7#64) [s1, s2, s3, s4, s5, s6] := by
    have hSub := codeAt_atom_subslice hReal (off := 0xc7) (len := 6) (by decide +kernel)
    rw [hs6] at hSub; exact hSub
  let rC9 : RelocSite := { offset := 0xc9, kind := .gotpcrel, target := .sym coreFmtWriteSym false, addend := -4 }
  let fnSpec := coreFmtWriteStdoutOkFnSpec (rsp0 - 64#64) (rsp0 - 48#64)
    (pl.atomAddr stdoutLockFmtVtableAtom.id) stdoutGlobal args0 args1
    (X86.ptsToU64 tp qSelf tp ∗ X86.ptsToU64 (tp + pl.symAddr threadCurrentIdSym) qTid tid ∗ P)
    (X86.ptsToU64 tp qSelf tp ∗ X86.ptsToU64 (tp + pl.symAddr threadCurrentIdSym) qTid tid ∗ Q)
    fmtWriteStackNeed (some tp)
  have hCallC7 := step_got_call (runCfg := runCfg) (pl := pl) (base := base) (off := 0xc7) (r := rC9)
    (s1 := s1) (s2 := s2) (s3 := s3) (s4 := s4) (s5 := s5) (s6 := s6) (ctx := ctx)
    (fnSpec := fnSpec) (rb := rbc7) (cap := cap - 88)
    (hNoExt _) (hNoExt _) rfl rfl rfl hFmtDef hFmtGot
    (by dsimp only [fnSpec, coreFmtWriteStdoutOkFnSpec, sysv6Cc, mkX86Cc]; simp)
    (by rw [show rbc7.readReg64 .rsp = rsp0 - 88#64 by simp [rbc7, rbc4, rbc1, rbbd, r64_write_eq_spc, hRsp3]]; exact hAlign16_88)
    (by rw [show rbc7.readReg64 .rsp = rsp0 - 88#64 by simp [rbc7, rbc4, rbc1, rbbd, r64_write_eq_spc, hRsp3]]; exact hRspGe8_88)
    (by simp [rbc7, rbc4, rbc1, rbbd, rflags_df_writeReg64_spc, hDf3])
    (by change fmtWriteStackNeed + 8 ≤ cap - 88; omega)
    (by change FnSpecAt runCfg (pl.codeTargetBase rC9.target) ctx fnSpec
        rw [show pl.codeTargetBase rC9.target = pl.symAddr coreFmtWriteSym by
              simp [rC9, X86.ObjLink.LinkPlacement.codeTargetBase, X86.ObjLink.LinkPlacement.targetBase, hFmtDef]]
        exact hFmtWrite (rsp0 - 64#64) (rsp0 - 48#64))
    hChk6
  dsimp only [fnSpec, coreFmtWriteStdoutOkFnSpec] at hCallC7
  rw [show rbc7.readReg64 .rsp = rsp0 - 88#64 by simp [rbc7, rbc4, rbc1, rbbd, r64_write_eq_spc, hRsp3],
      show (BitVec.ofNat 64 (0xc7 + 6) : BitVec 64) = 0xcd#64 from rfl] at hCallC7
  have hDitDup : x86V4Arch.ditInv .erased = (x86V4Arch.ditInv .erased ∗ x86V4Arch.ditInv .erased) := by
    change X86.emp = (X86.emp ∗ X86.emp); simp
  refine step_call_bind_frame_w5 (PFrame := X86.codeAt base slice ∗ ctx ∗ x86V4Arch.ditInv .erased ∗
      X86.retSlot rsp0 retAddr ∗ X86.ptsToU64 stdoutRefPtr .full stdoutHandlePtr ∗
      X86.ptsToU64 stdoutHandlePtr .full stdoutGlobal ∗
      X86.ptsToU64 stdoutGlobal .full tid ∗ X86.ptsToU32 (stdoutGlobal + 8#64) .full 1#32 ∗
      X86.ptsToU32 (stdoutGlobal + 0xc#64) .full 1#32 ∗
      X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗ X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r15) ∗
      X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .r14) ∗ X86.ptsToU64 (rsp0 - 32#64) .full (rb0.readReg64 .r12) ∗
      X86.ptsToU64 (rsp0 - 40#64) .full (rb0.readReg64 .rbx) ∗ X86.ptsToUninit (rsp0 - 88#64) 24)
    (by
      rw [Helpers.readCallConvArgs_sysv6]; dsimp only
      refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.codeAt base slice ∗ ctx ∗ x86V4Arch.ditInv .erased) ∗ _) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _
        (X86.sepConj_mono (X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup _)) (X86.sepConj_mono_left _ hCodeC7))
          (X86.sepConj_mono (X86.Entails.of_eq (X86.pers_dup ctx)) (X86.Entails.of_eq hDitDup)))) ?_
      refine X86.Entails.trans (X86.pure_sepConj_intro_left (φ :=
          rbc7.readReg64 .rdi = rsp0 - 64#64 ∧ rbc7.readReg64 .rsi = pl.atomAddr stdoutLockFmtVtableAtom.id ∧
          rbc7.readReg64 .rdx = args0 ∧ rbc7.readReg64 .rcx = args1)
        ⟨by simp [rbc7, rbc4, rbc1, r64_write_eq_spc],
         by simp [rbc7, rbc4, rbc1, rbbd, r64_write_eq_spc],
         by simp [rbc7, rbc4, r64_write_eq_spc],
         by simp [rbc7, r64_write_eq_spc]⟩ X86.Entails.rfl) ?_
      rw [show (rsp0 - 64#64) + 8#64 = rsp0 - 56#64 by bv_omega]
      dsimp only [tlsRes, rsp0]; sep_perm)
    hCallC7 fun rb4 => ?_
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (⌜rb4.readReg64 .rsp = rsp0 - 88#64 ∧ SysvPreserved sysv6Cc (rbc7.writeReg64 .rsp (rsp0 - 88#64 - 8#64)) rb4⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun ⟨hRsp4, hPres4⟩ => ?_
  rw [Helpers.readCallConvRets_sysv6]
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (⌜[Val.int .w64 (rb4.readReg64 .rax)] = [Val.int .w64 0#64]⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hRets4 => ?_
  have hRax4 : rb4.readReg64 .rax = 0#64 := by
    have hInj := List.cons.inj hRets4
    exact eq_of_heq (Val.int.inj hInj.1).2
  have hDf4 : rb4.rflags.df = false := by
    rw [hPres4.2.1]; simp [rbc7, rbc4, rbc1, rbbd, rflags_df_writeReg64_spc, hDf3]
  have hPres4Reg : ∀ r ∈ [Reg64.rbp, .r13], rb4.readReg64 r = rbc7.readReg64 r := by
    intro r hr
    have hM : X86Loc.gpr r ∈ sysv6Cc.preservedLocs := by
      simp only [sysv6Cc, mkX86Cc, x86PreservedLocs, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      rcases hr with rfl | rfl <;> simp
    have hL := hPres4.2.2 (.gpr r) hM; dsimp only [x86LocEnv] at hL
    have hEq := eq_of_heq (Val.int.inj hL).2
    have hNe : Reg64.rsp ≠ r := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> decide
    rw [hEq, readReg64_writeReg64_of_ne _ hNe]
  have hRbp4 : rb4.readReg64 .rbp = rsp0 - 8#64 := by
    rw [hPres4Reg .rbp (by simp)]; simp [rbc7, rbc4, rbc1, rbbd, r64_write_eq_spc, hRbp3]
  have hR13_4 : rb4.readReg64 .r13 = rb0.readReg64 .r13 := by
    rw [hPres4Reg .r13 (by simp)]; simp [rbc7, rbc4, rbc1, rbbd, r64_write_eq_spc, hR13_3, hR13_2, rb2b, hR13_1]
  -- Part 4 (0xcd..0x140): unlock + epilogue + ret
  have hp4 := wf_part4_cd_140 (retAddr := retAddr) (stdoutGlobal := stdoutGlobal) (tid := tid)
    (sRbp := rb0.readReg64 .rbp) (sR15 := rb0.readReg64 .r15) (sR14 := rb0.readReg64 .r14)
    (sR12 := rb0.readReg64 .r12) (sRbx := rb0.readReg64 .rbx)
    hReal hNoExt hRsp4 hRbp4 hRax4 hDf4
  refine step_call_bind_frame_w5 (PFrame := ctx ∗ x86V4Arch.ditInv .erased ∗
      X86.ptsToU64 stdoutRefPtr .full stdoutHandlePtr ∗ X86.ptsToU64 stdoutHandlePtr .full stdoutGlobal ∗
      X86.ptsToU64 tp qSelf tp ∗ X86.ptsToU64 (tp + pl.symAddr threadCurrentIdSym) qTid tid ∗ Q ∗
      X86.ptsToUninit (rsp0 - 88#64) 24 ∗ X86.stackBytes (rsp0 - 88#64) (cap - 88))
    (by rw [show (rsp0 - 64#64) + 8#64 = rsp0 - 56#64 by bv_omega]; sep_perm) hp4 fun rbOut => ?_
  refine X86.Reaches.mono_pre (by sep_perm) ?_
  refine X86.reaches_pure_elim fun ⟨hRspOut, hRaxOut, hRbxOut, hRbpOut, hR12Out, hR13Out, hR14Out, hR15Out, hDfOut⟩ => ?_
  have hPres : SysvPreserved sysv6Cc rb0 rbOut :=
    sysvPreserved_of_same_calleeSaved hRspOut (by rw [hDfOut, hDf0])
      hRbxOut hRbpOut hR12Out (hR13Out.trans hR13_4) hR14Out hR15Out
  refine reaches_done_spc ?_
  refine X86.pure_sepConj_intro_left rfl ?_
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rbOut)
  refine X86.pure_sepConj_intro_left hPres ?_
  rw [Helpers.readCallConvRets_sysv6]
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ ((X86.ptsToUninit (rsp0 - 8#64) 8 ∗ X86.ptsToUninit (rsp0 - 16#64) 8 ∗
          X86.ptsToUninit (rsp0 - 24#64) 8 ∗ X86.ptsToUninit (rsp0 - 32#64) 8 ∗
          X86.ptsToUninit (rsp0 - 40#64) 8 ∗ X86.ptsToUninit (rsp0 - 48#64) 8 ∗
          X86.ptsToUninit (rsp0 - 56#64) 8 ∗ X86.ptsToUninit (rsp0 - 64#64) 8 ∗
          X86.ptsToUninit (rsp0 - 88#64) 24 ∗ X86.stackBytes (rsp0 - 88#64) (cap - 88)) ∗
         (X86.regsOwn rbOut ∗ X86.retSlot rsp0 retAddr ∗
          X86.ptsToU64 stdoutRefPtr .full stdoutHandlePtr ∗ X86.ptsToU64 stdoutHandlePtr .full stdoutGlobal ∗
          X86.ptsToU64 tp qSelf tp ∗ X86.ptsToU64 (tp + pl.symAddr threadCurrentIdSym) qTid tid ∗
          X86.ptsToU64 stdoutGlobal .full 0#64 ∗ X86.ptsToU32 (stdoutGlobal + 8#64) .full 0#32 ∗
          X86.ptsToU32 (stdoutGlobal + 0xc#64) .full 0#32 ∗ Q) ∗
         (ctx ∗ x86V4Arch.ditInv .erased))) ?_
  rw [← stack_split_88_wf_spc rsp0 cap hCapGe88 hCapLe64]
  refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_elim_left _ _)) ?_
  refine X86.Entails.trans (X86.pure_sepConj_intro_left
    (φ := [Val.int .w64 (rbOut.readReg64 .rax)] = [Val.int .w64 0#64]) (by rw [hRaxOut]) X86.Entails.rfl) ?_
  sep_perm

end -- public section

-- ═════════════════════════════════════════════════════════════════════════════
-- 4. `std::io::stdio::_print` (`stdioPrint_tight_fnSpecAt`) — Warm & Cold
-- ═════════════════════════════════════════════════════════════════════════════

private theorem print_relocs_sorted_eq :
    sortRelocsByOffset stdioPrintAtom.relocs = stdioPrintAtom.relocs := by decide +kernel

private theorem print_reloc_14_notTls :
    notTlsPaired stdioPrintAtom.relocs
      { offset := 0x14, kind := .pc32, target := .atom lanon_0563f8ce440dee261f897387ebbb08db_377AtomId 0, addend := -4 } := by
  intro r' hr'; revert r' hr'; decide

private theorem print_reloc_25_notTls :
    notTlsPaired stdioPrintAtom.relocs
      { offset := 0x25, kind := .plt32, target := .atom printCaptureAtom.id 0, addend := -4 } := by
  intro r' hr'; revert r' hr'; decide

private theorem print_reloc_2f_notTls :
    notTlsPaired stdioPrintAtom.relocs
      { offset := 0x2f, kind := .pc32, target := .atom rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6STDOUTAtomId 0, addend := 52 } := by
  intro r' hr'; revert r' hr'; decide

private theorem print_reloc_3a_notTls :
    notTlsPaired stdioPrintAtom.relocs
      { offset := 0x3a, kind := .pc32, target := .atom rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6STDOUTAtomId 0, addend := -4 } := by
  intro r' hr'; revert r' hr'; decide

private theorem print_reloc_69_notTls :
    notTlsPaired stdioPrintAtom.relocs
      { offset := 0x69, kind := .plt32, target := .atom onceLockInitStdoutAtom.id 0, addend := -4 } := by
  intro r' hr'; revert r' hr'; decide

private theorem print_reloc_56 {pl : LinkPlacement} {slice : List (BitVec 8)}
    (hReal : codeAtomRealizesSlice stdioPrintAtom pl slice = true) :
    let base := pl.atomAddr stdioPrintAtom.id
    let r56 : RelocSite := { offset := 0x56, kind := .gotpcrel, target := .sym stdoutRefWriteFmtSym false, addend := -4 }
    (slice.drop 0x53).take 1 = [0xda#8] ∧
    ∃ s1 s2 s3 s4 s5 s6,
      (slice.drop 0x54).take 6 = [s1, s2, s3, s4, s5, s6] ∧
      checkGotWindow6 r56.kind (base + BitVec.ofNat 64 r56.offset)
        (pl.codeTargetBase r56.target) (pl.gotSlot r56.target) r56.addend
        0xff#8 0x15#8 s1 s2 s3 s4 s5 s6 = true := by
  have hBytes : codeAtomRealizesBytes pl (pl.atomAddr stdioPrintAtom.id) 0
      stdioPrintAtom.bytes slice stdioPrintAtom.relocs = true := by
    unfold codeAtomRealizesSlice at hReal
    rw [print_relocs_sorted_eq] at hReal
    simp only [Bool.and_eq_true] at hReal; exact hReal.2
  have h1 := codeAtomRealizesBytes_peel_pc32_spc hBytes (by decide) (by decide) (by decide) (by decide)
  have h2 := codeAtomRealizesBytes_peel_pc32_spc h1 (by decide) (by decide) (by decide) (by decide)
  have h3 := codeAtomRealizesBytes_peel_pc32_spc h2 (by decide) (by decide) (by decide) (by decide)
  have h4 := codeAtomRealizesBytes_peel_pc32_spc h3 (by decide) (by decide) (by decide) (by decide)
  simp only [List.drop_drop] at h4
  have hGot := codeAtomRealizesBytes_got7_head_spc h4 rfl (by decide) (by decide)
    (a0 := 0xda#8) (a2 := 0x15#8) (Or.inl rfl) (by decide +kernel)
  dsimp only [relocWidth] at hGot
  simp only [List.drop_drop] at hGot
  exact hGot

private theorem print_sub_00_11 :
    sliceHasNoReloc stdioPrintAtom.relocs 0 0x11 = true ∧
    0x11 ≤ stdioPrintAtom.bytes.length ∧
    (stdioPrintAtom.bytes.drop 0).take 0x11 =
      [0x55#8, 0x48#8, 0x89#8, 0xe5#8, 0x41#8, 0x56#8, 0x53#8, 0x48#8, 0x83#8, 0xec#8,
       0x40#8, 0x48#8, 0x89#8, 0xf3#8, 0x49#8, 0x89#8, 0xfe#8] := by decide +kernel

private theorem print_sub_18_24 :
    sliceHasNoReloc stdioPrintAtom.relocs 0x18 12 = true ∧
    0x18 + 12 ≤ stdioPrintAtom.bytes.length ∧
    (stdioPrintAtom.bytes.drop 0x18).take 12 =
      [0x48#8, 0x89#8, 0x45#8, 0xb0#8, 0x48#8, 0xc7#8, 0x45#8, 0xb8#8, 0x06#8, 0x00#8, 0x00#8, 0x00#8] := by
  decide +kernel

private theorem print_sub_29_2d :
    sliceHasNoReloc stdioPrintAtom.relocs 0x29 4 = true ∧
    0x29 + 4 ≤ stdioPrintAtom.bytes.length ∧
    (stdioPrintAtom.bytes.drop 0x29).take 4 = [0x84#8, 0xc0#8, 0x75#8, 0x32#8] := by decide +kernel

private theorem print_sub_33_37 :
    sliceHasNoReloc stdioPrintAtom.relocs 0x33 4 = true ∧
    0x33 + 4 ≤ stdioPrintAtom.bytes.length ∧
    (stdioPrintAtom.bytes.drop 0x33).take 4 = [0x85#8, 0xc0#8, 0x75#8, 0x31#8] := by decide +kernel

private theorem print_sub_3e_53 :
    sliceHasNoReloc stdioPrintAtom.relocs 0x3e 21 = true ∧
    0x3e + 21 ≤ stdioPrintAtom.bytes.length ∧
    (stdioPrintAtom.bytes.drop 0x3e).take 21 =
      [0x48#8, 0x89#8, 0x45#8, 0xe0#8, 0x48#8, 0x8d#8, 0x45#8, 0xe0#8, 0x48#8, 0x89#8,
       0x45#8, 0xc0#8, 0x48#8, 0x8d#8, 0x7d#8, 0xc0#8, 0x4c#8, 0x89#8, 0xf6#8, 0x48#8, 0x89#8] := by
  decide +kernel

private theorem print_sub_5a_68 :
    sliceHasNoReloc stdioPrintAtom.relocs 0x5a 14 = true ∧
    0x5a + 14 ≤ stdioPrintAtom.bytes.length ∧
    (stdioPrintAtom.bytes.drop 0x5a).take 14 =
      [0x48#8, 0x85#8, 0xc0#8, 0x75#8, 0x10#8, 0x48#8, 0x83#8, 0xc4#8, 0x40#8, 0x5b#8,
       0x41#8, 0x5e#8, 0x5d#8, 0xc3#8] := by decide +kernel

private theorem print_sub_6d_6f :
    sliceHasNoReloc stdioPrintAtom.relocs 0x6d 2 = true ∧
    0x6d + 2 ≤ stdioPrintAtom.bytes.length ∧
    (stdioPrintAtom.bytes.drop 0x6d).take 2 = [0xeb#8, 0xc8#8] := by decide +kernel

private theorem print_pc32_11_ok :
    0x11 + 7 ≤ stdioPrintAtom.bytes.length ∧
    sliceHasNoReloc stdioPrintAtom.relocs 0x11 (0x14 - 0x11) = true ∧
    { offset := 0x14, kind := .pc32, target := .atom lanon_0563f8ce440dee261f897387ebbb08db_377AtomId 0, addend := -4 } ∈ stdioPrintAtom.relocs ∧
    (stdioPrintAtom.bytes.drop 0x11).take (0x14 - 0x11) = [0x48#8, 0x8d#8, 0x05#8] ∧
    (stdioPrintAtom.bytes.drop (0x14 + 4)).take (0x11 + 7 - (0x14 + 4)) = [] := by decide +kernel

private theorem print_plt32_24_ok :
    0x24 + 5 ≤ stdioPrintAtom.bytes.length ∧
    sliceHasNoReloc stdioPrintAtom.relocs 0x24 (0x25 - 0x24) = true ∧
    { offset := 0x25, kind := .plt32, target := .atom printCaptureAtom.id 0, addend := -4 } ∈ stdioPrintAtom.relocs ∧
    (stdioPrintAtom.bytes.drop 0x24).take (0x25 - 0x24) = [0xe8#8] ∧
    (stdioPrintAtom.bytes.drop (0x25 + 4)).take (0x24 + 5 - (0x25 + 4)) = [] := by decide +kernel

private theorem print_pc32_2d_ok :
    0x2d + 6 ≤ stdioPrintAtom.bytes.length ∧
    sliceHasNoReloc stdioPrintAtom.relocs 0x2d (0x2f - 0x2d) = true ∧
    { offset := 0x2f, kind := .pc32, target := .atom rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6STDOUTAtomId 0, addend := 52 } ∈ stdioPrintAtom.relocs ∧
    (stdioPrintAtom.bytes.drop 0x2d).take (0x2f - 0x2d) = [0x8b#8, 0x05#8] ∧
    (stdioPrintAtom.bytes.drop (0x2f + 4)).take (0x2d + 6 - (0x2f + 4)) = [] := by decide +kernel

private theorem print_pc32_37_ok :
    0x37 + 7 ≤ stdioPrintAtom.bytes.length ∧
    sliceHasNoReloc stdioPrintAtom.relocs 0x37 (0x3a - 0x37) = true ∧
    { offset := 0x3a, kind := .pc32, target := .atom rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6STDOUTAtomId 0, addend := -4 } ∈ stdioPrintAtom.relocs ∧
    (stdioPrintAtom.bytes.drop 0x37).take (0x3a - 0x37) = [0x48#8, 0x8d#8, 0x05#8] ∧
    (stdioPrintAtom.bytes.drop (0x3a + 4)).take (0x37 + 7 - (0x3a + 4)) = [] := by decide +kernel

private theorem print_plt32_68_ok :
    0x68 + 5 ≤ stdioPrintAtom.bytes.length ∧
    sliceHasNoReloc stdioPrintAtom.relocs 0x68 (0x69 - 0x68) = true ∧
    { offset := 0x69, kind := .plt32, target := .atom onceLockInitStdoutAtom.id 0, addend := -4 } ∈ stdioPrintAtom.relocs ∧
    (stdioPrintAtom.bytes.drop 0x68).take (0x69 - 0x68) = [0xe8#8] ∧
    (stdioPrintAtom.bytes.drop (0x69 + 4)).take (0x68 + 5 - (0x69 + 4)) = [] := by decide +kernel

private theorem print_code_51 {pl : LinkPlacement} {slice : List (BitVec 8)}
    (hReal : codeAtomRealizesSlice stdioPrintAtom pl slice = true) :
    X86.codeAt (pl.atomAddr stdioPrintAtom.id) slice ⊢
      X86.codeAt (pl.atomAddr stdioPrintAtom.id + 0x51#64) [0x48#8, 0x89#8, 0xda#8] := by
  have hB := codeAt_atom_noReloc_eq hReal print_sub_3e_53.1 print_sub_3e_53.2.1 print_sub_3e_53.2.2
  have h1 : X86.codeAt (pl.atomAddr stdioPrintAtom.id) slice ⊢
      X86.codeAt (pl.atomAddr stdioPrintAtom.id + 0x51#64) [0x48#8, 0x89#8] := by
    refine X86.Entails.trans hB ?_
    have hSub := codeAt_slice_sub_spc (base := pl.atomAddr stdioPrintAtom.id + 0x3e#64)
      (full := [0x48#8, 0x89#8, 0x45#8, 0xe0#8, 0x48#8, 0x8d#8, 0x45#8, 0xe0#8, 0x48#8, 0x89#8,
                0x45#8, 0xc0#8, 0x48#8, 0x8d#8, 0x7d#8, 0xc0#8, 0x4c#8, 0x89#8, 0xf6#8, 0x48#8, 0x89#8])
      (off := 19) (len := 2) (by decide) rfl
    rw [BitVec.add_assoc, show (0x3e#64 : BitVec 64) + 19#64 = 0x51#64 from rfl] at hSub
    exact hSub
  have h2 : X86.codeAt (pl.atomAddr stdioPrintAtom.id) slice ⊢
      X86.codeAt (pl.atomAddr stdioPrintAtom.id + 0x53#64) [0xda#8] := by
    have hSub := codeAt_atom_subslice hReal (off := 0x53) (len := 1) (by decide +kernel)
    rw [(print_reloc_56 hReal).1] at hSub; exact hSub
  have hCat : X86.codeAt (pl.atomAddr stdioPrintAtom.id + 0x51#64) [0x48#8, 0x89#8, 0xda#8] =
      (X86.codeAt (pl.atomAddr stdioPrintAtom.id + 0x51#64) [0x48#8, 0x89#8] ∗
       X86.codeAt (pl.atomAddr stdioPrintAtom.id + 0x53#64) [0xda#8]) := by
    have h := X86.codeAt_append (addr := pl.atomAddr stdioPrintAtom.id + 0x51#64)
      (bs1 := [0x48#8, 0x89#8]) (bs2 := [0xda#8]) (by decide)
    rw [BitVec.add_assoc, show (0x51#64 : BitVec 64) + BitVec.ofNat 64 [0x48#8, 0x89#8].length = 0x53#64 from rfl] at h
    exact h
  rw [hCat]
  refine X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup _)) ?_
  exact X86.sepConj_mono h1 h2

private theorem dec_sub_rsp_40 : X86.decode [0x48#8, 0x83#8, 0xec#8, 0x40#8] = some (.alu .sub .Q64 (.reg .rsp) (.imm 0x40#64), 4) := by decide
private theorem dec_mov_rbx_rsi : X86.decode [0x48#8, 0x89#8, 0xf3#8] = some (.mov .Q64 (.reg .rbx) (.reg .rsi), 3) := by decide
private theorem dec_mov_r14_rdi : X86.decode [0x49#8, 0x89#8, 0xfe#8] = some (.mov .Q64 (.reg .r14) (.reg .rdi), 3) := by decide
private theorem dec_mov_rbp50_rax : X86.decode [0x48#8, 0x89#8, 0x45#8, 0xb0#8] = some (.mov .Q64 (.mem (baseDispAddr .rbp 0xffffffffffffffb0#64)) (.reg .rax), 4) := by decide
private theorem dec_mov_rbp48_6 : X86.decode [0x48#8, 0xc7#8, 0x45#8, 0xb8#8, 0x06#8, 0x00#8, 0x00#8, 0x00#8] = some (.mov .Q64 (.mem (baseDispAddr .rbp 0xffffffffffffffb8#64)) (.imm 6#64), 8) := by decide
private theorem dec_jne_32 : X86.decode [0x75#8, 0x32#8] = some (.jccRel .ne 0x32#64, 2) := by decide
private theorem dec_test_eax_eax : X86.decode [0x85#8, 0xc0#8] = some (.test .D32 (.reg .rax) (.reg .rax), 2) := by decide
private theorem dec_jne_31 : X86.decode [0x75#8, 0x31#8] = some (.jccRel .ne 0x31#64, 2) := by decide
private theorem dec_mov_rbp20_rax : X86.decode [0x48#8, 0x89#8, 0x45#8, 0xe0#8] = some (.mov .Q64 (.mem (baseDispAddr .rbp 0xffffffffffffffe0#64)) (.reg .rax), 4) := by decide
private theorem dec_lea_rax_rbp20 : X86.decode [0x48#8, 0x8d#8, 0x45#8, 0xe0#8] = some (.lea .Q64 .rax (baseDispAddr .rbp 0xffffffffffffffe0#64), 4) := by decide
private theorem dec_mov_rbp40_rax : X86.decode [0x48#8, 0x89#8, 0x45#8, 0xc0#8] = some (.mov .Q64 (.mem (baseDispAddr .rbp 0xffffffffffffffc0#64)) (.reg .rax), 4) := by decide
private theorem dec_lea_rdi_rbp40 : X86.decode [0x48#8, 0x8d#8, 0x7d#8, 0xc0#8] = some (.lea .Q64 .rdi (baseDispAddr .rbp 0xffffffffffffffc0#64), 4) := by decide
private theorem dec_mov_rsi_r14 : X86.decode [0x4c#8, 0x89#8, 0xf6#8] = some (.mov .Q64 (.reg .rsi) (.reg .r14), 3) := by decide
private theorem dec_mov_rdx_rbx : X86.decode [0x48#8, 0x89#8, 0xda#8] = some (.mov .Q64 (.reg .rdx) (.reg .rbx), 3) := by decide
private theorem dec_jne_10 : X86.decode [0x75#8, 0x10#8] = some (.jccRel .ne 0x10#64, 2) := by decide
private theorem dec_add_rsp_40 : X86.decode [0x48#8, 0x83#8, 0xc4#8, 0x40#8] = some (.alu .add .Q64 (.reg .rsp) (.imm 0x40#64), 4) := by decide
private theorem dec_jmp_c8 : X86.decode [0xeb#8, 0xc8#8] = some (.jmpRel 0xffffffffffffffc8#64, 2) := by decide

private theorem bv64_print_disp_spc (rsp0 : BitVec 64) :
    (rsp0 - 8#64) + 0xffffffffffffffb0#64 = rsp0 - 88#64 ∧
    (rsp0 - 8#64) + 0xffffffffffffffb8#64 = rsp0 - 80#64 ∧
    (rsp0 - 8#64) + 0xffffffffffffffe0#64 = rsp0 - 40#64 ∧
    (rsp0 - 8#64) + 0xffffffffffffffc0#64 = rsp0 - 72#64 := by
  refine ⟨by bv_omega, by bv_omega, by bv_omega, by bv_omega⟩

private theorem stack_split_88_print_spc (rsp0 : BitVec 64) (cap : Nat)
    (hGe : 88 ≤ cap) (hCapLe64 : cap ≤ 2 ^ 64) :
    X86.stackBytes rsp0 cap =
      (X86.ptsToUninit (rsp0 - 8#64) 8 ∗
       X86.ptsToUninit (rsp0 - 16#64) 8 ∗
       X86.ptsToUninit (rsp0 - 24#64) 8 ∗
       X86.ptsToUninit (rsp0 - 32#64) 8 ∗
       X86.ptsToUninit (rsp0 - 40#64) 8 ∗
       X86.ptsToUninit (rsp0 - 64#64) 24 ∗
       X86.ptsToUninit (rsp0 - 72#64) 8 ∗
       X86.ptsToUninit (rsp0 - 80#64) 8 ∗
       X86.ptsToUninit (rsp0 - 88#64) 8 ∗
       X86.stackBytes (rsp0 - 88#64) (cap - 88)) := by
  have hS := stack_split_88_wf_spc rsp0 cap hGe hCapLe64
  have hMid : (X86.ptsToUninit (rsp0 - 48#64) 8 ∗ X86.ptsToUninit (rsp0 - 56#64) 8 ∗ X86.ptsToUninit (rsp0 - 64#64) 8) =
      X86.ptsToUninit (rsp0 - 64#64) 24 := by
    have h1 := X86.ptsToUninit_add (addr := rsp0 - 64#64) (n := 8) (m := 16) (by decide)
    rw [show (rsp0 - 64#64) + 8#64 = rsp0 - 56#64 by bv_omega] at h1
    have h2 := X86.ptsToUninit_add (addr := rsp0 - 56#64) (n := 8) (m := 8) (by decide)
    rw [show (rsp0 - 56#64) + 8#64 = rsp0 - 48#64 by bv_omega] at h2
    rw [show (24 : Nat) = 8 + 16 from rfl, h1, show (16 : Nat) = 8 + 8 from rfl, h2]
    exact X86.Entails.antisymm (by sep_perm) (by sep_perm)
  have hLow : X86.ptsToUninit (rsp0 - 88#64) 24 =
      (X86.ptsToUninit (rsp0 - 72#64) 8 ∗ X86.ptsToUninit (rsp0 - 80#64) 8 ∗ X86.ptsToUninit (rsp0 - 88#64) 8) := by
    have h1 := X86.ptsToUninit_add (addr := rsp0 - 88#64) (n := 8) (m := 16) (by decide)
    rw [show (rsp0 - 88#64) + 8#64 = rsp0 - 80#64 by bv_omega] at h1
    have h2 := X86.ptsToUninit_add (addr := rsp0 - 80#64) (n := 8) (m := 8) (by decide)
    rw [show (rsp0 - 80#64) + 8#64 = rsp0 - 72#64 by bv_omega] at h2
    rw [show (24 : Nat) = 8 + 16 from rfl, h1, show (16 : Nat) = 8 + 8 from rfl, h2]
    exact X86.Entails.antisymm (by sep_perm) (by sep_perm)
  rw [hS, hLow]
  exact X86.Entails.antisymm
    (by rw [← hMid]; sep_perm)
    (by rw [← hMid]; sep_perm)

private theorem print_part1_00_24 {runCfg : RunCfg} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {rb0 : X86Regs} {args0 args1 : BitVec 64}
    (hReal : codeAtomRealizesSlice stdioPrintAtom pl slice = true)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hRdi0 : rb0.readReg64 .rdi = args0)
    (hRsi0 : rb0.readReg64 .rsi = args1)
    (hDf0 : rb0.rflags.df = false) :
    let base := pl.atomAddr stdioPrintAtom.id
    let rsp0 := rb0.readReg64 .rsp
    X86.Reaches runCfg base
      (X86.codeAt base slice ∗ X86.regsOwn rb0 ∗
       X86.ptsToUninit (rsp0 - 8#64) 8 ∗ X86.ptsToUninit (rsp0 - 16#64) 8 ∗
       X86.ptsToUninit (rsp0 - 24#64) 8 ∗ X86.ptsToUninit (rsp0 - 80#64) 8 ∗
       X86.ptsToUninit (rsp0 - 88#64) 8)
      (fun pc' =>
        ⌜pc' = base + 0x24#64⌝ ∗
        ∃ₛ rb1 : X86Regs,
          ⌜rb1.readReg64 .rsp = rsp0 - 88#64 ∧ rb1.readReg64 .rbp = rsp0 - 8#64 ∧
           rb1.readReg64 .rdi = args0 ∧ rb1.readReg64 .rsi = args1 ∧
           rb1.readReg64 .rbx = args1 ∧ rb1.readReg64 .r14 = args0 ∧
           rb1.readReg64 .r12 = rb0.readReg64 .r12 ∧ rb1.readReg64 .r13 = rb0.readReg64 .r13 ∧
           rb1.readReg64 .r15 = rb0.readReg64 .r15 ∧ rb1.rflags.df = false⌝ ∗
          X86.codeAt base slice ∗ X86.regsOwn rb1 ∗
          X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
          X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r14) ∗
          X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .rbx) ∗
          X86.ptsToU64 (rsp0 - 80#64) .full 6#64 ∗
          X86.ptsToU64 (rsp0 - 88#64) .full (pl.atomAddr lanon_0563f8ce440dee261f897387ebbb08db_377AtomId)) := by
  intro base rsp0
  have hB0 : X86.codeAt base slice ⊢ X86.codeAt base
      [0x55#8, 0x48#8, 0x89#8, 0xe5#8, 0x41#8, 0x56#8, 0x53#8, 0x48#8, 0x83#8, 0xec#8,
       0x40#8, 0x48#8, 0x89#8, 0xf3#8, 0x49#8, 0x89#8, 0xfe#8] := by
    simpa [BitVec.add_zero] using
      codeAt_atom_noReloc_eq hReal print_sub_00_11.1 print_sub_00_11.2.1 print_sub_00_11.2.2
  have hAt0 : ∀ (d len : Nat) (sub : List (BitVec 8)), d + len ≤ 17 →
      ([0x55#8, 0x48#8, 0x89#8, 0xe5#8, 0x41#8, 0x56#8, 0x53#8, 0x48#8, 0x83#8, 0xec#8,
        0x40#8, 0x48#8, 0x89#8, 0xf3#8, 0x49#8, 0x89#8, 0xfe#8].drop d).take len = sub →
      X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 d) sub := fun d len sub hle heq =>
    X86.Entails.trans hB0 (codeAt_slice_sub_spc hle heq)
  have s00 := step_push_reg64 (cfg := runCfg) (pc := base) (bs := [0x55#8]) (src := .rbp) (rb := rb0) (hNoExt _) (by decide) (by decide) dec_push_rbp
  dsimp only at s00
  refine step_bind_c_spc (by simpa [BitVec.add_zero] using hAt0 0 1 [0x55#8] (by decide) rfl) s00 (by sep_perm) ?_
  rw [show BitVec.ofNat 64 [0x55#8].length = 1#64 from rfl]
  let rb01 := rb0.writeReg64 .rsp (rsp0 - 8#64)
  have s01 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 1#64) (bs := [0x48#8, 0x89#8, 0xe5#8]) (dst := .rbp) (src := .rsp) (rb := rb01) (hNoExt _) (by decide) (by decide) dec_mov_rbp_rsp
  rw [show rb01.readReg64 .rsp = rsp0 - 8#64 by simp [rb01, r64_write_eq_spc]] at s01
  refine step_bind_c_spc (hAt0 1 3 [0x48#8, 0x89#8, 0xe5#8] (by decide) rfl) s01 (by sep_perm) ?_
  rw [BitVec.add_assoc, show (1#64 : BitVec 64) + BitVec.ofNat 64 [0x48#8, 0x89#8, 0xe5#8].length = 4#64 from rfl]
  let rb04 := rb01.writeReg64 .rbp (rsp0 - 8#64)
  have s04 := step_push_reg64 (cfg := runCfg) (pc := base + 4#64) (bs := [0x41#8, 0x56#8]) (src := .r14) (rb := rb04) (hNoExt _) (by decide) (by decide) dec_push_r14
  dsimp only at s04; rw [show rb04.readReg64 .rsp = rsp0 - 8#64 by simp [rb04, rb01, r64_write_eq_spc], show rsp0 - 8#64 - 8#64 = rsp0 - 16#64 by bv_omega, show rb04.readReg64 .r14 = rb0.readReg64 .r14 by simp [rb04, rb01, r64_write_eq_spc]] at s04
  refine step_bind_c_spc (hAt0 4 2 [0x41#8, 0x56#8] (by decide) rfl) s04 (by sep_perm) ?_
  rw [BitVec.add_assoc, show (4#64 : BitVec 64) + BitVec.ofNat 64 [0x41#8, 0x56#8].length = 6#64 from rfl]
  let rb06 := rb04.writeReg64 .rsp (rsp0 - 16#64)
  have s06 := step_push_reg64 (cfg := runCfg) (pc := base + 6#64) (bs := [0x53#8]) (src := .rbx) (rb := rb06) (hNoExt _) (by decide) (by decide) dec_push_rbx
  dsimp only at s06; rw [show rb06.readReg64 .rsp = rsp0 - 16#64 by simp [rb06, r64_write_eq_spc], show rsp0 - 16#64 - 8#64 = rsp0 - 24#64 by bv_omega, show rb06.readReg64 .rbx = rb0.readReg64 .rbx by simp [rb06, rb04, rb01, r64_write_eq_spc]] at s06
  refine step_bind_c_spc (hAt0 6 1 [0x53#8] (by decide) rfl) s06 (by sep_perm) ?_
  rw [BitVec.add_assoc, show (6#64 : BitVec 64) + BitVec.ofNat 64 [0x53#8].length = 7#64 from rfl]
  let rb07 := rb06.writeReg64 .rsp (rsp0 - 24#64)
  have s07 := step_sub_reg64_imm (cfg := runCfg) (pc := base + 7#64) (imm := 0x40#64) (bs := [0x48#8, 0x83#8, 0xec#8, 0x40#8]) (r := .rsp) (rb := rb07) (hNoExt _) (by decide) (by decide) dec_sub_rsp_40
  rw [show rb07.readReg64 .rsp = rsp0 - 24#64 by simp [rb07, r64_write_eq_spc],
      show rb07.rflags.df = false by simpa [rb07, rb06, rb04, rb01, rflags_df_writeReg64_spc] using hDf0,
      show rsp0 - 24#64 - 0x40#64 = rsp0 - 88#64 by bv_omega] at s07
  generalize hrf : (computeSub .Q64 (rsp0 - 24#64) 0x40#64 false false).2 = rf0b at s07
  have hrfDf : rf0b.df = false := by rw [← hrf]; exact computeSub_df_spc _ _ _ _ _
  refine step_bind_c_spc (hAt0 7 4 [0x48#8, 0x83#8, 0xec#8, 0x40#8] (by decide) rfl) s07 (by sep_perm) ?_
  rw [BitVec.add_assoc, show (7#64 : BitVec 64) + BitVec.ofNat 64 [0x48#8, 0x83#8, 0xec#8, 0x40#8].length = 0xb#64 from rfl]
  let rb0b := (rb07.writeReg64 .rsp (rsp0 - 88#64)).setRFlags rf0b
  have s0b := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0xb#64) (bs := [0x48#8, 0x89#8, 0xf3#8]) (dst := .rbx) (src := .rsi) (rb := rb0b) (hNoExt _) (by decide) (by decide) dec_mov_rbx_rsi
  rw [show rb0b.readReg64 .rsi = args1 by simp [rb0b, rb07, rb06, rb04, rb01, readReg64_setRFlags, r64_write_eq_spc, hRsi0]] at s0b
  refine step_bind_c_spc (hAt0 11 3 [0x48#8, 0x89#8, 0xf3#8] (by decide) rfl) s0b (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0xb#64 : BitVec 64) + BitVec.ofNat 64 [0x48#8, 0x89#8, 0xf3#8].length = 0xe#64 from rfl]
  let rb0e := rb0b.writeReg64 .rbx args1
  have s0e := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0xe#64) (bs := [0x49#8, 0x89#8, 0xfe#8]) (dst := .r14) (src := .rdi) (rb := rb0e) (hNoExt _) (by decide) (by decide) dec_mov_r14_rdi
  rw [show rb0e.readReg64 .rdi = args0 by simp [rb0e, rb0b, rb07, rb06, rb04, rb01, readReg64_setRFlags, r64_write_eq_spc, hRdi0]] at s0e
  refine step_bind_c_spc (hAt0 14 3 [0x49#8, 0x89#8, 0xfe#8] (by decide) rfl) s0e (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0xe#64 : BitVec 64) + BitVec.ofNat 64 [0x49#8, 0x89#8, 0xfe#8].length = 0x11#64 from rfl]
  let rb11 := rb0e.writeReg64 .r14 args0
  -- 0x11..0x18: lea rax, [rip + anon_377]
  let r14 : RelocSite := { offset := 0x14, kind := .pc32, target := .atom lanon_0563f8ce440dee261f897387ebbb08db_377AtomId 0, addend := -4 }
  have hPc11 := codeAt_pc32_bytes hReal (r := r14) print_pc32_11_ok.2.2.1 (Or.inl rfl) print_reloc_14_notTls
    (off := 0x11) (len := 7) (by decide) (by decide) print_pc32_11_ok.1 print_pc32_11_ok.2.1 (Or.inl rfl)
  obtain ⟨hwLen14, hTgt14, hCode11⟩ := hPc11
  have hw4_14 : ∃ b0 b1 b2 b3, (slice.drop 0x14).take 4 = [b0, b1, b2, b3] := by
    match h : (slice.drop 0x14).take 4, hwLen14 with | [b0, b1, b2, b3], _ => exact ⟨b0, b1, b2, b3, rfl⟩
  obtain ⟨b0, b1, b2, b3, hwEq14⟩ := hw4_14
  rw [hwEq14] at hTgt14 hCode11
  rw [print_pc32_11_ok.2.2.2.1, print_pc32_11_ok.2.2.2.2, List.append_nil, List.cons_append, List.cons_append, List.cons_append, List.nil_append] at hCode11
  have hAddr14 : base + 0x11#64 + BitVec.ofNat 64 ([0x48#8, 0x8d#8, 0x05#8, b0, b1, b2, b3] : List (BitVec 8)).length +
      (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 =
      pl.atomAddr lanon_0563f8ce440dee261f897387ebbb08db_377AtomId := by
    rw [show ([0x48#8, 0x8d#8, 0x05#8, b0, b1, b2, b3] : List (BitVec 8)).length = 7 from rfl,
        BitVec.add_assoc base 0x11#64 7#64, show (0x11#64 : BitVec 64) + 7#64 = 0x18#64 from rfl]
    simpa [base, r14, X86.ObjLink.LinkPlacement.codeTargetBase, X86.ObjLink.LinkPlacement.targetBase,
      X86.ObjLink.LinkPlacement.isUndefWeakTarget] using hTgt14
  have s11 := step_lea_rip (cfg := runCfg) (pc := base + 0x11#64) (disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64)
    (bs := [0x48#8, 0x8d#8, 0x05#8, b0, b1, b2, b3]) (dst := .rax) (rb := rb11) (hNoExt _) (by simp) (by simp) (decode_lea_rax_rip32 b0 b1 b2 b3)
  rw [hAddr14] at s11
  refine step_bind_c_spc hCode11 s11 (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0x11#64 : BitVec 64) + BitVec.ofNat 64 ([0x48#8, 0x8d#8, 0x05#8, b0, b1, b2, b3] : List (BitVec 8)).length = 0x18#64 from rfl]
  let rb18 := rb11.writeReg64 .rax (pl.atomAddr lanon_0563f8ce440dee261f897387ebbb08db_377AtomId)
  -- 0x18..0x24
  have hB18 := codeAt_atom_noReloc_eq hReal print_sub_18_24.1 print_sub_18_24.2.1 print_sub_18_24.2.2
  have hDisp := bv64_print_disp_spc rsp0
  have hRbp18 : rb18.readReg64 .rbp = rsp0 - 8#64 := by
    simp [rb18, rb11, rb0e, rb0b, rb07, rb06, rb04, readReg64_setRFlags, r64_write_eq_spc]
  have s18 := step_mov_mem64_reg64_uninit (cfg := runCfg) (pc := base + 0x18#64) (disp := 0xffffffffffffffb0#64)
    (bs := [0x48#8, 0x89#8, 0x45#8, 0xb0#8]) (base := .rbp) (src := .rax) (rb := rb18) (hNoExt _) (by decide) (by decide) dec_mov_rbp50_rax
  dsimp only at s18
  rw [hRbp18, hDisp.1, show rb18.readReg64 .rax = pl.atomAddr lanon_0563f8ce440dee261f897387ebbb08db_377AtomId by simp [rb18, r64_write_eq_spc]] at s18
  refine step_bind_c_spc (X86.Entails.trans hB18 (by
    have h0 := codeAt_slice_sub_spc (base := base + 0x18#64) (full := [0x48#8, 0x89#8, 0x45#8, 0xb0#8, 0x48#8, 0xc7#8, 0x45#8, 0xb8#8, 0x06#8, 0x00#8, 0x00#8, 0x00#8]) (off := 0) (len := 4) (by decide) rfl
    simpa [BitVec.add_zero] using h0)) s18 (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0x18#64 : BitVec 64) + BitVec.ofNat 64 [0x48#8, 0x89#8, 0x45#8, 0xb0#8].length = 0x1c#64 from rfl]
  have s1c := step_mov_mem64_imm_uninit_w5 (cfg := runCfg) (pc := base + 0x1c#64) (disp := 0xffffffffffffffb8#64) (imm := 6#64)
    (bs := [0x48#8, 0xc7#8, 0x45#8, 0xb8#8, 0x06#8, 0x00#8, 0x00#8, 0x00#8]) (base := .rbp) (rb := rb18) (hNoExt _) (by decide) (by decide) dec_mov_rbp48_6
  dsimp only at s1c
  rw [hRbp18, hDisp.2.1] at s1c
  refine step_bind_c_spc (X86.Entails.trans hB18 (by
    have h4 := codeAt_slice_sub_spc (base := base + 0x18#64) (full := [0x48#8, 0x89#8, 0x45#8, 0xb0#8, 0x48#8, 0xc7#8, 0x45#8, 0xb8#8, 0x06#8, 0x00#8, 0x00#8, 0x00#8]) (off := 4) (len := 8) (by decide) rfl
    rw [BitVec.add_assoc, show (0x18#64 : BitVec 64) + 4#64 = 0x1c#64 from rfl] at h4; exact h4)) s1c (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0x1c#64 : BitVec 64) + BitVec.ofNat 64 [0x48#8, 0xc7#8, 0x45#8, 0xb8#8, 0x06#8, 0x00#8, 0x00#8, 0x00#8].length = 0x24#64 from rfl]
  refine reaches_done_spc ?_
  refine X86.pure_sepConj_intro_left rfl ?_
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb18)
  exact X86.pure_sepConj_intro_left
    ⟨by simp [rb18, rb11, rb0e, rb0b, readReg64_setRFlags, r64_write_eq_spc],
     hRbp18,
     by simp [rb18, rb11, rb0e, rb0b, rb07, rb06, rb04, rb01, readReg64_setRFlags, r64_write_eq_spc, hRdi0],
     by simp [rb18, rb11, rb0e, rb0b, rb07, rb06, rb04, rb01, readReg64_setRFlags, r64_write_eq_spc, hRsi0],
     by simp [rb18, rb11, rb0e, r64_write_eq_spc],
     by simp [rb18, rb11, r64_write_eq_spc],
     by simp [rb18, rb11, rb0e, rb0b, rb07, rb06, rb04, rb01, readReg64_setRFlags, r64_write_eq_spc],
     by simp [rb18, rb11, rb0e, rb0b, rb07, rb06, rb04, rb01, readReg64_setRFlags, r64_write_eq_spc],
     by simp [rb18, rb11, rb0e, rb0b, rb07, rb06, rb04, rb01, readReg64_setRFlags, r64_write_eq_spc],
     by simp [rb18, rb11, rb0e, rb0b, rflags_df_writeReg64_spc, rflags_df_setRFlags_spc, hrfDf]⟩
    (by sep_perm)

private theorem print_part2_37_54 {runCfg : RunCfg} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {rbJ : X86Regs} {rsp0 args0 args1 : BitVec 64}
    (hReal : codeAtomRealizesSlice stdioPrintAtom pl slice = true)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hRsp : rbJ.readReg64 .rsp = rsp0 - 88#64)
    (hRbp : rbJ.readReg64 .rbp = rsp0 - 8#64)
    (hRbx : rbJ.readReg64 .rbx = args1)
    (hR14 : rbJ.readReg64 .r14 = args0)
    (hDf : rbJ.rflags.df = false) :
    let base := pl.atomAddr stdioPrintAtom.id
    X86.Reaches runCfg (base + 0x37#64)
      (X86.codeAt base slice ∗ X86.regsOwn rbJ ∗
       X86.ptsToUninit (rsp0 - 40#64) 8 ∗ X86.ptsToUninit (rsp0 - 72#64) 8)
      (fun pc' =>
        ⌜pc' = base + 0x54#64⌝ ∗
        ∃ₛ rbW : X86Regs,
          ⌜rbW.readReg64 .rsp = rsp0 - 88#64 ∧ rbW.readReg64 .rbp = rsp0 - 8#64 ∧
           rbW.readReg64 .rdi = rsp0 - 72#64 ∧ rbW.readReg64 .rsi = args0 ∧
           rbW.readReg64 .rdx = args1 ∧
           rbW.readReg64 .rbx = args1 ∧ rbW.readReg64 .r14 = args0 ∧
           rbW.readReg64 .r12 = rbJ.readReg64 .r12 ∧ rbW.readReg64 .r13 = rbJ.readReg64 .r13 ∧
           rbW.readReg64 .r15 = rbJ.readReg64 .r15 ∧ rbW.rflags.df = false⌝ ∗
          X86.codeAt base slice ∗ X86.regsOwn rbW ∗
          X86.ptsToU64 (rsp0 - 40#64) .full (stdoutGlobalAddr pl) ∗
          X86.ptsToU64 (rsp0 - 72#64) .full (rsp0 - 40#64)) := by
  intro base
  -- 0x37..0x3e: lea rax, [rip + STDOUT]
  let r3a : RelocSite := { offset := 0x3a, kind := .pc32, target := .atom rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6STDOUTAtomId 0, addend := -4 }
  have hPc37 := codeAt_pc32_bytes hReal (r := r3a) print_pc32_37_ok.2.2.1 (Or.inl rfl) print_reloc_3a_notTls
    (off := 0x37) (len := 7) (by decide) (by decide) print_pc32_37_ok.1 print_pc32_37_ok.2.1 (Or.inl rfl)
  obtain ⟨hwLen3a, hTgt3a, hCode37⟩ := hPc37
  have hw4_3a : ∃ b0 b1 b2 b3, (slice.drop 0x3a).take 4 = [b0, b1, b2, b3] := by
    match h : (slice.drop 0x3a).take 4, hwLen3a with | [b0, b1, b2, b3], _ => exact ⟨b0, b1, b2, b3, rfl⟩
  obtain ⟨b0, b1, b2, b3, hwEq3a⟩ := hw4_3a
  rw [hwEq3a] at hTgt3a hCode37
  rw [print_pc32_37_ok.2.2.2.1, print_pc32_37_ok.2.2.2.2, List.append_nil, List.cons_append, List.cons_append, List.cons_append, List.nil_append] at hCode37
  have hAddr3a : base + 0x37#64 + BitVec.ofNat 64 ([0x48#8, 0x8d#8, 0x05#8, b0, b1, b2, b3] : List (BitVec 8)).length +
      (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 = stdoutGlobalAddr pl := by
    rw [show ([0x48#8, 0x8d#8, 0x05#8, b0, b1, b2, b3] : List (BitVec 8)).length = 7 from rfl,
        BitVec.add_assoc base 0x37#64 7#64, show (0x37#64 : BitVec 64) + 7#64 = 0x3e#64 from rfl]
    simpa [base, r3a, stdoutGlobalAddr, X86.ObjLink.LinkPlacement.codeTargetBase, X86.ObjLink.LinkPlacement.targetBase,
      X86.ObjLink.LinkPlacement.isUndefWeakTarget] using hTgt3a
  have s37 := step_lea_rip (cfg := runCfg) (pc := base + 0x37#64) (disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64)
    (bs := [0x48#8, 0x8d#8, 0x05#8, b0, b1, b2, b3]) (dst := .rax) (rb := rbJ) (hNoExt _) (by simp) (by simp) (decode_lea_rax_rip32 b0 b1 b2 b3)
  rw [hAddr3a] at s37
  refine step_bind_c_spc hCode37 s37 (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0x37#64 : BitVec 64) + BitVec.ofNat 64 ([0x48#8, 0x8d#8, 0x05#8, b0, b1, b2, b3] : List (BitVec 8)).length = 0x3e#64 from rfl]
  let rb3e := rbJ.writeReg64 .rax (stdoutGlobalAddr pl)
  have hB3e := codeAt_atom_noReloc_eq hReal print_sub_3e_53.1 print_sub_3e_53.2.1 print_sub_3e_53.2.2
  have hAt3e : ∀ (d len : Nat) (sub : List (BitVec 8)), d + len ≤ 21 →
      ([0x48#8, 0x89#8, 0x45#8, 0xe0#8, 0x48#8, 0x8d#8, 0x45#8, 0xe0#8, 0x48#8, 0x89#8,
        0x45#8, 0xc0#8, 0x48#8, 0x8d#8, 0x7d#8, 0xc0#8, 0x4c#8, 0x89#8, 0xf6#8, 0x48#8, 0x89#8].drop d).take len = sub →
      X86.codeAt base slice ⊢ X86.codeAt (base + (0x3e#64 + BitVec.ofNat 64 d)) sub := fun d len sub hle heq => by
    rw [← BitVec.add_assoc]; exact X86.Entails.trans hB3e (codeAt_slice_sub_spc hle heq)
  have hDisp := bv64_print_disp_spc rsp0
  have s3e := step_mov_mem64_reg64_uninit (cfg := runCfg) (pc := base + 0x3e#64) (disp := 0xffffffffffffffe0#64)
    (bs := [0x48#8, 0x89#8, 0x45#8, 0xe0#8]) (base := .rbp) (src := .rax) (rb := rb3e) (hNoExt _) (by decide) (by decide) dec_mov_rbp20_rax
  dsimp only at s3e
  rw [show rb3e.readReg64 .rbp = rsp0 - 8#64 by simp [rb3e, r64_write_eq_spc, hRbp], hDisp.2.2.1,
      show rb3e.readReg64 .rax = stdoutGlobalAddr pl by simp [rb3e, r64_write_eq_spc]] at s3e
  refine step_bind_c_spc (by simpa [BitVec.add_zero] using hAt3e 0 4 [0x48#8, 0x89#8, 0x45#8, 0xe0#8] (by decide) rfl) s3e (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0x3e#64 : BitVec 64) + BitVec.ofNat 64 [0x48#8, 0x89#8, 0x45#8, 0xe0#8].length = 0x42#64 from rfl]
  have s42 := step_lea_baseDisp (cfg := runCfg) (pc := base + 0x42#64) (disp := 0xffffffffffffffe0#64)
    (bs := [0x48#8, 0x8d#8, 0x45#8, 0xe0#8]) (dst := .rax) (base := .rbp) (rb := rb3e) (hNoExt _) (by decide) (by decide) dec_lea_rax_rbp20
  rw [show rb3e.readReg64 .rbp = rsp0 - 8#64 by simp [rb3e, r64_write_eq_spc, hRbp], hDisp.2.2.1] at s42
  refine step_bind_c_spc (hAt3e 4 4 [0x48#8, 0x8d#8, 0x45#8, 0xe0#8] (by decide) rfl) s42 (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0x42#64 : BitVec 64) + BitVec.ofNat 64 [0x48#8, 0x8d#8, 0x45#8, 0xe0#8].length = 0x46#64 from rfl]
  let rb46 := rb3e.writeReg64 .rax (rsp0 - 40#64)
  have s46 := step_mov_mem64_reg64_uninit (cfg := runCfg) (pc := base + 0x46#64) (disp := 0xffffffffffffffc0#64)
    (bs := [0x48#8, 0x89#8, 0x45#8, 0xc0#8]) (base := .rbp) (src := .rax) (rb := rb46) (hNoExt _) (by decide) (by decide) dec_mov_rbp40_rax
  dsimp only at s46
  rw [show rb46.readReg64 .rbp = rsp0 - 8#64 by simp [rb46, rb3e, r64_write_eq_spc, hRbp], hDisp.2.2.2,
      show rb46.readReg64 .rax = rsp0 - 40#64 by simp [rb46, r64_write_eq_spc]] at s46
  refine step_bind_c_spc (hAt3e 8 4 [0x48#8, 0x89#8, 0x45#8, 0xc0#8] (by decide) rfl) s46 (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0x46#64 : BitVec 64) + BitVec.ofNat 64 [0x48#8, 0x89#8, 0x45#8, 0xc0#8].length = 0x4a#64 from rfl]
  have s4a := step_lea_baseDisp (cfg := runCfg) (pc := base + 0x4a#64) (disp := 0xffffffffffffffc0#64)
    (bs := [0x48#8, 0x8d#8, 0x7d#8, 0xc0#8]) (dst := .rdi) (base := .rbp) (rb := rb46) (hNoExt _) (by decide) (by decide) dec_lea_rdi_rbp40
  rw [show rb46.readReg64 .rbp = rsp0 - 8#64 by simp [rb46, rb3e, r64_write_eq_spc, hRbp], hDisp.2.2.2] at s4a
  refine step_bind_c_spc (hAt3e 12 4 [0x48#8, 0x8d#8, 0x7d#8, 0xc0#8] (by decide) rfl) s4a (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0x4a#64 : BitVec 64) + BitVec.ofNat 64 [0x48#8, 0x8d#8, 0x7d#8, 0xc0#8].length = 0x4e#64 from rfl]
  let rb4e := rb46.writeReg64 .rdi (rsp0 - 72#64)
  have s4e := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x4e#64) (bs := [0x4c#8, 0x89#8, 0xf6#8]) (dst := .rsi) (src := .r14) (rb := rb4e) (hNoExt _) (by decide) (by decide) dec_mov_rsi_r14
  rw [show rb4e.readReg64 .r14 = args0 by simp [rb4e, rb46, rb3e, r64_write_eq_spc, hR14]] at s4e
  refine step_bind_c_spc (hAt3e 16 3 [0x4c#8, 0x89#8, 0xf6#8] (by decide) rfl) s4e (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0x4e#64 : BitVec 64) + BitVec.ofNat 64 [0x4c#8, 0x89#8, 0xf6#8].length = 0x51#64 from rfl]
  let rb51 := rb4e.writeReg64 .rsi args0
  have s51 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x51#64) (bs := [0x48#8, 0x89#8, 0xda#8]) (dst := .rdx) (src := .rbx) (rb := rb51) (hNoExt _) (by decide) (by decide) dec_mov_rdx_rbx
  rw [show rb51.readReg64 .rbx = args1 by simp [rb51, rb4e, rb46, rb3e, r64_write_eq_spc, hRbx]] at s51
  refine step_bind_c_spc (print_code_51 hReal) s51 (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0x51#64 : BitVec 64) + BitVec.ofNat 64 [0x48#8, 0x89#8, 0xda#8].length = 0x54#64 from rfl]
  let rb54 := rb51.writeReg64 .rdx args1
  refine reaches_done_spc ?_
  refine X86.pure_sepConj_intro_left rfl ?_
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb54)
  exact X86.pure_sepConj_intro_left
    ⟨by simp [rb54, rb51, rb4e, rb46, rb3e, r64_write_eq_spc, hRsp],
     by simp [rb54, rb51, rb4e, rb46, rb3e, r64_write_eq_spc, hRbp],
     by simp [rb54, rb51, rb4e, r64_write_eq_spc],
     by simp [rb54, rb51, r64_write_eq_spc],
     by simp [rb54, r64_write_eq_spc],
     by simp [rb54, rb51, rb4e, rb46, rb3e, r64_write_eq_spc, hRbx],
     by simp [rb54, rb51, rb4e, rb46, rb3e, r64_write_eq_spc, hR14],
     by simp [rb54, rb51, rb4e, rb46, rb3e, r64_write_eq_spc],
     by simp [rb54, rb51, rb4e, rb46, rb3e, r64_write_eq_spc],
     by simp [rb54, rb51, rb4e, rb46, rb3e, r64_write_eq_spc],
     by simpa [rb54, rb51, rb4e, rb46, rb3e, rflags_df_writeReg64_spc] using hDf⟩
    (by sep_perm)

private theorem print_part3_5a_68 {runCfg : RunCfg} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {rb5 : X86Regs} {rsp0 retAddr sRbp sR14 sRbx : BitVec 64}
    (hReal : codeAtomRealizesSlice stdioPrintAtom pl slice = true)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hRsp : rb5.readReg64 .rsp = rsp0 - 88#64)
    (hRax : rb5.readReg64 .rax = 0#64)
    (hDf : rb5.rflags.df = false) :
    let base := pl.atomAddr stdioPrintAtom.id
    X86.Reaches runCfg (base + 0x5a#64)
      (X86.codeAt base slice ∗ X86.regsOwn rb5 ∗ X86.retSlot rsp0 retAddr ∗
       X86.ptsToU64 (rsp0 - 8#64) .full sRbp ∗ X86.ptsToU64 (rsp0 - 16#64) .full sR14 ∗
       X86.ptsToU64 (rsp0 - 24#64) .full sRbx)
      (fun pc' =>
        ⌜pc' = retAddr⌝ ∗
        ∃ₛ rbOut : X86Regs,
          ⌜rbOut.readReg64 .rsp = rsp0 + 8#64 ∧
           rbOut.readReg64 .rbx = sRbx ∧ rbOut.readReg64 .rbp = sRbp ∧
           rbOut.readReg64 .r12 = rb5.readReg64 .r12 ∧ rbOut.readReg64 .r13 = rb5.readReg64 .r13 ∧
           rbOut.readReg64 .r14 = sR14 ∧ rbOut.readReg64 .r15 = rb5.readReg64 .r15 ∧
           rbOut.rflags.df = false⌝ ∗
          X86.regsOwn rbOut ∗ X86.retSlot rsp0 retAddr ∗
          X86.ptsToUninit (rsp0 - 8#64) 8 ∗ X86.ptsToUninit (rsp0 - 16#64) 8 ∗
          X86.ptsToUninit (rsp0 - 24#64) 8) := by
  intro base
  have hB := codeAt_atom_noReloc_eq hReal print_sub_5a_68.1 print_sub_5a_68.2.1 print_sub_5a_68.2.2
  have hAt : ∀ (d len : Nat) (sub : List (BitVec 8)), d + len ≤ 14 →
      ([0x48#8, 0x85#8, 0xc0#8, 0x75#8, 0x10#8, 0x48#8, 0x83#8, 0xc4#8, 0x40#8, 0x5b#8,
        0x41#8, 0x5e#8, 0x5d#8, 0xc3#8].drop d).take len = sub →
      X86.codeAt base slice ⊢ X86.codeAt (base + (0x5a#64 + BitVec.ofNat 64 d)) sub := fun d len sub hle heq => by
    rw [← BitVec.add_assoc]; exact X86.Entails.trans hB (codeAt_slice_sub_spc hle heq)
  have s5a := step_test_reg64_reg64 (cfg := runCfg) (pc := base + 0x5a#64) (bs := [0x48#8, 0x85#8, 0xc0#8]) (r1 := .rax) (r2 := .rax) (rb := rb5) (hNoExt _) (by decide) (by decide) dec_test_rax_rax
  rw [hRax, hDf] at s5a
  refine step_bind_exists_pure_c_spc (by simpa [BitVec.add_zero] using hAt 0 3 [0x48#8, 0x85#8, 0xc0#8] (by decide) rfl) s5a (by sep_perm) fun rb5d hAg5d => ?_
  rw [BitVec.add_assoc, show (0x5a#64 : BitVec 64) + BitVec.ofNat 64 [0x48#8, 0x85#8, 0xc0#8].length = 0x5d#64 from rfl]
  have hReg5d : ∀ r, rb5d.readReg64 r = rb5.readReg64 r := fun r => by rw [← readReg64_of_agree0_lsd hAg5d, readReg64_setRFlags]
  have hZf5d : rb5d.rflags.zf = true := by rw [← rflags_zf_of_agree_af_lsd hAg5d]; simp [X86Regs.setRFlags, computeLogicFlags]
  have hDf5d : rb5d.rflags.df = false := by rw [← rflags_df_of_agree_af_lsd hAg5d]; simp [X86Regs.setRFlags, computeLogicFlags]
  have s5d := step_jcc_rel (cfg := runCfg) (pc := base + 0x5d#64) (cc := .ne) (disp := 0x10#64) (bs := [0x75#8, 0x10#8]) (rb := rb5d) (hNoExt _) (by decide) (by decide) dec_jne_10
  rw [show evalCond .ne rb5d.rflags = false by simp [evalCond, hZf5d], ite_eq_right (fun h => absurd h Bool.false_ne_true),
      BitVec.add_assoc, show (0x5d#64 : BitVec 64) + BitVec.ofNat 64 [0x75#8, 0x10#8].length = 0x5f#64 from rfl] at s5d
  refine step_bind_c_spc (hAt 3 2 [0x75#8, 0x10#8] (by decide) rfl) s5d (by sep_perm) ?_
  have s5f := step_add_reg64_imm (cfg := runCfg) (pc := base + 0x5f#64) (imm := 0x40#64) (bs := [0x48#8, 0x83#8, 0xc4#8, 0x40#8]) (r := .rsp) (rb := rb5d) (hNoExt _) (by decide) (by decide) dec_add_rsp_40
  rw [hReg5d .rsp, hRsp, hDf5d, show rsp0 - 88#64 + 0x40#64 = rsp0 - 24#64 by bv_omega] at s5f
  generalize hrf : (computeAdd .Q64 (rsp0 - 88#64) 0x40#64 false false).2 = rf63 at s5f
  have hrfDf : rf63.df = false := by rw [← hrf]; exact computeAdd_df_spc _ _ _ _ _
  refine step_bind_c_spc (hAt 5 4 [0x48#8, 0x83#8, 0xc4#8, 0x40#8] (by decide) rfl) s5f (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0x5f#64 : BitVec 64) + BitVec.ofNat 64 [0x48#8, 0x83#8, 0xc4#8, 0x40#8].length = 0x63#64 from rfl]
  let rb63 := (rb5d.writeReg64 .rsp (rsp0 - 24#64)).setRFlags rf63
  have s63 := step_pop_reg64 (cfg := runCfg) (pc := base + 0x63#64) (bs := [0x5b#8]) (dst := .rbx) (rb := rb63) (q := .full) (v := sRbx) (hNoExt _) (by decide) (by decide) dec_pop_rbx
  dsimp only at s63; rw [show rb63.readReg64 .rsp = rsp0 - 24#64 by simp [rb63, readReg64_setRFlags, r64_write_eq_spc], show rsp0 - 24#64 + 8#64 = rsp0 - 16#64 by bv_omega] at s63
  refine step_bind_c_spc (hAt 9 1 [0x5b#8] (by decide) rfl) s63 (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0x63#64 : BitVec 64) + BitVec.ofNat 64 [0x5b#8].length = 0x64#64 from rfl]
  let rb64 := (rb63.writeReg64 .rsp (rsp0 - 16#64)).writeReg64 .rbx sRbx
  have s64 := step_pop_reg64 (cfg := runCfg) (pc := base + 0x64#64) (bs := [0x41#8, 0x5e#8]) (dst := .r14) (rb := rb64) (q := .full) (v := sR14) (hNoExt _) (by decide) (by decide) dec_pop_r14
  dsimp only at s64; rw [show rb64.readReg64 .rsp = rsp0 - 16#64 by simp [rb64, r64_write_eq_spc], show rsp0 - 16#64 + 8#64 = rsp0 - 8#64 by bv_omega] at s64
  refine step_bind_c_spc (hAt 10 2 [0x41#8, 0x5e#8] (by decide) rfl) s64 (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0x64#64 : BitVec 64) + BitVec.ofNat 64 [0x41#8, 0x5e#8].length = 0x66#64 from rfl]
  let rb66 := (rb64.writeReg64 .rsp (rsp0 - 8#64)).writeReg64 .r14 sR14
  have s66 := step_pop_reg64 (cfg := runCfg) (pc := base + 0x66#64) (bs := [0x5d#8]) (dst := .rbp) (rb := rb66) (q := .full) (v := sRbp) (hNoExt _) (by decide) (by decide) dec_pop_rbp
  dsimp only at s66; rw [show rb66.readReg64 .rsp = rsp0 - 8#64 by simp [rb66, r64_write_eq_spc], show rsp0 - 8#64 + 8#64 = rsp0 by bv_omega] at s66
  refine step_bind_c_spc (hAt 12 1 [0x5d#8] (by decide) rfl) s66 (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0x66#64 : BitVec 64) + BitVec.ofNat 64 [0x5d#8].length = 0x67#64 from rfl]
  let rb67 := (rb66.writeReg64 .rsp rsp0).writeReg64 .rbp sRbp
  have s67 := step_ret (cfg := runCfg) (pc := base + 0x67#64) (rb := rb67) (retAddr := retAddr) (q := .full) (hNoExt _)
  rw [show rb67.readReg64 .rsp = rsp0 by simp [rb67, r64_write_eq_spc]] at s67
  refine step_bind_c_spc (hAt 13 1 [0xc3#8] (by decide) rfl) s67 (by unfold X86.retSlot; sep_perm) ?_
  let rbOut := rb67.writeReg64 .rsp (rsp0 + 8#64)
  refine X86.Reaches.bupd_left (bupd_bind_spc (X86.Entails.trans (by sep_perm) (bupd_ptsToU64_head_spc (rsp0 - 8#64) sRbp))
    (bupd_bind_spc (X86.Entails.trans (by sep_perm) (bupd_ptsToU64_head_spc (rsp0 - 16#64) sR14))
      (X86.Entails.trans (by sep_perm) (bupd_ptsToU64_head_spc (rsp0 - 24#64) sRbx)))) ?_
  refine reaches_done_spc ?_
  refine X86.pure_sepConj_intro_left rfl ?_
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rbOut)
  refine X86.pure_sepConj_intro_left
    ⟨by simp [rbOut, r64_write_eq_spc],
     by simp [rbOut, rb67, rb66, rb64, r64_write_eq_spc],
     by simp [rbOut, rb67, r64_write_eq_spc],
     by simp [rbOut, rb67, rb66, rb64, rb63, readReg64_setRFlags, r64_write_eq_spc, hReg5d .r12],
     by simp [rbOut, rb67, rb66, rb64, rb63, readReg64_setRFlags, r64_write_eq_spc, hReg5d .r13],
     by simp [rbOut, rb67, rb66, r64_write_eq_spc],
     by simp [rbOut, rb67, rb66, rb64, rb63, readReg64_setRFlags, r64_write_eq_spc, hReg5d .r15],
     by simp [rbOut, rb67, rb66, rb64, rb63, rflags_df_writeReg64_spc, rflags_df_setRFlags_spc, hrfDf]⟩
    ?_
  refine X86.Entails.trans (by unfold X86.retSlot; sep_perm :
    _ ⊢ (X86.regsOwn rbOut ∗ X86.retSlot rsp0 retAddr ∗
         X86.ptsToUninit (rsp0 - 8#64) 8 ∗ X86.ptsToUninit (rsp0 - 16#64) 8 ∗
         X86.ptsToUninit (rsp0 - 24#64) 8) ∗ X86.codeAt base slice) (X86.sepConj_elim_left _ _)

private theorem sysvPreserved_reg_spc {rb1 rb2 : X86Regs} {sp' : BitVec 64}
    (hPres : SysvPreserved sysv6Cc (rb1.writeReg64 .rsp sp') rb2)
    (r : Reg64) (hr : r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15]) :
    rb2.readReg64 r = rb1.readReg64 r := by
  have hM : X86Loc.gpr r ∈ sysv6Cc.preservedLocs := by
    simp only [sysv6Cc, mkX86Cc, x86PreservedLocs, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have hL := hPres.2.2 (.gpr r) hM; dsimp only [x86LocEnv] at hL
  have hEq := eq_of_heq (Val.int.inj hL).2
  have hNe : Reg64.rsp ≠ r := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rw [hEq, readReg64_writeReg64_of_ne _ hNe]

private theorem print_join_37_ret {runCfg : RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {slice : List (BitVec 8)} {rb0 rbJ : X86Regs} {retAddr args0 args1 : BitVec 64}
    {qInit : Dfrac} {Pmid Q : X86.SepProp} {writeFmtStackNeed cap : Nat}
    (hReal : codeAtomRealizesSlice stdioPrintAtom pl slice = true)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hDf0 : rb0.rflags.df = false)
    (hCapGe88 : 88 ≤ cap) (hCapLe64 : cap ≤ 2 ^ 64)
    (hAlign16_88 : X86.rspAligned16 (rb0.readReg64 .rsp - 88#64))
    (hRspGe8_88 : 8 ≤ (rb0.readReg64 .rsp - 88#64).toNat)
    (hWriteFmtCap : writeFmtStackNeed + 8 ≤ cap - 88)
    (hWriteFmtDef : pl.isUndefWeakTarget (.sym stdoutRefWriteFmtSym false) = false)
    (hWriteFmtGot : ctx ⊢ GotSlotFrozen pl (.sym stdoutRefWriteFmtSym false))
    (hWriteFmt : ∀ refPtr handlePtr : BitVec 64,
      FnSpecAt runCfg (pl.symAddr stdoutRefWriteFmtSym) ctx
        (stdoutRefWriteFmtOkFnSpec refPtr handlePtr (stdoutGlobalAddr pl) args0 args1
          Pmid Q writeFmtStackNeed tls))
    (hRspJ : rbJ.readReg64 .rsp = rb0.readReg64 .rsp - 88#64)
    (hRbpJ : rbJ.readReg64 .rbp = rb0.readReg64 .rsp - 8#64)
    (hRbxJ : rbJ.readReg64 .rbx = args1)
    (hR14J : rbJ.readReg64 .r14 = args0)
    (hR12J : rbJ.readReg64 .r12 = rb0.readReg64 .r12)
    (hR13J : rbJ.readReg64 .r13 = rb0.readReg64 .r13)
    (hR15J : rbJ.readReg64 .r15 = rb0.readReg64 .r15)
    (hDfJ : rbJ.rflags.df = false) :
    let base := pl.atomAddr stdioPrintAtom.id
    let rsp0 := rb0.readReg64 .rsp
    X86.Reaches runCfg (base + 0x37#64)
      (X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv .erased ∗ X86.regsOwn rbJ ∗
       X86.retSlot rsp0 retAddr ∗ X86.stackBytes (rsp0 - 88#64) (cap - 88) ∗
       X86.ptsToU32 (stdoutGlobalAddr pl + 0x38#64) qInit 0#32 ∗ Pmid ∗
       X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗ X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r14) ∗
       X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .rbx) ∗
       X86.ptsToU64 (rsp0 - 80#64) .full 6#64 ∗
       X86.ptsToU64 (rsp0 - 88#64) .full (pl.atomAddr lanon_0563f8ce440dee261f897387ebbb08db_377AtomId) ∗
       X86.ptsToUninit (rsp0 - 32#64) 8 ∗ X86.ptsToUninit (rsp0 - 40#64) 8 ∗
       X86.ptsToUninit (rsp0 - 64#64) 24 ∗ X86.ptsToUninit (rsp0 - 72#64) 8)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs,
        ⌜SysvPreserved sysv6Cc rb0 rb'⌝ ∗ X86.regsOwn rb' ∗ X86.retSlot rsp0 retAddr ∗
        X86.stackBytes rsp0 cap ∗ X86.ptsToU32 (stdoutGlobalAddr pl + 0x38#64) qInit 0#32 ∗ Q) := by
  intro base rsp0
  have hDitDup : x86V4Arch.ditInv .erased = (x86V4Arch.ditInv .erased ∗ x86V4Arch.ditInv .erased) := by
    change X86.emp = (X86.emp ∗ X86.emp); simp
  -- Part 2 (0x37..0x54)
  have hp2 := print_part2_37_54 hReal hNoExt hRspJ hRbpJ hRbxJ hR14J hDfJ
  refine step_call_bind_frame_w5 (PFrame := ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv .erased ∗
      X86.retSlot rsp0 retAddr ∗ X86.stackBytes (rsp0 - 88#64) (cap - 88) ∗
      X86.ptsToU32 (stdoutGlobalAddr pl + 0x38#64) qInit 0#32 ∗ Pmid ∗
      X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗ X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r14) ∗
      X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .rbx) ∗
      X86.ptsToU64 (rsp0 - 80#64) .full 6#64 ∗
      X86.ptsToU64 (rsp0 - 88#64) .full (pl.atomAddr lanon_0563f8ce440dee261f897387ebbb08db_377AtomId) ∗
      X86.ptsToUninit (rsp0 - 32#64) 8 ∗ X86.ptsToUninit (rsp0 - 64#64) 24)
    (by sep_perm) hp2 fun rbW => ?_
  refine X86.Reaches.mono_pre (by sep_perm) ?_
  refine X86.reaches_pure_elim fun ⟨hRspW, _, hRdiW, hRsiW, hRdxW, _, _, hR12W, hR13W, hR15W, hDfW⟩ => ?_
  -- 0x54..0x5a: GOT call to (&Stdout as Write)::write_fmt
  obtain ⟨s1, s2, s3, s4, s5, s6, hs6, hChk6⟩ := (print_reloc_56 hReal).2
  have hCode54 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x54#64) [s1, s2, s3, s4, s5, s6] := by
    have hSub := codeAt_atom_subslice hReal (off := 0x54) (len := 6) (by decide +kernel)
    rw [hs6] at hSub; exact hSub
  let r56 : RelocSite := { offset := 0x56, kind := .gotpcrel, target := .sym stdoutRefWriteFmtSym false, addend := -4 }
  let wfSpec := stdoutRefWriteFmtOkFnSpec (rsp0 - 72#64) (rsp0 - 40#64) (stdoutGlobalAddr pl) args0 args1 Pmid Q writeFmtStackNeed tls
  have hCallWf := step_got_call (runCfg := runCfg) (pl := pl) (base := base) (off := 0x54) (r := r56)
    (s1 := s1) (s2 := s2) (s3 := s3) (s4 := s4) (s5 := s5) (s6 := s6) (ctx := ctx)
    (fnSpec := wfSpec) (rb := rbW) (cap := cap - 88)
    (hNoExt _) (hNoExt _) rfl rfl rfl hWriteFmtDef hWriteFmtGot
    (by dsimp only [wfSpec, stdoutRefWriteFmtOkFnSpec, sysv6Cc, mkX86Cc]; simp)
    (by rw [hRspW]; exact hAlign16_88) (by rw [hRspW]; exact hRspGe8_88) hDfW
    hWriteFmtCap
    (by change FnSpecAt runCfg (pl.codeTargetBase r56.target) ctx wfSpec
        rw [show pl.codeTargetBase r56.target = pl.symAddr stdoutRefWriteFmtSym by
              simp [r56, X86.ObjLink.LinkPlacement.codeTargetBase, X86.ObjLink.LinkPlacement.targetBase, hWriteFmtDef]]
        exact hWriteFmt (rsp0 - 72#64) (rsp0 - 40#64))
    hChk6
  dsimp only [wfSpec, stdoutRefWriteFmtOkFnSpec] at hCallWf
  rw [hRspW, show (BitVec.ofNat 64 (0x54 + 6) : BitVec 64) = 0x5a#64 from rfl] at hCallWf
  refine step_call_bind_frame_w5 (PFrame := X86.codeAt base slice ∗ ctx ∗ x86V4Arch.ditInv .erased ∗
      X86.retSlot rsp0 retAddr ∗ X86.ptsToU32 (stdoutGlobalAddr pl + 0x38#64) qInit 0#32 ∗
      X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗ X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r14) ∗
      X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .rbx) ∗
      X86.ptsToU64 (rsp0 - 80#64) .full 6#64 ∗
      X86.ptsToU64 (rsp0 - 88#64) .full (pl.atomAddr lanon_0563f8ce440dee261f897387ebbb08db_377AtomId) ∗
      X86.ptsToUninit (rsp0 - 32#64) 8 ∗ X86.ptsToUninit (rsp0 - 64#64) 24)
    (by
      rw [Helpers.readCallConvArgs_sysv6]; dsimp only
      refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.codeAt base slice ∗ ctx ∗ x86V4Arch.ditInv .erased) ∗ _) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _
        (X86.sepConj_mono (X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup _)) (X86.sepConj_mono_left _ hCode54))
          (X86.sepConj_mono (X86.Entails.of_eq (X86.pers_dup ctx)) (X86.Entails.of_eq hDitDup)))) ?_
      refine X86.Entails.trans (X86.pure_sepConj_intro_left
        (φ := rbW.readReg64 .rdi = rsp0 - 72#64 ∧ rbW.readReg64 .rsi = args0 ∧ rbW.readReg64 .rdx = args1)
        ⟨hRdiW, hRsiW, hRdxW⟩ X86.Entails.rfl) ?_
      dsimp only [rsp0]; sep_perm)
    hCallWf fun rb5 => ?_
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (⌜rb5.readReg64 .rsp = rsp0 - 88#64 ∧ SysvPreserved sysv6Cc (rbW.writeReg64 .rsp (rsp0 - 88#64 - 8#64)) rb5⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun ⟨hRsp5, hPres5⟩ => ?_
  rw [Helpers.readCallConvRets_sysv6]
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (⌜[Val.int .w64 (rb5.readReg64 .rax)] = [Val.int .w64 0#64]⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hRets5 => ?_
  have hRax5 : rb5.readReg64 .rax = 0#64 := eq_of_heq (Val.int.inj (List.cons.inj hRets5).1).2
  have hDf5 : rb5.rflags.df = false := by rw [hPres5.2.1]; simpa [rflags_df_writeReg64_spc] using hDfW
  have hPres5Reg : ∀ r ∈ [Reg64.r12, .r13, .r15], rb5.readReg64 r = rbW.readReg64 r := fun r hr =>
    sysvPreserved_reg_spc hPres5 r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with rfl | rfl | rfl <;> simp)
  -- Part 3 (0x5a..0x68): epilogue + ret
  have hp3 := print_part3_5a_68 (retAddr := retAddr)
    (sRbp := rb0.readReg64 .rbp) (sR14 := rb0.readReg64 .r14) (sRbx := rb0.readReg64 .rbx)
    hReal hNoExt hRsp5 hRax5 hDf5
  refine step_call_bind_frame_w5 (PFrame := ctx ∗ x86V4Arch.ditInv .erased ∗
      X86.stackBytes (rsp0 - 88#64) (cap - 88) ∗
      X86.ptsToU32 (stdoutGlobalAddr pl + 0x38#64) qInit 0#32 ∗ Q ∗
      X86.ptsToU64 (rsp0 - 40#64) .full (stdoutGlobalAddr pl) ∗
      X86.ptsToU64 (rsp0 - 72#64) .full (rsp0 - 40#64) ∗
      X86.ptsToU64 (rsp0 - 80#64) .full 6#64 ∗
      X86.ptsToU64 (rsp0 - 88#64) .full (pl.atomAddr lanon_0563f8ce440dee261f897387ebbb08db_377AtomId) ∗
      X86.ptsToUninit (rsp0 - 32#64) 8 ∗ X86.ptsToUninit (rsp0 - 64#64) 24)
    (by sep_perm) hp3 fun rbOut => ?_
  refine X86.Reaches.mono_pre (by sep_perm) ?_
  refine X86.reaches_pure_elim fun ⟨hRspOut, hRbxOut, hRbpOut, hR12Out, hR13Out, hR14Out, hR15Out, hDfOut⟩ => ?_
  have hPres : SysvPreserved sysv6Cc rb0 rbOut :=
    sysvPreserved_of_same_calleeSaved hRspOut (by rw [hDfOut, hDf0]) hRbxOut hRbpOut
      (hR12Out.trans ((hPres5Reg .r12 (by simp)).trans (hR12W.trans hR12J)))
      (hR13Out.trans ((hPres5Reg .r13 (by simp)).trans (hR13W.trans hR13J)))
      hR14Out (hR15Out.trans ((hPres5Reg .r15 (by simp)).trans (hR15W.trans hR15J)))
  refine X86.Reaches.bupd_left
    (bupd_bind_spc (X86.Entails.trans (by sep_perm) (bupd_ptsToU64_head_spc (rsp0 - 40#64) (stdoutGlobalAddr pl)))
    (bupd_bind_spc (X86.Entails.trans (by sep_perm) (bupd_ptsToU64_head_spc (rsp0 - 72#64) (rsp0 - 40#64)))
    (bupd_bind_spc (X86.Entails.trans (by sep_perm) (bupd_ptsToU64_head_spc (rsp0 - 80#64) 6#64))
      (X86.Entails.trans (by sep_perm) (bupd_ptsToU64_head_spc (rsp0 - 88#64) (pl.atomAddr lanon_0563f8ce440dee261f897387ebbb08db_377AtomId)))))) ?_
  refine reaches_done_spc ?_
  refine X86.pure_sepConj_intro_left rfl ?_
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rbOut)
  refine X86.pure_sepConj_intro_left hPres ?_
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ ((X86.ptsToUninit (rsp0 - 8#64) 8 ∗ X86.ptsToUninit (rsp0 - 16#64) 8 ∗
          X86.ptsToUninit (rsp0 - 24#64) 8 ∗ X86.ptsToUninit (rsp0 - 32#64) 8 ∗
          X86.ptsToUninit (rsp0 - 40#64) 8 ∗ X86.ptsToUninit (rsp0 - 64#64) 24 ∗
          X86.ptsToUninit (rsp0 - 72#64) 8 ∗ X86.ptsToUninit (rsp0 - 80#64) 8 ∗
          X86.ptsToUninit (rsp0 - 88#64) 8 ∗ X86.stackBytes (rsp0 - 88#64) (cap - 88)) ∗
         (X86.regsOwn rbOut ∗ X86.retSlot rsp0 retAddr ∗
          X86.ptsToU32 (stdoutGlobalAddr pl + 0x38#64) qInit 0#32 ∗ Q) ∗
         (ctx ∗ x86V4Arch.ditInv .erased))) ?_
  rw [← stack_split_88_print_spc rsp0 cap hCapGe88 hCapLe64]
  refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_elim_left _ _)) ?_
  sep_perm

public section

/-- Tight-stack unified warm/cold `FnSpec` for `std::io::stdio::_print(args0, args1)`.
    When `initVal = 0#32` (`STDOUT` already initialized), this is definitionally equal to
    `stdioPrintFnSpec`; when `initVal ≠ 0#32`, `_print` calls `OnceLock::initialize` first and
    transitions `STDOUT + 0x38` to `0#32`. -/
@[expose] def stdioPrintTightFnSpec (pl : LinkPlacement) (args0 args1 : BitVec 64)
    (qInit : Dfrac) (initVal : BitVec 32) (P Q : X86.SepProp)
    (stackNeed : Nat) (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | [.int .w64 a0, .int .w64 a1, .int .w64 _, .int .w64 _, .int .w64 _, .int .w64 _] =>
          ⌜a0 = args0 ∧ a1 = args1⌝ ∗
          X86.ptsToU32 (stdoutGlobalAddr pl + 0x38#64) qInit initVal ∗ P
        | _ => ⌜False⌝
      post := fun _ _ =>
        X86.ptsToU32 (stdoutGlobalAddr pl + 0x38#64) qInit 0#32 ∗ Q }

set_option maxHeartbeats 400000 in
/-- Placement-generic tight-stack proof of `std::io::stdio::_print` handling both the warm
    (`initVal = 0#32`) and cold (`initVal ≠ 0#32`, calling `OnceLock::initialize`) paths. -/
theorem stdioPrint_tight_fnSpecAt {runCfg : RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (args0 args1 : BitVec 64) (qInit : Dfrac) (initVal : BitVec 32)
    (P Pmid Q : X86.SepProp)
    (capStackNeed initStackNeed writeFmtStackNeed stackNeed : Nat)
    (_hStackMin : 96 ≤ stackNeed)
    (hCapStack : capStackNeed + 96 ≤ stackNeed)
    (hInitStack : initVal ≠ 0#32 → initStackNeed + 96 ≤ stackNeed)
    (hWriteFmtStack : writeFmtStackNeed + 96 ≤ stackNeed)
    (hCode : ctx ⊢ CodeAtomLoaded stdioPrintAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hWriteFmtDef : pl.isUndefWeakTarget (.sym stdoutRefWriteFmtSym false) = false)
    (hWriteFmtGot : ctx ⊢ GotSlotFrozen pl (.sym stdoutRefWriteFmtSym false))
    (hCapture : FnSpecAt runCfg (pl.atomAddr printCaptureAtom.id) ctx
      (printCaptureFalseFnSpec args0 args1 P capStackNeed tls))
    (hWarm : initVal = 0#32 → P ⊢ Pmid)
    (hCold : initVal ≠ 0#32 →
      FnSpecAt runCfg (pl.atomAddr onceLockInitStdoutAtom.id) ctx
        (onceLockInitZeroArgFnSpec
          (X86.ptsToU32 (stdoutGlobalAddr pl + 0x38#64) qInit initVal ∗ P)
          (X86.ptsToU32 (stdoutGlobalAddr pl + 0x38#64) qInit 0#32 ∗ Pmid)
          initStackNeed tls))
    (hWriteFmt : ∀ refPtr handlePtr : BitVec 64,
      FnSpecAt runCfg (pl.symAddr stdoutRefWriteFmtSym) ctx
        (stdoutRefWriteFmtOkFnSpec refPtr handlePtr (stdoutGlobalAddr pl) args0 args1
          Pmid Q writeFmtStackNeed tls)) :
    FnSpecAt runCfg (pl.atomAddr stdioPrintAtom.id) ctx
      (stdioPrintTightFnSpec pl args0 args1 qInit initVal P Q stackNeed tls) := by
  let base := pl.atomAddr stdioPrintAtom.id
  intro rb0 retAddr cap hAlign0 hDf0 hCap
  dsimp only [stdioPrintTightFnSpec] at hCap ⊢
  rw [Helpers.readCallConvArgs_sysv6]; dsimp only
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (ctx ∗ ⌜rb0.readReg64 .rdi = args0 ∧ rb0.readReg64 .rsi = args1⌝ ∗ _)) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ (X86.Entails.of_eq (X86.pers_dup ctx))) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ hCode)) ?_
  refine X86.Reaches.mono_pre (by sep_perm) ?_
  refine reaches_of_codeAtomLoaded fun slice hReal => ?_
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (⌜rb0.readReg64 .rdi = args0 ∧ rb0.readReg64 .rsi = args1⌝ ∗
         X86.stackBytes (rb0.readReg64 .rsp) cap ∗
         X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv .erased ∗
         X86.regsOwn rb0 ∗ X86.retSlot (rb0.readReg64 .rsp) retAddr ∗
         X86.ptsToU32 (stdoutGlobalAddr pl + 0x38#64) qInit initVal ∗ P)) ?_
  refine X86.reaches_pure_elim fun ⟨hRdi0, hRsi0⟩ => ?_
  refine reaches_stackBytes_bounds fun hRspCap hCapLe64 => ?_
  let rsp0 := rb0.readReg64 .rsp
  have hCapGe88 : 88 ≤ cap := by omega
  have hRspGe96 : 96 ≤ rsp0.toNat := by dsimp only [rsp0]; omega
  have hAlign16_88 : X86.rspAligned16 (rsp0 - 88#64) := by
    rw [show rsp0 - 88#64 = (rsp0 - 8#64) - 80#64 by bv_omega]
    have h8 := rspAlignedEntry_sub8_aligned16 hAlign0 (by omega)
    exact rspAligned16_sub_aligned16 h8 (by decide) (by rw [bv64_toNat_sub_of_le (by omega)]; omega)
  have hRspGe8_88 : 8 ≤ (rsp0 - 88#64).toNat := by rw [bv64_toNat_sub_of_le (by omega)]; omega
  have hDitDup : x86V4Arch.ditInv .erased = (x86V4Arch.ditInv .erased ∗ x86V4Arch.ditInv .erased) := by
    change X86.emp = (X86.emp ∗ X86.emp); simp
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ (X86.Entails.of_eq (stack_split_88_print_spc rsp0 cap hCapGe88 hCapLe64))) ?_
  -- Part 1 (0x00..0x24)
  have hp1 := print_part1_00_24 hReal hNoExt hRdi0 hRsi0 hDf0
  refine step_call_bind_frame_w5 (PFrame := ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv .erased ∗
      X86.retSlot rsp0 retAddr ∗ X86.ptsToU32 (stdoutGlobalAddr pl + 0x38#64) qInit initVal ∗ P ∗
      X86.ptsToUninit (rsp0 - 32#64) 8 ∗ X86.ptsToUninit (rsp0 - 40#64) 8 ∗
      X86.ptsToUninit (rsp0 - 64#64) 24 ∗ X86.ptsToUninit (rsp0 - 72#64) 8 ∗
      X86.stackBytes (rsp0 - 88#64) (cap - 88))
    (by sep_perm) hp1 fun rb1 => ?_
  refine X86.Reaches.mono_pre (by sep_perm) ?_
  refine X86.reaches_pure_elim fun ⟨hRsp1, hRbp1, hRdi1, hRsi1, hRbx1, hR14_1, hR12_1, hR13_1, hR15_1, hDf1⟩ => ?_
  -- 0x24..0x29: call print_to_buffer_if_capture_used
  let r25 : RelocSite := { offset := 0x25, kind := .plt32, target := .atom printCaptureAtom.id 0, addend := -4 }
  have hPc24 := codeAt_pc32_bytes hReal (r := r25) print_plt32_24_ok.2.2.1 (Or.inr rfl) print_reloc_25_notTls
    (off := 0x24) (len := 5) (by decide) (by decide) print_plt32_24_ok.1 print_plt32_24_ok.2.1 (Or.inl rfl)
  obtain ⟨hwLen25, hTgt25, hCode24⟩ := hPc24
  have hw4_25 : ∃ b0 b1 b2 b3, (slice.drop 0x25).take 4 = [b0, b1, b2, b3] := by
    match h : (slice.drop 0x25).take 4, hwLen25 with | [b0, b1, b2, b3], _ => exact ⟨b0, b1, b2, b3, rfl⟩
  obtain ⟨c0, c1, c2, c3, hwEq25⟩ := hw4_25
  rw [hwEq25] at hTgt25 hCode24
  rw [print_plt32_24_ok.2.2.2.1, print_plt32_24_ok.2.2.2.2, List.append_nil, List.cons_append, List.nil_append] at hCode24
  have hTgtCap : base + 0x24#64 + BitVec.ofNat 64 ([0xe8#8, c0, c1, c2, c3] : List (BitVec 8)).length +
      (X86.Obj.word32OfBytesLE [c0, c1, c2, c3] 0).signExtend 64 = pl.atomAddr printCaptureAtom.id := by
    rw [show ([0xe8#8, c0, c1, c2, c3] : List (BitVec 8)).length = 5 from rfl,
        BitVec.add_assoc base 0x24#64 5#64, show (0x24#64 : BitVec 64) + 5#64 = 0x29#64 from rfl]
    simpa [base, r25, X86.ObjLink.LinkPlacement.codeTargetBase, X86.ObjLink.LinkPlacement.targetBase,
      X86.ObjLink.LinkPlacement.isUndefWeakTarget] using hTgt25
  have hCallCap := FnSpecAt.call_rel (runCfg := runCfg) (pc := base + 0x24#64)
    (disp := (X86.Obj.word32OfBytesLE [c0, c1, c2, c3] 0).signExtend 64)
    (bs := [0xe8#8, c0, c1, c2, c3]) (ctx := ctx)
    (fnSpec := printCaptureFalseFnSpec args0 args1 P capStackNeed tls) (rb := rb1) (cap := cap - 88)
    (hNoExt _) (by simp) (by simp) (decode_call_rel32 c0 c1 c2 c3)
    (by dsimp only [printCaptureFalseFnSpec, sysv6Cc, mkX86Cc]; simp)
    (by rw [hRsp1]; exact hAlign16_88) (by rw [hRsp1]; exact hRspGe8_88) hDf1
    (by change capStackNeed + 8 ≤ cap - 88; omega)
    (by rw [hTgtCap]; exact hCapture)
  dsimp only [printCaptureFalseFnSpec] at hCallCap
  rw [hRsp1, BitVec.add_assoc, show (0x24#64 : BitVec 64) + BitVec.ofNat 64 ([0xe8#8, c0, c1, c2, c3] : List (BitVec 8)).length = 0x29#64 from rfl] at hCallCap
  refine step_call_bind_frame_w5 (PFrame := X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv .erased ∗
      X86.retSlot rsp0 retAddr ∗ X86.ptsToU32 (stdoutGlobalAddr pl + 0x38#64) qInit initVal ∗
      X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗ X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r14) ∗
      X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .rbx) ∗
      X86.ptsToU64 (rsp0 - 80#64) .full 6#64 ∗
      X86.ptsToU64 (rsp0 - 88#64) .full (pl.atomAddr lanon_0563f8ce440dee261f897387ebbb08db_377AtomId) ∗
      X86.ptsToUninit (rsp0 - 32#64) 8 ∗ X86.ptsToUninit (rsp0 - 40#64) 8 ∗
      X86.ptsToUninit (rsp0 - 64#64) 24 ∗ X86.ptsToUninit (rsp0 - 72#64) 8)
    (by
      rw [Helpers.readCallConvArgs_sysv6]; dsimp only
      refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv .erased) ∗ _) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _
        (X86.sepConj_mono (X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup _)) (X86.sepConj_mono_left _ hCode24))
          (X86.sepConj_mono (X86.Entails.of_eq (X86.pers_dup ctx))
            (X86.sepConj_mono (X86.Entails.of_eq (X86.pers_dup (tlsRes tls))) (X86.Entails.of_eq hDitDup))))) ?_
      refine X86.Entails.trans (X86.pure_sepConj_intro_left (φ := rb1.readReg64 .rdi = args0 ∧ rb1.readReg64 .rsi = args1)
        ⟨hRdi1, hRsi1⟩ X86.Entails.rfl) ?_
      dsimp only [rsp0]; sep_perm)
    hCallCap fun rb2 => ?_
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (⌜rb2.readReg64 .rsp = rsp0 - 88#64 ∧ SysvPreserved sysv6Cc (rb1.writeReg64 .rsp (rsp0 - 88#64 - 8#64)) rb2⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun ⟨hRsp2, hPres2⟩ => ?_
  rw [Helpers.readCallConvRets_sysv6]
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (⌜[Val.int .w64 (rb2.readReg64 .rax)] = [Val.int .w64 0#64]⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hRets2 => ?_
  have hRax2 : rb2.readReg64 .rax = 0#64 := eq_of_heq (Val.int.inj (List.cons.inj hRets2).1).2
  have hDf2 : rb2.rflags.df = false := by rw [hPres2.2.1]; simpa [rflags_df_writeReg64_spc] using hDf1
  have hPres2Reg : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], rb2.readReg64 r = rb1.readReg64 r :=
    sysvPreserved_reg_spc hPres2
  have hRbp2 : rb2.readReg64 .rbp = rsp0 - 8#64 := (hPres2Reg .rbp (by simp)).trans hRbp1
  have hRbx2 : rb2.readReg64 .rbx = args1 := (hPres2Reg .rbx (by simp)).trans hRbx1
  have hR14_2 : rb2.readReg64 .r14 = args0 := (hPres2Reg .r14 (by simp)).trans hR14_1
  have hR12_2 : rb2.readReg64 .r12 = rb0.readReg64 .r12 := (hPres2Reg .r12 (by simp)).trans hR12_1
  have hR13_2 : rb2.readReg64 .r13 = rb0.readReg64 .r13 := (hPres2Reg .r13 (by simp)).trans hR13_1
  have hR15_2 : rb2.readReg64 .r15 = rb0.readReg64 .r15 := (hPres2Reg .r15 (by simp)).trans hR15_1
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ X86.codeAt base slice ∗ _) ?_
  -- 0x29..0x2d: test al, al; jne 0x5f (not taken)
  have hB29 := codeAt_atom_noReloc_eq hReal print_sub_29_2d.1 print_sub_29_2d.2.1 print_sub_29_2d.2.2
  have s29 := step_test_reg8_reg8 (cfg := runCfg) (pc := base + 0x29#64) (bs := [0x84#8, 0xc0#8]) (r1 := .al) (r2 := .al) (rb := rb2) (hNoExt _) (by decide) (by decide) dec_test_al_al
  rw [show rb2.readReg8 .al = 0#8 by change (rb2.readReg64 .rax).extractLsb' 0 8 = 0#8; rw [hRax2]; rfl, hDf2] at s29
  refine step_bind_exists_pure_c_spc (X86.Entails.trans hB29 (by
    have h0 := codeAt_slice_sub_spc (base := base + 0x29#64) (full := [0x84#8, 0xc0#8, 0x75#8, 0x32#8]) (off := 0) (len := 2) (by decide) rfl
    simpa [BitVec.add_zero] using h0)) s29 (by sep_perm) fun rb2b hAg2b => ?_
  rw [BitVec.add_assoc, show (0x29#64 : BitVec 64) + BitVec.ofNat 64 [0x84#8, 0xc0#8].length = 0x2b#64 from rfl]
  have hReg2b : ∀ r, rb2b.readReg64 r = rb2.readReg64 r := fun r => by rw [← readReg64_of_agree0_lsd hAg2b, readReg64_setRFlags]
  have hZf2b : rb2b.rflags.zf = true := by rw [← rflags_zf_of_agree_af_lsd hAg2b]; simp [X86Regs.setRFlags, computeLogicFlags]
  have hDf2b : rb2b.rflags.df = false := by rw [← rflags_df_of_agree_af_lsd hAg2b]; simp [X86Regs.setRFlags, computeLogicFlags]
  have s2b := step_jcc_rel (cfg := runCfg) (pc := base + 0x2b#64) (cc := .ne) (disp := 0x32#64) (bs := [0x75#8, 0x32#8]) (rb := rb2b) (hNoExt _) (by decide) (by decide) dec_jne_32
  rw [show evalCond .ne rb2b.rflags = false by simp [evalCond, hZf2b], ite_eq_right (fun h => absurd h Bool.false_ne_true),
      BitVec.add_assoc, show (0x2b#64 : BitVec 64) + BitVec.ofNat 64 [0x75#8, 0x32#8].length = 0x2d#64 from rfl] at s2b
  refine step_bind_c_spc (X86.Entails.trans hB29 (by
    have h2 := codeAt_slice_sub_spc (base := base + 0x29#64) (full := [0x84#8, 0xc0#8, 0x75#8, 0x32#8]) (off := 2) (len := 2) (by decide) rfl
    rw [BitVec.add_assoc, show (0x29#64 : BitVec 64) + 2#64 = 0x2b#64 from rfl] at h2; exact h2)) s2b (by sep_perm) ?_
  -- 0x2d..0x33: mov eax, DWORD PTR [rip + STDOUT + 0x38]
  let r2f : RelocSite := { offset := 0x2f, kind := .pc32, target := .atom rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6STDOUTAtomId 0, addend := 52 }
  have hPc2d := codeAt_pc32_bytes hReal (r := r2f) print_pc32_2d_ok.2.2.1 (Or.inl rfl) print_reloc_2f_notTls
    (off := 0x2d) (len := 6) (by decide) (by decide) print_pc32_2d_ok.1 print_pc32_2d_ok.2.1 (Or.inr rfl)
  obtain ⟨hwLen2f, hTgt2f, hCode2d⟩ := hPc2d
  have hw4_2f : ∃ b0 b1 b2 b3, (slice.drop 0x2f).take 4 = [b0, b1, b2, b3] := by
    match h : (slice.drop 0x2f).take 4, hwLen2f with | [b0, b1, b2, b3], _ => exact ⟨b0, b1, b2, b3, rfl⟩
  obtain ⟨m0, m1, m2, m3, hwEq2f⟩ := hw4_2f
  rw [hwEq2f] at hTgt2f hCode2d
  rw [print_pc32_2d_ok.2.2.2.1, print_pc32_2d_ok.2.2.2.2, List.append_nil, List.cons_append, List.cons_append, List.nil_append] at hCode2d
  have hAddr2f : base + 0x2d#64 + BitVec.ofNat 64 ([0x8b#8, 0x05#8, m0, m1, m2, m3] : List (BitVec 8)).length +
      (X86.Obj.word32OfBytesLE [m0, m1, m2, m3] 0).signExtend 64 = stdoutGlobalAddr pl + 0x38#64 := by
    rw [show ([0x8b#8, 0x05#8, m0, m1, m2, m3] : List (BitVec 8)).length = 6 from rfl,
        BitVec.add_assoc base 0x2d#64 6#64, show (0x2d#64 : BitVec 64) + 6#64 = 0x33#64 from rfl]
    simpa [base, r2f, stdoutGlobalAddr, X86.ObjLink.LinkPlacement.codeTargetBase, X86.ObjLink.LinkPlacement.targetBase,
      X86.ObjLink.LinkPlacement.isUndefWeakTarget] using hTgt2f
  have s2d := step_mov_reg32_rip_mem32 (cfg := runCfg) (pc := base + 0x2d#64)
    (disp := (X86.Obj.word32OfBytesLE [m0, m1, m2, m3] 0).signExtend 64)
    (bs := [0x8b#8, 0x05#8, m0, m1, m2, m3]) (dst := .rax) (rb := rb2b) (q := qInit) (v := initVal)
    (hNoExt _) (by simp) (by simp) (decode_mov_eax_rip32 m0 m1 m2 m3)
  dsimp only at s2d; rw [hAddr2f] at s2d
  refine step_bind_c_spc hCode2d s2d (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0x2d#64 : BitVec 64) + BitVec.ofNat 64 ([0x8b#8, 0x05#8, m0, m1, m2, m3] : List (BitVec 8)).length = 0x33#64 from rfl]
  let rb33 := rb2b.writeReg64 .rax (initVal.zeroExtend 64)
  -- 0x33..0x37: test eax, eax; jne 0x68
  have hB33 := codeAt_atom_noReloc_eq hReal print_sub_33_37.1 print_sub_33_37.2.1 print_sub_33_37.2.2
  have s33 := step_test_reg32_reg32 (cfg := runCfg) (pc := base + 0x33#64) (bs := [0x85#8, 0xc0#8]) (r1 := .rax) (r2 := .rax) (rb := rb33) (hNoExt _) (by decide) (by decide) dec_test_eax_eax
  rw [show rb33.readReg64 .rax = initVal.zeroExtend 64 by simp [rb33, r64_write_eq_spc],
      show rb33.rflags.df = false by simpa [rb33, rflags_df_writeReg64_spc] using hDf2b] at s33
  refine step_bind_exists_pure_c_spc (X86.Entails.trans hB33 (by
    have h0 := codeAt_slice_sub_spc (base := base + 0x33#64) (full := [0x85#8, 0xc0#8, 0x75#8, 0x31#8]) (off := 0) (len := 2) (by decide) rfl
    simpa [BitVec.add_zero] using h0)) s33 (by sep_perm) fun rb35 hAg35 => ?_
  rw [BitVec.add_assoc, show (0x33#64 : BitVec 64) + BitVec.ofNat 64 [0x85#8, 0xc0#8].length = 0x35#64 from rfl]
  have hReg35 : ∀ r, rb35.readReg64 r = rb33.readReg64 r := fun r => by rw [← readReg64_of_agree0_lsd hAg35, readReg64_setRFlags]
  have hDf35 : rb35.rflags.df = false := by rw [← rflags_df_of_agree_af_lsd hAg35]; simp [X86Regs.setRFlags, computeLogicFlags]
  have hWriteFmtCap : writeFmtStackNeed + 8 ≤ cap - 88 := by omega
  -- Branch on `initVal = 0#32` (warm) vs `initVal ≠ 0#32` (cold)
  by_cases hInit : initVal = 0#32
  · subst hInit
    have hZf35 : rb35.rflags.zf = true := by rw [← rflags_zf_of_agree_af_lsd hAg35]; simp [X86Regs.setRFlags, computeLogicFlags]
    have s35 := step_jcc_rel (cfg := runCfg) (pc := base + 0x35#64) (cc := .ne) (disp := 0x31#64) (bs := [0x75#8, 0x31#8]) (rb := rb35) (hNoExt _) (by decide) (by decide) dec_jne_31
    rw [show evalCond .ne rb35.rflags = false by simp [evalCond, hZf35], ite_eq_right (fun h => absurd h Bool.false_ne_true),
        BitVec.add_assoc, show (0x35#64 : BitVec 64) + BitVec.ofNat 64 [0x75#8, 0x31#8].length = 0x37#64 from rfl] at s35
    refine step_bind_c_spc (X86.Entails.trans hB33 (by
      have h2 := codeAt_slice_sub_spc (base := base + 0x33#64) (full := [0x85#8, 0xc0#8, 0x75#8, 0x31#8]) (off := 2) (len := 2) (by decide) rfl
      rw [BitVec.add_assoc, show (0x33#64 : BitVec 64) + 2#64 = 0x35#64 from rfl] at h2; exact h2)) s35 (by sep_perm) ?_
    exact X86.Reaches.mono_pre
      (by
        refine X86.Entails.trans (by sep_perm : _ ⊢ P ∗ _) ?_
        refine X86.Entails.trans (X86.sepConj_mono_left _ (hWarm rfl)) ?_
        dsimp only [rsp0]; sep_perm)
      (print_join_37_ret hReal hNoExt hDf0 hCapGe88 hCapLe64 hAlign16_88 hRspGe8_88 hWriteFmtCap
        hWriteFmtDef hWriteFmtGot hWriteFmt
        (by rw [hReg35 .rsp]; simp [rb33, r64_write_eq_spc, hReg2b .rsp, hRsp2, rsp0])
        (by rw [hReg35 .rbp]; simp [rb33, r64_write_eq_spc, hReg2b .rbp, hRbp2, rsp0])
        (by rw [hReg35 .rbx]; simp [rb33, r64_write_eq_spc, hReg2b .rbx, hRbx2])
        (by rw [hReg35 .r14]; simp [rb33, r64_write_eq_spc, hReg2b .r14, hR14_2])
        (by rw [hReg35 .r12]; simp [rb33, r64_write_eq_spc, hReg2b .r12, hR12_2])
        (by rw [hReg35 .r13]; simp [rb33, r64_write_eq_spc, hReg2b .r13, hR13_2])
        (by rw [hReg35 .r15]; simp [rb33, r64_write_eq_spc, hReg2b .r15, hR15_2])
        hDf35)
  · have hZf35 : rb35.rflags.zf = false := by
      rw [← rflags_zf_of_agree_af_lsd hAg35]
      simp only [X86Regs.setRFlags, computeLogicFlags, opSizeMask, BitVec.and_self]
      have hNe64 : (((initVal.zeroExtend 64).truncate 32).zeroExtend 64 &&& 0xffffffff#64) ≠ 0#64 := by
        intro h; apply hInit
        have h0 : initVal.toNat = 0 := by
          have hlt : initVal.toNat < 2 ^ 32 := initVal.isLt
          have ht := congrArg BitVec.toNat h
          have hm : initVal.toNat &&& (2 ^ 32 - 1) = initVal.toNat := by
            have := Nat.and_two_pow_sub_one_eq_mod initVal.toNat 32
            simpa [Nat.mod_eq_of_lt hlt] using this
          simp only [BitVec.toNat_and, BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth,
            Nat.mod_eq_of_lt (show initVal.toNat < 2 ^ 64 by omega), Nat.mod_eq_of_lt hlt,
            show (0xffffffff#64 : BitVec 64).toNat = 2 ^ 32 - 1 from rfl,
            show (0#64 : BitVec 64).toNat = 0 from rfl] at ht
          omega
        exact BitVec.eq_of_toNat_eq h0
      exact beq_false_of_ne hNe64
    have s35 := step_jcc_rel (cfg := runCfg) (pc := base + 0x35#64) (cc := .ne) (disp := 0x31#64) (bs := [0x75#8, 0x31#8]) (rb := rb35) (hNoExt _) (by decide) (by decide) dec_jne_31
    rw [show evalCond .ne rb35.rflags = true by simp [evalCond, hZf35], ite_eq_left rfl,
        BitVec.add_assoc base 0x35#64 _, BitVec.add_assoc base _ 0x31#64,
        show (0x35#64 : BitVec 64) + BitVec.ofNat 64 [0x75#8, 0x31#8].length + 0x31#64 = 0x68#64 from rfl] at s35
    refine step_bind_c_spc (X86.Entails.trans hB33 (by
      have h2 := codeAt_slice_sub_spc (base := base + 0x33#64) (full := [0x85#8, 0xc0#8, 0x75#8, 0x31#8]) (off := 2) (len := 2) (by decide) rfl
      rw [BitVec.add_assoc, show (0x33#64 : BitVec 64) + 2#64 = 0x35#64 from rfl] at h2; exact h2)) s35 (by sep_perm) ?_
    -- 0x68..0x6d: call onceLockInitStdoutAtom
    let r69 : RelocSite := { offset := 0x69, kind := .plt32, target := .atom onceLockInitStdoutAtom.id 0, addend := -4 }
    have hPc68 := codeAt_pc32_bytes hReal (r := r69) print_plt32_68_ok.2.2.1 (Or.inr rfl) print_reloc_69_notTls
      (off := 0x68) (len := 5) (by decide) (by decide) print_plt32_68_ok.1 print_plt32_68_ok.2.1 (Or.inl rfl)
    obtain ⟨hwLen69, hTgt69, hCode68⟩ := hPc68
    have hw4_69 : ∃ b0 b1 b2 b3, (slice.drop 0x69).take 4 = [b0, b1, b2, b3] := by
      match h : (slice.drop 0x69).take 4, hwLen69 with | [b0, b1, b2, b3], _ => exact ⟨b0, b1, b2, b3, rfl⟩
    obtain ⟨i0, i1, i2, i3, hwEq69⟩ := hw4_69
    rw [hwEq69] at hTgt69 hCode68
    rw [print_plt32_68_ok.2.2.2.1, print_plt32_68_ok.2.2.2.2, List.append_nil, List.cons_append, List.nil_append] at hCode68
    have hTgtInit : base + 0x68#64 + BitVec.ofNat 64 ([0xe8#8, i0, i1, i2, i3] : List (BitVec 8)).length +
        (X86.Obj.word32OfBytesLE [i0, i1, i2, i3] 0).signExtend 64 = pl.atomAddr onceLockInitStdoutAtom.id := by
      rw [show ([0xe8#8, i0, i1, i2, i3] : List (BitVec 8)).length = 5 from rfl,
          BitVec.add_assoc base 0x68#64 5#64, show (0x68#64 : BitVec 64) + 5#64 = 0x6d#64 from rfl]
      simpa [base, r69, X86.ObjLink.LinkPlacement.codeTargetBase, X86.ObjLink.LinkPlacement.targetBase,
        X86.ObjLink.LinkPlacement.isUndefWeakTarget] using hTgt69
    have hRsp35 : rb35.readReg64 .rsp = rsp0 - 88#64 := by
      rw [hReg35 .rsp]; simp [rb33, r64_write_eq_spc, hReg2b .rsp, hRsp2]
    have hInitSt := hInitStack hInit
    let initSpec := onceLockInitZeroArgFnSpec
      (X86.ptsToU32 (stdoutGlobalAddr pl + 0x38#64) qInit initVal ∗ P)
      (X86.ptsToU32 (stdoutGlobalAddr pl + 0x38#64) qInit 0#32 ∗ Pmid)
      initStackNeed tls
    have hCallInit := FnSpecAt.call_rel (runCfg := runCfg) (pc := base + 0x68#64)
      (disp := (X86.Obj.word32OfBytesLE [i0, i1, i2, i3] 0).signExtend 64)
      (bs := [0xe8#8, i0, i1, i2, i3]) (ctx := ctx) (fnSpec := initSpec) (rb := rb35) (cap := cap - 88)
      (hNoExt _) (by simp) (by simp) (decode_call_rel32 i0 i1 i2 i3)
      (by dsimp only [initSpec, onceLockInitZeroArgFnSpec, sysv6Cc, mkX86Cc]; simp)
      (by rw [hRsp35]; exact hAlign16_88) (by rw [hRsp35]; exact hRspGe8_88) hDf35
      (by change initStackNeed + 8 ≤ cap - 88; omega)
      (by rw [hTgtInit]; exact hCold hInit)
    dsimp only [initSpec, onceLockInitZeroArgFnSpec] at hCallInit
    rw [hRsp35, BitVec.add_assoc, show (0x68#64 : BitVec 64) + BitVec.ofNat 64 ([0xe8#8, i0, i1, i2, i3] : List (BitVec 8)).length = 0x6d#64 from rfl] at hCallInit
    refine step_call_bind_frame_w5 (PFrame := X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv .erased ∗
        X86.retSlot rsp0 retAddr ∗
        X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗ X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r14) ∗
        X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .rbx) ∗
        X86.ptsToU64 (rsp0 - 80#64) .full 6#64 ∗
        X86.ptsToU64 (rsp0 - 88#64) .full (pl.atomAddr lanon_0563f8ce440dee261f897387ebbb08db_377AtomId) ∗
        X86.ptsToUninit (rsp0 - 32#64) 8 ∗ X86.ptsToUninit (rsp0 - 40#64) 8 ∗
        X86.ptsToUninit (rsp0 - 64#64) 24 ∗ X86.ptsToUninit (rsp0 - 72#64) 8)
      (by
        refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv .erased) ∗ _) ?_
        refine X86.Entails.trans (X86.sepConj_mono_left _
          (X86.sepConj_mono (X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup _)) (X86.sepConj_mono_left _ hCode68))
            (X86.sepConj_mono (X86.Entails.of_eq (X86.pers_dup ctx))
              (X86.sepConj_mono (X86.Entails.of_eq (X86.pers_dup (tlsRes tls))) (X86.Entails.of_eq hDitDup))))) ?_
        dsimp only [rsp0]; sep_perm)
      hCallInit fun rb6d => ?_
    refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (⌜rb6d.readReg64 .rsp = rsp0 - 88#64 ∧ SysvPreserved sysv6Cc (rb35.writeReg64 .rsp (rsp0 - 88#64 - 8#64)) rb6d⌝ ∗ _)) ?_
    refine X86.reaches_pure_elim fun ⟨hRsp6d, hPres6d⟩ => ?_
    have hDf6d : rb6d.rflags.df = false := by rw [hPres6d.2.1]; simpa [rflags_df_writeReg64_spc] using hDf35
    have hPres6dReg : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], rb6d.readReg64 r = rb35.readReg64 r :=
      sysvPreserved_reg_spc hPres6d
    refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ X86.codeAt base slice ∗ _) ?_
    -- 0x6d..0x6f: jmp 0x37
    have hB6d := codeAt_atom_noReloc_eq hReal print_sub_6d_6f.1 print_sub_6d_6f.2.1 print_sub_6d_6f.2.2
    have s6d := step_jmp_rel (cfg := runCfg) (pc := base + 0x6d#64) (disp := 0xffffffffffffffc8#64) (bs := [0xeb#8, 0xc8#8]) (rb := rb6d) (hNoExt _) (by decide) (by decide) dec_jmp_c8
    rw [BitVec.add_assoc base 0x6d#64 _, BitVec.add_assoc base _ 0xffffffffffffffc8#64,
        show (0x6d#64 : BitVec 64) + BitVec.ofNat 64 [0xeb#8, 0xc8#8].length + 0xffffffffffffffc8#64 = 0x37#64 from rfl] at s6d
    refine step_bind_c_spc hB6d s6d (by sep_perm) ?_
    exact X86.Reaches.mono_pre (by dsimp only [rsp0]; sep_perm)
      (print_join_37_ret hReal hNoExt hDf0 hCapGe88 hCapLe64 hAlign16_88 hRspGe8_88 hWriteFmtCap
        hWriteFmtDef hWriteFmtGot hWriteFmt hRsp6d
        (by rw [hPres6dReg .rbp (by simp), hReg35 .rbp]; simp [rb33, r64_write_eq_spc, hReg2b .rbp, hRbp2, rsp0])
        (by rw [hPres6dReg .rbx (by simp), hReg35 .rbx]; simp [rb33, r64_write_eq_spc, hReg2b .rbx, hRbx2])
        (by rw [hPres6dReg .r14 (by simp), hReg35 .r14]; simp [rb33, r64_write_eq_spc, hReg2b .r14, hR14_2])
        (by rw [hPres6dReg .r12 (by simp), hReg35 .r12]; simp [rb33, r64_write_eq_spc, hReg2b .r12, hR12_2])
        (by rw [hPres6dReg .r13 (by simp), hReg35 .r13]; simp [rb33, r64_write_eq_spc, hReg2b .r13, hR13_2])
        (by rw [hPres6dReg .r15 (by simp), hReg35 .r15]; simp [rb33, r64_write_eq_spc, hReg2b .r15, hR15_2])
        hDf6d)

end -- public section

-- ═════════════════════════════════════════════════════════════════════════════
-- 5. Turnkey `stdioPrint_{lit,u64}_{warm,cold,end_to_end}_fnSpecAt`
-- ═════════════════════════════════════════════════════════════════════════════

public section

/-- Unlocked `STDOUT` payload (`ReentrantLock` fields = `0`) combined with
    `RefCell<LineWriter<StdoutRaw>>` buffer and abstract stdout stream state. -/
@[expose] def stdoutLockReadyState (lockPtr cap bufPtr : BitVec 64)
    (Out : List (BitVec 8) → X86.SepProp) (outBytes bufBytes : List (BitVec 8)) : X86.SepProp :=
  X86.ptsToU64 lockPtr .full 0#64 ∗
  X86.ptsToU32 (lockPtr + 8#64) .full 0#32 ∗
  X86.ptsToU32 (lockPtr + 0xc#64) .full 0#32 ∗
  stdoutLockBufState lockPtr cap bufPtr Out outBytes bufBytes

/-- Tight stack budget for `unix::Stdout::write_all`. -/
@[expose] def stdoutUnixWriteStack (posixWriteStack : Nat) : Nat :=
  max 256 (posixWriteStack + 80)

/-- Tight stack budget for `BufWriter<StdoutRaw>::flush_buf`. -/
@[expose] def stdoutFlushBufStack (posixWriteStack memmoveStack : Nat) : Nat :=
  max 256 (max (posixWriteStack + 112) (memmoveStack + 112))

/-- Tight stack budget for `BufWriter<StdoutRaw>::write_all_cold`. -/
@[expose] def stdoutColdBufStack (posixWriteStack memcpyStack memmoveStack : Nat) : Nat :=
  max 256
    (max (stdoutFlushBufStack posixWriteStack memmoveStack + 48)
      (max (memcpyStack + 48) (stdoutUnixWriteStack posixWriteStack + 48)))

/-- Tight stack budget for `<StdoutLock as io::Write>::write_all`. -/
@[expose] def stdoutWriteAllStack (posixWriteStack memcpyStack memmoveStack : Nat) : Nat :=
  max 256
    (max (memcpyStack + 64)
      (max (stdoutFlushBufStack posixWriteStack memmoveStack + 64)
        (max (stdoutUnixWriteStack posixWriteStack + 64)
          (stdoutColdBufStack posixWriteStack memcpyStack memmoveStack + 64))))

/-- Tight stack budget for `Adapter<StdoutLock>::write_str`. -/
@[expose] def stdoutWriteStrStack (posixWriteStack memcpyStack memmoveStack : Nat) : Nat :=
  max 256 (stdoutWriteAllStack posixWriteStack memcpyStack memmoveStack + 48)

/-- Tight stack budget for `std::io::stdio::_print` on the warm literal-string path. -/
@[expose] def stdioPrintLitWarmStack (posixWriteStack memcpyStack memmoveStack : Nat) : Nat :=
  max 112 (max 104 (stdoutWriteStrStack posixWriteStack memcpyStack memmoveStack) + 96) + 96

/-- Tight stack budget for `OnceLock::initialize` of `STDOUT`. -/
@[expose] def stdoutOnceInitStack (shimStack allocStack : Nat) : Nat :=
  max 256 (max (shimStack + 48) (allocStack + 48)) + 160

/-- Tight stack budget for `std::io::stdio::_print` on the cold literal-string path. -/
@[expose] def stdioPrintLitColdStack
    (posixWriteStack memcpyStack memmoveStack shimStack allocStack : Nat) : Nat :=
  max (stdoutOnceInitStack shimStack allocStack + 96)
    (stdioPrintLitWarmStack posixWriteStack memcpyStack memmoveStack)

/-- Tight stack budget for `<u64 as core::fmt::Display>::fmt` writing to `StdoutLock`. -/
@[expose] def stdoutDispU64Stack (posixWriteStack memcpyStack memmoveStack : Nat) : Nat :=
  max 320 (stdoutWriteStrStack posixWriteStack memcpyStack memmoveStack + 64)

/-- Tight stack budget for `std::io::stdio::_print` on the warm `u64` + newline path. -/
@[expose] def stdioPrintU64WarmStack (posixWriteStack memcpyStack memmoveStack : Nat) : Nat :=
  max 112 (112 + stdoutDispU64Stack posixWriteStack memcpyStack memmoveStack + 96) + 96

/-- Tight stack budget for `std::io::stdio::_print` on the cold `u64` + newline path. -/
@[expose] def stdioPrintU64ColdStack
    (posixWriteStack memcpyStack memmoveStack shimStack allocStack : Nat) : Nat :=
  max (stdoutOnceInitStack shimStack allocStack + 96)
    (stdioPrintU64WarmStack posixWriteStack memcpyStack memmoveStack)

/-- Static code, read-only data, GOT, and symbol-resolution link hypotheses shared by all
    `std::io::stdio::_print` turnkey theorems. -/
structure StdoutPrintBaseEnv (runCfg : RunCfg) (pl : LinkPlacement) (ctx : X86.SepProp) where
  hNoExt : ∀ pc, runCfg.prog.externAt? pc = none
  hCodePrint : ctx ⊢ CodeAtomLoaded stdioPrintAtom pl
  hCodeCap : ctx ⊢ CodeAtomLoaded printCaptureAtom pl
  hCodeRefWriteFmt : ctx ⊢ CodeAtomLoaded stdoutRefWriteFmtAtom pl
  hCodeFmtWrite : ctx ⊢ CodeAtomLoaded coreFmtWriteAtom pl
  hCodeWriteStr : ctx ⊢ CodeAtomLoaded
    rNvXNvNtCsiaXzZB6mOEP_3std2io17default_write_fmtINtB2_7AdapterNtNtB4_5stdio10StdoutLockENtNtCs9L9tuJX2du2_4core3fmt5Write9write_strB6Atom pl
  hCodeWriteAll : ctx ⊢ CodeAtomLoaded
    rNvXsi_NtNtCsiaXzZB6mOEP_3std2io5stdioNtB5_10StdoutLockNtB7_5Write9write_allAtom pl
  hCodeWriteAllCold : ctx ⊢ CodeAtomLoaded
    rNvMs_NtNtNtCsiaXzZB6mOEP_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE14write_all_coldBaAtom pl
  hCodeFlushBuf : ctx ⊢ CodeAtomLoaded
    rNvMs_NtNtNtCsiaXzZB6mOEP_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaAtom pl
  hCodeUnixWriteAll : ctx ⊢ CodeAtomLoaded
    rNvYNtNtNtNtCsiaXzZB6mOEP_3std3sys5stdio4unix6StdoutNtNtBa_2io5Write9write_allBaAtom pl
  hCodeMemrchr : ctx ⊢ CodeAtomLoaded
    rNvNtNtCs9L9tuJX2du2_4core5slice6memchr7memrchrAtom pl
  hVtable : ctx ⊢ RODataAtomLoaded stdoutLockFmtVtableAtom pl
  hRefWriteFmtAddr : pl.symAddr stdoutRefWriteFmtSym = pl.atomAddr stdoutRefWriteFmtAtom.id
  hFmtWriteAddr : pl.symAddr coreFmtWriteSym = pl.atomAddr coreFmtWriteAtom.id
  hWriteAllAddr : pl.symAddr stdoutLockWriteAllSym =
    pl.atomAddr rNvXsi_NtNtCsiaXzZB6mOEP_3std2io5stdioNtB5_10StdoutLockNtB7_5Write9write_allAtomId
  hColdAddr : pl.symAddr stdoutWriteAllColdSym =
    pl.atomAddr rNvMs_NtNtNtCsiaXzZB6mOEP_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE14write_all_coldBaAtomId
  hMemrchrAddr : pl.symAddr memrchrSym =
    pl.atomAddr rNvNtNtCs9L9tuJX2du2_4core5slice6memchr7memrchrAtomId
  hWriteFmtDef : pl.isUndefWeakTarget (.sym stdoutRefWriteFmtSym false) = false
  hWriteFmtGot : ctx ⊢ GotSlotFrozen pl (.sym stdoutRefWriteFmtSym false)
  hDefId : pl.isUndefWeakTarget (.sym threadCurrentIdSym false) = false
  hFmtDef : pl.isUndefWeakTarget (.sym coreFmtWriteSym false) = false
  hFmtGot : ctx ⊢ GotSlotFrozen pl (.sym coreFmtWriteSym false)
  hWriteAllDef : pl.isUndefWeakTarget (.sym stdoutLockWriteAllSym false) = false
  hWriteAllGot : ctx ⊢ GotSlotFrozen pl (.sym stdoutLockWriteAllSym false)
  hDropDef : pl.isUndefWeakTarget (.sym customOwnerDropSym false) = false
  hDropGot : ctx ⊢ GotSlotFrozen pl (.sym customOwnerDropSym false)
  hMemrchrDef : pl.isUndefWeakTarget (.sym memrchrSym false) = false
  hMemrchrGot : ctx ⊢ GotSlotFrozen pl (.sym memrchrSym false)
  hMemcpyDef : pl.isUndefWeakTarget (.sym "memcpy" false) = false
  hMemcpyGot : ctx ⊢ GotSlotFrozen pl (.sym "memcpy" false)
  hPanicBorrowDef : pl.isUndefWeakTarget (.sym "_RNvNtCs9L9tuJX2du2_4core4cell22panic_already_borrowed" false) = false
  hPanicBorrowGot : ctx ⊢ GotSlotFrozen pl (.sym "_RNvNtCs9L9tuJX2du2_4core4cell22panic_already_borrowed" false)
  hColdDef : pl.isUndefWeakTarget (.sym stdoutWriteAllColdSym false) = false
  hColdGot : ctx ⊢ GotSlotFrozen pl (.sym stdoutWriteAllColdSym false)
  hWriteDef : pl.isUndefWeakTarget (.sym "write" false) = false
  hWriteGot : ctx ⊢ GotSlotFrozen pl (.sym "write" false)
  hErrnoDef : pl.isUndefWeakTarget (.sym "__errno_location" false) = false
  hErrnoGot : ctx ⊢ GotSlotFrozen pl (.sym "__errno_location" false)
  hOsFnDef : pl.isUndefWeakTarget (.sym "_RNvNtNtNtCs9L9tuJX2du2_4core2io5error12os_functions12OS_FUNCTIONS" false) = false
  hOsFnGot : ctx ⊢ GotSlotFrozen pl (.sym "_RNvNtNtNtCs9L9tuJX2du2_4core2io5error12os_functions12OS_FUNCTIONS" false)
  hGetOsDef : pl.isUndefWeakTarget (.sym "_RNvNtNtNtCs9L9tuJX2du2_4core2io5error12os_functions16get_os_functions" false) = false
  hGetOsGot : ctx ⊢ GotSlotFrozen pl (.sym "_RNvNtNtNtCs9L9tuJX2du2_4core2io5error12os_functions16get_os_functions" false)
  hSetOsDef : pl.isUndefWeakTarget (.sym "_RNvNvNtNtNtCs9L9tuJX2du2_4core2io5error12os_functions13set_functions19set_functions_inner" false) = false
  hSetOsGot : ctx ⊢ GotSlotFrozen pl (.sym "_RNvNvNtNtNtCs9L9tuJX2du2_4core2io5error12os_functions13set_functions19set_functions_inner" false)
  hMemmoveDef : pl.isUndefWeakTarget (.sym "memmove" false) = false
  hMemmoveGot : ctx ⊢ GotSlotFrozen pl (.sym "memmove" false)
  hIdxDef : pl.isUndefWeakTarget (.sym "_RNvNtNtCs9L9tuJX2du2_4core5slice5index16slice_index_fail" false) = false
  hIdxGot : ctx ⊢ GotSlotFrozen pl (.sym "_RNvNtNtCs9L9tuJX2du2_4core5slice5index16slice_index_fail" false)
  hUnwDef : pl.isUndefWeakTarget (.sym "_Unwind_Resume" false) = false
  hPanDef : pl.isUndefWeakTarget (.sym "_RNvNtCs9L9tuJX2du2_4core9panicking16panic_in_cleanup" false) = false
  hPanGot : ctx ⊢ GotSlotFrozen pl (.sym "_RNvNtCs9L9tuJX2du2_4core9panicking16panic_in_cleanup" false)

/-- Static link hypotheses for cold `STDOUT` `OnceLock::initialize`. -/
structure StdoutColdInitEnv (pl : LinkPlacement) (ctx : X86.SepProp) where
  hStdoutNe : stdoutGlobalAddr pl ≠ 0#64
  hOnceCallAddr : pl.symAddr onceCallSym = pl.atomAddr onceCallAtom.id
  hCodeInit : ctx ⊢ CodeAtomLoaded onceLockInitStdoutAtom pl
  hCodeOnceCall : ctx ⊢ CodeAtomLoaded onceCallAtom pl
  hCodeClosure : ctx ⊢ CodeAtomLoaded
    rNCINvMs0_NtNtCsiaXzZB6mOEP_3std4sync4onceNtB8_4Once15call_once_forceNCINvMNtBa_9once_lockINtB1b_8OnceLockINtNtBa_14reentrant_lock13ReentrantLockINtNtCs9L9tuJX2du2_4core4cell7RefCellINtNtNtNtBc_2io8buffered10linewriter10LineWriterNtNtB31_5stdio9StdoutRawEEEE10initializeNCINvB1a_11get_or_initNCNvB3I_6stdout0E0zE0E0BcAtom pl
  hVtable : ctx ⊢ RODataAtomLoaded lanon_0563f8ce440dee261f897387ebbb08db_3Atom pl
  hOnceCallDef : pl.isUndefWeakTarget (.sym onceCallSym false) = false
  hOnceCallGot : ctx ⊢ GotSlotFrozen pl (.sym onceCallSym false)
  hSysDef : pl.isUndefWeakTarget (.sym "syscall" false) = false
  hErrLocDef : pl.isUndefWeakTarget (.sym "__errno_location" false) = false
  hSysGot : ctx ⊢ GotSlotFrozen pl (.sym "syscall" false)
  hErrLocGot : ctx ⊢ GotSlotFrozen pl (.sym "__errno_location" false)
  hShimDef : pl.isUndefWeakTarget (.sym rustNoAllocShimSym false) = false
  hShimGot : ctx ⊢ GotSlotFrozen pl (.sym rustNoAllocShimSym false)
  hAllocDef : pl.isUndefWeakTarget (.sym rustAllocSym false) = false
  hAllocGot : ctx ⊢ GotSlotFrozen pl (.sym rustAllocSym false)
  hUnwrapDef : pl.isUndefWeakTarget (.sym optionUnwrapFailedSym false) = false
  hUnwrapGot : ctx ⊢ GotSlotFrozen pl (.sym optionUnwrapFailedSym false)
  hErrDef : pl.isUndefWeakTarget (.sym rawVecHandleErrorSym false) = false
  hErrGot : ctx ⊢ GotSlotFrozen pl (.sym rawVecHandleErrorSym false)

/-- Static link hypotheses for `<u64 as core::fmt::Display>::fmt` formatting. -/
structure StdoutU64FmtEnv (pl : LinkPlacement) (ctx : X86.SepProp) (qLut : Dfrac) where
  hCodeDisp : ctx ⊢ CodeAtomLoaded
    rNvXsd_NtNtNtCs9L9tuJX2du2_4core3fmt3num3impyNtB9_7Display3fmtAtom pl
  hCodeInner : ctx ⊢ CodeAtomLoaded
    rNvMsf_NtNtNtCs9L9tuJX2du2_4core3fmt3num3impy10_fmt_innerAtom pl
  hCodePad : ctx ⊢ CodeAtomLoaded
    rNvMsa_NtCs9L9tuJX2du2_4core3fmtNtB5_9Formatter12pad_integralAtom pl
  hCodePref : ctx ⊢ CodeAtomLoaded
    rNvNvMsa_NtCs9L9tuJX2du2_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl
  hLut : ctx ⊢ X86.ptsTo (pl.atomAddr decDigitsLutAtom.id) qLut decDigitsLutAtom.bytes
  hPanicGot : ctx ⊢ GotSlotFrozen pl (.sym "_RNvNtCs9L9tuJX2du2_4core9panicking18panic_bounds_check" false)
  hPadAddr : pl.symAddr "_RNvMsa_NtCs9L9tuJX2du2_4core3fmtNtB5_9Formatter12pad_integral" =
    pl.atomAddr rNvMsa_NtCs9L9tuJX2du2_4core3fmtNtB5_9Formatter12pad_integralAtom.id
  hPadDef : pl.isUndefWeakTarget (.sym "_RNvMsa_NtCs9L9tuJX2du2_4core3fmtNtB5_9Formatter12pad_integral" false) = false
  hPadGot : ctx ⊢ GotSlotFrozen pl (.sym "_RNvMsa_NtCs9L9tuJX2du2_4core3fmtNtB5_9Formatter12pad_integral" false)

end -- public section

private theorem ptsTo_len_allOnes_false_spc {addr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (hLen : bs.length = 2 ^ 64 - 1) :
    X86.ptsTo addr dq bs ⊢ ⌜False⌝ := by
  have hNe : bs ≠ [] := by intro h; simp [h] at hLen
  refine X86.Entails.trans (X86.ptsTo_va_bound hNe) (X86.pure_elim fun hVa => ?_)
  exfalso
  have hLim : X86_USER_VA_LIMIT.toNat < 2 ^ 64 - 1 := by decide
  omega


private theorem reaches_sepExists_elim_spc {α : Sort _} {cfg : RunCfg} {pc : BitVec 64}
    {Φ : α → X86.SepProp} {R : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (h : ∀ x, X86.Reaches cfg pc (Φ x ∗ R) post) :
    X86.Reaches cfg pc ((∃ₛ x, Φ x) ∗ R) post :=
  X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepExists_sepConj_left Φ R))
    (X86.Reaches.exists_left h)

private theorem fnSpecAt_conseq_sysv6_spc {runCfg : RunCfg} {addr : BitVec 64}
    {ctx : X86.SepProp} [X86.SepPersistent ctx] {s1 s2 : FnSpec} (R : X86.SepProp)
    (h : FnSpecAt runCfg addr ctx s1)
    (hCc1 : s1.cc = sysv6Cc) (hCc2 : s2.cc = sysv6Cc)
    (hLm : s1.lm = s2.lm) (hTls : s1.tls = s2.tls)
    (hStack : s1.stackNeed ≤ s2.stackNeed)
    (hPre : ∀ a0 a1 a2 a3 a4 a5 : BitVec 64,
      s2.spec.pre [.int .w64 a0, .int .w64 a1, .int .w64 a2, .int .w64 a3, .int .w64 a4, .int .w64 a5] ⊢
      s1.spec.pre [.int .w64 a0, .int .w64 a1, .int .w64 a2, .int .w64 a3, .int .w64 a4, .int .w64 a5] ∗ R)
    (hPost : ∀ a0 a1 a2 a3 a4 a5 r0 : BitVec 64,
      (s1.spec.post [.int .w64 a0, .int .w64 a1, .int .w64 a2, .int .w64 a3, .int .w64 a4, .int .w64 a5]
        [.int .w64 r0] ∗ R) ⊢
      s2.spec.post [.int .w64 a0, .int .w64 a1, .int .w64 a2, .int .w64 a3, .int .w64 a4, .int .w64 a5]
        [.int .w64 r0]) :
    FnSpecAt runCfg addr ctx s2 := by
  intro rb retAddr cap hSp hDf hCap
  have hRun := X86.Reaches.frame (R := R) (h rb retAddr cap hSp hDf (Nat.le_trans hStack hCap))
  rw [hCc1, hLm, hTls] at hRun
  rw [hCc2]
  rw [Helpers.readCallConvArgs_sysv6] at hRun ⊢
  refine X86.Reaches.conseq ?_ (fun pc' => ?_) hRun
  · refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ (hPre _ _ _ _ _ _))))))) ?_
    sep_perm
  · refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) ?_
    refine X86.sepConj_mono_right _ ?_
    refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
    refine X86.sepExists_mono fun rb' => ?_
    rw [Helpers.readCallConvRets_sysv6]
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (⌜SysvPreserved sysv6Cc rb rb'⌝ ∗ X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
           X86.stackBytes (rb.readReg64 .rsp) cap ∗
           (s1.spec.post [.int .w64 (rb.readReg64 .rdi), .int .w64 (rb.readReg64 .rsi),
              .int .w64 (rb.readReg64 .rdx), .int .w64 (rb.readReg64 .rcx),
              .int .w64 (rb.readReg64 .r8), .int .w64 (rb.readReg64 .r9)]
              [.int .w64 (rb'.readReg64 .rax)] ∗ R))) ?_
    refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_right _ (hPost _ _ _ _ _ _ _))))

private theorem fnSpecAt_conseq_sysv6_noFrame_spc {runCfg : RunCfg} {addr : BitVec 64}
    {ctx : X86.SepProp} [X86.SepPersistent ctx] {s1 s2 : FnSpec}
    (h : FnSpecAt runCfg addr ctx s1)
    (hCc1 : s1.cc = sysv6Cc) (hCc2 : s2.cc = sysv6Cc)
    (hLm : s1.lm = s2.lm) (hTls : s1.tls = s2.tls)
    (hStack : s1.stackNeed ≤ s2.stackNeed)
    (hPre : ∀ a0 a1 a2 a3 a4 a5 : BitVec 64,
      s2.spec.pre [.int .w64 a0, .int .w64 a1, .int .w64 a2, .int .w64 a3, .int .w64 a4, .int .w64 a5] ⊢
      s1.spec.pre [.int .w64 a0, .int .w64 a1, .int .w64 a2, .int .w64 a3, .int .w64 a4, .int .w64 a5])
    (hPost : ∀ a0 a1 a2 a3 a4 a5 r0 : BitVec 64,
      s1.spec.post [.int .w64 a0, .int .w64 a1, .int .w64 a2, .int .w64 a3, .int .w64 a4, .int .w64 a5]
        [.int .w64 r0] ⊢
      s2.spec.post [.int .w64 a0, .int .w64 a1, .int .w64 a2, .int .w64 a3, .int .w64 a4, .int .w64 a5]
        [.int .w64 r0]) :
    FnSpecAt runCfg addr ctx s2 :=
  fnSpecAt_conseq_sysv6_spc X86.emp h hCc1 hCc2 hLm hTls hStack
    (fun a0 a1 a2 a3 a4 a5 => X86.Entails.trans (hPre a0 a1 a2 a3 a4 a5) (by sep_perm))
    (fun a0 a1 a2 a3 a4 a5 r0 => X86.Entails.trans (by sep_perm) (hPost a0 a1 a2 a3 a4 a5 r0))

private theorem fnSpecAt_posixWrite_frame_spc {runCfg : RunCfg} {tls : Option (BitVec 64)}
    {addr ptr len : BitVec 64} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {P R : X86.SepProp} {Q : BitVec 64 → X86.SepProp} {stackNeed : Nat}
    (h : FnSpecAt runCfg addr ctx (posixWriteStdoutFnSpec ptr len P Q stackNeed tls)) :
    FnSpecAt runCfg addr ctx
      (posixWriteStdoutFnSpec ptr len (P ∗ R) (fun n => Q n ∗ R) stackNeed tls) :=
  fnSpecAt_conseq_sysv6_spc R h rfl rfl rfl rfl (Nat.le_refl _)
    (fun _ _ _ _ _ _ => by dsimp only [posixWriteStdoutFnSpec]; sep_perm)
    (fun _ _ _ _ _ _ _ => by
      dsimp only [posixWriteStdoutFnSpec]
      refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
      exact X86.sepExists_mono fun _ => by sep_perm)

private theorem unixStdoutWriteAll_ptsTo_spc {runCfg : RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (env : StdoutPrintBaseEnv runCfg pl ctx)
    (Out : List (BitVec 8) → X86.SepProp) (posixWriteStack : Nat)
    (hPosixWrite : ∀ {dq : Dfrac} (ptr : BitVec 64) (outCur chunk : List (BitVec 8)),
      0 < chunk.length → chunk.length < 2 ^ 64 →
      FnSpecAt runCfg (pl.symAddr "write") ctx
        (posixWriteStdoutFnSpec ptr (BitVec.ofNat 64 chunk.length)
          (Out outCur ∗ X86.ptsTo ptr dq chunk)
          (fun n => Out (outCur ++ chunk.take n.toNat) ∗ X86.ptsTo ptr dq chunk)
          posixWriteStack tls))
    (dq : Dfrac) (chunkPtr : BitVec 64) (outCur chunk : List (BitVec 8))
    (hLt : chunk.length < 2 ^ 64) :
    FnSpecAt runCfg
      (pl.atomAddr rNvYNtNtNtNtCsiaXzZB6mOEP_3std3sys5stdio4unix6StdoutNtNtBa_2io5Write9write_allBaAtomId) ctx
      (stdoutRawWriteAllOkFnSpec chunkPtr (BitVec.ofNat 64 chunk.length)
        (Out outCur ∗ X86.ptsTo chunkPtr dq chunk)
        (Out (outCur ++ chunk) ∗ X86.ptsTo chunkPtr dq chunk)
        (stdoutUnixWriteStack posixWriteStack) tls) := by
  by_cases hAllOnes : chunk.length = 2 ^ 64 - 1
  · intro rb retAddr cap _ _ _
    dsimp only [stdoutRawWriteAllOkFnSpec]
    rw [Helpers.readCallConvArgs_sysv6]; dsimp only
    refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ X86.ptsTo chunkPtr dq chunk ∗ _) ?_
    refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ (ptsTo_len_allOnes_false_spc hAllOnes)) ?_
    exact X86.reaches_pure_elim False.elim
  · have hNeNeg : BitVec.ofNat 64 chunk.length ≠ 0xffffffffffffffff#64 := by
      intro h
      have ht := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt] at ht
      exact hAllOnes ht
    have hRaw := unixStdoutWriteAll_fnSpecAt (runCfg := runCfg) (tls := tls) (pl := pl) (ctx := ctx)
      chunkPtr (BitVec.ofNat 64 chunk.length)
      (fun k => Out (outCur ++ chunk.take k) ∗ X86.ptsTo chunkPtr dq chunk)
      posixWriteStack (stdoutUnixWriteStack posixWriteStack)
      hNeNeg (Nat.le_max_left _ _) (Nat.le_max_right _ _)
      env.hCodeUnixWriteAll env.hNoExt env.hWriteDef env.hWriteGot env.hErrnoDef env.hErrnoGot
      env.hOsFnDef env.hOsFnGot env.hGetOsDef env.hGetOsGot env.hSetOsDef env.hSetOsGot
      env.hIdxDef env.hIdxGot env.hUnwDef env.hPanDef env.hPanGot
      (fun k hk => by
        have hkLt : k < chunk.length := by
          simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt] using hk
        have hSub : BitVec.ofNat 64 chunk.length - BitVec.ofNat 64 k =
            BitVec.ofNat 64 (chunk.drop k).length := by
          rw [List.length_drop]; apply BitVec.eq_of_toNat_eq
          rw [bv64_toNat_sub_of_le (by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt]; omega)]
          simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt,
            Nat.mod_eq_of_lt (show chunk.length - k < 2 ^ 64 by omega)]
        rw [hSub]
        have hW := fnSpecAt_posixWrite_frame_spc (R := X86.ptsTo chunkPtr dq (chunk.take k))
          (hPosixWrite (dq := dq) (chunkPtr + BitVec.ofNat 64 k) (outCur ++ chunk.take k) (chunk.drop k)
            (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega))
        refine fnSpecAt_conseq_sysv6_noFrame_spc hW rfl rfl rfl rfl (Nat.le_refl _)
          (fun _ _ _ _ _ _ => by
            dsimp only [posixWriteStdoutFnSpec]
            rw [X86.ptsTo_split (k := k) (Nat.le_of_lt hkLt) (Nat.le_of_lt hLt)]; sep_perm)
          (fun _ _ _ _ _ _ _ => by
            dsimp only [posixWriteStdoutFnSpec]
            refine X86.sepExists_mono fun n => ?_
            refine X86.pure_sepConj_elim_left fun ⟨hR, h1, h2⟩ => ?_
            refine X86.pure_sepConj_intro_left ⟨hR, h1, h2⟩ ?_
            rw [X86.ptsTo_split (k := k) (Nat.le_of_lt hkLt) (Nat.le_of_lt hLt),
                List.append_assoc, ← List.take_add]; sep_perm))
    have hLenEq : (BitVec.ofNat 64 chunk.length).toNat = chunk.length := by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt]
    rw [hLenEq, List.take_zero, List.append_nil, List.take_length] at hRaw
    exact hRaw

private theorem bufWriterFlushBuf_mem_spc {runCfg : RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (env : StdoutPrintBaseEnv runCfg pl ctx)
    (Out : List (BitVec 8) → X86.SepProp) (posixWriteStack memmoveStack : Nat)
    (hPosixWrite : ∀ {dq : Dfrac} (ptr : BitVec 64) (outCur chunk : List (BitVec 8)),
      0 < chunk.length → chunk.length < 2 ^ 64 →
      FnSpecAt runCfg (pl.symAddr "write") ctx
        (posixWriteStdoutFnSpec ptr (BitVec.ofNat 64 chunk.length)
          (Out outCur ∗ X86.ptsTo ptr dq chunk)
          (fun n => Out (outCur ++ chunk.take n.toNat) ∗ X86.ptsTo ptr dq chunk)
          posixWriteStack tls))
    (hMemmove : ∀ (dst src : BitVec 64) (P : X86.SepProp),
      FnSpecAt runCfg (pl.symAddr "memmove") ctx (memmoveZeroFnSpec dst src P memmoveStack tls))
    (selfPtr cap bufPtr : BitVec 64) (outCur bufCur : List (BitVec 8))
    (hBufLe : bufCur.length ≤ cap.toNat) (hCapNe : cap.toNat < 2 ^ 64 - 1) :
    FnSpecAt runCfg
      (pl.atomAddr rNvMs_NtNtNtCsiaXzZB6mOEP_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaAtomId) ctx
      (flushBufOkFnSpec selfPtr
        (X86.ptsToU64 (selfPtr + 8#64) .full bufPtr ∗
         X86.ptsToU64 (selfPtr + 0x10#64) .full (BitVec.ofNat 64 bufCur.length) ∗
         X86.ptsTo (selfPtr + 0x18#64) .full [0#8] ∗
         stdoutBufMem bufPtr cap.toNat bufCur ∗ Out outCur)
        (X86.ptsToU64 (selfPtr + 8#64) .full bufPtr ∗
         X86.ptsToU64 (selfPtr + 0x10#64) .full 0#64 ∗
         X86.ptsTo (selfPtr + 0x18#64) .full [0#8] ∗
         stdoutBufMem bufPtr cap.toNat [] ∗ Out (outCur ++ bufCur))
        (stdoutFlushBufStack posixWriteStack memmoveStack) tls) := by
  intro rb retAddr stkCap hSp hDf hCap
  dsimp only [flushBufOkFnSpec, stdoutBufMem]
  rw [Helpers.readCallConvArgs_sysv6]; dsimp only
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (∃ₛ raw : List (BitVec 8), ⌜raw.length = cap.toNat ∧ raw.take bufCur.length = bufCur⌝ ∗ X86.ptsTo bufPtr .full raw) ∗ _) ?_
  refine reaches_sepExists_elim_spc fun raw => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ ⌜raw.length = cap.toNat ∧ raw.take bufCur.length = bufCur⌝ ∗ _) ?_
  refine X86.reaches_pure_elim fun ⟨hRawLen, hRawTake⟩ => ?_
  have hBufLt : bufCur.length < 2 ^ 64 := by omega
  have hLenNeNeg : BitVec.ofNat 64 bufCur.length ≠ 0xffffffffffffffff#64 := by
    intro h; have ht := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hBufLt] at ht; omega
  have hFl := bufWriterFlushBuf_fnSpecAt (runCfg := runCfg) (tls := tls) (pl := pl) (ctx := ctx)
    selfPtr bufPtr (BitVec.ofNat 64 bufCur.length) 0#8
    (fun k => Out (outCur ++ bufCur.take k) ∗ X86.ptsTo bufPtr .full raw)
    posixWriteStack memmoveStack (stdoutFlushBufStack posixWriteStack memmoveStack)
    hLenNeNeg (Nat.le_max_left _ _)
    (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
    (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
    env.hCodeFlushBuf env.hNoExt env.hWriteDef env.hWriteGot env.hErrnoDef env.hErrnoGot
    env.hOsFnDef env.hOsFnGot env.hGetOsDef env.hGetOsGot env.hSetOsDef env.hSetOsGot
    env.hMemmoveDef env.hMemmoveGot env.hIdxDef env.hIdxGot env.hUnwDef env.hPanDef env.hPanGot
    (fun k hk => by
      have hkLt : k < bufCur.length := by simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hBufLt] using hk
      have hSub : BitVec.ofNat 64 bufCur.length - BitVec.ofNat 64 k =
          BitVec.ofNat 64 (bufCur.drop k).length := by
        rw [List.length_drop]; apply BitVec.eq_of_toNat_eq
        rw [bv64_toNat_sub_of_le (by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hBufLt]; omega)]
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hBufLt,
          Nat.mod_eq_of_lt (show bufCur.length - k < 2 ^ 64 by omega)]
      rw [hSub]
      have hRawSplit : X86.ptsTo bufPtr .full raw =
          (X86.ptsTo bufPtr .full (bufCur.take k) ∗
           X86.ptsTo (bufPtr + BitVec.ofNat 64 k) .full (bufCur.drop k) ∗
           X86.ptsTo (bufPtr + BitVec.ofNat 64 bufCur.length) .full (raw.drop bufCur.length)) := by
        rw [X86.ptsTo_split (k := bufCur.length) (by omega) (by omega), hRawTake,
            X86.ptsTo_split (k := k) (Nat.le_of_lt hkLt) (Nat.le_of_lt hBufLt), X86.sepConj_assoc]
      have hW := fnSpecAt_posixWrite_frame_spc
        (R := X86.ptsTo bufPtr .full (bufCur.take k) ∗ X86.ptsTo (bufPtr + BitVec.ofNat 64 bufCur.length) .full (raw.drop bufCur.length))
        (hPosixWrite (dq := .full) (bufPtr + BitVec.ofNat 64 k) (outCur ++ bufCur.take k) (bufCur.drop k)
          (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega))
      refine fnSpecAt_conseq_sysv6_noFrame_spc hW rfl rfl rfl rfl (Nat.le_refl _)
        (fun _ _ _ _ _ _ => by dsimp only [posixWriteStdoutFnSpec]; rw [hRawSplit]; sep_perm)
        (fun _ _ _ _ _ _ _ => by
          dsimp only [posixWriteStdoutFnSpec]
          refine X86.sepExists_mono fun n => ?_
          refine X86.pure_sepConj_elim_left fun ⟨hR, h1, h2⟩ => ?_
          refine X86.pure_sepConj_intro_left ⟨hR, h1, h2⟩ ?_
          rw [hRawSplit, List.append_assoc, ← List.take_add]; sep_perm))
    (fun _ => hMemmove _ _ _)
  have hLenEq : (BitVec.ofNat 64 bufCur.length).toNat = bufCur.length := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hBufLt]
  have hRun := hFl rb retAddr stkCap hSp hDf hCap
  dsimp only [flushBufOkFnSpec] at hRun
  rw [Helpers.readCallConvArgs_sysv6, hLenEq, List.take_zero, List.append_nil, List.take_length] at hRun
  simp only [ite_self] at hRun
  refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_) hRun
  refine X86.sepConj_mono_right _ (X86.sepExists_mono fun rb' => ?_)
  refine X86.Entails.trans (by sep_perm : _ ⊢ X86.ptsTo bufPtr .full raw ∗ _) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _
    (X86.Entails.trans (X86.pure_sepConj_intro_left (φ := raw.length = cap.toNat ∧ raw.take 0 = []) ⟨hRawLen, rfl⟩ X86.Entails.rfl)
      (X86.sepExists_intro (fun r => ⌜r.length = cap.toNat ∧ r.take 0 = []⌝ ∗ X86.ptsTo bufPtr .full r) raw))) ?_
  sep_perm

private theorem bufWriterWriteAllCold_mem_spc {runCfg : RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (env : StdoutPrintBaseEnv runCfg pl ctx)
    (Out : List (BitVec 8) → X86.SepProp) (posixWriteStack memcpyStack memmoveStack : Nat)
    (hPosixWrite : ∀ {dq : Dfrac} (ptr : BitVec 64) (outCur chunk : List (BitVec 8)),
      0 < chunk.length → chunk.length < 2 ^ 64 →
      FnSpecAt runCfg (pl.symAddr "write") ctx
        (posixWriteStdoutFnSpec ptr (BitVec.ofNat 64 chunk.length)
          (Out outCur ∗ X86.ptsTo ptr dq chunk)
          (fun n => Out (outCur ++ chunk.take n.toNat) ∗ X86.ptsTo ptr dq chunk)
          posixWriteStack tls))
    (hMemcpy : ∀ {dq : Dfrac} (dst src : BitVec 64) (dstOld srcBs : List (BitVec 8)),
      dstOld.length = srcBs.length → srcBs.length < 2 ^ 64 →
      FnSpecAt runCfg (pl.symAddr "memcpy") ctx
        (memcpyGenericFnSpec dst src (BitVec.ofNat 64 srcBs.length)
          (X86.ptsTo dst .full dstOld ∗ X86.ptsTo src dq srcBs)
          (X86.ptsTo dst .full srcBs ∗ X86.ptsTo src dq srcBs)
          memcpyStack tls))
    (hMemmove : ∀ (dst src : BitVec 64) (P : X86.SepProp),
      FnSpecAt runCfg (pl.symAddr "memmove") ctx (memmoveZeroFnSpec dst src P memmoveStack tls))
    (dq : Dfrac) (selfPtr cap bufPtr chunkPtr : BitVec 64)
    (outCur bufCur chunk : List (BitVec 8))
    (hBufLe : bufCur.length ≤ cap.toNat) (hCapNe : cap.toNat < 2 ^ 64 - 1)
    (hChunkLt : chunk.length < 2 ^ 64) :
    let res := bufWriterStep cap.toNat outCur bufCur chunk
    FnSpecAt runCfg (pl.symAddr stdoutWriteAllColdSym) ctx
      (bufWriterWriteAllColdOkFnSpec selfPtr cap bufPtr
        (BitVec.ofNat 64 bufCur.length) (BitVec.ofNat 64 res.2.length)
        chunkPtr (BitVec.ofNat 64 chunk.length) 0#8
        (stdoutBufMem bufPtr cap.toNat bufCur ∗ Out outCur ∗ X86.ptsTo chunkPtr dq chunk)
        (stdoutBufMem bufPtr cap.toNat res.2 ∗ Out res.1 ∗ X86.ptsTo chunkPtr dq chunk)
        (stdoutColdBufStack posixWriteStack memcpyStack memmoveStack) tls) := by
  intro res
  rw [env.hColdAddr]
  have hBufLt : bufCur.length < 2 ^ 64 := by omega
  have hBufNat : (BitVec.ofNat 64 bufCur.length).toNat = bufCur.length := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hBufLt]
  have hChunkNat : (BitVec.ofNat 64 chunk.length).toNat = chunk.length := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hChunkLt]
  let flushNeeded : Bool := decide (cap.toNat - bufCur.length < chunk.length)
  let out1 : List (BitVec 8) := if flushNeeded then outCur ++ bufCur else outCur
  let buf1 : List (BitVec 8) := if flushNeeded then [] else bufCur
  have hResEq : res = (if chunk.length < cap.toNat then (out1, buf1 ++ chunk) else (out1 ++ chunk, buf1)) := by
    dsimp only [res, bufWriterStep, out1, buf1, flushNeeded]
    by_cases h1 : chunk.length ≤ cap.toNat - bufCur.length
    · have h1' : ¬ (cap.toNat - bufCur.length < chunk.length) := by omega
      simp only [h1, h1', decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : chunk.length < cap.toNat
      · simp [h2]
      · have h0 : bufCur.length = 0 := by omega
        have hNil : bufCur = [] := List.eq_nil_of_length_eq_zero h0
        subst hNil; simp [h2]
    · have h1' : cap.toNat - bufCur.length < chunk.length := by omega
      simp only [h1, h1', decide_true, ↓reduceIte, List.nil_append]
  have hLenOutEq :
      (if (BitVec.ofNat 64 chunk.length).toNat < cap.toNat
       then BitVec.ofNat 64 buf1.length + BitVec.ofNat 64 chunk.length
       else BitVec.ofNat 64 buf1.length) = BitVec.ofNat 64 res.2.length := by
    rw [hChunkNat, hResEq]
    by_cases h2 : chunk.length < cap.toNat
    · simp only [h2, ↓reduceIte, List.length_append]
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, BitVec.toNat_ofNat]
    · simp [h2]
  have hCold := bufWriterWriteAllCold_tight_fnSpecAt (runCfg := runCfg) (tls := tls) (pl := pl) (ctx := ctx)
    selfPtr cap bufPtr (BitVec.ofNat 64 bufCur.length) (BitVec.ofNat 64 buf1.length)
    chunkPtr (BitVec.ofNat 64 chunk.length) 0#8
    (stdoutBufMem bufPtr cap.toNat bufCur ∗ Out outCur ∗ X86.ptsTo chunkPtr dq chunk)
    (stdoutBufMem bufPtr cap.toNat buf1 ∗ Out out1 ∗ X86.ptsTo chunkPtr dq chunk)
    (stdoutBufMem bufPtr cap.toNat res.2 ∗ Out res.1 ∗ X86.ptsTo chunkPtr dq chunk)
    (stdoutFlushBufStack posixWriteStack memmoveStack) memcpyStack (stdoutUnixWriteStack posixWriteStack)
    (stdoutColdBufStack posixWriteStack memcpyStack memmoveStack)
    (by rw [hBufNat]; exact hBufLe)
    (Nat.le_max_left _ _)
    (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
    (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) (Nat.le_max_right _ _))
    (Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) (Nat.le_max_right _ _))
    env.hCodeWriteAllCold env.hNoExt env.hMemcpyDef env.hMemcpyGot
    (fun hNoFl => by
      rw [hBufNat, hChunkNat] at hNoFl
      have hF : flushNeeded = false := decide_eq_false (by omega)
      have hOut : out1 = outCur := by simp only [out1, hF, Bool.false_eq_true, ↓reduceIte]
      have hBuf : buf1 = bufCur := by simp only [buf1, hF, Bool.false_eq_true, ↓reduceIte]
      rw [hOut, hBuf]
      exact ⟨rfl, X86.Entails.rfl⟩)
    (fun hFl => by
      rw [hBufNat, hChunkNat] at hFl
      have hT : flushNeeded = true := decide_eq_true hFl
      simp only [out1, buf1, hT, ↓reduceIte, List.length_nil]
      exact fnSpecAt_conseq_sysv6_spc (X86.ptsToU64 selfPtr .full cap ∗ X86.ptsTo chunkPtr dq chunk)
        (bufWriterFlushBuf_mem_spc env Out posixWriteStack memmoveStack hPosixWrite hMemmove
          selfPtr cap bufPtr outCur bufCur hBufLe hCapNe)
        rfl rfl rfl rfl (Nat.le_refl _)
        (fun _ _ _ _ _ _ => by dsimp only [flushBufOkFnSpec]; sep_perm)
        (fun _ _ _ _ _ _ _ => by dsimp only [flushBufOkFnSpec]; sep_perm))
    (fun hLtCap => by
      rw [hChunkNat] at hLtCap
      have hFit : buf1.length + chunk.length ≤ cap.toNat := by
        dsimp only [buf1, flushNeeded]
        by_cases h1 : cap.toNat - bufCur.length < chunk.length <;> simp [h1] <;> omega
      have hResCopy : res = (out1, buf1 ++ chunk) := by simp only [hResEq, hLtCap, ↓reduceIte]
      rw [hResCopy]
      intro rb retAddr stkCap hSp hDf hCap
      dsimp only [memcpyGenericFnSpec, stdoutBufMem]
      rw [Helpers.readCallConvArgs_sysv6]; dsimp only
      refine X86.Reaches.mono_pre (by sep_perm :
        _ ⊢ (∃ₛ raw : List (BitVec 8), ⌜raw.length = cap.toNat ∧ raw.take buf1.length = buf1⌝ ∗ X86.ptsTo bufPtr .full raw) ∗ _) ?_
      refine reaches_sepExists_elim_spc fun raw => ?_
      refine X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) ?_
      refine X86.reaches_pure_elim fun ⟨hRawLen, hRawTake⟩ => ?_
      let dstOld := (raw.drop buf1.length).take chunk.length
      have hDstOldLen : dstOld.length = chunk.length := by
        simp only [dstOld, List.length_take, List.length_drop]; omega
      let rawNew := buf1 ++ chunk ++ raw.drop (buf1.length + chunk.length)
      have hRawSplit : X86.ptsTo bufPtr .full raw =
          (X86.ptsTo bufPtr .full buf1 ∗
           X86.ptsTo (bufPtr + BitVec.ofNat 64 buf1.length) .full dstOld ∗
           X86.ptsTo (bufPtr + BitVec.ofNat 64 (buf1.length + chunk.length)) .full
             (raw.drop (buf1.length + chunk.length))) := by
        rw [X86.ptsTo_split (k := buf1.length) (by omega) (by omega), hRawTake,
            X86.ptsTo_split (addr := bufPtr + BitVec.ofNat 64 buf1.length) (k := chunk.length)
              (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega),
            List.drop_drop, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hRawNewSplit : X86.ptsTo bufPtr .full rawNew =
          (X86.ptsTo bufPtr .full buf1 ∗
           X86.ptsTo (bufPtr + BitVec.ofNat 64 buf1.length) .full chunk ∗
           X86.ptsTo (bufPtr + BitVec.ofNat 64 (buf1.length + chunk.length)) .full
             (raw.drop (buf1.length + chunk.length))) := by
        dsimp only [rawNew]
        rw [X86.ptsTo_append (by simp; omega), X86.ptsTo_append (by simp; omega),
            List.length_append, X86.sepConj_assoc]
      have hMc := hMemcpy (dq := dq) (bufPtr + BitVec.ofNat 64 buf1.length) chunkPtr dstOld chunk hDstOldLen hChunkLt
      have hRun := X86.Reaches.frame
        (R := Out out1 ∗ X86.ptsTo bufPtr .full buf1 ∗
          X86.ptsTo (bufPtr + BitVec.ofNat 64 (buf1.length + chunk.length)) .full
            (raw.drop (buf1.length + chunk.length)))
        (hMc rb retAddr stkCap hSp hDf hCap)
      dsimp only [memcpyGenericFnSpec] at hRun
      rw [Helpers.readCallConvArgs_sysv6] at hRun; dsimp only at hRun
      refine X86.Reaches.conseq (by rw [hRawSplit]; sep_perm) (fun pc' => ?_) hRun
      refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) ?_
      refine X86.sepConj_mono_right _ ?_
      refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
      refine X86.sepExists_mono fun rb' => ?_
      have hNewLen : rawNew.length = cap.toNat := by
        simp only [rawNew, List.length_append, List.length_drop]; omega
      have hNewTake : rawNew.take (buf1 ++ chunk).length = buf1 ++ chunk := by
        simp only [rawNew, List.take_left]
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.ptsTo bufPtr .full buf1 ∗
              X86.ptsTo (bufPtr + BitVec.ofNat 64 buf1.length) .full chunk ∗
              X86.ptsTo (bufPtr + BitVec.ofNat 64 (buf1.length + chunk.length)) .full
                (raw.drop (buf1.length + chunk.length))) ∗ _)) ?_
      rw [← hRawNewSplit]
      refine X86.Entails.trans (X86.sepConj_mono_left _
        (X86.Entails.trans (X86.pure_sepConj_intro_left (φ := rawNew.length = cap.toNat ∧ rawNew.take (buf1 ++ chunk).length = buf1 ++ chunk) ⟨hNewLen, hNewTake⟩ X86.Entails.rfl)
          (X86.sepExists_intro (fun r => ⌜r.length = cap.toNat ∧ r.take (buf1 ++ chunk).length = buf1 ++ chunk⌝ ∗ X86.ptsTo bufPtr .full r) rawNew))) ?_
      sep_perm)
    (fun hGeCap => by
      rw [hChunkNat] at hGeCap
      have hResDir : res = (out1 ++ chunk, buf1) := by
        simp only [hResEq, show ¬ chunk.length < cap.toNat by omega, ↓reduceIte]
      rw [hResDir]
      exact fnSpecAt_conseq_sysv6_spc (stdoutBufMem bufPtr cap.toNat buf1)
        (unixStdoutWriteAll_ptsTo_spc env Out posixWriteStack hPosixWrite dq chunkPtr out1 chunk hChunkLt)
        rfl rfl rfl rfl (Nat.le_refl _)
        (fun _ _ _ _ _ _ => by dsimp only [stdoutRawWriteAllOkFnSpec]; sep_perm)
        (fun _ _ _ _ _ _ _ => by dsimp only [stdoutRawWriteAllOkFnSpec]; sep_perm))
  rw [hLenOutEq] at hCold
  exact hCold

private theorem stdoutLockFmtWriteStr_full_spc {runCfg : RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (env : StdoutPrintBaseEnv runCfg pl ctx)
    (Out : List (BitVec 8) → X86.SepProp) (posixWriteStack memcpyStack memmoveStack : Nat)
    (hPosixWrite : ∀ {dq : Dfrac} (ptr : BitVec 64) (outCur chunk : List (BitVec 8)),
      0 < chunk.length → chunk.length < 2 ^ 64 →
      FnSpecAt runCfg (pl.symAddr "write") ctx
        (posixWriteStdoutFnSpec ptr (BitVec.ofNat 64 chunk.length)
          (Out outCur ∗ X86.ptsTo ptr dq chunk)
          (fun n => Out (outCur ++ chunk.take n.toNat) ∗ X86.ptsTo ptr dq chunk)
          posixWriteStack tls))
    (hMemcpy : ∀ {dq : Dfrac} (dst src : BitVec 64) (dstOld srcBs : List (BitVec 8)),
      dstOld.length = srcBs.length → srcBs.length < 2 ^ 64 →
      FnSpecAt runCfg (pl.symAddr "memcpy") ctx
        (memcpyGenericFnSpec dst src (BitVec.ofNat 64 srcBs.length)
          (X86.ptsTo dst .full dstOld ∗ X86.ptsTo src dq srcBs)
          (X86.ptsTo dst .full srcBs ∗ X86.ptsTo src dq srcBs)
          memcpyStack tls))
    (hMemmove : ∀ (dst src : BitVec 64) (P : X86.SepProp),
      FnSpecAt runCfg (pl.symAddr "memmove") ctx (memmoveZeroFnSpec dst src P memmoveStack tls))
    (adapterPtr holderPtr lockPtr cap bufPtr strPtr : BitVec 64)
    (dq : Dfrac) (outBytes bufBytes bs : List (BitVec 8))
    (hInv : LineWriterBufInv cap.toNat bufBytes)
    (hCapNe : cap.toNat < 2 ^ 64 - 1) (hBsLt : bs.length < 2 ^ 64) :
    let step := lineWriterStepCap cap.toNat outBytes bufBytes bs
    FnSpecAt runCfg
      (pl.atomAddr rNvXNvNtCsiaXzZB6mOEP_3std2io17default_write_fmtINtB2_7AdapterNtNtB4_5stdio10StdoutLockENtNtCs9L9tuJX2du2_4core3fmt5Write9write_strB6AtomId) ctx
      (stdoutLockFmtWriteStrFnSpec adapterPtr holderPtr strPtr (BitVec.ofNat 64 bs.length)
        (X86.ptsToU64 holderPtr .full lockPtr ∗
         stdoutLockBufState lockPtr cap bufPtr Out outBytes bufBytes ∗
         X86.ptsTo strPtr dq bs)
        (X86.ptsToU64 holderPtr .full lockPtr ∗
         stdoutLockBufState lockPtr cap bufPtr Out step.1 step.2 ∗
         X86.ptsTo strPtr dq bs)
        (stdoutWriteStrStack posixWriteStack memcpyStack memmoveStack) tls) := by
  intro step
  have hWriteAll := stdoutLockWriteAll_fnSpecAt (runCfg := runCfg) (tls := tls) (pl := pl) (ctx := ctx)
    holderPtr lockPtr cap bufPtr strPtr dq Out outBytes bufBytes bs
    128 memcpyStack (stdoutFlushBufStack posixWriteStack memmoveStack)
    (stdoutUnixWriteStack posixWriteStack)
    (stdoutColdBufStack posixWriteStack memcpyStack memmoveStack)
    (stdoutWriteAllStack posixWriteStack memcpyStack memmoveStack)
    hInv hBsLt (Nat.le_max_left _ _)
    (Nat.le_trans (by decide) (Nat.le_max_left _ _))
    (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
    (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) (Nat.le_max_right _ _))
    (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)) (Nat.le_max_right _ _))
    (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)) (Nat.le_max_right _ _))
    env.hCodeWriteAll env.hNoExt env.hMemrchrDef env.hMemrchrGot env.hMemcpyDef env.hMemcpyGot
    env.hPanicBorrowDef env.hPanicBorrowGot env.hColdDef env.hColdGot
    (by rw [env.hMemrchrAddr]; exact memrchr_fnSpecAt 0x0a#64 strPtr dq bs env.hCodeMemrchr env.hNoExt env.hIdxDef env.hIdxGot)
    (fun dst src dstOld srcBs hEq hLt => hMemcpy (dq := dq) dst src dstOld srcBs hEq hLt)
    (fun outCur bufCur hLe => by
      have hF := bufWriterFlushBuf_mem_spc env Out posixWriteStack memmoveStack hPosixWrite hMemmove
        (lockPtr + 0x18#64) cap bufPtr outCur bufCur hLe hCapNe
      simp only [BitVec.add_assoc, show (0x18#64 : BitVec 64) + 8#64 = 0x20#64 from rfl,
          show (0x18#64 : BitVec 64) + 0x10#64 = 0x28#64 from rfl,
          show (0x18#64 : BitVec 64) + 0x18#64 = 0x30#64 from rfl] at hF
      exact hF)
    (fun chunkPtr outCur chunk hLt => unixStdoutWriteAll_ptsTo_spc env Out posixWriteStack hPosixWrite dq chunkPtr outCur chunk hLt)
    (fun chunkPtr outCur bufCur chunk hLe hLt =>
      bufWriterWriteAllCold_mem_spc env Out posixWriteStack memcpyStack memmoveStack hPosixWrite hMemcpy hMemmove
        dq (lockPtr + 0x18#64) cap bufPtr chunkPtr outCur bufCur chunk hLe hCapNe hLt)
  exact stdoutLockFmtWriteStr_tight_fnSpecAt (runCfg := runCfg) (tls := tls) (pl := pl) (ctx := ctx)
    adapterPtr holderPtr strPtr (BitVec.ofNat 64 bs.length) _ _
    (stdoutWriteAllStack posixWriteStack memcpyStack memmoveStack)
    (stdoutWriteStrStack posixWriteStack memcpyStack memmoveStack)
    (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    env.hCodeWriteStr env.hNoExt env.hWriteAllDef env.hWriteAllGot env.hDropDef env.hDropGot
    (by rw [env.hWriteAllAddr]; exact hWriteAll)

private theorem lineWriterStepCap_nl_flushes (cap : Nat) (outBytes bufBytes : List (BitVec 8)) :
    lineWriterStepCap cap outBytes bufBytes [0x0a#8] = (outBytes ++ bufBytes ++ [0x0a#8], []) := by
  have hFind : findLastByte [0x0a#8] NEWLINE_BYTE = some 0 := rfl
  simp only [lineWriterStepCap, hFind, List.take_succ_cons, List.take_zero, List.drop_succ_cons,
    List.drop_zero, bufWriterStep, List.length_nil, List.append_nil, List.append_assoc,
    Nat.sub_zero]
  by_cases h0 : 0 < cap <;> simp [h0]

private theorem lineWriterStepCap_u64_nl_eq (cap : Nat) (outBytes bufBytes : List (BitVec 8))
    (v : BitVec 64) (hInv : LineWriterBufInv cap bufBytes) :
    let s1 := lineWriterStepCap cap outBytes bufBytes (u64DecBytes v)
    lineWriterStepCap cap s1.1 s1.2 [0x0a#8] =
      (outBytes ++ bufBytes ++ u64DecBytes v ++ [0x0a#8], []) := by
  intro s1
  rw [lineWriterStepCap_nl_flushes cap s1.1 s1.2,
      lineWriterStepCap_concat cap outBytes bufBytes (u64DecBytes v) hInv.1]

private theorem stdoutLockInitFields_to_ready_spc (base cap bufPtr : BitVec 64)
    (Out : List (BitVec 8) → X86.SepProp) (outBytes : List (BitVec 8)) :
    (stdoutLockInitFields base cap bufPtr ∗ stdoutBufMem bufPtr cap.toNat [] ∗ Out outBytes) ⊢
      stdoutLockReadyState base cap bufPtr Out outBytes [] := by
  unfold stdoutLockInitFields stdoutLockReadyState stdoutLockBufState
  simp only [List.length_nil]
  sep_perm

private theorem stdoutRefWriteFmt_lit_full_spc {runCfg : RunCfg} {pl : LinkPlacement}
    {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (env : StdoutPrintBaseEnv runCfg pl ctx)
    (Out : List (BitVec 8) → X86.SepProp) (posixWriteStack memcpyStack memmoveStack : Nat)
    (tp tid cap bufPtr strPtr : BitVec 64) (qSelf qTid qStr : Dfrac)
    (outBytes bufBytes bs : List (BitVec 8)) (PExtra : X86.SepProp)
    (hTidNe : tid ≠ 0#64) (hInv : LineWriterBufInv cap.toNat bufBytes)
    (hCapNe : cap.toNat < 2 ^ 64 - 1) (hBsLt : bs.length < 2 ^ 63)
    (hPosixWrite : ∀ {dq : Dfrac} (ptr : BitVec 64) (outCur chunk : List (BitVec 8)),
      0 < chunk.length → chunk.length < 2 ^ 64 →
      FnSpecAt runCfg (pl.symAddr "write") ctx
        (posixWriteStdoutFnSpec ptr (BitVec.ofNat 64 chunk.length)
          (Out outCur ∗ X86.ptsTo ptr dq chunk)
          (fun n => Out (outCur ++ chunk.take n.toNat) ∗ X86.ptsTo ptr dq chunk)
          posixWriteStack (some tp)))
    (hMemcpy : ∀ {dq : Dfrac} (dst src : BitVec 64) (dstOld srcBs : List (BitVec 8)),
      dstOld.length = srcBs.length → srcBs.length < 2 ^ 64 →
      FnSpecAt runCfg (pl.symAddr "memcpy") ctx
        (memcpyGenericFnSpec dst src (BitVec.ofNat 64 srcBs.length)
          (X86.ptsTo dst .full dstOld ∗ X86.ptsTo src dq srcBs)
          (X86.ptsTo dst .full srcBs ∗ X86.ptsTo src dq srcBs)
          memcpyStack (some tp)))
    (hMemmove : ∀ (dst src : BitVec 64) (P : X86.SepProp),
      FnSpecAt runCfg (pl.symAddr "memmove") ctx (memmoveZeroFnSpec dst src P memmoveStack (some tp)))
    (refPtr handlePtr : BitVec 64) :
    let step := lineWriterStepCap cap.toNat outBytes bufBytes bs
    FnSpecAt runCfg (pl.symAddr stdoutRefWriteFmtSym) ctx
      (stdoutRefWriteFmtOkFnSpec refPtr handlePtr (stdoutGlobalAddr pl)
        strPtr ((BitVec.ofNat 64 bs.length <<< 1) ||| 1#64)
        (X86.ptsToU64 tp qSelf tp ∗ X86.ptsToU64 (tp + pl.symAddr threadCurrentIdSym) qTid tid ∗
         stdoutLockReadyState (stdoutGlobalAddr pl) cap bufPtr Out outBytes bufBytes ∗
         X86.ptsTo strPtr qStr bs ∗ PExtra)
        (X86.ptsToU64 tp qSelf tp ∗ X86.ptsToU64 (tp + pl.symAddr threadCurrentIdSym) qTid tid ∗
         stdoutLockReadyState (stdoutGlobalAddr pl) cap bufPtr Out step.1 step.2 ∗
         X86.ptsTo strPtr qStr bs ∗ PExtra)
        (Nat.max 112 (Nat.max 104 (stdoutWriteStrStack posixWriteStack memcpyStack memmoveStack) + 96)) (some tp)) := by
  intro step
  rw [env.hRefWriteFmtAddr]
  have hVt : ctx ⊢ X86.ptsToU64 (pl.atomAddr stdoutLockFmtVtableAtom.id + 0x18#64) .discarded
      (pl.atomAddr rNvXNvNtCsiaXzZB6mOEP_3std2io17default_write_fmtINtB2_7AdapterNtNtB4_5stdio10StdoutLockENtNtCs9L9tuJX2du2_4core3fmt5Write9write_strB6AtomId) :=
    X86.Entails.trans env.hVtable (roData_vtable_writeStr_spc pl)
  have hWf := stdoutRefWriteFmt_fast_fnSpecAt (runCfg := runCfg) (pl := pl) (ctx := ctx)
    refPtr handlePtr (stdoutGlobalAddr pl) strPtr ((BitVec.ofNat 64 bs.length <<< 1) ||| 1#64)
    tp tid qSelf qTid
    (stdoutLockBufState (stdoutGlobalAddr pl) cap bufPtr Out outBytes bufBytes ∗ X86.ptsTo strPtr qStr bs ∗ PExtra)
    (stdoutLockBufState (stdoutGlobalAddr pl) cap bufPtr Out step.1 step.2 ∗ X86.ptsTo strPtr qStr bs ∗ PExtra)
    (Nat.max 104 (stdoutWriteStrStack posixWriteStack memcpyStack memmoveStack))
    (Nat.max 112 (Nat.max 104 (stdoutWriteStrStack posixWriteStack memcpyStack memmoveStack) + 96))
    hTidNe (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    env.hCodeRefWriteFmt env.hNoExt env.hDefId env.hFmtDef env.hFmtGot
    (fun adapterPtr holderPtr => by
      have hWs := stdoutLockFmtWriteStr_full_spc env Out posixWriteStack memcpyStack memmoveStack
        hPosixWrite hMemcpy hMemmove adapterPtr holderPtr (stdoutGlobalAddr pl) cap bufPtr strPtr
        qStr outBytes bufBytes bs hInv hCapNe (by omega)
      have hFmt := coreFmtWrite_lit_fnSpecAt (runCfg := runCfg) (tls := some tp) (pl := pl) (ctx := ctx)
        adapterPtr (pl.atomAddr stdoutLockFmtVtableAtom.id)
        (pl.atomAddr rNvXNvNtCsiaXzZB6mOEP_3std2io17default_write_fmtINtB2_7AdapterNtNtB4_5stdio10StdoutLockENtNtCs9L9tuJX2du2_4core3fmt5Write9write_strB6AtomId)
        strPtr (BitVec.ofNat 64 bs.length) .discarded
        (X86.ptsToU64 adapterPtr .full holderPtr ∗ X86.ptsToU64 (adapterPtr + 8#64) .full 0#64 ∗
         X86.ptsToU64 holderPtr .full (stdoutGlobalAddr pl) ∗
         X86.ptsToU64 tp qSelf tp ∗ X86.ptsToU64 (tp + pl.symAddr threadCurrentIdSym) qTid tid ∗
         stdoutLockBufState (stdoutGlobalAddr pl) cap bufPtr Out outBytes bufBytes ∗
         X86.ptsTo strPtr qStr bs ∗ PExtra)
        (fun rets => ⌜rets = [.int .w64 0#64]⌝ ∗
         X86.ptsToU64 adapterPtr .full holderPtr ∗ X86.ptsToU64 (adapterPtr + 8#64) .full 0#64 ∗
         X86.ptsToU64 holderPtr .full (stdoutGlobalAddr pl) ∗
         X86.ptsToU64 tp qSelf tp ∗ X86.ptsToU64 (tp + pl.symAddr threadCurrentIdSym) qTid tid ∗
         stdoutLockBufState (stdoutGlobalAddr pl) cap bufPtr Out step.1 step.2 ∗
         X86.ptsTo strPtr qStr bs ∗ PExtra)
        (stdoutWriteStrStack posixWriteStack memcpyStack memmoveStack)
        env.hFmtWriteAddr env.hCodeFmtWrite env.hNoExt
        (fnSpecAt_conseq_sysv6_spc
          (X86.ptsToU64 (adapterPtr + 8#64) .full 0#64 ∗ X86.ptsToU64 tp qSelf tp ∗
           X86.ptsToU64 (tp + pl.symAddr threadCurrentIdSym) qTid tid ∗ PExtra)
          hWs rfl rfl rfl rfl (Nat.le_refl _)
          (fun _ _ _ _ _ _ => by dsimp only [stdoutLockFmtWriteStrFnSpec, adapterStdoutLockWriteStrFnSpec]; sep_perm)
          (fun _ _ _ _ _ _ _ => by dsimp only [stdoutLockFmtWriteStrFnSpec, adapterStdoutLockWriteStrFnSpec]; sep_perm))
      intro rb retAddr stkCap hSp hDf hCap
      have hRun := hFmt rb retAddr stkCap hSp hDf hCap
      dsimp only [coreFmtWriteLitFnSpec, coreFmtWriteStdoutOkFnSpec] at hRun ⊢
      rw [Helpers.readCallConvArgs_sysv6] at hRun ⊢; dsimp only at hRun ⊢
      have hLen63 : (BitVec.ofNat 64 bs.length).toNat < 2 ^ 63 := by
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show bs.length < 2 ^ 64 by omega)]; exact hBsLt
      refine X86.Reaches.conseq ?_ (fun pc' => ?_) hRun
      · refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.Entails.of_eq (X86.pers_dup ctx))) ?_
        refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.sepConj_mono_right _ hVt)) ?_
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ ⌜rb.readReg64 .rdi = adapterPtr ∧ rb.readReg64 .rsi = pl.atomAddr stdoutLockFmtVtableAtom.id ∧
               rb.readReg64 .rdx = strPtr ∧ rb.readReg64 .rcx = (BitVec.ofNat 64 bs.length <<< 1) ||| 1#64⌝ ∗ _) ?_
        refine X86.pure_sepConj_elim_left fun ⟨h1, h2, h3, h4⟩ => ?_
        refine X86.Entails.trans (X86.pure_sepConj_intro_left
          (φ := rb.readReg64 .rdi = adapterPtr ∧ rb.readReg64 .rsi = pl.atomAddr stdoutLockFmtVtableAtom.id ∧
            rb.readReg64 .rdx = strPtr ∧ rb.readReg64 .rcx = (BitVec.ofNat 64 bs.length <<< 1) ||| 1#64 ∧
            (BitVec.ofNat 64 bs.length).toNat < 2 ^ 63)
          ⟨h1, h2, h3, h4, hLen63⟩ X86.Entails.rfl) ?_
        sep_perm
      · refine X86.sepConj_mono_right _ (X86.sepExists_mono fun rb' => ?_)
        refine X86.Entails.trans ?_ (X86.sepConj_elim_left _
          (X86.ptsToU64 (pl.atomAddr stdoutLockFmtVtableAtom.id + 0x18#64) .discarded
            (pl.atomAddr rNvXNvNtCsiaXzZB6mOEP_3std2io17default_write_fmtINtB2_7AdapterNtNtB4_5stdio10StdoutLockENtNtCs9L9tuJX2du2_4core3fmt5Write9write_strB6AtomId)))
        sep_perm)
  exact fnSpecAt_conseq_sysv6_noFrame_spc hWf rfl rfl rfl rfl (Nat.le_refl _)
    (fun _ _ _ _ _ _ => by dsimp only [stdoutRefWriteFmtOkFnSpec, stdoutLockReadyState]; sep_perm)
    (fun _ _ _ _ _ _ _ => by dsimp only [stdoutRefWriteFmtOkFnSpec, stdoutLockReadyState]; sep_perm)

private theorem stdoutRefWriteFmt_u64_full_spc {runCfg : RunCfg} {pl : LinkPlacement}
    {ctx : X86.SepProp} [X86.SepPersistent ctx] {qLut : Dfrac}
    (env : StdoutPrintBaseEnv runCfg pl ctx) (uEnv : StdoutU64FmtEnv pl ctx qLut)
    (Out : List (BitVec 8) → X86.SepProp) (posixWriteStack memcpyStack memmoveStack : Nat)
    (tp tid cap bufPtr templatePtr argsPtr valPtr v : BitVec 64)
    (qSelf qTid qTmpl qArgs qVal : Dfrac)
    (outBytes bufBytes : List (BitVec 8)) (PExtra : X86.SepProp)
    (hTidNe : tid ≠ 0#64) (hInv : LineWriterBufInv cap.toNat bufBytes)
    (hCapNe : cap.toNat < 2 ^ 64 - 1) (hArgsEven : argsPtr &&& 1#64 = 0#64)
    (hPosixWrite : ∀ {dq : Dfrac} (ptr : BitVec 64) (outCur chunk : List (BitVec 8)),
      0 < chunk.length → chunk.length < 2 ^ 64 →
      FnSpecAt runCfg (pl.symAddr "write") ctx
        (posixWriteStdoutFnSpec ptr (BitVec.ofNat 64 chunk.length)
          (Out outCur ∗ X86.ptsTo ptr dq chunk)
          (fun n => Out (outCur ++ chunk.take n.toNat) ∗ X86.ptsTo ptr dq chunk)
          posixWriteStack (some tp)))
    (hMemcpy : ∀ {dq : Dfrac} (dst src : BitVec 64) (dstOld srcBs : List (BitVec 8)),
      dstOld.length = srcBs.length → srcBs.length < 2 ^ 64 →
      FnSpecAt runCfg (pl.symAddr "memcpy") ctx
        (memcpyGenericFnSpec dst src (BitVec.ofNat 64 srcBs.length)
          (X86.ptsTo dst .full dstOld ∗ X86.ptsTo src dq srcBs)
          (X86.ptsTo dst .full srcBs ∗ X86.ptsTo src dq srcBs)
          memcpyStack (some tp)))
    (hMemmove : ∀ (dst src : BitVec 64) (P : X86.SepProp),
      FnSpecAt runCfg (pl.symAddr "memmove") ctx (memmoveZeroFnSpec dst src P memmoveStack (some tp)))
    (refPtr handlePtr : BitVec 64) :
    let dispFn := pl.atomAddr rNvXsd_NtNtNtCs9L9tuJX2du2_4core3fmt3num3impyNtB9_7Display3fmtAtomId
    let pieces : List FmtPiece := [.placeholder valPtr dispFn, .lit [0x0a#8] (by decide) (by decide)]
    FnSpecAt runCfg (pl.symAddr stdoutRefWriteFmtSym) ctx
      (stdoutRefWriteFmtOkFnSpec refPtr handlePtr (stdoutGlobalAddr pl) templatePtr argsPtr
        (X86.ptsToU64 tp qSelf tp ∗ X86.ptsToU64 (tp + pl.symAddr threadCurrentIdSym) qTid tid ∗
         stdoutLockReadyState (stdoutGlobalAddr pl) cap bufPtr Out outBytes bufBytes ∗
         X86.ptsTo templatePtr qTmpl (encodeFmtTemplate pieces) ∗
         fmtArgsAt argsPtr 0 qArgs (FmtPiece.argsOf pieces) ∗
         X86.ptsToU64 valPtr qVal v ∗ PExtra)
        (X86.ptsToU64 tp qSelf tp ∗ X86.ptsToU64 (tp + pl.symAddr threadCurrentIdSym) qTid tid ∗
         stdoutLockReadyState (stdoutGlobalAddr pl) cap bufPtr Out
           (outBytes ++ bufBytes ++ u64DecBytes v ++ [0x0a#8]) [] ∗
         X86.ptsTo templatePtr qTmpl (encodeFmtTemplate pieces) ∗
         fmtArgsAt argsPtr 0 qArgs (FmtPiece.argsOf pieces) ∗
         X86.ptsToU64 valPtr qVal v ∗ PExtra)
        (Nat.max 112 (112 + stdoutDispU64Stack posixWriteStack memcpyStack memmoveStack + 96)) (some tp)) := by
  intro dispFn pieces
  rw [env.hRefWriteFmtAddr]
  let writeStrFn := pl.atomAddr rNvXNvNtCsiaXzZB6mOEP_3std2io17default_write_fmtINtB2_7AdapterNtNtB4_5stdio10StdoutLockENtNtCs9L9tuJX2du2_4core3fmt5Write9write_strB6AtomId
  have hVt : ctx ⊢ X86.ptsToU64 (pl.atomAddr stdoutLockFmtVtableAtom.id + 0x18#64) .discarded writeStrFn :=
    X86.Entails.trans env.hVtable (roData_vtable_writeStr_spc pl)
  let s1 := lineWriterStepCap cap.toNat outBytes bufBytes (u64DecBytes v)
  have hInv1 : LineWriterBufInv cap.toNat s1.2 :=
    lineWriterStepCap_inv cap.toNat outBytes bufBytes (u64DecBytes v) hInv
  have hS2 : lineWriterStepCap cap.toNat s1.1 s1.2 [0x0a#8] =
      (outBytes ++ bufBytes ++ u64DecBytes v ++ [0x0a#8], []) :=
    lineWriterStepCap_u64_nl_eq cap.toNat outBytes bufBytes v hInv
  have hWf := stdoutRefWriteFmt_fast_fnSpecAt (runCfg := runCfg) (pl := pl) (ctx := ctx)
    refPtr handlePtr (stdoutGlobalAddr pl) templatePtr argsPtr tp tid qSelf qTid
    (stdoutLockBufState (stdoutGlobalAddr pl) cap bufPtr Out outBytes bufBytes ∗
     X86.ptsTo templatePtr qTmpl (encodeFmtTemplate pieces) ∗
     fmtArgsAt argsPtr 0 qArgs (FmtPiece.argsOf pieces) ∗
     X86.ptsToU64 valPtr qVal v ∗ PExtra)
    (stdoutLockBufState (stdoutGlobalAddr pl) cap bufPtr Out
       (outBytes ++ bufBytes ++ u64DecBytes v ++ [0x0a#8]) [] ∗
     X86.ptsTo templatePtr qTmpl (encodeFmtTemplate pieces) ∗
     fmtArgsAt argsPtr 0 qArgs (FmtPiece.argsOf pieces) ∗
     X86.ptsToU64 valPtr qVal v ∗ PExtra)
    (112 + stdoutDispU64Stack posixWriteStack memcpyStack memmoveStack)
    (Nat.max 112 (112 + stdoutDispU64Stack posixWriteStack memcpyStack memmoveStack + 96))
    hTidNe (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    env.hCodeRefWriteFmt env.hNoExt env.hDefId env.hFmtDef env.hFmtGot
    (fun adapterPtr holderPtr => by
      let frame :=
        X86.ptsToU64 adapterPtr .full holderPtr ∗
        X86.ptsToU64 (adapterPtr + 8#64) .full 0#64 ∗
        X86.ptsToU64 holderPtr .full (stdoutGlobalAddr pl) ∗
        X86.ptsToU64 tp qSelf tp ∗
        X86.ptsToU64 (tp + pl.symAddr threadCurrentIdSym) qTid tid ∗
        X86.ptsToU64 valPtr qVal v ∗ PExtra
      let Inv : List FmtPiece → X86.SepProp
        | [.placeholder vp fn, .lit bs _ _] =>
            ⌜vp = valPtr ∧ fn = dispFn ∧ bs = [0x0a#8]⌝ ∗
            frame ∗ stdoutLockBufState (stdoutGlobalAddr pl) cap bufPtr Out outBytes bufBytes
        | [.lit bs _ _] =>
            ⌜bs = [0x0a#8]⌝ ∗
            frame ∗ stdoutLockBufState (stdoutGlobalAddr pl) cap bufPtr Out s1.1 s1.2
        | [] =>
            frame ∗ stdoutLockBufState (stdoutGlobalAddr pl) cap bufPtr Out
              (outBytes ++ bufBytes ++ u64DecBytes v ++ [0x0a#8]) []
        | _ => ⌜False⌝
      have hFmt := coreFmtWrite_template_fnSpecAt (runCfg := runCfg) (tls := some tp) (pl := pl) (ctx := ctx)
        adapterPtr (pl.atomAddr stdoutLockFmtVtableAtom.id) writeStrFn templatePtr argsPtr
        .discarded qTmpl qArgs pieces Inv (stdoutDispU64Stack posixWriteStack memcpyStack memmoveStack)
        env.hFmtWriteAddr env.hCodeFmtWrite env.hNoExt
        (fun piecePtr bs rem => by
          refine ⟨fun hpos hlt => ?_, fun _ => ?_⟩
          · cases rem with
            | nil =>
              intro rb retAddr stkCap hSp hDf hCap
              dsimp only [dynWriteStrOkFnSpec, Inv]
              rw [Helpers.readCallConvArgs_sysv6]; dsimp only
              refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ ⌜bs = [0x0a#8]⌝ ∗ _) ?_
              refine X86.reaches_pure_elim fun hBsEq => ?_
              subst hBsEq
              have hWs := stdoutLockFmtWriteStr_full_spc env Out posixWriteStack memcpyStack memmoveStack
                hPosixWrite hMemcpy hMemmove adapterPtr holderPtr (stdoutGlobalAddr pl) cap bufPtr piecePtr
                qTmpl s1.1 s1.2 [0x0a#8] hInv1 hCapNe (by decide)
              rw [hS2] at hWs
              have hRun := X86.Reaches.frame
                (R := X86.ptsToU64 (adapterPtr + 8#64) .full 0#64 ∗ X86.ptsToU64 tp qSelf tp ∗
                  X86.ptsToU64 (tp + pl.symAddr threadCurrentIdSym) qTid tid ∗
                  X86.ptsToU64 valPtr qVal v ∗ PExtra)
                (hWs rb retAddr stkCap hSp hDf
                  (by dsimp only [stdoutLockFmtWriteStrFnSpec, adapterStdoutLockWriteStrFnSpec,
                        dynWriteStrOkFnSpec, stdoutDispU64Stack] at hCap ⊢; omega))
              dsimp only [stdoutLockFmtWriteStrFnSpec, adapterStdoutLockWriteStrFnSpec] at hRun
              rw [Helpers.readCallConvArgs_sysv6] at hRun
              refine X86.Reaches.conseq (by dsimp only [frame]; sep_perm) (fun pc' => ?_) hRun
              refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) ?_
              refine X86.sepConj_mono_right _ ?_
              refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
              refine X86.sepExists_mono fun rb' => ?_
              rw [Helpers.readCallConvRets_sysv6]
              refine X86.Entails.trans (by sep_perm : _ ⊢ ⌜[Val.int .w64 (rb'.readReg64 .rax)] = [Val.int .w64 0#64]⌝ ∗ _) ?_
              refine X86.pure_sepConj_elim_left fun hR => ?_
              have hRax : rb'.readReg64 .rax = 0#64 := eq_of_heq (Val.int.inj (List.cons.inj hR).1).2
              refine X86.Entails.trans (X86.pure_sepConj_intro_left (φ := (rb'.readReg64 .rax).truncate 8 = 0#8) (by rw [hRax]; rfl) X86.Entails.rfl) ?_
              dsimp only [frame]; sep_perm
            | cons _ _ =>
              intro rb retAddr stkCap _ _ _
              dsimp only [dynWriteStrOkFnSpec, Inv]
              rw [Helpers.readCallConvArgs_sysv6]; dsimp only
              refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ ⌜False⌝ ∗ _) (X86.reaches_pure_elim False.elim)
          · intro rb retAddr stkCap _ _ _
            dsimp only [dynWriteStrOkFnSpec, Inv]
            rw [Helpers.readCallConvArgs_sysv6]; dsimp only
            refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ ⌜False⌝ ∗ _) (X86.reaches_pure_elim False.elim))
        (fun vp fn fmtPtr rem => by
          cases rem with
          | cons p1 rest =>
            cases rest with
            | nil =>
              cases p1 with
              | lit bs hpos hlt =>
                intro rb retAddr stkCap hSp hDf hCap
                dsimp only [fmtArgOkFnSpec, Inv]
                rw [Helpers.readCallConvArgs_sysv6]; dsimp only
                refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ ⌜vp = valPtr ∧ fn = dispFn ∧ bs = [0x0a#8]⌝ ∗ _) ?_
                refine X86.reaches_pure_elim fun ⟨hVp, hFn, hBs⟩ => ?_
                subst vp; subst fn; subst bs
                have hDisp := displayU64_tight_fnSpecAt (runCfg := runCfg) (tls := some tp) (pl := pl) (ctx := ctx)
                  valPtr fmtPtr adapterPtr (pl.atomAddr stdoutLockFmtVtableAtom.id) writeStrFn
                  qVal .discarded qLut v
                  (X86.ptsToU64 adapterPtr .full holderPtr ∗ X86.ptsToU64 (adapterPtr + 8#64) .full 0#64 ∗
                   X86.ptsToU64 holderPtr .full (stdoutGlobalAddr pl) ∗
                   X86.ptsToU64 tp qSelf tp ∗ X86.ptsToU64 (tp + pl.symAddr threadCurrentIdSym) qTid tid ∗
                   stdoutLockBufState (stdoutGlobalAddr pl) cap bufPtr Out outBytes bufBytes ∗ PExtra)
                  (X86.ptsToU64 adapterPtr .full holderPtr ∗ X86.ptsToU64 (adapterPtr + 8#64) .full 0#64 ∗
                   X86.ptsToU64 holderPtr .full (stdoutGlobalAddr pl) ∗
                   X86.ptsToU64 tp qSelf tp ∗ X86.ptsToU64 (tp + pl.symAddr threadCurrentIdSym) qTid tid ∗
                   stdoutLockBufState (stdoutGlobalAddr pl) cap bufPtr Out s1.1 s1.2 ∗ PExtra)
                  (stdoutWriteStrStack posixWriteStack memcpyStack memmoveStack)
                  uEnv.hCodeDisp uEnv.hCodeInner uEnv.hCodePad uEnv.hCodePref uEnv.hLut
                  env.hNoExt uEnv.hPanicGot uEnv.hPadAddr uEnv.hPadDef uEnv.hPadGot
                  (fun strPtr =>
                    fnSpecAt_conseq_sysv6_spc
                      (X86.ptsToU64 (adapterPtr + 8#64) .full 0#64 ∗ X86.ptsToU64 tp qSelf tp ∗
                       X86.ptsToU64 (tp + pl.symAddr threadCurrentIdSym) qTid tid ∗ PExtra)
                      (stdoutLockFmtWriteStr_full_spc env Out posixWriteStack memcpyStack memmoveStack
                        hPosixWrite hMemcpy hMemmove adapterPtr holderPtr (stdoutGlobalAddr pl) cap bufPtr strPtr
                        .full outBytes bufBytes (u64DecBytes v) hInv hCapNe
                        (by have := u64DecBytes_len_le v; omega))
                      rfl rfl rfl rfl (Nat.le_refl _)
                      (fun _ _ _ _ _ _ => by dsimp only [dynWriteStrOkFnSpec, stdoutLockFmtWriteStrFnSpec, adapterStdoutLockWriteStrFnSpec]; sep_perm)
                      (fun _ _ _ _ _ _ r0 => by
                        dsimp only [dynWriteStrOkFnSpec, stdoutLockFmtWriteStrFnSpec, adapterStdoutLockWriteStrFnSpec]
                        refine X86.Entails.trans (by sep_perm : _ ⊢ ⌜[Val.int .w64 r0] = [Val.int .w64 0#64]⌝ ∗ _) ?_
                        refine X86.pure_sepConj_elim_left fun hEq => ?_
                        have h0 := eq_of_heq (Val.int.inj (List.cons.inj hEq).1).2
                        refine X86.Entails.trans (X86.pure_sepConj_intro_left (φ := r0.truncate 8 = 0#8) (by rw [h0]; rfl) X86.Entails.rfl) ?_
                        sep_perm))
                have hRun := hDisp rb retAddr stkCap hSp hDf hCap
                dsimp only [fmtArgOkFnSpec] at hRun
                rw [Helpers.readCallConvArgs_sysv6] at hRun
                refine X86.Reaches.conseq ?_ (fun pc' => ?_) hRun
                · refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.Entails.of_eq (X86.pers_dup ctx))) ?_
                  refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.sepConj_mono_right _ hVt)) ?_
                  dsimp only [frame]; sep_perm
                · refine X86.sepConj_mono_right _ (X86.sepExists_mono fun rb' => ?_)
                  rw [Helpers.readCallConvRets_sysv6]; dsimp only
                  refine X86.Entails.trans (X86.pure_sepConj_intro_left (φ := ([0x0a#8] : List (BitVec 8)) = [0x0a#8]) rfl X86.Entails.rfl) ?_
                  dsimp only [frame]
                  refine X86.Entails.trans ?_ (X86.sepConj_elim_left _
                    (X86.ptsToU64 (pl.atomAddr stdoutLockFmtVtableAtom.id + 0x18#64) .discarded writeStrFn))
                  sep_perm
              | lit16 _ _ | placeholder _ _ =>
                intro rb retAddr stkCap _ _ _
                dsimp only [fmtArgOkFnSpec, Inv]
                rw [Helpers.readCallConvArgs_sysv6]; dsimp only
                refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ ⌜False⌝ ∗ _) (X86.reaches_pure_elim False.elim)
            | cons _ _ =>
              intro rb retAddr stkCap _ _ _
              dsimp only [fmtArgOkFnSpec]
              rw [Helpers.readCallConvArgs_sysv6]; dsimp only
              cases p1 <;>
                exact X86.Reaches.mono_pre (by dsimp only [Inv]; sep_perm : _ ⊢ ⌜False⌝ ∗ _)
                  (X86.reaches_pure_elim False.elim)
          | nil =>
            intro rb retAddr stkCap _ _ _
            dsimp only [fmtArgOkFnSpec, Inv]
            rw [Helpers.readCallConvArgs_sysv6]; dsimp only
            refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ ⌜False⌝ ∗ _) (X86.reaches_pure_elim False.elim))
      intro rb retAddr stkCap hSp hDf hCap
      have hRun := hFmt rb retAddr stkCap hSp hDf hCap
      dsimp only [coreFmtWriteTemplateFnSpec, coreFmtWriteStdoutOkFnSpec] at hRun ⊢
      rw [Helpers.readCallConvArgs_sysv6] at hRun ⊢; dsimp only at hRun ⊢
      have hTmplLen : (encodeFmtTemplate pieces).length ≤ 2 ^ 64 := by
        simp [encodeFmtTemplate, pieces, FmtPiece.encode]
      have hArgsLen : 16 * (FmtPiece.argsOf pieces).length < 2 ^ 64 := by
        simp [FmtPiece.argsOf, pieces]
      refine X86.Reaches.conseq ?_ (fun pc' => ?_) hRun
      · refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.Entails.of_eq (X86.pers_dup ctx))) ?_
        refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.sepConj_mono_right _ hVt)) ?_
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ ⌜rb.readReg64 .rdi = adapterPtr ∧ rb.readReg64 .rsi = pl.atomAddr stdoutLockFmtVtableAtom.id ∧
               rb.readReg64 .rdx = templatePtr ∧ rb.readReg64 .rcx = argsPtr⌝ ∗ _) ?_
        refine X86.pure_sepConj_elim_left fun ⟨h1, h2, h3, h4⟩ => ?_
        refine X86.Entails.trans (X86.pure_sepConj_intro_left
          (φ := rb.readReg64 .rdi = adapterPtr ∧ rb.readReg64 .rsi = pl.atomAddr stdoutLockFmtVtableAtom.id ∧
            rb.readReg64 .rdx = templatePtr ∧ rb.readReg64 .rcx = argsPtr ∧
            argsPtr &&& 1#64 = 0#64 ∧ (encodeFmtTemplate pieces).length ≤ 2 ^ 64 ∧
            16 * (FmtPiece.argsOf pieces).length < 2 ^ 64)
          ⟨h1, h2, h3, h4, hArgsEven, hTmplLen, hArgsLen⟩ X86.Entails.rfl) ?_
        refine X86.Entails.trans (X86.pure_sepConj_intro_left (φ := valPtr = valPtr ∧ dispFn = dispFn ∧ ([0x0a#8] : List (BitVec 8)) = [0x0a#8]) ⟨rfl, rfl, rfl⟩ X86.Entails.rfl) ?_
        dsimp only [Inv, frame, pieces]; sep_perm
      · refine X86.sepConj_mono_right _ (X86.sepExists_mono fun rb' => ?_)
        dsimp only [Inv, frame]
        refine X86.Entails.trans ?_ (X86.sepConj_elim_left _
          (X86.ptsToU64 (pl.atomAddr stdoutLockFmtVtableAtom.id + 0x18#64) .discarded writeStrFn))
        sep_perm)
  exact fnSpecAt_conseq_sysv6_noFrame_spc hWf rfl rfl rfl rfl (Nat.le_refl _)
    (fun _ _ _ _ _ _ => by dsimp only [stdoutRefWriteFmtOkFnSpec, stdoutLockReadyState]; sep_perm)
    (fun _ _ _ _ _ _ _ => by dsimp only [stdoutRefWriteFmtOkFnSpec, stdoutLockReadyState]; sep_perm)

private theorem printCapture_frame_spc {runCfg : RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (args0 args1 : BitVec 64) (qCap : Dfrac) (R : X86.SepProp)
    (hCode : ctx ⊢ CodeAtomLoaded printCaptureAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none) :
    FnSpecAt runCfg (pl.atomAddr printCaptureAtom.id) ctx
      (printCaptureFalseFnSpec args0 args1 (X86.ptsTo (outputCaptureUsedAddr pl) qCap [0#8] ∗ R) 96 tls) :=
  fnSpecAt_conseq_sysv6_spc R (printToBufferCaptureUnused_fnSpecAt args0 args1 qCap hCode hNoExt)
    rfl rfl rfl rfl (Nat.le_refl _)
    (fun _ _ _ _ _ _ => by dsimp only [printCaptureFalseFnSpec]; sep_perm)
    (fun _ _ _ _ _ _ _ => by dsimp only [printCaptureFalseFnSpec]; sep_perm)

private theorem stdoutRefWriteFmt_frame_cap_spc {runCfg : RunCfg} {tls : Option (BitVec 64)}
    {addr refPtr handlePtr global args0 args1 : BitVec 64}
    {ctx : X86.SepProp} [X86.SepPersistent ctx] {P Q R : X86.SepProp} {stackNeed : Nat}
    (h : FnSpecAt runCfg addr ctx (stdoutRefWriteFmtOkFnSpec refPtr handlePtr global args0 args1 P Q stackNeed tls)) :
    FnSpecAt runCfg addr ctx (stdoutRefWriteFmtOkFnSpec refPtr handlePtr global args0 args1 (R ∗ P) (R ∗ Q) stackNeed tls) :=
  fnSpecAt_conseq_sysv6_spc R h rfl rfl rfl rfl (Nat.le_refl _)
    (fun _ _ _ _ _ _ => by dsimp only [stdoutRefWriteFmtOkFnSpec]; sep_perm)
    (fun _ _ _ _ _ _ _ => by dsimp only [stdoutRefWriteFmtOkFnSpec]; sep_perm)

private theorem onceLockInit_frame_spc {runCfg : RunCfg} {tls : Option (BitVec 64)}
    {addr : BitVec 64} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {P Q R : X86.SepProp} {stackNeed : Nat}
    (h : FnSpecAt runCfg addr ctx (onceLockInitZeroArgFnSpec P Q stackNeed tls)) :
    FnSpecAt runCfg addr ctx (onceLockInitZeroArgFnSpec (P ∗ R) (Q ∗ R) stackNeed tls) :=
  fnSpecAt_conseq_sysv6_spc R h rfl rfl rfl rfl (Nat.le_refl _)
    (fun _ _ _ _ _ _ => X86.Entails.rfl) (fun _ _ _ _ _ _ _ => X86.Entails.rfl)

public section

/-- Turnkey warm-path proof of `std::io::stdio::_print` for a single literal string `bs`
    (`args0 = strPtr`, `args1 = (bs.length <<< 1) ||| 1`) when `STDOUT` is already initialized. -/
theorem stdioPrint_lit_warm_fnSpecAt {runCfg : RunCfg}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (env : StdoutPrintBaseEnv runCfg pl ctx)
    (Out : List (BitVec 8) → X86.SepProp) (posixWriteStack memcpyStack memmoveStack : Nat)
    (tp tid cap bufPtr strPtr : BitVec 64) (qInit qCap qSelf qTid qStr : Dfrac)
    (outBytes bufBytes bs : List (BitVec 8)) (PExtra : X86.SepProp)
    (hTidNe : tid ≠ 0#64) (hInv : LineWriterBufInv cap.toNat bufBytes)
    (hCapNe : cap.toNat < 2 ^ 64 - 1) (hBsLt : bs.length < 2 ^ 63)
    (hPosixWrite : ∀ {dq : Dfrac} (ptr : BitVec 64) (outCur chunk : List (BitVec 8)),
      0 < chunk.length → chunk.length < 2 ^ 64 →
      FnSpecAt runCfg (pl.symAddr "write") ctx
        (posixWriteStdoutFnSpec ptr (BitVec.ofNat 64 chunk.length)
          (Out outCur ∗ X86.ptsTo ptr dq chunk)
          (fun n => Out (outCur ++ chunk.take n.toNat) ∗ X86.ptsTo ptr dq chunk)
          posixWriteStack (some tp)))
    (hMemcpy : ∀ {dq : Dfrac} (dst src : BitVec 64) (dstOld srcBs : List (BitVec 8)),
      dstOld.length = srcBs.length → srcBs.length < 2 ^ 64 →
      FnSpecAt runCfg (pl.symAddr "memcpy") ctx
        (memcpyGenericFnSpec dst src (BitVec.ofNat 64 srcBs.length)
          (X86.ptsTo dst .full dstOld ∗ X86.ptsTo src dq srcBs)
          (X86.ptsTo dst .full srcBs ∗ X86.ptsTo src dq srcBs)
          memcpyStack (some tp)))
    (hMemmove : ∀ (dst src : BitVec 64) (P : X86.SepProp),
      FnSpecAt runCfg (pl.symAddr "memmove") ctx (memmoveZeroFnSpec dst src P memmoveStack (some tp))) :
    let step := lineWriterStepCap cap.toNat outBytes bufBytes bs
    FnSpecAt runCfg (pl.atomAddr stdioPrintAtom.id) ctx
      (stdioPrintTightFnSpec pl strPtr ((BitVec.ofNat 64 bs.length <<< 1) ||| 1#64) qInit 0#32
        (X86.ptsTo (outputCaptureUsedAddr pl) qCap [0#8] ∗
         X86.ptsToU64 tp qSelf tp ∗ X86.ptsToU64 (tp + pl.symAddr threadCurrentIdSym) qTid tid ∗
         stdoutLockReadyState (stdoutGlobalAddr pl) cap bufPtr Out outBytes bufBytes ∗
         X86.ptsTo strPtr qStr bs ∗ PExtra)
        (X86.ptsTo (outputCaptureUsedAddr pl) qCap [0#8] ∗
         X86.ptsToU64 tp qSelf tp ∗ X86.ptsToU64 (tp + pl.symAddr threadCurrentIdSym) qTid tid ∗
         stdoutLockReadyState (stdoutGlobalAddr pl) cap bufPtr Out step.1 step.2 ∗
         X86.ptsTo strPtr qStr bs ∗ PExtra)
        (stdioPrintLitWarmStack posixWriteStack memcpyStack memmoveStack) (some tp)) := by
  intro step
  exact stdioPrint_tight_fnSpecAt (runCfg := runCfg) (tls := some tp) (pl := pl) (ctx := ctx)
    strPtr ((BitVec.ofNat 64 bs.length <<< 1) ||| 1#64) qInit 0#32 _ _ _
    96 0 (Nat.max 112 (Nat.max 104 (stdoutWriteStrStack posixWriteStack memcpyStack memmoveStack) + 96))
    (stdioPrintLitWarmStack posixWriteStack memcpyStack memmoveStack)
    (by dsimp only [stdioPrintLitWarmStack]; have := Nat.le_max_left 112 (Nat.max 104 (stdoutWriteStrStack posixWriteStack memcpyStack memmoveStack) + 96); omega)
    (by dsimp only [stdioPrintLitWarmStack]; have := Nat.le_max_left 112 (Nat.max 104 (stdoutWriteStrStack posixWriteStack memcpyStack memmoveStack) + 96); omega)
    (fun h => absurd rfl h) (Nat.le_refl _)
    env.hCodePrint env.hNoExt env.hWriteFmtDef env.hWriteFmtGot
    (printCapture_frame_spc _ _ qCap _ env.hCodeCap env.hNoExt)
    (fun _ => X86.Entails.rfl)
    (fun h => absurd rfl h)
    (fun refPtr handlePtr => stdoutRefWriteFmt_frame_cap_spc
      (stdoutRefWriteFmt_lit_full_spc env Out posixWriteStack memcpyStack memmoveStack
        tp tid cap bufPtr strPtr qSelf qTid qStr outBytes bufBytes bs PExtra
        hTidNe hInv hCapNe hBsLt hPosixWrite hMemcpy hMemmove refPtr handlePtr))

private theorem stdoutRefWriteFmt_exists_spc {runCfg : RunCfg} {tls : Option (BitVec 64)}
    {ctx : X86.SepProp} {entry stdoutRefPtr stdoutHandlePtr stdoutGlobal args0 args1 : BitVec 64}
    {PPre : X86.SepProp} {P Q : BitVec 64 → X86.SepProp} {stackNeed : Nat}
    (hAll : ∀ bufPtr : BitVec 64,
      FnSpecAt runCfg entry ctx
        (stdoutRefWriteFmtOkFnSpec stdoutRefPtr stdoutHandlePtr stdoutGlobal args0 args1
          (PPre ∗ P bufPtr) (PPre ∗ Q bufPtr) stackNeed tls)) :
    FnSpecAt runCfg entry ctx
      (stdoutRefWriteFmtOkFnSpec stdoutRefPtr stdoutHandlePtr stdoutGlobal args0 args1
        (PPre ∗ (∃ₛ bufPtr : BitVec 64, P bufPtr))
        (PPre ∗ (∃ₛ bufPtr : BitVec 64, Q bufPtr)) stackNeed tls) := by
  intro rb retAddr cap hSp hDf hCap
  dsimp only [stdoutRefWriteFmtOkFnSpec] at hCap ⊢
  rw [Helpers.readCallConvArgs_sysv6]
  dsimp only
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ ((∃ₛ bufPtr : BitVec 64, P bufPtr) ∗ _)) ?_
  refine X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
  refine X86.Reaches.exists_left fun bufPtr => ?_
  have h1 := hAll bufPtr rb retAddr cap hSp hDf hCap
  dsimp only [stdoutRefWriteFmtOkFnSpec] at h1
  rw [Helpers.readCallConvArgs_sysv6] at h1
  dsimp only at h1
  refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_) h1
  refine X86.sepConj_mono_right _ (X86.sepExists_mono fun rb' => ?_)
  refine X86.Entails.trans (by sep_perm : _ ⊢ (Q bufPtr ∗ _)) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.sepExists_intro Q bufPtr)) (by sep_perm)

/-- Turnkey cold-path proof of `std::io::stdio::_print` for a single literal string `bs`:
    runs `OnceLock::initialize` (`STDOUT + 0x38`: `3 → 0`, existentially allocating the 1024-byte
    `LineWriter` buffer at `bufPtr`) and writes `bs` in one call. -/
theorem stdioPrint_lit_cold_fnSpecAt {runCfg : RunCfg}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (env : StdoutPrintBaseEnv runCfg pl ctx) (cEnv : StdoutColdInitEnv pl ctx)
    (Out : List (BitVec 8) → X86.SepProp)
    (posixWriteStack memcpyStack memmoveStack shimStack allocStack : Nat)
    (tp tid strPtr : BitVec 64) (qCap qSelf qTid qStr : Dfrac)
    (outBytes bs : List (BitVec 8)) (PAlloc : X86.SepProp) (QAlloc : BitVec 64 → X86.SepProp)
    (PExtra : X86.SepProp)
    (hTidNe : tid ≠ 0#64) (hBsLt : bs.length < 2 ^ 63)
    (hShim : FnSpecAt runCfg (pl.symAddr rustNoAllocShimSym) ctx
      (rustNoAllocShimTlsFnSpec shimStack (some tp)))
    (hAlloc : FnSpecAt runCfg (pl.symAddr rustAllocSym) ctx
      (rustAllocBytesOkFnSpec 1024 PAlloc
        (fun bufPtr => stdoutBufMem bufPtr 1024 [] ∗ QAlloc bufPtr) allocStack (some tp)))
    (hPosixWrite : ∀ {dq : Dfrac} (ptr : BitVec 64) (outCur chunk : List (BitVec 8)),
      0 < chunk.length → chunk.length < 2 ^ 64 →
      FnSpecAt runCfg (pl.symAddr "write") ctx
        (posixWriteStdoutFnSpec ptr (BitVec.ofNat 64 chunk.length)
          (Out outCur ∗ X86.ptsTo ptr dq chunk)
          (fun n => Out (outCur ++ chunk.take n.toNat) ∗ X86.ptsTo ptr dq chunk)
          posixWriteStack (some tp)))
    (hMemcpy : ∀ {dq : Dfrac} (dst src : BitVec 64) (dstOld srcBs : List (BitVec 8)),
      dstOld.length = srcBs.length → srcBs.length < 2 ^ 64 →
      FnSpecAt runCfg (pl.symAddr "memcpy") ctx
        (memcpyGenericFnSpec dst src (BitVec.ofNat 64 srcBs.length)
          (X86.ptsTo dst .full dstOld ∗ X86.ptsTo src dq srcBs)
          (X86.ptsTo dst .full srcBs ∗ X86.ptsTo src dq srcBs)
          memcpyStack (some tp)))
    (hMemmove : ∀ (dst src : BitVec 64) (P : X86.SepProp),
      FnSpecAt runCfg (pl.symAddr "memmove") ctx (memmoveZeroFnSpec dst src P memmoveStack (some tp))) :
    let step := lineWriterStepCap 1024 outBytes [] bs
    FnSpecAt runCfg (pl.atomAddr stdioPrintAtom.id) ctx
      (stdioPrintTightFnSpec pl strPtr ((BitVec.ofNat 64 bs.length <<< 1) ||| 1#64) .full 3#32
        (X86.ptsTo (outputCaptureUsedAddr pl) qCap [0#8] ∗
         X86.ptsToU64 tp qSelf tp ∗ X86.ptsToU64 (tp + pl.symAddr threadCurrentIdSym) qTid tid ∗
         stdoutLockUninitFields (stdoutGlobalAddr pl) ∗ Out outBytes ∗ PAlloc ∗
         X86.ptsTo strPtr qStr bs ∗ PExtra)
        (X86.ptsTo (outputCaptureUsedAddr pl) qCap [0#8] ∗
         X86.ptsToU64 tp qSelf tp ∗ X86.ptsToU64 (tp + pl.symAddr threadCurrentIdSym) qTid tid ∗
         (∃ₛ bufPtr : BitVec 64,
           stdoutLockReadyState (stdoutGlobalAddr pl) 0x400#64 bufPtr Out step.1 step.2 ∗
           QAlloc bufPtr) ∗
         X86.ptsTo strPtr qStr bs ∗ PExtra)
        (stdioPrintLitColdStack posixWriteStack memcpyStack memmoveStack shimStack allocStack) (some tp)) := by
  intro step
  have hInit := onceLockInitStdout_end_to_end_fnSpecAt (runCfg := runCfg) (tls := some tp) (pl := pl) (ctx := ctx)
    PAlloc (fun bufPtr => stdoutBufMem bufPtr 1024 [] ∗ QAlloc bufPtr) shimStack allocStack
    cEnv.hStdoutNe cEnv.hOnceCallAddr cEnv.hCodeInit cEnv.hCodeOnceCall cEnv.hCodeClosure cEnv.hVtable
    env.hNoExt cEnv.hOnceCallDef cEnv.hOnceCallGot cEnv.hSysDef cEnv.hErrLocDef cEnv.hSysGot cEnv.hErrLocGot
    cEnv.hShimDef cEnv.hShimGot cEnv.hAllocDef cEnv.hAllocGot cEnv.hUnwrapDef cEnv.hUnwrapGot
    cEnv.hErrDef cEnv.hErrGot hShim hAlloc
  exact stdioPrint_tight_fnSpecAt (runCfg := runCfg) (tls := some tp) (pl := pl) (ctx := ctx)
    strPtr ((BitVec.ofNat 64 bs.length <<< 1) ||| 1#64) .full 3#32 _
    ((X86.ptsTo (outputCaptureUsedAddr pl) qCap [0#8] ∗
      X86.ptsToU64 tp qSelf tp ∗ X86.ptsToU64 (tp + pl.symAddr threadCurrentIdSym) qTid tid ∗
      X86.ptsTo strPtr qStr bs ∗ PExtra) ∗
     (∃ₛ bufPtr : BitVec 64,
       stdoutLockReadyState (stdoutGlobalAddr pl) 0x400#64 bufPtr Out outBytes [] ∗
       QAlloc bufPtr)) _
    96 (stdoutOnceInitStack shimStack allocStack)
    (Nat.max 112 (Nat.max 104 (stdoutWriteStrStack posixWriteStack memcpyStack memmoveStack) + 96))
    (stdioPrintLitColdStack posixWriteStack memcpyStack memmoveStack shimStack allocStack)
    (by dsimp only [stdioPrintLitColdStack, stdoutOnceInitStack]; omega)
    (by dsimp only [stdioPrintLitColdStack, stdoutOnceInitStack]; omega)
    (fun _ => Nat.le_max_left _ _)
    (Nat.le_max_right _ _)
    env.hCodePrint env.hNoExt env.hWriteFmtDef env.hWriteFmtGot
    (printCapture_frame_spc _ _ qCap _ env.hCodeCap env.hNoExt)
    (fun h => absurd h (by decide))
    (fun _ => by
      have hF := onceLockInit_frame_spc
        (R := X86.ptsTo (outputCaptureUsedAddr pl) qCap [0#8] ∗ X86.ptsToU64 tp qSelf tp ∗
          X86.ptsToU64 (tp + pl.symAddr threadCurrentIdSym) qTid tid ∗ Out outBytes ∗
          X86.ptsTo strPtr qStr bs ∗ PExtra) hInit
      exact fnSpecAt_conseq_sysv6_noFrame_spc hF rfl rfl rfl rfl (Nat.le_refl _)
        (fun _ _ _ _ _ _ => by dsimp only [onceLockInitZeroArgFnSpec]; sep_perm)
        (fun _ _ _ _ _ _ _ => by
          dsimp only [onceLockInitZeroArgFnSpec]
          refine X86.Entails.trans (by sep_perm :
            _ ⊢ ((∃ₛ bufPtr : BitVec 64,
              stdoutLockInitFields (stdoutGlobalAddr pl) 0x400#64 bufPtr ∗
              (stdoutBufMem bufPtr 1024 [] ∗ QAlloc bufPtr)) ∗ _)) ?_
          rw [X86.sepExists_sepConj_left]
          refine X86.sepExists_elim fun bufPtr => ?_
          refine X86.Entails.trans (by sep_perm :
            _ ⊢ (stdoutLockInitFields (stdoutGlobalAddr pl) 0x400#64 bufPtr ∗
              stdoutBufMem bufPtr 1024 [] ∗ Out outBytes) ∗ _) ?_
          refine X86.Entails.trans (X86.sepConj_mono_left _ (stdoutLockInitFields_to_ready_spc _ 0x400#64 bufPtr Out outBytes)) ?_
          refine X86.Entails.trans (by sep_perm :
            _ ⊢ ((stdoutLockReadyState (stdoutGlobalAddr pl) 0x400#64 bufPtr Out outBytes [] ∗ QAlloc bufPtr) ∗ _)) ?_
          refine X86.Entails.trans (X86.sepConj_mono_left _
            (X86.sepExists_intro (fun bp => stdoutLockReadyState (stdoutGlobalAddr pl) 0x400#64 bp Out outBytes [] ∗ QAlloc bp) bufPtr)) ?_
          sep_perm))
    (fun refPtr handlePtr => by
      have hW := stdoutRefWriteFmt_exists_spc (runCfg := runCfg) (tls := some tp) (ctx := ctx)
        (entry := pl.symAddr stdoutRefWriteFmtSym)
        (stdoutRefPtr := refPtr) (stdoutHandlePtr := handlePtr) (stdoutGlobal := stdoutGlobalAddr pl)
        (args0 := strPtr) (args1 := ((BitVec.ofNat 64 bs.length <<< 1) ||| 1#64))
        (PPre := X86.ptsTo (outputCaptureUsedAddr pl) qCap [0#8] ∗
          X86.ptsToU64 tp qSelf tp ∗ X86.ptsToU64 (tp + pl.symAddr threadCurrentIdSym) qTid tid ∗
          X86.ptsTo strPtr qStr bs ∗ PExtra)
        (P := fun bufPtr => stdoutLockReadyState (stdoutGlobalAddr pl) 0x400#64 bufPtr Out outBytes [] ∗ QAlloc bufPtr)
        (Q := fun bufPtr => stdoutLockReadyState (stdoutGlobalAddr pl) 0x400#64 bufPtr Out step.1 step.2 ∗ QAlloc bufPtr)
        (fun bufPtr => by
          have h1 := stdoutRefWriteFmt_frame_cap_spc (R := X86.ptsTo (outputCaptureUsedAddr pl) qCap [0#8])
            (stdoutRefWriteFmt_lit_full_spc env Out posixWriteStack memcpyStack memmoveStack
              tp tid 0x400#64 bufPtr strPtr qSelf qTid qStr outBytes [] bs (QAlloc bufPtr ∗ PExtra)
              hTidNe (LineWriterBufInv_init 1024) (by decide) hBsLt hPosixWrite hMemcpy hMemmove refPtr handlePtr)
          exact fnSpecAt_conseq_sysv6_noFrame_spc h1 rfl rfl rfl rfl (Nat.le_refl _)
            (fun _ _ _ _ _ _ => by dsimp only [stdoutRefWriteFmtOkFnSpec]; sep_perm)
            (fun _ _ _ _ _ _ _ => by dsimp only [stdoutRefWriteFmtOkFnSpec]; sep_perm))
      exact fnSpecAt_conseq_sysv6_noFrame_spc hW rfl rfl rfl rfl (Nat.le_refl _)
        (fun _ _ _ _ _ _ => by dsimp only [stdoutRefWriteFmtOkFnSpec]; sep_perm)
        (fun _ _ _ _ _ _ _ => by dsimp only [stdoutRefWriteFmtOkFnSpec]; sep_perm))

/-- End-to-end literal-string `std::io::stdio::_print` starting directly from the initial
    static `.data` image `RWDataAtomInit STDOUTAtom pl`. -/
theorem stdioPrint_lit_end_to_end_fnSpecAt {runCfg : RunCfg}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (env : StdoutPrintBaseEnv runCfg pl ctx) (cEnv : StdoutColdInitEnv pl ctx)
    (Out : List (BitVec 8) → X86.SepProp)
    (posixWriteStack memcpyStack memmoveStack shimStack allocStack : Nat)
    (tp tid strPtr : BitVec 64) (qCap qSelf qTid qStr : Dfrac)
    (outBytes bs : List (BitVec 8)) (PAlloc : X86.SepProp) (QAlloc : BitVec 64 → X86.SepProp)
    (PExtra : X86.SepProp)
    (hTidNe : tid ≠ 0#64) (hBsLt : bs.length < 2 ^ 63)
    (hShim : FnSpecAt runCfg (pl.symAddr rustNoAllocShimSym) ctx
      (rustNoAllocShimTlsFnSpec shimStack (some tp)))
    (hAlloc : FnSpecAt runCfg (pl.symAddr rustAllocSym) ctx
      (rustAllocBytesOkFnSpec 1024 PAlloc
        (fun bufPtr => stdoutBufMem bufPtr 1024 [] ∗ QAlloc bufPtr) allocStack (some tp)))
    (hPosixWrite : ∀ {dq : Dfrac} (ptr : BitVec 64) (outCur chunk : List (BitVec 8)),
      0 < chunk.length → chunk.length < 2 ^ 64 →
      FnSpecAt runCfg (pl.symAddr "write") ctx
        (posixWriteStdoutFnSpec ptr (BitVec.ofNat 64 chunk.length)
          (Out outCur ∗ X86.ptsTo ptr dq chunk)
          (fun n => Out (outCur ++ chunk.take n.toNat) ∗ X86.ptsTo ptr dq chunk)
          posixWriteStack (some tp)))
    (hMemcpy : ∀ {dq : Dfrac} (dst src : BitVec 64) (dstOld srcBs : List (BitVec 8)),
      dstOld.length = srcBs.length → srcBs.length < 2 ^ 64 →
      FnSpecAt runCfg (pl.symAddr "memcpy") ctx
        (memcpyGenericFnSpec dst src (BitVec.ofNat 64 srcBs.length)
          (X86.ptsTo dst .full dstOld ∗ X86.ptsTo src dq srcBs)
          (X86.ptsTo dst .full srcBs ∗ X86.ptsTo src dq srcBs)
          memcpyStack (some tp)))
    (hMemmove : ∀ (dst src : BitVec 64) (P : X86.SepProp),
      FnSpecAt runCfg (pl.symAddr "memmove") ctx (memmoveZeroFnSpec dst src P memmoveStack (some tp))) :
    let step := lineWriterStepCap 1024 outBytes [] bs
    FnSpecAt runCfg (pl.atomAddr stdioPrintAtom.id) ctx
      { cc := sysv6Cc
        stackNeed := stdioPrintLitColdStack posixWriteStack memcpyStack memmoveStack shimStack allocStack
        tls := some tp
        spec :=
          { cc := ccSysv6
            pre := fun args =>
              match args with
              | [.int .w64 a0, .int .w64 a1, .int .w64 _, .int .w64 _, .int .w64 _, .int .w64 _] =>
                ⌜a0 = strPtr ∧ a1 = ((BitVec.ofNat 64 bs.length <<< 1) ||| 1#64)⌝ ∗
                RWDataAtomInit rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6STDOUTAtom pl ∗
                X86.ptsTo (outputCaptureUsedAddr pl) qCap [0#8] ∗
                X86.ptsToU64 tp qSelf tp ∗ X86.ptsToU64 (tp + pl.symAddr threadCurrentIdSym) qTid tid ∗
                Out outBytes ∗ PAlloc ∗ X86.ptsTo strPtr qStr bs ∗ PExtra
              | _ => ⌜False⌝
            post := fun _ _ =>
              X86.ptsToU32 (stdoutGlobalAddr pl + 0x38#64) .full 0#32 ∗
              X86.ptsTo (outputCaptureUsedAddr pl) qCap [0#8] ∗
              X86.ptsToU64 tp qSelf tp ∗ X86.ptsToU64 (tp + pl.symAddr threadCurrentIdSym) qTid tid ∗
              (∃ₛ bufPtr : BitVec 64,
                stdoutLockReadyState (stdoutGlobalAddr pl) 0x400#64 bufPtr Out step.1 step.2 ∗
                QAlloc bufPtr) ∗
              X86.ptsTo strPtr qStr bs ∗ PExtra ∗
              X86.ptsTo (stdoutGlobalAddr pl + 0x31#64) .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] ∗
              X86.ptsTo (stdoutGlobalAddr pl + 0x3c#64) .full [0#8, 0#8, 0#8, 0#8] } } := by
  intro step rb retAddr stkCap hSp hDf hCap
  have hCold := stdioPrint_lit_cold_fnSpecAt env cEnv Out
    posixWriteStack memcpyStack memmoveStack shimStack allocStack
    tp tid strPtr qCap qSelf qTid qStr outBytes bs PAlloc QAlloc
    (PExtra ∗ X86.ptsTo (stdoutGlobalAddr pl + 0x31#64) .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] ∗
      X86.ptsTo (stdoutGlobalAddr pl + 0x3c#64) .full [0#8, 0#8, 0#8, 0#8])
    hTidNe hBsLt hShim hAlloc hPosixWrite hMemcpy hMemmove rb retAddr stkCap hSp hDf hCap
  dsimp only [stdioPrintTightFnSpec] at hCold ⊢
  rw [Helpers.readCallConvArgs_sysv6] at hCold ⊢; dsimp only at hCold ⊢
  refine X86.Reaches.bupd_left
    (X86.Entails.trans (by sep_perm :
      _ ⊢ RWDataAtomInit rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6STDOUTAtom pl ∗ _)
      (X86.Entails.trans (X86.sepConj_mono_left _ (rwDataInit_stdout_split pl)) (X86.bupd_frame_r _ _))) ?_
  refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_) hCold
  refine X86.sepConj_mono_right _ (X86.sepExists_mono fun rb' => by sep_perm)

/-- Turnkey warm-path proof of `std::io::stdio::_print` for `println!("{v}")` (`u64` + newline
    template `[.placeholder valPtr dispFn, .lit [0x0a#8]]`) when `STDOUT` is already initialized,
    flushing the line buffer completely to `outBytes ++ bufBytes ++ u64DecBytes v ++ [0x0a#8]`. -/
theorem stdioPrint_u64_warm_fnSpecAt {runCfg : RunCfg}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx] {qLut : Dfrac}
    (env : StdoutPrintBaseEnv runCfg pl ctx) (uEnv : StdoutU64FmtEnv pl ctx qLut)
    (Out : List (BitVec 8) → X86.SepProp) (posixWriteStack memcpyStack memmoveStack : Nat)
    (tp tid cap bufPtr templatePtr argsPtr valPtr v : BitVec 64)
    (qInit qCap qSelf qTid qTmpl qArgs qVal : Dfrac)
    (outBytes bufBytes : List (BitVec 8)) (PExtra : X86.SepProp)
    (hTidNe : tid ≠ 0#64) (hInv : LineWriterBufInv cap.toNat bufBytes)
    (hCapNe : cap.toNat < 2 ^ 64 - 1) (hArgsEven : argsPtr &&& 1#64 = 0#64)
    (hPosixWrite : ∀ {dq : Dfrac} (ptr : BitVec 64) (outCur chunk : List (BitVec 8)),
      0 < chunk.length → chunk.length < 2 ^ 64 →
      FnSpecAt runCfg (pl.symAddr "write") ctx
        (posixWriteStdoutFnSpec ptr (BitVec.ofNat 64 chunk.length)
          (Out outCur ∗ X86.ptsTo ptr dq chunk)
          (fun n => Out (outCur ++ chunk.take n.toNat) ∗ X86.ptsTo ptr dq chunk)
          posixWriteStack (some tp)))
    (hMemcpy : ∀ {dq : Dfrac} (dst src : BitVec 64) (dstOld srcBs : List (BitVec 8)),
      dstOld.length = srcBs.length → srcBs.length < 2 ^ 64 →
      FnSpecAt runCfg (pl.symAddr "memcpy") ctx
        (memcpyGenericFnSpec dst src (BitVec.ofNat 64 srcBs.length)
          (X86.ptsTo dst .full dstOld ∗ X86.ptsTo src dq srcBs)
          (X86.ptsTo dst .full srcBs ∗ X86.ptsTo src dq srcBs)
          memcpyStack (some tp)))
    (hMemmove : ∀ (dst src : BitVec 64) (P : X86.SepProp),
      FnSpecAt runCfg (pl.symAddr "memmove") ctx (memmoveZeroFnSpec dst src P memmoveStack (some tp))) :
    let dispFn := pl.atomAddr rNvXsd_NtNtNtCs9L9tuJX2du2_4core3fmt3num3impyNtB9_7Display3fmtAtomId
    let pieces : List FmtPiece := [.placeholder valPtr dispFn, .lit [0x0a#8] (by decide) (by decide)]
    FnSpecAt runCfg (pl.atomAddr stdioPrintAtom.id) ctx
      (stdioPrintTightFnSpec pl templatePtr argsPtr qInit 0#32
        (X86.ptsTo (outputCaptureUsedAddr pl) qCap [0#8] ∗
         X86.ptsToU64 tp qSelf tp ∗ X86.ptsToU64 (tp + pl.symAddr threadCurrentIdSym) qTid tid ∗
         stdoutLockReadyState (stdoutGlobalAddr pl) cap bufPtr Out outBytes bufBytes ∗
         X86.ptsTo templatePtr qTmpl (encodeFmtTemplate pieces) ∗
         fmtArgsAt argsPtr 0 qArgs (FmtPiece.argsOf pieces) ∗
         X86.ptsToU64 valPtr qVal v ∗ PExtra)
        (X86.ptsTo (outputCaptureUsedAddr pl) qCap [0#8] ∗
         X86.ptsToU64 tp qSelf tp ∗ X86.ptsToU64 (tp + pl.symAddr threadCurrentIdSym) qTid tid ∗
         stdoutLockReadyState (stdoutGlobalAddr pl) cap bufPtr Out
           (outBytes ++ bufBytes ++ u64DecBytes v ++ [0x0a#8]) [] ∗
         X86.ptsTo templatePtr qTmpl (encodeFmtTemplate pieces) ∗
         fmtArgsAt argsPtr 0 qArgs (FmtPiece.argsOf pieces) ∗
         X86.ptsToU64 valPtr qVal v ∗ PExtra)
        (stdioPrintU64WarmStack posixWriteStack memcpyStack memmoveStack) (some tp)) := by
  intro dispFn pieces
  exact stdioPrint_tight_fnSpecAt (runCfg := runCfg) (tls := some tp) (pl := pl) (ctx := ctx)
    templatePtr argsPtr qInit 0#32 _ _ _
    96 0 (Nat.max 112 (112 + stdoutDispU64Stack posixWriteStack memcpyStack memmoveStack + 96))
    (stdioPrintU64WarmStack posixWriteStack memcpyStack memmoveStack)
    (by dsimp only [stdioPrintU64WarmStack]; omega)
    (by dsimp only [stdioPrintU64WarmStack]; omega)
    (fun h => absurd rfl h) (Nat.le_refl _)
    env.hCodePrint env.hNoExt env.hWriteFmtDef env.hWriteFmtGot
    (printCapture_frame_spc _ _ qCap _ env.hCodeCap env.hNoExt)
    (fun _ => X86.Entails.rfl)
    (fun h => absurd rfl h)
    (fun refPtr handlePtr => stdoutRefWriteFmt_frame_cap_spc
      (stdoutRefWriteFmt_u64_full_spc env uEnv Out posixWriteStack memcpyStack memmoveStack
        tp tid cap bufPtr templatePtr argsPtr valPtr v qSelf qTid qTmpl qArgs qVal
        outBytes bufBytes PExtra hTidNe hInv hCapNe hArgsEven hPosixWrite hMemcpy hMemmove refPtr handlePtr))

/-- Turnkey cold-path proof of `std::io::stdio::_print` for `println!("{v}")` (`u64` + newline):
    runs `OnceLock::initialize` (`STDOUT + 0x38`: `3 → 0`, existentially allocating `bufPtr`) and
    flushes `u64DecBytes v ++ [0x0a#8]`. -/
theorem stdioPrint_u64_cold_fnSpecAt {runCfg : RunCfg}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx] {qLut : Dfrac}
    (env : StdoutPrintBaseEnv runCfg pl ctx) (cEnv : StdoutColdInitEnv pl ctx)
    (uEnv : StdoutU64FmtEnv pl ctx qLut)
    (Out : List (BitVec 8) → X86.SepProp)
    (posixWriteStack memcpyStack memmoveStack shimStack allocStack : Nat)
    (tp tid templatePtr argsPtr valPtr v : BitVec 64)
    (qCap qSelf qTid qTmpl qArgs qVal : Dfrac)
    (outBytes : List (BitVec 8)) (PAlloc : X86.SepProp) (QAlloc : BitVec 64 → X86.SepProp)
    (PExtra : X86.SepProp)
    (hTidNe : tid ≠ 0#64) (hArgsEven : argsPtr &&& 1#64 = 0#64)
    (hShim : FnSpecAt runCfg (pl.symAddr rustNoAllocShimSym) ctx
      (rustNoAllocShimTlsFnSpec shimStack (some tp)))
    (hAlloc : FnSpecAt runCfg (pl.symAddr rustAllocSym) ctx
      (rustAllocBytesOkFnSpec 1024 PAlloc
        (fun bufPtr => stdoutBufMem bufPtr 1024 [] ∗ QAlloc bufPtr) allocStack (some tp)))
    (hPosixWrite : ∀ {dq : Dfrac} (ptr : BitVec 64) (outCur chunk : List (BitVec 8)),
      0 < chunk.length → chunk.length < 2 ^ 64 →
      FnSpecAt runCfg (pl.symAddr "write") ctx
        (posixWriteStdoutFnSpec ptr (BitVec.ofNat 64 chunk.length)
          (Out outCur ∗ X86.ptsTo ptr dq chunk)
          (fun n => Out (outCur ++ chunk.take n.toNat) ∗ X86.ptsTo ptr dq chunk)
          posixWriteStack (some tp)))
    (hMemcpy : ∀ {dq : Dfrac} (dst src : BitVec 64) (dstOld srcBs : List (BitVec 8)),
      dstOld.length = srcBs.length → srcBs.length < 2 ^ 64 →
      FnSpecAt runCfg (pl.symAddr "memcpy") ctx
        (memcpyGenericFnSpec dst src (BitVec.ofNat 64 srcBs.length)
          (X86.ptsTo dst .full dstOld ∗ X86.ptsTo src dq srcBs)
          (X86.ptsTo dst .full srcBs ∗ X86.ptsTo src dq srcBs)
          memcpyStack (some tp)))
    (hMemmove : ∀ (dst src : BitVec 64) (P : X86.SepProp),
      FnSpecAt runCfg (pl.symAddr "memmove") ctx (memmoveZeroFnSpec dst src P memmoveStack (some tp))) :
    let dispFn := pl.atomAddr rNvXsd_NtNtNtCs9L9tuJX2du2_4core3fmt3num3impyNtB9_7Display3fmtAtomId
    let pieces : List FmtPiece := [.placeholder valPtr dispFn, .lit [0x0a#8] (by decide) (by decide)]
    FnSpecAt runCfg (pl.atomAddr stdioPrintAtom.id) ctx
      (stdioPrintTightFnSpec pl templatePtr argsPtr .full 3#32
        (X86.ptsTo (outputCaptureUsedAddr pl) qCap [0#8] ∗
         X86.ptsToU64 tp qSelf tp ∗ X86.ptsToU64 (tp + pl.symAddr threadCurrentIdSym) qTid tid ∗
         stdoutLockUninitFields (stdoutGlobalAddr pl) ∗ Out outBytes ∗ PAlloc ∗
         X86.ptsTo templatePtr qTmpl (encodeFmtTemplate pieces) ∗
         fmtArgsAt argsPtr 0 qArgs (FmtPiece.argsOf pieces) ∗
         X86.ptsToU64 valPtr qVal v ∗ PExtra)
        (X86.ptsTo (outputCaptureUsedAddr pl) qCap [0#8] ∗
         X86.ptsToU64 tp qSelf tp ∗ X86.ptsToU64 (tp + pl.symAddr threadCurrentIdSym) qTid tid ∗
         (∃ₛ bufPtr : BitVec 64,
           stdoutLockReadyState (stdoutGlobalAddr pl) 0x400#64 bufPtr Out
             (outBytes ++ u64DecBytes v ++ [0x0a#8]) [] ∗
           QAlloc bufPtr) ∗
         X86.ptsTo templatePtr qTmpl (encodeFmtTemplate pieces) ∗
         fmtArgsAt argsPtr 0 qArgs (FmtPiece.argsOf pieces) ∗
         X86.ptsToU64 valPtr qVal v ∗ PExtra)
        (stdioPrintU64ColdStack posixWriteStack memcpyStack memmoveStack shimStack allocStack) (some tp)) := by
  intro dispFn pieces
  have hInit := onceLockInitStdout_end_to_end_fnSpecAt (runCfg := runCfg) (tls := some tp) (pl := pl) (ctx := ctx)
    PAlloc (fun bufPtr => stdoutBufMem bufPtr 1024 [] ∗ QAlloc bufPtr) shimStack allocStack
    cEnv.hStdoutNe cEnv.hOnceCallAddr cEnv.hCodeInit cEnv.hCodeOnceCall cEnv.hCodeClosure cEnv.hVtable
    env.hNoExt cEnv.hOnceCallDef cEnv.hOnceCallGot cEnv.hSysDef cEnv.hErrLocDef cEnv.hSysGot cEnv.hErrLocGot
    cEnv.hShimDef cEnv.hShimGot cEnv.hAllocDef cEnv.hAllocGot cEnv.hUnwrapDef cEnv.hUnwrapGot
    cEnv.hErrDef cEnv.hErrGot hShim hAlloc
  exact stdioPrint_tight_fnSpecAt (runCfg := runCfg) (tls := some tp) (pl := pl) (ctx := ctx)
    templatePtr argsPtr .full 3#32 _
    ((X86.ptsTo (outputCaptureUsedAddr pl) qCap [0#8] ∗
      X86.ptsToU64 tp qSelf tp ∗ X86.ptsToU64 (tp + pl.symAddr threadCurrentIdSym) qTid tid ∗
      X86.ptsTo templatePtr qTmpl (encodeFmtTemplate pieces) ∗
      fmtArgsAt argsPtr 0 qArgs (FmtPiece.argsOf pieces) ∗
      X86.ptsToU64 valPtr qVal v ∗ PExtra) ∗
     (∃ₛ bufPtr : BitVec 64,
       stdoutLockReadyState (stdoutGlobalAddr pl) 0x400#64 bufPtr Out outBytes [] ∗
       QAlloc bufPtr)) _
    96 (stdoutOnceInitStack shimStack allocStack)
    (Nat.max 112 (112 + stdoutDispU64Stack posixWriteStack memcpyStack memmoveStack + 96))
    (stdioPrintU64ColdStack posixWriteStack memcpyStack memmoveStack shimStack allocStack)
    (by dsimp only [stdioPrintU64ColdStack, stdoutOnceInitStack]; omega)
    (by dsimp only [stdioPrintU64ColdStack, stdoutOnceInitStack]; omega)
    (fun _ => Nat.le_max_left _ _)
    (Nat.le_max_right _ _)
    env.hCodePrint env.hNoExt env.hWriteFmtDef env.hWriteFmtGot
    (printCapture_frame_spc _ _ qCap _ env.hCodeCap env.hNoExt)
    (fun h => absurd h (by decide))
    (fun _ => by
      have hF := onceLockInit_frame_spc
        (R := X86.ptsTo (outputCaptureUsedAddr pl) qCap [0#8] ∗ X86.ptsToU64 tp qSelf tp ∗
          X86.ptsToU64 (tp + pl.symAddr threadCurrentIdSym) qTid tid ∗ Out outBytes ∗
          X86.ptsTo templatePtr qTmpl (encodeFmtTemplate pieces) ∗
          fmtArgsAt argsPtr 0 qArgs (FmtPiece.argsOf pieces) ∗
          X86.ptsToU64 valPtr qVal v ∗ PExtra) hInit
      exact fnSpecAt_conseq_sysv6_noFrame_spc hF rfl rfl rfl rfl (Nat.le_refl _)
        (fun _ _ _ _ _ _ => by dsimp only [onceLockInitZeroArgFnSpec]; sep_perm)
        (fun _ _ _ _ _ _ _ => by
          dsimp only [onceLockInitZeroArgFnSpec]
          refine X86.Entails.trans (by sep_perm :
            _ ⊢ ((∃ₛ bufPtr : BitVec 64,
              stdoutLockInitFields (stdoutGlobalAddr pl) 0x400#64 bufPtr ∗
              (stdoutBufMem bufPtr 1024 [] ∗ QAlloc bufPtr)) ∗ _)) ?_
          rw [X86.sepExists_sepConj_left]
          refine X86.sepExists_elim fun bufPtr => ?_
          refine X86.Entails.trans (by sep_perm :
            _ ⊢ (stdoutLockInitFields (stdoutGlobalAddr pl) 0x400#64 bufPtr ∗
              stdoutBufMem bufPtr 1024 [] ∗ Out outBytes) ∗ _) ?_
          refine X86.Entails.trans (X86.sepConj_mono_left _ (stdoutLockInitFields_to_ready_spc _ 0x400#64 bufPtr Out outBytes)) ?_
          refine X86.Entails.trans (by sep_perm :
            _ ⊢ ((stdoutLockReadyState (stdoutGlobalAddr pl) 0x400#64 bufPtr Out outBytes [] ∗ QAlloc bufPtr) ∗ _)) ?_
          refine X86.Entails.trans (X86.sepConj_mono_left _
            (X86.sepExists_intro (fun bp => stdoutLockReadyState (stdoutGlobalAddr pl) 0x400#64 bp Out outBytes [] ∗ QAlloc bp) bufPtr)) ?_
          sep_perm))
    (fun refPtr handlePtr => by
      have hW := stdoutRefWriteFmt_exists_spc (runCfg := runCfg) (tls := some tp) (ctx := ctx)
        (entry := pl.symAddr stdoutRefWriteFmtSym)
        (stdoutRefPtr := refPtr) (stdoutHandlePtr := handlePtr) (stdoutGlobal := stdoutGlobalAddr pl)
        (args0 := templatePtr) (args1 := argsPtr)
        (PPre := X86.ptsTo (outputCaptureUsedAddr pl) qCap [0#8] ∗
          X86.ptsToU64 tp qSelf tp ∗ X86.ptsToU64 (tp + pl.symAddr threadCurrentIdSym) qTid tid ∗
          X86.ptsTo templatePtr qTmpl (encodeFmtTemplate pieces) ∗
          fmtArgsAt argsPtr 0 qArgs (FmtPiece.argsOf pieces) ∗
          X86.ptsToU64 valPtr qVal v ∗ PExtra)
        (P := fun bufPtr => stdoutLockReadyState (stdoutGlobalAddr pl) 0x400#64 bufPtr Out outBytes [] ∗ QAlloc bufPtr)
        (Q := fun bufPtr => stdoutLockReadyState (stdoutGlobalAddr pl) 0x400#64 bufPtr Out (outBytes ++ u64DecBytes v ++ [0x0a#8]) [] ∗ QAlloc bufPtr)
        (fun bufPtr => by
          have h1 := stdoutRefWriteFmt_frame_cap_spc (R := X86.ptsTo (outputCaptureUsedAddr pl) qCap [0#8])
            (stdoutRefWriteFmt_u64_full_spc env uEnv Out posixWriteStack memcpyStack memmoveStack
              tp tid 0x400#64 bufPtr templatePtr argsPtr valPtr v qSelf qTid qTmpl qArgs qVal
              outBytes [] (QAlloc bufPtr ∗ PExtra) hTidNe (LineWriterBufInv_init 1024) (by decide) hArgsEven
              hPosixWrite hMemcpy hMemmove refPtr handlePtr)
          rw [List.append_nil] at h1
          exact fnSpecAt_conseq_sysv6_noFrame_spc h1 rfl rfl rfl rfl (Nat.le_refl _)
            (fun _ _ _ _ _ _ => by dsimp only [stdoutRefWriteFmtOkFnSpec]; sep_perm)
            (fun _ _ _ _ _ _ _ => by dsimp only [stdoutRefWriteFmtOkFnSpec]; sep_perm))
      exact fnSpecAt_conseq_sysv6_noFrame_spc hW rfl rfl rfl rfl (Nat.le_refl _)
        (fun _ _ _ _ _ _ => by dsimp only [stdoutRefWriteFmtOkFnSpec]; sep_perm)
        (fun _ _ _ _ _ _ _ => by dsimp only [stdoutRefWriteFmtOkFnSpec]; sep_perm))

/-- End-to-end `println!("{v}")` (`u64` + newline) proof of `std::io::stdio::_print` starting
    directly from the initial static `.data` image `RWDataAtomInit STDOUTAtom pl`. -/
theorem stdioPrint_u64_end_to_end_fnSpecAt {runCfg : RunCfg}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx] {qLut : Dfrac}
    (env : StdoutPrintBaseEnv runCfg pl ctx) (cEnv : StdoutColdInitEnv pl ctx)
    (uEnv : StdoutU64FmtEnv pl ctx qLut)
    (Out : List (BitVec 8) → X86.SepProp)
    (posixWriteStack memcpyStack memmoveStack shimStack allocStack : Nat)
    (tp tid templatePtr argsPtr valPtr v : BitVec 64)
    (qCap qSelf qTid qTmpl qArgs qVal : Dfrac)
    (outBytes : List (BitVec 8)) (PAlloc : X86.SepProp) (QAlloc : BitVec 64 → X86.SepProp)
    (PExtra : X86.SepProp)
    (hTidNe : tid ≠ 0#64) (hArgsEven : argsPtr &&& 1#64 = 0#64)
    (hShim : FnSpecAt runCfg (pl.symAddr rustNoAllocShimSym) ctx
      (rustNoAllocShimTlsFnSpec shimStack (some tp)))
    (hAlloc : FnSpecAt runCfg (pl.symAddr rustAllocSym) ctx
      (rustAllocBytesOkFnSpec 1024 PAlloc
        (fun bufPtr => stdoutBufMem bufPtr 1024 [] ∗ QAlloc bufPtr) allocStack (some tp)))
    (hPosixWrite : ∀ {dq : Dfrac} (ptr : BitVec 64) (outCur chunk : List (BitVec 8)),
      0 < chunk.length → chunk.length < 2 ^ 64 →
      FnSpecAt runCfg (pl.symAddr "write") ctx
        (posixWriteStdoutFnSpec ptr (BitVec.ofNat 64 chunk.length)
          (Out outCur ∗ X86.ptsTo ptr dq chunk)
          (fun n => Out (outCur ++ chunk.take n.toNat) ∗ X86.ptsTo ptr dq chunk)
          posixWriteStack (some tp)))
    (hMemcpy : ∀ {dq : Dfrac} (dst src : BitVec 64) (dstOld srcBs : List (BitVec 8)),
      dstOld.length = srcBs.length → srcBs.length < 2 ^ 64 →
      FnSpecAt runCfg (pl.symAddr "memcpy") ctx
        (memcpyGenericFnSpec dst src (BitVec.ofNat 64 srcBs.length)
          (X86.ptsTo dst .full dstOld ∗ X86.ptsTo src dq srcBs)
          (X86.ptsTo dst .full srcBs ∗ X86.ptsTo src dq srcBs)
          memcpyStack (some tp)))
    (hMemmove : ∀ (dst src : BitVec 64) (P : X86.SepProp),
      FnSpecAt runCfg (pl.symAddr "memmove") ctx (memmoveZeroFnSpec dst src P memmoveStack (some tp))) :
    let dispFn := pl.atomAddr rNvXsd_NtNtNtCs9L9tuJX2du2_4core3fmt3num3impyNtB9_7Display3fmtAtomId
    let pieces : List FmtPiece := [.placeholder valPtr dispFn, .lit [0x0a#8] (by decide) (by decide)]
    FnSpecAt runCfg (pl.atomAddr stdioPrintAtom.id) ctx
      { cc := sysv6Cc
        stackNeed := stdioPrintU64ColdStack posixWriteStack memcpyStack memmoveStack shimStack allocStack
        tls := some tp
        spec :=
          { cc := ccSysv6
            pre := fun args =>
              match args with
              | [.int .w64 a0, .int .w64 a1, .int .w64 _, .int .w64 _, .int .w64 _, .int .w64 _] =>
                ⌜a0 = templatePtr ∧ a1 = argsPtr⌝ ∗
                RWDataAtomInit rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6STDOUTAtom pl ∗
                X86.ptsTo (outputCaptureUsedAddr pl) qCap [0#8] ∗
                X86.ptsToU64 tp qSelf tp ∗ X86.ptsToU64 (tp + pl.symAddr threadCurrentIdSym) qTid tid ∗
                Out outBytes ∗ PAlloc ∗
                X86.ptsTo templatePtr qTmpl (encodeFmtTemplate pieces) ∗
                fmtArgsAt argsPtr 0 qArgs (FmtPiece.argsOf pieces) ∗
                X86.ptsToU64 valPtr qVal v ∗ PExtra
              | _ => ⌜False⌝
            post := fun _ _ =>
              X86.ptsToU32 (stdoutGlobalAddr pl + 0x38#64) .full 0#32 ∗
              X86.ptsTo (outputCaptureUsedAddr pl) qCap [0#8] ∗
              X86.ptsToU64 tp qSelf tp ∗ X86.ptsToU64 (tp + pl.symAddr threadCurrentIdSym) qTid tid ∗
              (∃ₛ bufPtr : BitVec 64,
                stdoutLockReadyState (stdoutGlobalAddr pl) 0x400#64 bufPtr Out
                  (outBytes ++ u64DecBytes v ++ [0x0a#8]) [] ∗
                QAlloc bufPtr) ∗
              X86.ptsTo templatePtr qTmpl (encodeFmtTemplate pieces) ∗
              fmtArgsAt argsPtr 0 qArgs (FmtPiece.argsOf pieces) ∗
              X86.ptsToU64 valPtr qVal v ∗ PExtra ∗
              X86.ptsTo (stdoutGlobalAddr pl + 0x31#64) .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] ∗
              X86.ptsTo (stdoutGlobalAddr pl + 0x3c#64) .full [0#8, 0#8, 0#8, 0#8] } } := by
  intro dispFn pieces rb retAddr stkCap hSp hDf hCap
  have hCold := stdioPrint_u64_cold_fnSpecAt env cEnv uEnv Out
    posixWriteStack memcpyStack memmoveStack shimStack allocStack
    tp tid templatePtr argsPtr valPtr v qCap qSelf qTid qTmpl qArgs qVal
    outBytes PAlloc QAlloc
    (PExtra ∗ X86.ptsTo (stdoutGlobalAddr pl + 0x31#64) .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] ∗
      X86.ptsTo (stdoutGlobalAddr pl + 0x3c#64) .full [0#8, 0#8, 0#8, 0#8])
    hTidNe hArgsEven hShim hAlloc hPosixWrite hMemcpy hMemmove rb retAddr stkCap hSp hDf hCap
  dsimp only [stdioPrintTightFnSpec] at hCold ⊢
  rw [Helpers.readCallConvArgs_sysv6] at hCold ⊢; dsimp only at hCold ⊢
  refine X86.Reaches.bupd_left
    (X86.Entails.trans (by sep_perm :
      _ ⊢ RWDataAtomInit rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6STDOUTAtom pl ∗ _)
      (X86.Entails.trans (X86.sepConj_mono_left _ (rwDataInit_stdout_split pl)) (X86.bupd_frame_r _ _))) ?_
  refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_) hCold
  refine X86.sepConj_mono_right _ (X86.sepExists_mono fun rb' => by sep_perm)

end -- public section

end VerifiedLibraries.RustStdX86
