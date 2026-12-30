/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.ABI.RodataRelocCore
public import ProofLib.X86.ABI.Contract
public import ProofLib.X86.Object.ObjUnit
public import VerifiedLibraries.RustStdX86.Generated.RustStdX86Atoms
public import VerifiedLibraries.RustStdX86.Proofs.Spec
public import VerifiedLibraries.RustStdX86.Proofs.RawVecGrow
public import VerifiedLibraries.RustStdX86.Proofs.OnceLeaves

import ProofLib.X86.Lowering.CertReloc
import ProofLib.Core.Object.ElfSliceRelocCore
import ProofLib.X86.Lowering.Placement
import ProofLib.X86.SymExec.StepShapes
import VerifiedLibraries.RustStdX86.Proofs.StepHelpers
import VerifiedLibraries.RustStdX86.Proofs.StepExtras
import VerifiedLibraries.RustStdX86.Proofs.StepExtrasW5
import VerifiedLibraries.RustStdX86.Proofs.BuiltinsDiv

/-!
# `Once::call` & `OnceLock::initialize` Machine Proofs (`VerifiedLibraries.RustStdX86.Proofs.OnceCall`)

Placement-generic symbolic execution of:
- `std::sys::sync::once::futex::Once::call` from `Once = 3#32` (`INCOMPLETE`) to `Once = 0#32`
  (`COMPLETE`) for both `ignore_poisoning = true` (`rsi = 1`, used by `OnceLock::initialize`)
  and `ignore_poisoning = false` (`rsi = 0`, used by `std::rt::cleanup`).
- `OnceLock::initialize` (shared 84-byte proof for `stdin::INSTANCE` and `STDOUT`, plus the
  88-byte `STDOUT` cleanup initializer), handling both cold (`Once = 3`) and warm (`Once = 0`).
- Turnkey cold-init end-to-end theorems `stdin_cold_end_to_end_fnSpecAt` and
  `stdout_cold_end_to_end_fnSpecAt` composing `OnceLeaves` + `OnceCall`.
-/

set_option autoImplicit false
set_option maxRecDepth 8000

namespace VerifiedLibraries.RustStdX86

open AtomSep (Dfrac)
open X86 X86.ObjLink
open ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open VerifiedLibraries.RustStdX86.Helpers
open scoped X86.SepNotation

-- ═════════════════════════════════════════════════════════════════════════════
-- 0. Generic Helper Lemmas
-- ═════════════════════════════════════════════════════════════════════════════

public abbrev onceCallAtom : CodeAtom :=
  rNvMs0_NtNtNtNtCsiaXzZB6mOEP_3std3sys4sync4once5futexNtB5_4Once4callAtom

public abbrev onceCallJumpTableAtom : ObjDataAtom :=
  unlikely_RNvMs0_NtNtNtNtCsiaXzZB6mOEP_3std3sys4sync4once5futexNtB5_4Once4callAtom

public abbrev onceLockInitStdinAtom : CodeAtom :=
  rINvMNtNtCsiaXzZB6mOEP_3std4sync9once_lockINtB3_8OnceLockINtNtNtB5_6poison5mutex5MutexINtNtNtNtB7_2io8buffered9bufreader9BufReaderNtNtB1t_5stdio8StdinRawEEE10initializeNCINvB2_11get_or_initNCNvB26_5stdin0E0zEB7Atom

public abbrev onceLockInitStdoutAtom : CodeAtom :=
  rINvMNtNtCsiaXzZB6mOEP_3std4sync9once_lockINtB3_8OnceLockINtNtB5_14reentrant_lock13ReentrantLockINtNtCs9L9tuJX2du2_4core4cell7RefCellINtNtNtNtB7_2io8buffered10linewriter10LineWriterNtNtB2e_5stdio9StdoutRawEEEE10initializeNCINvB2_11get_or_initNCNvB2V_6stdout0E0zEB7Atom

public abbrev onceLockInitCleanupAtom : CodeAtom :=
  rINvMNtNtCsiaXzZB6mOEP_3std4sync9once_lockINtB3_8OnceLockINtNtB5_14reentrant_lock13ReentrantLockINtNtCs9L9tuJX2du2_4core4cell7RefCellINtNtNtNtB7_2io8buffered10linewriter10LineWriterNtNtB2e_5stdio9StdoutRawEEEE10initializeNCINvB2_11get_or_initNCNvB2V_7cleanup0E0zEB7Atom

public theorem agreeExcept_preserves_reg {ug : BitVec 16} {uf : RFlagsMask}
    {rb1 rb2 : X86Regs} {r : Reg64}
    (hp : ug.getLsbD r.toNat = false) (h : X86Regs.agreeExcept ug uf rb1 rb2) :
    rb1.readReg64 r = rb2.readReg64 r :=
  h.1 r hp

public theorem agreeExcept_preserves_zf {ug : BitVec 16} {uf : RFlagsMask}
    {rb1 rb2 : X86Regs}
    (hp : uf.zf = false) (h : X86Regs.agreeExcept ug uf rb1 rb2) :
    rb1.rflags.zf = rb2.rflags.zf :=
  h.2.2.1.2.2.2.1 hp

public theorem agreeExcept_preserves_df {ug : BitVec 16} {uf : RFlagsMask}
    {rb1 rb2 : X86Regs} (h : X86Regs.agreeExcept ug uf rb1 rb2) :
    rb1.rflags.df = rb2.rflags.df :=
  h.2.2.1.2.2.2.2.2.2

private theorem mem_write8_eq_writeBytes_oc (m : X86.Memory) (addr : BitVec 64) (b : BitVec 8) :
    m.write8 addr b = m.writeBytes addr [b] := by
  simp [AsmCore.Mem.writeBytes]

private theorem step_mov_mem8_al_uninit {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {base : Reg64} {rb : X86Regs}
    (hNoExt : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .B8 (.mem (baseDispAddr base disp)) (.reg8 .al), bs.length)) :
    let addr := rb.readReg64 base + disp
    let b := rb.readReg8 .al
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToUninit addr 1)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn rb ∗ X86.ptsTo addr .full [b]) := by
  intro addr b
  have hElem := X86.Reaches.step_mem_write_uninit (cfg := cfg) (pc := pc)
    (nextPc := pc + BitVec.ofNat 64 bs.length) (bs := bs) (rb := rb) (rb' := rb)
    (addr := addr) (bsNew := [b]) (ug := 0#16) (uf := RFlagsMask.none)
    hNoExt hpos hle15 hdec fun s hrun hrip hrb hWr => ?_
  · refine X86.Reaches.mono_post (fun _ => ?_) hElem
    refine X86.pure_sepConj_elim_left fun hpc => X86.pure_sepConj_intro_left hpc ?_
    refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
    refine X86.sepExists_elim fun rb' => ?_
    refine X86.Entails.trans (by sep_perm : _ ⊢ (⌜X86Regs.agreeExcept 0#16 RFlagsMask.none rb rb'⌝ ∗ _)) ?_
    refine X86.pure_sepConj_elim_left fun hAg => ?_
    rw [← X86Regs.agreeExcept_zero_iff.mp hAg]; sep_perm
  · subst hrb; subst hrip
    have hWr1 : s.mem.canWrite addr 1 = true := hWr
    have hres : X86.execInstPure (.mov .B8 (.mem (baseDispAddr base disp)) (.reg8 .al)) bs.length s =
        EvalResult.pure ((s.setMem (s.mem.writeBytes addr [b])).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
      dsimp only [execInstPure, execInstWithSvc, readOperand, writeRmOperand,
        evalAddr, evalEffectiveOffset, baseDispAddr, writeOpSize, OpSize.bytes,
        CpuState.readReg8, X86Regs.readReg8, X86Regs.ofState, X86Regs.readReg64,
        CpuState.readReg64, Reg8.isHigh, Reg8.toReg64, addr, b]
      simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
      have hWr1' : s.mem.canWrite (s.regs.get base + disp) 1 = true := hWr1
      rw [hWr1', mem_write8_eq_writeBytes_oc]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hTrunc : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.extractLsb' 0 8 (s.regs.get .rax))) =
          BitVec.extractLsb' 0 8 (s.regs.get .rax) := by bv_omega
      rw [hTrunc]
    dsimp only; rw [hres]
    have hLen1 : [b].length ≤ 2 ^ 64 := by simp
    exact ⟨hrun, rfl, rfl, fun a => X86.mem_writeBytes_perm _ _ _ a,
      fun a => X86.mem_writeBytes_anon _ _ _ a,
      X86.mem_writeBytes_in _ _ _ hLen1,
      fun a hout => X86.mem_writeBytes_cells_out _ _ _ hLen1 hout,
      rfl, rfl, rfl, rfl, rfl⟩

public theorem fnSpecAt_conseq {cfg : X86.RunCfg} {entry : BitVec 64} {ctx : X86.SepProp}
    {fs1 fs2 : FnSpec}
    (h : FnSpecAt cfg entry ctx fs1)
    (hCc : fs1.cc = fs2.cc) (hStack : fs1.stackNeed ≤ fs2.stackNeed)
    (hLm : fs1.lm = fs2.lm) (hTls : fs1.tls = fs2.tls)
    (hPre : ∀ args, fs2.spec.pre args ⊢ fs1.spec.pre args)
    (hPost : ∀ args rets, fs1.spec.post args rets ⊢ fs2.spec.post args rets) :
    FnSpecAt cfg entry ctx fs2 := by
  intro rb retAddr cap hAlign hDf hCap
  have hRun := h rb retAddr cap hAlign hDf (Nat.le_trans hStack hCap)
  rw [hCc, hLm, hTls] at hRun
  have hPre' :
      (ctx ∗ tlsRes fs2.tls ∗ x86V4Arch.ditInv fs2.lm ∗ X86.regsOwn rb ∗
        X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
        fs2.spec.pre (readCallConvArgs fs2.cc rb)) ⊢
      (ctx ∗ tlsRes fs2.tls ∗ x86V4Arch.ditInv fs2.lm ∗ X86.regsOwn rb ∗
        X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
        fs1.spec.pre (readCallConvArgs fs2.cc rb)) := by
    refine X86.Entails.trans (by sep_perm : _ ⊢ (fs2.spec.pre (readCallConvArgs fs2.cc rb) ∗ _)) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ (hPre _)) ?_
    sep_perm
  refine X86.Reaches.mono_pre hPre' ?_
  refine X86.Reaches.mono_post (fun pc' => ?_) hRun
  refine X86.sepConj_mono_right _ (X86.sepExists_mono fun rbOut => ?_)
  exact X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
    (X86.sepConj_mono_right _ (hPost _ _))))

public theorem fnSpecAt_frame_r_w5 {cfg : X86.RunCfg} {entry : BitVec 64} {ctx : X86.SepProp}
    {fs : FnSpec} (F : X86.SepProp) (h : FnSpecAt cfg entry ctx fs) :
    FnSpecAt cfg entry ctx
      { fs with spec :=
        { fs.spec with
          pre := fun args => fs.spec.pre args ∗ F
          post := fun args rets => fs.spec.post args rets ∗ F } } := by
  intro rb retAddr cap hAlign hDf hCap
  have hRun := X86.Reaches.frame F (h rb retAddr cap hAlign hDf hCap)
  dsimp only
  refine X86.Reaches.mono_pre (by sep_perm) (X86.Reaches.mono_post (fun pc' => ?_) hRun)
  refine X86.Entails.trans (by sep_perm : _ ⊢ (⌜pc' = retAddr⌝ ∗
    ((∃ₛ rbOut : X86Regs, ⌜SysvPreserved fs.cc rb rbOut⌝ ∗ X86.regsOwn rbOut ∗
      X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
      fs.spec.post (readCallConvArgs fs.cc rb) (readCallConvRets fs.cc rbOut)) ∗ F))) ?_
  refine X86.sepConj_mono_right _ ?_
  refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
  exact X86.sepExists_mono fun rbOut => by sep_perm

public theorem bupd_step {cfg : RunCfg} {pc : BitVec 64} {P P' R : X86.SepProp}
    {Q : BitVec 64 → X86.SepProp}
    (hb : P ⊢ |==> P') (h : X86.Reaches cfg pc (P' ∗ R) Q) :
    X86.Reaches cfg pc (P ∗ R) Q :=
  X86.Reaches.bupd_left
    (X86.Entails.trans (X86.sepConj_mono_left R hb) (X86.bupd_frame_r _ _)) h

public theorem ptsToU64_to_uninit (a v : BitVec 64) :
    X86.ptsToU64 a .full v ⊢ |==> X86.ptsToUninit a 8 :=
  X86.ptsTo_to_uninit a (AsmCore.leBytes64 v)

public theorem ptsToU32_to_uninit (a : BitVec 64) (v : BitVec 32) :
    X86.ptsToU32 a .full v ⊢ |==> X86.ptsToUninit a 4 :=
  X86.ptsTo_to_uninit a (AsmCore.leBytes32 v)

public theorem uninit_join {a : BitVec 64} {n m : Nat} (hle : n + m ≤ 2 ^ 64) :
    (X86.ptsToUninit a n ∗ X86.ptsToUninit (a + BitVec.ofNat 64 n) m) ⊢
      X86.ptsToUninit a (n + m) :=
  X86.Entails.of_eq (X86.ptsToUninit_add hle).symm

public theorem uninit_split {a : BitVec 64} {n m : Nat} (hle : n + m ≤ 2 ^ 64) :
    X86.ptsToUninit a (n + m) ⊢
      (X86.ptsToUninit a n ∗ X86.ptsToUninit (a + BitVec.ofNat 64 n) m) :=
  X86.Entails.of_eq (X86.ptsToUninit_add hle)

public theorem codeAt_pc32_bytes {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    {r : RelocSite} (hr : r ∈ atom.relocs)
    (hkind : r.kind = .pc32 ∨ r.kind = .plt32)
    (hnotTls : notTlsPaired atom.relocs r)
    {off len : Nat} (hpre : off ≤ r.offset) (hsuf : r.offset + 4 ≤ off + len)
    (hoff : off + len ≤ atom.bytes.length)
    (hnoPre : sliceHasNoReloc atom.relocs off (r.offset - off) = true)
    (hnoSuf : off + len = r.offset + 4 ∨
      sliceHasNoReloc atom.relocs (r.offset + 4) (off + len - (r.offset + 4)) = true) :
    let pre := (atom.bytes.drop off).take (r.offset - off)
    let suf := (atom.bytes.drop (r.offset + 4)).take (off + len - (r.offset + 4))
    let w := (slice.drop r.offset).take 4
    w.length = 4 ∧
    (pl.atomAddr atom.id + BitVec.ofNat 64 (off + len)) +
        (X86.Obj.word32OfBytesLE w 0).signExtend 64 =
      pl.codeTargetBase r.target + BitVec.ofInt 64 (r.addend + ((off + len : Int) - (r.offset : Int))) ∧
    (X86.codeAt (pl.atomAddr atom.id) slice ⊢
      X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) (pre ++ w ++ suf)) := by
  intro pre suf w
  have hlenS : slice.length = atom.bytes.length := (codeAtomRealizesSlice_bounds hreal).1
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
  · rw [hW0, hrel.2.2.1]
    exact pcRel_target_eq (k := r.kind) (by rcases hkind with hk | hk <;> simp [hk])
      (base := pl.atomAddr atom.id) (relocOff := r.offset) (nextOff := off + len) hrel.2.1
  · have hsub := codeAt_atom_subslice hreal (off := off) (len := len) hoff
    rwa [hcat] at hsub

public theorem list_eq_four {xs : List (BitVec 8)} (h : xs.length = 4) :
    ∃ b0 b1 b2 b3, xs = [b0, b1, b2, b3] := by
  rcases xs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩ <;> simp at h
  exact ⟨b0, b1, b2, b3, rfl⟩

private theorem prel32_signExtend_eq {pc t : BitVec 64}
    (h : AtomSep.ObjLink.Prel32InRangeCore pc t) :
    ((t - pc).setWidth 32).signExtend 64 = t - pc := by
  unfold AtomSep.ObjLink.Prel32InRangeCore at h
  generalize t - pc = diff at h ⊢
  have hInR : X86.Obj.relocInRange .abs32s 0#64 diff 0 = true := by
    simp only [X86.Obj.relocInRange, X86.Obj.inSigned32Range, Int.add_zero, Bool.and_eq_true,
      decide_eq_true_eq]
    exact ⟨h.1, h.2⟩
  have hS := signExtend64_relocWord32_abs32s hInR
  rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at hS
  simpa [X86.Obj.relocWord32, BitVec.ofInt_toInt] using hS

public theorem bv32_zext64_and_mask (v : BitVec 32) :
    (v.zeroExtend 64 &&& 0xffffffff#64) = v.zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.zeroExtend]
  by_cases h32 : i < 32
  · have hAll : ∀ j : Fin 32, (0xffffffff#64 : BitVec 64).getLsbD j.val = true := by decide
    simp [h32, hAll ⟨i, h32⟩]
  · have hLt : v.toNat < 2 ^ i :=
      Nat.lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 32 ≤ i))
    have hFalse : v.getLsbD i = false := by
      simp [BitVec.getLsbD, Nat.testBit_lt_two_pow hLt]
    simp [hFalse]

private theorem le16_pow64_oc : 16 ≤ 2 ^ 64 :=
  Nat.le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by decide) (by decide : 4 ≤ 64))

/-- Extract entry 3 (at `+0xc`) from `unlikely_...Once4callAtom`: the signed 32-bit offset
    `d` satisfies `tblAddr + d.signExtend 64 = onceCallAddr + 0x187#64`. -/
public theorem onceCall_jumpTable_entry3 (pl : LinkPlacement) :
    RODataAtomLoaded onceCallJumpTableAtom pl ⊢
      ∃ₛ d : BitVec 32,
        ⌜pl.atomAddr unlikely_RNvMs0_NtNtNtNtCsiaXzZB6mOEP_3std3sys4sync4once5futexNtB5_4Once4callAtomId +
          d.signExtend 64 =
          pl.atomAddr rNvMs0_NtNtNtNtCsiaXzZB6mOEP_3std3sys4sync4once5futexNtB5_4Once4callAtomId +
            0x187#64⌝ ∗
        X86.ptsToU32
          (pl.atomAddr unlikely_RNvMs0_NtNtNtNtCsiaXzZB6mOEP_3std3sys4sync4once5futexNtB5_4Once4callAtomId +
            0xc#64) .discarded d := by
  unfold RODataAtomLoaded AtomSep.ObjLink.RODataAtomLoadedG
  refine X86.sepExists_elim fun slice => X86.pure_sepConj_elim_left fun hReal => ?_
  have hRel := AtomSep.ObjLink.dataAtomRealizesSliceFor_reloc (arch := x86RelocArch)
    (atom := onceCallJumpTableAtom) (pl := pl) (slice := slice) (off := 12)
    (r := { offset := 0xc, kind := .pc32,
            target := .atom rNvMs0_NtNtNtNtCsiaXzZB6mOEP_3std3sys4sync4once5futexNtB5_4Once4callAtomId 0,
            addend := 403 })
    hReal (by decide) (by decide) (by decide)
  change 12 + 4 ≤ onceCallJumpTableAtom.size ∧
    AtomSep.ObjLink.Prel32InRangeCore
      (pl.atomAddr unlikely_RNvMs0_NtNtNtNtCsiaXzZB6mOEP_3std3sys4sync4once5futexNtB5_4Once4callAtomId + 12#64)
      (pl.resolveTarget (.atom rNvMs0_NtNtNtNtCsiaXzZB6mOEP_3std3sys4sync4once5futexNtB5_4Once4callAtomId 0) 403) ∧
    (slice.drop 12).take 4 =
      AsmCore.leBytes32
        ((pl.resolveTarget (.atom rNvMs0_NtNtNtNtCsiaXzZB6mOEP_3std3sys4sync4once5futexNtB5_4Once4callAtomId 0) 403 -
          (pl.atomAddr unlikely_RNvMs0_NtNtNtNtCsiaXzZB6mOEP_3std3sys4sync4once5futexNtB5_4Once4callAtomId + 12#64)).setWidth 32) at hRel
  rcases hRel with ⟨_, hRange, hTake⟩
  have hLenS : slice.length = onceCallJumpTableAtom.size := by
    unfold AtomSep.ObjLink.dataAtomRealizesSliceFor at hReal
    simp only [Bool.and_eq_true, beq_iff_eq] at hReal
    exact hReal.1.1.1
  have hLen16 : slice.length = 16 := hLenS
  let jtId := unlikely_RNvMs0_NtNtNtNtCsiaXzZB6mOEP_3std3sys4sync4once5futexNtB5_4Once4callAtomId
  let fnId := rNvMs0_NtNtNtNtCsiaXzZB6mOEP_3std3sys4sync4once5futexNtB5_4Once4callAtomId
  let pc := pl.atomAddr jtId + 12#64
  let tgt := pl.resolveTarget (.atom fnId 0) 403
  let d : BitVec 32 := (tgt - pc).setWidth 32
  have hLenLe : slice.length ≤ 2 ^ 64 := by
    rw [hLen16]; exact le16_pow64_oc
  have hSplit := X86.ptsTo_split (addr := pl.atomAddr jtId) (q := .discarded)
    (bs := slice) (k := 12) (by omega) hLenLe
  have hDropEq : slice.drop 12 = AsmCore.leBytes32 d := by
    have h4 : (slice.drop 12).take 4 = slice.drop 12 := by
      rw [List.take_of_length_le]; simp [hLen16]
    rw [← h4]; exact hTake
  have hSub' : X86.ptsTo (pl.atomAddr jtId) .discarded slice ⊢
      X86.ptsToU32 (pl.atomAddr jtId + 0xc#64) .discarded d := by
    refine X86.Entails.trans (X86.Entails.of_eq hSplit) ?_
    rw [hDropEq, show BitVec.ofNat 64 12 = 0xc#64 from rfl]
    change (X86.ptsTo _ .discarded _ ∗ X86.ptsToU32 (pl.atomAddr jtId + 0xc#64) .discarded d) ⊢ _
    sep_perm
  have hAddr : pl.atomAddr jtId + d.signExtend 64 = pl.atomAddr fnId + 0x187#64 := by
    have hSext := prel32_signExtend_eq hRange
    change pl.atomAddr jtId + ((tgt - pc).setWidth 32).signExtend 64 = _
    rw [hSext]
    have hTgt : pl.resolveTarget (.atom fnId 0) 403 = pl.atomAddr fnId + 403#64 := by
      change pl.atomAddr fnId + 0#64 + BitVec.ofInt 64 (403 : Nat) = pl.atomAddr fnId + 403#64
      rw [BitVec.add_zero, BitVec.ofInt_natCast]
    change pl.atomAddr jtId + (pl.resolveTarget (.atom fnId 0) 403 - (pl.atomAddr jtId + 12#64)) =
      pl.atomAddr fnId + 0x187#64
    rw [hTgt]
    have h403 : (403#64 : BitVec 64) - 12#64 = 0x187#64 := by decide
    rw [← h403]
    generalize pl.atomAddr jtId = a
    generalize pl.atomAddr fnId = b
    bv_omega
  refine X86.Entails.trans ?_
    (X86.sepExists_intro (fun d =>
      ⌜pl.atomAddr jtId + d.signExtend 64 = pl.atomAddr fnId + 0x187#64⌝ ∗
      X86.ptsToU32 (pl.atomAddr jtId + 0xc#64) .discarded d) d)
  exact X86.pure_sepConj_intro_left hAddr hSub'

/-- Extract the `+0x20` closure function pointer from any `FnOnce` vtable data atom. -/
public theorem roData_vtable_slot20 (atom : ObjDataAtom) (pl : LinkPlacement) (fnAtomId : AtomId)
    (hok : AtomSep.ObjLink.checkRODataRelocsFor x86RelocArch atom = true := by decide)
    (hrel : AtomSep.ObjLink.relocSiteAtFor x86RelocArch (x86RelocArch.dataRelocs atom) 0x20 =
      some (x86RelocArch.mkReloc 0x20 .abs64 (.atom fnAtomId 0) 0) := by decide) :
    RODataAtomLoaded atom pl ⊢
      X86.ptsToU64 (pl.atomAddr atom.id + 0x20#64) .discarded (pl.atomAddr fnAtomId) := by
  have h : RODataAtomLoaded atom pl ⊢
      X86.ptsTo (pl.atomAddr atom.id + 0x20#64) .discarded
        (AsmCore.leBytes64 (pl.resolveTarget (.atom fnAtomId 0) 0)) :=
    AtomSep.ObjLink.roDataAtomLoadedG_extract_abs64 (Prop_ := X86.SepProp)
      x86RelocArch atom pl 0x20 .abs64 (.atom fnAtomId 0) 0 rfl hok hrel
  have hRes : pl.resolveTarget (.atom fnAtomId 0) 0 = pl.atomAddr fnAtomId := by
    simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
  rwa [hRes] at h

public theorem onceCall_relocs_sorted_eq :
    sortRelocsByOffset onceCallAtom.relocs = onceCallAtom.relocs := by decide

public theorem onceCall_relocs_pairwise :
    onceCallAtom.relocs.Pairwise (fun x y => x.offset < y.offset) := by decide

public theorem onceCall_relocs_noTls :
    ∀ r' ∈ onceCallAtom.relocs, r'.kind ≠ .tlsgd ∧ r'.kind ≠ .tlsld := by decide

public theorem onceCall_relocs_gap3 :
    ∀ r' ∈ onceCallAtom.relocs, r'.kind.isGotPcRel = true → 3 ≤ r'.offset := by decide

public theorem onceCall_relocs_clearAll :
    ∀ r1 ∈ onceCallAtom.relocs, ∀ r2 ∈ onceCallAtom.relocs, r1.offset < r2.offset →
      r2.kind.isGotPcRel = true → r1.offset + relocWidth r1.kind ≤ r2.offset - 3 := by decide

-- ═════════════════════════════════════════════════════════════════════════════
-- 1. `std::sys::sync::once::futex::Once::call` (Cold `3 → 0`, Both Poison Modes)
-- ═════════════════════════════════════════════════════════════════════════════


public section

/-- `FnSpec` for `Once::call(oncePtr, ignorePoisoning, dataPtr, vtablePtr, locPtr)`
    transitioning `*oncePtr : 3#32 → 0#32` and running the vtable closure (`P → Q`). -/
@[expose] def onceCallColdFnSpec (oncePtr dataPtr vtablePtr : BitVec 64)
    (ignorePoisoning : Bool) (P Q : X86.SepProp) (stackNeed : Nat)
    (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 a0 :: .int .w64 a1 :: .int .w64 a2 :: .int .w64 a3 :: _ =>
          ⌜a0 = oncePtr ∧
           (if ignorePoisoning then a1.truncate 32 ≠ 0#32 else a1.truncate 32 = 0#32) ∧
           a2 = dataPtr ∧ a3 = vtablePtr⌝ ∗
          X86.ptsToU32 oncePtr .full 3#32 ∗ P
        | _ => ⌜False⌝
      post := fun _ _ =>
        X86.ptsToU32 oncePtr .full 0#32 ∗ Q }

end

/-- Shared tail of `Once::call` from `base + 0xf0` through `ret` (`0x13b`):
    initializes `new_state = 0`, `poisoned = 0`, invokes `[vtablePtr + 0x20](dataPtr, &state)`,
    exchanges `*oncePtr` (`1#32 → 0#32`), checks waiter bit `0`, tears down the 104-byte frame,
    and returns to `retAddr`. -/
public theorem onceCall_tail_reaches {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {slice : List (BitVec 8)}
    (oncePtr dataPtr vtablePtr closureAddr : BitVec 64) (P Q : X86.SepProp)
    (closureStackNeed : Nat)
    (rb0 rbF0 : X86Regs) (retAddr : BitVec 64) (cap : Nat)
    (hreal : codeAtomRealizesSlice onceCallAtom pl slice = true)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hAlign0 : X86.rspAligned16 (rb0.readReg64 .rsp + 8#64))
    (hRspGe : 104 + 8 ≤ (rb0.readReg64 .rsp).toNat)
    (hCapLe : cap ≤ (rb0.readReg64 .rsp).toNat)
    (hCap : closureStackNeed + 112 ≤ cap)
    (hDfF0 : rbF0.rflags.df = false)
    (hDf0 : rb0.rflags.df = false)
    (hRspF0 : rbF0.readReg64 .rsp = rb0.readReg64 .rsp - 104#64)
    (hRbpF0 : rbF0.readReg64 .rbp = rb0.readReg64 .rsp - 8#64)
    (hRbxF0 : rbF0.readReg64 .rbx = oncePtr)
    (_hAlF0 : rbF0.readReg8 .al = 0#8)
    (hVtable : ctx ⊢ X86.ptsToU64 (vtablePtr + 0x20#64) .discarded closureAddr)
    (hClosure : FnSpecAt runCfg closureAddr ctx
      { cc := sysv6Cc
        stackNeed := closureStackNeed
        tls := tls
        spec :=
          { cc := ccSysv6
            pre := fun args =>
              match args with
              | .int .w64 a0 :: _ => ⌜a0 = dataPtr⌝ ∗ P
              | _ => ⌜False⌝
            post := fun _ _ => Q } }) :
    let base := pl.atomAddr onceCallAtom.id
    let rsp0 := rb0.readReg64 .rsp
    let rbp0 := rsp0 - 8#64
    X86.Reaches runCfg (base + 0xf0#64)
      (X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗
        X86.regsOwn rbF0 ∗
        X86.retSlot rsp0 retAddr ∗
        X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
        X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r15) ∗
        X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .r14) ∗
        X86.ptsToU64 (rsp0 - 32#64) .full (rb0.readReg64 .r13) ∗
        X86.ptsToU64 (rsp0 - 40#64) .full (rb0.readReg64 .r12) ∗
        X86.ptsToU64 (rsp0 - 48#64) .full (rb0.readReg64 .rbx) ∗
        X86.ptsToUninit (rbp0 - 0x60#64) 16 ∗
        X86.ptsToU64 (rbp0 - 0x50#64) .full vtablePtr ∗
        X86.ptsToU64 (rbp0 - 0x48#64) .full dataPtr ∗
        X86.ptsToUninit (rbp0 - 0x40#64) 4 ∗
        X86.ptsToUninit (rbp0 - 0x3c#64) 1 ∗
        X86.ptsToUninit (rbp0 - 0x3b#64) 19 ∗
        X86.stackBytes (rsp0 - 104#64) (cap - 104) ∗
        X86.ptsToU32 oncePtr .full 1#32 ∗ P)
      (fun pc' =>
        ⌜pc' = retAddr⌝ ∗
        ∃ₛ rbOut : X86Regs,
          ⌜SysvPreserved sysv6Cc rb0 rbOut⌝ ∗
          X86.regsOwn rbOut ∗
          X86.retSlot rsp0 retAddr ∗
          X86.stackBytes rsp0 cap ∗
          X86.ptsToU32 oncePtr .full 0#32 ∗ Q) := by
  intro base rsp0 rbp0
  have hcode : ∀ off len sub,
      sliceHasNoReloc onceCallAtom.relocs off len = true →
      off + len ≤ onceCallAtom.bytes.length →
      (onceCallAtom.bytes.drop off).take len = sub →
      X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 off) sub :=
    fun off len sub hno hoff heq => codeAt_atom_noReloc_eq hreal hno hoff heq
  -- 0xf0: mov DWORD [rbp-0x40], 0
  have hS0 := step_mov_mem32_imm_uninit_w5 (cfg := runCfg) (pc := base + 0xf0#64)
    (disp := (-0x40#64)) (imm := 0#64) (base := .rbp) (rb := rbF0)
    (bs := [0xc7#8, 0x45#8, 0xc0#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8])
    (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length] at hS0
  rw [hRbpF0, show rbp0 + (-0x40#64) = rbp0 - 0x40#64 by bv_omega,
    show base + 0xf0#64 + BitVec.ofNat 64 7 = base + 0xf7#64 by bv_omega] at hS0
  refine step_bind (hcode 0xf0 7 _ (by decide) (by decide) (by decide)) hS0 (by sep_perm) ?_
  -- 0xf7: mov BYTE [rbp-0x3c], al
  have hS1 := step_mov_mem8_al_uninit (cfg := runCfg) (pc := base + 0xf7#64)
    (disp := (-0x3c#64)) (base := .rbp) (rb := rbF0)
    (bs := [0x88#8, 0x45#8, 0xc4#8])
    (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length] at hS1
  rw [hRbpF0, show rbp0 + (-0x3c#64) = rbp0 - 0x3c#64 by bv_omega,
    show base + 0xf7#64 + BitVec.ofNat 64 3 = base + 0xfa#64 by bv_omega] at hS1
  refine step_bind (hcode 0xf7 3 _ (by decide) (by decide) (by decide)) hS1 (by sep_perm) ?_
  -- 0xfa: lea rsi, [rbp-0x40]
  have hS2 := step_lea_baseDisp (cfg := runCfg) (pc := base + 0xfa#64)
    (disp := (-0x40#64)) (dst := .rsi) (base := .rbp) (rb := rbF0)
    (bs := [0x48#8, 0x8d#8, 0x75#8, 0xc0#8])
    (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length] at hS2; rw [hRbpF0, show rbp0 + (-0x40#64) = rbp0 - 0x40#64 by bv_omega,
    show base + 0xfa#64 + BitVec.ofNat 64 4 = base + 0xfe#64 by bv_omega] at hS2
  refine step_bind (hcode 0xfa 4 _ (by decide) (by decide) (by decide)) hS2 (by sep_perm) ?_
  let rb1 := rbF0.writeReg64 .rsi (rbp0 - 0x40#64)
  -- 0xfe: mov rdi, [rbp-0x48]
  have hS3 := step_mov_reg64_mem64 (cfg := runCfg) (pc := base + 0xfe#64)
    (disp := (-0x48#64)) (dst := .rdi) (base := .rbp) (rb := rb1) (q := .full) (v := dataPtr)
    (bs := [0x48#8, 0x8b#8, 0x7d#8, 0xb8#8])
    (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length] at hS3
  have hRbp1 : rb1.readReg64 .rbp = rbp0 := by
    simp [rb1, hRbpF0, rbp0, rsp0, readReg64_writeReg64_of_ne]
  rw [hRbp1, show rbp0 + (-0x48#64) = rbp0 - 0x48#64 by bv_omega,
    show base + 0xfe#64 + BitVec.ofNat 64 4 = base + 0x102#64 by bv_omega] at hS3
  refine step_bind (hcode 0xfe 4 _ (by decide) (by decide) (by decide)) hS3 (by sep_perm) ?_
  let rb2 := rb1.writeReg64 .rdi dataPtr
  -- 0x102: mov rax, [rbp-0x50]
  have hS4 := step_mov_reg64_mem64 (cfg := runCfg) (pc := base + 0x102#64)
    (disp := (-0x50#64)) (dst := .rax) (base := .rbp) (rb := rb2) (q := .full) (v := vtablePtr)
    (bs := [0x48#8, 0x8b#8, 0x45#8, 0xb0#8])
    (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length] at hS4
  have hRbp2 : rb2.readReg64 .rbp = rbp0 := by simp [rb2, hRbp1, readReg64_writeReg64_of_ne]
  rw [hRbp2, show rbp0 + (-0x50#64) = rbp0 - 0x50#64 by bv_omega,
    show base + 0x102#64 + BitVec.ofNat 64 4 = base + 0x106#64 by bv_omega] at hS4
  refine step_bind (hcode 0x102 4 _ (by decide) (by decide) (by decide)) hS4 (by sep_perm) ?_
  let rb3 := rb2.writeReg64 .rax vtablePtr
  -- 0x106: call QWORD PTR [rax+0x20]
  have hRsp3 : rb3.readReg64 .rsp = rsp0 - 104#64 := by
    simp [rb3, rb2, rb1, hRspF0, rsp0, readReg64_writeReg64_of_ne]
  have hRbp3 : rb3.readReg64 .rbp = rbp0 := by simp [rb3, hRbp2, readReg64_writeReg64_of_ne]
  have hRbx3 : rb3.readReg64 .rbx = oncePtr := by
    simp [rb3, rb2, rb1, hRbxF0, readReg64_writeReg64_of_ne]
  have hRdi3 : rb3.readReg64 .rdi = dataPtr := by
    simp [rb3, rb2, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]
  have hRax3 : rb3.readReg64 .rax = vtablePtr := by simp [rb3, readReg64_writeReg64_self]
  have hDf3 : rb3.rflags.df = false := by simp [rb3, rb2, rb1, hDfF0, X86Regs.writeReg64]
  have hAlign3 : X86.rspAligned16 (rb3.readReg64 .rsp) := by
    rw [hRsp3]; dsimp only [rsp0]; unfold X86.rspAligned16 at hAlign0 ⊢; bv_omega
  have hRspGe3 : 8 ≤ (rb3.readReg64 .rsp).toNat := by
    rw [hRsp3, bv64_toNat_sub_of_le (by dsimp only [rsp0] at *; omega)]; dsimp only [rsp0] at *; omega
  have hCall := step_call_mem64_w5 (runCfg := runCfg) (pc := base + 0x106#64)
    (m := baseDispAddr .rax 0x20#64) (bs := [0xff#8, 0x50#8, 0x20#8])
    (ctx := ctx) (rb := rb3) (cap := cap - 104)
    (slotAddr := vtablePtr + 0x20#64) (targetAddr := closureAddr) (qSlot := .discarded)
    (hNoExt _) (by decide) (by decide) (by decide)
    (fun s hrb _ => by
      have hR : s.regs.get .rax = vtablePtr := by
        have hEq := congrArg (fun r => r.readReg64 .rax) hrb
        exact hEq.trans hRax3
      simp [X86.evalAddr, X86.evalEffectiveOffset, baseDispAddr, CpuState.readReg64, hR])
    rsp_not_in_sysv6Cc_argLocs hAlign3 hRspGe3 hDf3 (by dsimp only; omega) hClosure
  simp only [List.length] at hCall
  rw [hRsp3, show base + 0x106#64 + BitVec.ofNat 64 3 = base + 0x109#64 by bv_omega,
    Helpers.readCallConvArgs_sysv6, hRdi3] at hCall
  have hCtxVtable : ctx ⊢ (ctx ∗ X86.ptsToU64 (vtablePtr + 0x20#64) .discarded closureAddr) :=
    X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup ctx)) (X86.sepConj_mono_right ctx hVtable)
  have hCodeCall := hcode 0x106 3 [0xff#8, 0x50#8, 0x20#8] (by decide) (by decide) (by decide)
  have hPreCall :
      (X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗
        X86.regsOwn rb3 ∗
        X86.retSlot rsp0 retAddr ∗
        X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
        X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r15) ∗
        X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .r14) ∗
        X86.ptsToU64 (rsp0 - 32#64) .full (rb0.readReg64 .r13) ∗
        X86.ptsToU64 (rsp0 - 40#64) .full (rb0.readReg64 .r12) ∗
        X86.ptsToU64 (rsp0 - 48#64) .full (rb0.readReg64 .rbx) ∗
        X86.ptsToUninit (rbp0 - 0x60#64) 16 ∗
        X86.ptsToU64 (rbp0 - 0x50#64) .full vtablePtr ∗
        X86.ptsToU64 (rbp0 - 0x48#64) .full dataPtr ∗
        X86.ptsToU32 (rbp0 - 0x40#64) .full 0#32 ∗
        X86.ptsTo (rbp0 - 0x3c#64) .full [rbF0.readReg8 .al] ∗
        X86.ptsToUninit (rbp0 - 0x3b#64) 19 ∗
        X86.stackBytes (rsp0 - 104#64) (cap - 104) ∗
        X86.ptsToU32 oncePtr .full 1#32 ∗ P) ⊢
      ((X86.codeAt (base + 0x106#64) [0xff#8, 0x50#8, 0x20#8] ∗ ctx ∗ tlsRes tls ∗
        x86V4Arch.ditInv .erased ∗ X86.regsOwn rb3 ∗
        X86.ptsToU64 (vtablePtr + 0x20#64) .discarded closureAddr ∗
        X86.stackBytes (rsp0 - 104#64) (cap - 104) ∗ (⌜dataPtr = dataPtr⌝ ∗ P)) ∗
       (X86.codeAt base slice ∗
        X86.retSlot rsp0 retAddr ∗
        X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
        X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r15) ∗
        X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .r14) ∗
        X86.ptsToU64 (rsp0 - 32#64) .full (rb0.readReg64 .r13) ∗
        X86.ptsToU64 (rsp0 - 40#64) .full (rb0.readReg64 .r12) ∗
        X86.ptsToU64 (rsp0 - 48#64) .full (rb0.readReg64 .rbx) ∗
        X86.ptsToUninit (rbp0 - 0x60#64) 16 ∗
        X86.ptsToU64 (rbp0 - 0x50#64) .full vtablePtr ∗
        X86.ptsToU64 (rbp0 - 0x48#64) .full dataPtr ∗
        X86.ptsToU32 (rbp0 - 0x40#64) .full 0#32 ∗
        X86.ptsTo (rbp0 - 0x3c#64) .full [rbF0.readReg8 .al] ∗
        X86.ptsToUninit (rbp0 - 0x3b#64) 19 ∗
        X86.ptsToU32 oncePtr .full 1#32)) := by
    have hCodeDup : X86.codeAt base slice ⊢
        (X86.codeAt base slice ∗ X86.codeAt (base + 0x106#64) [0xff#8, 0x50#8, 0x20#8]) :=
      X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup _)) (X86.sepConj_mono_right _ hCodeCall)
    have hDit : (X86.emp : X86.SepProp) ⊢ x86V4Arch.ditInv .erased := X86.Entails.rfl
    refine X86.Entails.trans (X86.sepConj_mono_left _ hCodeDup) ?_
    refine X86.Entails.trans (by sep_perm : _ ⊢ (ctx ∗ _)) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ hCtxVtable) ?_
    refine X86.Entails.trans (by sep_perm : _ ⊢ (P ∗ _)) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.pure_sepConj_intro_left (rfl : dataPtr = dataPtr) X86.Entails.rfl)) ?_
    change _ ⊢ ((_ ∗ _ ∗ _ ∗ X86.emp ∗ _) ∗ _)
    rw [X86.emp_sepConj]
    sep_perm
  refine step_call_bind_frame_w5 (nextPc := base + 0x109#64) (X86.Entails.trans (by sep_perm) hPreCall) hCall fun rb4 => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜rb4.readReg64 .rsp = rsp0 - 104#64 ∧
    SysvPreserved sysv6Cc (rb3.writeReg64 .rsp (rsp0 - 104#64 - 8#64)) rb4⌝ ∗ _)) ?_
  refine X86.Reaches.pure_left fun ⟨hRsp4, hPres4⟩ => ?_
  have hRbp4 : rb4.readReg64 .rbp = rbp0 := by
    have h := hPres4.2.2 (.gpr .rbp) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
    simp only [x86LocEnv] at h
    rw [readReg64_writeReg64_of_ne _ (by decide), hRbp3] at h
    injection h
  have hRbx4 : rb4.readReg64 .rbx = oncePtr := by
    have h := hPres4.2.2 (.gpr .rbx) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
    simp only [x86LocEnv] at h
    rw [readReg64_writeReg64_of_ne _ (by decide), hRbx3] at h
    injection h
  have hDf4 : rb4.rflags.df = false := by
    have h := hPres4.2.1
    simpa [X86Regs.writeReg64, hDf3] using h
  -- 0x109: mov eax, DWORD [rbp-0x40]  (= 0#32)
  have hS5 := step_mov_reg32_mem32_w5 (cfg := runCfg) (pc := base + 0x109#64)
    (disp := (-0x40#64)) (dst := .rax) (base := .rbp) (rb := rb4) (dq := .full) (v := 0#32)
    (bs := [0x8b#8, 0x45#8, 0xc0#8])
    (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length] at hS5
  rw [hRbp4, show rbp0 + (-0x40#64) = rbp0 - 0x40#64 by bv_omega,
    show base + 0x109#64 + BitVec.ofNat 64 3 = base + 0x10c#64 by bv_omega] at hS5
  refine step_bind (hcode 0x109 3 _ (by decide) (by decide) (by decide)) hS5 (by sep_perm) ?_
  let rb5 := rb4.writeReg64 .rax ((0#32 : BitVec 32).zeroExtend 64)
  -- 0x10c: xchg DWORD [rbx], eax  ([oncePtr] := 0#32, eax := 1#32)
  have hS6 := step_xchg_mem32_reg32 (cfg := runCfg) (pc := base + 0x10c#64)
    (disp := 0#64) (base := .rbx) (r := .rax) (rb := rb5) (oldVal := 1#32)
    (bs := [0x87#8, 0x03#8])
    (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length] at hS6
  have hRbx5 : rb5.readReg64 .rbx = oncePtr := by simp [rb5, hRbx4, readReg64_writeReg64_of_ne]
  have hRax5 : (rb5.readReg64 .rax).truncate 32 = 0#32 := by
    simp [rb5, readReg64_writeReg64_self]
  rw [hRbx5, BitVec.add_zero, hRax5,
    show base + 0x10c#64 + BitVec.ofNat 64 2 = base + 0x10e#64 by bv_omega] at hS6
  refine step_bind (hcode 0x10c 2 _ (by decide) (by decide) (by decide)) hS6 (by sep_perm) ?_
  let rb6 := rb5.writeReg64 .rax ((1#32 : BitVec 32).zeroExtend 64)
  -- 0x10e: test al, 0x4  (1 &&& 4 = 0, ZF = true)
  have hS7 := step_test_reg8_imm (cfg := runCfg) (pc := base + 0x10e#64)
    (imm := 4#64) (r := .al) (rb := rb6)
    (bs := [0xa8#8, 0x04#8])
    (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length] at hS7
  rw [show base + 0x10e#64 + BitVec.ofNat 64 2 = base + 0x110#64 by bv_omega] at hS7
  refine step_bind_exists_pure (hcode 0x10e 2 _ (by decide) (by decide) (by decide))
    hS7 (by sep_perm) fun rb7 hAg7 => ?_
  -- 0x110: je 0x12c (taken!)
  have hAl6 : rb6.readReg8 .al = 1#8 := by
    unfold X86Regs.readReg8; simp [rb6]; rfl
  have hZf7 : rb7.rflags.zf = true := by
    have hZ := (agreeExcept_preserves_zf (by decide : ({ af := true } : RFlagsMask).zf = false) hAg7).symm
    rw [hZ, X86Regs.setRFlags]; simp only [hAl6, computeLogicFlags, opSizeMask]; rfl
  have hS8 := step_jcc_rel (cfg := runCfg) (pc := base + 0x110#64) (disp := 0x1a#64)
    (cc := .e) (rb := rb7) (bs := [0x74#8, 0x1a#8])
    (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only at hS8; simp only [List.length] at hS8; rw [show X86.evalCond .e rb7.rflags = true from by simp [X86.evalCond, hZf7],
    ite_eq_left rfl,
    show base + 0x110#64 + BitVec.ofNat 64 2 + 0x1a#64 = base + 0x12c#64 by bv_omega] at hS8
  refine step_bind (hcode 0x110 2 _ (by decide) (by decide) (by decide)) hS8 (by sep_perm) ?_
  -- 0x12c: add rsp, 0x38
  have hRsp7 : rb7.readReg64 .rsp = rsp0 - 104#64 := by
    have h := (agreeExcept_preserves_reg (by decide : ((0#16 : BitVec 16).getLsbD Reg64.rsp.toNat) = false) hAg7).symm
    simpa [rb6, rb5, hRsp4, readReg64_setRFlags, readReg64_writeReg64_of_ne] using h
  have hDf7 : rb7.rflags.df = false := by
    have h := (agreeExcept_preserves_df hAg7).symm
    simpa [rb6, rb5, hDf4, X86Regs.writeReg64, X86Regs.setRFlags, computeLogicFlags] using h
  have hS9 := step_add_reg64_imm (cfg := runCfg) (pc := base + 0x12c#64) (imm := 0x38#64)
    (r := .rsp) (rb := rb7) (bs := [0x48#8, 0x83#8, 0xc4#8, 0x38#8])
    (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length] at hS9; rw [hRsp7, show rsp0 - 104#64 + 0x38#64 = rsp0 - 48#64 by bv_omega,
    show base + 0x12c#64 + BitVec.ofNat 64 4 = base + 0x130#64 by bv_omega] at hS9
  refine step_bind (hcode 0x12c 4 _ (by decide) (by decide) (by decide)) hS9 (by sep_perm) ?_
  let rb8 := (rb7.writeReg64 .rsp (rsp0 - 48#64)).setRFlags
    (computeAdd .Q64 (rsp0 - 104#64) 0x38#64 false rb7.rflags.df).2
  -- 0x130..0x13a: pop rbx, r12, r13, r14, r15, rbp
  have hPop1 := X86.step_pop_reg64 (cfg := runCfg) (pc := base + 0x130#64) (dst := .rbx)
    (rb := rb8) (q := .full) (v := rb0.readReg64 .rbx) (bs := [0x5b#8])
    (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only at hPop1; simp only [List.length] at hPop1; rw [show rb8.readReg64 .rsp = rsp0 - 48#64 by simp [rb8, readReg64_setRFlags, readReg64_writeReg64_self],
    show base + 0x130#64 + BitVec.ofNat 64 1 = base + 0x131#64 by bv_omega] at hPop1
  refine step_bind (hcode 0x130 1 _ (by decide) (by decide) (by decide)) hPop1 (by sep_perm) ?_
  let rb9 := (rb8.writeReg64 .rsp (rsp0 - 48#64 + 8#64)).writeReg64 .rbx (rb0.readReg64 .rbx)
  have hPop2 := X86.step_pop_reg64 (cfg := runCfg) (pc := base + 0x131#64) (dst := .r12)
    (rb := rb9) (q := .full) (v := rb0.readReg64 .r12) (bs := [0x41#8, 0x5c#8])
    (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only at hPop2; simp only [List.length] at hPop2; rw [show rb9.readReg64 .rsp = rsp0 - 40#64 by simp [rb9, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]; bv_omega,
    show base + 0x131#64 + BitVec.ofNat 64 2 = base + 0x133#64 by bv_omega] at hPop2
  refine step_bind (hcode 0x131 2 _ (by decide) (by decide) (by decide)) hPop2 (by sep_perm) ?_
  let rb10 := (rb9.writeReg64 .rsp (rsp0 - 40#64 + 8#64)).writeReg64 .r12 (rb0.readReg64 .r12)
  have hPop3 := X86.step_pop_reg64 (cfg := runCfg) (pc := base + 0x133#64) (dst := .r13)
    (rb := rb10) (q := .full) (v := rb0.readReg64 .r13) (bs := [0x41#8, 0x5d#8])
    (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only at hPop3; simp only [List.length] at hPop3; rw [show rb10.readReg64 .rsp = rsp0 - 32#64 by simp [rb10, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]; bv_omega,
    show base + 0x133#64 + BitVec.ofNat 64 2 = base + 0x135#64 by bv_omega] at hPop3
  refine step_bind (hcode 0x133 2 _ (by decide) (by decide) (by decide)) hPop3 (by sep_perm) ?_
  let rb11 := (rb10.writeReg64 .rsp (rsp0 - 32#64 + 8#64)).writeReg64 .r13 (rb0.readReg64 .r13)
  have hPop4 := X86.step_pop_reg64 (cfg := runCfg) (pc := base + 0x135#64) (dst := .r14)
    (rb := rb11) (q := .full) (v := rb0.readReg64 .r14) (bs := [0x41#8, 0x5e#8])
    (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only at hPop4; simp only [List.length] at hPop4; rw [show rb11.readReg64 .rsp = rsp0 - 24#64 by simp [rb11, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]; bv_omega,
    show base + 0x135#64 + BitVec.ofNat 64 2 = base + 0x137#64 by bv_omega] at hPop4
  refine step_bind (hcode 0x135 2 _ (by decide) (by decide) (by decide)) hPop4 (by sep_perm) ?_
  let rb12 := (rb11.writeReg64 .rsp (rsp0 - 24#64 + 8#64)).writeReg64 .r14 (rb0.readReg64 .r14)
  have hPop5 := X86.step_pop_reg64 (cfg := runCfg) (pc := base + 0x137#64) (dst := .r15)
    (rb := rb12) (q := .full) (v := rb0.readReg64 .r15) (bs := [0x41#8, 0x5f#8])
    (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only at hPop5; simp only [List.length] at hPop5; rw [show rb12.readReg64 .rsp = rsp0 - 16#64 by simp [rb12, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]; bv_omega,
    show base + 0x137#64 + BitVec.ofNat 64 2 = base + 0x139#64 by bv_omega] at hPop5
  refine step_bind (hcode 0x137 2 _ (by decide) (by decide) (by decide)) hPop5 (by sep_perm) ?_
  let rb13 := (rb12.writeReg64 .rsp (rsp0 - 16#64 + 8#64)).writeReg64 .r15 (rb0.readReg64 .r15)
  have hPop6 := X86.step_pop_reg64 (cfg := runCfg) (pc := base + 0x139#64) (dst := .rbp)
    (rb := rb13) (q := .full) (v := rb0.readReg64 .rbp) (bs := [0x5d#8])
    (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only at hPop6; simp only [List.length] at hPop6; rw [show rb13.readReg64 .rsp = rsp0 - 8#64 by simp [rb13, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]; bv_omega,
    show base + 0x139#64 + BitVec.ofNat 64 1 = base + 0x13a#64 by bv_omega] at hPop6
  refine step_bind (hcode 0x139 1 _ (by decide) (by decide) (by decide)) hPop6 (by sep_perm) ?_
  let rb14 := (rb13.writeReg64 .rsp (rsp0 - 8#64 + 8#64)).writeReg64 .rbp (rb0.readReg64 .rbp)
  -- Convert frame slots back to `stackBytes rsp0 cap` via bupd before `ret`
  have hFrameBupd :
      (X86.ptsToUninit (rbp0 - 0x60#64) 16 ∗
       X86.ptsToU64 (rbp0 - 0x50#64) .full vtablePtr ∗
       X86.ptsToU64 (rbp0 - 0x48#64) .full dataPtr ∗
       X86.ptsToU32 (rbp0 - 0x40#64) .full 0#32 ∗
       X86.ptsTo (rbp0 - 0x3c#64) .full [rbF0.readReg8 .al] ∗
       X86.ptsToUninit (rbp0 - 0x3b#64) 19 ∗
       X86.ptsToU64 (rsp0 - 48#64) .full (rb0.readReg64 .rbx) ∗
       X86.ptsToU64 (rsp0 - 40#64) .full (rb0.readReg64 .r12) ∗
       X86.ptsToU64 (rsp0 - 32#64) .full (rb0.readReg64 .r13) ∗
       X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .r14) ∗
       X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r15) ∗
       X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
       X86.stackBytes (rsp0 - 104#64) (cap - 104)) ⊢
      |==> X86.stackBytes rsp0 cap := by
    have h50 := ptsToU64_to_uninit (rbp0 - 0x50#64) vtablePtr
    have h48 := ptsToU64_to_uninit (rbp0 - 0x48#64) dataPtr
    have h40 := ptsToU32_to_uninit (rbp0 - 0x40#64) 0#32
    have h3c : X86.ptsTo (rbp0 - 0x3c#64) .full [rbF0.readReg8 .al] ⊢
        |==> X86.ptsToUninit (rbp0 - 0x3c#64) 1 :=
      X86.ptsTo_to_uninit (rbp0 - 0x3c#64) [rbF0.readReg8 .al]
    have hS48 := ptsToU64_to_uninit (rsp0 - 48#64) (rb0.readReg64 .rbx)
    have hS40 := ptsToU64_to_uninit (rsp0 - 40#64) (rb0.readReg64 .r12)
    have hS32 := ptsToU64_to_uninit (rsp0 - 32#64) (rb0.readReg64 .r13)
    have hS24 := ptsToU64_to_uninit (rsp0 - 24#64) (rb0.readReg64 .r14)
    have hS16 := ptsToU64_to_uninit (rsp0 - 16#64) (rb0.readReg64 .r15)
    have hS8 := ptsToU64_to_uninit (rsp0 - 8#64) (rb0.readReg64 .rbp)
    have hB2 : (X86.ptsToU64 (rsp0 - 48#64) .full (rb0.readReg64 .rbx) ∗
        X86.ptsToU64 (rsp0 - 40#64) .full (rb0.readReg64 .r12) ∗
        X86.ptsToU64 (rsp0 - 32#64) .full (rb0.readReg64 .r13) ∗
        X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .r14) ∗
        X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r15) ∗
        X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp)) ⊢
        |==> (X86.ptsToUninit (rsp0 - 48#64) 8 ∗
              X86.ptsToUninit (rsp0 - 40#64) 8 ∗
              X86.ptsToUninit (rsp0 - 32#64) 8 ∗
              X86.ptsToUninit (rsp0 - 24#64) 8 ∗
              X86.ptsToUninit (rsp0 - 16#64) 8 ∗
              X86.ptsToUninit (rsp0 - 8#64) 8) :=
      X86.Entails.trans (X86.sepConj_mono hS48
        (X86.Entails.trans (X86.sepConj_mono hS40
          (X86.Entails.trans (X86.sepConj_mono hS32
            (X86.Entails.trans (X86.sepConj_mono hS24
              (X86.Entails.trans (X86.sepConj_mono hS16 hS8) (X86.bupd_sepConj _ _)))
              (X86.bupd_sepConj _ _)))
            (X86.bupd_sepConj _ _)))
          (X86.bupd_sepConj _ _))) (X86.bupd_sepConj _ _)
    have hB1 : (X86.ptsToU64 (rbp0 - 0x50#64) .full vtablePtr ∗
        X86.ptsToU64 (rbp0 - 0x48#64) .full dataPtr ∗
        X86.ptsToU32 (rbp0 - 0x40#64) .full 0#32 ∗
        X86.ptsTo (rbp0 - 0x3c#64) .full [rbF0.readReg8 .al]) ⊢
        |==> (X86.ptsToUninit (rbp0 - 0x50#64) 8 ∗
              X86.ptsToUninit (rbp0 - 0x48#64) 8 ∗
              X86.ptsToUninit (rbp0 - 0x40#64) 4 ∗
              X86.ptsToUninit (rbp0 - 0x3c#64) 1) := by
      refine X86.Entails.trans (X86.sepConj_mono h50
        (X86.Entails.trans (X86.sepConj_mono h48
          (X86.Entails.trans (X86.sepConj_mono h40 h3c) (X86.bupd_sepConj _ _)))
          (X86.bupd_sepConj _ _))) (X86.bupd_sepConj _ _)
    have hBall := X86.Entails.trans (X86.sepConj_mono hB1 hB2) (X86.bupd_sepConj _ _)
    refine X86.Entails.trans (by sep_perm : _ ⊢
      (((X86.ptsToU64 (rbp0 - 0x50#64) .full vtablePtr ∗
        X86.ptsToU64 (rbp0 - 0x48#64) .full dataPtr ∗
        X86.ptsToU32 (rbp0 - 0x40#64) .full 0#32 ∗
        X86.ptsTo (rbp0 - 0x3c#64) .full [rbF0.readReg8 .al]) ∗
        (X86.ptsToU64 (rsp0 - 48#64) .full (rb0.readReg64 .rbx) ∗
        X86.ptsToU64 (rsp0 - 40#64) .full (rb0.readReg64 .r12) ∗
        X86.ptsToU64 (rsp0 - 32#64) .full (rb0.readReg64 .r13) ∗
        X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .r14) ∗
        X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r15) ∗
        X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp))) ∗ _)) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ hBall) ?_
    refine X86.Entails.trans (X86.bupd_frame_r _ _) ?_
    refine X86.bupd_mono ?_
    -- Join all 104 bytes `[rsp0 - 104 .. rsp0)`
    have hJ1 : (X86.ptsToUninit (rbp0 - 0x60#64) 16 ∗ X86.ptsToUninit (rbp0 - 0x50#64) 8) ⊢
        X86.ptsToUninit (rbp0 - 0x60#64) 24 := by
      simpa [show rbp0 - 0x60#64 + BitVec.ofNat 64 16 = rbp0 - 0x50#64 by bv_omega]
        using uninit_join (a := rbp0 - 0x60#64) (n := 16) (m := 8) (by decide)
    have hJ2 : (X86.ptsToUninit (rbp0 - 0x60#64) 24 ∗ X86.ptsToUninit (rbp0 - 0x48#64) 8) ⊢
        X86.ptsToUninit (rbp0 - 0x60#64) 32 := by
      simpa [show rbp0 - 0x60#64 + BitVec.ofNat 64 24 = rbp0 - 0x48#64 by bv_omega]
        using uninit_join (a := rbp0 - 0x60#64) (n := 24) (m := 8) (by decide)
    have hJ3 : (X86.ptsToUninit (rbp0 - 0x60#64) 32 ∗ X86.ptsToUninit (rbp0 - 0x40#64) 4) ⊢
        X86.ptsToUninit (rbp0 - 0x60#64) 36 := by
      simpa [show rbp0 - 0x60#64 + BitVec.ofNat 64 32 = rbp0 - 0x40#64 by bv_omega]
        using uninit_join (a := rbp0 - 0x60#64) (n := 32) (m := 4) (by decide)
    have hJ4 : (X86.ptsToUninit (rbp0 - 0x60#64) 36 ∗ X86.ptsToUninit (rbp0 - 0x3c#64) 1) ⊢
        X86.ptsToUninit (rbp0 - 0x60#64) 37 := by
      simpa [show rbp0 - 0x60#64 + BitVec.ofNat 64 36 = rbp0 - 0x3c#64 by bv_omega]
        using uninit_join (a := rbp0 - 0x60#64) (n := 36) (m := 1) (by decide)
    have hJ5 : (X86.ptsToUninit (rbp0 - 0x60#64) 37 ∗ X86.ptsToUninit (rbp0 - 0x3b#64) 19) ⊢
        X86.ptsToUninit (rsp0 - 104#64) 56 := by
      have h := uninit_join (a := rbp0 - 0x60#64) (n := 37) (m := 19) (by decide)
      rw [show rbp0 - 0x60#64 + BitVec.ofNat 64 37 = rbp0 - 0x3b#64 by bv_omega] at h
      have hEq : rbp0 - 0x60#64 = rsp0 - 104#64 := by dsimp only [rbp0]; bv_omega
      rwa [show X86.ptsToUninit (rbp0 - 0x60#64) 56 = X86.ptsToUninit (rsp0 - 104#64) 56 by rw [hEq]] at h
    have hJ6 : (X86.ptsToUninit (rsp0 - 104#64) 56 ∗ X86.ptsToUninit (rsp0 - 48#64) 8) ⊢
        X86.ptsToUninit (rsp0 - 104#64) 64 := by
      simpa [show rsp0 - 104#64 + BitVec.ofNat 64 56 = rsp0 - 48#64 by bv_omega]
        using uninit_join (a := rsp0 - 104#64) (n := 56) (m := 8) (by decide)
    have hJ7 : (X86.ptsToUninit (rsp0 - 104#64) 64 ∗ X86.ptsToUninit (rsp0 - 40#64) 8) ⊢
        X86.ptsToUninit (rsp0 - 104#64) 72 := by
      simpa [show rsp0 - 104#64 + BitVec.ofNat 64 64 = rsp0 - 40#64 by bv_omega]
        using uninit_join (a := rsp0 - 104#64) (n := 64) (m := 8) (by decide)
    have hJ8 : (X86.ptsToUninit (rsp0 - 104#64) 72 ∗ X86.ptsToUninit (rsp0 - 32#64) 8) ⊢
        X86.ptsToUninit (rsp0 - 104#64) 80 := by
      simpa [show rsp0 - 104#64 + BitVec.ofNat 64 72 = rsp0 - 32#64 by bv_omega]
        using uninit_join (a := rsp0 - 104#64) (n := 72) (m := 8) (by decide)
    have hJ9 : (X86.ptsToUninit (rsp0 - 104#64) 80 ∗ X86.ptsToUninit (rsp0 - 24#64) 8) ⊢
        X86.ptsToUninit (rsp0 - 104#64) 88 := by
      simpa [show rsp0 - 104#64 + BitVec.ofNat 64 80 = rsp0 - 24#64 by bv_omega]
        using uninit_join (a := rsp0 - 104#64) (n := 80) (m := 8) (by decide)
    have hJ10 : (X86.ptsToUninit (rsp0 - 104#64) 88 ∗ X86.ptsToUninit (rsp0 - 16#64) 8) ⊢
        X86.ptsToUninit (rsp0 - 104#64) 96 := by
      simpa [show rsp0 - 104#64 + BitVec.ofNat 64 88 = rsp0 - 16#64 by bv_omega]
        using uninit_join (a := rsp0 - 104#64) (n := 88) (m := 8) (by decide)
    have hJ11 : (X86.ptsToUninit (rsp0 - 104#64) 96 ∗ X86.ptsToUninit (rsp0 - 8#64) 8) ⊢
        X86.ptsToUninit (rsp0 - 104#64) 104 := by
      simpa [show rsp0 - 104#64 + BitVec.ofNat 64 96 = rsp0 - 8#64 by bv_omega]
        using uninit_join (a := rsp0 - 104#64) (n := 96) (m := 8) (by decide)
    have hStk : (X86.stackBytes (rsp0 - 104#64) (cap - 104) ∗
        X86.ptsToUninit (rsp0 - 104#64) 104) ⊢ X86.stackBytes rsp0 cap := by
      have h := X86.stackBytes_join_entails (rsp := rsp0) (cap := cap) (frame := 104) (by omega)
        (Nat.le_trans hCapLe (Nat.le_of_lt (BitVec.isLt _)))
      exact X86.Entails.trans (by sep_perm) h
    refine X86.Entails.trans (by sep_perm : _ ⊢ ((X86.ptsToUninit (rbp0 - 0x60#64) 16 ∗ X86.ptsToUninit (rbp0 - 0x50#64) 8) ∗ _)) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ hJ1) ?_
    refine X86.Entails.trans (by sep_perm : _ ⊢ ((X86.ptsToUninit (rbp0 - 0x60#64) 24 ∗ X86.ptsToUninit (rbp0 - 0x48#64) 8) ∗ _)) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ hJ2) ?_
    refine X86.Entails.trans (by sep_perm : _ ⊢ ((X86.ptsToUninit (rbp0 - 0x60#64) 32 ∗ X86.ptsToUninit (rbp0 - 0x40#64) 4) ∗ _)) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ hJ3) ?_
    refine X86.Entails.trans (by sep_perm : _ ⊢ ((X86.ptsToUninit (rbp0 - 0x60#64) 36 ∗ X86.ptsToUninit (rbp0 - 0x3c#64) 1) ∗ _)) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ hJ4) ?_
    refine X86.Entails.trans (by sep_perm : _ ⊢ ((X86.ptsToUninit (rbp0 - 0x60#64) 37 ∗ X86.ptsToUninit (rbp0 - 0x3b#64) 19) ∗ _)) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ hJ5) ?_
    refine X86.Entails.trans (by sep_perm : _ ⊢ ((X86.ptsToUninit (rsp0 - 104#64) 56 ∗ X86.ptsToUninit (rsp0 - 48#64) 8) ∗ _)) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ hJ6) ?_
    refine X86.Entails.trans (by sep_perm : _ ⊢ ((X86.ptsToUninit (rsp0 - 104#64) 64 ∗ X86.ptsToUninit (rsp0 - 40#64) 8) ∗ _)) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ hJ7) ?_
    refine X86.Entails.trans (by sep_perm : _ ⊢ ((X86.ptsToUninit (rsp0 - 104#64) 72 ∗ X86.ptsToUninit (rsp0 - 32#64) 8) ∗ _)) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ hJ8) ?_
    refine X86.Entails.trans (by sep_perm : _ ⊢ ((X86.ptsToUninit (rsp0 - 104#64) 80 ∗ X86.ptsToUninit (rsp0 - 24#64) 8) ∗ _)) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ hJ9) ?_
    refine X86.Entails.trans (by sep_perm : _ ⊢ ((X86.ptsToUninit (rsp0 - 104#64) 88 ∗ X86.ptsToUninit (rsp0 - 16#64) 8) ∗ _)) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ hJ10) ?_
    refine X86.Entails.trans (by sep_perm : _ ⊢ ((X86.ptsToUninit (rsp0 - 104#64) 96 ∗ X86.ptsToUninit (rsp0 - 8#64) 8) ∗ _)) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ hJ11) ?_
    exact X86.Entails.trans (by sep_perm) hStk
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ ((X86.ptsToUninit (rbp0 - 0x60#64) 16 ∗
       X86.ptsToU64 (rbp0 - 0x50#64) .full vtablePtr ∗
       X86.ptsToU64 (rbp0 - 0x48#64) .full dataPtr ∗
       X86.ptsToU32 (rbp0 - 0x40#64) .full 0#32 ∗
       X86.ptsTo (rbp0 - 0x3c#64) .full [rbF0.readReg8 .al] ∗
       X86.ptsToUninit (rbp0 - 0x3b#64) 19 ∗
       X86.ptsToU64 (rsp0 - 48#64) .full (rb0.readReg64 .rbx) ∗
       X86.ptsToU64 (rsp0 - 40#64) .full (rb0.readReg64 .r12) ∗
       X86.ptsToU64 (rsp0 - 32#64) .full (rb0.readReg64 .r13) ∗
       X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .r14) ∗
       X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r15) ∗
       X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
       X86.stackBytes (rsp0 - 104#64) (cap - 104)) ∗ _)) ?_
  refine bupd_step hFrameBupd ?_
  -- 0x13a: ret
  have hRsp14 : rb14.readReg64 .rsp = rsp0 := by
    simp [rb14, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]; bv_omega
  have hRet := X86.step_ret (cfg := runCfg) (pc := base + 0x13a#64) (rb := rb14)
    (retAddr := retAddr) (q := .full) (hNoExt _)
  rw [hRsp14] at hRet
  have hPresOut : SysvPreserved sysv6Cc rb0 (rb14.writeReg64 .rsp (rsp0 + 8#64)) := by
    refine sysvPreserved_of_same_calleeSaved
      (by simp [readReg64_writeReg64_self, rsp0])
      (by simp [rb14, rb13, rb12, rb11, rb10, rb9, rb8, X86Regs.writeReg64, X86Regs.setRFlags,
            computeAdd, hDf7, hDf0])
      (by simp [rb14, rb13, rb12, rb11, rb10, rb9, readReg64_writeReg64_of_ne, readReg64_writeReg64_self])
      (by simp [rb14, readReg64_writeReg64_of_ne, readReg64_writeReg64_self])
      (by simp [rb14, rb13, rb12, rb11, rb10, readReg64_writeReg64_of_ne, readReg64_writeReg64_self])
      (by simp [rb14, rb13, rb12, rb11, readReg64_writeReg64_of_ne, readReg64_writeReg64_self])
      (by simp [rb14, rb13, rb12, readReg64_writeReg64_of_ne, readReg64_writeReg64_self])
      (by simp [rb14, rb13, readReg64_writeReg64_of_ne, readReg64_writeReg64_self])
  have hStepRet := step_with_code (hcode 0x13a 1 _ (by decide) (by decide) (by decide)) hRet
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ ((X86.codeAt base slice ∗ X86.regsOwn rb14 ∗ X86.retSlot rsp0 retAddr) ∗ _)) ?_
  refine X86.Reaches.mono_post (fun pc' => ?_) (X86.Reaches.frame _ hStepRet)
  refine X86.Entails.trans (by sep_perm : _ ⊢ (⌜pc' = retAddr⌝ ∗
    (X86.regsOwn (rb14.writeReg64 .rsp (rsp0 + 8#64)) ∗ X86.ptsToU64 rsp0 .full retAddr ∗
      X86.stackBytes rsp0 cap ∗ X86.ptsToU32 oncePtr .full 0#32 ∗ Q) ∗ _)) ?_
  refine X86.sepConj_mono_right _ (X86.Entails.trans (X86.sepConj_elim_left _ _) ?_)
  refine X86.Entails.trans (X86.pure_sepConj_intro_left hPresOut X86.Entails.rfl) ?_
  change (⌜SysvPreserved sysv6Cc rb0 (rb14.writeReg64 .rsp (rsp0 + 8#64))⌝ ∗
      X86.regsOwn (rb14.writeReg64 .rsp (rsp0 + 8#64)) ∗ X86.retSlot rsp0 retAddr ∗
      X86.stackBytes rsp0 cap ∗ X86.ptsToU32 oncePtr .full 0#32 ∗ Q) ⊢ _
  exact X86.sepExists_intro
    (fun rbOut => ⌜SysvPreserved sysv6Cc rb0 rbOut⌝ ∗ X86.regsOwn rbOut ∗
      X86.retSlot rsp0 retAddr ∗ X86.stackBytes rsp0 cap ∗
      X86.ptsToU32 oncePtr .full 0#32 ∗ Q)
    (rb14.writeReg64 .rsp (rsp0 + 8#64))


end VerifiedLibraries.RustStdX86
