/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.ABI.Contract
public import ProofLib.X86.Object.ObjUnit
public import VerifiedLibraries.MuslRustX86.Generated.MuslRustX86Atoms
public import VerifiedLibraries.MuslRustX86.Proofs.Spec
public import VerifiedLibraries.MuslRustX86.Proofs.MemOps

import ProofLib.X86.Lowering.RulesSimd
import ProofLib.X86.Sep.Tactics
import ProofLib.X86.SymExec.StepShapes
import VerifiedLibraries.MuslRustX86.Proofs.StepHelpers
import VerifiedLibraries.MuslRustX86.Proofs.ExtraStepHelpers
import VerifiedLibraries.MuslRustX86.Proofs.Leaves

/-!
# Verified Signal Leaves, `sigaltstack`, `raise`, and `abort` (`VerifiedLibraries.MuslRustX86.Proofs.Signals`)

Machine-checked x86-64 separation-logic proofs for musl's signal-mask helpers
(`__block_all_sigs`, `__block_app_sigs`, `__restore_sigs`), `__get_handler_set`,
`sigaltstack`, `raise`, and `abort` against `ProofLib.X86.Logic.Core`'s sealed Linux
signal-model syscall rules (`rt_sigprocmask`, `sigaltstack`, `rt_sigaction`, `tkill`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRustX86

open AtomSep (Dfrac)
open X86 X86.ObjLink
open ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open VerifiedLibraries.MuslRustX86.Helpers
open scoped X86.SepNotation

/-! ## 1. Local Step & Bitmask Helpers -/

private theorem reaches_of_roDataAtomLoaded {cfg : RunCfg} {pc : BitVec 64}
    {atom : ObjDataAtom} {pl : LinkPlacement} {P : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (h : ∀ slice : List (BitVec 8),
      dataAtomRealizesSlice atom pl slice = true →
      X86.Reaches cfg pc (X86.ptsTo (pl.atomAddr atom.id) .discarded slice ∗ P) post) :
    X86.Reaches cfg pc (RODataAtomLoaded atom pl ∗ P) post := by
  change X86.Reaches cfg pc ((∃ₛ slice : List (BitVec 8),
    ⌜dataAtomRealizesSlice atom pl slice = true⌝ ∗ X86.ptsTo (pl.atomAddr atom.id) .discarded slice) ∗ P) post
  rw [X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun slice => ?_
  rw [X86.sepConj_assoc]
  exact X86.reaches_pure_elim fun hreal => h slice hreal

private theorem elim_agreeExcept_zero {P Q : X86.SepProp} {rb : X86Regs} :
    (P ∗ (∃ₛ rbF : X86Regs, ⌜X86Regs.agreeExcept 0#16 RFlagsMask.none rb rbF⌝ ∗ regsOwn rbF) ∗ Q) ⊢
      (P ∗ regsOwn rb ∗ Q) :=
  sepConj_mono_right _ (sepConj_mono_left _ (sepExists_elim fun _ =>
    pure_sepConj_elim_left fun hag => by rw [X86Regs.agreeExcept_zero_iff.mp hag]; exact Entails.rfl))

private theorem sysvPreserved_reg {rb rb' : X86Regs} (h : SysvPreserved sysv6Cc rb rb')
    (r : Reg64) (hr : X86Loc.gpr r ∈ sysv6Cc.preservedLocs := by simp [sysv6Cc, mkX86Cc, x86PreservedLocs]) :
    rb'.readReg64 r = rb.readReg64 r := by
  have h1 := h.2.2 (.gpr r) hr
  simp only [x86LocEnv] at h1
  exact eq_of_heq (Val.int.inj h1).2

private theorem reclaim_ptsTo_pre {cfg : RunCfg} {pc addr : BitVec 64} {bs : List (BitVec 8)}
    {P F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hpre : P ⊢ X86.ptsTo addr .full bs ∗ F)
    (hk : X86.Reaches cfg pc (X86.ptsToUninit addr bs.length ∗ F) post) :
    X86.Reaches cfg pc P post :=
  X86.Reaches.bupd_left (X86.Entails.trans hpre
    (X86.Entails.trans (X86.sepConj_mono_left _ (X86.ptsTo_to_uninit addr bs)) (X86.bupd_frame_r _ _))) hk

private theorem le_pow64_of_le32_sig {n : Nat} (h : n ≤ 32) : n ≤ 2 ^ 64 := by omega

private theorem read64_of_ptsToU64_sig {V : Type} [AsmCore.VmMeta V] {m : AsmCore.Mem V} {addr v : BitVec 64}
    (hbytes : ∀ (i : Nat) (hi : i < (AsmCore.leBytes64 v).length),
      m.read8 (addr + BitVec.ofNat 64 i) = (AsmCore.leBytes64 v)[i]'hi) :
    m.read64 addr = v := by
  have hlen : (AsmCore.leBytes64 v).length = 8 := rfl
  have h0 := hbytes 0 (by omega); have h1 := hbytes 1 (by omega)
  have h2 := hbytes 2 (by omega); have h3 := hbytes 3 (by omega)
  have h4 := hbytes 4 (by omega); have h5 := hbytes 5 (by omega)
  have h6 := hbytes 6 (by omega); have h7 := hbytes 7 (by omega)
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

private theorem read32_of_ptsToU32_sig {V : Type} [AsmCore.VmMeta V] {m : AsmCore.Mem V} {addr : BitVec 64} {v : BitVec 32}
    (hbytes : ∀ (i : Nat) (hi : i < (AsmCore.leBytes32 v).length),
      m.read8 (addr + BitVec.ofNat 64 i) = (AsmCore.leBytes32 v)[i]'hi) :
    m.read32 addr = v := by
  have hlen : (AsmCore.leBytes32 v).length = 4 := rfl
  have h0 := hbytes 0 (by omega); have h1 := hbytes 1 (by omega)
  have h2 := hbytes 2 (by omega); have h3 := hbytes 3 (by omega)
  simp only [AsmCore.leBytes32, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2 h3
  unfold AsmCore.Mem.read32
  rw [h0, h1, h2, h3]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h8 : i < 8
  · simp [h8, show i < 32 by omega]
  · by_cases h16 : i < 16
    · have : i - 8 < 8 := by omega
      simp [h8, this, show 8 + (i - 8) = i by omega, show i < 32 by omega]
    · by_cases h24 : i < 24
      · have h1 : ¬ (i - 8 < 8) := by omega
        have h2 : i - 8 - 8 < 8 := by omega
        simp [h8, h1, h2, show 16 + (i - 8 - 8) = i by omega, show i < 32 by omega]
      · have h1 : ¬ (i - 8 < 8) := by omega
        have h2 : ¬ (i - 8 - 8 < 8) := by omega
        have h3 : i - 8 - 8 - 8 < 8 := by omega
        simp [h8, h1, h2, h3, show 24 + (i - 8 - 8 - 8) = i by omega, show i < 32 by omega]

private theorem bv64_and_allones_sig (x : BitVec 64) : x &&& 0xffffffffffffffff#64 = x :=
  BitVec.and_allOnes

private theorem step_cmp_mem64_imm {cfg : RunCfg} {pc disp imm : BitVec 64} {bs : List (BitVec 8)}
    {base : Reg64} {rb : X86Regs} {q : Dfrac} {v : BitVec 64}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .cmp .Q64 (.mem (baseDispAddr base disp)) (.imm imm), bs.length)) :
    let addr := rb.readReg64 base + disp
    let rf' := (computeSub .Q64 v imm false rb.rflags.df).2
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb ∗ ptsToU64 addr q v)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn (rb.setRFlags rf') ∗ ptsToU64 addr q v) := by
  intro addr rf'
  refine Reaches.mono_post (fun _ => elim_agreeExcept_zero)
    (Reaches.step_mem_read (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb.setRFlags rf') (q := q) (memBs := AsmCore.leBytes64 v)
      (ug := 0#16) (uf := RFlagsMask.none)
      hext hpos hle15 hdec fun s hrun hrip hrb hcr hbytes => ?_)
  subst hrb; subst hrip
  have hcr8 : s.mem.canRead addr 8 = true := by simpa [AtomSep.Pure.leBytes64_length] using hcr
  have hv : s.mem.read64 addr = v := read64_of_ptsToU64_sig hbytes
  have hres : X86.execInstPure (.alu .cmp .Q64 (.mem (baseDispAddr base disp)) (.imm imm)) bs.length s =
      EvalResult.pure ((s.setRFlags rf').setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, evalAlu, readOperand, readRmOperand, evalAddr,
      evalEffectiveOffset, baseDispAddr, readOpSize, OpSize.bytes, opSizeMask]
    have hcr8' : s.mem.canRead (s.readReg64 base + disp) 8 = true := hcr8
    have hv' : s.mem.read64 (s.readReg64 base + disp) = v := hv
    simp only [BitVec.add_zero, Bool.false_eq_true, ↓reduceIte, hcr8',
      Bool.not_true, hv', bv64_and_allones_sig]
    rfl
  dsimp only; rw [hres]
  refine ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem step_movsxd_reg64_mem32 {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {dst base : Reg64} {rb : X86Regs} {q : Dfrac} {v : BitVec 32}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.movsxd .Q64 dst (.mem (baseDispAddr base disp)), bs.length)) :
    let addr := rb.readReg64 base + disp
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb ∗ ptsToU32 addr q v)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn (rb.writeReg64 dst (v.signExtend 64)) ∗ ptsToU32 addr q v) := by
  intro addr
  refine Reaches.mono_post (fun _ => elim_agreeExcept_zero)
    (Reaches.step_mem_read (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb.writeReg64 dst (v.signExtend 64)) (q := q) (memBs := AsmCore.leBytes32 v)
      (ug := 0#16) (uf := RFlagsMask.none)
      hext hpos hle15 hdec fun s hrun hrip hrb hcr hbytes => ?_)
  subst hrb; subst hrip
  have hcr4 : s.mem.canRead addr 4 = true := by simpa [AtomSep.Pure.leBytes32_length] using hcr
  have hv : s.mem.read32 addr = v := read32_of_ptsToU32_sig hbytes
  have htr : (v.zeroExtend 64).truncate 32 = v := by bv_omega
  have hres : X86.execInstPure (.movsxd .Q64 dst (.mem (baseDispAddr base disp))) bs.length s =
      EvalResult.pure ((s.writeReg64 dst (v.signExtend 64)).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readRmOperand, evalAddr,
      evalEffectiveOffset, baseDispAddr, readOpSize, OpSize.bytes, CpuState.writeRegSize]
    have hcond : (OpSize.Q64 == OpSize.W16) = false := rfl
    have hcr4' : s.mem.canRead (s.readReg64 base + disp) 4 = true := hcr4
    have hv' : s.mem.read32 (s.readReg64 base + disp) = v := hv
    simp only [hcond, BitVec.add_zero, Bool.false_eq_true, ↓reduceIte, sext64,
      hcr4', Bool.not_true, hv', htr]
  dsimp only; rw [hres]
  refine ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem step_movaps_zero_uninit {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {base : Reg64} {src : XmmReg} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.sseMove128 .movaps (.mem (baseDispAddr base disp)) (.xmm src), bs.length))
    (hzero : rb.readXmm src = 0#128)
    (halign : ((rb.readReg64 base + disp) &&& 0xf#64) = 0#64) :
    let addr := rb.readReg64 base + disp
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb ∗ ptsToUninit addr 16)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn rb ∗ ptsTo addr .full (List.replicate 16 0#8)) := by
  intro addr
  have h := X86.step_sse_store128_aligned_uninit
    (cfg := cfg) (pc := pc) (disp := disp) (bs := bs) (kind := .movaps)
    (base := base) (src := src) (rb := rb) hext hpos hle15 hdec halign
  dsimp only [X86.ptsToU128] at h
  rw [hzero, show AsmCore.leBytes128 0#128 = List.replicate 16 0#8 by decide] at h
  exact h

private theorem readReg8_low_sig {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (r : Reg64) :
    s.readReg8 (Reg8.lowOfReg64 r) = (s.readReg64 r).truncate 8 := by
  cases r <;> rfl

private theorem step_test_reg8low_imm {cfg : RunCfg} {pc imm : BitVec 64} {bs : List (BitVec 8)}
    {r : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.test .B8 (.reg8 (Reg8.lowOfReg64 r)) (.imm imm), bs.length)) :
    let v := (((rb.readReg64 r).truncate 8).zeroExtend 64 &&& (imm &&& opSizeMask .B8)) &&& opSizeMask .B8
    let rf := (computeLogicFlags .B8 v rb.rflags.df).1
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜X86Regs.agreeExcept 0#16 { af := true } (rb.setRFlags rf) rb'⌝ ∗
          regsOwn rb') := by
  intro v rf
  refine Reaches.step_pure hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, evalTest, readRmOperand, readOperand]
  rw [readReg8_low_sig]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 2. Pure Signal Mask Constants & Lemmas -/

public section

/-- Musl's `.rodata.all_mask` 64-bit signal set (`0xffffffffffffffff`). -/
@[expose] def muslAllMaskRaw : BitVec 64 := 0xffffffffffffffff#64

/-- Musl's `.rodata.app_mask` 64-bit signal set (`0xfffffffc7fffffff`, blocking all app signals
    including `SIGABRT` while leaving internal RT signals 32..34 unblocked). -/
@[expose] def muslAppMaskRaw : BitVec 64 := 0xfffffffc7fffffff#64

theorem all_mask_bytes_eq : all_maskAtom.bytes = AsmCore.leBytes64 muslAllMaskRaw := by
  decide +kernel

theorem app_mask_bytes_eq : app_maskAtom.bytes = AsmCore.leBytes64 muslAppMaskRaw := by
  decide +kernel

theorem eval_block_all_mask (mask : BitVec 64) :
    AtomSep.evalRtSigprocmaskUpdate 0#32 mask all_maskAtom.bytes =
      (mask ||| muslAllMaskRaw) &&& ~~~AsmCore.SIG_UNBLOCKABLE_MASK := by
  rw [AtomSep.evalRtSigprocmaskUpdate_block, all_mask_bytes_eq, AtomSep.Pure.word64OfBytesLE_leBytes64]

theorem eval_block_app_mask (mask : BitVec 64) :
    AtomSep.evalRtSigprocmaskUpdate 0#32 mask app_maskAtom.bytes =
      (mask ||| muslAppMaskRaw) &&& ~~~AsmCore.SIG_UNBLOCKABLE_MASK := by
  rw [AtomSep.evalRtSigprocmaskUpdate_block, app_mask_bytes_eq, AtomSep.Pure.word64OfBytesLE_leBytes64]

theorem app_mask_blocks_sigabrt (mask : BitVec 64) :
    (((mask ||| muslAppMaskRaw) &&& ~~~AsmCore.SIG_UNBLOCKABLE_MASK) &&& AsmCore.SIGABRT_MASK) ≠ 0#64 := by
  intro h
  have hb := congrArg (fun x : BitVec 64 => x.getLsbD 5) h
  simp [muslAppMaskRaw, AsmCore.SIG_UNBLOCKABLE_MASK, AsmCore.SIGABRT_MASK] at hb

theorem all_mask_blocks_sigabrt (mask : BitVec 64) :
    (((mask ||| muslAllMaskRaw) &&& ~~~AsmCore.SIG_UNBLOCKABLE_MASK) &&& AsmCore.SIGABRT_MASK) ≠ 0#64 := by
  intro h
  have hb := congrArg (fun x : BitVec 64 => x.getLsbD 5) h
  simp [muslAllMaskRaw, AsmCore.SIG_UNBLOCKABLE_MASK, AsmCore.SIGABRT_MASK] at hb

theorem sigabrt_deliver_of_unblocked {oldMask mask : BitVec 64}
    (hunblk : (oldMask &&& AsmCore.SIGABRT_MASK) = 0#64) :
    (AsmCore.SIGABRT_MASK &&&
      ~~~AtomSep.evalRtSigprocmaskUpdate 2#32 mask (AsmCore.leBytes64 oldMask)) =
      AsmCore.SIGABRT_MASK := by
  rw [AtomSep.evalRtSigprocmaskUpdate_setmask, AtomSep.Pure.word64OfBytesLE_leBytes64]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hb := congrArg (fun x : BitVec 64 => x.getLsbD i) hunblk
  by_cases h5 : i = 5
  · subst h5; simp [AsmCore.SIGABRT_MASK, AsmCore.SIG_UNBLOCKABLE_MASK] at hb ⊢; exact hb
  · have hbit : AsmCore.SIGABRT_MASK.getLsbD i = false := by
      have h : AsmCore.SIGABRT_MASK = 0x20#64 := rfl
      rw [h]
      rcases i with _ | _ | _ | _ | _ | _ | i
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact absurd rfl h5
      · change (32 : Nat).testBit (i + 6) = false
        have hpow : 32 < 2 ^ (i + 6) :=
          Nat.lt_of_lt_of_le (by decide : 32 < 2 ^ 6) (Nat.pow_le_pow_right (by omega) (by omega))
        simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hpow]
    simp [hbit]

theorem sigabrt_unblock_delivers {pend mask : BitVec 64}
    (hpend : pend &&& ~~~AsmCore.SIGABRT_MASK = 0#64) :
    ((pend ||| AsmCore.SIGABRT_MASK) &&&
      ~~~AtomSep.evalRtSigprocmaskUpdate 1#32
        ((mask ||| muslAllMaskRaw) &&& ~~~AsmCore.SIG_UNBLOCKABLE_MASK)
        (AsmCore.leBytes64 0x20#64)) = AsmCore.SIGABRT_MASK := by
  rw [AtomSep.evalRtSigprocmaskUpdate_unblock, AtomSep.Pure.word64OfBytesLE_leBytes64]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hb := congrArg (fun x : BitVec 64 => x.getLsbD i) hpend
  by_cases h5 : i = 5
  · subst h5; simp [muslAllMaskRaw, AsmCore.SIGABRT_MASK, AsmCore.SIG_UNBLOCKABLE_MASK]
  · have hbit : AsmCore.SIGABRT_MASK.getLsbD i = false := by
      have h : AsmCore.SIGABRT_MASK = 0x20#64 := rfl
      rw [h]
      rcases i with _ | _ | _ | _ | _ | _ | i
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact absurd rfl h5
      · change (32 : Nat).testBit (i + 6) = false
        have hpow : 32 < 2 ^ (i + 6) :=
          Nat.lt_of_lt_of_le (by decide : 32 < 2 ^ 6) (Nat.pow_le_pow_right (by omega) (by omega))
        simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hpow]
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hbit, hi,
      decide_true, Bool.not_false, Bool.and_true] at hb
    simp [BitVec.getLsbD_and, BitVec.getLsbD_or, hbit, hb]

/-! ## 3. Placement & Code Bundles -/

/-- Link-placement requirements for the signal leaves (`__block_all_sigs`, `__block_app_sigs`,
    `__restore_sigs`, `__get_handler_set`, `sigaltstack`, `raise`, `abort`). -/
structure MuslRustX86SignalPlacement (pl : LinkPlacement) : Prop where
  allMaskNe : pl.atomAddr all_maskAtomId ≠ 0#64
  appMaskNe : pl.atomAddr app_maskAtomId ≠ 0#64
  handlerSetLim : (pl.atomAddr handler_setAtomId).toNat + 8 ≤ 2 ^ 64
  memcpyAddr : pl.symAddr "memcpy" = pl.atomAddr memcpyAtomId
  memcpyDef : pl.isUndefWeakTarget (.sym "memcpy" false) = false
  syscallRetAddr : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtomId
  syscallRetDef : pl.isUndefWeakTarget (.sym "__syscall_ret" false) = false
  errnoAddr : pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtomId
  errnoDef : pl.isUndefWeakTarget (.sym "___errno_location" false) = false
  blockAllAddr : pl.symAddr "__block_all_sigs" = pl.atomAddr block_all_sigsAtomId
  blockAllDef : pl.isUndefWeakTarget (.sym "__block_all_sigs" false) = false
  blockAppAddr : pl.symAddr "__block_app_sigs" = pl.atomAddr block_app_sigsAtomId
  blockAppDef : pl.isUndefWeakTarget (.sym "__block_app_sigs" false) = false
  restoreSigsAddr : pl.symAddr "__restore_sigs" = pl.atomAddr restore_sigsAtomId
  restoreSigsDef : pl.isUndefWeakTarget (.sym "__restore_sigs" false) = false
  raiseAddr : pl.symAddr "raise" = pl.atomAddr raiseAtomId
  raiseDef : pl.isUndefWeakTarget (.sym "raise" false) = false
  lockAddr : pl.symAddr "__lock" = pl.atomAddr lockAtomId
  lockDef : pl.isUndefWeakTarget (.sym "__lock" false) = false
  libcDef : pl.isUndefWeakTarget (.sym "__libc" false) = false
  abortLockDef : pl.isUndefWeakTarget (.sym "__abort_lock" false) = false

@[expose] def blockAllSigsCodeBundle (pl : LinkPlacement) : X86.SepProp :=
  CodeAtomLoaded block_all_sigsAtom pl ∗ RODataAtomLoaded all_maskAtom pl

@[expose] def blockAppSigsCodeBundle (pl : LinkPlacement) : X86.SepProp :=
  CodeAtomLoaded block_app_sigsAtom pl ∗ RODataAtomLoaded app_maskAtom pl

@[expose] def restoreSigsCodeBundle (pl : LinkPlacement) : X86.SepProp :=
  CodeAtomLoaded restore_sigsAtom pl

@[expose] def getHandlerSetCodeBundle (pl : LinkPlacement) : X86.SepProp :=
  CodeAtomLoaded get_handler_setAtom pl ∗ CodeAtomLoaded memcpyAtom pl

@[expose] def sigaltstackCodeBundle (pl : LinkPlacement) : X86.SepProp :=
  CodeAtomLoaded sigaltstackAtom pl ∗ CodeAtomLoaded syscall_retAtom pl ∗
    CodeAtomLoaded errno_locationAtom pl

@[expose] def raiseCodeBundle (pl : LinkPlacement) : X86.SepProp :=
  CodeAtomLoaded raiseAtom pl ∗ blockAppSigsCodeBundle pl ∗
    CodeAtomLoaded syscall_retAtom pl ∗ restoreSigsCodeBundle pl

@[expose] def abortCodeBundle (pl : LinkPlacement) : X86.SepProp :=
  CodeAtomLoaded abortAtom pl ∗ raiseCodeBundle pl ∗
    blockAllSigsCodeBundle pl ∗ CodeAtomLoaded lockAtom pl

@[expose] def signalCodeBundle (pl : LinkPlacement) : X86.SepProp :=
  abortCodeBundle pl ∗ sigaltstackCodeBundle pl ∗ getHandlerSetCodeBundle pl

/-! ## 4. Signal-Mask Helper Contracts & Proofs -/

/-- Contract for `__block_all_sigs(NULL)`: blocks all blockable signals via `rt_sigprocmask`. -/
@[expose] def blockAllSigsNullFnSpec (mask pend : BitVec 64) : FnSpec where
  cc := sysv6Cc
  stackNeed := 0
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 oldset :: _ =>
          ⌜oldset = 0#64 ∧
            (pend &&& ~~~((mask ||| muslAllMaskRaw) &&& ~~~AsmCore.SIG_UNBLOCKABLE_MASK)) = 0#64⌝ ∗
          X86.sigMaskOwn mask ∗ X86.sigPendingOwn pend
        | _ => ⌜False⌝
      post := fun _ _ =>
        X86.sigMaskOwn ((mask ||| muslAllMaskRaw) &&& ~~~AsmCore.SIG_UNBLOCKABLE_MASK) ∗
        X86.sigPendingOwn pend }

/-- Contract for `__block_all_sigs(oldset)` with non-null uninitialized 8-byte `oldset`. -/
@[expose] def blockAllSigsOldUninitFnSpec (oldset mask pend : BitVec 64) : FnSpec where
  cc := sysv6Cc
  stackNeed := 0
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 a0 :: _ =>
          ⌜a0 = oldset ∧ oldset ≠ 0#64 ∧
            (pend &&& ~~~((mask ||| muslAllMaskRaw) &&& ~~~AsmCore.SIG_UNBLOCKABLE_MASK)) = 0#64⌝ ∗
          X86.sigMaskOwn mask ∗ X86.sigPendingOwn pend ∗ X86.ptsToUninit oldset 8
        | _ => ⌜False⌝
      post := fun _ _ =>
        X86.sigMaskOwn ((mask ||| muslAllMaskRaw) &&& ~~~AsmCore.SIG_UNBLOCKABLE_MASK) ∗
        X86.sigPendingOwn pend ∗ X86.ptsTo oldset .full (AsmCore.leBytes64 mask) }

/-- Contract for `__block_app_sigs(oldset)` with non-null uninitialized 8-byte `oldset`. -/
@[expose] def blockAppSigsOldUninitFnSpec (oldset mask pend : BitVec 64) : FnSpec where
  cc := sysv6Cc
  stackNeed := 0
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 a0 :: _ =>
          ⌜a0 = oldset ∧ oldset ≠ 0#64 ∧
            (pend &&& ~~~((mask ||| muslAppMaskRaw) &&& ~~~AsmCore.SIG_UNBLOCKABLE_MASK)) = 0#64⌝ ∗
          X86.sigMaskOwn mask ∗ X86.sigPendingOwn pend ∗ X86.ptsToUninit oldset 8
        | _ => ⌜False⌝
      post := fun _ _ =>
        X86.sigMaskOwn ((mask ||| muslAppMaskRaw) &&& ~~~AsmCore.SIG_UNBLOCKABLE_MASK) ∗
        X86.sigPendingOwn pend ∗ X86.ptsTo oldset .full (AsmCore.leBytes64 mask) }

/-- Contract for `__restore_sigs(set)` when restoring `setBs` does not unblock a pending signal. -/
@[expose] def restoreSigsFnSpec (setPtr : BitVec 64) (qSet : Dfrac) (setBs : List (BitVec 8))
    (mask pend : BitVec 64) : FnSpec where
  cc := sysv6Cc
  stackNeed := 0
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 a0 :: _ =>
          ⌜a0 = setPtr ∧ setPtr ≠ 0#64 ∧ setBs.length = 8 ∧
            (pend &&& ~~~AtomSep.evalRtSigprocmaskUpdate 2#32 mask setBs) = 0#64⌝ ∗
          X86.sigMaskOwn mask ∗ X86.sigPendingOwn pend ∗ X86.ptsTo setPtr qSet setBs
        | _ => ⌜False⌝
      post := fun _ _ =>
        X86.sigMaskOwn (AtomSep.evalRtSigprocmaskUpdate 2#32 mask setBs) ∗
        X86.sigPendingOwn pend ∗ X86.ptsTo setPtr qSet setBs }

end

private theorem block_sigs_common {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {pl : LinkPlacement} (codeAtom : CodeAtom) (maskAtom : ObjDataAtom)
    {rb : X86Regs} {retAddr : BitVec 64} {cap : Nat} {P Q : X86.SepProp}
    (hlen : codeAtom.bytes.length = 26)
    (hrel : codeAtom.relocs = [{ offset := 0x0c, kind := .pc32, target := .atom maskAtom.id 0, addend := -4 }])
    (hsub00 : (codeAtom.bytes.drop 0).take 3 = [0x48#8, 0x89#8, 0xfa#8])
    (hsub03 : (codeAtom.bytes.drop 3).take 6 = [0x41#8, 0xba#8, 0x08#8, 0x00#8, 0x00#8, 0x00#8])
    (hsub09 : (codeAtom.bytes.drop 9).take 3 = [0x48#8, 0x8d#8, 0x35#8])
    (hsub10 : (codeAtom.bytes.drop 0x10).take 2 = [0x31#8, 0xff#8])
    (hsub12 : (codeAtom.bytes.drop 0x12).take 5 = [0xb8#8, 0x0e#8, 0x00#8, 0x00#8, 0x00#8])
    (hsub17 : (codeAtom.bytes.drop 0x17).take 2 = X86.Reaches.syscallBytes)
    (hsub19 : (codeAtom.bytes.drop 0x19).take 1 = [0xc3#8])
    (hmaskRel : maskAtom.relocs = [])
    (hmaskSz : maskAtom.bytes.length = maskAtom.size)
    (hdf : rb.rflags.df = false)
    (hsys : ∀ (rbS : X86Regs),
      rbS.readReg64 .rax = X86.__NR_rt_sigprocmask →
      rbS.readReg64 .rdi = 0#64 →
      rbS.readReg64 .rsi = pl.atomAddr maskAtom.id →
      rbS.readReg64 .rdx = rb.readReg64 .rdi →
      rbS.readReg64 .r10 = 8#64 →
      rbS.readReg64 .rsp = rb.readReg64 .rsp →
      rbS.rflags.df = false →
      (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], rbS.readReg64 r = rb.readReg64 r) →
      X86.Reaches (pureMemCfg onExit oom onFault) (pl.atomAddr codeAtom.id + 0x17#64)
        (X86.codeAt (pl.atomAddr codeAtom.id + 0x17#64) X86.Reaches.syscallBytes ∗
          X86.regsOwn rbS ∗ X86.ptsTo (pl.atomAddr maskAtom.id) .discarded maskAtom.bytes ∗ P)
        (fun pc' => ⌜pc' = pl.atomAddr codeAtom.id + 0x19#64⌝ ∗
          X86.Reaches.afterSyscallRegsOwn rbS 0#64 ∗ Q)) :
    X86.Reaches (pureMemCfg onExit oom onFault) (pl.atomAddr codeAtom.id)
      (CodeAtomLoaded codeAtom pl ∗ RODataAtomLoaded maskAtom pl ∗
        X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗ P)
      (fun pc' => ⌜pc' = retAddr⌝ ∗
        ∃ₛ rbOut : X86Regs,
          ⌜SysvPreserved sysv6Cc rb rbOut⌝ ∗
          X86.regsOwn rbOut ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          X86.stackBytes (rb.readReg64 .rsp) cap ∗ Q) := by
  let cfg := pureMemCfg onExit oom onFault
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => rfl
  let base := pl.atomAddr codeAtom.id
  let rsp := rb.readReg64 .rsp
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (RODataAtomLoaded maskAtom pl ∗ _)) ?_
  refine reaches_of_roDataAtomLoaded fun maskSlice hmaskReal => ?_
  have hmaskEq : maskSlice = maskAtom.bytes := dataAtomRealizesSlice_noRelocs_eq hmaskReal hmaskRel hmaskSz
  rw [hmaskEq]
  have hb := codeAtomRealizesSlice_bounds hreal
  have hlenS : slice.length = 26 := by rw [hb.1, hlen]
  have hTgt : (base + 0x10#64) + (X86.Obj.word32OfBytesLE slice 0x0c).signExtend 64 = pl.atomAddr maskAtom.id := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x0c, kind := .pc32, target := .atom maskAtom.id 0, addend := -4 })
      (by rw [hrel]; exact List.mem_singleton_self _) (Or.inl rfl)
      (fun r1 hr1 => by rw [hrel] at hr1; rw [List.mem_singleton.mp hr1]; simp)
      rfl 0x10
    dsimp only at h; refine h.trans ?_
    change pl.atomAddr maskAtom.id + 0#64 + 0#64 = _; rw [BitVec.add_zero, BitVec.add_zero]
  obtain ⟨d0, d1, d2, d3, hDBs, hDW⟩ := slice_word32_take4 (slice := slice) (off := 0x0c) (by omega)
  have hno : ∀ (off len : Nat) (sub : List (BitVec 8)),
      off + len ≤ 26 → sliceHasNoReloc codeAtom.relocs off len = true →
      (codeAtom.bytes.drop off).take len = sub →
      X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 off) sub := by
    intro off len sub hle hdisj hsub
    exact codeAt_atom_noReloc_eq hreal hdisj (by omega) hsub
  have hdisjAt : ∀ off len, off + len ≤ 12 ∨ 16 ≤ off → sliceHasNoReloc codeAtom.relocs off len = true := by
    intro off len hor
    rw [hrel]; unfold sliceHasNoReloc
    simp only [List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq,
      relocSpanStart, relocSpanEnd, relocWidth]
    have hng : X86.Obj.RelocKind.pc32.isGotPcRel = false := rfl
    have hntg : (X86.Obj.RelocKind.pc32 == .tlsgd) = false := rfl
    have hntl : (X86.Obj.RelocKind.pc32 == .tlsld) = false := rfl
    have hw : relocWidth X86.Obj.RelocKind.pc32 = 4 := rfl
    simp only [hng, hntg, hntl, hw, Bool.false_eq_true, ↓reduceIte]
    omega
  have hc00 : X86.codeAt base slice ⊢ X86.codeAt base [0x48#8, 0x89#8, 0xfa#8] := by
    have h := hno 0 3 _ (by decide) (hdisjAt 0 3 (by omega)) hsub00; rw [BitVec.add_zero] at h; exact h
  have hc03 := hno 3 6 _ (by decide) (hdisjAt 3 6 (by omega)) hsub03
  have hc09 : X86.codeAt base slice ⊢ X86.codeAt (base + 9#64) [0x48#8, 0x8d#8, 0x35#8, d0, d1, d2, d3] := by
    have h := codeAt_atom_subslice hreal (off := 9) (len := 7) (by omega)
    have hsplit := list_take_split slice 9 3 4
    have hop : (slice.drop 9).take 3 = [0x48#8, 0x8d#8, 0x35#8] := by
      have h1 := codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 9) (len := 3) (hdisjAt 9 3 (by omega))
      rw [h1, hsub09]
    rw [hsplit, hop, hDBs] at h; exact h
  have hc10 := hno 0x10 2 _ (by decide) (hdisjAt 0x10 2 (by omega)) hsub10
  have hc12 := hno 0x12 5 _ (by decide) (hdisjAt 0x12 5 (by omega)) hsub12
  have hc17 := hno 0x17 2 _ (by decide) (hdisjAt 0x17 2 (by omega)) hsub17
  have hc19 := hno 0x19 1 _ (by decide) (hdisjAt 0x19 1 (by omega)) hsub19
  -- 00: mov %rdi, %rdx
  let rb1 := rb.writeReg64 .rdx (rb.readReg64 .rdi)
  refine step_bind hc00 (step_mov64_eq (rb := rb) (rb' := rb1) (dst := .rdx) (src := .rdi)
    (hext _) (by decide) (by decide) (by decide) rfl rfl rfl) (by sep_perm) ?_
  -- 03: mov $8, %r10d
  let rb2 := rb1.writeReg64 .r10 8#64
  refine step_bind hc03 (by
      have h := step_mov_reg32_imm (cfg := cfg) (pc := base + 3#64) (imm := 8#64)
        (bs := [0x41#8, 0xba#8, 0x08#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .r10) (rb := rb1)
        (hext _) (by decide) (by decide) (by decide)
      simpa [rb2, bv64_add_ofNat] using h) (by sep_perm) ?_
  -- 09: lea mask(%rip), %rsi
  let rb3 := rb2.writeReg64 .rsi (pl.atomAddr maskAtom.id)
  refine step_bind hc09 (by
      have h := step_lea_rip (cfg := cfg) (pc := base + 9#64)
        (disp := (X86.Obj.word32OfBytesLE [d0, d1, d2, d3] 0).signExtend 64)
        (bs := [0x48#8, 0x8d#8, 0x35#8, d0, d1, d2, d3]) (dst := .rsi) (rb := rb2)
        (hext _) (by simp) (by simp) (decode_lea_rsi_rip d0 d1 d2 d3)
      dsimp only [List.length_cons, List.length_nil] at h
      rw [hDW, bv64_add_ofNat, hTgt] at h; exact h) (by sep_perm) ?_
  -- 10: xor %edi, %edi
  have hs10 := step_xor_reg32_self (cfg := cfg) (pc := base + 0x10#64)
    (bs := [0x31#8, 0xff#8]) (r := .rdi) (rb := rb3) (hext _) (by decide) (by decide) (by decide)
  refine step_bind_exists_pure hc10 (by simpa [bv64_add_ofNat] using hs10) (by sep_perm)
    fun rb4 hag4 => ?_
  have hreg4 : ∀ r, rb4.readReg64 r = (rb3.writeReg64 .rdi 0#64).readReg64 r := fun r => agreeExcept_af_regs hag4 r
  have hdf4 : rb4.rflags.df = false := by
    have h := agreeExcept_af_df hag4
    change rb4.rflags.df = (computeLogicFlags .D32 0#64 rb3.rflags.df).1.df at h
    unfold computeLogicFlags at h; exact h.trans hdf
  -- 12: mov $0xe, %eax
  let rb5 := rb4.writeReg64 .rax 0x0e#64
  refine step_bind hc12 (by
      have h := step_mov_reg32_imm (cfg := cfg) (pc := base + 0x12#64) (imm := 0x0e#64)
        (bs := [0xb8#8, 0x0e#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .rax) (rb := rb4)
        (hext _) (by decide) (by decide) (by decide)
      simpa [rb5, bv64_add_ofNat] using h) (by sep_perm) ?_
  -- 17: syscall
  have hs17 := hsys rb5 rfl (hreg4 .rdi) (hreg4 .rsi) (hreg4 .rdx) (hreg4 .r10) (hreg4 .rsp) hdf4
    (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hreg4 .rbx
      · exact hreg4 .rbp
      · exact hreg4 .r12
      · exact hreg4 .r13
      · exact hreg4 .r14
      · exact hreg4 .r15)
  refine step_bind hc17 hs17 (by sep_perm) ?_
  rw [X86.sepConj_assoc]
  refine X86.Reaches.exists_in_ctx fun rcx' => X86.Reaches.exists_in_ctx fun r11' => ?_
  let rb6 := X86.Reaches.afterSyscallRegs rb5 rcx' r11' 0#64
  -- 19: ret
  let rbOut := rb6.writeReg64 .rsp (rsp + 8#64)
  have hs19 : X86.Reaches cfg (base + 0x19#64)
      (X86.codeAt (base + 0x19#64) [0xc3#8] ∗ X86.regsOwn rb6 ∗ X86.retSlot rsp retAddr)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ X86.regsOwn rbOut ∗ X86.retSlot rsp retAddr) := by
    have h := step_ret (cfg := cfg) (pc := base + 0x19#64) (retAddr := retAddr) (rb := rb6)
      (q := .full) (hext _)
    have hrsp6 : rb6.readReg64 .rsp = rsp := hreg4 .rsp
    dsimp only [X86.retSlot]; rw [hrsp6] at h; exact h
  refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_)
    (X86.Reaches.frame _ (step_with_code hc19 hs19))
  have hpres : SysvPreserved sysv6Cc rb rbOut :=
    sysvPreserved_of_same_calleeSaved rfl (hdf4.trans hdf.symm)
      (hreg4 .rbx) (hreg4 .rbp) (hreg4 .r12) (hreg4 .r13) (hreg4 .r14) (hreg4 .r15)
  exact finish_fnSpec_post (PostFn := fun _ => Q) hpres (by sep_perm)

public section

/-- Verified `__block_all_sigs(NULL)`. -/
theorem block_all_sigs_null_fnSpecAt {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    (mask pend : BitVec 64) (hAllNe : pl.atomAddr all_maskAtomId ≠ 0#64) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.atomAddr block_all_sigsAtomId)
      (blockAllSigsCodeBundle pl) (blockAllSigsNullFnSpec mask pend) := by
  intro rb retAddr cap _ hdf _
  dsimp only [blockAllSigsNullFnSpec, blockAllSigsCodeBundle]
  rw [readCallConvArgs_sysv6]; dsimp only []
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (⌜rb.readReg64 .rdi = 0#64 ∧
        (pend &&& ~~~((mask ||| muslAllMaskRaw) &&& ~~~AsmCore.SIG_UNBLOCKABLE_MASK)) = 0#64⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun ⟨hnull, hnodeliv⟩ => ?_
  refine X86.Reaches.mono_pre (by
      refine X86.Entails.trans (by sep_perm : _ ⊢ ((CodeAtomLoaded block_all_sigsAtom pl ∗ RODataAtomLoaded all_maskAtom pl ∗
          X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          X86.stackBytes (rb.readReg64 .rsp) cap ∗
          (X86.sigMaskOwn mask ∗ X86.sigPendingOwn pend)) ∗ _)) (X86.sepConj_elim_left _ _)) ?_
  refine block_sigs_common block_all_sigsAtom all_maskAtom
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hdf fun rbS hax hdi hsi hdx hr10 _ _ _ => ?_
  dsimp only [X86Regs.readReg64] at hax hdi hsi hdx hr10 hnull
  have h := X86.Reaches.step_syscall_rt_sigprocmask_set_mask
    (onExit := onExit) (oom := oom) (onFault := onFault)
    (pc := pl.atomAddr block_all_sigsAtom.id + 0x17#64) (rb := rbS)
    (mask := mask) (pend := pend) (qSet := .discarded) (setBs := all_maskAtom.bytes)
    hax (Or.inl (by rw [hdi]; rfl)) (by rw [hsi]; exact hAllNe) (by decide) (by rw [hdx, hnull]) hr10
    (by rw [hdi, show (0#64 : BitVec 64).truncate 32 = 0#32 from rfl, eval_block_all_mask]; exact hnodeliv)
  rw [hdi, hsi, show (0#64 : BitVec 64).truncate 32 = 0#32 from rfl, eval_block_all_mask] at h
  have hpc : pl.atomAddr block_all_sigsAtom.id + 0x17#64 + 2#64 = pl.atomAddr block_all_sigsAtom.id + 0x19#64 := by bv_omega
  rw [hpc] at h
  exact X86.Reaches.conseq (by sep_perm) (fun _ => by
    refine X86.Entails.trans (by sep_perm : _ ⊢ ((⌜_⌝ ∗ X86.Reaches.afterSyscallRegsOwn _ _ ∗ X86.sigMaskOwn _ ∗ X86.sigPendingOwn _) ∗ _))
      (X86.sepConj_elim_left _ _)) h

/-- Verified `__block_all_sigs(oldset)` writing the previous signal mask into uninitialized `oldset`. -/
theorem block_all_sigs_old_uninit_fnSpecAt {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    (oldset mask pend : BitVec 64) (hAllNe : pl.atomAddr all_maskAtomId ≠ 0#64) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.atomAddr block_all_sigsAtomId)
      (blockAllSigsCodeBundle pl) (blockAllSigsOldUninitFnSpec oldset mask pend) := by
  intro rb retAddr cap _ hdf _
  dsimp only [blockAllSigsOldUninitFnSpec, blockAllSigsCodeBundle]
  rw [readCallConvArgs_sysv6]; dsimp only []
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (⌜rb.readReg64 .rdi = oldset ∧ oldset ≠ 0#64 ∧
        (pend &&& ~~~((mask ||| muslAllMaskRaw) &&& ~~~AsmCore.SIG_UNBLOCKABLE_MASK)) = 0#64⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun ⟨holdEq, holdNe, hnodeliv⟩ => ?_
  refine X86.Reaches.mono_pre (by
      refine X86.Entails.trans (by sep_perm : _ ⊢ ((CodeAtomLoaded block_all_sigsAtom pl ∗ RODataAtomLoaded all_maskAtom pl ∗
          X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          X86.stackBytes (rb.readReg64 .rsp) cap ∗
          (X86.sigMaskOwn mask ∗ X86.sigPendingOwn pend ∗ X86.ptsToUninit oldset 8)) ∗ _)) (X86.sepConj_elim_left _ _)) ?_
  refine block_sigs_common block_all_sigsAtom all_maskAtom
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hdf fun rbS hax hdi hsi hdx hr10 _ _ _ => ?_
  dsimp only [X86Regs.readReg64] at hax hdi hsi hdx hr10
  have hdxEq : rbS.regs.get .rdx = oldset := hdx.trans holdEq
  have h := X86.Reaches.step_syscall_rt_sigprocmask_set_mask_old
    (onExit := onExit) (oom := oom) (onFault := onFault)
    (pc := pl.atomAddr block_all_sigsAtom.id + 0x17#64) (rb := rbS)
    (mask := mask) (pend := pend) (qSet := .discarded) (setBs := all_maskAtom.bytes)
    hax (Or.inl (by rw [hdi]; rfl)) (by rw [hsi]; exact hAllNe) (by decide) (by rw [hdxEq]; exact holdNe) hr10
    (by rw [hdi, show (0#64 : BitVec 64).truncate 32 = 0#32 from rfl, eval_block_all_mask]; exact hnodeliv)
  rw [hdi, hsi, hdxEq, show (0#64 : BitVec 64).truncate 32 = 0#32 from rfl, eval_block_all_mask] at h
  have hpc : pl.atomAddr block_all_sigsAtom.id + 0x17#64 + 2#64 = pl.atomAddr block_all_sigsAtom.id + 0x19#64 := by bv_omega
  rw [hpc] at h
  exact X86.Reaches.conseq (by sep_perm) (fun _ => by
    refine X86.Entails.trans (by sep_perm : _ ⊢ ((⌜_⌝ ∗ X86.Reaches.afterSyscallRegsOwn _ _ ∗ X86.sigMaskOwn _ ∗ X86.sigPendingOwn _ ∗ X86.ptsTo oldset .full _) ∗ _))
      (X86.sepConj_elim_left _ _)) h

/-- Verified `__block_app_sigs(oldset)` writing the previous signal mask into uninitialized `oldset`. -/
theorem block_app_sigs_old_uninit_fnSpecAt {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    (oldset mask pend : BitVec 64) (hAppNe : pl.atomAddr app_maskAtomId ≠ 0#64) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.atomAddr block_app_sigsAtomId)
      (blockAppSigsCodeBundle pl) (blockAppSigsOldUninitFnSpec oldset mask pend) := by
  intro rb retAddr cap _ hdf _
  dsimp only [blockAppSigsOldUninitFnSpec, blockAppSigsCodeBundle]
  rw [readCallConvArgs_sysv6]; dsimp only []
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (⌜rb.readReg64 .rdi = oldset ∧ oldset ≠ 0#64 ∧
        (pend &&& ~~~((mask ||| muslAppMaskRaw) &&& ~~~AsmCore.SIG_UNBLOCKABLE_MASK)) = 0#64⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun ⟨holdEq, holdNe, hnodeliv⟩ => ?_
  refine X86.Reaches.mono_pre (by
      refine X86.Entails.trans (by sep_perm : _ ⊢ ((CodeAtomLoaded block_app_sigsAtom pl ∗ RODataAtomLoaded app_maskAtom pl ∗
          X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          X86.stackBytes (rb.readReg64 .rsp) cap ∗
          (X86.sigMaskOwn mask ∗ X86.sigPendingOwn pend ∗ X86.ptsToUninit oldset 8)) ∗ _)) (X86.sepConj_elim_left _ _)) ?_
  refine block_sigs_common block_app_sigsAtom app_maskAtom
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hdf fun rbS hax hdi hsi hdx hr10 _ _ _ => ?_
  dsimp only [X86Regs.readReg64] at hax hdi hsi hdx hr10
  have hdxEq : rbS.regs.get .rdx = oldset := hdx.trans holdEq
  have h := X86.Reaches.step_syscall_rt_sigprocmask_set_mask_old
    (onExit := onExit) (oom := oom) (onFault := onFault)
    (pc := pl.atomAddr block_app_sigsAtom.id + 0x17#64) (rb := rbS)
    (mask := mask) (pend := pend) (qSet := .discarded) (setBs := app_maskAtom.bytes)
    hax (Or.inl (by rw [hdi]; rfl)) (by rw [hsi]; exact hAppNe) (by decide) (by rw [hdxEq]; exact holdNe) hr10
    (by rw [hdi, show (0#64 : BitVec 64).truncate 32 = 0#32 from rfl, eval_block_app_mask]; exact hnodeliv)
  rw [hdi, hsi, hdxEq, show (0#64 : BitVec 64).truncate 32 = 0#32 from rfl, eval_block_app_mask] at h
  have hpc : pl.atomAddr block_app_sigsAtom.id + 0x17#64 + 2#64 = pl.atomAddr block_app_sigsAtom.id + 0x19#64 := by bv_omega
  rw [hpc] at h
  exact X86.Reaches.conseq (by sep_perm) (fun _ => by
    refine X86.Entails.trans (by sep_perm : _ ⊢ ((⌜_⌝ ∗ X86.Reaches.afterSyscallRegsOwn _ _ ∗ X86.sigMaskOwn _ ∗ X86.sigPendingOwn _ ∗ X86.ptsTo oldset .full _) ∗ _))
      (X86.sepConj_elim_left _ _)) h

end

private theorem restore_sigs_to_syscall {cfg : RunCfg} {pl : LinkPlacement}
    {rb : X86Regs} {P : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hprog : cfg.prog = X86.Program.pureMem) (hdf : rb.rflags.df = false)
    (hcont : ∀ (rbS : X86Regs),
      rbS.readReg64 .rax = X86.__NR_rt_sigprocmask →
      rbS.readReg64 .rdi = 2#64 →
      rbS.readReg64 .rsi = rb.readReg64 .rdi →
      rbS.readReg64 .rdx = 0#64 →
      rbS.readReg64 .r10 = 8#64 →
      rbS.readReg64 .rsp = rb.readReg64 .rsp →
      rbS.rflags.df = false →
      (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], rbS.readReg64 r = rb.readReg64 r) →
      X86.Reaches cfg (pl.atomAddr restore_sigsAtomId + 0x15#64)
        (X86.codeAt (pl.atomAddr restore_sigsAtomId) restore_sigsAtom.bytes ∗ X86.regsOwn rbS ∗ P) post) :
    X86.Reaches cfg (pl.atomAddr restore_sigsAtomId)
      (CodeAtomLoaded restore_sigsAtom pl ∗ X86.regsOwn rb ∗ P) post := by
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  let base := pl.atomAddr restore_sigsAtomId
  have hcodeAll : CodeAtomLoaded restore_sigsAtom pl ⊢ X86.codeAt base restore_sigsAtom.bytes :=
    codeAtomLoaded_bytes_noReloc (by decide)
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ hcodeAll) ?_
  have hsub : ∀ off len sub, off + len ≤ 24 → (restore_sigsAtom.bytes.drop off).take len = sub →
      X86.codeAt base restore_sigsAtom.bytes ⊢ X86.codeAt (base + BitVec.ofNat 64 off) sub :=
    fun off len sub hle heq => codeAt_subslice_eq (base := base) (bs := restore_sigsAtom.bytes)
      (off := off) (len := len) (by rw [show restore_sigsAtom.bytes.length = 24 by decide]; exact hle) (by decide) heq
  have hc00 : X86.codeAt base restore_sigsAtom.bytes ⊢ X86.codeAt base [0x48#8, 0x89#8, 0xfe#8] := by
    have h := hsub 0 3 [0x48#8, 0x89#8, 0xfe#8] (by decide) (by decide); rw [BitVec.add_zero] at h; exact h
  have hc03 := hsub 3 6 [0x41#8, 0xba#8, 0x08#8, 0x00#8, 0x00#8, 0x00#8] (by decide) (by decide)
  have hc09 := hsub 9 5 [0xb8#8, 0x0e#8, 0x00#8, 0x00#8, 0x00#8] (by decide) (by decide)
  have hc0e := hsub 0x0e 2 [0x31#8, 0xd2#8] (by decide) (by decide)
  have hc10 := hsub 0x10 5 [0xbf#8, 0x02#8, 0x00#8, 0x00#8, 0x00#8] (by decide) (by decide)
  let rb1 := rb.writeReg64 .rsi (rb.readReg64 .rdi)
  refine step_bind hc00 (step_mov64_eq (rb := rb) (rb' := rb1) (dst := .rsi) (src := .rdi)
    (hext _) (by decide) (by decide) (by decide) rfl rfl rfl) (by sep_perm) ?_
  let rb2 := rb1.writeReg64 .r10 8#64
  refine step_bind hc03 (by
      have h := step_mov_reg32_imm (cfg := cfg) (pc := base + 3#64) (imm := 8#64)
        (bs := [0x41#8, 0xba#8, 0x08#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .r10) (rb := rb1)
        (hext _) (by decide) (by decide) (by decide)
      simpa [rb2, bv64_add_ofNat] using h) (by sep_perm) ?_
  let rb3 := rb2.writeReg64 .rax 0x0e#64
  refine step_bind hc09 (by
      have h := step_mov_reg32_imm (cfg := cfg) (pc := base + 9#64) (imm := 0x0e#64)
        (bs := [0xb8#8, 0x0e#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .rax) (rb := rb2)
        (hext _) (by decide) (by decide) (by decide)
      simpa [rb3, bv64_add_ofNat] using h) (by sep_perm) ?_
  have hs0e := step_xor_reg32_self (cfg := cfg) (pc := base + 0x0e#64)
    (bs := [0x31#8, 0xd2#8]) (r := .rdx) (rb := rb3) (hext _) (by decide) (by decide) (by decide)
  refine step_bind_exists_pure hc0e (by simpa [bv64_add_ofNat] using hs0e) (by sep_perm)
    fun rb4 hag4 => ?_
  have hreg4 : ∀ r, rb4.readReg64 r = (rb3.writeReg64 .rdx 0#64).readReg64 r := fun r => agreeExcept_af_regs hag4 r
  have hdf4 : rb4.rflags.df = false := by
    have h := agreeExcept_af_df hag4
    change rb4.rflags.df = (computeLogicFlags .D32 0#64 rb3.rflags.df).1.df at h
    unfold computeLogicFlags at h; exact h.trans hdf
  let rb5 := rb4.writeReg64 .rdi 2#64
  refine step_bind hc10 (by
      have h := step_mov_reg32_imm (cfg := cfg) (pc := base + 0x10#64) (imm := 2#64)
        (bs := [0xbf#8, 0x02#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .rdi) (rb := rb4)
        (hext _) (by decide) (by decide) (by decide)
      simpa [rb5, bv64_add_ofNat] using h) (by sep_perm) ?_
  exact X86.Reaches.mono_pre (by sep_perm)
    (hcont rb5 (hreg4 .rax) rfl (hreg4 .rsi) (hreg4 .rdx) (hreg4 .r10) (hreg4 .rsp) hdf4
      (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hreg4 .rbx
        · exact hreg4 .rbp
        · exact hreg4 .r12
        · exact hreg4 .r13
        · exact hreg4 .r14
        · exact hreg4 .r15))

public section

/-- Verified `__restore_sigs(set)` returning normally when no pending signal is unblocked. -/
theorem restore_sigs_fnSpecAt {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    (setPtr : BitVec 64) (qSet : Dfrac) (setBs : List (BitVec 8)) (mask pend : BitVec 64) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.atomAddr restore_sigsAtomId)
      (restoreSigsCodeBundle pl) (restoreSigsFnSpec setPtr qSet setBs mask pend) := by
  intro rb retAddr cap _ hdf _
  let cfg := pureMemCfg onExit oom onFault
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => rfl
  let base := pl.atomAddr restore_sigsAtomId
  let rsp := rb.readReg64 .rsp
  dsimp only [restoreSigsFnSpec, restoreSigsCodeBundle]
  rw [readCallConvArgs_sysv6]; dsimp only []
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (⌜rb.readReg64 .rdi = setPtr ∧ setPtr ≠ 0#64 ∧ setBs.length = 8 ∧
        (pend &&& ~~~AtomSep.evalRtSigprocmaskUpdate 2#32 mask setBs) = 0#64⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun ⟨hsetEq, hsetNe, hlen, hnodeliv⟩ => ?_
  refine X86.Reaches.mono_pre (by
      refine X86.Entails.trans (by sep_perm : _ ⊢ ((CodeAtomLoaded restore_sigsAtom pl ∗ X86.regsOwn rb ∗
          (X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗
            X86.sigMaskOwn mask ∗ X86.sigPendingOwn pend ∗ X86.ptsTo setPtr qSet setBs)) ∗ _))
        (X86.sepConj_elim_left _ _)) ?_
  refine restore_sigs_to_syscall rfl hdf fun rbS hax hdi hsi hdx hr10 hrsp hdfS hcal => ?_
  have hc15 : X86.codeAt base restore_sigsAtom.bytes ⊢ X86.codeAt (base + 0x15#64) X86.Reaches.syscallBytes :=
    codeAt_subslice_eq (base := base) (bs := restore_sigsAtom.bytes) (off := 0x15) (len := 2) (by decide) (by decide) (by decide)
  have hc17 : X86.codeAt base restore_sigsAtom.bytes ⊢ X86.codeAt (base + 0x17#64) [0xc3#8] :=
    codeAt_subslice_eq (base := base) (bs := restore_sigsAtom.bytes) (off := 0x17) (len := 1) (by decide) (by decide) (by decide)
  dsimp only [X86Regs.readReg64] at hax hdi hsi hdx hr10
  have hsiEq : rbS.regs.get .rsi = setPtr := hsi.trans hsetEq
  have hs15 := X86.Reaches.step_syscall_rt_sigprocmask_set_mask
    (onExit := onExit) (oom := oom) (onFault := onFault)
    (pc := base + 0x15#64) (rb := rbS) (mask := mask) (pend := pend) (qSet := qSet) (setBs := setBs)
    hax (Or.inr (Or.inr (by rw [hdi]; rfl))) (by rw [hsiEq]; exact hsetNe) hlen hdx hr10
    (by rw [hdi, show (2#64 : BitVec 64).truncate 32 = 2#32 from rfl]; exact hnodeliv)
  rw [hdi, hsiEq, show (2#64 : BitVec 64).truncate 32 = 2#32 from rfl] at hs15
  have hpc : base + 0x15#64 + 2#64 = base + 0x17#64 := by bv_omega
  rw [hpc] at hs15
  refine step_bind hc15 hs15 (by sep_perm) ?_
  rw [X86.sepConj_assoc]
  refine X86.Reaches.exists_in_ctx fun rcx' => X86.Reaches.exists_in_ctx fun r11' => ?_
  let rb6 := X86.Reaches.afterSyscallRegs rbS rcx' r11' 0#64
  let rbOut := rb6.writeReg64 .rsp (rsp + 8#64)
  have hs17 : X86.Reaches cfg (base + 0x17#64)
      (X86.codeAt (base + 0x17#64) [0xc3#8] ∗ X86.regsOwn rb6 ∗ X86.retSlot rsp retAddr)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ X86.regsOwn rbOut ∗ X86.retSlot rsp retAddr) := by
    have h := step_ret (cfg := cfg) (pc := base + 0x17#64) (retAddr := retAddr) (rb := rb6)
      (q := .full) (hext _)
    have hrsp6 : rb6.readReg64 .rsp = rsp := hrsp
    dsimp only [X86.retSlot]; rw [hrsp6] at h; exact h
  refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_)
    (X86.Reaches.frame _ (step_with_code hc17 hs17))
  have hpres : SysvPreserved sysv6Cc rb rbOut :=
    sysvPreserved_of_same_calleeSaved rfl (hdfS.trans hdf.symm)
      (hcal .rbx (by simp)) (hcal .rbp (by simp)) (hcal .r12 (by simp))
      (hcal .r13 (by simp)) (hcal .r14 (by simp)) (hcal .r15 (by simp))
  exact finish_fnSpec_post
    (PostFn := fun _ => X86.sigMaskOwn (AtomSep.evalRtSigprocmaskUpdate 2#32 mask setBs) ∗
      X86.sigPendingOwn pend ∗ X86.ptsTo setPtr qSet setBs) hpres (by sep_perm)

/-- Verified `__restore_sigs(set)` synchronously delivering a pending `SIGABRT` under `SIG_DFL`
    and terminating cleanly with `exitCode = 134#64, signal = some 6`. -/
theorem restore_sigs_deliver_sigabrt_reaches {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    {rb : X86Regs} {acts : BitVec 32 → AsmCore.SigAction} {mask pend setPtr : BitVec 64}
    {qSet qFs : Dfrac} {setBs outBs errBs : List (BitVec 8)}
    {entries : AsmCore.FsPath → Option AsmCore.FsEntry} {post : BitVec 64 → X86.SepProp}
    (hsetEq : rb.readReg64 .rdi = setPtr) (hsetNe : setPtr ≠ 0#64) (hlen : setBs.length = 8)
    (hdf : rb.rflags.df = false)
    (hdeliv : (pend &&& ~~~AtomSep.evalRtSigprocmaskUpdate 2#32 mask setBs) = AsmCore.SIGABRT_MASK)
    (hdfl : (acts AsmCore.LINUX_SIGABRT).handler = AsmCore.SIG_DFL)
    (hexit : ∀ fs : AsmCore.FsState, fs.entries = entries →
      onExit { exitCode := 134#64, signal := some 6, stdout := outBs, stderr := errBs, fs := fs }) :
    X86.Reaches (pureMemCfg onExit oom onFault) (pl.atomAddr restore_sigsAtomId)
      (restoreSigsCodeBundle pl ∗ X86.regsOwn rb ∗ X86.sigActionsOwn acts ∗
        X86.sigMaskOwn mask ∗ X86.sigPendingOwn pend ∗ X86.ptsTo setPtr qSet setBs ∗
        X86.stdoutOwn outBs ∗ X86.stderrOwn errBs ∗ X86.fsOwn qFs entries)
      post := by
  dsimp only [restoreSigsCodeBundle]
  refine X86.Reaches.mono_pre (by sep_perm) ?_
  refine restore_sigs_to_syscall rfl hdf fun rbS hax hdi hsi hdx hr10 _ _ _ => ?_
  have hc15 : X86.codeAt (pl.atomAddr restore_sigsAtomId) restore_sigsAtom.bytes ⊢
      X86.codeAt (pl.atomAddr restore_sigsAtomId + 0x15#64) X86.Reaches.syscallBytes :=
    codeAt_subslice_eq (base := pl.atomAddr restore_sigsAtomId) (bs := restore_sigsAtom.bytes)
      (off := 0x15) (len := 2) (by decide) (by decide) (by decide)
  dsimp only [X86Regs.readReg64] at hax hdi hsi hdx hr10
  have hsiEq : rbS.regs.get .rsi = setPtr := hsi.trans hsetEq
  have hs15 := X86.Reaches.step_syscall_rt_sigprocmask_deliver_sigabrt
    (onExit := onExit) (oom := oom) (onFault := onFault)
    (pc := pl.atomAddr restore_sigsAtomId + 0x15#64) (rb := rbS)
    (acts := acts) (mask := mask) (pend := pend) (qSet := qSet) (qFs := qFs)
    (setBs := setBs) (outBs := outBs) (errBs := errBs) (entries := entries) (post := post)
    hax (Or.inr (Or.inr (by rw [hdi]; rfl))) (by rw [hsiEq]; exact hsetNe) hlen hdx hr10
    (by rw [hdi, show (2#64 : BitVec 64).truncate 32 = 2#32 from rfl]; exact hdeliv) hdfl hexit
  rw [hsiEq] at hs15
  exact X86.Reaches.mono_pre (by
      refine X86.Entails.trans (X86.sepConj_mono_left _ hc15) (by sep_perm)) hs15

/-! ## 5. Verified `__get_handler_set` -/

/-- Contract for `__get_handler_set(dst)`: copies the 8-byte `handler_set` bitmap into `dst`. -/
@[expose] def getHandlerSetFnSpec (handlerSetAddr dst : BitVec 64)
    (qSrc : Dfrac) (srcBs dstOld : List (BitVec 8)) : FnSpec where
  cc := sysv6Cc
  stackNeed := 0
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 a0 :: _ =>
          ⌜a0 = dst ∧ srcBs.length = 8 ∧ dstOld.length = 8 ∧
            dst.toNat + 8 ≤ 2 ^ 64 ∧ handlerSetAddr.toNat + 8 ≤ 2 ^ 64⌝ ∗
          X86.ptsTo dst .full dstOld ∗ X86.ptsTo handlerSetAddr qSrc srcBs
        | _ => ⌜False⌝
      post := fun _ rets =>
        ⌜rets = [.int .w64 dst]⌝ ∗
        X86.ptsTo dst .full srcBs ∗ X86.ptsTo handlerSetAddr qSrc srcBs }

/-- Verified `__get_handler_set(dst)` tail-calling `memcpy(dst, &handler_set, 8)`. -/
theorem get_handler_set_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement}
    (dst : BitVec 64) (qSrc : Dfrac) (srcBs dstOld : List (BitVec 8))
    (hprog : cfg.prog = X86.Program.pureMem)
    (hMemcpyAddr : pl.symAddr "memcpy" = pl.atomAddr memcpyAtomId)
    (hMemcpyDef : pl.isUndefWeakTarget (.sym "memcpy" false) = false) :
    FnSpecAt cfg (pl.atomAddr get_handler_setAtomId)
      (getHandlerSetCodeBundle pl)
      (getHandlerSetFnSpec (pl.atomAddr handler_setAtomId) dst qSrc srcBs dstOld) := by
  intro rb retAddr cap halign hdf hcap
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  let base := pl.atomAddr get_handler_setAtomId
  let rsp := rb.readReg64 .rsp
  dsimp only [getHandlerSetFnSpec, getHandlerSetCodeBundle] at hcap ⊢
  rw [readCallConvArgs_sysv6]; dsimp only []
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (⌜rb.readReg64 .rdi = dst ∧ srcBs.length = 8 ∧ dstOld.length = 8 ∧
        dst.toNat + 8 ≤ 2 ^ 64 ∧ (pl.atomAddr handler_setAtomId).toNat + 8 ≤ 2 ^ 64⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun ⟨hdstEq, hsrcLen, hdstLen, hdstLim, hsrcLim⟩ => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (CodeAtomLoaded get_handler_setAtom pl ∗ _)) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  have hidEq : X86.codeAt (pl.atomAddr get_handler_setAtom.id) slice = X86.codeAt base slice := rfl
  refine X86.Reaches.mono_pre (by rw [hidEq]; exact X86.Entails.rfl) ?_
  have hb := codeAtomRealizesSlice_bounds hreal
  have hlen : slice.length = 17 := hb.1
  have hrelEq : get_handler_setAtom.relocs = [
      { offset := 0x08, kind := .pc32, target := .atom handler_setAtomId 0, addend := -4 },
      { offset := 0x0d, kind := .plt32, target := .sym "memcpy" false, addend := -4 }] := by decide +kernel
  have hTgtHs : (base + 0x0c#64) + (X86.Obj.word32OfBytesLE slice 0x08).signExtend 64 =
      pl.atomAddr handler_setAtomId := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x08, kind := .pc32, target := .atom handler_setAtomId 0, addend := -4 })
      (by rw [hrelEq]; decide) (Or.inl rfl)
      (fun r1 hr1 => by rw [hrelEq] at hr1; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr1; rcases hr1 with rfl | rfl <;> decide)
      rfl 0x0c
    dsimp only at h; refine h.trans ?_
    change pl.atomAddr handler_setAtomId + 0#64 + 0#64 = _; rw [BitVec.add_zero, BitVec.add_zero]
  have hTgtMc : (base + 0x11#64) + (X86.Obj.word32OfBytesLE slice 0x0d).signExtend 64 =
      pl.atomAddr memcpyAtomId := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x0d, kind := .plt32, target := .sym "memcpy" false, addend := -4 })
      (by rw [hrelEq]; decide) (Or.inr rfl)
      (fun r1 hr1 => by rw [hrelEq] at hr1; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr1; rcases hr1 with rfl | rfl <;> decide)
      hMemcpyDef 0x11
    dsimp only at h; refine h.trans ?_
    change pl.symAddr "memcpy" + 0#64 = _; rw [BitVec.add_zero, hMemcpyAddr]
  obtain ⟨h0, h1, h2, h3, hHBs, hHW⟩ := slice_word32_take4 (slice := slice) (off := 0x08) (by omega)
  obtain ⟨m0, m1, m2, m3, hMBs, hMW⟩ := slice_word32_take4 (slice := slice) (off := 0x0d) (by omega)
  have hc00 : X86.codeAt base slice ⊢ X86.codeAt base [0xba#8, 0x08#8, 0x00#8, 0x00#8, 0x00#8] := by
    have h := codeAt_atom_noReloc_eq hreal (off := 0) (len := 5) (sub := [0xba#8, 0x08#8, 0x00#8, 0x00#8, 0x00#8])
      (by decide) (by decide) (by decide)
    rw [BitVec.add_zero] at h; exact h
  have hc05 : X86.codeAt base slice ⊢ X86.codeAt (base + 5#64) [0x48#8, 0x8d#8, 0x35#8, h0, h1, h2, h3] := by
    have h := codeAt_atom_subslice hreal (off := 5) (len := 7) (by decide)
    have hsplit := list_take_split slice 5 3 4
    have hop : (slice.drop 5).take 3 = [0x48#8, 0x8d#8, 0x35#8] := by
      have h1 := codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 5) (len := 3) (by decide)
      have h2 : (get_handler_setAtom.bytes.drop 5).take 3 = [0x48#8, 0x8d#8, 0x35#8] := by decide
      rw [h1, h2]
    rw [hsplit, hop, hHBs] at h; exact h
  have hc0c : X86.codeAt base slice ⊢ X86.codeAt (base + 0x0c#64) [0xe9#8, m0, m1, m2, m3] := by
    have h := codeAt_atom_subslice hreal (off := 0x0c) (len := 5) (by decide)
    have hsplit := list_take_split slice 0x0c 1 4
    have hop : (slice.drop 0x0c).take 1 = [0xe9#8] := by
      have h1 := codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 0x0c) (len := 1) (by decide)
      have h2 : (get_handler_setAtom.bytes.drop 0x0c).take 1 = [0xe9#8] := by decide
      rw [h1, h2]
    rw [hsplit, hop, hMBs] at h; exact h
  -- 00: mov $8, %edx
  let rb1 := rb.writeReg64 .rdx 8#64
  refine step_bind hc00 (by
      have h := step_mov_reg32_imm (cfg := cfg) (pc := base) (imm := 8#64)
        (bs := [0xba#8, 0x08#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .rdx) (rb := rb)
        (hext _) (by decide) (by decide) (by decide)
      simpa [rb1, bv64_add_ofNat] using h) (by sep_perm) ?_
  -- 05: lea handler_set(%rip), %rsi
  let rb2 := rb1.writeReg64 .rsi (pl.atomAddr handler_setAtomId)
  refine step_bind hc05 (by
      have h := step_lea_rip (cfg := cfg) (pc := base + 5#64)
        (disp := (X86.Obj.word32OfBytesLE [h0, h1, h2, h3] 0).signExtend 64)
        (bs := [0x48#8, 0x8d#8, 0x35#8, h0, h1, h2, h3]) (dst := .rsi) (rb := rb1)
        (hext _) (by simp) (by simp) (decode_lea_rsi_rip h0 h1 h2 h3)
      dsimp only [List.length_cons, List.length_nil] at h
      rw [hHW, bv64_add_ofNat, hTgtHs] at h; exact h) (by sep_perm) ?_
  -- 0c: jmp memcpy (tail call)
  refine step_bind hc0c (by
      have h := step_jmp_rel (cfg := cfg) (pc := base + 0x0c#64)
        (disp := (X86.Obj.word32OfBytesLE [m0, m1, m2, m3] 0).signExtend 64)
        (bs := [0xe9#8, m0, m1, m2, m3]) (rb := rb2)
        (hext _) (by simp) (by simp) (decode_jmpRel_5 m0 m1 m2 m3)
      dsimp only [List.length_cons, List.length_nil] at h
      rw [hMW, bv64_add_ofNat, hTgtMc] at h; exact h) (by sep_perm) ?_
  have hmc := memcpy_fnSpecAt (cfg := cfg) (pl := pl) (dst := dst) (src := pl.atomAddr handler_setAtomId)
    (qSrc := qSrc) (srcBs := srcBs) (dstOld := dstOld) hprog rb2 retAddr cap halign hdf (by dsimp only [memcpyFnSpec]; omega)
  dsimp only [memcpyFnSpec] at hmc
  rw [readCallConvArgs_sysv6] at hmc; dsimp only [] at hmc
  have hargs : rb2.readReg64 .rdi = dst ∧ rb2.readReg64 .rsi = pl.atomAddr handler_setAtomId ∧
      (rb2.readReg64 .rdx).toNat = srcBs.length ∧ dstOld.length = srcBs.length ∧
      dst.toNat + srcBs.length ≤ 2 ^ 64 ∧ (pl.atomAddr handler_setAtomId).toNat + srcBs.length ≤ 2 ^ 64 :=
    ⟨hdstEq, rfl, by rw [hsrcLen]; rfl, by omega, by rw [hsrcLen]; exact hdstLim, by rw [hsrcLen]; exact hsrcLim⟩
  have htd : X86.emp ⊢ tlsRes none ∗ x86V4Arch.ditInv .erased := by
    dsimp only [tlsRes, x86V4Arch, x86V4ArchWith]; sep_perm
  refine X86.Reaches.conseq (by
      refine X86.Entails.trans (by sep_perm : _ ⊢ ((CodeAtomLoaded memcpyAtom pl ∗ X86.regsOwn rb2 ∗
          X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗
          X86.ptsTo dst .full dstOld ∗ X86.ptsTo (pl.atomAddr handler_setAtomId) qSrc srcBs) ∗ _)) ?_
      refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
      refine X86.Entails.trans (X86.Entails.of_eq (X86.emp_sepConj _).symm) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ htd) ?_
      refine X86.Entails.trans (X86.pure_sepConj_intro_left hargs X86.Entails.rfl) ?_
      sep_perm)
    (fun pc' => by
      refine X86.sepConj_mono_right _ ?_
      refine X86.sepExists_elim fun rbOut => ?_
      refine X86.pure_sepConj_elim_left fun hpres => ?_
      have hpres0 : SysvPreserved sysv6Cc rb rbOut :=
        sysvPreserved_of_same_calleeSaved hpres.1 hpres.2.1
          (sysvPreserved_reg hpres .rbx) (sysvPreserved_reg hpres .rbp)
          (sysvPreserved_reg hpres .r12) (sysvPreserved_reg hpres .r13)
          (sysvPreserved_reg hpres .r14) (sysvPreserved_reg hpres .r15)
      refine X86.Entails.trans ?_ (X86.sepExists_intro _ rbOut)
      refine X86.pure_sepConj_intro_left hpres0 ?_
      sep_perm)
    hmc

/-! ## 6. Verified `sigaltstack` -/

/-- Contract for `sigaltstack(NULL, NULL)`: no-op returning `0`. -/
@[expose] def sigaltstackQueryNullFnSpec : FnSpec where
  cc := sysv6Cc
  stackNeed := 16
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 a0 :: .int .w64 a1 :: _ => ⌜a0 = 0#64 ∧ a1 = 0#64⌝
        | _ => ⌜False⌝
      post := fun _ rets => ⌜rets = [.int .w64 0#64]⌝ }

/-- Contract for `sigaltstack(NULL, uoss)`: writes the 24-byte `stack_t` snapshot into `uoss`
    and returns `0`. -/
@[expose] def sigaltstackQueryUossFnSpec (uoss : BitVec 64) (sas : AsmCore.SigAltStack) : FnSpec where
  cc := sysv6Cc
  stackNeed := 16
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 a0 :: .int .w64 a1 :: _ =>
          ⌜a0 = 0#64 ∧ a1 = uoss ∧ uoss ≠ 0#64⌝ ∗
          X86.sigAltStackOwn sas ∗ X86.ptsToUninit uoss 24
        | _ => ⌜False⌝
      post := fun _ rets =>
        ⌜rets = [.int .w64 0#64]⌝ ∗
        X86.sigAltStackOwn sas ∗
        ∃ₛ spAtSys : BitVec 64, X86.ptsTo uoss .full (sas.toBytes spAtSys) }

/-- Contract for `sigaltstack(uss, NULL)`: validates and updates the alternate signal stack,
    returning `0`. -/
@[expose] def sigaltstackSetNullFnSpec (uss : BitVec 64) (qUss : Dfrac)
    (ussBs : List (BitVec 8)) (sas : AsmCore.SigAltStack) : FnSpec where
  cc := sysv6Cc
  stackNeed := 16
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 a0 :: .int .w64 a1 :: _ =>
          ⌜a0 = uss ∧ a1 = 0#64 ∧ uss ≠ 0#64 ∧ ussBs.length = 24 ∧ uss.toNat + 24 ≤ 2 ^ 64 ∧
            (AsmCore.word32OfBytesLE ussBs 8 &&& 1#32) = 0#32 ∧
            ((AsmCore.word32OfBytesLE ussBs 8 &&& 2#32) ≠ 0#32 ∨
              X86.X86_MINSIGSTKSZ.toNat ≤ (AsmCore.word64OfBytesLE ussBs 16).toNat) ∧
            (∀ sp : BitVec 64, AtomSep.ValidSigAltStackSetAbi X86.X86_MINSIGSTKSZ.toNat sas sp ussBs)⌝ ∗
          X86.sigAltStackOwn sas ∗ X86.ptsTo uss qUss ussBs
        | _ => ⌜False⌝
      post := fun _ rets =>
        ⌜rets = [.int .w64 0#64]⌝ ∗
        X86.sigAltStackOwn (AtomSep.evalSigAltStackUpdate ussBs) ∗ X86.ptsTo uss qUss ussBs }

/-- Contract for `sigaltstack(uss, NULL)` framing `ptsToUninit sas.sp sas.size.toNat` so that
    disjointness from the caller's live stack automatically proves `sas.onSigStack sp = false`
    (enabling disabling or replacing an active alternate signal stack). -/
@[expose] def sigaltstackSetNullDisjointFnSpec (uss : BitVec 64) (qUss : Dfrac)
    (ussBs : List (BitVec 8)) (sas : AsmCore.SigAltStack) : FnSpec where
  cc := sysv6Cc
  stackNeed := 16
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 a0 :: .int .w64 a1 :: _ =>
          ⌜a0 = uss ∧ a1 = 0#64 ∧ uss ≠ 0#64 ∧ ussBs.length = 24 ∧ uss.toNat + 24 ≤ 2 ^ 64 ∧
            (AsmCore.word32OfBytesLE ussBs 8 &&& 1#32) = 0#32 ∧
            ((AsmCore.word32OfBytesLE ussBs 8 &&& 2#32) ≠ 0#32 ∨
              X86.X86_MINSIGSTKSZ.toNat ≤ (AsmCore.word64OfBytesLE ussBs 16).toNat) ∧
            (let ssSp    := AsmCore.word64OfBytesLE ussBs 0
             let ssFlags := AsmCore.word32OfBytesLE ussBs 8
             let ssSize  := AsmCore.word64OfBytesLE ussBs 16
             let ssMode  := ssFlags &&& ~~~AsmCore.SS_AUTODISARM
             ssMode = AsmCore.SS_DISABLE ∨
               ((ssMode = AsmCore.SS_ONSTACK ∨ ssMode = 0#32) ∧
                 (X86.X86_MINSIGSTKSZ.toNat ≤ ssSize.toNat ∨
                   sas = { sp := ssSp, size := ssSize, ssFlags })))⌝ ∗
          X86.sigAltStackOwn sas ∗ X86.ptsTo uss qUss ussBs ∗
          X86.ptsToUninit sas.sp sas.size.toNat
        | _ => ⌜False⌝
      post := fun _ rets =>
        ⌜rets = [.int .w64 0#64]⌝ ∗
        X86.sigAltStackOwn (AtomSep.evalSigAltStackUpdate ussBs) ∗ X86.ptsTo uss qUss ussBs ∗
        X86.ptsToUninit sas.sp sas.size.toNat }

/-- Contract for `sigaltstack(uss, uoss)`: updates the alternate signal stack, writes the old
    24-byte `stack_t` into `uoss`, and returns `0`. -/
@[expose] def sigaltstackSetUossFnSpec (uss uoss : BitVec 64) (qUss : Dfrac)
    (ussBs : List (BitVec 8)) (sas : AsmCore.SigAltStack) : FnSpec where
  cc := sysv6Cc
  stackNeed := 16
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 a0 :: .int .w64 a1 :: _ =>
          ⌜a0 = uss ∧ a1 = uoss ∧ uss ≠ 0#64 ∧ uoss ≠ 0#64 ∧ ussBs.length = 24 ∧ uss.toNat + 24 ≤ 2 ^ 64 ∧
            (AsmCore.word32OfBytesLE ussBs 8 &&& 1#32) = 0#32 ∧
            ((AsmCore.word32OfBytesLE ussBs 8 &&& 2#32) ≠ 0#32 ∨
              X86.X86_MINSIGSTKSZ.toNat ≤ (AsmCore.word64OfBytesLE ussBs 16).toNat) ∧
            (∀ sp : BitVec 64, AtomSep.ValidSigAltStackSetAbi X86.X86_MINSIGSTKSZ.toNat sas sp ussBs)⌝ ∗
          X86.sigAltStackOwn sas ∗ X86.ptsTo uss qUss ussBs ∗ X86.ptsToUninit uoss 24
        | _ => ⌜False⌝
      post := fun _ rets =>
        ⌜rets = [.int .w64 0#64]⌝ ∗
        X86.sigAltStackOwn (AtomSep.evalSigAltStackUpdate ussBs) ∗ X86.ptsTo uss qUss ussBs ∗
        ∃ₛ spAtSys : BitVec 64, X86.ptsTo uoss .full (sas.toBytes spAtSys) }

end

private theorem sigaltstack_epilogue {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    {rb rbS : X86Regs} {retAddr : BitVec 64} {cap : Nat} {slice : List (BitVec 8)} {P Q : X86.SepProp}
    (hreal : codeAtomRealizesSlice sigaltstackAtom pl slice = true)
    (hRetAddr : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtomId)
    (hRetDef : pl.isUndefWeakTarget (.sym "__syscall_ret" false) = false)
    (halign : X86.rspAlignedEntry (rb.readReg64 .rsp))
    (hdf : rb.rflags.df = false) (hdfS : rbS.rflags.df = false)
    (hcap : 16 ≤ cap) (h264 : (rb.readReg64 .rsp).toNat ≥ cap)
    (hdiS : rbS.readReg64 .rdi = rb.readReg64 .rdi)
    (hsiS : rbS.readReg64 .rsi = rb.readReg64 .rsi)
    (hspS : rbS.readReg64 .rsp = rb.readReg64 .rsp - 8#64)
    (hcal : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], rbS.readReg64 r = rb.readReg64 r)
    (hsys : ∀ (rbSys : X86Regs),
      rbSys.readReg64 .rax = X86.__NR_sigaltstack →
      rbSys.readReg64 .rdi = rb.readReg64 .rdi →
      rbSys.readReg64 .rsi = rb.readReg64 .rsi →
      rbSys.readReg64 .rsp = rb.readReg64 .rsp - 8#64 →
      X86.Reaches (pureMemCfg onExit oom onFault) (pl.atomAddr sigaltstackAtomId + 0x23#64)
        (X86.codeAt (pl.atomAddr sigaltstackAtomId + 0x23#64) X86.Reaches.syscallBytes ∗
          X86.regsOwn rbSys ∗ P)
        (fun pc' => ⌜pc' = pl.atomAddr sigaltstackAtomId + 0x25#64⌝ ∗
          X86.Reaches.afterSyscallRegsOwn rbSys 0#64 ∗ Q)) :
    let base := pl.atomAddr sigaltstackAtomId
    let rsp := rb.readReg64 .rsp
    X86.Reaches (pureMemCfg onExit oom onFault) (base + 0x1e#64)
      (X86.codeAt base slice ∗ CodeAtomLoaded syscall_retAtom pl ∗ X86.regsOwn rbS ∗
        X86.retSlot rsp retAddr ∗ X86.ptsToUninit (rsp - 8#64) 8 ∗
        X86.ptsToUninit (rsp - 16#64) 8 ∗ X86.stackBytes (rsp - 16#64) (cap - 16) ∗ P)
      (fun pc' => ⌜pc' = retAddr⌝ ∗
        ∃ₛ rbOut : X86Regs,
          ⌜SysvPreserved sysv6Cc rb rbOut⌝ ∗
          X86.regsOwn rbOut ∗ X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗
          ⌜readCallConvRets sysv6Cc rbOut = [.int .w64 0#64]⌝ ∗ Q) := by
  intro base rsp
  let cfg := pureMemCfg onExit oom onFault
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => rfl
  have hlen : slice.length = 86 := (codeAtomRealizesSlice_bounds hreal).1
  have hrelEq : sigaltstackAtom.relocs = [
      { offset := 0x29, kind := .plt32, target := .sym "__syscall_ret" false, addend := -4 },
      { offset := 0x33, kind := .plt32, target := .sym "___errno_location" false, addend := -4 },
      { offset := 0x45, kind := .plt32, target := .sym "___errno_location" false, addend := -4 }] := by decide +kernel
  have hTgtRet : (base + 0x2d#64) + (X86.Obj.word32OfBytesLE slice 0x29).signExtend 64 =
      pl.atomAddr syscall_retAtomId := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x29, kind := .plt32, target := .sym "__syscall_ret" false, addend := -4 })
      (by rw [hrelEq]; decide) (Or.inr rfl)
      (fun r1 hr1 => by rw [hrelEq] at hr1; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr1; rcases hr1 with rfl | rfl | rfl <;> decide)
      hRetDef 0x2d
    dsimp only at h; refine h.trans ?_; change pl.symAddr "__syscall_ret" + 0#64 = _
    rw [BitVec.add_zero, hRetAddr]
  obtain ⟨r0, r1, r2, r3, hRBs, hRW⟩ := slice_word32_take4 (slice := slice) (off := 0x29) (by omega)
  have hno : ∀ off len sub, off + len ≤ 86 → sliceHasNoReloc sigaltstackAtom.relocs off len = true →
      (sigaltstackAtom.bytes.drop off).take len = sub →
      X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 off) sub :=
    fun off len sub hle hdisj hsub => codeAt_atom_noReloc_eq hreal hdisj hle hsub
  have hc1e := hno 0x1e 5 [0xb8#8, 0x83#8, 0x00#8, 0x00#8, 0x00#8] (by decide) (by decide) (by decide)
  have hc23 := hno 0x23 2 X86.Reaches.syscallBytes (by decide) (by decide) (by decide)
  have hc25 := hno 0x25 3 [0x48#8, 0x89#8, 0xc7#8] (by decide) (by decide) (by decide)
  have hc28 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x28#64) [0xe8#8, r0, r1, r2, r3] := by
    have h := codeAt_atom_subslice hreal (off := 0x28) (len := 5) (by decide)
    have hsplit := list_take_split slice 0x28 1 4
    have hop : (slice.drop 0x28).take 1 = [0xe8#8] := by
      have h1 := codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 0x28) (len := 1) (by decide)
      have h2 : (sigaltstackAtom.bytes.drop 0x28).take 1 = [0xe8#8] := by decide
      rw [h1, h2]
    rw [hsplit, hop, hRBs] at h; exact h
  have hc2d := hno 0x2d 4 [0x48#8, 0x83#8, 0xc4#8, 0x08#8] (by decide) (by decide) (by decide)
  have hc31 := hno 0x31 1 [0xc3#8] (by decide) (by decide) (by decide)
  -- 1e: mov $0x83, %eax
  let rb1 := rbS.writeReg64 .rax 0x83#64
  refine step_bind hc1e (by
      have h := step_mov_reg32_imm (cfg := cfg) (pc := base + 0x1e#64) (imm := 0x83#64)
        (bs := [0xb8#8, 0x83#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .rax) (rb := rbS)
        (hext _) (by decide) (by decide) (by decide)
      simpa [rb1, bv64_add_ofNat] using h) (by sep_perm) ?_
  -- 23: syscall
  have hs23 := hsys rb1 rfl hdiS hsiS hspS
  refine step_bind hc23 hs23 (by sep_perm) ?_
  rw [X86.sepConj_assoc]
  refine X86.Reaches.exists_in_ctx fun rcx' => X86.Reaches.exists_in_ctx fun r11' => ?_
  let rb2 := X86.Reaches.afterSyscallRegs rb1 rcx' r11' 0#64
  -- 25: mov %rax, %rdi
  let rb3 := rb2.writeReg64 .rdi 0#64
  refine step_bind hc25 (step_mov64_eq (rb := rb2) (rb' := rb3) (dst := .rdi) (src := .rax)
    (hext _) (by decide) (by decide) (by decide) (bv64_add_ofNat _ _ _) rfl rfl) (by sep_perm) ?_
  -- 28: call __syscall_ret
  let rsp2 := rsp - 16#64
  let rbCall := rb3.writeReg64 .rsp rsp2
  have hs28 : X86.Reaches cfg (base + 0x28#64)
      (X86.codeAt (base + 0x28#64) [0xe8#8, r0, r1, r2, r3] ∗ X86.regsOwn rb3 ∗ X86.ptsToUninit rsp2 8)
      (fun pc' => ⌜pc' = pl.atomAddr syscall_retAtomId⌝ ∗ X86.regsOwn rbCall ∗
        X86.retSlot rsp2 (base + 0x2d#64)) := by
    have h := step_call_rel (cfg := cfg) (pc := base + 0x28#64)
      (disp := (X86.Obj.word32OfBytesLE [r0, r1, r2, r3] 0).signExtend 64)
      (bs := [0xe8#8, r0, r1, r2, r3]) (rb := rb3) (hext _) (by simp) (by simp) (decode_callRel_5 r0 r1 r2 r3)
    dsimp only [List.length_cons, List.length_nil] at h
    have hsp : rb3.readReg64 .rsp - 8#64 = rsp2 := by change rbS.readReg64 .rsp - 8#64 = _; rw [hspS]; dsimp only [rsp2, rsp]; bv_omega
    rw [hsp, hRW, bv64_add_ofNat, hTgtRet] at h
    exact (show X86.Reaches cfg (base + 0x28#64) _
      (fun pc' => ⌜pc' = pl.atomAddr syscall_retAtomId⌝ ∗ X86.regsOwn rbCall ∗ X86.retSlot rsp2 (base + 0x2d#64)) from h)
  refine step_bind hc28 hs28 (by sep_perm) ?_
  have hAlign2 : X86.rspAlignedEntry rsp2 := by
    unfold X86.rspAlignedEntry at halign ⊢; change rsp.toNat % 16 = 8 at halign
    have h264' : rsp.toNat ≥ cap := h264
    have hsub : rsp2.toNat = rsp.toNat - 16 := bv64_toNat_sub_of_le (by omega)
    omega
  have hret := syscall_ret_ok_fnSpecAt (cfg := cfg) (pl := pl) (r := 0#64) rfl
    rbCall (base + 0x2d#64) (cap - 16) hAlign2 hdfS (by dsimp only [syscallRetOkFnSpec]; omega)
  dsimp only [syscallRetOkFnSpec] at hret
  rw [readCallConvArgs_sysv6] at hret; dsimp only [] at hret
  have hrspCall : rbCall.readReg64 .rsp = rsp2 := rfl
  rw [hrspCall] at hret
  have htd : X86.emp ⊢ tlsRes none ∗ x86V4Arch.ditInv .erased := by
    dsimp only [tlsRes, x86V4Arch, x86V4ArchWith]; sep_perm
  have h0lt : rbCall.readReg64 .rdi = 0#64 ∧ (0#64 : BitVec 64) < syscallErrThreshold := ⟨rfl, by decide⟩
  refine X86.Reaches.bind_at
    (X86.Reaches.conseq (by
        refine X86.Entails.trans (X86.Entails.of_eq (X86.emp_sepConj _).symm) ?_
        refine X86.Entails.trans (X86.sepConj_mono_left _ htd) ?_
        refine X86.Entails.trans (X86.pure_sepConj_intro_left h0lt X86.Entails.rfl) ?_
        sep_perm)
      (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
      (X86.Reaches.frame _ hret)) ?_
  refine X86.Reaches.mono_pre (by
      sep_perm :
      _ ⊢ ((∃ₛ rbRet : X86Regs,
          ⌜SysvPreserved sysv6Cc rbCall rbRet⌝ ∗
          X86.regsOwn rbRet ∗ X86.retSlot rsp2 (base + 0x2d#64) ∗
          X86.stackBytes rsp2 (cap - 16) ∗
          ⌜readCallConvRets sysv6Cc rbRet = [.int .w64 0#64]⌝) ∗ _)) ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun rbRet => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜SysvPreserved sysv6Cc rbCall rbRet⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hpresRet => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜readCallConvRets sysv6Cc rbRet = [.int .w64 0#64]⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hretEq => ?_
  have hrspRet : rbRet.readReg64 .rsp = rsp - 8#64 := by
    have h := hpresRet.1; change rbRet.readReg64 .rsp = rsp2 + 8#64 at h
    rw [h]; dsimp only [rsp2]; bv_omega
  have hdfRet : rbRet.rflags.df = false := hpresRet.2.1.trans hdfS
  -- 2d: add $8, %rsp
  let rf4 := (computeAdd .Q64 (rsp - 8#64) 8#64 false false).2
  let rb4 := (rbRet.writeReg64 .rsp rsp).setRFlags rf4
  have hs2d : X86.Reaches cfg (base + 0x2d#64)
      (X86.codeAt (base + 0x2d#64) [0x48#8, 0x83#8, 0xc4#8, 0x08#8] ∗ X86.regsOwn rbRet)
      (fun pc' => ⌜pc' = base + 0x31#64⌝ ∗ X86.regsOwn rb4) := by
    have h := step_add_reg64_imm (cfg := cfg) (pc := base + 0x2d#64) (imm := 8#64)
      (bs := [0x48#8, 0x83#8, 0xc4#8, 0x08#8]) (r := .rsp) (rb := rbRet)
      (hext _) (by decide) (by decide) (by decide)
    dsimp (config := { zetaDelta := false }) only [List.length_cons, List.length_nil] at h
    have ha : (rsp - 8#64) + 8#64 = rsp := by bv_omega
    rw [hrspRet, hdfRet, ha, bv64_add_ofNat] at h; exact h
  refine step_bind hc2d hs2d (by sep_perm) ?_
  -- Reclaim call return slot and frame slot before `ret`
  have hr2eq : (rsp - 8#64) - 8#64 = rsp2 := by dsimp only [rsp2]; bv_omega
  have hc2eq : cap - 8 - 8 = cap - 16 := by omega
  refine reclaim_pushed_slot (rsp := rsp - 8#64) (v := base + 0x2d#64) (cap := cap - 8)
    (by omega) (by omega)
    (by dsimp only [X86.retSlot]; rw [hr2eq, hc2eq]; sep_perm) ?_
  have hjTop : X86.stackBytes (rsp - 8#64) (cap - 8) ∗ X86.ptsToUninit (rsp - 8#64) 8 ⊢
      X86.stackBytes rsp cap := X86.stackBytes_join_entails (by omega) (Nat.le_trans h264 (Nat.le_of_lt rsp.isLt))
  refine X86.Reaches.mono_pre (X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.stackBytes (rsp - 8#64) (cap - 8) ∗ X86.ptsToUninit (rsp - 8#64) 8) ∗ _))
      (X86.sepConj_mono_left _ hjTop)) ?_
  -- 31: ret
  let rbOut := rb4.writeReg64 .rsp (rsp + 8#64)
  have hs31 : X86.Reaches cfg (base + 0x31#64)
      (X86.codeAt (base + 0x31#64) [0xc3#8] ∗ X86.regsOwn rb4 ∗ X86.retSlot rsp retAddr)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ X86.regsOwn rbOut ∗ X86.retSlot rsp retAddr) := by
    have h := step_ret (cfg := cfg) (pc := base + 0x31#64) (retAddr := retAddr) (rb := rb4)
      (q := .full) (hext _)
    dsimp only [X86.retSlot]; exact h
  have hpresOut : SysvPreserved sysv6Cc rb rbOut :=
    sysvPreserved_of_same_calleeSaved rfl
      (by change rf4.df = rb.rflags.df; rw [hdf]; rfl)
      ((sysvPreserved_reg hpresRet .rbx).trans (hcal .rbx (by simp)))
      ((sysvPreserved_reg hpresRet .rbp).trans (hcal .rbp (by simp)))
      ((sysvPreserved_reg hpresRet .r12).trans (hcal .r12 (by simp)))
      ((sysvPreserved_reg hpresRet .r13).trans (hcal .r13 (by simp)))
      ((sysvPreserved_reg hpresRet .r14).trans (hcal .r14 (by simp)))
      ((sysvPreserved_reg hpresRet .r15).trans (hcal .r15 (by simp)))
  have hraxOut : readCallConvRets sysv6Cc rbOut = [.int .w64 0#64] := by
    rw [readCallConvRets_sysv6] at hretEq ⊢; exact hretEq
  refine X86.Reaches.conseq (by dsimp only [X86.retSlot]; sep_perm) (fun pc' => ?_)
    (X86.Reaches.frame _ (step_with_code hc31 hs31))
  refine X86.Entails.trans (X86.pure_sepConj_intro_left hraxOut X86.Entails.rfl) ?_
  refine X86.Entails.trans (X86.pure_sepConj_intro_left hpresOut X86.Entails.rfl) ?_
  refine X86.Entails.trans (by
      dsimp only [X86.retSlot]
      sep_perm :
      _ ⊢ ((⌜pc' = retAddr⌝ ∗
        (⌜SysvPreserved sysv6Cc rb rbOut⌝ ∗ X86.regsOwn rbOut ∗
          X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
          ⌜readCallConvRets sysv6Cc rbOut = [.int .w64 0#64]⌝ ∗ Q)) ∗ _)) ?_
  refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
  exact X86.sepConj_mono_right _ (X86.sepExists_intro
    (fun rb' => ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗ X86.regsOwn rb' ∗
      X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
      ⌜readCallConvRets sysv6Cc rb' = [.int .w64 0#64]⌝ ∗ Q) rbOut)

private theorem sigaltstack_query_common {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    {rb : X86Regs} {retAddr : BitVec 64} {cap : Nat} {P Q : X86.SepProp}
    (hRetAddr : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtomId)
    (hRetDef : pl.isUndefWeakTarget (.sym "__syscall_ret" false) = false)
    (halign : X86.rspAlignedEntry (rb.readReg64 .rsp))
    (hdf : rb.rflags.df = false) (hcap : 16 ≤ cap)
    (huss0 : rb.readReg64 .rdi = 0#64)
    (hsys : ∀ (rbSys : X86Regs),
      rbSys.readReg64 .rax = X86.__NR_sigaltstack →
      rbSys.readReg64 .rdi = 0#64 →
      rbSys.readReg64 .rsi = rb.readReg64 .rsi →
      rbSys.readReg64 .rsp = rb.readReg64 .rsp - 8#64 →
      X86.Reaches (pureMemCfg onExit oom onFault) (pl.atomAddr sigaltstackAtomId + 0x23#64)
        (X86.codeAt (pl.atomAddr sigaltstackAtomId + 0x23#64) X86.Reaches.syscallBytes ∗
          X86.regsOwn rbSys ∗ P)
        (fun pc' => ⌜pc' = pl.atomAddr sigaltstackAtomId + 0x25#64⌝ ∗
          X86.Reaches.afterSyscallRegsOwn rbSys 0#64 ∗ Q)) :
    X86.Reaches (pureMemCfg onExit oom onFault) (pl.atomAddr sigaltstackAtomId)
      (CodeAtomLoaded sigaltstackAtom pl ∗ CodeAtomLoaded syscall_retAtom pl ∗
        X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗ P)
      (fun pc' => ⌜pc' = retAddr⌝ ∗
        ∃ₛ rbOut : X86Regs,
          ⌜SysvPreserved sysv6Cc rb rbOut⌝ ∗
          X86.regsOwn rbOut ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          X86.stackBytes (rb.readReg64 .rsp) cap ∗
          ⌜readCallConvRets sysv6Cc rbOut = [.int .w64 0#64]⌝ ∗ Q) := by
  let cfg := pureMemCfg onExit oom onFault
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => rfl
  let base := pl.atomAddr sigaltstackAtomId
  let rsp := rb.readReg64 .rsp
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp cap ∗ _)) ?_
  refine reaches_stackBytes_bounds fun hcapRsp h264 => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (CodeAtomLoaded sigaltstackAtom pl ∗ _)) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  have hidEq : X86.codeAt (pl.atomAddr sigaltstackAtom.id) slice = X86.codeAt base slice := rfl
  refine X86.Reaches.mono_pre (by rw [hidEq]; exact X86.Entails.rfl) ?_
  have hno : ∀ off len sub, off + len ≤ 86 → sliceHasNoReloc sigaltstackAtom.relocs off len = true →
      (sigaltstackAtom.bytes.drop off).take len = sub →
      X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 off) sub :=
    fun off len sub hle hdisj hsub => codeAt_atom_noReloc_eq hreal hdisj hle hsub
  have hc00 : X86.codeAt base slice ⊢ X86.codeAt base [0x48#8, 0x83#8, 0xec#8, 0x08#8] := by
    have h := hno 0 4 [0x48#8, 0x83#8, 0xec#8, 0x08#8] (by decide) (by decide) (by decide)
    rw [BitVec.add_zero] at h; exact h
  have hc04 := hno 4 3 [0x48#8, 0x85#8, 0xff#8] (by decide) (by decide) (by decide)
  have hc07 := hno 7 2 [0x74#8, 0x15#8] (by decide) (by decide) (by decide)
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp cap ∗ _)) ?_
  refine split_stackBytes_pre (by omega : 8 ≤ cap) h264 ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes (rsp - 8#64) (cap - 8) ∗ _)) ?_
  refine split_stackBytes_pre (by omega : 8 ≤ cap - 8) (by omega) ?_
  have hr2 : (rsp - 8#64) - BitVec.ofNat 64 8 = rsp - 16#64 := by bv_omega
  have hc2 : cap - 8 - 8 = cap - 16 := by omega
  rw [hr2, hc2]
  -- 00: sub $8, %rsp
  let rb1 := (rb.writeReg64 .rsp (rsp - 8#64)).setRFlags
    (computeSub .Q64 rsp 8#64 false rb.rflags.df).2
  have hdf1 : rb1.rflags.df = false := by dsimp only [rb1, computeSub]; exact hdf
  refine step_bind hc00 (by
      have h := step_sub_reg64_imm (cfg := cfg) (pc := base) (imm := 8#64)
        (bs := [0x48#8, 0x83#8, 0xec#8, 0x08#8]) (r := .rsp) (rb := rb)
        (hext _) (by decide) (by decide) (by decide)
      simpa [rb1, rsp, bv64_add_ofNat] using h) (by sep_perm) ?_
  -- 04: test %rdi, %rdi
  have hs04 := step_test_reg64_self (cfg := cfg) (pc := base + 4#64)
    (bs := [0x48#8, 0x85#8, 0xff#8]) (r := .rdi) (rb := rb1) (hext _) (by decide) (by decide) (by decide)
  refine step_bind_exists_pure hc04 (by simpa [bv64_add_ofNat] using hs04) (by sep_perm)
    fun rb2 hag2 => ?_
  have hreg2 : ∀ r, rb2.readReg64 r = rb1.readReg64 r := fun r => agreeExcept_af_regs hag2 r
  have hdf2 : rb2.rflags.df = false := by
    have h := agreeExcept_af_df hag2
    change rb2.rflags.df = (computeLogicFlags .Q64 _ rb1.rflags.df).1.df at h
    unfold computeLogicFlags at h; exact h.trans hdf1
  have hje : evalCond .e rb2.rflags = true := by
    have hzf : rb2.rflags.zf = true := by
      rw [agreeExcept_af_zf hag2]; dsimp only [X86Regs.setRFlags]
      change (computeLogicFlags .Q64 (rb1.readReg64 .rdi) rb1.rflags.df).1.zf = true
      have hdi1 : rb1.readReg64 .rdi = 0#64 := huss0
      rw [hdi1, hdf1]; decide
    simp [evalCond, hzf]
  refine step_bind hc07 (by
      have h := step_jcc_rel (cfg := cfg) (pc := base + 7#64) (disp := 0x15#64)
        (bs := [0x74#8, 0x15#8]) (cc := .e) (rb := rb2) (hext _) (by decide) (by decide) (by decide)
      have ha : base + 7#64 + BitVec.ofNat 64 2 + 0x15#64 = base + 0x1e#64 := by bv_omega
      dsimp only [List.length_cons, List.length_nil] at h; simp only [hje, ↓reduceIte, ha] at h; exact h) (by sep_perm) ?_
  exact X86.Reaches.mono_pre (by sep_perm)
    (sigaltstack_epilogue hreal hRetAddr hRetDef halign hdf hdf2 hcap hcapRsp
      (hreg2 .rdi) (hreg2 .rsi) (hreg2 .rsp)
      (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hreg2 .rbx
        · exact hreg2 .rbp
        · exact hreg2 .r12
        · exact hreg2 .r13
        · exact hreg2 .r14
        · exact hreg2 .r15)
      (fun rbSys hax hdi hsi hsp => hsys rbSys hax (hdi.trans huss0) hsi hsp))

private theorem bv64_and15_add_mul16 {a : BitVec 64} (k : Nat) (h : (a &&& 0xf#64) = 0#64) :
    ((a + BitVec.ofNat 64 (16 * k)) &&& 0xf#64) = 0#64 := by
  have hm0 : a.toNat % 16 = 0 := by
    have ht := congrArg BitVec.toNat h
    have hmod : a.toNat &&& (2 ^ 4 - 1) = a.toNat % 2 ^ 4 := Nat.and_two_pow_sub_one_eq_mod a.toNat 4
    change a.toNat &&& 15 = 0 at ht
    change a.toNat &&& 15 = a.toNat % 16 at hmod
    omega
  apply BitVec.eq_of_toNat_eq
  have hmod := Nat.and_two_pow_sub_one_eq_mod (a + BitVec.ofNat 64 (16 * k)).toNat 4
  change (a + BitVec.ofNat 64 (16 * k)).toNat &&& 15 = 0
  change (a + BitVec.ofNat 64 (16 * k)).toNat &&& 15 = (a + BitVec.ofNat 64 (16 * k)).toNat % 16 at hmod
  rw [hmod, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem bv64_sub160_add8 (r : BitVec 64) : (r - 0xa0#64) + 8#64 = r - 0x98#64 := by bv_omega
private theorem bv64_sub64_add8 (r : BitVec 64) : (r - 0x40#64) + 8#64 = r - 0x38#64 := by bv_omega

private theorem readReg64_setRFlags_sig (rb : X86Regs) (rf : RFlags) (r : Reg64) :
    (rb.setRFlags rf).readReg64 r = rb.readReg64 r := rfl

private theorem readReg64_writeReg64_ne_sig (rb : X86Regs) {r1 r2 : Reg64} (hne : r1 ≠ r2) (v : BitVec 64) :
    (rb.writeReg64 r1 v).readReg64 r2 = rb.readReg64 r2 := by
  cases r1 <;> cases r2 <;> first | exact absurd rfl hne | rfl

private theorem readReg64_afterSyscallRegs_ne (rb : X86Regs) (rcx' r11' ret : BitVec 64)
    (r : Reg64) (hax : r ≠ .rax) (hcx : r ≠ .rcx) (hr11 : r ≠ .r11) :
    (X86.Reaches.afterSyscallRegs rb rcx' r11' ret).readReg64 r = rb.readReg64 r := by
  cases r <;> first | exact absurd rfl hax | exact absurd rfl hcx | exact absurd rfl hr11 | rfl

private theorem evalCond_be_sub64_gt {a b : BitVec 64} (h : b.toNat < a.toNat) :
    evalCond .be (computeSub .Q64 a b false false).2 = false := by
  dsimp only [evalCond, computeSub, opSizeMask]
  have haM : a &&& 0xffffffffffffffff#64 = a := BitVec.and_allOnes (x := a)
  have hbM : b &&& 0xffffffffffffffff#64 = b := BitVec.and_allOnes (x := b)
  have hrM : (a - b - 0#64) &&& 0xffffffffffffffff#64 = a - b := by
    rw [BitVec.sub_zero]; exact BitVec.and_allOnes (x := a - b)
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, haM, hbM, hrM]
  have hcf : decide (a.toNat < b.toNat) = false := by
    simp only [decide_eq_false_iff_not]; omega
  have hzf : (a - b == 0#64) = false := by
    have hne : a - b ≠ 0#64 := by
      intro heq
      have hab : a = b := by
        have h1 := congrArg (· + b) heq
        simpa [BitVec.sub_add_cancel] using h1
      rw [hab] at h; exact Nat.lt_irrefl _ h
    exact beq_false_of_ne hne
  rw [hcf, hzf]; rfl

private theorem take4_eq_leBytes32_word32 (bs : List (BitVec 8)) (off : Nat)
    (hlen : off + 4 ≤ bs.length) :
    (bs.drop off).take 4 = AsmCore.leBytes32 (AsmCore.word32OfBytesLE bs off) :=
  (AtomSep.Pure.leBytes32_word32OfBytesLE hlen).symm

private theorem take8_eq_leBytes64_word64 (bs : List (BitVec 8)) (off : Nat)
    (hlen : off + 8 ≤ bs.length) :
    (bs.drop off).take 8 = AsmCore.leBytes64 (AsmCore.word64OfBytesLE bs off) :=
  (AtomSep.Pure.leBytes64_word64OfBytesLE hlen).symm

private theorem test8_bit0_zero (f : BitVec 32) (h : (f &&& 1#32) = 0#32) :
    (((((f.zeroExtend 64).truncate 8).zeroExtend 64 &&& (1#64 &&& 0xff#64)) &&& 0xff#64) &&& 0xff#64) = 0#64 := by
  have hb0 : f.getLsbD 0 = false := by
    have h0 := congrArg (fun x : BitVec 32 => x.getLsbD 0) h
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero,
      show (1#32 : BitVec 32).getLsbD 0 = true from rfl, Bool.and_true] at h0
    exact h0
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rcases i with _ | i
  · simp only [BitVec.getLsbD_and, BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_zero, hb0, show (0 : Nat) < 64 from by decide, show (0 : Nat) < 8 from by decide,
      decide_true, Bool.true_and, Bool.false_and]
  · have h1 : (1#64 : BitVec 64).getLsbD (i + 1) = false := by
      have hpow : 1 < 2 ^ (i + 1) := Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
        (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ i + 1))
      simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64),
        Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hpow]; rfl
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, h1, Bool.false_and, Bool.and_false]

private theorem test8_bit1_ne_zero (f : BitVec 32) (h : (f &&& 2#32) ≠ 0#32) :
    (((((f.zeroExtend 64).truncate 8).zeroExtend 64 &&& (2#64 &&& 0xff#64)) &&& 0xff#64) &&& 0xff#64) ≠ 0#64 := by
  intro hz
  apply h
  have hb1 : f.getLsbD 1 = false := by
    have h1 := congrArg (fun x : BitVec 64 => x.getLsbD 1) hz
    simp only [BitVec.getLsbD_and, BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_zero, show (1 : Nat) < 64 from by decide, show (1 : Nat) < 8 from by decide,
      decide_true, Bool.true_and, show (2#64 : BitVec 64).getLsbD 1 = true from rfl,
      show (0xff#64 : BitVec 64).getLsbD 1 = true from rfl, Bool.and_true] at h1
    exact h1
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rcases i with _ | _ | i
  · simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero,
      show (2#32 : BitVec 32).getLsbD 0 = false from rfl, Bool.and_false]
  · simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, hb1, Bool.false_and]
  · have h2 : (2#32 : BitVec 32).getLsbD (i + 2) = false := by
      have hpow : 2 < 2 ^ (i + 2) := Nat.lt_of_lt_of_le (by decide : 2 < 2 ^ 2)
        (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 2 ≤ i + 2))
      simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 2 < 2 ^ 32),
        Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hpow]; rfl
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, h2, Bool.and_false]

private theorem test8_bit1_zero (f : BitVec 32) (h : (f &&& 2#32) = 0#32) :
    (((((f.zeroExtend 64).truncate 8).zeroExtend 64 &&& (2#64 &&& 0xff#64)) &&& 0xff#64) &&& 0xff#64) = 0#64 := by
  have hb1 : f.getLsbD 1 = false := by
    have h1 := congrArg (fun x : BitVec 32 => x.getLsbD 1) h
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero,
      show (2#32 : BitVec 32).getLsbD 1 = true from rfl, Bool.and_true] at h1
    exact h1
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rcases i with _ | _ | i
  · simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero,
      show (2#64 : BitVec 64).getLsbD 0 = false from rfl, Bool.false_and, Bool.and_false]
  · simp only [BitVec.getLsbD_and, BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_zero, hb1, show (1 : Nat) < 64 from by decide, show (1 : Nat) < 8 from by decide,
      decide_true, Bool.true_and, Bool.false_and]
  · have h2 : (2#64 : BitVec 64).getLsbD (i + 2) = false := by
      have hpow : 2 < 2 ^ (i + 2) := Nat.lt_of_lt_of_le (by decide : 2 < 2 ^ 2)
        (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 2 ≤ i + 2))
      simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 2 < 2 ^ 64),
        Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hpow]; rfl
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, h2, Bool.false_and, Bool.and_false]

private theorem sigaltstack_set_common {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    {rb : X86Regs} {retAddr uss : BitVec 64} {cap : Nat} {qUss : Dfrac} {ussBs : List (BitVec 8)}
    {P Q : X86.SepProp}
    (hRetAddr : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtomId)
    (hRetDef : pl.isUndefWeakTarget (.sym "__syscall_ret" false) = false)
    (halign : X86.rspAlignedEntry (rb.readReg64 .rsp))
    (hdf : rb.rflags.df = false) (hcap : 16 ≤ cap)
    (hussEq : rb.readReg64 .rdi = uss) (hussNe : uss ≠ 0#64) (hlen24 : ussBs.length = 24)
    (_hussLim : uss.toNat + 24 ≤ 2 ^ 64)
    (hnoOnstk : (AsmCore.word32OfBytesLE ussBs 8 &&& 1#32) = 0#32)
    (hdisOrSz : (AsmCore.word32OfBytesLE ussBs 8 &&& 2#32) ≠ 0#32 ∨
      X86.X86_MINSIGSTKSZ.toNat ≤ (AsmCore.word64OfBytesLE ussBs 16).toNat)
    (hsys : ∀ (rbSys : X86Regs),
      rbSys.readReg64 .rax = X86.__NR_sigaltstack →
      rbSys.readReg64 .rdi = uss →
      rbSys.readReg64 .rsi = rb.readReg64 .rsi →
      rbSys.readReg64 .rsp = rb.readReg64 .rsp - 8#64 →
      X86.Reaches (pureMemCfg onExit oom onFault) (pl.atomAddr sigaltstackAtomId + 0x23#64)
        (X86.codeAt (pl.atomAddr sigaltstackAtomId + 0x23#64) X86.Reaches.syscallBytes ∗
          X86.regsOwn rbSys ∗ X86.ptsTo uss qUss ussBs ∗ P)
        (fun pc' => ⌜pc' = pl.atomAddr sigaltstackAtomId + 0x25#64⌝ ∗
          X86.Reaches.afterSyscallRegsOwn rbSys 0#64 ∗ Q)) :
    X86.Reaches (pureMemCfg onExit oom onFault) (pl.atomAddr sigaltstackAtomId)
      (CodeAtomLoaded sigaltstackAtom pl ∗ CodeAtomLoaded syscall_retAtom pl ∗
        X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗ X86.ptsTo uss qUss ussBs ∗ P)
      (fun pc' => ⌜pc' = retAddr⌝ ∗
        ∃ₛ rbOut : X86Regs,
          ⌜SysvPreserved sysv6Cc rb rbOut⌝ ∗
          X86.regsOwn rbOut ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          X86.stackBytes (rb.readReg64 .rsp) cap ∗
          ⌜readCallConvRets sysv6Cc rbOut = [.int .w64 0#64]⌝ ∗ Q) := by
  let cfg := pureMemCfg onExit oom onFault
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => rfl
  let base := pl.atomAddr sigaltstackAtomId
  let rsp := rb.readReg64 .rsp
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp cap ∗ _)) ?_
  refine reaches_stackBytes_bounds fun hcapRsp h264 => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (CodeAtomLoaded sigaltstackAtom pl ∗ _)) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  have hidEq : X86.codeAt (pl.atomAddr sigaltstackAtom.id) slice = X86.codeAt base slice := rfl
  refine X86.Reaches.mono_pre (by rw [hidEq]; exact X86.Entails.rfl) ?_
  have hno : ∀ off len sub, off + len ≤ 86 → sliceHasNoReloc sigaltstackAtom.relocs off len = true →
      (sigaltstackAtom.bytes.drop off).take len = sub →
      X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 off) sub :=
    fun off len sub hle hdisj hsub => codeAt_atom_noReloc_eq hreal hdisj hle hsub
  have hc00 : X86.codeAt base slice ⊢ X86.codeAt base [0x48#8, 0x83#8, 0xec#8, 0x08#8] := by
    have h := hno 0 4 [0x48#8, 0x83#8, 0xec#8, 0x08#8] (by decide) (by decide) (by decide)
    rw [BitVec.add_zero] at h; exact h
  have hc04 := hno 4 3 [0x48#8, 0x85#8, 0xff#8] (by decide) (by decide) (by decide)
  have hc07 := hno 7 2 [0x74#8, 0x15#8] (by decide) (by decide) (by decide)
  have hc09 := hno 9 3 [0x8b#8, 0x47#8, 0x08#8] (by decide) (by decide) (by decide)
  have hc0c := hno 0x0c 2 [0xa8#8, 0x02#8] (by decide) (by decide) (by decide)
  have hc0e := hno 0x0e 2 [0x75#8, 0x0a#8] (by decide) (by decide) (by decide)
  have hc10 := hno 0x10 8 [0x48#8, 0x81#8, 0x7f#8, 0x10#8, 0xff#8, 0x07#8, 0x00#8, 0x00#8] (by decide) (by decide) (by decide)
  have hc18 := hno 0x18 2 [0x76#8, 0x18#8] (by decide) (by decide) (by decide)
  have hc1a := hno 0x1a 2 [0xa8#8, 0x01#8] (by decide) (by decide) (by decide)
  have hc1c := hno 0x1c 2 [0x75#8, 0x26#8] (by decide) (by decide) (by decide)
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp cap ∗ _)) ?_
  refine split_stackBytes_pre (by omega : 8 ≤ cap) h264 ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes (rsp - 8#64) (cap - 8) ∗ _)) ?_
  refine split_stackBytes_pre (by omega : 8 ≤ cap - 8) (by omega) ?_
  have hr2 : (rsp - 8#64) - BitVec.ofNat 64 8 = rsp - 16#64 := by bv_omega
  have hc2 : cap - 8 - 8 = cap - 16 := by omega
  rw [hr2, hc2]
  -- Split `ussBs` into `[0..8)`, `[8..12)` (`ssFlags`), `[12..16)`, `[16..24)` (`ssSize`)
  let ssFlags := AsmCore.word32OfBytesLE ussBs 8
  let ssSize := AsmCore.word64OfBytesLE ussBs 16
  have hussSplit : X86.ptsTo uss qUss ussBs =
      X86.ptsTo uss qUss (ussBs.take 8) ∗
      X86.ptsToU32 (uss + 8#64) qUss ssFlags ∗
      X86.ptsTo (uss + 12#64) qUss ((ussBs.drop 12).take 4) ∗
      X86.ptsToU64 (uss + 16#64) qUss ssSize := by
    have s1 := X86.ptsTo_split (addr := uss) (q := qUss) (bs := ussBs) (k := 8) (by omega) (by omega)
    have s2 := X86.ptsTo_split (addr := uss + 8#64) (q := qUss) (bs := ussBs.drop 8) (k := 4)
      (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega)
    have h84 : (uss + 8#64) + BitVec.ofNat 64 4 = uss + 12#64 := by bv_omega
    have s3 := X86.ptsTo_split (addr := uss + 12#64) (q := qUss) (bs := ussBs.drop 12) (k := 4)
      (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega)
    have h124 : (uss + 12#64) + BitVec.ofNat 64 4 = uss + 16#64 := by bv_omega
    have ht4 : (ussBs.drop 8).take 4 = AsmCore.leBytes32 ssFlags := take4_eq_leBytes32_word32 ussBs 8 (by omega)
    have ht8 : ussBs.drop 16 = AsmCore.leBytes64 ssSize := by
      have h := take8_eq_leBytes64_word64 ussBs 16 (by omega)
      rwa [List.take_of_length_le (by rw [List.length_drop]; omega)] at h
    rw [List.drop_drop] at s2 s3
    rw [h84] at s2; rw [h124] at s3
    rw [s1, s2, s3, ht4, ht8]
    dsimp only [X86.ptsToU32, X86.ptsToU64]
  refine X86.Reaches.mono_pre (by rw [hussSplit]; exact X86.Entails.rfl) ?_
  -- 00: sub $8, %rsp
  let rb1 := (rb.writeReg64 .rsp (rsp - 8#64)).setRFlags
    (computeSub .Q64 rsp 8#64 false rb.rflags.df).2
  have hdf1 : rb1.rflags.df = false := by dsimp only [rb1, computeSub]; exact hdf
  refine step_bind hc00 (by
      have h := step_sub_reg64_imm (cfg := cfg) (pc := base) (imm := 8#64)
        (bs := [0x48#8, 0x83#8, 0xec#8, 0x08#8]) (r := .rsp) (rb := rb)
        (hext _) (by decide) (by decide) (by decide)
      simpa [rb1, rsp, bv64_add_ofNat] using h) (by sep_perm) ?_
  -- 04: test %rdi, %rdi; 07: je 1e (not taken)
  have hs04 := step_test_reg64_self (cfg := cfg) (pc := base + 4#64)
    (bs := [0x48#8, 0x85#8, 0xff#8]) (r := .rdi) (rb := rb1) (hext _) (by decide) (by decide) (by decide)
  refine step_bind_exists_pure hc04 (by simpa [bv64_add_ofNat] using hs04) (by sep_perm)
    fun rb2 hag2 => ?_
  have hreg2 : ∀ r, rb2.readReg64 r = rb1.readReg64 r := fun r => agreeExcept_af_regs hag2 r
  have hdf2 : rb2.rflags.df = false := by
    have h := agreeExcept_af_df hag2
    change rb2.rflags.df = (computeLogicFlags .Q64 _ rb1.rflags.df).1.df at h
    unfold computeLogicFlags at h; exact h.trans hdf1
  have hje07 : evalCond .e rb2.rflags = false := by
    have hzf : rb2.rflags.zf = false := by
      rw [agreeExcept_af_zf hag2]; dsimp only [X86Regs.setRFlags]
      change (computeLogicFlags .Q64 (rb1.readReg64 .rdi) rb1.rflags.df).1.zf = false
      have hdi1 : rb1.readReg64 .rdi = uss := hussEq
      rw [hdi1]; unfold computeLogicFlags opSizeMask; simp [bv64_and_allones_sig, hussNe]
    simp [evalCond, hzf]
  refine step_bind hc07 (by
      have h := step_jcc_rel (cfg := cfg) (pc := base + 7#64) (disp := 0x15#64)
        (bs := [0x74#8, 0x15#8]) (cc := .e) (rb := rb2) (hext _) (by decide) (by decide) (by decide)
      simpa [hje07, bv64_add_ofNat] using h) (by sep_perm) ?_
  -- 09: mov 0x8(%rdi), %eax
  let rb3 := rb2.writeReg64 .rax (ssFlags.zeroExtend 64)
  refine step_bind hc09 (by
      have h := step_mov_reg32_mem32 (cfg := cfg) (pc := base + 9#64) (disp := 8#64)
        (bs := [0x8b#8, 0x47#8, 0x08#8]) (dst := .rax) (base := .rdi) (rb := rb2)
        (q := qUss) (v := ssFlags) (hext _) (by decide) (by decide) (by decide)
      have hdi2 : rb2.readReg64 .rdi = uss := (hreg2 .rdi).trans hussEq
      rw [hdi2] at h; simpa [rb3, bv64_add_ofNat] using h) (by sep_perm) ?_
  -- Helper continuation from offset 0x1a: `test $0x1, %al; jne 44 (not taken)` -> `sigaltstack_epilogue`
  have from1a : ∀ (rbA : X86Regs),
      rbA.readReg64 .rax = ssFlags.zeroExtend 64 →
      rbA.readReg64 .rdi = uss →
      rbA.readReg64 .rsi = rb.readReg64 .rsi →
      rbA.readReg64 .rsp = rsp - 8#64 →
      rbA.rflags.df = false →
      (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], rbA.readReg64 r = rb.readReg64 r) →
      X86.Reaches cfg (base + 0x1a#64)
        (X86.codeAt base slice ∗ CodeAtomLoaded syscall_retAtom pl ∗ X86.regsOwn rbA ∗
          X86.retSlot rsp retAddr ∗ X86.ptsToUninit (rsp - 8#64) 8 ∗
          X86.ptsToUninit (rsp - 16#64) 8 ∗ X86.stackBytes (rsp - 16#64) (cap - 16) ∗
          X86.ptsTo uss qUss (ussBs.take 8) ∗ X86.ptsToU32 (uss + 8#64) qUss ssFlags ∗
          X86.ptsTo (uss + 12#64) qUss ((ussBs.drop 12).take 4) ∗ X86.ptsToU64 (uss + 16#64) qUss ssSize ∗ P)
        (fun pc' => ⌜pc' = retAddr⌝ ∗
          ∃ₛ rbOut : X86Regs,
            ⌜SysvPreserved sysv6Cc rb rbOut⌝ ∗
            X86.regsOwn rbOut ∗ X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗
            ⌜readCallConvRets sysv6Cc rbOut = [.int .w64 0#64]⌝ ∗ Q) := by
    intro rbA haxA hdiA hsiA hspA hdfA hcalA
    have hs1a := step_test_reg8low_imm (cfg := cfg) (pc := base + 0x1a#64) (imm := 1#64)
      (bs := [0xa8#8, 0x01#8]) (r := .rax) (rb := rbA) (hext _) (by decide) (by decide) (by decide)
    refine step_bind_exists_pure hc1a (by simpa [bv64_add_ofNat] using hs1a) (by sep_perm)
      fun rbB hagB => ?_
    have hregB : ∀ r, rbB.readReg64 r = rbA.readReg64 r := fun r => agreeExcept_af_regs hagB r
    have hdfB : rbB.rflags.df = false := by
      have h := agreeExcept_af_df hagB
      change rbB.rflags.df = (computeLogicFlags .B8 _ rbA.rflags.df).1.df at h
      unfold computeLogicFlags at h; exact h.trans hdfA
    have hjne1c : evalCond .ne rbB.rflags = false := by
      have hzf : rbB.rflags.zf = true := by
        rw [agreeExcept_af_zf hagB]; dsimp only [X86Regs.setRFlags]
        change (computeLogicFlags .B8 ((((rbA.readReg64 .rax).truncate 8).zeroExtend 64 &&& (1#64 &&& opSizeMask .B8)) &&& opSizeMask .B8) rbA.rflags.df).1.zf = true
        rw [haxA]; dsimp only [computeLogicFlags, opSizeMask]
        rw [test8_bit0_zero ssFlags hnoOnstk]; rfl
      simp [evalCond, hzf]
    refine step_bind hc1c (by
        have h := step_jcc_rel (cfg := cfg) (pc := base + 0x1c#64) (disp := 0x26#64)
          (bs := [0x75#8, 0x26#8]) (cc := .ne) (rb := rbB) (hext _) (by decide) (by decide) (by decide)
        simpa [hjne1c, bv64_add_ofNat] using h) (by sep_perm) ?_
    exact X86.Reaches.mono_pre (by
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ ((X86.codeAt base slice ∗ CodeAtomLoaded syscall_retAtom pl ∗ X86.regsOwn rbB ∗
            X86.retSlot rsp retAddr ∗ X86.ptsToUninit (rsp - 8#64) 8 ∗
            X86.ptsToUninit (rsp - 16#64) 8 ∗ X86.stackBytes (rsp - 16#64) (cap - 16) ∗
            (X86.ptsTo uss qUss (ussBs.take 8) ∗ X86.ptsToU32 (uss + 8#64) qUss ssFlags ∗
             X86.ptsTo (uss + 12#64) qUss ((ussBs.drop 12).take 4) ∗ X86.ptsToU64 (uss + 16#64) qUss ssSize) ∗ P) ∗ _)) ?_
        refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
        rw [← hussSplit]; exact X86.Entails.rfl)
      (sigaltstack_epilogue hreal hRetAddr hRetDef halign hdf hdfB hcap hcapRsp
        ((hregB .rdi).trans (hdiA.trans hussEq.symm))
        ((hregB .rsi).trans hsiA) ((hregB .rsp).trans hspA)
        (fun r hr => (hregB r).trans (hcalA r hr))
        (fun rbSys hax hdi hsi hsp => hsys rbSys hax (hdi.trans hussEq) hsi hsp))
  -- 0c: test $0x2, %al; 0e: jne 1a
  have hs0c := step_test_reg8low_imm (cfg := cfg) (pc := base + 0x0c#64) (imm := 2#64)
    (bs := [0xa8#8, 0x02#8]) (r := .rax) (rb := rb3) (hext _) (by decide) (by decide) (by decide)
  refine step_bind_exists_pure hc0c (by simpa [bv64_add_ofNat] using hs0c) (by sep_perm)
    fun rb4 hag4 => ?_
  have hreg4 : ∀ r, rb4.readReg64 r = rb3.readReg64 r := fun r => agreeExcept_af_regs hag4 r
  have hdf4 : rb4.rflags.df = false := by
    have h := agreeExcept_af_df hag4
    change rb4.rflags.df = (computeLogicFlags .B8 _ rb3.rflags.df).1.df at h
    unfold computeLogicFlags at h; exact h.trans hdf2
  by_cases hdis : (ssFlags &&& 2#32) ≠ 0#32
  · have hjne0e : evalCond .ne rb4.rflags = true := by
      have hzf : rb4.rflags.zf = false := by
        rw [agreeExcept_af_zf hag4]; dsimp only [X86Regs.setRFlags]
        change (computeLogicFlags .B8 ((((rb3.readReg64 .rax).truncate 8).zeroExtend 64 &&& (2#64 &&& opSizeMask .B8)) &&& opSizeMask .B8) rb3.rflags.df).1.zf = false
        have hax3 : rb3.readReg64 .rax = ssFlags.zeroExtend 64 := rfl
        rw [hax3]; dsimp only [computeLogicFlags, opSizeMask]
        exact beq_false_of_ne (test8_bit1_ne_zero ssFlags hdis)
      simp [evalCond, hzf]
    refine step_bind hc0e (by
        have h := step_jcc_rel (cfg := cfg) (pc := base + 0x0e#64) (disp := 0x0a#64)
          (bs := [0x75#8, 0x0a#8]) (cc := .ne) (rb := rb4) (hext _) (by decide) (by decide) (by decide)
        have ha : base + 0x0e#64 + BitVec.ofNat 64 2 + 0x0a#64 = base + 0x1a#64 := by bv_omega
        dsimp only [List.length_cons, List.length_nil] at h; simp only [hjne0e, ↓reduceIte, ha] at h; exact h) (by sep_perm) ?_
    exact X86.Reaches.mono_pre (by sep_perm)
      (from1a rb4 (hreg4 .rax) ((hreg4 .rdi).trans ((hreg2 .rdi).trans hussEq))
        ((hreg4 .rsi).trans (hreg2 .rsi)) ((hreg4 .rsp).trans (hreg2 .rsp)) hdf4
        (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
          · exact (hreg4 .rbx).trans (hreg2 .rbx)
          · exact (hreg4 .rbp).trans (hreg2 .rbp)
          · exact (hreg4 .r12).trans (hreg2 .r12)
          · exact (hreg4 .r13).trans (hreg2 .r13)
          · exact (hreg4 .r14).trans (hreg2 .r14)
          · exact (hreg4 .r15).trans (hreg2 .r15)))
  · have hszGe : X86.X86_MINSIGSTKSZ.toNat ≤ ssSize.toNat := by
      rcases hdisOrSz with hd | hs
      · exact absurd hd hdis
      · exact hs
    have hjne0e : evalCond .ne rb4.rflags = false := by
      have hzf : rb4.rflags.zf = true := by
        rw [agreeExcept_af_zf hag4]; dsimp only [X86Regs.setRFlags]
        change (computeLogicFlags .B8 ((((rb3.readReg64 .rax).truncate 8).zeroExtend 64 &&& (2#64 &&& opSizeMask .B8)) &&& opSizeMask .B8) rb3.rflags.df).1.zf = true
        have hax3 : rb3.readReg64 .rax = ssFlags.zeroExtend 64 := rfl
        rw [hax3]; dsimp only [computeLogicFlags, opSizeMask]
        rw [test8_bit1_zero ssFlags (Classical.not_not.mp hdis)]; rfl
      simp [evalCond, hzf]
    refine step_bind hc0e (by
        have h := step_jcc_rel (cfg := cfg) (pc := base + 0x0e#64) (disp := 0x0a#64)
          (bs := [0x75#8, 0x0a#8]) (cc := .ne) (rb := rb4) (hext _) (by decide) (by decide) (by decide)
        simpa [hjne0e, bv64_add_ofNat] using h) (by sep_perm) ?_
    -- 10: cmpq $0x7ff, 0x10(%rdi); 18: jbe 32 (not taken)
    let rf5 := (computeSub .Q64 ssSize 0x7ff#64 false false).2
    let rb5 := rb4.setRFlags rf5
    have hdf5 : rb5.rflags.df = false := rfl
    refine step_bind hc10 (by
        have h := step_cmp_mem64_imm (cfg := cfg) (pc := base + 0x10#64) (disp := 0x10#64) (imm := 0x7ff#64)
          (bs := [0x48#8, 0x81#8, 0x7f#8, 0x10#8, 0xff#8, 0x07#8, 0x00#8, 0x00#8])
          (base := .rdi) (rb := rb4) (q := qUss) (v := ssSize)
          (hext _) (by decide) (by decide) (by decide)
        have hdi4 : rb4.readReg64 .rdi = uss := (hreg4 .rdi).trans ((hreg2 .rdi).trans hussEq)
        dsimp (config := { zetaDelta := false }) only [List.length_cons, List.length_nil] at h
        rw [hdi4, hdf4, bv64_add_ofNat] at h; exact h) (by sep_perm) ?_
    have hjbe18 : evalCond .be rb5.rflags = false :=
      evalCond_be_sub64_gt (by change 2047 < ssSize.toNat; change 2048 ≤ ssSize.toNat at hszGe; omega)
    refine step_bind hc18 (by
        have h := step_jcc_rel (cfg := cfg) (pc := base + 0x18#64) (disp := 0x18#64)
          (bs := [0x76#8, 0x18#8]) (cc := .be) (rb := rb5) (hext _) (by decide) (by decide) (by decide)
        simpa [hjbe18, bv64_add_ofNat] using h) (by sep_perm) ?_
    exact X86.Reaches.mono_pre (by sep_perm)
      (from1a rb5 (hreg4 .rax) ((hreg4 .rdi).trans ((hreg2 .rdi).trans hussEq))
        ((hreg4 .rsi).trans (hreg2 .rsi)) ((hreg4 .rsp).trans (hreg2 .rsp)) hdf5
        (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
          · exact (hreg4 .rbx).trans (hreg2 .rbx)
          · exact (hreg4 .rbp).trans (hreg2 .rbp)
          · exact (hreg4 .r12).trans (hreg2 .r12)
          · exact (hreg4 .r13).trans (hreg2 .r13)
          · exact (hreg4 .r14).trans (hreg2 .r14)
          · exact (hreg4 .r15).trans (hreg2 .r15)))

public section

/-- Verified `sigaltstack(NULL, NULL)`. -/
theorem sigaltstack_query_null_fnSpecAt {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    (hRetAddr : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtomId)
    (hRetDef : pl.isUndefWeakTarget (.sym "__syscall_ret" false) = false) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.atomAddr sigaltstackAtomId)
      (sigaltstackCodeBundle pl) sigaltstackQueryNullFnSpec := by
  intro rb retAddr cap halign hdf hcap
  dsimp only [sigaltstackQueryNullFnSpec, sigaltstackCodeBundle] at hcap ⊢
  rw [readCallConvArgs_sysv6]; dsimp only []
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜rb.readReg64 .rdi = 0#64 ∧ rb.readReg64 .rsi = 0#64⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun ⟨huss, huoss⟩ => ?_
  refine X86.Reaches.mono_pre (by
      refine X86.Entails.trans (by sep_perm : _ ⊢ ((CodeAtomLoaded sigaltstackAtom pl ∗ CodeAtomLoaded syscall_retAtom pl ∗
          X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗ X86.emp) ∗ _))
        (X86.sepConj_elim_left _ _)) ?_
  refine X86.Reaches.mono_post (fun pc' => by
      refine X86.sepConj_mono_right _ ?_
      refine X86.sepExists_elim fun rbOut => ?_
      refine X86.Entails.trans ?_ (X86.sepExists_intro _ rbOut); sep_perm)
    (sigaltstack_query_common (P := X86.emp) (Q := X86.emp) hRetAddr hRetDef halign hdf hcap huss
      fun rbSys hax hdi hsi _ => ?_)
  dsimp only [X86Regs.readReg64] at hax hdi hsi
  have h := X86.Reaches.step_syscall_sigaltstack_query_null
    (onExit := onExit) (oom := oom) (onFault := onFault)
    (pc := pl.atomAddr sigaltstackAtomId + 0x23#64) (rb := rbSys)
    hax hdi (hsi.trans huoss)
  have hpc : pl.atomAddr sigaltstackAtomId + 0x23#64 + 2#64 = pl.atomAddr sigaltstackAtomId + 0x25#64 := by bv_omega
  rw [hpc] at h
  exact X86.Reaches.conseq (by sep_perm) (fun _ => by sep_perm) h

/-- Verified `sigaltstack(NULL, uoss)`. -/
theorem sigaltstack_query_uoss_fnSpecAt {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    (uoss : BitVec 64) (sas : AsmCore.SigAltStack)
    (hRetAddr : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtomId)
    (hRetDef : pl.isUndefWeakTarget (.sym "__syscall_ret" false) = false) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.atomAddr sigaltstackAtomId)
      (sigaltstackCodeBundle pl) (sigaltstackQueryUossFnSpec uoss sas) := by
  intro rb retAddr cap halign hdf hcap
  dsimp only [sigaltstackQueryUossFnSpec, sigaltstackCodeBundle] at hcap ⊢
  rw [readCallConvArgs_sysv6]; dsimp only []
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜rb.readReg64 .rdi = 0#64 ∧ rb.readReg64 .rsi = uoss ∧ uoss ≠ 0#64⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun ⟨huss, huossEq, huossNe⟩ => ?_
  refine X86.Reaches.mono_pre (by
      refine X86.Entails.trans (by sep_perm : _ ⊢ ((CodeAtomLoaded sigaltstackAtom pl ∗ CodeAtomLoaded syscall_retAtom pl ∗
          X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
          (X86.sigAltStackOwn sas ∗ X86.ptsToUninit uoss 24)) ∗ _))
        (X86.sepConj_elim_left _ _)) ?_
  refine X86.Reaches.mono_post (fun pc' => by
      refine X86.sepConj_mono_right _ ?_
      refine X86.sepExists_elim fun rbOut => ?_
      refine X86.Entails.trans ?_ (X86.sepExists_intro _ rbOut); sep_perm)
    (sigaltstack_query_common hRetAddr hRetDef halign hdf hcap huss
      (Q := X86.sigAltStackOwn sas ∗ ∃ₛ spAtSys : BitVec 64, X86.ptsTo uoss .full (sas.toBytes spAtSys))
      fun rbSys hax hdi hsi hsp => ?_)
  dsimp only [X86Regs.readReg64] at hax hdi hsi hsp
  have hsiEq : rbSys.regs.get .rsi = uoss := hsi.trans huossEq
  have h := X86.Reaches.step_syscall_sigaltstack_query_uoss
    (onExit := onExit) (oom := oom) (onFault := onFault)
    (pc := pl.atomAddr sigaltstackAtomId + 0x23#64) (rb := rbSys) (sas := sas)
    hax hdi (by rw [hsiEq]; exact huossNe)
  rw [hsiEq] at h
  have hpc : pl.atomAddr sigaltstackAtomId + 0x23#64 + 2#64 = pl.atomAddr sigaltstackAtomId + 0x25#64 := by bv_omega
  rw [hpc] at h
  refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_) h
  refine X86.Entails.trans (by
      sep_perm :
      _ ⊢ ((⌜pc' = pl.atomAddr sigaltstackAtomId + 0x25#64⌝ ∗
          X86.Reaches.afterSyscallRegsOwn rbSys 0#64 ∗
          X86.sigAltStackOwn sas) ∗
        X86.ptsTo uoss .full (sas.toBytes (rbSys.regs.get .rsp)))) ?_
  refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepExists_intro (fun sp => X86.ptsTo uoss .full (sas.toBytes sp)) (rbSys.regs.get .rsp))) ?_
  sep_perm

/-- Verified `sigaltstack(uss, NULL)`. -/
theorem sigaltstack_set_null_fnSpecAt {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    (uss : BitVec 64) (qUss : Dfrac) (ussBs : List (BitVec 8)) (sas : AsmCore.SigAltStack)
    (hRetAddr : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtomId)
    (hRetDef : pl.isUndefWeakTarget (.sym "__syscall_ret" false) = false) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.atomAddr sigaltstackAtomId)
      (sigaltstackCodeBundle pl) (sigaltstackSetNullFnSpec uss qUss ussBs sas) := by
  intro rb retAddr cap halign hdf hcap
  dsimp only [sigaltstackSetNullFnSpec, sigaltstackCodeBundle] at hcap ⊢
  rw [readCallConvArgs_sysv6]; dsimp only []
  refine X86.Reaches.mono_pre (by
      sep_perm :
      _ ⊢ (⌜rb.readReg64 .rdi = uss ∧ rb.readReg64 .rsi = 0#64 ∧ uss ≠ 0#64 ∧
          ussBs.length = 24 ∧ uss.toNat + 24 ≤ 2 ^ 64 ∧
          (AsmCore.word32OfBytesLE ussBs 8 &&& 1#32) = 0#32 ∧
          ((AsmCore.word32OfBytesLE ussBs 8 &&& 2#32) ≠ 0#32 ∨
            X86.X86_MINSIGSTKSZ.toNat ≤ (AsmCore.word64OfBytesLE ussBs 16).toNat) ∧
          (∀ sp : BitVec 64, AtomSep.ValidSigAltStackSetAbi X86.X86_MINSIGSTKSZ.toNat sas sp ussBs)⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun ⟨hussEq, huoss0, hussNe, hlen24, hussLim, hnoOn, hdisOrSz, hvalid⟩ => ?_
  refine X86.Reaches.mono_pre (by
      refine X86.Entails.trans (by sep_perm : _ ⊢ ((CodeAtomLoaded sigaltstackAtom pl ∗ CodeAtomLoaded syscall_retAtom pl ∗
          X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
          X86.ptsTo uss qUss ussBs ∗ X86.sigAltStackOwn sas) ∗ _))
        (X86.sepConj_elim_left _ _)) ?_
  refine X86.Reaches.mono_post (fun pc' => by
      refine X86.sepConj_mono_right _ ?_
      refine X86.sepExists_elim fun rbOut => ?_
      refine X86.Entails.trans ?_ (X86.sepExists_intro _ rbOut); sep_perm)
    (sigaltstack_set_common hRetAddr hRetDef halign hdf hcap hussEq hussNe hlen24 hussLim hnoOn hdisOrSz
      (Q := X86.sigAltStackOwn (AtomSep.evalSigAltStackUpdate ussBs) ∗ X86.ptsTo uss qUss ussBs)
      fun rbSys hax hdi hsi _ => ?_)
  dsimp only [X86Regs.readReg64] at hax hdi hsi
  have h := X86.Reaches.step_syscall_sigaltstack_set_null
    (onExit := onExit) (oom := oom) (onFault := onFault)
    (pc := pl.atomAddr sigaltstackAtomId + 0x23#64) (rb := rbSys)
    (sas := sas) (qUss := qUss) (ussBs := ussBs)
    hax (by rw [hdi]; exact hussNe) (hvalid _) (hsi.trans huoss0)
  rw [hdi] at h
  have hpc : pl.atomAddr sigaltstackAtomId + 0x23#64 + 2#64 = pl.atomAddr sigaltstackAtomId + 0x25#64 := by bv_omega
  rw [hpc] at h
  exact X86.Reaches.conseq (by sep_perm) (fun _ => by sep_perm) h

/-- Verified `sigaltstack(uss, NULL)` framing `ptsToUninit sas.sp sas.size.toNat` so stack-region
    disjointness automatically proves `sas.onSigStack sp = false`. -/
theorem sigaltstack_set_null_disjoint_fnSpecAt {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    (uss : BitVec 64) (qUss : Dfrac) (ussBs : List (BitVec 8)) (sas : AsmCore.SigAltStack)
    (hRetAddr : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtomId)
    (hRetDef : pl.isUndefWeakTarget (.sym "__syscall_ret" false) = false) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.atomAddr sigaltstackAtomId)
      (sigaltstackCodeBundle pl) (sigaltstackSetNullDisjointFnSpec uss qUss ussBs sas) := by
  intro rb retAddr cap halign hdf hcap
  dsimp only [sigaltstackSetNullDisjointFnSpec, sigaltstackCodeBundle] at hcap ⊢
  rw [readCallConvArgs_sysv6]; dsimp only []
  refine X86.Reaches.mono_pre (by
      sep_perm :
      _ ⊢ (⌜rb.readReg64 .rdi = uss ∧ rb.readReg64 .rsi = 0#64 ∧ uss ≠ 0#64 ∧
          ussBs.length = 24 ∧ uss.toNat + 24 ≤ 2 ^ 64 ∧
          (AsmCore.word32OfBytesLE ussBs 8 &&& 1#32) = 0#32 ∧
          ((AsmCore.word32OfBytesLE ussBs 8 &&& 2#32) ≠ 0#32 ∨
            X86.X86_MINSIGSTKSZ.toNat ≤ (AsmCore.word64OfBytesLE ussBs 16).toNat) ∧
          (let ssSp    := AsmCore.word64OfBytesLE ussBs 0
           let ssFlags := AsmCore.word32OfBytesLE ussBs 8
           let ssSize  := AsmCore.word64OfBytesLE ussBs 16
           let ssMode  := ssFlags &&& ~~~AsmCore.SS_AUTODISARM
           ssMode = AsmCore.SS_DISABLE ∨
             ((ssMode = AsmCore.SS_ONSTACK ∨ ssMode = 0#32) ∧
               (X86.X86_MINSIGSTKSZ.toNat ≤ ssSize.toNat ∨
                 sas = { sp := ssSp, size := ssSize, ssFlags })))⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun ⟨hussEq, huoss0, hussNe, hlen24, hussLim, hnoOn, hdisOrSz, hmode⟩ => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes (rb.readReg64 .rsp) cap ∗ _)) ?_
  refine reaches_stackBytes_bounds fun hcapRsp h264 => ?_
  refine X86.Reaches.mono_pre (by
      sep_perm :
      _ ⊢ ((X86.ptsToUninit sas.sp sas.size.toNat ∗ X86.stackBytes (rb.readReg64 .rsp) cap) ∗ _)) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _
      (X86.extract_pers (show (X86.ptsToUninit sas.sp sas.size.toNat ∗ X86.stackBytes (rb.readReg64 .rsp) cap) ⊢ _ from
        X86.ptsToUninit_disjoint_uninit))) ?_
  refine X86.Reaches.mono_pre (by sep_perm) ?_
  refine X86.reaches_pure_elim fun hdisj => ?_
  have honFalse : sas.onSigStack (rb.readReg64 .rsp - 8#64) = false := by
    by_cases h : sas.onSigStack (rb.readReg64 .rsp - 8#64) = true
    · exfalso
      unfold AsmCore.SigAltStack.onSigStack at h
      simp only [Bool.and_eq_true, BitVec.ult, BitVec.ule, decide_eq_true_eq] at h
      have hlt : sas.sp.toNat < (rb.readReg64 .rsp - 8#64).toNat := h.1.2
      have hle : ((rb.readReg64 .rsp - 8#64) - sas.sp).toNat ≤ sas.size.toNat := h.2
      have hrspLt : (rb.readReg64 .rsp).toNat < 2 ^ 64 := (rb.readReg64 .rsp).isLt
      have hrsp8 : (rb.readReg64 .rsp - 8#64).toNat = (rb.readReg64 .rsp).toNat - 8 := by
        rw [BitVec.toNat_sub]; simp; omega
      have hrspCap : (rb.readReg64 .rsp - BitVec.ofNat 64 cap).toNat = (rb.readReg64 .rsp).toNat - cap := by
        have hmod : cap % 2 ^ 64 = cap := Nat.mod_eq_of_lt (by omega)
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat, hmod]; omega
      have hsub : ((rb.readReg64 .rsp - 8#64) - sas.sp).toNat = (rb.readReg64 .rsp - 8#64).toNat - sas.sp.toNat := by
        have hlt8 : (rb.readReg64 .rsp - 8#64).toNat < 2 ^ 64 := (rb.readReg64 .rsp - 8#64).isLt
        rw [BitVec.toNat_sub]; omega
      rw [hrspCap] at hdisj
      rw [hsub] at hle
      omega
    · exact Bool.eq_false_iff.mpr h
  refine X86.Reaches.mono_pre (by
      refine X86.Entails.trans (by sep_perm : _ ⊢ ((CodeAtomLoaded sigaltstackAtom pl ∗ CodeAtomLoaded syscall_retAtom pl ∗
          X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
          X86.ptsTo uss qUss ussBs ∗ (X86.sigAltStackOwn sas ∗ X86.ptsToUninit sas.sp sas.size.toNat)) ∗ _))
        (X86.sepConj_elim_left _ _)) ?_
  refine X86.Reaches.mono_post (fun pc' => by
      refine X86.sepConj_mono_right _ ?_
      refine X86.sepExists_elim fun rbOut => ?_
      refine X86.Entails.trans ?_ (X86.sepExists_intro _ rbOut); sep_perm)
    (sigaltstack_set_common hRetAddr hRetDef halign hdf hcap hussEq hussNe hlen24 hussLim hnoOn hdisOrSz
      (P := X86.sigAltStackOwn sas ∗ X86.ptsToUninit sas.sp sas.size.toNat)
      (Q := X86.sigAltStackOwn (AtomSep.evalSigAltStackUpdate ussBs) ∗ X86.ptsTo uss qUss ussBs ∗
            X86.ptsToUninit sas.sp sas.size.toNat)
      fun rbSys hax hdi hsi hsp => ?_)
  dsimp only [X86Regs.readReg64] at hax hdi hsi hsp
  have hvalidSys : AtomSep.ValidSigAltStackSetAbi X86.X86_MINSIGSTKSZ.toNat sas (rbSys.regs.get .rsp) ussBs :=
    ⟨hlen24, by rw [hsp]; exact honFalse, hmode⟩
  have h := X86.Reaches.step_syscall_sigaltstack_set_null
    (onExit := onExit) (oom := oom) (onFault := onFault)
    (pc := pl.atomAddr sigaltstackAtomId + 0x23#64) (rb := rbSys)
    (sas := sas) (qUss := qUss) (ussBs := ussBs)
    hax (by rw [hdi]; exact hussNe) hvalidSys (hsi.trans huoss0)
  rw [hdi] at h
  have hpc : pl.atomAddr sigaltstackAtomId + 0x23#64 + 2#64 = pl.atomAddr sigaltstackAtomId + 0x25#64 := by bv_omega
  rw [hpc] at h
  exact X86.Reaches.conseq (by sep_perm) (fun _ => by sep_perm)
    (X86.Reaches.frame (X86.ptsToUninit sas.sp sas.size.toNat) h)

/-- Verified `sigaltstack(uss, uoss)`. -/
theorem sigaltstack_set_uoss_fnSpecAt {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    (uss uoss : BitVec 64) (qUss : Dfrac) (ussBs : List (BitVec 8)) (sas : AsmCore.SigAltStack)
    (hRetAddr : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtomId)
    (hRetDef : pl.isUndefWeakTarget (.sym "__syscall_ret" false) = false) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.atomAddr sigaltstackAtomId)
      (sigaltstackCodeBundle pl) (sigaltstackSetUossFnSpec uss uoss qUss ussBs sas) := by
  intro rb retAddr cap halign hdf hcap
  dsimp only [sigaltstackSetUossFnSpec, sigaltstackCodeBundle] at hcap ⊢
  rw [readCallConvArgs_sysv6]; dsimp only []
  refine X86.Reaches.mono_pre (by
      sep_perm :
      _ ⊢ (⌜rb.readReg64 .rdi = uss ∧ rb.readReg64 .rsi = uoss ∧ uss ≠ 0#64 ∧ uoss ≠ 0#64 ∧
          ussBs.length = 24 ∧ uss.toNat + 24 ≤ 2 ^ 64 ∧
          (AsmCore.word32OfBytesLE ussBs 8 &&& 1#32) = 0#32 ∧
          ((AsmCore.word32OfBytesLE ussBs 8 &&& 2#32) ≠ 0#32 ∨
            X86.X86_MINSIGSTKSZ.toNat ≤ (AsmCore.word64OfBytesLE ussBs 16).toNat) ∧
          (∀ sp : BitVec 64, AtomSep.ValidSigAltStackSetAbi X86.X86_MINSIGSTKSZ.toNat sas sp ussBs)⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun ⟨hussEq, huossEq, hussNe, huossNe, hlen24, hussLim, hnoOn, hdisOrSz, hvalid⟩ => ?_
  refine X86.Reaches.mono_pre (by
      refine X86.Entails.trans (by sep_perm : _ ⊢ ((CodeAtomLoaded sigaltstackAtom pl ∗ CodeAtomLoaded syscall_retAtom pl ∗
          X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
          X86.ptsTo uss qUss ussBs ∗ (X86.sigAltStackOwn sas ∗ X86.ptsToUninit uoss 24)) ∗ _))
        (X86.sepConj_elim_left _ _)) ?_
  refine X86.Reaches.mono_post (fun pc' => by
      refine X86.sepConj_mono_right _ ?_
      refine X86.sepExists_elim fun rbOut => ?_
      refine X86.Entails.trans ?_ (X86.sepExists_intro _ rbOut); sep_perm)
    (sigaltstack_set_common hRetAddr hRetDef halign hdf hcap hussEq hussNe hlen24 hussLim hnoOn hdisOrSz
      (Q := X86.ptsTo uss qUss ussBs ∗ X86.sigAltStackOwn (AtomSep.evalSigAltStackUpdate ussBs) ∗
        ∃ₛ spAtSys : BitVec 64, X86.ptsTo uoss .full (sas.toBytes spAtSys))
      fun rbSys hax hdi hsi _ => ?_)
  dsimp only [X86Regs.readReg64] at hax hdi hsi
  have hsiEq : rbSys.regs.get .rsi = uoss := hsi.trans huossEq
  have h := X86.Reaches.step_syscall_sigaltstack_set_uoss
    (onExit := onExit) (oom := oom) (onFault := onFault)
    (pc := pl.atomAddr sigaltstackAtomId + 0x23#64) (rb := rbSys)
    (sas := sas) (qUss := qUss) (ussBs := ussBs)
    hax (by rw [hdi]; exact hussNe) (hvalid _) (by rw [hsiEq]; exact huossNe)
  rw [hdi, hsiEq] at h
  have hpc : pl.atomAddr sigaltstackAtomId + 0x23#64 + 2#64 = pl.atomAddr sigaltstackAtomId + 0x25#64 := by bv_omega
  rw [hpc] at h
  refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_) h
  refine X86.Entails.trans (by
      sep_perm :
      _ ⊢ ((⌜pc' = pl.atomAddr sigaltstackAtomId + 0x25#64⌝ ∗
          X86.Reaches.afterSyscallRegsOwn rbSys 0#64 ∗
          X86.sigAltStackOwn (AtomSep.evalSigAltStackUpdate ussBs) ∗ X86.ptsTo uss qUss ussBs) ∗
        X86.ptsTo uoss .full (sas.toBytes (rbSys.regs.get .rsp)))) ?_
  refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepExists_intro (fun sp => X86.ptsTo uoss .full (sas.toBytes sp)) (rbSys.regs.get .rsp))) ?_
  sep_perm

/-! ## 7. Verified `raise(SIGABRT)` and `abort()` -/

end

private theorem raise_sigabrt_prefix {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    {rb : X86Regs} {retAddr tp mask pend : BitVec 64} {cap : Nat} {dqFs qTid : Dfrac}
    {Frame : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hpl : MuslRustX86SignalPlacement pl)
    (halign : X86.rspAlignedEntry (rb.readReg64 .rsp))
    (hdf : rb.rflags.df = false) (hcap : 168 ≤ cap)
    (hsig : (rb.readReg64 .rdi).truncate 32 = AsmCore.LINUX_SIGABRT)
    (hpendBlk : (pend &&& ~~~((mask ||| muslAppMaskRaw) &&& ~~~AsmCore.SIG_UNBLOCKABLE_MASK)) = 0#64)
    (hcont : ∀ (slice : List (BitVec 8)) (rbRestore : X86Regs)
        (rsp1 rsp2 rsp3 rsp4 : BitVec 64),
      codeAtomRealizesSlice raiseAtom pl slice = true →
      rsp1 = rb.readReg64 .rsp - 8#64 →
      rsp2 = rb.readReg64 .rsp - 16#64 →
      rsp3 = rb.readReg64 .rsp - 0x98#64 →
      rsp4 = rb.readReg64 .rsp - 0xa0#64 →
      rsp3 ≠ 0#64 →
      X86.rspAlignedEntry rsp4 →
      (rb.readReg64 .rsp).toNat ≥ cap →
      rbRestore.readReg64 .rdi = rsp3 →
      rbRestore.readReg64 .rbx = 0#64 →
      rbRestore.readReg64 .rbp = rsp3 →
      rbRestore.readReg64 .rsp = rsp4 →
      rbRestore.rflags.df = false →
      (∀ r ∈ [Reg64.r12, .r13, .r14, .r15], rbRestore.readReg64 r = rb.readReg64 r) →
      X86.Reaches (pureMemCfg onExit oom onFault) (pl.atomAddr restore_sigsAtomId)
        (X86.codeAt (pl.atomAddr raiseAtomId) slice ∗ restoreSigsCodeBundle pl ∗
          X86.regsOwn rbRestore ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          X86.ptsToU64 rsp1 .full (rb.readReg64 .rbp) ∗
          X86.ptsToU64 rsp2 .full (rb.readReg64 .rbx) ∗
          X86.ptsTo rsp3 .full (AsmCore.leBytes64 mask) ∗
          X86.ptsToUninit (rsp3 + 8#64) 128 ∗
          X86.retSlot rsp4 (pl.atomAddr raiseAtomId + 0x40#64) ∗
          X86.stackBytes rsp4 (cap - 160) ∗
          X86.sigMaskOwn ((mask ||| muslAppMaskRaw) &&& ~~~AsmCore.SIG_UNBLOCKABLE_MASK) ∗
          X86.sigPendingOwn (pend ||| AsmCore.SIGABRT_MASK) ∗
          X86.fsBaseOwnAt dqFs tp ∗ TlsSelfPtr tp ∗ X86.ptsToU32 (tp + 0x30#64) qTid 1#32 ∗
          Frame) post) :
    X86.Reaches (pureMemCfg onExit oom onFault) (pl.atomAddr raiseAtomId)
      (raiseCodeBundle pl ∗ X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗
        X86.sigMaskOwn mask ∗ X86.sigPendingOwn pend ∗
        X86.fsBaseOwnAt dqFs tp ∗ TlsSelfPtr tp ∗ X86.ptsToU32 (tp + 0x30#64) qTid 1#32 ∗
        Frame) post := by
  let cfg := pureMemCfg onExit oom onFault
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => rfl
  let base := pl.atomAddr raiseAtomId
  let rsp := rb.readReg64 .rsp
  dsimp only [raiseCodeBundle]
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp cap ∗ _)) ?_
  refine reaches_stackBytes_bounds fun hcapRsp h264 => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (CodeAtomLoaded raiseAtom pl ∗ _)) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  have hidEq : X86.codeAt (pl.atomAddr raiseAtom.id) slice = X86.codeAt base slice := rfl
  refine X86.Reaches.mono_pre (by rw [hidEq]; exact X86.Entails.rfl) ?_
  have hlen : slice.length = 76 := (codeAtomRealizesSlice_bounds hreal).1
  have hrelEq : raiseAtom.relocs = [
      { offset := 0x12, kind := .plt32, target := .sym "__block_app_sigs" false, addend := -4 },
      { offset := 0x31, kind := .plt32, target := .sym "__syscall_ret" false, addend := -4 },
      { offset := 0x3c, kind := .plt32, target := .sym "__restore_sigs" false, addend := -4 }] := by decide +kernel
  have hTgtBlk : (base + 0x16#64) + (X86.Obj.word32OfBytesLE slice 0x12).signExtend 64 =
      pl.atomAddr block_app_sigsAtomId := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x12, kind := .plt32, target := .sym "__block_app_sigs" false, addend := -4 })
      (by rw [hrelEq]; decide) (Or.inr rfl)
      (fun r1 hr1 => by rw [hrelEq] at hr1; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr1; rcases hr1 with rfl | rfl | rfl <;> decide)
      hpl.blockAppDef 0x16
    dsimp only at h; refine h.trans ?_; change pl.symAddr "__block_app_sigs" + 0#64 = _
    rw [BitVec.add_zero, hpl.blockAppAddr]
  have hTgtRet : (base + 0x35#64) + (X86.Obj.word32OfBytesLE slice 0x31).signExtend 64 =
      pl.atomAddr syscall_retAtomId := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x31, kind := .plt32, target := .sym "__syscall_ret" false, addend := -4 })
      (by rw [hrelEq]; decide) (Or.inr rfl)
      (fun r1 hr1 => by rw [hrelEq] at hr1; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr1; rcases hr1 with rfl | rfl | rfl <;> decide)
      hpl.syscallRetDef 0x35
    dsimp only at h; refine h.trans ?_; change pl.symAddr "__syscall_ret" + 0#64 = _
    rw [BitVec.add_zero, hpl.syscallRetAddr]
  have hTgtRes : (base + 0x40#64) + (X86.Obj.word32OfBytesLE slice 0x3c).signExtend 64 =
      pl.atomAddr restore_sigsAtomId := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x3c, kind := .plt32, target := .sym "__restore_sigs" false, addend := -4 })
      (by rw [hrelEq]; decide) (Or.inr rfl)
      (fun r1 hr1 => by rw [hrelEq] at hr1; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr1; rcases hr1 with rfl | rfl | rfl <;> decide)
      hpl.restoreSigsDef 0x40
    dsimp only at h; refine h.trans ?_; change pl.symAddr "__restore_sigs" + 0#64 = _
    rw [BitVec.add_zero, hpl.restoreSigsAddr]
  obtain ⟨a0, a1, a2, a3, hABs, hAW⟩ := slice_word32_take4 (slice := slice) (off := 0x12) (by omega)
  obtain ⟨r0, r1, r2, r3, hRBs, hRW⟩ := slice_word32_take4 (slice := slice) (off := 0x31) (by omega)
  obtain ⟨s0, s1, s2, s3, hSBs, hSW⟩ := slice_word32_take4 (slice := slice) (off := 0x3c) (by omega)
  have hno : ∀ off len sub, off + len ≤ 76 → sliceHasNoReloc raiseAtom.relocs off len = true →
      (raiseAtom.bytes.drop off).take len = sub →
      X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 off) sub :=
    fun off len sub hle hdisj hsub => codeAt_atom_noReloc_eq hreal hdisj hle hsub
  have mkCall : ∀ off d0 d1 d2 d3, off + 5 ≤ 76 → sliceHasNoReloc raiseAtom.relocs off 1 = true →
      (raiseAtom.bytes.drop off).take 1 = [0xe8#8] → (slice.drop (off + 1)).take 4 = [d0, d1, d2, d3] →
      X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 off) [0xe8#8, d0, d1, d2, d3] := by
    intro off d0 d1 d2 d3 hle hnr hop hd
    have h := codeAt_atom_subslice hreal (off := off) (len := 5) hle
    have hsp := list_take_split slice off 1 4
    have hop' : (slice.drop off).take 1 = [0xe8#8] := (codeAtomRealizesSlice_slice_eq_of_bool hreal hnr).trans hop
    rw [hsp, hop', hd] at h; exact h
  have hc00 : X86.codeAt base slice ⊢ X86.codeAt base [0x55#8] := by
    have h := hno 0 1 [0x55#8] (by decide) (by decide) (by decide); rw [BitVec.add_zero] at h; exact h
  have hc01 := hno 1 1 [0x53#8] (by decide) (by decide) (by decide)
  have hc02 := hno 2 2 [0x89#8, 0xfb#8] (by decide) (by decide) (by decide)
  have hc04 := hno 4 7 [0x48#8, 0x81#8, 0xec#8, 0x88#8, 0x00#8, 0x00#8, 0x00#8] (by decide) (by decide) (by decide)
  have hc0b := hno 0x0b 3 [0x48#8, 0x89#8, 0xe5#8] (by decide) (by decide) (by decide)
  have hc0e := hno 0x0e 3 [0x48#8, 0x89#8, 0xef#8] (by decide) (by decide) (by decide)
  have hc11 := mkCall 0x11 a0 a1 a2 a3 (by decide) (by decide) (by decide) hABs
  have hc16 := hno 0x16 3 [0x48#8, 0x63#8, 0xf3#8] (by decide) (by decide) (by decide)
  have hc19 := hno 0x19 9 [0x64#8, 0x48#8, 0x8b#8, 0x04#8, 0x25#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8] (by decide) (by decide) (by decide)
  have hc22 := hno 0x22 4 [0x48#8, 0x63#8, 0x78#8, 0x30#8] (by decide) (by decide) (by decide)
  have hc26 := hno 0x26 5 [0xb8#8, 0xc8#8, 0x00#8, 0x00#8, 0x00#8] (by decide) (by decide) (by decide)
  have hc2b := hno 0x2b 2 X86.Reaches.syscallBytes (by decide) (by decide) (by decide)
  have hc2d := hno 0x2d 3 [0x48#8, 0x89#8, 0xc7#8] (by decide) (by decide) (by decide)
  have hc30 := mkCall 0x30 r0 r1 r2 r3 (by decide) (by decide) (by decide) hRBs
  have hc35 := hno 0x35 3 [0x48#8, 0x89#8, 0xef#8] (by decide) (by decide) (by decide)
  have hc38 := hno 0x38 3 [0x48#8, 0x89#8, 0xc3#8] (by decide) (by decide) (by decide)
  have hc3b := mkCall 0x3b s0 s1 s2 s3 (by decide) (by decide) (by decide) hSBs
  let rsp1 := rsp - 8#64
  let rsp2 := rsp - 16#64
  let rsp3 := rsp - 0x98#64
  let rsp4 := rsp - 0xa0#64
  have hrsp3Ne : rsp3 ≠ 0#64 := by
    have h3 : rsp3.toNat = rsp.toNat - 152 := bv64_toNat_sub_of_le (by omega)
    intro heq; rw [heq] at h3; simp at h3; omega
  have hAlign4 : X86.rspAlignedEntry rsp4 := by
    unfold X86.rspAlignedEntry at halign ⊢; change rsp.toNat % 16 = 8 at halign
    have h4 : rsp4.toNat = rsp.toNat - 160 := bv64_toNat_sub_of_le (by omega)
    omega
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp cap ∗ _)) ?_
  refine split_stackBytes_pre (by omega : 8 ≤ cap) h264 ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp1 (cap - 8) ∗ _)) ?_
  refine split_stackBytes_pre (by omega : 8 ≤ cap - 8) (by omega) ?_
  have hr2 : rsp1 - 8#64 = rsp2 := bv64_sub_sub_8 rsp 8
  rw [hr2]
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp2 (cap - 8 - 8) ∗ _)) ?_
  have hsb136 : X86.stackBytes rsp2 (cap - 8 - 8) =
      X86.stackBytes (rsp2 - BitVec.ofNat 64 136) (cap - 8 - 8 - 136) ∗
      X86.ptsToUninit (rsp2 - BitVec.ofNat 64 136) 136 :=
    X86.stackBytes_split_eq (by omega) (by omega)
  refine X86.Reaches.mono_pre (by rw [hsb136]; exact X86.Entails.rfl) ?_
  have hr3 : rsp2 - BitVec.ofNat 64 136 = rsp3 := by dsimp only [rsp2, rsp3]; bv_omega
  rw [hr3]
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp3 (cap - 8 - 8 - 136) ∗ _)) ?_
  refine split_stackBytes_pre (by omega : 8 ≤ cap - 8 - 8 - 136) (by omega) ?_
  have hr4 : rsp3 - 8#64 = rsp4 := by dsimp only [rsp3, rsp4]; bv_omega
  have hc4 : cap - 8 - 8 - 136 - 8 = cap - 160 := by omega
  rw [hr4, hc4]
  have h136Split : X86.ptsToUninit rsp3 136 = X86.ptsToUninit rsp3 8 ∗ X86.ptsToUninit (rsp3 + 8#64) 128 := by
    have hr3Lim : rsp3.toNat + 136 ≤ 2 ^ 64 := by
      have h3 : rsp3.toNat = rsp.toNat - 152 := bv64_toNat_sub_of_le (by omega)
      have := rsp.isLt; omega
    simpa [bv64_add_ofNat] using X86.ptsToUninit_add (addr := rsp3) (n := 8) (m := 128) (by omega)
  refine X86.Reaches.mono_pre (by rw [h136Split]; exact X86.Entails.rfl) ?_
  -- 00: push %rbp; 01: push %rbx; 02: mov %edi, %ebx; 04: sub $0x88, %rsp; 0b: mov %rsp, %rbp; 0e: mov %rbp, %rdi
  let rb1 := rb.writeReg64 .rsp rsp1
  refine step_bind hc00 (by
      have h := step_push_reg64 (cfg := cfg) (pc := base) (bs := [0x55#8]) (src := .rbp) (rb := rb)
        (hext _) (by decide) (by decide) (by decide)
      simpa [rb1, rsp1, rsp, bv64_add_ofNat] using h) (by sep_perm) ?_
  let rb2 := rb1.writeReg64 .rsp rsp2
  refine step_bind hc01 (by
      have h := step_push_reg64 (cfg := cfg) (pc := base + 1#64) (bs := [0x53#8]) (src := .rbx) (rb := rb1)
        (hext _) (by decide) (by decide) (by decide)
      have hsp' : rb1.readReg64 .rsp - 8#64 = rsp2 := hr2
      have hbx' : rb1.readReg64 .rbx = rb.readReg64 .rbx := rfl
      simpa [rb2, hsp', hbx', bv64_add_ofNat] using h) (by sep_perm) ?_
  let rb3 := rb2.writeReg64 .rbx 6#64
  refine step_bind hc02 (by
      have h := step_mov_reg32_reg32 (cfg := cfg) (pc := base + 2#64)
        (bs := [0x89#8, 0xfb#8]) (dst := .rbx) (src := .rdi) (rb := rb2)
        (hext _) (by decide) (by decide) (by decide)
      have h6 : ((rb2.readReg64 .rdi).truncate 32).zeroExtend 64 = 6#64 := by
        change ((rb.readReg64 .rdi).truncate 32).zeroExtend 64 = 6#64
        rw [hsig]; rfl
      simpa [rb3, h6, bv64_add_ofNat] using h) (by sep_perm) ?_
  let rb4 := (rb3.writeReg64 .rsp rsp3).setRFlags
    (computeSub .Q64 (rb3.readReg64 .rsp) 0x88#64 false rb3.rflags.df).2
  have hdf4 : rb4.rflags.df = false := by dsimp only [rb4, computeSub]; exact hdf
  refine step_bind hc04 (by
      have h := step_sub_reg64_imm (cfg := cfg) (pc := base + 4#64) (imm := 0x88#64)
        (bs := [0x48#8, 0x81#8, 0xec#8, 0x88#8, 0x00#8, 0x00#8, 0x00#8]) (r := .rsp) (rb := rb3)
        (hext _) (by decide) (by decide) (by decide)
      have ha : rb3.readReg64 .rsp - 0x88#64 = rsp3 := hr3
      simpa [rb4, ha, bv64_add_ofNat] using h) (by sep_perm) ?_
  let rb5 := rb4.writeReg64 .rbp rsp3
  refine step_bind hc0b (step_mov64_eq (rb := rb4) (rb' := rb5) (dst := .rbp) (src := .rsp)
    (hext _) (by decide) (by decide) (by decide) (bv64_add_ofNat _ _ _) rfl rfl) (by sep_perm) ?_
  let rb6 := rb5.writeReg64 .rdi rsp3
  refine step_bind hc0e (step_mov64_eq (rb := rb5) (rb' := rb6) (dst := .rdi) (src := .rbp)
    (hext _) (by decide) (by decide) (by decide) (bv64_add_ofNat _ _ _) rfl rfl) (by sep_perm) ?_
  -- 11: call __block_app_sigs(&set)
  let rbCall1 := rb6.writeReg64 .rsp rsp4
  have hs11 : X86.Reaches cfg (base + 0x11#64)
      (X86.codeAt (base + 0x11#64) [0xe8#8, a0, a1, a2, a3] ∗ X86.regsOwn rb6 ∗ X86.ptsToUninit rsp4 8)
      (fun pc' => ⌜pc' = pl.atomAddr block_app_sigsAtomId⌝ ∗ X86.regsOwn rbCall1 ∗
        X86.retSlot rsp4 (base + 0x16#64)) := by
    have h := step_call_rel (cfg := cfg) (pc := base + 0x11#64)
      (disp := (X86.Obj.word32OfBytesLE [a0, a1, a2, a3] 0).signExtend 64)
      (bs := [0xe8#8, a0, a1, a2, a3]) (rb := rb6) (hext _) (by simp) (by simp) (decode_callRel_5 a0 a1 a2 a3)
    dsimp only [List.length_cons, List.length_nil] at h
    have hsp : rb6.readReg64 .rsp - 8#64 = rsp4 := hr4
    rw [hsp, hAW, bv64_add_ofNat, hTgtBlk] at h; simpa [rbCall1, X86.retSlot] using h
  refine step_bind hc11 hs11 (by sep_perm) ?_
  have htd : X86.emp ⊢ tlsRes none ∗ x86V4Arch.ditInv .erased := by
    dsimp only [tlsRes, x86V4Arch, x86V4ArchWith]; sep_perm
  have hblk := block_app_sigs_old_uninit_fnSpecAt (onExit := onExit) (oom := oom) (onFault := onFault)
    (pl := pl) rsp3 mask pend hpl.appMaskNe rbCall1 (base + 0x16#64) (cap - 160) hAlign4 hdf4
    (by dsimp only [blockAppSigsOldUninitFnSpec]; omega)
  dsimp only [blockAppSigsOldUninitFnSpec] at hblk
  rw [readCallConvArgs_sysv6] at hblk; dsimp only [] at hblk
  have hrspCall1 : rbCall1.readReg64 .rsp = rsp4 := rfl
  rw [hrspCall1] at hblk
  have hblkPure : rbCall1.readReg64 .rdi = rsp3 ∧ rsp3 ≠ 0#64 ∧
      (pend &&& ~~~((mask ||| muslAppMaskRaw) &&& ~~~AsmCore.SIG_UNBLOCKABLE_MASK)) = 0#64 :=
    ⟨rfl, hrsp3Ne, hpendBlk⟩
  refine X86.Reaches.bind_at
    (X86.Reaches.conseq (by
        refine X86.Entails.trans (X86.Entails.of_eq (X86.emp_sepConj _).symm) ?_
        refine X86.Entails.trans (X86.sepConj_mono_left _ htd) ?_
        refine X86.Entails.trans (X86.pure_sepConj_intro_left hblkPure X86.Entails.rfl) ?_
        sep_perm)
      (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
      (X86.Reaches.frame _ hblk)) ?_
  refine X86.Reaches.mono_pre (by
      sep_perm :
      _ ⊢ ((∃ₛ rb7 : X86Regs,
          ⌜SysvPreserved sysv6Cc rbCall1 rb7⌝ ∗
          X86.regsOwn rb7 ∗ X86.retSlot rsp4 (base + 0x16#64) ∗
          X86.stackBytes rsp4 (cap - 160) ∗
          X86.sigMaskOwn ((mask ||| muslAppMaskRaw) &&& ~~~AsmCore.SIG_UNBLOCKABLE_MASK) ∗
          X86.sigPendingOwn pend ∗ X86.ptsTo rsp3 .full (AsmCore.leBytes64 mask)) ∗ _)) ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun rb7 => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜SysvPreserved sysv6Cc rbCall1 rb7⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hpres7 => ?_
  have hrsp7 : rb7.readReg64 .rsp = rsp3 := by
    have h := hpres7.1; change rb7.readReg64 .rsp = rsp4 + 8#64 at h
    rw [h]; dsimp only [rsp4, rsp3]; bv_omega
  have hdf7 : rb7.rflags.df = false := hpres7.2.1.trans hdf4
  have hbx7 : rb7.readReg64 .rbx = 6#64 := sysvPreserved_reg hpres7 .rbx
  have hbp7 : rb7.readReg64 .rbp = rsp3 := sysvPreserved_reg hpres7 .rbp
  -- 16: movslq %ebx, %rsi; 19: mov %fs:0x0, %rax; 22: movslq 0x30(%rax), %rdi; 26: mov $0xc8, %eax; 2b: syscall
  let rb8 := rb7.writeReg64 .rsi 6#64
  refine step_bind hc16 (by
      have h := step_movsxd_reg64_reg32 (cfg := cfg) (pc := base + 0x16#64)
        (bs := [0x48#8, 0x63#8, 0xf3#8]) (dst := .rsi) (src := .rbx) (rb := rb7)
        (hext _) (by decide) (by decide) (by decide)
      have h6 : ((rb7.readReg64 .rbx).truncate 32).signExtend 64 = 6#64 := by rw [hbx7]; rfl
      simpa [rb8, h6, bv64_add_ofNat] using h) (by sep_perm) ?_
  let rb9 := rb8.writeReg64 .rax tp
  refine step_bind hc19 (by
      have h := step_mov_rax_fs0 (cfg := cfg) (pc := base + 0x19#64) (fsVal := tp) (v := tp)
        (rb := rb8) (dqFs := dqFs) (q := .discarded) (hext _)
      simpa [rb9, TlsSelfPtr, bv64_add_ofNat] using h) (by dsimp only [TlsSelfPtr]; sep_perm) ?_
  let rb10 := rb9.writeReg64 .rdi 1#64
  refine step_bind hc22 (by
      have h := step_movsxd_reg64_mem32 (cfg := cfg) (pc := base + 0x22#64) (disp := 0x30#64)
        (bs := [0x48#8, 0x63#8, 0x78#8, 0x30#8]) (dst := .rdi) (base := .rax) (rb := rb9)
        (q := qTid) (v := 1#32) (hext _) (by decide) (by decide) (by decide)
      have hax9 : rb9.readReg64 .rax = tp := rfl
      rw [hax9] at h
      simpa [rb10, bv64_add_ofNat] using h) (by sep_perm) ?_
  let rb11 := rb10.writeReg64 .rax 0xc8#64
  refine step_bind hc26 (by
      have h := step_mov_reg32_imm (cfg := cfg) (pc := base + 0x26#64) (imm := 0xc8#64)
        (bs := [0xb8#8, 0xc8#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .rax) (rb := rb10)
        (hext _) (by decide) (by decide) (by decide)
      simpa [rb11, bv64_add_ofNat] using h) (by sep_perm) ?_
  -- 2b: tkill(1, 6) with SIGABRT blocked
  have hs2b := X86.Reaches.step_syscall_tkill_sigabrt_blocked
    (onExit := onExit) (oom := oom) (onFault := onFault)
    (pc := base + 0x2b#64) (rb := rb11)
    (mask := (mask ||| muslAppMaskRaw) &&& ~~~AsmCore.SIG_UNBLOCKABLE_MASK) (pend := pend)
    rfl rfl rfl (app_mask_blocks_sigabrt mask)
  have hpc2d : base + 0x2b#64 + 2#64 = base + 0x2d#64 := by bv_omega
  rw [hpc2d] at hs2b
  refine step_bind hc2b hs2b (by sep_perm) ?_
  rw [X86.sepConj_assoc]
  refine X86.Reaches.exists_in_ctx fun rcx' => X86.Reaches.exists_in_ctx fun r11' => ?_
  let rb12 := X86.Reaches.afterSyscallRegs rb11 rcx' r11' 0#64
  -- 2d: mov %rax, %rdi; 30: call __syscall_ret(0)
  let rb13 := rb12.writeReg64 .rdi 0#64
  refine step_bind hc2d (step_mov64_eq (rb := rb12) (rb' := rb13) (dst := .rdi) (src := .rax)
    (hext _) (by decide) (by decide) (by decide) (bv64_add_ofNat _ _ _) rfl rfl) (by sep_perm) ?_
  let rbCall2 := rb13.writeReg64 .rsp rsp4
  refine reclaim_ptsTo_pre (addr := rsp4) (bs := AsmCore.leBytes64 (base + 0x16#64))
    (by dsimp only [X86.retSlot, X86.ptsToU64]; sep_perm) ?_
  rw [AtomSep.Pure.leBytes64_length]
  have hs30 : X86.Reaches cfg (base + 0x30#64)
      (X86.codeAt (base + 0x30#64) [0xe8#8, r0, r1, r2, r3] ∗ X86.regsOwn rb13 ∗ X86.ptsToUninit rsp4 8)
      (fun pc' => ⌜pc' = pl.atomAddr syscall_retAtomId⌝ ∗ X86.regsOwn rbCall2 ∗
        X86.retSlot rsp4 (base + 0x35#64)) := by
    have h := step_call_rel (cfg := cfg) (pc := base + 0x30#64)
      (disp := (X86.Obj.word32OfBytesLE [r0, r1, r2, r3] 0).signExtend 64)
      (bs := [0xe8#8, r0, r1, r2, r3]) (rb := rb13) (hext _) (by simp) (by simp) (decode_callRel_5 r0 r1 r2 r3)
    dsimp only [List.length_cons, List.length_nil] at h
    have hsp : rb13.readReg64 .rsp - 8#64 = rsp4 := by change rb7.readReg64 .rsp - 8#64 = _; rw [hrsp7]; exact hr4
    rw [hsp, hRW, bv64_add_ofNat, hTgtRet] at h; simpa [rbCall2, X86.retSlot] using h
  refine step_bind hc30 hs30 (by sep_perm) ?_
  have hret := syscall_ret_ok_fnSpecAt (cfg := cfg) (pl := pl) (r := 0#64) rfl
    rbCall2 (base + 0x35#64) (cap - 160) hAlign4 hdf7 (by dsimp only [syscallRetOkFnSpec]; omega)
  dsimp only [syscallRetOkFnSpec] at hret
  rw [readCallConvArgs_sysv6] at hret; dsimp only [] at hret
  have hrspCall2 : rbCall2.readReg64 .rsp = rsp4 := rfl
  rw [hrspCall2] at hret
  have h0lt : rbCall2.readReg64 .rdi = 0#64 ∧ (0#64 : BitVec 64) < syscallErrThreshold := ⟨rfl, by decide⟩
  -- Prune duplicated persistent `codeAt` conjuncts to keep `sep_perm` fast
  refine X86.Reaches.mono_pre (by
      refine X86.Entails.trans (by
          dsimp only [X86.retSlot, X86.ptsToU64, TlsSelfPtr]
          sep_perm :
          _ ⊢ ((X86.codeAt base slice ∗ CodeAtomLoaded syscall_retAtom pl ∗
            restoreSigsCodeBundle pl ∗ X86.regsOwn rbCall2 ∗
            X86.retSlot rsp4 (base + 0x35#64) ∗ X86.stackBytes rsp4 (cap - 160) ∗
            X86.ptsTo rsp3 .full (AsmCore.leBytes64 mask) ∗
            X86.ptsToUninit (rsp3 + 8#64) 128 ∗
            X86.ptsToU64 rsp2 .full (rb.readReg64 .rbx) ∗
            X86.ptsToU64 rsp1 .full (rb.readReg64 .rbp) ∗
            X86.retSlot rsp retAddr ∗
            X86.sigMaskOwn ((mask ||| muslAppMaskRaw) &&& ~~~AsmCore.SIG_UNBLOCKABLE_MASK) ∗
            X86.sigPendingOwn (pend ||| AsmCore.SIGABRT_MASK) ∗
            X86.fsBaseOwnAt dqFs tp ∗ TlsSelfPtr tp ∗ X86.ptsToU32 (tp + 0x30#64) qTid 1#32 ∗ Frame) ∗ _))
        (X86.sepConj_elim_left _ _)) ?_
  refine X86.Reaches.bind_at
    (X86.Reaches.conseq (by
        refine X86.Entails.trans (X86.Entails.of_eq (X86.emp_sepConj _).symm) ?_
        refine X86.Entails.trans (X86.sepConj_mono_left _ htd) ?_
        refine X86.Entails.trans (X86.pure_sepConj_intro_left h0lt X86.Entails.rfl) ?_
        sep_perm)
      (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
      (X86.Reaches.frame _ hret)) ?_
  refine X86.Reaches.mono_pre (by
      sep_perm :
      _ ⊢ ((∃ₛ rb14 : X86Regs,
          ⌜SysvPreserved sysv6Cc rbCall2 rb14⌝ ∗
          X86.regsOwn rb14 ∗ X86.retSlot rsp4 (base + 0x35#64) ∗
          X86.stackBytes rsp4 (cap - 160) ∗
          ⌜readCallConvRets sysv6Cc rb14 = [.int .w64 0#64]⌝) ∗ _)) ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun rb14 => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜SysvPreserved sysv6Cc rbCall2 rb14⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hpres14 => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜readCallConvRets sysv6Cc rb14 = [.int .w64 0#64]⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hret14 => ?_
  have hrsp14 : rb14.readReg64 .rsp = rsp3 := by
    have h := hpres14.1; change rb14.readReg64 .rsp = rsp4 + 8#64 at h
    rw [h]; exact bv64_sub160_add8 rsp
  have hdf14 : rb14.rflags.df = false := hpres14.2.1.trans hdf7
  have hbp14 : rb14.readReg64 .rbp = rsp3 := (sysvPreserved_reg hpres14 .rbp).trans hbp7
  have hax14 : rb14.readReg64 .rax = 0#64 := by
    rw [readCallConvRets_sysv6] at hret14
    exact eq_of_heq (Val.int.inj (List.cons.inj hret14).1).2
  -- 35: mov %rbp, %rdi; 38: mov %rax, %rbx; 3b: call __restore_sigs(&set)
  let rb15 := rb14.writeReg64 .rdi rsp3
  refine step_bind hc35 (step_mov64_eq (rb := rb14) (rb' := rb15) (dst := .rdi) (src := .rbp)
    (hext _) (by decide) (by decide) (by decide) (bv64_add_ofNat _ _ _) hbp14 rfl) (by sep_perm) ?_
  let rb16 := rb15.writeReg64 .rbx 0#64
  refine step_bind hc38 (step_mov64_eq (rb := rb15) (rb' := rb16) (dst := .rbx) (src := .rax)
    (hext _) (by decide) (by decide) (by decide) (bv64_add_ofNat _ _ _) hax14 rfl) (by sep_perm) ?_
  let rbCall3 := rb16.writeReg64 .rsp rsp4
  refine reclaim_ptsTo_pre (addr := rsp4) (bs := AsmCore.leBytes64 (base + 0x35#64))
    (by dsimp only [X86.retSlot, X86.ptsToU64]; sep_perm) ?_
  rw [AtomSep.Pure.leBytes64_length]
  have hs3b : X86.Reaches cfg (base + 0x3b#64)
      (X86.codeAt (base + 0x3b#64) [0xe8#8, s0, s1, s2, s3] ∗ X86.regsOwn rb16 ∗ X86.ptsToUninit rsp4 8)
      (fun pc' => ⌜pc' = pl.atomAddr restore_sigsAtomId⌝ ∗ X86.regsOwn rbCall3 ∗
        X86.retSlot rsp4 (base + 0x40#64)) := by
    have h := step_call_rel (cfg := cfg) (pc := base + 0x3b#64)
      (disp := (X86.Obj.word32OfBytesLE [s0, s1, s2, s3] 0).signExtend 64)
      (bs := [0xe8#8, s0, s1, s2, s3]) (rb := rb16) (hext _) (by simp) (by simp) (decode_callRel_5 s0 s1 s2 s3)
    dsimp only [List.length_cons, List.length_nil] at h
    have hsp : rb16.readReg64 .rsp - 8#64 = rsp4 := by change rb14.readReg64 .rsp - 8#64 = _; rw [hrsp14]; exact hr4
    rw [hsp, hSW, bv64_add_ofNat, hTgtRes] at h
    exact (show X86.Reaches cfg (base + 0x3b#64) _ (fun pc' => ⌜pc' = pl.atomAddr restore_sigsAtomId⌝ ∗ X86.regsOwn rbCall3 ∗ X86.retSlot rsp4 (base + 0x40#64)) from h)
  refine step_bind hc3b hs3b (by sep_perm) ?_
  refine X86.Reaches.mono_pre (by
      refine X86.Entails.trans (by
          dsimp only [X86.retSlot, X86.ptsToU64, TlsSelfPtr]
          sep_perm : _ ⊢ ((X86.codeAt base slice ∗ restoreSigsCodeBundle pl ∗
          X86.regsOwn rbCall3 ∗ X86.retSlot rsp retAddr ∗
          X86.ptsToU64 rsp1 .full (rb.readReg64 .rbp) ∗ X86.ptsToU64 rsp2 .full (rb.readReg64 .rbx) ∗
          X86.ptsTo rsp3 .full (AsmCore.leBytes64 mask) ∗ X86.ptsToUninit (rsp3 + 8#64) 128 ∗
          X86.retSlot rsp4 (base + 0x40#64) ∗ X86.stackBytes rsp4 (cap - 160) ∗
          X86.sigMaskOwn ((mask ||| muslAppMaskRaw) &&& ~~~AsmCore.SIG_UNBLOCKABLE_MASK) ∗
          X86.sigPendingOwn (pend ||| AsmCore.SIGABRT_MASK) ∗
          X86.fsBaseOwnAt dqFs tp ∗ TlsSelfPtr tp ∗ X86.ptsToU32 (tp + 0x30#64) qTid 1#32 ∗
          Frame) ∗ _)) (X86.sepConj_elim_left _ _)) ?_
  have hcal_rbCall2 : ∀ r ∈ ([Reg64.r12, .r13, .r14, .r15] : List Reg64),
      rbCall2.readReg64 r = rb7.readReg64 r := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · change rb12.readReg64 .r12 = rb7.readReg64 .r12
      rw [readReg64_afterSyscallRegs_ne _ _ _ _ .r12 (by decide) (by decide) (by decide)]; rfl
    · change rb12.readReg64 .r13 = rb7.readReg64 .r13
      rw [readReg64_afterSyscallRegs_ne _ _ _ _ .r13 (by decide) (by decide) (by decide)]; rfl
    · change rb12.readReg64 .r14 = rb7.readReg64 .r14
      rw [readReg64_afterSyscallRegs_ne _ _ _ _ .r14 (by decide) (by decide) (by decide)]; rfl
    · change rb12.readReg64 .r15 = rb7.readReg64 .r15
      rw [readReg64_afterSyscallRegs_ne _ _ _ _ .r15 (by decide) (by decide) (by decide)]; rfl
  have hcal_rbCall1 : ∀ r ∈ ([Reg64.r12, .r13, .r14, .r15] : List Reg64),
      rbCall1.readReg64 r = rb.readReg64 r := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> (
      rw [readReg64_writeReg64_ne_sig _ (by decide), readReg64_writeReg64_ne_sig _ (by decide),
          readReg64_writeReg64_ne_sig _ (by decide), readReg64_setRFlags_sig,
          readReg64_writeReg64_ne_sig _ (by decide), readReg64_writeReg64_ne_sig _ (by decide),
          readReg64_writeReg64_ne_sig _ (by decide), readReg64_writeReg64_ne_sig _ (by decide)])
  exact hcont slice rbCall3 rsp1 rsp2 rsp3 rsp4 hreal rfl rfl rfl rfl hrsp3Ne hAlign4 hcapRsp
    rfl rfl hbp14 rfl hdf14
    (fun r hr => by
      have h14 := sysvPreserved_reg hpres14 r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl <;> simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
      have h7 := sysvPreserved_reg hpres7 r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl <;> simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
      have h2 := hcal_rbCall2 r hr
      have h1 := hcal_rbCall1 r hr
      have h16 : rbCall3.readReg64 r = rb14.readReg64 r := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl <;> rfl
      exact h16.trans (h14.trans (h2.trans (h7.trans h1))))

public section

/-- Verified `raise(SIGABRT)` when `SIGABRT` is unblocked and has disposition `SIG_DFL`:
    synchronously terminates via `__restore_sigs` with `exitCode = 134#64, signal = some 6`. -/
theorem raise_sigabrt_dfl_terminates {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    {rb : X86Regs} {retAddr tp mask : BitVec 64} {cap : Nat} {dqFs qTid qFs : Dfrac}
    {acts : BitVec 32 → AsmCore.SigAction} {outBs errBs : List (BitVec 8)}
    {entries : AsmCore.FsPath → Option AsmCore.FsEntry} {post : BitVec 64 → X86.SepProp}
    (hpl : MuslRustX86SignalPlacement pl)
    (halign : X86.rspAlignedEntry (rb.readReg64 .rsp))
    (hdf : rb.rflags.df = false) (hcap : 168 ≤ cap)
    (hsig : (rb.readReg64 .rdi).truncate 32 = AsmCore.LINUX_SIGABRT)
    (hunblk : (mask &&& AsmCore.SIGABRT_MASK) = 0#64)
    (hdfl : (acts AsmCore.LINUX_SIGABRT).handler = AsmCore.SIG_DFL)
    (hexit : ∀ fs : AsmCore.FsState, fs.entries = entries →
      onExit { exitCode := 134#64, signal := some 6, stdout := outBs, stderr := errBs, fs := fs }) :
    X86.Reaches (pureMemCfg onExit oom onFault) (pl.atomAddr raiseAtomId)
      (raiseCodeBundle pl ∗ X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗
        X86.sigActionsOwn acts ∗ X86.sigMaskOwn mask ∗ X86.sigPendingOwn 0#64 ∗
        X86.fsBaseOwnAt dqFs tp ∗ TlsSelfPtr tp ∗ X86.ptsToU32 (tp + 0x30#64) qTid 1#32 ∗
        X86.stdoutOwn outBs ∗ X86.stderrOwn errBs ∗ X86.fsOwn qFs entries)
      post := by
  refine X86.Reaches.mono_pre (by
      sep_perm :
      _ ⊢ (raiseCodeBundle pl ∗ X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗
        X86.sigMaskOwn mask ∗ X86.sigPendingOwn 0#64 ∗
        X86.fsBaseOwnAt dqFs tp ∗ TlsSelfPtr tp ∗ X86.ptsToU32 (tp + 0x30#64) qTid 1#32 ∗
        (X86.sigActionsOwn acts ∗ X86.stdoutOwn outBs ∗ X86.stderrOwn errBs ∗ X86.fsOwn qFs entries))) ?_
  refine raise_sigabrt_prefix (pend := 0#64)
    (Frame := X86.sigActionsOwn acts ∗ X86.stdoutOwn outBs ∗ X86.stderrOwn errBs ∗ X86.fsOwn qFs entries)
    hpl halign hdf hcap hsig (by rw [BitVec.zero_and])
    fun _ rbRestore _ _ rsp3 _ _ _ _ _ _ hrsp3Ne _ _ hdiR _ _ _ hdfR _ => ?_
  have hdeliv : ((0#64 ||| AsmCore.SIGABRT_MASK) &&&
      ~~~AtomSep.evalRtSigprocmaskUpdate 2#32
        ((mask ||| muslAppMaskRaw) &&& ~~~AsmCore.SIG_UNBLOCKABLE_MASK)
        (AsmCore.leBytes64 mask)) = AsmCore.SIGABRT_MASK := by
    rw [BitVec.zero_or]
    exact sigabrt_deliver_of_unblocked hunblk
  have hres := restore_sigs_deliver_sigabrt_reaches
    (onExit := onExit) (oom := oom) (onFault := onFault) (pl := pl)
    (rb := rbRestore) (acts := acts)
    (mask := (mask ||| muslAppMaskRaw) &&& ~~~AsmCore.SIG_UNBLOCKABLE_MASK)
    (pend := 0#64 ||| AsmCore.SIGABRT_MASK) (setPtr := rsp3) (qSet := .full) (qFs := qFs)
    (setBs := AsmCore.leBytes64 mask) (outBs := outBs) (errBs := errBs) (entries := entries)
    (post := post) hdiR hrsp3Ne (AtomSep.Pure.leBytes64_length mask) hdfR hdeliv hdfl hexit
  exact X86.Reaches.mono_pre (by
      refine X86.Entails.trans (by
          sep_perm :
          _ ⊢ ((restoreSigsCodeBundle pl ∗ X86.regsOwn rbRestore ∗
            X86.sigActionsOwn acts ∗
            X86.sigMaskOwn ((mask ||| muslAppMaskRaw) &&& ~~~AsmCore.SIG_UNBLOCKABLE_MASK) ∗
            X86.sigPendingOwn (0#64 ||| AsmCore.SIGABRT_MASK) ∗
            X86.ptsTo rsp3 .full (AsmCore.leBytes64 mask) ∗
            X86.stdoutOwn outBs ∗ X86.stderrOwn errBs ∗ X86.fsOwn qFs entries) ∗ _))
        (X86.sepConj_elim_left _ _)) hres

/-- Contract for `raise(SIGABRT)` when `SIGABRT` is already blocked: marks `SIGABRT` pending
    and returns `0`. -/
@[expose] def raiseSigabrtBlockedFnSpec (tp mask pend : BitVec 64) (qTid : Dfrac) : FnSpec where
  cc := sysv6Cc
  stackNeed := 168
  tls := some tp
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 a0 :: _ =>
          ⌜a0.truncate 32 = AsmCore.LINUX_SIGABRT ∧
            (mask &&& AsmCore.SIGABRT_MASK) ≠ 0#64 ∧
            (pend &&& ~~~(mask &&& ~~~AsmCore.SIG_UNBLOCKABLE_MASK)) = 0#64⌝ ∗
          X86.sigMaskOwn mask ∗ X86.sigPendingOwn pend ∗
          TlsSelfPtr tp ∗ X86.ptsToU32 (tp + 0x30#64) qTid 1#32
        | _ => ⌜False⌝
      post := fun _ rets =>
        ⌜rets = [.int .w64 0#64]⌝ ∗
        X86.sigMaskOwn (mask &&& ~~~AsmCore.SIG_UNBLOCKABLE_MASK) ∗
        X86.sigPendingOwn (pend ||| AsmCore.SIGABRT_MASK) ∗
        TlsSelfPtr tp ∗ X86.ptsToU32 (tp + 0x30#64) qTid 1#32 }

/-- Verified `raise(SIGABRT)` when `SIGABRT` is already blocked in `mask`. -/
theorem raise_sigabrt_blocked_fnSpecAt {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    (tp mask pend : BitVec 64) (qTid : Dfrac)
    (hpl : MuslRustX86SignalPlacement pl) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.atomAddr raiseAtomId)
      (raiseCodeBundle pl) (raiseSigabrtBlockedFnSpec tp mask pend qTid) := by
  intro rb retAddr cap halign hdf hcap
  let cfg := pureMemCfg onExit oom onFault
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => rfl
  let base := pl.atomAddr raiseAtomId
  let rsp := rb.readReg64 .rsp
  dsimp only [raiseSigabrtBlockedFnSpec, tlsRes] at hcap ⊢
  rw [readCallConvArgs_sysv6]; dsimp only []
  refine X86.Reaches.mono_pre (by
      sep_perm :
      _ ⊢ (⌜(rb.readReg64 .rdi).truncate 32 = AsmCore.LINUX_SIGABRT ∧
        (mask &&& AsmCore.SIGABRT_MASK) ≠ 0#64 ∧
        (pend &&& ~~~(mask &&& ~~~AsmCore.SIG_UNBLOCKABLE_MASK)) = 0#64⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun ⟨hsig, hblk, hpendMask⟩ => ?_
  have hpendBlk : (pend &&& ~~~((mask ||| muslAppMaskRaw) &&& ~~~AsmCore.SIG_UNBLOCKABLE_MASK)) = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hp := congrArg (fun x : BitVec 64 => x.getLsbD i) hpendMask
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, BitVec.getLsbD_zero,
      hi, decide_true, Bool.true_and] at hp ⊢
    cases hpi : pend.getLsbD i
    · simp
    · simp only [hpi, Bool.true_and, Bool.not_eq_false', Bool.and_eq_true] at hp ⊢
      exact ⟨by simp [hp.1], hp.2⟩
  have hpendRes : ((pend ||| AsmCore.SIGABRT_MASK) &&&
      ~~~AtomSep.evalRtSigprocmaskUpdate 2#32
        ((mask ||| muslAppMaskRaw) &&& ~~~AsmCore.SIG_UNBLOCKABLE_MASK)
        (AsmCore.leBytes64 mask)) = 0#64 := by
    rw [AtomSep.evalRtSigprocmaskUpdate_setmask, AtomSep.Pure.word64OfBytesLE_leBytes64]
    have hmask5 : mask.getLsbD 5 = true := by
      cases h5f : mask.getLsbD 5
      · exfalso
        apply hblk
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        by_cases h5 : i = 5
        · subst h5
          simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, h5f, Bool.false_and]
        · have hbit : AsmCore.SIGABRT_MASK.getLsbD i = false := by
            dsimp only [AsmCore.SIGABRT_MASK]
            rcases i with _ | _ | _ | _ | _ | _ | i
            · rfl
            · rfl
            · rfl
            · rfl
            · rfl
            · exact absurd rfl h5
            · have hpow : 32 < 2 ^ (i + 6) := Nat.lt_of_lt_of_le (by decide : 32 < 2 ^ 6)
                (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 6 ≤ i + 6))
              simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 32 < 2 ^ 64),
                Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hpow]; rfl
          simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, hbit, Bool.and_false]
      · rfl
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases h5 : i = 5
    · subst h5
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, BitVec.getLsbD_zero,
        hmask5, show AsmCore.SIG_UNBLOCKABLE_MASK.getLsbD 5 = false from rfl,
        show (5 : Nat) < 64 from by decide, decide_true,
        Bool.not_false, Bool.and_true, Bool.not_true, Bool.and_false]
    · have hbit : AsmCore.SIGABRT_MASK.getLsbD i = false := by
        dsimp only [AsmCore.SIGABRT_MASK]
        rcases i with _ | _ | _ | _ | _ | _ | i
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · exact absurd rfl h5
        · have hpow : 32 < 2 ^ (i + 6) := Nat.lt_of_lt_of_le (by decide : 32 < 2 ^ 6)
            (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 6 ≤ i + 6))
          simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 32 < 2 ^ 64),
            Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hpow]; rfl
      have hp := congrArg (fun x : BitVec 64 => x.getLsbD i) hpendMask
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, BitVec.getLsbD_zero,
        hbit, Bool.or_false] at hp ⊢
      exact hp
  refine X86.Reaches.mono_pre (by
      refine X86.Entails.trans (by sep_perm : _ ⊢ ((raiseCodeBundle pl ∗ X86.regsOwn rb ∗
          X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗
          X86.sigMaskOwn mask ∗ X86.sigPendingOwn pend ∗
          X86.fsBaseOwnAt .discarded tp ∗ TlsSelfPtr tp ∗ X86.ptsToU32 (tp + 0x30#64) qTid 1#32 ∗ X86.emp) ∗ _))
        (X86.sepConj_elim_left _ _)) ?_
  refine raise_sigabrt_prefix (Frame := X86.emp) hpl halign hdf hcap hsig hpendBlk
    fun slice rbRestore rsp1 rsp2 rsp3 rsp4 hreal hrsp1 hrsp2 hrsp3 hrsp4 hrsp3Ne hAlign4 h264
        hdiR hbxR hbpR hspR hdfR hcalR => ?_
  have htd : X86.emp ⊢ tlsRes none ∗ x86V4Arch.ditInv .erased := by
    dsimp only [tlsRes, x86V4Arch, x86V4ArchWith]; sep_perm
  have hres := restore_sigs_fnSpecAt (onExit := onExit) (oom := oom) (onFault := onFault) (pl := pl)
    rsp3 .full (AsmCore.leBytes64 mask)
    ((mask ||| muslAppMaskRaw) &&& ~~~AsmCore.SIG_UNBLOCKABLE_MASK) (pend ||| AsmCore.SIGABRT_MASK)
    rbRestore (base + 0x40#64) (cap - 160) (by rw [hspR]; exact hAlign4) hdfR
    (by dsimp only [restoreSigsFnSpec]; omega)
  dsimp only [restoreSigsFnSpec] at hres
  rw [readCallConvArgs_sysv6] at hres; dsimp only [] at hres
  rw [hspR] at hres
  have hresPure : rbRestore.readReg64 .rdi = rsp3 ∧ rsp3 ≠ 0#64 ∧
      (AsmCore.leBytes64 mask).length = 8 ∧
      ((pend ||| AsmCore.SIGABRT_MASK) &&&
        ~~~AtomSep.evalRtSigprocmaskUpdate 2#32
          ((mask ||| muslAppMaskRaw) &&& ~~~AsmCore.SIG_UNBLOCKABLE_MASK)
          (AsmCore.leBytes64 mask)) = 0#64 :=
    ⟨hdiR, hrsp3Ne, AtomSep.Pure.leBytes64_length mask, hpendRes⟩
  refine X86.Reaches.bind_at
    (X86.Reaches.conseq (by
        refine X86.Entails.trans (X86.Entails.of_eq (X86.emp_sepConj _).symm) ?_
        refine X86.Entails.trans (X86.sepConj_mono_left _ htd) ?_
        refine X86.Entails.trans (X86.pure_sepConj_intro_left hresPure X86.Entails.rfl) ?_
        sep_perm)
      (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
      (X86.Reaches.frame _ hres)) ?_
  refine X86.Reaches.mono_pre (by
      sep_perm :
      _ ⊢ ((∃ₛ rbRet : X86Regs,
          ⌜SysvPreserved sysv6Cc rbRestore rbRet⌝ ∗
          X86.regsOwn rbRet ∗ X86.retSlot rsp4 (base + 0x40#64) ∗
          X86.stackBytes rsp4 (cap - 160) ∗
          X86.sigMaskOwn (AtomSep.evalRtSigprocmaskUpdate 2#32
            ((mask ||| muslAppMaskRaw) &&& ~~~AsmCore.SIG_UNBLOCKABLE_MASK)
            (AsmCore.leBytes64 mask)) ∗
          X86.sigPendingOwn (pend ||| AsmCore.SIGABRT_MASK) ∗
          X86.ptsTo rsp3 .full (AsmCore.leBytes64 mask)) ∗ _)) ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun rbRet => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜SysvPreserved sysv6Cc rbRestore rbRet⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hpresRet => ?_
  have hrspRet : rbRet.readReg64 .rsp = rsp3 := by
    have h := hpresRet.1; rw [hspR] at h
    rw [h, hrsp4, hrsp3]; bv_omega
  have hdfRet : rbRet.rflags.df = false := hpresRet.2.1.trans hdfR
  have hbxRet : rbRet.readReg64 .rbx = 0#64 := (sysvPreserved_reg hpresRet .rbx).trans hbxR
  have hno : ∀ off len sub, off + len ≤ 76 → sliceHasNoReloc raiseAtom.relocs off len = true →
      (raiseAtom.bytes.drop off).take len = sub →
      X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 off) sub :=
    fun off len sub hle hdisj hsub => codeAt_atom_noReloc_eq hreal hdisj hle hsub
  have hc40 := hno 0x40 7 [0x48#8, 0x81#8, 0xc4#8, 0x88#8, 0x00#8, 0x00#8, 0x00#8] (by decide) (by decide) (by decide)
  have hc47 := hno 0x47 2 [0x89#8, 0xd8#8] (by decide) (by decide) (by decide)
  have hc49 := hno 0x49 1 [0x5b#8] (by decide) (by decide) (by decide)
  have hc4a := hno 0x4a 1 [0x5d#8] (by decide) (by decide) (by decide)
  have hc4b := hno 0x4b 1 [0xc3#8] (by decide) (by decide) (by decide)
  -- 40: add $0x88, %rsp; 47: mov %ebx, %eax; 49: pop %rbx; 4a: pop %rbp; 4b: ret
  let rf17 := (computeAdd .Q64 rsp3 0x88#64 false false).2
  let rb17 := (rbRet.writeReg64 .rsp rsp2).setRFlags rf17
  refine step_bind hc40 (by
      have h := step_add_reg64_imm (cfg := cfg) (pc := base + 0x40#64) (imm := 0x88#64)
        (bs := [0x48#8, 0x81#8, 0xc4#8, 0x88#8, 0x00#8, 0x00#8, 0x00#8]) (r := .rsp) (rb := rbRet)
        (hext _) (by decide) (by decide) (by decide)
      dsimp (config := { zetaDelta := false }) only [List.length_cons, List.length_nil] at h
      have ha : rsp3 + 0x88#64 = rsp2 := by rw [hrsp3, hrsp2]; bv_omega
      rw [hrspRet, hdfRet, ha, bv64_add_ofNat] at h; exact h) (by sep_perm) ?_
  let rb18 := rb17.writeReg64 .rax 0#64
  refine step_bind hc47 (by
      have h := step_mov_reg32_reg32 (cfg := cfg) (pc := base + 0x47#64)
        (bs := [0x89#8, 0xd8#8]) (dst := .rax) (src := .rbx) (rb := rb17)
        (hext _) (by decide) (by decide) (by decide)
      dsimp (config := { zetaDelta := false }) only [List.length_cons, List.length_nil] at h
      have h0 : ((rb17.readReg64 .rbx).truncate 32).zeroExtend 64 = 0#64 := by
        change ((rbRet.readReg64 .rbx).truncate 32).zeroExtend 64 = 0#64; rw [hbxRet]; rfl
      rw [h0, bv64_add_ofNat] at h; exact h) (by sep_perm) ?_
  let rb19 := (rb18.writeReg64 .rsp rsp1).writeReg64 .rbx (rb.readReg64 .rbx)
  refine step_bind hc49 (by
      have h := step_pop_reg64 (cfg := cfg) (pc := base + 0x49#64) (bs := [0x5b#8]) (dst := .rbx)
        (rb := rb18) (q := .full) (v := rb.readReg64 .rbx) (hext _) (by decide) (by decide) (by decide)
      dsimp (config := { zetaDelta := false }) only [List.length_cons, List.length_nil] at h
      have hsp18 : rb18.readReg64 .rsp = rsp2 := rfl
      have hsp19 : rsp2 + 8#64 = rsp1 := by rw [hrsp2, hrsp1]; bv_omega
      rw [hsp18, hsp19, bv64_add_ofNat] at h; exact h) (by sep_perm) ?_
  let rb20 := (rb19.writeReg64 .rsp rsp).writeReg64 .rbp (rb.readReg64 .rbp)
  refine step_bind hc4a (by
      have h := step_pop_reg64 (cfg := cfg) (pc := base + 0x4a#64) (bs := [0x5d#8]) (dst := .rbp)
        (rb := rb19) (q := .full) (v := rb.readReg64 .rbp) (hext _) (by decide) (by decide) (by decide)
      dsimp (config := { zetaDelta := false }) only [List.length_cons, List.length_nil] at h
      have hsp19 : rb19.readReg64 .rsp = rsp1 := rfl
      have hsp20 : rsp1 + 8#64 = rsp := by rw [hrsp1]; exact BitVec.sub_add_cancel rsp 8#64
      rw [hsp19, hsp20, bv64_add_ofNat] at h; exact h) (by sep_perm) ?_
  -- Reclaim stack slots via bupd before `ret`
  refine reclaim_ptsTo_pre (addr := rsp4) (bs := AsmCore.leBytes64 (base + 0x40#64))
    (by dsimp only [X86.retSlot, X86.ptsToU64]; sep_perm) ?_
  rw [AtomSep.Pure.leBytes64_length]
  refine reclaim_ptsTo_pre (addr := rsp3) (bs := AsmCore.leBytes64 mask) (by sep_perm) ?_
  rw [AtomSep.Pure.leBytes64_length]
  refine reclaim_ptsTo_pre (addr := rsp2) (bs := AsmCore.leBytes64 (rb.readReg64 .rbx))
    (by sep_perm) ?_
  rw [AtomSep.Pure.leBytes64_length]
  refine reclaim_ptsTo_pre (addr := rsp1) (bs := AsmCore.leBytes64 (rb.readReg64 .rbp))
    (by sep_perm) ?_
  rw [AtomSep.Pure.leBytes64_length]
  have hrejoin : X86.stackBytes rsp4 (cap - 160) ∗ X86.ptsToUninit rsp4 8 ∗
      X86.ptsToUninit rsp3 8 ∗ X86.ptsToUninit (rsp3 + 8#64) 128 ∗
      X86.ptsToUninit rsp2 8 ∗ X86.ptsToUninit rsp1 8 ⊢
      X86.stackBytes rsp cap := by
    have h136 : X86.ptsToUninit rsp3 8 ∗ X86.ptsToUninit (rsp3 + 8#64) 128 ⊢ X86.ptsToUninit rsp3 136 := by
      have hr3Lim : rsp3.toNat + 136 ≤ 2 ^ 64 := by
        have h3 : rsp3.toNat = rsp.toNat - 152 := by rw [hrsp3]; exact bv64_toNat_sub_of_le (by omega)
        have := rsp.isLt; omega
      have h := X86.ptsToUninit_add (addr := rsp3) (n := 8) (m := 128) (by omega)
      simpa [bv64_add_ofNat] using X86.Entails.of_eq h.symm
    have hj4 : X86.stackBytes rsp4 (cap - 160) ∗ X86.ptsToUninit rsp4 8 ⊢ X86.stackBytes rsp3 (cap - 152) := by
      have h := X86.stackBytes_join_entails (rsp := rsp3) (cap := cap - 152) (frame := 8) (by omega) (by omega)
      have hr : rsp3 - BitVec.ofNat 64 8 = rsp4 := by rw [hrsp3, hrsp4]; bv_omega
      have hc : cap - 152 - 8 = cap - 160 := by omega
      rw [hr, hc] at h; exact h
    have hj3 : X86.stackBytes rsp3 (cap - 152) ∗ X86.ptsToUninit rsp3 136 ⊢ X86.stackBytes rsp2 (cap - 16) := by
      have h := X86.stackBytes_join_entails (rsp := rsp2) (cap := cap - 16) (frame := 136) (by omega) (by omega)
      have hr : rsp2 - BitVec.ofNat 64 136 = rsp3 := by rw [hrsp2, hrsp3]; bv_omega
      have hc : cap - 16 - 136 = cap - 152 := by omega
      rw [hr, hc] at h; exact h
    have hj2 : X86.stackBytes rsp2 (cap - 16) ∗ X86.ptsToUninit rsp2 8 ⊢ X86.stackBytes rsp1 (cap - 8) := by
      have h := X86.stackBytes_join_entails (rsp := rsp1) (cap := cap - 8) (frame := 8) (by omega) (by omega)
      have hr : rsp1 - BitVec.ofNat 64 8 = rsp2 := by rw [hrsp1, hrsp2]; bv_omega
      have hc : cap - 8 - 8 = cap - 16 := by omega
      rw [hr, hc] at h; exact h
    have hj1 : X86.stackBytes rsp1 (cap - 8) ∗ X86.ptsToUninit rsp1 8 ⊢ X86.stackBytes rsp cap := by
      have h := X86.stackBytes_join_entails (rsp := rsp) (cap := cap) (frame := 8) (by omega)
        (Nat.le_trans h264 (Nat.le_of_lt rsp.isLt))
      have hr : rsp - BitVec.ofNat 64 8 = rsp1 := hrsp1.symm
      rw [hr] at h; exact h
    refine X86.Entails.trans (by sep_perm :
        _ ⊢ (((((X86.stackBytes rsp4 (cap - 160) ∗ X86.ptsToUninit rsp4 8) ∗
          (X86.ptsToUninit rsp3 8 ∗ X86.ptsToUninit (rsp3 + 8#64) 128)) ∗
          X86.ptsToUninit rsp2 8) ∗ X86.ptsToUninit rsp1 8))) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.sepConj_mono_left _
      (X86.Entails.trans (X86.sepConj_mono hj4 h136) hj3))) ?_
    exact X86.Entails.trans (X86.sepConj_mono_left _ hj2) hj1
  refine X86.Reaches.mono_pre (X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.stackBytes rsp4 (cap - 160) ∗ X86.ptsToUninit rsp4 8 ∗
        X86.ptsToUninit rsp3 8 ∗ X86.ptsToUninit (rsp3 + 8#64) 128 ∗
        X86.ptsToUninit rsp2 8 ∗ X86.ptsToUninit rsp1 8) ∗ _))
      (X86.sepConj_mono_left _ hrejoin)) ?_
  let rbOut := rb20.writeReg64 .rsp (rsp + 8#64)
  have hs4b : X86.Reaches cfg (base + 0x4b#64)
      (X86.codeAt (base + 0x4b#64) [0xc3#8] ∗ X86.regsOwn rb20 ∗ X86.retSlot rsp retAddr)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ X86.regsOwn rbOut ∗ X86.retSlot rsp retAddr) := by
    have h := step_ret (cfg := cfg) (pc := base + 0x4b#64) (retAddr := retAddr) (rb := rb20)
      (q := .full) (hext _)
    dsimp only [X86.retSlot]; exact h
  have hmaskEq : AtomSep.evalRtSigprocmaskUpdate 2#32
      ((mask ||| muslAppMaskRaw) &&& ~~~AsmCore.SIG_UNBLOCKABLE_MASK) (AsmCore.leBytes64 mask) =
      mask &&& ~~~AsmCore.SIG_UNBLOCKABLE_MASK := by
    rw [AtomSep.evalRtSigprocmaskUpdate_setmask, AtomSep.Pure.word64OfBytesLE_leBytes64]
  have hpresOut : SysvPreserved sysv6Cc rb rbOut :=
    sysvPreserved_of_same_calleeSaved rfl
      (by change rf17.df = rb.rflags.df; rw [hdf]; rfl)
      rfl rfl
      ((sysvPreserved_reg hpresRet .r12).trans (hcalR .r12 (by simp)))
      ((sysvPreserved_reg hpresRet .r13).trans (hcalR .r13 (by simp)))
      ((sysvPreserved_reg hpresRet .r14).trans (hcalR .r14 (by simp)))
      ((sysvPreserved_reg hpresRet .r15).trans (hcalR .r15 (by simp)))
  have hretsOut : readCallConvRets sysv6Cc rbOut = [.int .w64 0#64] := rfl
  refine X86.Reaches.conseq (by dsimp only [X86.retSlot]; sep_perm) (fun pc' => ?_)
    (X86.Reaches.frame _ (step_with_code hc4b hs4b))
  rw [hmaskEq]
  refine X86.Entails.trans (X86.pure_sepConj_intro_left hretsOut X86.Entails.rfl) ?_
  refine X86.Entails.trans (X86.pure_sepConj_intro_left hpresOut X86.Entails.rfl) ?_
  refine X86.Entails.trans (by
      dsimp only [X86.retSlot]
      sep_perm :
      _ ⊢ ((⌜pc' = retAddr⌝ ∗
        (⌜SysvPreserved sysv6Cc rb rbOut⌝ ∗ X86.regsOwn rbOut ∗
          X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
          ⌜readCallConvRets sysv6Cc rbOut = [.int .w64 0#64]⌝ ∗
          X86.sigMaskOwn (mask &&& ~~~AsmCore.SIG_UNBLOCKABLE_MASK) ∗
          X86.sigPendingOwn (pend ||| AsmCore.SIGABRT_MASK) ∗
          TlsSelfPtr tp ∗ X86.ptsToU32 (tp + 0x30#64) qTid 1#32)) ∗ _)) ?_
  refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
  exact X86.sepConj_mono_right _ (X86.sepExists_intro
    (fun rb' => ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗ X86.regsOwn rb' ∗
      X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
      ⌜readCallConvRets sysv6Cc rb' = [.int .w64 0#64]⌝ ∗
      X86.sigMaskOwn (mask &&& ~~~AsmCore.SIG_UNBLOCKABLE_MASK) ∗
      X86.sigPendingOwn (pend ||| AsmCore.SIGABRT_MASK) ∗
      TlsSelfPtr tp ∗ X86.ptsToU32 (tp + 0x30#64) qTid 1#32) rbOut)

/-- Verified `abort()` when `SIGABRT` is unblocked and has disposition `SIG_DFL`:
    terminates directly inside `raise(6)` with `exitCode = 134#64, signal = some 6`. -/
theorem abort_dfl_terminates {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    {rb : X86Regs} {tp mask : BitVec 64} {cap : Nat} {dqFs qTid qFs : Dfrac}
    {acts : BitVec 32 → AsmCore.SigAction} {outBs errBs : List (BitVec 8)}
    {entries : AsmCore.FsPath → Option AsmCore.FsEntry} {post : BitVec 64 → X86.SepProp}
    (hpl : MuslRustX86SignalPlacement pl)
    (halign : X86.rspAlignedEntry (rb.readReg64 .rsp))
    (hdf : rb.rflags.df = false) (hcap : 232 ≤ cap)
    (hunblk : (mask &&& AsmCore.SIGABRT_MASK) = 0#64)
    (hdfl : (acts AsmCore.LINUX_SIGABRT).handler = AsmCore.SIG_DFL)
    (hexit : ∀ fs : AsmCore.FsState, fs.entries = entries →
      onExit { exitCode := 134#64, signal := some 6, stdout := outBs, stderr := errBs, fs := fs }) :
    X86.Reaches (pureMemCfg onExit oom onFault) (pl.atomAddr abortAtomId)
      (abortCodeBundle pl ∗ X86.regsOwn rb ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
        X86.sigActionsOwn acts ∗ X86.sigMaskOwn mask ∗ X86.sigPendingOwn 0#64 ∗
        X86.fsBaseOwnAt dqFs tp ∗ TlsSelfPtr tp ∗ X86.ptsToU32 (tp + 0x30#64) qTid 1#32 ∗
        X86.stdoutOwn outBs ∗ X86.stderrOwn errBs ∗ X86.fsOwn qFs entries)
      post := by
  let cfg := pureMemCfg onExit oom onFault
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => rfl
  let base := pl.atomAddr abortAtomId
  let rsp := rb.readReg64 .rsp
  dsimp only [abortCodeBundle]
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp cap ∗ _)) ?_
  refine reaches_stackBytes_bounds fun hcapRsp h264 => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (CodeAtomLoaded abortAtom pl ∗ _)) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  have hidEq : X86.codeAt (pl.atomAddr abortAtom.id) slice = X86.codeAt base slice := rfl
  refine X86.Reaches.mono_pre (by rw [hidEq]; exact X86.Entails.rfl) ?_
  have hlen : slice.length = 146 := (codeAtomRealizesSlice_bounds hreal).1
  have hrelEq : abortAtom.relocs = [
      { offset := 0x0a, kind := .plt32, target := .sym "raise" false, addend := -4 },
      { offset := 0x11, kind := .plt32, target := .sym "__block_all_sigs" false, addend := -4 },
      { offset := 0x18, kind := .pc32, target := .sym "__abort_lock" false, addend := -4 },
      { offset := 0x1d, kind := .plt32, target := .sym "__lock" false, addend := -4 },
      { offset := 0x84, kind := .plt32, target := .sym "raise" false, addend := -4 },
      { offset := 0x8e, kind := .plt32, target := .sym "_Exit" false, addend := -4 }] := by decide +kernel
  have hTgtRaise : (base + 0x0e#64) + (X86.Obj.word32OfBytesLE slice 0x0a).signExtend 64 =
      pl.atomAddr raiseAtomId := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x0a, kind := .plt32, target := .sym "raise" false, addend := -4 })
      (by rw [hrelEq]; decide) (Or.inr rfl)
      (fun r1 hr1 => by rw [hrelEq] at hr1; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr1; rcases hr1 with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      hpl.raiseDef 0x0e
    dsimp only at h; refine h.trans ?_; change pl.symAddr "raise" + 0#64 = _
    rw [BitVec.add_zero, hpl.raiseAddr]
  obtain ⟨r0, r1, r2, r3, hRBs, hRW⟩ := slice_word32_take4 (slice := slice) (off := 0x0a) (by omega)
  have hc00 : X86.codeAt base slice ⊢ X86.codeAt base [0x48#8, 0x83#8, 0xec#8, 0x38#8] := by
    have h := codeAt_atom_noReloc_eq hreal (off := 0) (len := 4) (sub := [0x48#8, 0x83#8, 0xec#8, 0x38#8])
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [BitVec.add_zero] at h; exact h
  have hc04 : X86.codeAt base slice ⊢ X86.codeAt (base + 4#64) [0xbf#8, 0x06#8, 0x00#8, 0x00#8, 0x00#8] :=
    codeAt_atom_noReloc_eq hreal (off := 4) (len := 5) (sub := [0xbf#8, 0x06#8, 0x00#8, 0x00#8, 0x00#8])
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hc09 : X86.codeAt base slice ⊢ X86.codeAt (base + 9#64) [0xe8#8, r0, r1, r2, r3] := by
    have h := codeAt_atom_subslice hreal (off := 9) (len := 5) (by decide +kernel)
    have hsp := list_take_split slice 9 1 4
    have hop : (slice.drop 9).take 1 = [0xe8#8] :=
      (codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 9) (len := 1) (by decide +kernel)).trans (by decide +kernel)
    rw [hsp, hop, hRBs] at h; exact h
  let rsp1 := rsp - 0x38#64
  let rsp2 := rsp - 0x40#64
  have hsb56 : X86.stackBytes rsp cap =
      X86.stackBytes (rsp - BitVec.ofNat 64 56) (cap - 56) ∗ X86.ptsToUninit (rsp - BitVec.ofNat 64 56) 56 :=
    X86.stackBytes_split_eq (by omega) h264
  refine X86.Reaches.mono_pre (by rw [hsb56]; exact X86.Entails.rfl) ?_
  have hr1 : rsp - BitVec.ofNat 64 56 = rsp1 := rfl
  rw [hr1]
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp1 (cap - 56) ∗ _)) ?_
  refine split_stackBytes_pre (by omega : 8 ≤ cap - 56) (by omega) ?_
  have hr2 : rsp1 - 8#64 = rsp2 := by dsimp only [rsp1, rsp2]; bv_omega
  have hc2 : cap - 56 - 8 = cap - 64 := by omega
  rw [hr2, hc2]
  -- 00: sub $0x38, %rsp; 04: mov $6, %edi; 09: call raise
  let rb1 := (rb.writeReg64 .rsp rsp1).setRFlags (computeSub .Q64 rsp 0x38#64 false rb.rflags.df).2
  have hdf1 : rb1.rflags.df = false := by dsimp only [rb1, computeSub]; exact hdf
  refine step_bind hc00 (by
      have h := step_sub_reg64_imm (cfg := cfg) (pc := base) (imm := 0x38#64)
        (bs := [0x48#8, 0x83#8, 0xec#8, 0x38#8]) (r := .rsp) (rb := rb)
        (hext _) (by decide) (by decide) (by decide)
      simpa [rb1, rsp1, rsp, bv64_add_ofNat] using h) (by sep_perm) ?_
  let rb2 := rb1.writeReg64 .rdi 6#64
  refine step_bind hc04 (by
      have h := step_mov_reg32_imm (cfg := cfg) (pc := base + 4#64) (imm := 6#64)
        (bs := [0xbf#8, 0x06#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .rdi) (rb := rb1)
        (hext _) (by decide) (by decide) (by decide)
      simpa [rb2, bv64_add_ofNat] using h) (by sep_perm) ?_
  let rbCall := rb2.writeReg64 .rsp rsp2
  have hs09 : X86.Reaches cfg (base + 9#64)
      (X86.codeAt (base + 9#64) [0xe8#8, r0, r1, r2, r3] ∗ X86.regsOwn rb2 ∗ X86.ptsToUninit rsp2 8)
      (fun pc' => ⌜pc' = pl.atomAddr raiseAtomId⌝ ∗ X86.regsOwn rbCall ∗
        X86.retSlot rsp2 (base + 0x0e#64)) := by
    have h := step_call_rel (cfg := cfg) (pc := base + 9#64)
      (disp := (X86.Obj.word32OfBytesLE [r0, r1, r2, r3] 0).signExtend 64)
      (bs := [0xe8#8, r0, r1, r2, r3]) (rb := rb2) (hext _) (by simp) (by simp) (decode_callRel_5 r0 r1 r2 r3)
    dsimp only [List.length_cons, List.length_nil] at h
    have hsp : rb2.readReg64 .rsp - 8#64 = rsp2 := hr2
    rw [hsp, hRW, bv64_add_ofNat, hTgtRaise] at h; simpa [rbCall, X86.retSlot] using h
  refine step_bind hc09 hs09 (by sep_perm) ?_
  have hAlign2 : X86.rspAlignedEntry rsp2 := by
    unfold X86.rspAlignedEntry at halign ⊢; change rsp.toNat % 16 = 8 at halign
    have h2 : rsp2.toNat = rsp.toNat - 64 := bv64_toNat_sub_of_le (by omega)
    omega
  have hraise := raise_sigabrt_dfl_terminates (onExit := onExit) (oom := oom) (onFault := onFault)
    (pl := pl) (rb := rbCall) (retAddr := base + 0x0e#64) (tp := tp) (mask := mask)
    (cap := cap - 64) (dqFs := dqFs) (qTid := qTid) (qFs := qFs)
    (acts := acts) (outBs := outBs) (errBs := errBs) (entries := entries) (post := post)
    hpl hAlign2 hdf1 (by omega) rfl hunblk hdfl hexit
  exact X86.Reaches.mono_pre (by
      refine X86.Entails.trans (by sep_perm : _ ⊢ ((raiseCodeBundle pl ∗ X86.regsOwn rbCall ∗
          X86.retSlot rsp2 (base + 0x0e#64) ∗ X86.stackBytes rsp2 (cap - 64) ∗
          X86.sigActionsOwn acts ∗ X86.sigMaskOwn mask ∗ X86.sigPendingOwn 0#64 ∗
          X86.fsBaseOwnAt dqFs tp ∗ TlsSelfPtr tp ∗ X86.ptsToU32 (tp + 0x30#64) qTid 1#32 ∗
          X86.stdoutOwn outBs ∗ X86.stderrOwn errBs ∗ X86.fsOwn qFs entries) ∗ _))
        (X86.sepConj_elim_left _ _)) hraise

/-- Verified `abort()` full fallback path (e.g., when `SIGABRT` is blocked or ignored):
    returns from `raise(6)`, calls `__block_all_sigs(NULL)` and `__lock(&__abort_lock)`,
    zeros a 32-byte `k_sigaction` via `pxor`/`movaps`, resets `SIGABRT` to `SIG_DFL` via
    `rt_sigaction`, re-raises `SIGABRT` via `tkill`, and unblocks `SIGABRT` via `rt_sigprocmask`,
    terminating cleanly with `exitCode = 134#64, signal = some 6`. -/
theorem abort_blocked_terminates {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    {rb : X86Regs} {tp mask : BitVec 64} {cap : Nat} {qTid qFs : Dfrac}
    {acts : BitVec 32 → AsmCore.SigAction} {outBs errBs : List (BitVec 8)}
    {entries : AsmCore.FsPath → Option AsmCore.FsEntry} {post : BitVec 64 → X86.SepProp}
    (hpl : MuslRustX86SignalPlacement pl)
    (halign : X86.rspAlignedEntry (rb.readReg64 .rsp))
    (hdf : rb.rflags.df = false) (hcap : 232 ≤ cap)
    (hblk : (mask &&& AsmCore.SIGABRT_MASK) ≠ 0#64)
    (hexit : ∀ fs : AsmCore.FsState, fs.entries = entries →
      onExit { exitCode := 134#64, signal := some 6, stdout := outBs, stderr := errBs, fs := fs }) :
    X86.Reaches (pureMemCfg onExit oom onFault) (pl.atomAddr abortAtomId)
      (abortCodeBundle pl ∗ X86.regsOwn rb ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
        X86.sigActionsOwn acts ∗ X86.sigMaskOwn mask ∗ X86.sigPendingOwn 0#64 ∗
        X86.ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] ∗
        X86.fsBaseOwnAt .discarded tp ∗ TlsSelfPtr tp ∗ X86.ptsToU32 (tp + 0x30#64) qTid 1#32 ∗
        X86.stdoutOwn outBs ∗ X86.stderrOwn errBs ∗ X86.fsOwn qFs entries)
      post := by
  let cfg := pureMemCfg onExit oom onFault
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => rfl
  let base := pl.atomAddr abortAtomId
  let rsp := rb.readReg64 .rsp
  dsimp only [abortCodeBundle]
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp cap ∗ _)) ?_
  refine reaches_stackBytes_bounds fun hcapRsp h264 => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (CodeAtomLoaded abortAtom pl ∗ _)) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  have hidEq : X86.codeAt (pl.atomAddr abortAtom.id) slice = X86.codeAt base slice := rfl
  refine X86.Reaches.mono_pre (by rw [hidEq]; exact X86.Entails.rfl) ?_
  have hlen : slice.length = 146 := (codeAtomRealizesSlice_bounds hreal).1
  have hrelEq : abortAtom.relocs = [
      { offset := 0x0a, kind := .plt32, target := .sym "raise" false, addend := -4 },
      { offset := 0x11, kind := .plt32, target := .sym "__block_all_sigs" false, addend := -4 },
      { offset := 0x18, kind := .pc32, target := .sym "__abort_lock" false, addend := -4 },
      { offset := 0x1d, kind := .plt32, target := .sym "__lock" false, addend := -4 },
      { offset := 0x84, kind := .plt32, target := .sym "raise" false, addend := -4 },
      { offset := 0x8e, kind := .plt32, target := .sym "_Exit" false, addend := -4 }] := by decide +kernel
  have hTgtRaise : (base + 0x0e#64) + (X86.Obj.word32OfBytesLE slice 0x0a).signExtend 64 =
      pl.atomAddr raiseAtomId := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x0a, kind := .plt32, target := .sym "raise" false, addend := -4 })
      (by rw [hrelEq]; decide) (Or.inr rfl)
      (fun r1 hr1 => by rw [hrelEq] at hr1; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr1; rcases hr1 with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      hpl.raiseDef 0x0e
    dsimp only at h; refine h.trans ?_; change pl.symAddr "raise" + 0#64 = _
    rw [BitVec.add_zero, hpl.raiseAddr]
  have hTgtBlkAll : (base + 0x15#64) + (X86.Obj.word32OfBytesLE slice 0x11).signExtend 64 =
      pl.atomAddr block_all_sigsAtomId := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x11, kind := .plt32, target := .sym "__block_all_sigs" false, addend := -4 })
      (by rw [hrelEq]; decide) (Or.inr rfl)
      (fun r1 hr1 => by rw [hrelEq] at hr1; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr1; rcases hr1 with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      hpl.blockAllDef 0x15
    dsimp only at h; refine h.trans ?_; change pl.symAddr "__block_all_sigs" + 0#64 = _
    rw [BitVec.add_zero, hpl.blockAllAddr]
  have hTgtLockSym : (base + 0x1c#64) + (X86.Obj.word32OfBytesLE slice 0x18).signExtend 64 =
      pl.symAddr "__abort_lock" := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x18, kind := .pc32, target := .sym "__abort_lock" false, addend := -4 })
      (by rw [hrelEq]; decide) (Or.inl rfl)
      (fun r1 hr1 => by rw [hrelEq] at hr1; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr1; rcases hr1 with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      hpl.abortLockDef 0x1c
    dsimp only at h; refine h.trans ?_; change pl.symAddr "__abort_lock" + 0#64 = _; rw [BitVec.add_zero]
  have hTgtLock : (base + 0x21#64) + (X86.Obj.word32OfBytesLE slice 0x1d).signExtend 64 =
      pl.atomAddr lockAtomId := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x1d, kind := .plt32, target := .sym "__lock" false, addend := -4 })
      (by rw [hrelEq]; decide) (Or.inr rfl)
      (fun r1 hr1 => by rw [hrelEq] at hr1; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr1; rcases hr1 with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      hpl.lockDef 0x21
    dsimp only at h; refine h.trans ?_; change pl.symAddr "__lock" + 0#64 = _
    rw [BitVec.add_zero, hpl.lockAddr]
  obtain ⟨r0, r1, r2, r3, hRBs, hRW⟩ := slice_word32_take4 (slice := slice) (off := 0x0a) (by omega)
  obtain ⟨b0, b1, b2, b3, hBBs, hBW⟩ := slice_word32_take4 (slice := slice) (off := 0x11) (by omega)
  obtain ⟨a0, a1, a2, a3, hABs, hAW⟩ := slice_word32_take4 (slice := slice) (off := 0x18) (by omega)
  obtain ⟨l0, l1, l2, l3, hLBs, hLW⟩ := slice_word32_take4 (slice := slice) (off := 0x1d) (by omega)
  have hno : ∀ off len sub, off + len ≤ 146 → sliceHasNoReloc abortAtom.relocs off len = true →
      (abortAtom.bytes.drop off).take len = sub →
      X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 off) sub :=
    fun off len sub hle hdisj hsub => codeAt_atom_noReloc_eq hreal hdisj hle hsub
  have mkRel : ∀ off len opLen opBs d0 d1 d2 d3,
      off + len ≤ 146 → opLen + 4 = len → sliceHasNoReloc abortAtom.relocs off opLen = true →
      (abortAtom.bytes.drop off).take opLen = opBs → (slice.drop (off + opLen)).take 4 = [d0, d1, d2, d3] →
      X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 off) (opBs ++ [d0, d1, d2, d3]) := by
    intro off len opLen opBs d0 d1 d2 d3 hle hsum hnr hop hd
    have h := codeAt_atom_subslice hreal (off := off) (len := len) hle
    have hsp : (slice.drop off).take len = (slice.drop off).take opLen ++ (slice.drop (off + opLen)).take 4 := by
      rw [← hsum]; exact list_take_split slice off opLen 4
    have hop' : (slice.drop off).take opLen = opBs := (codeAtomRealizesSlice_slice_eq_of_bool hreal hnr).trans hop
    rw [hsp, hop', hd] at h; exact h
  have hc00 : X86.codeAt base slice ⊢ X86.codeAt base [0x48#8, 0x83#8, 0xec#8, 0x38#8] := by
    have h := hno 0 4 [0x48#8, 0x83#8, 0xec#8, 0x38#8] (by decide) (by decide +kernel) (by decide +kernel)
    rw [BitVec.add_zero] at h; exact h
  have hc04 := hno 4 5 [0xbf#8, 0x06#8, 0x00#8, 0x00#8, 0x00#8] (by decide) (by decide +kernel) (by decide +kernel)
  have hc09 := mkRel 0x09 5 1 [0xe8#8] r0 r1 r2 r3 (by decide) rfl (by decide +kernel) (by decide +kernel) hRBs
  have hc0e := hno 0x0e 2 [0x31#8, 0xff#8] (by decide) (by decide +kernel) (by decide +kernel)
  have hc10 := mkRel 0x10 5 1 [0xe8#8] b0 b1 b2 b3 (by decide) rfl (by decide +kernel) (by decide +kernel) hBBs
  have hc15 := mkRel 0x15 7 3 [0x48#8, 0x8d#8, 0x3d#8] a0 a1 a2 a3 (by decide) rfl (by decide +kernel) (by decide +kernel) hABs
  have hc1c := mkRel 0x1c 5 1 [0xe8#8] l0 l1 l2 l3 (by decide) rfl (by decide +kernel) (by decide +kernel) hLBs
  have hc21 := hno 0x21 4 [0x66#8, 0x0f#8, 0xef#8, 0xc0#8] (by decide) (by decide +kernel) (by decide +kernel)
  have hc25 := hno 0x25 5 [0x48#8, 0x8d#8, 0x74#8, 0x24#8, 0x10#8] (by decide) (by decide +kernel) (by decide +kernel)
  have hc2a := hno 0x2a 2 [0x31#8, 0xd2#8] (by decide) (by decide +kernel) (by decide +kernel)
  have hc2c := hno 0x2c 6 [0x41#8, 0xb8#8, 0x06#8, 0x00#8, 0x00#8, 0x00#8] (by decide) (by decide +kernel) (by decide +kernel)
  have hc32 := hno 0x32 5 [0x0f#8, 0x29#8, 0x44#8, 0x24#8, 0x10#8] (by decide) (by decide +kernel) (by decide +kernel)
  have hc37 := hno 0x37 5 [0xb8#8, 0x0d#8, 0x00#8, 0x00#8, 0x00#8] (by decide) (by decide +kernel) (by decide +kernel)
  have hc3c := hno 0x3c 6 [0x41#8, 0xba#8, 0x08#8, 0x00#8, 0x00#8, 0x00#8] (by decide) (by decide +kernel) (by decide +kernel)
  have hc42 := hno 0x42 5 [0x0f#8, 0x29#8, 0x44#8, 0x24#8, 0x20#8] (by decide) (by decide +kernel) (by decide +kernel)
  have hc47 := hno 0x47 3 [0x4c#8, 0x89#8, 0xc7#8] (by decide) (by decide +kernel) (by decide +kernel)
  have hc4a := hno 0x4a 2 X86.Reaches.syscallBytes (by decide) (by decide +kernel) (by decide +kernel)
  have hc4c := hno 0x4c 9 [0x64#8, 0x48#8, 0x8b#8, 0x04#8, 0x25#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8] (by decide) (by decide +kernel) (by decide +kernel)
  have hc55 := hno 0x55 3 [0x4c#8, 0x89#8, 0xc6#8] (by decide) (by decide +kernel) (by decide +kernel)
  have hc58 := hno 0x58 4 [0x48#8, 0x63#8, 0x78#8, 0x30#8] (by decide) (by decide +kernel) (by decide +kernel)
  have hc5c := hno 0x5c 5 [0xb8#8, 0xc8#8, 0x00#8, 0x00#8, 0x00#8] (by decide) (by decide +kernel) (by decide +kernel)
  have hc61 := hno 0x61 2 X86.Reaches.syscallBytes (by decide) (by decide +kernel) (by decide +kernel)
  have hc63 := hno 0x63 5 [0xb8#8, 0x0e#8, 0x00#8, 0x00#8, 0x00#8] (by decide) (by decide +kernel) (by decide +kernel)
  have hc68 := hno 0x68 5 [0x48#8, 0x8d#8, 0x74#8, 0x24#8, 0x08#8] (by decide) (by decide +kernel) (by decide +kernel)
  have hc6d := hno 0x6d 5 [0xbf#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8] (by decide) (by decide +kernel) (by decide +kernel)
  have hc72 := hno 0x72 9 [0x48#8, 0xc7#8, 0x44#8, 0x24#8, 0x08#8, 0x20#8, 0x00#8, 0x00#8, 0x00#8] (by decide) (by decide +kernel) (by decide +kernel)
  have hc7b := hno 0x7b 2 X86.Reaches.syscallBytes (by decide) (by decide +kernel) (by decide +kernel)
  let rsp1 := rsp - 0x38#64
  let rsp2 := rsp - 0x40#64
  have hAlign1 : (rsp1 &&& 0xf#64) = 0#64 := by
    unfold X86.rspAlignedEntry at halign; change rsp.toNat % 16 = 8 at halign
    have h1 : rsp1.toNat = rsp.toNat - 56 := bv64_toNat_sub_of_le (by omega)
    apply BitVec.eq_of_toNat_eq
    have hmod : rsp1.toNat &&& (2 ^ 4 - 1) = rsp1.toNat % 2 ^ 4 := Nat.and_two_pow_sub_one_eq_mod rsp1.toNat 4
    change rsp1.toNat &&& 15 = 0
    change rsp1.toNat &&& 15 = rsp1.toNat % 16 at hmod
    rw [hmod]; omega
  have hAlign2 : X86.rspAlignedEntry rsp2 := by
    unfold X86.rspAlignedEntry at halign ⊢; change rsp.toNat % 16 = 8 at halign
    have h2 : rsp2.toNat = rsp.toNat - 64 := bv64_toNat_sub_of_le (by omega)
    omega
  have hrsp1Lim : rsp1.toNat + 56 ≤ 2 ^ 64 := by
    have h1 : rsp1.toNat = rsp.toNat - 56 := bv64_toNat_sub_of_le (by omega)
    have := rsp.isLt; omega
  have hrsp1_8Ne : rsp1 + 8#64 ≠ 0#64 := by
    have h1 : rsp1.toNat = rsp.toNat - 56 := bv64_toNat_sub_of_le (by omega)
    bv_omega
  have hrsp1_10Ne : rsp1 + 0x10#64 ≠ 0#64 := by
    have h1 : rsp1.toNat = rsp.toNat - 56 := bv64_toNat_sub_of_le (by omega)
    bv_omega
  have hsb56 : X86.stackBytes rsp cap =
      X86.stackBytes rsp1 (cap - 56) ∗ X86.ptsToUninit rsp1 56 :=
    X86.stackBytes_split_eq (by omega) h264
  refine X86.Reaches.mono_pre (by rw [hsb56]; exact X86.Entails.rfl) ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp1 (cap - 56) ∗ _)) ?_
  refine split_stackBytes_pre (by omega : 8 ≤ cap - 56) (by omega) ?_
  have hr2 : rsp1 - 8#64 = rsp2 := by dsimp only [rsp1, rsp2]; bv_omega
  have hc2 : cap - 56 - 8 = cap - 64 := by omega
  rw [hr2, hc2]
  have h56Split : X86.ptsToUninit rsp1 56 =
      X86.ptsToUninit rsp1 8 ∗ X86.ptsToUninit (rsp1 + 8#64) 8 ∗
      X86.ptsToUninit (rsp1 + 0x10#64) 16 ∗ X86.ptsToUninit (rsp1 + 0x20#64) 16 ∗
      X86.ptsToUninit (rsp1 + 0x30#64) 8 := by
    have s1 : X86.ptsToUninit rsp1 56 = X86.ptsToUninit rsp1 8 ∗ X86.ptsToUninit (rsp1 + 8#64) 48 := by
      simpa [bv64_add_ofNat] using X86.ptsToUninit_add (addr := rsp1) (n := 8) (m := 48) (by decide)
    have s2 : X86.ptsToUninit (rsp1 + 8#64) 48 = X86.ptsToUninit (rsp1 + 8#64) 8 ∗ X86.ptsToUninit (rsp1 + 0x10#64) 40 := by
      have ha : (rsp1 + 8#64) + BitVec.ofNat 64 8 = rsp1 + 0x10#64 := by bv_omega
      have h := X86.ptsToUninit_add (addr := rsp1 + 8#64) (n := 8) (m := 40) (by decide)
      rw [ha] at h; exact h
    have s3 : X86.ptsToUninit (rsp1 + 0x10#64) 40 = X86.ptsToUninit (rsp1 + 0x10#64) 16 ∗ X86.ptsToUninit (rsp1 + 0x20#64) 24 := by
      have ha : (rsp1 + 0x10#64) + BitVec.ofNat 64 16 = rsp1 + 0x20#64 := by bv_omega
      have h := X86.ptsToUninit_add (addr := rsp1 + 0x10#64) (n := 16) (m := 24) (by decide)
      rw [ha] at h; exact h
    have s4 : X86.ptsToUninit (rsp1 + 0x20#64) 24 = X86.ptsToUninit (rsp1 + 0x20#64) 16 ∗ X86.ptsToUninit (rsp1 + 0x30#64) 8 := by
      have ha : (rsp1 + 0x20#64) + BitVec.ofNat 64 16 = rsp1 + 0x30#64 := by bv_omega
      have h := X86.ptsToUninit_add (addr := rsp1 + 0x20#64) (n := 16) (m := 8) (by decide)
      rw [ha] at h; exact h
    rw [s1, s2, s3, s4]
  refine X86.Reaches.mono_pre (by rw [h56Split]; exact X86.Entails.rfl) ?_
  -- 00: sub $0x38, %rsp; 04: mov $6, %edi; 09: call raise(6) (returns 0 since SIGABRT is blocked)
  let rb1 := (rb.writeReg64 .rsp rsp1).setRFlags (computeSub .Q64 rsp 0x38#64 false rb.rflags.df).2
  have hdf1 : rb1.rflags.df = false := by dsimp only [rb1, computeSub]; exact hdf
  refine step_bind hc00 (by
      have h := step_sub_reg64_imm (cfg := cfg) (pc := base) (imm := 0x38#64)
        (bs := [0x48#8, 0x83#8, 0xec#8, 0x38#8]) (r := .rsp) (rb := rb)
        (hext _) (by decide) (by decide) (by decide)
      simpa [rb1, rsp1, rsp, bv64_add_ofNat] using h) (by sep_perm) ?_
  let rb2 := rb1.writeReg64 .rdi 6#64
  refine step_bind hc04 (by
      have h := step_mov_reg32_imm (cfg := cfg) (pc := base + 4#64) (imm := 6#64)
        (bs := [0xbf#8, 0x06#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .rdi) (rb := rb1)
        (hext _) (by decide) (by decide) (by decide)
      simpa [rb2, bv64_add_ofNat] using h) (by sep_perm) ?_
  let rbCall1 := rb2.writeReg64 .rsp rsp2
  have hs09 : X86.Reaches cfg (base + 9#64)
      (X86.codeAt (base + 9#64) [0xe8#8, r0, r1, r2, r3] ∗ X86.regsOwn rb2 ∗ X86.ptsToUninit rsp2 8)
      (fun pc' => ⌜pc' = pl.atomAddr raiseAtomId⌝ ∗ X86.regsOwn rbCall1 ∗
        X86.retSlot rsp2 (base + 0x0e#64)) := by
    have h := step_call_rel (cfg := cfg) (pc := base + 9#64)
      (disp := (X86.Obj.word32OfBytesLE [r0, r1, r2, r3] 0).signExtend 64)
      (bs := [0xe8#8, r0, r1, r2, r3]) (rb := rb2) (hext _) (by simp) (by simp) (decode_callRel_5 r0 r1 r2 r3)
    dsimp only [List.length_cons, List.length_nil] at h
    have hsp : rb2.readReg64 .rsp - 8#64 = rsp2 := hr2
    rw [hsp, hRW, bv64_add_ofNat, hTgtRaise] at h; simpa [rbCall1, X86.retSlot] using h
  refine step_bind hc09 hs09 (by sep_perm) ?_
  have htd : X86.emp ⊢ tlsRes none ∗ x86V4Arch.ditInv .erased := by
    dsimp only [tlsRes, x86V4Arch, x86V4ArchWith]; sep_perm
  have hdit : X86.emp ⊢ x86V4Arch.ditInv .erased := by
    dsimp only [x86V4Arch, x86V4ArchWith]; exact X86.Entails.rfl
  have hraise := raise_sigabrt_blocked_fnSpecAt (onExit := onExit) (oom := oom) (onFault := onFault)
    (pl := pl) tp mask 0#64 qTid hpl rbCall1 (base + 0x0e#64) (cap - 64) hAlign2 hdf1
    (by dsimp only [raiseSigabrtBlockedFnSpec]; omega)
  dsimp only [raiseSigabrtBlockedFnSpec, tlsRes] at hraise
  rw [readCallConvArgs_sysv6] at hraise; dsimp only [] at hraise
  have hrspCall1 : rbCall1.readReg64 .rsp = rsp2 := rfl
  rw [hrspCall1] at hraise
  have hraisePure : (rbCall1.readReg64 .rdi).truncate 32 = AsmCore.LINUX_SIGABRT ∧
      (mask &&& AsmCore.SIGABRT_MASK) ≠ 0#64 ∧
      (0#64 &&& ~~~(mask &&& ~~~AsmCore.SIG_UNBLOCKABLE_MASK)) = 0#64 := ⟨rfl, hblk, BitVec.zero_and⟩
  refine X86.Reaches.bind_at
    (X86.Reaches.conseq (by
        have hfsDup : X86.fsBaseOwnAt .discarded tp ⊢ X86.fsBaseOwnAt .discarded tp ∗ X86.fsBaseOwnAt .discarded tp :=
          X86.Entails.of_eq (X86.pers_dup _)
        refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.fsBaseOwnAt .discarded tp ∗ _)) ?_
        refine X86.Entails.trans (X86.sepConj_mono_left _ hfsDup) ?_
        refine X86.Entails.trans (X86.Entails.of_eq (X86.emp_sepConj _).symm) ?_
        refine X86.Entails.trans (X86.sepConj_mono_left _ hdit) ?_
        refine X86.Entails.trans (X86.pure_sepConj_intro_left hraisePure X86.Entails.rfl) ?_
        sep_perm)
      (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
      (X86.Reaches.frame _ hraise)) ?_
  refine X86.Reaches.mono_pre (by
      sep_perm :
      _ ⊢ ((∃ₛ rb3 : X86Regs,
          ⌜SysvPreserved sysv6Cc rbCall1 rb3⌝ ∗
          X86.regsOwn rb3 ∗ X86.retSlot rsp2 (base + 0x0e#64) ∗
          X86.stackBytes rsp2 (cap - 64) ∗
          ⌜readCallConvRets sysv6Cc rb3 = [.int .w64 0#64]⌝ ∗
          X86.sigMaskOwn (mask &&& ~~~AsmCore.SIG_UNBLOCKABLE_MASK) ∗
          X86.sigPendingOwn (0#64 ||| AsmCore.SIGABRT_MASK) ∗
          TlsSelfPtr tp ∗ X86.ptsToU32 (tp + 0x30#64) qTid 1#32) ∗ _)) ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun rb3 => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜SysvPreserved sysv6Cc rbCall1 rb3⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hpres3 => ?_
  have hrsp3 : rb3.readReg64 .rsp = rsp1 := by
    have h := hpres3.1; change rb3.readReg64 .rsp = rsp2 + 8#64 at h
    rw [h]; dsimp only [rsp2, rsp1]; bv_omega
  have hdf3 : rb3.rflags.df = false := hpres3.2.1.trans hdf1
  -- 0e: xor %edi, %edi; 10: call __block_all_sigs(NULL)
  have hs0e := step_xor_reg32_self (cfg := cfg) (pc := base + 0x0e#64)
    (bs := [0x31#8, 0xff#8]) (r := .rdi) (rb := rb3) (hext _) (by decide) (by decide) (by decide)
  refine step_bind_exists_pure hc0e (by simpa [bv64_add_ofNat] using hs0e) (by sep_perm)
    fun rb4 hag4 => ?_
  have hreg4 : ∀ r, rb4.readReg64 r = (rb3.writeReg64 .rdi 0#64).readReg64 r := fun r => agreeExcept_af_regs hag4 r
  have hdf4 : rb4.rflags.df = false := by
    have h := agreeExcept_af_df hag4
    change rb4.rflags.df = (computeLogicFlags .D32 0#64 rb3.rflags.df).1.df at h
    unfold computeLogicFlags at h; exact h.trans hdf3
  let rbCall2 := rb4.writeReg64 .rsp rsp2
  refine reclaim_ptsTo_pre (addr := rsp2) (bs := AsmCore.leBytes64 (base + 0x0e#64))
    (by dsimp only [X86.retSlot, X86.ptsToU64]; sep_perm) ?_
  rw [AtomSep.Pure.leBytes64_length]
  have hs10 : X86.Reaches cfg (base + 0x10#64)
      (X86.codeAt (base + 0x10#64) [0xe8#8, b0, b1, b2, b3] ∗ X86.regsOwn rb4 ∗ X86.ptsToUninit rsp2 8)
      (fun pc' => ⌜pc' = pl.atomAddr block_all_sigsAtomId⌝ ∗ X86.regsOwn rbCall2 ∗
        X86.retSlot rsp2 (base + 0x15#64)) := by
    have h := step_call_rel (cfg := cfg) (pc := base + 0x10#64)
      (disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64)
      (bs := [0xe8#8, b0, b1, b2, b3]) (rb := rb4) (hext _) (by simp) (by simp) (decode_callRel_5 b0 b1 b2 b3)
    dsimp only [List.length_cons, List.length_nil] at h
    have hsp : rb4.readReg64 .rsp - 8#64 = rsp2 := by rw [hreg4 .rsp]; change rb3.readReg64 .rsp - 8#64 = _; rw [hrsp3]; exact hr2
    rw [hsp, hBW, bv64_add_ofNat, hTgtBlkAll] at h; simpa [rbCall2, X86.retSlot] using h
  refine step_bind hc10 hs10 (by sep_perm) ?_
  let mask1 := mask &&& ~~~AsmCore.SIG_UNBLOCKABLE_MASK
  let pend1 := 0#64 ||| AsmCore.SIGABRT_MASK
  have hblkAll := block_all_sigs_null_fnSpecAt (onExit := onExit) (oom := oom) (onFault := onFault)
    (pl := pl) mask1 pend1 hpl.allMaskNe rbCall2 (base + 0x15#64) (cap - 64) hAlign2 hdf4
    (by dsimp only [blockAllSigsNullFnSpec]; omega)
  dsimp only [blockAllSigsNullFnSpec] at hblkAll
  rw [readCallConvArgs_sysv6] at hblkAll; dsimp only [] at hblkAll
  have hrspCall2 : rbCall2.readReg64 .rsp = rsp2 := rfl
  rw [hrspCall2] at hblkAll
  have hblkAllPure : rbCall2.readReg64 .rdi = 0#64 ∧
      (pend1 &&& ~~~((mask1 ||| muslAllMaskRaw) &&& ~~~AsmCore.SIG_UNBLOCKABLE_MASK)) = 0#64 := by
    refine ⟨hreg4 .rdi, ?_⟩
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    dsimp only [pend1, mask1, muslAllMaskRaw, AsmCore.SIGABRT_MASK, AsmCore.SIG_UNBLOCKABLE_MASK]
    by_cases h5 : i = 5
    · subst h5
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, BitVec.getLsbD_zero,
        show (0xffffffffffffffff#64 : BitVec 64).getLsbD 5 = true from rfl,
        show (0x0000000000040100#64 : BitVec 64).getLsbD 5 = false from rfl,
        show (5 : Nat) < 64 from by decide, decide_true,
        Bool.or_true, Bool.not_false, Bool.and_true, Bool.not_true, Bool.and_false]
    · have hbit : (0x20#64 : BitVec 64).getLsbD i = false := by
        rcases i with _ | _ | _ | _ | _ | _ | i
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · exact absurd rfl h5
        · have hpow : 32 < 2 ^ (i + 6) :=
            Nat.lt_of_lt_of_le (by decide : 32 < 2 ^ 6) (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 6 ≤ i + 6))
          simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 32 < 2 ^ 64),
            Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hpow]; rfl
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_zero, hbit, Bool.or_false, Bool.false_and]
  refine X86.Reaches.bind_at
    (X86.Reaches.conseq (by
        refine X86.Entails.trans (X86.Entails.of_eq (X86.emp_sepConj _).symm) ?_
        refine X86.Entails.trans (X86.sepConj_mono_left _ htd) ?_
        refine X86.Entails.trans (X86.pure_sepConj_intro_left hblkAllPure X86.Entails.rfl) ?_
        sep_perm)
      (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
      (X86.Reaches.frame _ hblkAll)) ?_
  refine X86.Reaches.mono_pre (by
      sep_perm :
      _ ⊢ ((∃ₛ rb5 : X86Regs,
          ⌜SysvPreserved sysv6Cc rbCall2 rb5⌝ ∗
          X86.regsOwn rb5 ∗ X86.retSlot rsp2 (base + 0x15#64) ∗
          X86.stackBytes rsp2 (cap - 64) ∗
          X86.sigMaskOwn ((mask1 ||| muslAllMaskRaw) &&& ~~~AsmCore.SIG_UNBLOCKABLE_MASK) ∗
          X86.sigPendingOwn pend1) ∗ _)) ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun rb5 => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜SysvPreserved sysv6Cc rbCall2 rb5⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hpres5 => ?_
  have hrsp5 : rb5.readReg64 .rsp = rsp1 := by
    have h := hpres5.1; change rb5.readReg64 .rsp = rsp2 + 8#64 at h
    rw [h]; exact bv64_sub64_add8 rsp
  have hdf5 : rb5.rflags.df = false := hpres5.2.1.trans hdf4
  -- Prune duplicated persistent conjuncts before `__lock` to keep `sep_perm` fast
  refine X86.Reaches.mono_pre (by
      refine X86.Entails.trans (by
          sep_perm :
          _ ⊢ ((X86.codeAt base slice ∗ CodeAtomLoaded lockAtom pl ∗
            X86.regsOwn rb5 ∗ X86.retSlot rsp2 (base + 0x15#64) ∗ X86.stackBytes rsp2 (cap - 64) ∗
            X86.ptsToUninit (rsp1 + 8#64) 8 ∗ X86.ptsToUninit (rsp1 + 0x10#64) 16 ∗
            X86.ptsToUninit (rsp1 + 0x20#64) 16 ∗
            X86.sigActionsOwn acts ∗
            X86.sigMaskOwn ((mask1 ||| muslAllMaskRaw) &&& ~~~AsmCore.SIG_UNBLOCKABLE_MASK) ∗
            X86.sigPendingOwn pend1 ∗
            X86.ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] ∗
            X86.fsBaseOwnAt .discarded tp ∗ TlsSelfPtr tp ∗ X86.ptsToU32 (tp + 0x30#64) qTid 1#32 ∗
            X86.stdoutOwn outBs ∗ X86.stderrOwn errBs ∗ X86.fsOwn qFs entries) ∗ _))
        (X86.sepConj_elim_left _ _)) ?_
  -- 15: lea __abort_lock(%rip), %rdi; 1c: call __lock
  let rb6 := rb5.writeReg64 .rdi (pl.symAddr "__abort_lock")
  refine step_bind hc15 (by
      have h := step_lea_rip (cfg := cfg) (pc := base + 0x15#64)
        (disp := (X86.Obj.word32OfBytesLE [a0, a1, a2, a3] 0).signExtend 64)
        (bs := [0x48#8, 0x8d#8, 0x3d#8, a0, a1, a2, a3]) (dst := .rdi) (rb := rb5)
        (hext _) (by simp) (by simp) (decode_lea_rdi_rip a0 a1 a2 a3)
      dsimp only [List.length_cons, List.length_nil] at h
      rw [hAW, bv64_add_ofNat, hTgtLockSym] at h; exact h) (by sep_perm) ?_
  let rbCall3 := rb6.writeReg64 .rsp rsp2
  refine reclaim_ptsTo_pre (addr := rsp2) (bs := AsmCore.leBytes64 (base + 0x15#64))
    (by dsimp only [X86.retSlot, X86.ptsToU64]; sep_perm) ?_
  rw [AtomSep.Pure.leBytes64_length]
  have hs1c : X86.Reaches cfg (base + 0x1c#64)
      (X86.codeAt (base + 0x1c#64) [0xe8#8, l0, l1, l2, l3] ∗ X86.regsOwn rb6 ∗ X86.ptsToUninit rsp2 8)
      (fun pc' => ⌜pc' = pl.atomAddr lockAtomId⌝ ∗ X86.regsOwn rbCall3 ∗
        X86.retSlot rsp2 (base + 0x21#64)) := by
    have h := step_call_rel (cfg := cfg) (pc := base + 0x1c#64)
      (disp := (X86.Obj.word32OfBytesLE [l0, l1, l2, l3] 0).signExtend 64)
      (bs := [0xe8#8, l0, l1, l2, l3]) (rb := rb6) (hext _) (by simp) (by simp) (decode_callRel_5 l0 l1 l2 l3)
    dsimp only [List.length_cons, List.length_nil] at h
    have hsp : rb6.readReg64 .rsp - 8#64 = rsp2 := by change rb5.readReg64 .rsp - 8#64 = _; rw [hrsp5]; exact hr2
    rw [hsp, hLW, bv64_add_ofNat, hTgtLock] at h; simpa [rbCall3, X86.retSlot] using h
  refine step_bind hc1c hs1c (by sep_perm) ?_
  have hlock := lock_noop_fnSpecAt (cfg := cfg) (pl := pl) rfl hpl.libcDef
    rbCall3 (base + 0x21#64) (cap - 64) hAlign2 hdf5 (by dsimp only [lockNoopFnSpec]; omega)
  dsimp only [lockNoopFnSpec] at hlock
  have hrspCall3 : rbCall3.readReg64 .rsp = rsp2 := rfl
  rw [hrspCall3] at hlock
  refine X86.Reaches.bind_at
    (X86.Reaches.conseq (by
        refine X86.Entails.trans (X86.Entails.of_eq (X86.emp_sepConj _).symm) ?_
        refine X86.Entails.trans (X86.sepConj_mono_left _ htd) ?_
        sep_perm)
      (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
      (X86.Reaches.frame _ hlock)) ?_
  refine X86.Reaches.mono_pre (by
      sep_perm :
      _ ⊢ ((∃ₛ rb7 : X86Regs,
          ⌜SysvPreserved sysv6Cc rbCall3 rb7⌝ ∗
          X86.regsOwn rb7 ∗ X86.retSlot rsp2 (base + 0x21#64) ∗
          X86.stackBytes rsp2 (cap - 64) ∗
          X86.ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8]) ∗ _)) ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun rb7 => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜SysvPreserved sysv6Cc rbCall3 rb7⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hpres7 => ?_
  have hrsp7 : rb7.readReg64 .rsp = rsp1 := by
    have h := hpres7.1; change rb7.readReg64 .rsp = rsp2 + 8#64 at h
    rw [h]; exact bv64_sub64_add8 rsp
  have hdf7 : rb7.rflags.df = false := hpres7.2.1.trans hdf5
  -- 21: pxor %xmm0, %xmm0 -> xmm0 = 0#128
  let rb8 := rb7.writeXmm .xmm0 0#128
  refine step_bind hc21 (by
      have h := ProofLib.X86.Lowering.step_sse_bitwise_reg (cfg := cfg) (pc := base + 0x21#64)
        (bs := [0x66#8, 0x0f#8, 0xef#8, 0xc0#8]) (op := .pxor) (dst := .xmm0) (src := .xmm0) (rb := rb7)
        (hext _) (by decide) (by decide) (by decide)
      have h0 : ProofLib.X86.Lowering.evalSseBitOp .pxor (rb7.readXmm .xmm0) (rb7.readXmm .xmm0) = 0#128 := by
        dsimp only [ProofLib.X86.Lowering.evalSseBitOp]; exact BitVec.xor_self
      simpa [rb8, h0, bv64_add_ofNat] using h) (by sep_perm) ?_
  -- 25: lea 0x10(%rsp), %rsi; 2a: xor %edx, %edx; 2c: mov $6, %r8d
  let rb9 := rb8.writeReg64 .rsi (rsp1 + 0x10#64)
  refine step_bind hc25 (by
      have h := step_lea_baseDisp (cfg := cfg) (pc := base + 0x25#64) (disp := 0x10#64)
        (bs := [0x48#8, 0x8d#8, 0x74#8, 0x24#8, 0x10#8]) (dst := .rsi) (base := .rsp) (rb := rb8)
        (hext _) (by decide) (by decide) (by decide)
      have hsp' : rb8.readReg64 .rsp = rsp1 := hrsp7
      simpa [rb9, hsp', bv64_add_ofNat] using h) (by sep_perm) ?_
  have hs2a := step_xor_reg32_self (cfg := cfg) (pc := base + 0x2a#64)
    (bs := [0x31#8, 0xd2#8]) (r := .rdx) (rb := rb9) (hext _) (by decide) (by decide) (by decide)
  refine step_bind_exists_pure hc2a (by simpa [bv64_add_ofNat] using hs2a) (by sep_perm)
    fun rb10 hag10 => ?_
  have hreg10 : ∀ r, rb10.readReg64 r = (rb9.writeReg64 .rdx 0#64).readReg64 r := fun r => agreeExcept_af_regs hag10 r
  have hxmm10 : rb10.readXmm .xmm0 = 0#128 := by
    have h := hag10.2.1; change rb10.xmms = rb9.xmms at h
    unfold X86Regs.readXmm; rw [h]; rfl
  let rb11 := rb10.writeReg64 .r8 6#64
  refine step_bind hc2c (by
      have h := step_mov_reg32_imm (cfg := cfg) (pc := base + 0x2c#64) (imm := 6#64)
        (bs := [0x41#8, 0xb8#8, 0x06#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .r8) (rb := rb10)
        (hext _) (by decide) (by decide) (by decide)
      simpa [rb11, bv64_add_ofNat] using h) (by sep_perm) ?_
  -- 32: movaps %xmm0, 0x10(%rsp); 37: mov $0xd, %eax; 3c: mov $8, %r10d; 42: movaps %xmm0, 0x20(%rsp); 47: mov %r8, %rdi
  have hal10 : ((rsp1 + 0x10#64) &&& 0xf#64) = 0#64 := bv64_and15_add_mul16 1 hAlign1
  have hal20 : ((rsp1 + 0x20#64) &&& 0xf#64) = 0#64 := bv64_and15_add_mul16 2 hAlign1
  refine step_bind hc32 (by
      have h := step_movaps_zero_uninit (cfg := cfg) (pc := base + 0x32#64) (disp := 0x10#64)
        (bs := [0x0f#8, 0x29#8, 0x44#8, 0x24#8, 0x10#8]) (base := .rsp) (src := .xmm0) (rb := rb11)
        (hext _) (by decide) (by decide) (by decide) hxmm10
        (by have hsp' : rb11.readReg64 .rsp = rsp1 := (hreg10 .rsp).trans hrsp7; rw [hsp']; exact hal10)
      have hsp' : rb11.readReg64 .rsp = rsp1 := (hreg10 .rsp).trans hrsp7
      simpa [hsp', bv64_add_ofNat] using h) (by sep_perm) ?_
  let rb12 := rb11.writeReg64 .rax 0x0d#64
  refine step_bind hc37 (by
      have h := step_mov_reg32_imm (cfg := cfg) (pc := base + 0x37#64) (imm := 0x0d#64)
        (bs := [0xb8#8, 0x0d#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .rax) (rb := rb11)
        (hext _) (by decide) (by decide) (by decide)
      simpa [rb12, bv64_add_ofNat] using h) (by sep_perm) ?_
  let rb13 := rb12.writeReg64 .r10 8#64
  refine step_bind hc3c (by
      have h := step_mov_reg32_imm (cfg := cfg) (pc := base + 0x3c#64) (imm := 8#64)
        (bs := [0x41#8, 0xba#8, 0x08#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .r10) (rb := rb12)
        (hext _) (by decide) (by decide) (by decide)
      simpa [rb13, bv64_add_ofNat] using h) (by sep_perm) ?_
  refine step_bind hc42 (by
      have h := step_movaps_zero_uninit (cfg := cfg) (pc := base + 0x42#64) (disp := 0x20#64)
        (bs := [0x0f#8, 0x29#8, 0x44#8, 0x24#8, 0x20#8]) (base := .rsp) (src := .xmm0) (rb := rb13)
        (hext _) (by decide) (by decide) (by decide) hxmm10
        (by have hsp' : rb13.readReg64 .rsp = rsp1 := (hreg10 .rsp).trans hrsp7; rw [hsp']; exact hal20)
      have hsp' : rb13.readReg64 .rsp = rsp1 := (hreg10 .rsp).trans hrsp7
      simpa [hsp', bv64_add_ofNat] using h) (by sep_perm) ?_
  let rb14 := rb13.writeReg64 .rdi 6#64
  refine step_bind hc47 (step_mov64_eq (rb := rb13) (rb' := rb14) (dst := .rdi) (src := .r8)
    (hext _) (by decide) (by decide) (by decide) (bv64_add_ofNat _ _ _) rfl rfl) (by sep_perm) ?_
  -- Combine the two 16-byte zero slices into a 32-byte zero `k_sigaction` at `rsp1 + 0x10`
  have hjoin32 : X86.ptsTo (rsp1 + 0x10#64) .full (List.replicate 32 0#8) =
      X86.ptsTo (rsp1 + 0x10#64) .full (List.replicate 16 0#8) ∗
      X86.ptsTo (rsp1 + 0x20#64) .full (List.replicate 16 0#8) := by
    have h := X86.ptsTo_append (addr := rsp1 + 0x10#64) (q := .full)
      (bs1 := List.replicate 16 (0#8 : BitVec 8)) (bs2 := List.replicate 16 (0#8 : BitVec 8))
      (by have h10 : (rsp1 + 0x10#64).toNat = rsp1.toNat + 16 := by
            rw [BitVec.toNat_add]; change (rsp1.toNat + 16) % 2 ^ 64 = rsp1.toNat + 16
            exact Nat.mod_eq_of_lt (by omega)
          simp only [List.length_replicate]; omega)
    have hrep : (List.replicate 16 (0#8 : BitVec 8) ++ List.replicate 16 (0#8 : BitVec 8)) = List.replicate 32 0#8 := by decide
    have ha : (rsp1 + 0x10#64) + BitVec.ofNat 64 16 = rsp1 + 0x20#64 := by bv_omega
    rw [hrep, List.length_replicate, ha] at h; exact h
  -- 4a: rt_sigaction(6, rsp1+0x10, NULL, 8)
  have hsi14 : rb14.regs.get .rsi = rsp1 + 0x10#64 := hreg10 .rsi
  have hdx14 : rb14.regs.get .rdx = 0#64 := hreg10 .rdx
  have hdi14 : (rb14.regs.get .rdi).truncate 32 = 6#32 := rfl
  have hvalidDfl : AtomSep.ValidRtSigactionSet ((rb14.regs.get .rdi).truncate 32) (List.replicate 32 0#8) := by
    rw [hdi14]
    refine ⟨by decide, by decide, by decide, by decide, by decide, Or.inl (by decide)⟩
  have hs4a := X86.Reaches.step_syscall_rt_sigaction_set_null_pending
    (onExit := onExit) (oom := oom) (onFault := onFault)
    (pc := base + 0x4a#64) (rb := rb14) (acts := acts) (pend := pend1)
    (qAct := .full) (actBs := List.replicate 32 0#8)
    rfl (by rw [hsi14]; exact hrsp1_10Ne) hvalidDfl hdx14 rfl
  rw [hsi14] at hs4a
  have hpc4c : base + 0x4a#64 + 2#64 = base + 0x4c#64 := by bv_omega
  rw [hpc4c] at hs4a
  let acts2 := AtomSep.updateSigActions acts ((rb14.regs.get .rdi).truncate 32)
    (AtomSep.evalRtSigactionUpdateAbi X86.X86_UAPI_SA_FLAGS (List.replicate 32 0#8))
  let pend2 := AtomSep.evalRtSigactionPending ((rb14.regs.get .rdi).truncate 32) pend1 (List.replicate 32 0#8)
  refine step_bind hc4a hs4a (by
      refine X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.codeAt base slice ∗ (X86.regsOwn rb14 ∗ X86.sigActionsOwn acts ∗ X86.sigPendingOwn pend1 ∗
            (X86.ptsTo (rsp1 + 0x10#64) .full (List.replicate 16 0#8) ∗
             X86.ptsTo (rsp1 + 0x20#64) .full (List.replicate 16 0#8))) ∗ _)) ?_
      rw [← hjoin32]; sep_perm) ?_
  rw [X86.sepConj_assoc]
  refine X86.Reaches.exists_in_ctx fun rcx15 => X86.Reaches.exists_in_ctx fun r11_15 => ?_
  let rb15 := X86.Reaches.afterSyscallRegs rb14 rcx15 r11_15 0#64
  -- 4c: mov %fs:0x0, %rax; 55: mov %r8, %rsi; 58: movslq 0x30(%rax), %rdi; 5c: mov $0xc8, %eax; 61: tkill(1, 6)
  let rb16 := rb15.writeReg64 .rax tp
  refine step_bind hc4c (by
      have h := step_mov_rax_fs0 (cfg := cfg) (pc := base + 0x4c#64) (fsVal := tp) (v := tp)
        (rb := rb15) (dqFs := .discarded) (q := .discarded) (hext _)
      simpa [rb16, TlsSelfPtr, bv64_add_ofNat] using h) (by dsimp only [TlsSelfPtr]; sep_perm) ?_
  let rb17 := rb16.writeReg64 .rsi 6#64
  refine step_bind hc55 (step_mov64_eq (rb := rb16) (rb' := rb17) (dst := .rsi) (src := .r8)
    (hext _) (by decide) (by decide) (by decide) (bv64_add_ofNat _ _ _) rfl rfl) (by sep_perm) ?_
  let rb18 := rb17.writeReg64 .rdi 1#64
  refine step_bind hc58 (by
      have h := step_movsxd_reg64_mem32 (cfg := cfg) (pc := base + 0x58#64) (disp := 0x30#64)
        (bs := [0x48#8, 0x63#8, 0x78#8, 0x30#8]) (dst := .rdi) (base := .rax) (rb := rb17)
        (q := qTid) (v := 1#32) (hext _) (by decide) (by decide) (by decide)
      have hax17 : rb17.readReg64 .rax = tp := rfl
      rw [hax17] at h
      simpa [rb18, bv64_add_ofNat] using h) (by sep_perm) ?_
  let rb19 := rb18.writeReg64 .rax 0xc8#64
  refine step_bind hc5c (by
      have h := step_mov_reg32_imm (cfg := cfg) (pc := base + 0x5c#64) (imm := 0xc8#64)
        (bs := [0xb8#8, 0xc8#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .rax) (rb := rb18)
        (hext _) (by decide) (by decide) (by decide)
      simpa [rb19, bv64_add_ofNat] using h) (by sep_perm) ?_
  have hs61 := X86.Reaches.step_syscall_tkill_sigabrt_blocked
    (onExit := onExit) (oom := oom) (onFault := onFault)
    (pc := base + 0x61#64) (rb := rb19)
    (mask := (mask1 ||| muslAllMaskRaw) &&& ~~~AsmCore.SIG_UNBLOCKABLE_MASK) (pend := pend2)
    rfl rfl rfl (all_mask_blocks_sigabrt mask1)
  have hpc63 : base + 0x61#64 + 2#64 = base + 0x63#64 := by bv_omega
  rw [hpc63] at hs61
  refine step_bind hc61 hs61 (by sep_perm) ?_
  rw [X86.sepConj_assoc]
  refine X86.Reaches.exists_in_ctx fun rcx20 => X86.Reaches.exists_in_ctx fun r11_20 => ?_
  let rb20 := X86.Reaches.afterSyscallRegs rb19 rcx20 r11_20 0#64
  -- 63: mov $0xe, %eax; 68: lea 8(%rsp), %rsi; 6d: mov $1, %edi; 72: movq $0x20, 8(%rsp); 7b: rt_sigprocmask(SIG_UNBLOCK, {0x20}, NULL, 8)
  have hsp20 : rb20.readReg64 .rsp = rsp1 := by
    rw [readReg64_afterSyscallRegs_ne _ _ _ _ .rsp (by decide) (by decide) (by decide),
        readReg64_writeReg64_ne_sig _ (by decide), readReg64_writeReg64_ne_sig _ (by decide),
        readReg64_writeReg64_ne_sig _ (by decide), readReg64_writeReg64_ne_sig _ (by decide),
        readReg64_afterSyscallRegs_ne _ _ _ _ .rsp (by decide) (by decide) (by decide),
        readReg64_writeReg64_ne_sig _ (by decide), readReg64_writeReg64_ne_sig _ (by decide),
        readReg64_writeReg64_ne_sig _ (by decide), readReg64_writeReg64_ne_sig _ (by decide)]
    exact (hreg10 .rsp).trans hrsp7
  let rb21 := rb20.writeReg64 .rax 0x0e#64
  refine step_bind hc63 (by
      have h := step_mov_reg32_imm (cfg := cfg) (pc := base + 0x63#64) (imm := 0x0e#64)
        (bs := [0xb8#8, 0x0e#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .rax) (rb := rb20)
        (hext _) (by decide) (by decide) (by decide)
      simpa [rb21, bv64_add_ofNat] using h) (by sep_perm) ?_
  let rb22 := rb21.writeReg64 .rsi (rsp1 + 8#64)
  refine step_bind hc68 (by
      have h := step_lea_baseDisp (cfg := cfg) (pc := base + 0x68#64) (disp := 8#64)
        (bs := [0x48#8, 0x8d#8, 0x74#8, 0x24#8, 0x08#8]) (dst := .rsi) (base := .rsp) (rb := rb21)
        (hext _) (by decide) (by decide) (by decide)
      have hsp' : rb21.readReg64 .rsp = rsp1 := (readReg64_writeReg64_ne_sig _ (by decide) _).trans hsp20
      simpa [rb22, hsp', bv64_add_ofNat] using h) (by sep_perm) ?_
  let rb23 := rb22.writeReg64 .rdi 1#64
  refine step_bind hc6d (by
      have h := step_mov_reg32_imm (cfg := cfg) (pc := base + 0x6d#64) (imm := 1#64)
        (bs := [0xbf#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .rdi) (rb := rb22)
        (hext _) (by decide) (by decide) (by decide)
      simpa [rb23, bv64_add_ofNat] using h) (by sep_perm) ?_
  refine step_bind hc72 (by
      have h := step_mov_mem64_imm_uninit (cfg := cfg) (pc := base + 0x72#64) (disp := 8#64) (imm := 0x20#64)
        (bs := [0x48#8, 0xc7#8, 0x44#8, 0x24#8, 0x08#8, 0x20#8, 0x00#8, 0x00#8, 0x00#8])
        (base := .rsp) (rb := rb23) (hext _) (by decide) (by decide) (by decide)
      have hsp' : rb23.readReg64 .rsp = rsp1 :=
        (readReg64_writeReg64_ne_sig _ (by decide) _).trans
          ((readReg64_writeReg64_ne_sig _ (by decide) _).trans
            ((readReg64_writeReg64_ne_sig _ (by decide) _).trans hsp20))
      simpa [hsp', bv64_add_ofNat] using h) (by sep_perm) ?_
  have hdfl2 : (acts2 AsmCore.LINUX_SIGABRT).handler = AsmCore.SIG_DFL := by
    dsimp only [acts2]
    have h6 : (rb14.regs.get .rdi).truncate 32 = AsmCore.LINUX_SIGABRT := rfl
    rw [h6, AtomSep.updateSigActions_self]
    decide
  have hpend2Zero : pend2 &&& ~~~AsmCore.SIGABRT_MASK = 0#64 := by
    dsimp only [pend2, pend1, AtomSep.evalRtSigactionPending]
    have : AsmCore.word64OfBytesLE (List.replicate 32 0#8) 0 = 0#64 := by decide
    rw [hdi14, this]; dsimp only [AsmCore.LINUX_SIGABRT, AsmCore.SIG_IGN, AsmCore.SIGABRT_MASK]
    decide
  have hdeliv : ((pend2 ||| AsmCore.SIGABRT_MASK) &&&
      ~~~AtomSep.evalRtSigprocmaskUpdate ((rb23.regs.get .rdi).truncate 32)
        ((mask1 ||| muslAllMaskRaw) &&& ~~~AsmCore.SIG_UNBLOCKABLE_MASK)
        (AsmCore.leBytes64 0x20#64)) = AsmCore.SIGABRT_MASK :=
    sigabrt_unblock_delivers hpend2Zero
  have hdx23 : rb23.regs.get .rdx = 0#64 := by
    change rb23.readReg64 .rdx = 0#64
    rw [readReg64_writeReg64_ne_sig _ (by decide), readReg64_writeReg64_ne_sig _ (by decide),
        readReg64_writeReg64_ne_sig _ (by decide),
        readReg64_afterSyscallRegs_ne _ _ _ _ .rdx (by decide) (by decide) (by decide),
        readReg64_writeReg64_ne_sig _ (by decide), readReg64_writeReg64_ne_sig _ (by decide),
        readReg64_writeReg64_ne_sig _ (by decide), readReg64_writeReg64_ne_sig _ (by decide),
        readReg64_afterSyscallRegs_ne _ _ _ _ .rdx (by decide) (by decide) (by decide)]
    exact hdx14
  have hr10_23 : rb23.regs.get .r10 = 8#64 := by
    change rb23.readReg64 .r10 = 8#64
    rw [readReg64_writeReg64_ne_sig _ (by decide), readReg64_writeReg64_ne_sig _ (by decide),
        readReg64_writeReg64_ne_sig _ (by decide),
        readReg64_afterSyscallRegs_ne _ _ _ _ .r10 (by decide) (by decide) (by decide),
        readReg64_writeReg64_ne_sig _ (by decide), readReg64_writeReg64_ne_sig _ (by decide),
        readReg64_writeReg64_ne_sig _ (by decide), readReg64_writeReg64_ne_sig _ (by decide),
        readReg64_afterSyscallRegs_ne _ _ _ _ .r10 (by decide) (by decide) (by decide),
        readReg64_writeReg64_ne_sig _ (by decide)]
    rfl
  have hsi23 : rb23.regs.get .rsi = rsp1 + 8#64 := rfl
  have hs7b := X86.Reaches.step_syscall_rt_sigprocmask_deliver_sigabrt
    (onExit := onExit) (oom := oom) (onFault := onFault)
    (pc := base + 0x7b#64) (rb := rb23)
    (acts := acts2) (mask := (mask1 ||| muslAllMaskRaw) &&& ~~~AsmCore.SIG_UNBLOCKABLE_MASK)
    (pend := pend2 ||| AsmCore.SIGABRT_MASK) (qSet := .full) (qFs := qFs)
    (setBs := AsmCore.leBytes64 0x20#64) (outBs := outBs) (errBs := errBs) (entries := entries)
    (post := post) rfl (Or.inr (Or.inl rfl)) (by rw [hsi23]; exact hrsp1_8Ne) (AtomSep.Pure.leBytes64_length 0x20#64) hdx23 hr10_23 hdeliv hdfl2 hexit
  rw [hsi23] at hs7b
  exact X86.Reaches.mono_pre (by
      dsimp only [X86.ptsToU64]
      refine X86.Entails.trans (by sep_perm : _ ⊢ ((X86.codeAt base slice ∗ X86.regsOwn rb23 ∗
          X86.sigActionsOwn acts2 ∗
          X86.sigMaskOwn ((mask1 ||| muslAllMaskRaw) &&& ~~~AsmCore.SIG_UNBLOCKABLE_MASK) ∗
          X86.sigPendingOwn (pend2 ||| AsmCore.SIGABRT_MASK) ∗
          X86.ptsTo (rsp1 + 8#64) .full (AsmCore.leBytes64 0x20#64) ∗
          X86.stdoutOwn outBs ∗ X86.stderrOwn errBs ∗ X86.fsOwn qFs entries) ∗ _)) ?_
      refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
      exact X86.Entails.trans (X86.sepConj_mono_left _ hc7b) (by sep_perm)) hs7b

end

end VerifiedLibraries.MuslRustX86
