/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRustX86.Proofs.Spec
public import VerifiedLibraries.MuslRustX86.Proofs.MemOps

import ProofLib.X86.SymExec.StepShapes
import ProofLib.X86.Sep.Tactics
import VerifiedLibraries.MuslRustX86.Proofs.StepHelpers
import VerifiedLibraries.MuslRustX86.Proofs.ExtraStepHelpers
import VerifiedLibraries.MuslRustX86.Proofs.Leaves

/-!
# Verified x86-64 `memset` and `MuslRustX86MemIface`

Machine-code correctness proof for musl x86-64 `memset` (`memsetAtom`, 196 bytes, 0 relocations):
- `memset_fnSpecAt` (`Spec.memsetFnSpec`)
- `memset_uninit_fnSpecAt` (`memsetUninitFnSpec`)
- `MuslRustX86MemIface` / `muslRustX86MemIface_of_atoms` bundling `memcpy`, `memmove`, and
  `memset` (initialized and uninitialized destination variants).
-/

set_option autoImplicit false

open AtomSep (Dfrac)
open X86 X86.ObjLink ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open VerifiedLibraries.MuslRustX86.Helpers
open scoped X86.SepNotation

namespace VerifiedLibraries.MuslRustX86

public section

/-- Abstract memory-operations interface for `memcpy`, `memmove`, and `memset`. -/
structure MuslRustX86MemIface (pl : LinkPlacement) (ctx : X86.SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (oom : X86.State → Prop) (onFault : String → Prop) : Prop where
  memcpy_spec : ∀ dst src qSrc srcBs dstOld,
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.atomAddr memcpyAtomId) ctx
      (memcpyFnSpec dst src qSrc srcBs dstOld)
  memcpy_uninit_spec : ∀ dst src qSrc srcBs,
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.atomAddr memcpyAtomId) ctx
      (memcpyUninitFnSpec dst src qSrc srcBs)
  memmove_spec : ∀ dst src qSrc srcBs dstOld,
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.atomAddr memmoveAtomId) ctx
      (memmoveFnSpec dst src qSrc srcBs dstOld)
  memmove_uninit_spec : ∀ dst src qSrc srcBs,
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.atomAddr memmoveAtomId) ctx
      (memmoveUninitFnSpec dst src qSrc srcBs)
  memset_spec : ∀ dst c oldBs,
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.atomAddr memsetAtomId) ctx
      (memsetFnSpec dst c oldBs)
  memset_uninit_spec : ∀ dst c n,
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.atomAddr memsetAtomId) ctx
      (memsetUninitFnSpec dst c n)

end

/-! ## 1. Pure byte-broadcast and `Filled` buffer helpers -/

private def broadcastByte64 (c : BitVec 8) : BitVec 64 :=
  BitVec.ofNat 64 (c.toNat * 0x0101010101010101)

private theorem imul_broadcast_eq (c : BitVec 8) :
    BitVec.ofInt 64 (sInt .Q64 (c.zeroExtend 64) * sInt .Q64 0x0101010101010101#64) &&& opSizeMask .Q64 =
      broadcastByte64 c := by
  have hc : c.toNat < 256 := c.isLt
  have hmask64 : ∀ x : BitVec 64, x &&& opSizeMask .Q64 = x := fun x => by
    change x &&& BitVec.allOnes 64 = x; exact BitVec.and_allOnes
  have h1 : sInt .Q64 (c.zeroExtend 64) = (c.toNat : Int) := by
    dsimp only [sInt]; rw [hmask64]
    have hto : (c.zeroExtend 64).toNat = c.toNat := by
      simp only [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
    rw [hto]
    have hlt : ¬ (c.toNat ≥ 1 <<< (OpSize.Q64.bits - 1)) := by
      change ¬ (c.toNat ≥ 2 ^ 63); omega
    simp only [hlt, ↓reduceIte]; rfl
  have h2 : sInt .Q64 0x0101010101010101#64 = (0x0101010101010101 : Int) := by decide
  rw [h1, h2, hmask64]
  apply BitVec.eq_of_toNat_eq
  dsimp only [broadcastByte64]
  simp only [BitVec.toNat_ofInt, BitVec.toNat_ofNat]
  have hprod : (c.toNat : Int) * (0x0101010101010101 : Int) = ((c.toNat * 0x0101010101010101 : Nat) : Int) := by
    omega
  rw [hprod]
  have hmod : ((c.toNat * 0x0101010101010101 : Nat) : Int) % ((2 ^ 64 : Nat) : Int) =
      ((c.toNat * 0x0101010101010101 % 2 ^ 64 : Nat) : Int) := by omega
  change (((c.toNat * 0x0101010101010101 : Nat) : Int) % ((2 ^ 64 : Nat) : Int)).toNat = _
  rw [hmod, Int.toNat_natCast]

private theorem broadcast_byte_k (c : BitVec 8) (k : Nat) (hk : k < 8) :
    (broadcastByte64 c).extractLsb' (k * 8) 8 = c := by
  have hc : c.toNat < 256 := c.isLt
  apply BitVec.eq_of_toNat_eq
  dsimp only [broadcastByte64, BitVec.extractLsb']
  simp only [BitVec.toNat_ofNat]
  have hlt : c.toNat * 0x0101010101010101 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hlt, Nat.shiftRight_eq_div_pow]
  have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · have hq : c.toNat * 0x0101010101010101 / 2 ^ (1 * 8) = c.toNat * 0x01010101010101 := by omega
    rw [hq]; omega
  · have hq : c.toNat * 0x0101010101010101 / 2 ^ (2 * 8) = c.toNat * 0x010101010101 := by omega
    rw [hq]; omega
  · have hq : c.toNat * 0x0101010101010101 / 2 ^ (3 * 8) = c.toNat * 0x0101010101 := by omega
    rw [hq]; omega
  · have hq : c.toNat * 0x0101010101010101 / 2 ^ (4 * 8) = c.toNat * 0x01010101 := by omega
    rw [hq]; omega
  · have hq : c.toNat * 0x0101010101010101 / 2 ^ (5 * 8) = c.toNat * 0x010101 := by omega
    rw [hq]; omega
  · have hq : c.toNat * 0x0101010101010101 / 2 ^ (6 * 8) = c.toNat * 0x0101 := by omega
    rw [hq]; omega
  · have hq : c.toNat * 0x0101010101010101 / 2 ^ (7 * 8) = c.toNat := by omega
    rw [hq]; omega

private theorem leBytes64_broadcast (c : BitVec 8) :
    AsmCore.leBytes64 (broadcastByte64 c) = List.replicate 8 c := by
  dsimp only [AsmCore.leBytes64, List.replicate]
  simp only [List.cons.injEq, and_true]
  exact ⟨broadcast_byte_k c 0 (by decide), broadcast_byte_k c 1 (by decide),
    broadcast_byte_k c 2 (by decide), broadcast_byte_k c 3 (by decide),
    broadcast_byte_k c 4 (by decide), broadcast_byte_k c 5 (by decide),
    broadcast_byte_k c 6 (by decide), broadcast_byte_k c 7 (by decide)⟩

private theorem leBytes32_broadcast (c : BitVec 8) :
    AsmCore.leBytes32 ((broadcastByte64 c).truncate 32) = List.replicate 4 c := by
  have htr : ∀ k, k < 4 → ((broadcastByte64 c).truncate 32).extractLsb' (k * 8) 8 = c := fun k hk => by
    have h1 : ((broadcastByte64 c).truncate 32).extractLsb' (k * 8) 8 =
        (broadcastByte64 c).extractLsb' (k * 8) 8 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
        show k * 8 + i < 32 by omega]
    exact h1.trans (broadcast_byte_k c k (by omega))
  dsimp only [AsmCore.leBytes32, List.replicate]
  simp only [List.cons.injEq, and_true]
  exact ⟨htr 0 (by decide), htr 1 (by decide), htr 2 (by decide), htr 3 (by decide)⟩

private theorem leBytes16_broadcast (c : BitVec 8) :
    [((broadcastByte64 c).truncate 16).extractLsb' 0 8,
     ((broadcastByte64 c).truncate 16).extractLsb' 8 8] = List.replicate 2 c := by
  have htr : ∀ k, k < 2 → ((broadcastByte64 c).truncate 16).extractLsb' (k * 8) 8 = c := fun k hk => by
    have h1 : ((broadcastByte64 c).truncate 16).extractLsb' (k * 8) 8 =
        (broadcastByte64 c).extractLsb' (k * 8) 8 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
        show k * 8 + i < 16 by omega]
    exact h1.trans (broadcast_byte_k c k (by omega))
  dsimp only [List.replicate]
  simp only [List.cons.injEq, and_true]
  exact ⟨htr 0 (by decide), htr 1 (by decide)⟩

private def overwriteBytes (bs : List (BitVec 8)) (off len : Nat) (c : BitVec 8) : List (BitVec 8) :=
  bs.take off ++ List.replicate len c ++ bs.drop (off + len)

private theorem overwriteBytes_length {bs : List (BitVec 8)} {off len : Nat} {c : BitVec 8}
    (hle : off + len ≤ bs.length) :
    (overwriteBytes bs off len c).length = bs.length := by
  simp only [overwriteBytes, List.length_append, List.length_take, List.length_replicate, List.length_drop]
  omega

private theorem overwriteBytes_getElem {bs : List (BitVec 8)} {off len : Nat} {c : BitVec 8}
    (hle : off + len ≤ bs.length) {i : Nat} (hi : i < (overwriteBytes bs off len c).length) :
    (overwriteBytes bs off len c)[i]'hi =
      if off ≤ i ∧ i < off + len then c else bs[i]'(by rw [overwriteBytes_length hle] at hi; exact hi) := by
  have h1 : (bs.take off).length = off := List.length_take_of_le (by omega)
  have h2 : (bs.take off ++ List.replicate len c).length = off + len := by simp [h1]
  have hL : (bs.take off ++ List.replicate len c ++ bs.drop (off + len))[i]'(by simpa [overwriteBytes] using hi) =
      if off ≤ i ∧ i < off + len then c else bs[i]'(by rw [overwriteBytes_length hle] at hi; exact hi) := by
    by_cases hlt1 : i < off
    · have hlt2 : i < (bs.take off ++ List.replicate len c).length := by omega
      rw [List.getElem_append_left hlt2, List.getElem_append_left (by omega : i < (bs.take off).length),
        List.getElem_take]
      simp [show ¬ (off ≤ i ∧ i < off + len) by omega]
    · by_cases hlt2 : i < off + len
      · rw [List.getElem_append_left (by omega : i < (bs.take off ++ List.replicate len c).length),
          List.getElem_append_right (by omega : (bs.take off).length ≤ i), List.getElem_replicate]
        simp [show off ≤ i ∧ i < off + len by omega]
      · rw [List.getElem_append_right (by omega : (bs.take off ++ List.replicate len c).length ≤ i),
          List.getElem_drop]
        simp only [show ¬ (off ≤ i ∧ i < off + len) by omega, ↓reduceIte]
        congr 1; omega
  exact hL

private theorem overwriteBytes_eq (bs : List (BitVec 8)) (off len : Nat) (c : BitVec 8) :
    overwriteBytes bs off len c = bs.take off ++ List.replicate len c ++ bs.drop (off + len) := rfl

attribute [irreducible] overwriteBytes

/-- Buffer invariant: all indices `< lo` and `≥ hi` already hold `c`. -/
private def Filled (bs : List (BitVec 8)) (lo hi : Nat) (c : BitVec 8) : Prop :=
  ∀ (i : Nat) (hi' : i < bs.length), (i < lo ∨ hi ≤ i) → bs[i]'hi' = c

private theorem filled_init (bs : List (BitVec 8)) (c : BitVec 8) :
    Filled bs 0 bs.length c := fun _ hi' h => by omega

private theorem filled_overwrite_lo {bs : List (BitVec 8)} {lo hi off len : Nat} {c : BitVec 8}
    (hf : Filled bs lo hi c) (hoff : off ≤ lo) (hle : off + len ≤ bs.length) :
    Filled (overwriteBytes bs off len c) (Nat.max lo (off + len)) hi c := by
  intro i hi' hcond
  rw [overwriteBytes_getElem hle]
  by_cases hin : off ≤ i ∧ i < off + len
  · simp [hin]
  · simp only [hin, ↓reduceIte]
    have hi'' : i < bs.length := by rw [overwriteBytes_length hle] at hi'; exact hi'
    have hmax : i < lo ∨ hi ≤ i := by
      rcases hcond with h | h
      · left; simp only [Nat.max_def] at h; split at h <;> omega
      · right; exact h
    exact hf i hi'' hmax

private theorem filled_overwrite_hi {bs : List (BitVec 8)} {lo hi off len : Nat} {c : BitVec 8}
    (hf : Filled bs lo hi c) (hhi : hi ≤ off + len) (hle : off + len ≤ bs.length) :
    Filled (overwriteBytes bs off len c) lo (Nat.min hi off) c := by
  intro i hi' hcond
  rw [overwriteBytes_getElem hle]
  by_cases hin : off ≤ i ∧ i < off + len
  · simp [hin]
  · simp only [hin, ↓reduceIte]
    have hi'' : i < bs.length := by rw [overwriteBytes_length hle] at hi'; exact hi'
    have hmin : i < lo ∨ hi ≤ i := by
      rcases hcond with h | h
      · left; exact h
      · right; simp only [Nat.min_def] at h; split at h <;> omega
    exact hf i hi'' hmin

private theorem eq_replicate_of_filled {bs : List (BitVec 8)} {lo hi : Nat} {c : BitVec 8}
    (hf : Filled bs lo hi c) (hcov : hi ≤ lo) :
    bs = List.replicate bs.length c := by
  refine List.ext_getElem (by simp) fun i hi' _ => ?_
  rw [List.getElem_replicate]
  exact hf i hi' (by omega)

/-! ## 2. Instruction step helpers for `memset` -/

private theorem elim_agreeExcept_zero {P Q : X86.SepProp} {rb : X86Regs} :
    (P ∗ (∃ₛ rbF : X86Regs, ⌜X86Regs.agreeExcept 0#16 RFlagsMask.none rb rbF⌝ ∗ X86.regsOwn rbF) ∗ Q) ⊢
      (P ∗ X86.regsOwn rb ∗ Q) :=
  X86.sepConj_mono_right _ (X86.sepConj_mono_left _ (X86.sepExists_elim fun _ =>
    X86.pure_sepConj_elim_left fun hag => by
      rw [X86Regs.agreeExcept_zero_iff.mp hag]; exact X86.Entails.rfl))

private theorem step_movabs_reg64_imm {cfg : RunCfg} {pc imm : BitVec 64} {bs : List (BitVec 8)}
    {dst : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.movabs dst imm, bs.length)) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeReg64 dst imm)) := by
  refine X86.Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem step_sub_reg32_reg32 {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst src : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .sub .D32 (.reg dst) (.reg src), bs.length)) :
    let res := (((rb.readReg64 dst).truncate 32) - ((rb.readReg64 src).truncate 32)).zeroExtend 64
    let rf := (computeSub .D32 ((rb.readReg64 dst).truncate 32 |>.zeroExtend 64)
      ((rb.readReg64 src).truncate 32 |>.zeroExtend 64) false rb.rflags.df).2
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn ((rb.writeReg64 dst res).setRFlags rf)) := by
  intro res rf
  refine X86.Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  have hmask : ∀ x : BitVec 64, x &&& opSizeMask .D32 = (x.truncate 32).zeroExtend 64 := fun x => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hm : ∀ k : Fin 64, (opSizeMask .D32).getLsbD k.val = decide (k.val < 32) := by decide +kernel
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and, hm ⟨i, hi⟩]
    by_cases h32 : i < 32 <;> simp [h32]
  have hsub : (((s.readReg64 dst).truncate 32).zeroExtend 64 - ((s.readReg64 src).truncate 32).zeroExtend 64) &&&
      opSizeMask .D32 = res := by
    rw [hmask]; dsimp only [res, X86Regs.ofState, X86Regs.readReg64, CpuState.readReg64]; congr 1
    bv_omega
  have hrd32 : ∀ r : Reg64, s.readRegSize .D32 r = ((s.readReg64 r).truncate 32).zeroExtend 64 := fun r => by
    dsimp only [CpuState.readRegSize]; rfl
  dsimp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand, writeRmOperand]
  rw [hrd32 dst, hrd32 src]
  refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have h1 : (computeSub .D32 ((s.readReg64 dst).truncate 32 |>.zeroExtend 64)
      ((s.readReg64 src).truncate 32 |>.zeroExtend 64) false s.rflags.df).1 = res := by
    unfold computeSub
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.sub_zero, hmask]
    have htr : ∀ x : BitVec 64, (((x.truncate 32).zeroExtend 64).truncate 32).zeroExtend 64 =
        (x.truncate 32).zeroExtend 64 := fun x => by bv_omega
    rw [htr, htr]
    have hsub' : ((((s.readReg64 dst).truncate 32).zeroExtend 64 -
        ((s.readReg64 src).truncate 32).zeroExtend 64).truncate 32).zeroExtend 64 = res := by
      rw [← hmask]; exact hsub
    exact hsub'
  change X86Regs.ofState (((s.writeRegSize .D32 dst (computeSub .D32 _ _ false s.rflags.df).1).setRFlags
    rf).setRip _) = ((X86Regs.ofState s).writeReg64 dst res).setRFlags rf
  rw [h1]
  dsimp only [CpuState.writeRegSize, CpuState.writeReg32, X86Regs.ofState, X86Regs.writeReg64,
    X86Regs.setRFlags, CpuState.writeReg64, CpuState.setRFlags, CpuState.setRip]
  congr 1; congr 1
  dsimp only [res]; bv_omega

private theorem step_movzx_reg64_reg8low {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst src : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.movzx .Q64 .B8 dst (.reg8 (Reg8.lowOfReg64 src)), bs.length)) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeReg64 dst (((rb.readReg64 src).truncate 8).zeroExtend 64))) := by
  refine X86.Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  have hr8 : s.readReg8 (Reg8.lowOfReg64 src) = (s.readReg64 src).truncate 8 := by
    cases src <;> rfl
  dsimp only [execInstPure, execInstWithSvc, readRmOperand, readOperand, CpuState.writeRegSize]
  rw [hr8]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem mem_write16_eq_writeBytes (m : X86.Memory) (addr : BitVec 64) (val : BitVec 16) :
    m.write16 addr val = m.writeBytes addr [val.extractLsb' 0 8, val.extractLsb' 8 8] := by
  simp only [AsmCore.Mem.write16, AsmCore.Mem.writeBytes, BitVec.add_zero]

/-- Single-instruction store of `sz.bytes` copies of `c` into a subslice `[off .. off + sz.bytes)`
    of `ptsTo dst .full cur`, producing `ptsTo dst .full (overwriteBytes cur off sz.bytes c)`. -/
private theorem step_memset_store_slice {cfg : RunCfg} {pc dst : BitVec 64} {insnBs : List (BitVec 8)}
    {sz : OpSize} {ea : MemAddr} {src : Operand} {rb : X86Regs}
    {cur : List (BitVec 8)} {off : Nat} {c : BitVec 8}
    (hext : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ insnBs.length) (hle15 : insnBs.length ≤ 15)
    (hdec : X86.decode insnBs = some (.mov sz (.mem ea) src, insnBs.length))
    (hea : ∀ s : X86.State, X86Regs.ofState s = rb →
      evalEffectiveOffset s ea insnBs.length = dst + BitVec.ofNat 64 off)
    (hseg : ea.seg = .none)
    (hsrc : ∀ s : X86.State, X86Regs.ofState s = rb →
      match sz with
      | .B8 => readOperand s .B8 src insnBs.length = .ok (c.zeroExtend 64)
      | .W16 => readOperand s .W16 src insnBs.length = .ok (((broadcastByte64 c).truncate 16).zeroExtend 64)
      | .D32 => readOperand s .D32 src insnBs.length = .ok (((broadcastByte64 c).truncate 32).zeroExtend 64)
      | .Q64 => readOperand s .Q64 src insnBs.length = .ok (broadcastByte64 c))
    (hbound : off + sz.bytes ≤ cur.length)
    (hlim : dst.toNat + cur.length ≤ 2 ^ 64) :
    X86.Reaches cfg pc (X86.codeAt pc insnBs ∗ X86.regsOwn rb ∗ X86.ptsTo dst .full cur)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 insnBs.length⌝ ∗ X86.regsOwn rb ∗
        X86.ptsTo dst .full (overwriteBytes cur off sz.bytes c)) := by
  have hszPos : 1 ≤ sz.bytes := by cases sz <;> decide
  have hszLe : sz.bytes ≤ 8 := by cases sz <;> decide
  let mid := (cur.drop off).take sz.bytes
  have hmidLen : mid.length = sz.bytes := by
    simp only [mid, List.length_take, List.length_drop]; omega
  have hsp1 : X86.ptsTo dst .full cur =
      X86.ptsTo dst .full (cur.take off) ∗
      X86.ptsTo (dst + BitVec.ofNat 64 off) .full (cur.drop off) :=
    X86.ptsTo_split (by omega) (by omega)
  have hdstOff : (dst + BitVec.ofNat 64 off).toNat = dst.toNat + off := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hsp2 : X86.ptsTo (dst + BitVec.ofNat 64 off) .full (cur.drop off) =
      X86.ptsTo (dst + BitVec.ofNat 64 off) .full mid ∗
      X86.ptsTo (dst + BitVec.ofNat 64 off + BitVec.ofNat 64 sz.bytes) .full (cur.drop (off + sz.bytes)) := by
    have h := X86.ptsTo_split (addr := dst + BitVec.ofNat 64 off) (q := .full)
      (bs := cur.drop off) (k := sz.bytes) (by simp only [List.length_drop]; omega)
      (by simp only [List.length_drop]; omega)
    simpa [mid, List.drop_drop] using h
  have hjoin : X86.ptsTo dst .full (overwriteBytes cur off sz.bytes c) =
      X86.ptsTo dst .full (cur.take off) ∗
      (X86.ptsTo (dst + BitVec.ofNat 64 off) .full (List.replicate sz.bytes c) ∗
       X86.ptsTo (dst + BitVec.ofNat 64 off + BitVec.ofNat 64 sz.bytes) .full (cur.drop (off + sz.bytes))) := by
    have h1 := X86.ptsTo_append (addr := dst) (q := .full) (bs1 := cur.take off)
      (bs2 := List.replicate sz.bytes c ++ cur.drop (off + sz.bytes))
      (by simp only [List.length_take_of_le (by omega : off ≤ cur.length), List.length_append,
            List.length_replicate, List.length_drop]; omega)
    have h2 := X86.ptsTo_append (addr := dst + BitVec.ofNat 64 off) (q := .full)
      (bs1 := List.replicate sz.bytes c) (bs2 := cur.drop (off + sz.bytes))
      (by simp only [List.length_replicate, List.length_drop]; omega)
    simp only [List.length_take_of_le (by omega : off ≤ cur.length), List.length_replicate] at h1 h2
    rw [overwriteBytes_eq, List.append_assoc, h1, h2]
  have hstep : X86.Reaches cfg pc
      (X86.codeAt pc insnBs ∗ X86.regsOwn rb ∗ X86.ptsTo (dst + BitVec.ofNat 64 off) .full mid)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 insnBs.length⌝ ∗ X86.regsOwn rb ∗
        X86.ptsTo (dst + BitVec.ofNat 64 off) .full (List.replicate sz.bytes c)) := by
    refine X86.Reaches.mono_post (fun _ => elim_agreeExcept_zero)
      (X86.Reaches.step_mem_write_ptsTo (inst := .mov sz (.mem ea) src)
        (nextPc := pc + BitVec.ofNat 64 insnBs.length) (rb' := rb)
        (addr := dst + BitVec.ofNat 64 off) (bsOld := mid) (bsNew := List.replicate sz.bytes c)
        (ug := 0#16) (uf := RFlagsMask.none)
        hext hpos hle15 hdec (by rw [hmidLen, List.length_replicate])
        fun s hrun hrip hrb hcwW _ _ => ?_)
    have heva := hea s hrb
    have hsr := hsrc s hrb
    have hcw' : s.mem.canWrite (dst + BitVec.ofNat 64 off) sz.bytes = true := by
      simpa [hmidLen] using hcwW
    have hlenLe : (List.replicate sz.bytes c).length ≤ 2 ^ 64 := by
      rw [List.length_replicate]; cases sz <;> decide
    have hres : X86.execInstPure (.mov sz (.mem ea) src) insnBs.length s =
        EvalResult.pure ((s.setMem (s.mem.writeBytes (dst + BitVec.ofNat 64 off)
          (List.replicate sz.bytes c))).setRip (pc + BitVec.ofNat 64 insnBs.length)) := by
      dsimp only [execInstPure, execInstWithSvc, writeRmOperand, evalAddr]
      cases sz with
      | B8 =>
        rw [hsr, hseg, heva, hrip]; dsimp only [writeOpSize]
        rw [hcw']; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have htr : (c.zeroExtend 64).truncate 8 = c := by bv_omega
        rw [htr]; rfl
      | W16 =>
        rw [hsr, hseg, heva, hrip]; dsimp only [writeOpSize]
        rw [hcw']; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have htr : (((broadcastByte64 c).truncate 16).zeroExtend 64).truncate 16 =
            (broadcastByte64 c).truncate 16 := by bv_omega
        rw [htr, mem_write16_eq_writeBytes, leBytes16_broadcast]
      | D32 =>
        rw [hsr, hseg, heva, hrip]; dsimp only [writeOpSize]
        rw [hcw']; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have htr : (((broadcastByte64 c).truncate 32).zeroExtend 64).truncate 32 =
            (broadcastByte64 c).truncate 32 := by bv_omega
        rw [htr, X86.mem_write32_eq_writeBytes, leBytes32_broadcast]
      | Q64 =>
        rw [hsr, hseg, heva, hrip]; dsimp only [writeOpSize]
        rw [hcw']; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [X86.mem_write64_eq_writeBytes, leBytes64_broadcast]
    rw [hres]
    refine ⟨hrun, rfl, by rw [← hrb]; rfl,
      fun a => X86.mem_writeBytes_perm _ _ _ a,
      fun a => X86.mem_writeBytes_anon _ _ _ a,
      X86.mem_writeBytes_in s.mem (dst + BitVec.ofNat 64 off) (List.replicate sz.bytes c) hlenLe,
      fun a hout => X86.mem_writeBytes_cells_out s.mem (dst + BitVec.ofNat 64 off) (List.replicate sz.bytes c) hlenLe hout,
      rfl, rfl, rfl, rfl, rfl⟩
  refine X86.Reaches.conseq (by rw [hsp1, hsp2]; sep_perm) (fun pc' => ?_)
    (X86.Reaches.frame
      (X86.ptsTo dst .full (cur.take off) ∗
        X86.ptsTo (dst + BitVec.ofNat 64 off + BitVec.ofNat 64 sz.bytes) .full (cur.drop (off + sz.bytes)))
      hstep)
  rw [hjoin]; sep_perm

private theorem step_rep_stosq_zero {cfg : RunCfg} {pc : BitVec 64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hrcx : rb.readReg64 .rcx = 0#64) :
    X86.Reaches cfg pc (X86.codeAt pc [0xf3#8, 0x48#8, 0xab#8] ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + 3#64⌝ ∗ X86.regsOwn rb) := by
  refine X86.Reaches.step_pure_det (inst := .stos .Q64 .rep) hext (by decide) (by decide) (by decide) fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  have hrcx' : s.readReg64 .rcx = 0#64 := hrcx
  dsimp only [execInstPure, execInstWithSvc]
  rw [hrcx']
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem step_rep_stosq_step {cfg : RunCfg} {pc : BitVec 64} {rb : X86Regs}
    {oldBs : List (BitVec 8)} (hlen8 : oldBs.length = 8)
    (hext : cfg.prog.externAt? pc = none) (hdf : rb.rflags.df = false)
    (hrcx : rb.readReg64 .rcx ≠ 0#64) :
    let rdi := rb.readReg64 .rdi
    let rax := rb.readReg64 .rax
    let rcx' := rb.readReg64 .rcx - 1#64
    let nextPc := if rcx' == 0#64 then pc + 3#64 else pc
    let rb' := (rb.writeReg64 .rdi (rdi + 8#64)).writeReg64 .rcx rcx'
    X86.Reaches cfg pc (X86.codeAt pc [0xf3#8, 0x48#8, 0xab#8] ∗ X86.regsOwn rb ∗
        X86.ptsTo rdi .full oldBs)
      (fun pc' => ⌜pc' = nextPc⌝ ∗ X86.regsOwn rb' ∗
        X86.ptsTo rdi .full (AsmCore.leBytes64 rax)) := by
  intro rdi rax rcx' nextPc rb'
  refine X86.Reaches.mono_post (fun _ => elim_agreeExcept_zero)
    (X86.Reaches.step_mem_write_ptsTo (inst := .stos .Q64 .rep) (nextPc := nextPc) (rb' := rb')
      (addr := rdi) (bsOld := oldBs) (bsNew := AsmCore.leBytes64 rax)
      (ug := 0#16) (uf := RFlagsMask.none)
      hext (by decide) (by decide) (by decide) (by rw [hlen8]; rfl)
      fun s hrun hrip hrb hcwW _ _ => ?_)
  subst hrb; subst hrip
  have hne0 : (s.readReg64 .rcx == 0#64) = false := beq_false_of_ne hrcx
  have hcw8 : s.mem.canWrite (s.readReg64 .rdi) 8 = true := hcwW
  have hdf' : s.rflags.df = false := hdf
  have hres : X86.execInstPure (.stos .Q64 .rep) 3 s =
      EvalResult.pure ((((s.setMem (s.mem.writeBytes (s.readReg64 .rdi) (AsmCore.leBytes64 rax))).writeReg64
        .rdi (rdi + 8#64)).writeReg64 .rcx rcx').setRip nextPc) := by
    dsimp only [execInstPure, execInstWithSvc, writeOpSize, CpuState.readRegSize]
    rw [hne0, hcw8, hdf', X86.mem_write64_eq_writeBytes]
    simp only [show (RepPrefix.rep != RepPrefix.none) = true from rfl, Bool.true_and,
      Bool.false_eq_true, ↓reduceIte, show stringStepDelta .Q64 false = 8#64 from rfl]
    rfl
  dsimp only [List.length_cons, List.length_nil]; rw [hres]
  refine ⟨hrun, rfl, rfl, fun a => X86.mem_writeBytes_perm _ _ _ a,
    fun a => X86.mem_writeBytes_anon _ _ _ a,
    X86.mem_writeBytes_in s.mem (s.readReg64 .rdi) (AsmCore.leBytes64 rax) (by simp [AsmCore.leBytes64]),
    fun a hout => X86.mem_writeBytes_cells_out s.mem (s.readReg64 .rdi) (AsmCore.leBytes64 rax) (by simp [AsmCore.leBytes64]) hout,
    rfl, rfl, rfl, rfl, rfl⟩

/-- `rep stosq` loop at `base + 0xa7`: fills `q * 8` bytes at `rdi` with `c`. -/
private theorem memset_stosq_loop {cfg : RunCfg} {base : BitVec 64} {slice : List (BitVec 8)}
    {c : BitVec 8}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hca7 : X86.codeAt base slice ⊢ X86.codeAt (base + 0xa7#64) [0xf3#8, 0x48#8, 0xab#8]) :
    ∀ (q : Nat) (rb : X86Regs) (dstOld : List (BitVec 8)),
      rb.readReg64 .rcx = BitVec.ofNat 64 q →
      rb.readReg64 .rax = broadcastByte64 c →
      q * 8 < 2 ^ 64 →
      dstOld.length = q * 8 →
      rb.rflags.df = false →
      (rb.readReg64 .rdi).toNat + q * 8 ≤ 2 ^ 64 →
      X86.Reaches cfg (base + 0xa7#64)
        (X86.codeAt base slice ∗ X86.regsOwn rb ∗ X86.ptsTo (rb.readReg64 .rdi) .full dstOld)
        (fun pc' => ⌜pc' = base + 0xaa#64⌝ ∗
          X86.regsOwn ((rb.writeReg64 .rdi (rb.readReg64 .rdi + BitVec.ofNat 64 (q * 8))).writeReg64 .rcx 0#64) ∗
          X86.ptsTo (rb.readReg64 .rdi) .full (List.replicate (q * 8) c)) := by
  intro q
  induction q with
  | zero =>
    intro rb dstOld hrcx _ _ hdst _ _
    have hd : dstOld = [] := List.eq_nil_of_length_eq_zero hdst
    subst hd
    have hstep := step_rep_stosq_zero (cfg := cfg) (pc := base + 0xa7#64) (rb := rb) (hext _) hrcx
    have hrb : ((rb.writeReg64 .rdi (rb.readReg64 .rdi + 0#64)).writeReg64 .rcx 0#64) = rb := by
      cases rb with | mk regs rf xmm =>
      cases regs
      simp only [X86Regs.writeReg64, X86Regs.readReg64, RegFile.set, RegFile.get, BitVec.add_zero] at hrcx ⊢
      congr 1; congr 1; exact hrcx.symm
    rw [show 0 * 8 = 0 from rfl, show BitVec.ofNat 64 0 = 0#64 from rfl, hrb]
    have hstep' : X86.Reaches cfg (base + 0xa7#64) (X86.codeAt (base + 0xa7#64) [0xf3#8, 0x48#8, 0xab#8] ∗ X86.regsOwn rb)
        (fun pc' => ⌜pc' = base + 0xaa#64⌝ ∗ X86.regsOwn rb) := by
      simpa [bv64_add_ofNat] using hstep
    refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_)
      (X86.Reaches.frame (X86.ptsTo (rb.readReg64 .rdi) .full []) (step_with_code hca7 hstep'))
    refine X86.Entails.trans (by
        sep_perm :
        _ ⊢ (⌜pc' = base + 0xaa#64⌝ ∗
          ((X86.regsOwn rb ∗ X86.ptsTo (rb.readReg64 .rdi) .full []) ∗ X86.codeAt base slice))) ?_
    exact X86.sepConj_mono_right _ (X86.sepConj_elim_left _ _)
  | succ q' ih =>
    intro rb dstOld hrcx hrax hqLt hdst hdf hdiLim
    have hne : rb.readReg64 .rcx ≠ 0#64 := by
      rw [hrcx]; intro h
      have h1 := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at h1
      rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
    let dHead := dstOld.take 8
    let dTail := dstOld.drop 8
    have hdH : dHead.length = 8 := List.length_take_of_le (by omega)
    have hspD : X86.ptsTo (rb.readReg64 .rdi) .full dstOld =
        X86.ptsTo (rb.readReg64 .rdi) .full dHead ∗ X86.ptsTo (rb.readReg64 .rdi + 8#64) .full dTail :=
      X86.ptsTo_split (by omega) (by omega)
    have hjoinD : X86.ptsTo (rb.readReg64 .rdi) .full (List.replicate ((q' + 1) * 8) c) =
        X86.ptsTo (rb.readReg64 .rdi) .full (List.replicate 8 c) ∗
        X86.ptsTo (rb.readReg64 .rdi + 8#64) .full (List.replicate (q' * 8) c) := by
      have h := X86.ptsTo_append (addr := rb.readReg64 .rdi) (q := .full)
        (bs1 := List.replicate 8 c) (bs2 := List.replicate (q' * 8) c) (by simp; omega)
      have hrep : List.replicate 8 c ++ List.replicate (q' * 8) c = List.replicate ((q' + 1) * 8) c := by
        refine List.ext_getElem (by simp; omega) fun i hi _ => ?_
        simp only [List.getElem_append, List.getElem_replicate, List.length_replicate]
        split <;> rfl
      simp only [List.length_replicate, hrep] at h; exact h
    refine X86.Reaches.mono_pre (by rw [hspD]; exact X86.Entails.rfl) ?_
    have hstep := step_rep_stosq_step (cfg := cfg) (pc := base + 0xa7#64) (rb := rb)
      (oldBs := dHead) hdH (hext _) hdf hne
    have hrcxSub : rb.readReg64 .rcx - 1#64 = BitVec.ofNat 64 q' := by rw [hrcx]; bv_omega
    dsimp only at hstep; rw [hrax, leBytes64_broadcast, hrcxSub] at hstep
    cases q' with
    | zero =>
      have hd0 : dTail = [] := List.eq_nil_of_length_eq_zero (by simp [dTail, hdst])
      rw [show (BitVec.ofNat 64 0 == 0#64) = true from rfl] at hstep
      simp only [↓reduceIte, bv64_add_ofNat, show BitVec.ofNat 64 (167 + 3) = 0xaa#64 from rfl,
        show (8#64 : BitVec 64) = BitVec.ofNat 64 (1 * 8) from rfl] at hstep
      refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_)
        (X86.Reaches.frame (X86.ptsTo (rb.readReg64 .rdi + 8#64) .full dTail)
          (step_with_code hca7 hstep))
      rw [hd0, hjoinD]
      refine X86.Entails.trans (by
          sep_perm :
          _ ⊢ (⌜pc' = base + 0xaa#64⌝ ∗
            ((X86.regsOwn ((rb.writeReg64 .rdi (rb.readReg64 .rdi + BitVec.ofNat 64 (1 * 8))).writeReg64 .rcx 0#64) ∗
              (X86.ptsTo (rb.readReg64 .rdi) .full (List.replicate 8 c) ∗
               X86.ptsTo (rb.readReg64 .rdi + 8#64) .full [])) ∗ X86.codeAt base slice))) ?_
      exact X86.sepConj_mono_right _ (X86.sepConj_elim_left _ _)
    | succ q'' =>
      have hne' : (BitVec.ofNat 64 (q'' + 1) == 0#64) = false := by
        refine beq_false_of_ne fun h => ?_
        have h1 := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at h1
        rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
      rw [hne'] at hstep; simp only [Bool.false_eq_true, ↓reduceIte] at hstep
      let rb1 := (rb.writeReg64 .rdi (rb.readReg64 .rdi + 8#64)).writeReg64 .rcx (BitVec.ofNat 64 (q'' + 1))
      refine step_bind hca7 hstep (by sep_perm) ?_
      have hdi8_nat : (rb.readReg64 .rdi + 8#64).toNat = (rb.readReg64 .rdi).toNat + 8 := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have hrec := ih rb1 dTail rfl hrax (by omega) (by simp [dTail, hdst]; omega) hdf
        (by change (rb.readReg64 .rdi + 8#64).toNat + _ ≤ _; rw [hdi8_nat]; omega)
      have hrbFinal :
          ((rb1.writeReg64 .rdi (rb1.readReg64 .rdi + BitVec.ofNat 64 ((q'' + 1) * 8))).writeReg64 .rcx 0#64) =
          ((rb.writeReg64 .rdi (rb.readReg64 .rdi + BitVec.ofNat 64 ((q'' + 2) * 8))).writeReg64 .rcx 0#64) := by
        have h1 : rb.readReg64 .rdi + 8#64 + BitVec.ofNat 64 ((q'' + 1) * 8) =
            rb.readReg64 .rdi + BitVec.ofNat 64 ((q'' + 2) * 8) := by
          rw [bv64_add_ofNat]; congr 1; bv_omega
        cases rb with | mk regs rf xmm =>
        cases regs
        simp only [rb1, X86Regs.writeReg64, X86Regs.readReg64, RegFile.set, RegFile.get] at h1 ⊢
        congr 1; congr 1
      dsimp only [rb1] at hrec ⊢
      refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_)
        (X86.Reaches.frame (X86.ptsTo (rb.readReg64 .rdi) .full (List.replicate 8 c)) hrec)
      rw [hrbFinal, hjoinD]; sep_perm

private theorem evalCond_jbe_subFlags32 (a b : BitVec 64) (df : Bool)
    (ha : a.toNat < 2 ^ 32) (hb : b.toNat < 2 ^ 32) :
    evalCond .be (computeSub .D32 ((a.truncate 32).zeroExtend 64) (b &&& opSizeMask .D32) false df).2 =
      decide (a.toNat ≤ b.toNat) := by
  have hm : ∀ x : BitVec 64, x.toNat < 2 ^ 32 → x &&& opSizeMask .D32 = x := fun x hx => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hmask : ∀ k : Fin 64, (opSizeMask .D32).getLsbD k.val = decide (k.val < 32) := by decide +kernel
    simp only [BitVec.getLsbD_and, hmask ⟨i, hi⟩]
    by_cases h32 : i < 32
    · simp [h32]
    · simp only [h32, decide_false, Bool.and_false]
      rw [BitVec.getLsbD]
      have hp : 2 ^ 32 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx hp)).symm
  have htr : (a.truncate 32).zeroExtend 64 = a := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; omega
  rw [htr, hm b hb]
  unfold evalCond computeSub
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, BitVec.sub_zero, hm a ha, hm b hb]
  by_cases hlt : a.toNat < b.toNat
  · simp [hlt, Nat.le_of_lt hlt]
  · by_cases heq : a.toNat = b.toNat
    · have hsub : (a - b) &&& opSizeMask .D32 = 0#64 := by
        have h0 : a - b = 0#64 := by apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub]; simp; omega
        rw [h0]; decide
      simp [heq, hsub]
    · have hne : (a - b) &&& opSizeMask .D32 ≠ 0#64 := by
        have hlt32 : (a - b).toNat < 2 ^ 32 := by rw [BitVec.toNat_sub]; omega
        rw [hm (a - b) hlt32]; intro h0
        have := congrArg BitVec.toNat h0; rw [BitVec.toNat_sub] at this; simp at this; omega
      simp [hlt, show ¬ a.toNat ≤ b.toNat by omega, hne]

private theorem bv64_mask32_and15 (x : BitVec 64) :
    (((x.truncate 32).zeroExtend 64 &&& (0xf#64 &&& opSizeMask .D32)) &&& opSizeMask .D32) =
      BitVec.ofNat 64 (x.toNat % 16) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hmask : ∀ k : Fin 64, ((0xf#64 &&& opSizeMask .D32) &&& opSizeMask .D32).getLsbD k.val = decide (k.val < 4) := by
    decide +kernel
  have h1 : (((x.truncate 32).zeroExtend 64 &&& (0xf#64 &&& opSizeMask .D32)) &&& opSizeMask .D32).getLsbD i =
      (x.getLsbD i && decide (i < 4)) := by
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
    have hm := hmask ⟨i, hi⟩
    simp only [BitVec.getLsbD_and] at hm
    by_cases h4 : i < 4
    · have h32 : i < 32 := by omega
      simp [h4, h32, Bool.and_assoc, hm]
    · simp [h4, Bool.and_assoc, hm]
  rw [h1, BitVec.getLsbD_ofNat]
  by_cases h4 : i < 4
  · simp only [h4, decide_true, Bool.and_true]
    rw [BitVec.getLsbD, show (16 : Nat) = 2 ^ 4 from rfl, Nat.testBit_mod_two_pow]
    simp [h4, hi]
  · simp only [h4, decide_false, Bool.and_false]
    rw [show (16 : Nat) = 2 ^ 4 from rfl, Nat.testBit_mod_two_pow]
    simp [h4]

private theorem reaches_pure_mid {cfg : RunCfg} {pc : BitVec 64} {φ : Prop}
    {A B : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (h : φ → X86.Reaches cfg pc (A ∗ B) post) :
    X86.Reaches cfg pc (A ∗ ⌜φ⌝ ∗ B) post := by
  refine X86.Reaches.mono_pre ?_ (X86.Reaches.pure_left h)
  rw [← X86.sepConj_assoc, X86.sepConj_comm A ⌜φ⌝, X86.sepConj_assoc]
  exact X86.Entails.rfl

/-! ## 3. Main `memset` proof (`memsetAtom`) -/

private theorem memset_hno {pl : LinkPlacement} {slice : List (BitVec 8)}
    (hreal : codeAtomRealizesSlice memsetAtom pl slice = true)
    (off len : Nat) (sub : List (BitVec 8))
    (hle : off + len ≤ 196) (hdisj : sliceHasNoReloc memsetAtom.relocs off len = true)
    (hsub : (memsetAtom.bytes.drop off).take len = sub) :
    X86.codeAt (pl.atomAddr memsetAtomId) slice ⊢
      X86.codeAt (pl.atomAddr memsetAtomId + BitVec.ofNat 64 off) sub := by
  have h := codeAt_atom_subslice hreal (off := off) (len := len) hle
  have heq := codeAtomRealizesSlice_slice_eq_of_bool hreal (off := off) (len := len) hdisj
  rw [heq, hsub] at h; exact h

/-- Shared epilogue at `0x8c`: `mov %rdi, %rax; ret`. -/
private theorem memset_ret_8c {cfg : RunCfg} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {dst retAddr : BitVec 64} {c : BitVec 8} {n cap : Nat} {rb rbE : X86Regs}
    (hprog : cfg.prog = X86.Program.pureMem)
    (hreal : codeAtomRealizesSlice memsetAtom pl slice = true)
    (hdf : rb.rflags.df = false)
    (hrdiE : rbE.readReg64 .rdi = dst) (hrspE : rbE.readReg64 .rsp = rb.readReg64 .rsp)
    (hdfE : rbE.rflags.df = false)
    (hcalE : ∀ r ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List Reg64), rbE.readReg64 r = rb.readReg64 r) :
    let base := pl.atomAddr memsetAtomId
    let rsp := rb.readReg64 .rsp
    X86.Reaches cfg (base + 0x8c#64)
      (X86.codeAt base slice ∗ X86.regsOwn rbE ∗ X86.retSlot rsp retAddr ∗
        X86.stackBytes rsp cap ∗ X86.ptsTo dst .full (List.replicate n c))
      (fun pc' => ⌜pc' = retAddr⌝ ∗
        ∃ₛ rbOut : X86Regs,
          ⌜SysvPreserved sysv6Cc rb rbOut⌝ ∗
          X86.regsOwn rbOut ∗ X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗
          ⌜readCallConvRets sysv6Cc rbOut = [.int .w64 dst]⌝ ∗
          X86.ptsTo dst .full (List.replicate n c)) := by
  intro base rsp
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  have hc8c := memset_hno hreal 0x8c 3 [0x48#8, 0x89#8, 0xf8#8] (by decide) (by decide) (by decide)
  have hc8f := memset_hno hreal 0x8f 1 [0xc3#8] (by decide) (by decide) (by decide)
  let rbF := rbE.writeReg64 .rax dst
  refine step_bind hc8c (step_mov64_eq (rb := rbE) (rb' := rbF) (dst := .rax) (src := .rdi)
    (hext _) (by decide) (by decide) (by decide) (bv64_add_ofNat _ _ _) hrdiE rfl) (by sep_perm) ?_
  let rbOut := rbF.writeReg64 .rsp (rsp + 8#64)
  have hs8f : X86.Reaches cfg (base + 0x8f#64)
      (X86.codeAt (base + 0x8f#64) [0xc3#8] ∗ X86.regsOwn rbF ∗ X86.retSlot rsp retAddr)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ X86.regsOwn rbOut ∗ X86.retSlot rsp retAddr) := by
    have h := step_ret (cfg := cfg) (pc := base + 0x8f#64) (retAddr := retAddr) (rb := rbF)
      (q := .full) (hext _)
    have hrspF : rbF.readReg64 .rsp = rsp := hrspE
    dsimp only [X86.retSlot]; rw [hrspF] at h; exact h
  refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_)
    (X86.Reaches.frame (X86.stackBytes rsp cap ∗ X86.ptsTo dst .full (List.replicate n c))
      (step_with_code hc8f hs8f))
  have hpres : SysvPreserved sysv6Cc rb rbOut :=
    sysvPreserved_of_same_calleeSaved rfl (hdfE.trans hdf.symm)
      (hcalE .rbx (by simp)) (hcalE .rbp (by simp)) (hcalE .r12 (by simp))
      (hcalE .r13 (by simp)) (hcalE .r14 (by simp)) (hcalE .r15 (by simp))
  have hrets : readCallConvRets sysv6Cc rbOut = [.int .w64 dst] := rfl
  refine X86.Entails.trans (by
      sep_perm :
      _ ⊢ (⌜pc' = retAddr⌝ ∗
        ((X86.regsOwn rbOut ∗ X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗
          X86.ptsTo dst .full (List.replicate n c)) ∗ X86.codeAt base slice))) ?_
  refine X86.sepConj_mono_right _ ?_
  refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rbOut)
  refine X86.pure_sepConj_intro_left hpres ?_
  refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_))
  exact X86.pure_sepConj_intro_left hrets X86.Entails.rfl

private theorem opSizeMask_D32_and_small (k : Nat) (hk : k < 2 ^ 32) :
    (BitVec.ofNat 64 k &&& opSizeMask .D32) = BitVec.ofNat 64 k := by
  change BitVec.ofNat 64 k &&& 0xFFFFFFFF#64 = BitVec.ofNat 64 k
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  have hlt : k < 2 ^ 64 := by omega
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  rw [show (4294967295 % 2 ^ 64 : Nat) = 2 ^ 32 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hk]

/-- Shared large-`memset` tail (`0xa3..0xad`): `shr $3, %rcx; rep stosq; mov %r8, %rax; ret`. -/
private theorem memset_large_from_a3 {cfg : RunCfg} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {dst retAddr : BitVec 64} {c : BitVec 8} {n cap d : Nat} {rb rbM : X86Regs} {curBs : List (BitVec 8)}
    (hprog : cfg.prog = X86.Program.pureMem)
    (hreal : codeAtomRealizesSlice memsetAtom pl slice = true)
    (hdf : rb.rflags.df = false)
    (hlenEq : (rb.readReg64 .rdx).toNat = n)
    (hdstLim : dst.toNat + n ≤ 2 ^ 64)
    (hgt : 126 < n)
    (hdLe : d ≤ 15) (hcurLen : curBs.length = n) (hfill : Filled curBs d (n - 8) c)
    (hrdiM : rbM.readReg64 .rdi = dst + BitVec.ofNat 64 d)
    (hrcxM : rbM.readReg64 .rcx = BitVec.ofNat 64 (n - d))
    (hraxM : rbM.readReg64 .rax = broadcastByte64 c)
    (hr8M : rbM.readReg64 .r8 = dst)
    (hrspM : rbM.readReg64 .rsp = rb.readReg64 .rsp)
    (hdfM : rbM.rflags.df = false)
    (hcalM : ∀ r ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List Reg64), rbM.readReg64 r = rb.readReg64 r) :
    let base := pl.atomAddr memsetAtomId
    let rsp := rb.readReg64 .rsp
    X86.Reaches cfg (base + 0xa3#64)
      (X86.codeAt base slice ∗ X86.regsOwn rbM ∗ X86.retSlot rsp retAddr ∗
        X86.stackBytes rsp cap ∗ X86.ptsTo dst .full curBs)
      (fun pc' => ⌜pc' = retAddr⌝ ∗
        ∃ₛ rbOut : X86Regs,
          ⌜SysvPreserved sysv6Cc rb rbOut⌝ ∗
          X86.regsOwn rbOut ∗ X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗
          ⌜readCallConvRets sysv6Cc rbOut = [.int .w64 dst]⌝ ∗
          X86.ptsTo dst .full (List.replicate n c)) := by
  intro base rsp
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  have hno := memset_hno hreal
  have hca3 := hno 0xa3 4 [0x48#8, 0xc1#8, 0xe9#8, 0x03#8] (by decide) (by decide) (by decide)
  have hca7 := hno 0xa7 3 [0xf3#8, 0x48#8, 0xab#8] (by decide) (by decide) (by decide)
  have hcaa := hno 0xaa 3 [0x4c#8, 0x89#8, 0xc0#8] (by decide) (by decide) (by decide)
  have hcad := hno 0xad 1 [0xc3#8] (by decide) (by decide) (by decide)
  let q := (n - d) / 8
  have hq8 : d + q * 8 ≤ n := by omega
  have hcov : n - 8 ≤ d + q * 8 := by omega
  have hsa3 := step_shr_reg64_imm (cfg := cfg) (pc := base + 0xa3#64) (cnt := 3#8)
    (bs := [0x48#8, 0xc1#8, 0xe9#8, 0x03#8]) (r := .rcx) (rb := rbM)
    (hext _) (by decide) (by decide) (by decide) (by decide) (by decide)
  refine step_bind_exists_pure hca3 (by simpa [bv64_add_ofNat] using hsa3) (by sep_perm)
    fun rbA hA => ?_
  rcases hA with ⟨hregA, hdfA_eq⟩
  have hdfA : rbA.rflags.df = false := hdfA_eq.trans hdfM
  have hrcxA : rbA.readReg64 .rcx = BitVec.ofNat 64 q := by
    rw [hregA]
    change (rbM.readReg64 .rcx >>> 3) = BitVec.ofNat 64 q
    rw [hrcxM]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
    have hnLt : n < 2 ^ 64 := by rw [← hlenEq]; exact (rb.readReg64 .rdx).isLt
    rw [Nat.mod_eq_of_lt (by omega), show (2 ^ 3 : Nat) = 8 from rfl]
    exact (Nat.mod_eq_of_lt (by omega)).symm
  have hrdiA : rbA.readReg64 .rdi = dst + BitVec.ofNat 64 d := (hregA .rdi).trans hrdiM
  have hraxA : rbA.readReg64 .rax = broadcastByte64 c := (hregA .rax).trans hraxM
  let mid := (curBs.drop d).take (q * 8)
  have hsp1 : X86.ptsTo dst .full curBs =
      X86.ptsTo dst .full (curBs.take d) ∗ X86.ptsTo (dst + BitVec.ofNat 64 d) .full (curBs.drop d) :=
    X86.ptsTo_split (by omega) (by omega)
  have hdNat : (dst + BitVec.ofNat 64 d).toNat = dst.toNat + d := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hsp2 : X86.ptsTo (dst + BitVec.ofNat 64 d) .full (curBs.drop d) =
      X86.ptsTo (dst + BitVec.ofNat 64 d) .full mid ∗
      X86.ptsTo (dst + BitVec.ofNat 64 d + BitVec.ofNat 64 (q * 8)) .full (curBs.drop (d + q * 8)) := by
    have h := X86.ptsTo_split (addr := dst + BitVec.ofNat 64 d) (q := .full)
      (bs := curBs.drop d) (k := q * 8) (by simp; omega) (by simp; omega)
    simpa [mid, List.drop_drop] using h
  refine X86.Reaches.mono_pre (by rw [hsp1, hsp2]; exact X86.Entails.rfl) ?_
  have hloop := memset_stosq_loop (c := c) hext hca7 q rbA mid hrcxA hraxA
    (by have := (rb.readReg64 .rdx).isLt; omega)
    (by simp [mid, hcurLen]; omega) hdfA (by rw [hrdiA, hdNat]; omega)
  rw [hrdiA] at hloop
  let rbB := (rbA.writeReg64 .rdi (dst + BitVec.ofNat 64 d + BitVec.ofNat 64 (q * 8))).writeReg64 .rcx 0#64
  refine X86.Reaches.trans
    (X86.Reaches.mono_pre (by sep_perm)
      (X86.Reaches.frame
        (X86.codeAt base slice ∗ X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗
          X86.ptsTo dst .full (curBs.take d) ∗
          X86.ptsTo (dst + BitVec.ofNat 64 d + BitVec.ofNat 64 (q * 8)) .full (curBs.drop (d + q * 8)))
        hloop))
    (fun pc' => X86.Reaches.mono_pre
      (by sep_perm :
        _ ⊢ (⌜pc' = base + 0xaa#64⌝ ∗
          (X86.codeAt base slice ∗ X86.regsOwn rbB ∗ X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗
            X86.ptsTo dst .full (curBs.take d) ∗
            X86.ptsTo (dst + BitVec.ofNat 64 d) .full (List.replicate (q * 8) c) ∗
            X86.ptsTo (dst + BitVec.ofNat 64 d + BitVec.ofNat 64 (q * 8)) .full (curBs.drop (d + q * 8)))))
      (X86.Reaches.pure_left fun hpc' => ?_))
  subst hpc'
  let rbC := rbB.writeReg64 .rax dst
  refine step_bind hcaa (step_mov64_eq (rb := rbB) (rb' := rbC) (dst := .rax) (src := .r8)
    (hext _) (by decide) (by decide) (by decide) (bv64_add_ofNat _ _ _)
    ((hregA .r8).trans hr8M) rfl) (by sep_perm) ?_
  let rbOut := rbC.writeReg64 .rsp (rsp + 8#64)
  have hsad : X86.Reaches cfg (base + 0xad#64)
      (X86.codeAt (base + 0xad#64) [0xc3#8] ∗ X86.regsOwn rbC ∗ X86.retSlot rsp retAddr)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ X86.regsOwn rbOut ∗ X86.retSlot rsp retAddr) := by
    have h := step_ret (cfg := cfg) (pc := base + 0xad#64) (retAddr := retAddr) (rb := rbC)
      (q := .full) (hext _)
    have hrspC : rbC.readReg64 .rsp = rsp := (hregA .rsp).trans hrspM
    dsimp only [X86.retSlot]; rw [hrspC] at h; exact h
  have hfinalEq : overwriteBytes curBs d (q * 8) c = List.replicate n c := by
    have hfAll := filled_overwrite_lo hfill (off := d) (len := q * 8) (Nat.le_refl d) (by omega)
    have hlenF : (overwriteBytes curBs d (q * 8) c).length = n := by
      rw [overwriteBytes_length (by omega), hcurLen]
    have heq := eq_replicate_of_filled hfAll (by simp only [Nat.max_def]; split <;> omega)
    rw [hlenF] at heq; exact heq
  have hjoinAll : X86.ptsTo dst .full (List.replicate n c) =
      X86.ptsTo dst .full (curBs.take d) ∗
      (X86.ptsTo (dst + BitVec.ofNat 64 d) .full (List.replicate (q * 8) c) ∗
       X86.ptsTo (dst + BitVec.ofNat 64 d + BitVec.ofNat 64 (q * 8)) .full (curBs.drop (d + q * 8))) := by
    rw [← hfinalEq, overwriteBytes_eq]
    have h1 := X86.ptsTo_append (addr := dst) (q := .full) (bs1 := curBs.take d)
      (bs2 := List.replicate (q * 8) c ++ curBs.drop (d + q * 8))
      (by simp [List.length_take_of_le (by omega : d ≤ curBs.length)]; omega)
    have h2 := X86.ptsTo_append (addr := dst + BitVec.ofNat 64 d) (q := .full)
      (bs1 := List.replicate (q * 8) c) (bs2 := curBs.drop (d + q * 8))
      (by simp [hcurLen]; omega)
    simp only [List.length_take_of_le (by omega : d ≤ curBs.length), List.length_replicate] at h1 h2
    rw [List.append_assoc, h1, h2]
  refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_)
    (X86.Reaches.frame
      (X86.stackBytes rsp cap ∗ X86.ptsTo dst .full (curBs.take d) ∗
        X86.ptsTo (dst + BitVec.ofNat 64 d) .full (List.replicate (q * 8) c) ∗
        X86.ptsTo (dst + BitVec.ofNat 64 d + BitVec.ofNat 64 (q * 8)) .full (curBs.drop (d + q * 8)))
      (step_with_code hcad hsad))
  have hpres : SysvPreserved sysv6Cc rb rbOut :=
    sysvPreserved_of_same_calleeSaved rfl (hdfA.trans hdf.symm)
      ((hregA .rbx).trans (hcalM .rbx (by simp)))
      ((hregA .rbp).trans (hcalM .rbp (by simp)))
      ((hregA .r12).trans (hcalM .r12 (by simp)))
      ((hregA .r13).trans (hcalM .r13 (by simp)))
      ((hregA .r14).trans (hcalM .r14 (by simp)))
      ((hregA .r15).trans (hcalM .r15 (by simp)))
  have hrets : readCallConvRets sysv6Cc rbOut = [.int .w64 dst] := rfl
  refine X86.Entails.trans (by
      rw [hjoinAll]
      sep_perm :
      _ ⊢ (⌜pc' = retAddr⌝ ∗
        ((X86.regsOwn rbOut ∗ X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗
          X86.ptsTo dst .full (List.replicate n c)) ∗ X86.codeAt base slice))) ?_
  refine X86.sepConj_mono_right _ ?_
  refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rbOut)
  refine X86.pure_sepConj_intro_left hpres ?_
  refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_))
  exact X86.pure_sepConj_intro_left hrets X86.Entails.rfl

/-- Misaligned large-`memset` prefix (`0xae..0xc2`), jumping back to `0xa3`. -/
private theorem memset_large_misaligned {cfg : RunCfg} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {dst retAddr : BitVec 64} {c : BitVec 8} {n cap : Nat} {rb rb7 : X86Regs} {bs99 : List (BitVec 8)}
    (hprog : cfg.prog = X86.Program.pureMem)
    (hreal : codeAtomRealizesSlice memsetAtom pl slice = true)
    (hdf : rb.rflags.df = false)
    (hlenEq : (rb.readReg64 .rdx).toNat = n)
    (hdstLim : dst.toNat + n ≤ 2 ^ 64)
    (hgt : 126 < n)
    (hmod0 : dst.toNat % 16 ≠ 0)
    (hbs99Len : bs99.length = n) (hf99 : Filled bs99 0 (n - 8) c)
    (hrdi7 : rb7.readReg64 .rdi = dst)
    (hrcx7 : rb7.readReg64 .rcx = BitVec.ofNat 64 n)
    (hrax7 : rb7.readReg64 .rax = broadcastByte64 c)
    (hr8_7 : rb7.readReg64 .r8 = dst)
    (hrsp7 : rb7.readReg64 .rsp = rb.readReg64 .rsp)
    (hdf7 : rb7.rflags.df = false)
    (hcal7 : ∀ r ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List Reg64), rb7.readReg64 r = rb.readReg64 r) :
    let base := pl.atomAddr memsetAtomId
    let rsp := rb.readReg64 .rsp
    X86.Reaches cfg (base + 0xae#64)
      (X86.codeAt base slice ∗ X86.regsOwn rb7 ∗ X86.retSlot rsp retAddr ∗
        X86.stackBytes rsp cap ∗ X86.ptsTo dst .full bs99)
      (fun pc' => ⌜pc' = retAddr⌝ ∗
        ∃ₛ rbOut : X86Regs,
          ⌜SysvPreserved sysv6Cc rb rbOut⌝ ∗
          X86.regsOwn rbOut ∗ X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗
          ⌜readCallConvRets sysv6Cc rbOut = [.int .w64 dst]⌝ ∗
          X86.ptsTo dst .full (List.replicate n c)) := by
  intro base rsp
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  have hno := memset_hno hreal
  have hcae := hno 0xae 2 [0x31#8, 0xd2#8] (by decide) (by decide) (by decide)
  have hcb0 := hno 0xb0 2 [0x29#8, 0xfa#8] (by decide) (by decide) (by decide)
  have hcb2 := hno 0xb2 3 [0x83#8, 0xe2#8, 0x0f#8] (by decide) (by decide) (by decide)
  have hcb5 := hno 0xb5 3 [0x48#8, 0x89#8, 0x07#8] (by decide) (by decide) (by decide)
  have hcb8 := hno 0xb8 4 [0x48#8, 0x89#8, 0x47#8, 0x08#8] (by decide) (by decide) (by decide)
  have hcbc := hno 0xbc 3 [0x48#8, 0x29#8, 0xd1#8] (by decide) (by decide) (by decide)
  have hcbf := hno 0xbf 3 [0x48#8, 0x01#8, 0xd7#8] (by decide) (by decide) (by decide)
  have hcc2 := hno 0xc2 2 [0xeb#8, 0xdf#8] (by decide) (by decide) (by decide)
  have hsae := step_xor_reg32_self (cfg := cfg) (pc := base + 0xae#64) (bs := [0x31#8, 0xd2#8])
    (r := .rdx) (rb := rb7) (hext _) (by decide) (by decide) (by decide)
  refine step_bind_exists_pure hcae (by simpa [bv64_add_ofNat] using hsae) (by sep_perm)
    fun rb8 hag8 => ?_
  have hreg8 : ∀ r, rb8.readReg64 r = (rb7.writeReg64 .rdx 0#64).readReg64 r :=
    fun r => agreeExcept_af_regs hag8 r
  have hdf8 : rb8.rflags.df = false := by
    have h := agreeExcept_af_df hag8
    change rb8.rflags.df = (computeLogicFlags .D32 _ rb7.rflags.df).1.df at h
    unfold computeLogicFlags at h; exact h.trans hdf7
  let resB0 := (((rb8.readReg64 .rdx).truncate 32) - ((rb8.readReg64 .rdi).truncate 32)).zeroExtend 64
  let rf9 := (computeSub .D32 ((rb8.readReg64 .rdx).truncate 32 |>.zeroExtend 64)
    ((rb8.readReg64 .rdi).truncate 32 |>.zeroExtend 64) false rb8.rflags.df).2
  let rb9 := (rb8.writeReg64 .rdx resB0).setRFlags rf9
  have hsb0 := step_sub_reg32_reg32 (cfg := cfg) (pc := base + 0xb0#64) (bs := [0x29#8, 0xfa#8])
    (dst := .rdx) (src := .rdi) (rb := rb8) (hext _) (by decide) (by decide) (by decide)
  refine step_bind hcb0 (by simpa [rb9, resB0, rf9, bv64_add_ofNat] using hsb0) (by sep_perm) ?_
  have hdf9 : rb9.rflags.df = false := by dsimp only [rb9, rf9, computeSub]; exact hdf8
  have hsb2 := step_and_reg32_imm (cfg := cfg) (pc := base + 0xb2#64) (imm := 0xf#64)
    (bs := [0x83#8, 0xe2#8, 0x0f#8]) (r := .rdx) (rb := rb9) (hext _) (by decide) (by decide) (by decide)
  refine step_bind_exists_pure hcb2 (by simpa [bv64_add_ofNat] using hsb2) (by sep_perm)
    fun rb10 hag10 => ?_
  have hdf10 : rb10.rflags.df = false := by
    have h := agreeExcept_af_df hag10
    change rb10.rflags.df = (computeLogicFlags .D32 _ rb9.rflags.df).1.df at h
    unfold computeLogicFlags at h; exact h.trans hdf9
  let d := 16 - dst.toNat % 16
  have hrdx10 : rb10.readReg64 .rdx = BitVec.ofNat 64 d := by
    rw [agreeExcept_af_regs hag10]
    change ((((rb9.readReg64 .rdx).truncate 32).zeroExtend 64 &&& (0xf#64 &&& opSizeMask .D32)) &&&
      opSizeMask .D32) = BitVec.ofNat 64 d
    rw [bv64_mask32_and15]
    congr 1
    change resB0.toNat % 16 = d
    dsimp only [resB0]
    have hr8d : rb8.readReg64 .rdx = 0#64 := hreg8 .rdx
    have hr8i : rb8.readReg64 .rdi = dst := (hreg8 .rdi).trans hrdi7
    rw [hr8d, hr8i]
    simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have hrdi10 : rb10.readReg64 .rdi = dst := by
    rw [agreeExcept_af_regs hag10]; exact (hreg8 .rdi).trans hrdi7
  have hrax10 : rb10.readReg64 .rax = broadcastByte64 c := by
    rw [agreeExcept_af_regs hag10]; exact (hreg8 .rax).trans hrax7
  let bsB5 := overwriteBytes bs99 0 8 c
  have hsb5 := step_memset_store_slice (cfg := cfg) (pc := base + 0xb5#64) (dst := dst)
    (insnBs := [0x48#8, 0x89#8, 0x07#8]) (sz := .Q64)
    (ea := { base := some .rdi, index := none, disp := 0#64 })
    (src := .reg .rax) (rb := rb10) (cur := bs99) (off := 0) (c := c)
    (hext _) (by decide) (by decide) (by decide)
    (fun s hrb => by
      dsimp only [evalEffectiveOffset]
      have hdi' : s.readReg64 .rdi = dst := (congrArg (·.readReg64 .rdi) hrb).trans hrdi10
      simp only [Bool.false_eq_true, ↓reduceIte, hdi']; bv_omega)
    rfl (fun s hrb => by
      dsimp only [readOperand, CpuState.readRegSize]
      exact congrArg Except.ok ((congrArg (·.readReg64 .rax) hrb).trans hrax10))
    (by rw [hbs99Len]; change 0 + 8 ≤ n; omega) (by rw [hbs99Len]; exact hdstLim)
  refine step_bind hcb5 (by simpa [bsB5, bv64_add_ofNat] using hsb5) (by sep_perm) ?_
  let bsB8 := overwriteBytes bsB5 8 8 c
  have hbsB5Len : bsB5.length = n := by rw [overwriteBytes_length (by rw [hbs99Len]; omega), hbs99Len]
  have hbsB8Len : bsB8.length = n := by rw [overwriteBytes_length (by rw [hbsB5Len]; omega), hbsB5Len]
  have hfB8 : Filled bsB8 d (n - 8) c := by
    have hf1 := filled_overwrite_lo hf99 (off := 0) (len := 8) (by omega) (by rw [hbs99Len]; omega)
    have hf2 := filled_overwrite_lo hf1 (off := 8) (len := 8) (by decide) (by rw [hbsB5Len]; omega)
    have h16 : (Nat.max (Nat.max 0 (0 + 8)) (8 + 8)) = 16 := rfl
    rw [h16] at hf2
    intro i hi' hcond
    refine hf2 i hi' ?_
    rcases hcond with h | h
    · left
      have hdLe16 : d ≤ 16 := by dsimp only [d]; omega
      omega
    · right; exact h
  have hsb8 := step_memset_store_slice (cfg := cfg) (pc := base + 0xb8#64) (dst := dst)
    (insnBs := [0x48#8, 0x89#8, 0x47#8, 0x08#8]) (sz := .Q64)
    (ea := { base := some .rdi, index := none, disp := 8#64 })
    (src := .reg .rax) (rb := rb10) (cur := bsB5) (off := 8) (c := c)
    (hext _) (by decide) (by decide) (by decide)
    (fun s hrb => by
      dsimp only [evalEffectiveOffset]
      have hdi' : s.readReg64 .rdi = dst := (congrArg (·.readReg64 .rdi) hrb).trans hrdi10
      simp only [Bool.false_eq_true, ↓reduceIte, hdi']; bv_omega)
    rfl (fun s hrb => by
      dsimp only [readOperand, CpuState.readRegSize]
      exact congrArg Except.ok ((congrArg (·.readReg64 .rax) hrb).trans hrax10))
    (by rw [hbsB5Len]; change 8 + 8 ≤ n; omega) (by rw [hbsB5Len]; exact hdstLim)
  refine step_bind hcb8 (by simpa [bsB8, bv64_add_ofNat] using hsb8) (by sep_perm) ?_
  let rf11 := (computeSub .Q64 (rb10.readReg64 .rcx) (rb10.readReg64 .rdx) false rb10.rflags.df).2
  let rb11 := (rb10.writeReg64 .rcx (rb10.readReg64 .rcx - rb10.readReg64 .rdx)).setRFlags rf11
  have hsbc := step_sub_reg64_reg64 (cfg := cfg) (pc := base + 0xbc#64) (bs := [0x48#8, 0x29#8, 0xd1#8])
    (dst := .rcx) (src := .rdx) (rb := rb10) (hext _) (by decide) (by decide) (by decide)
  refine step_bind hcbc (by simpa [rb11, rf11, bv64_add_ofNat] using hsbc) (by sep_perm) ?_
  have hdf11 : rb11.rflags.df = false := by dsimp only [rb11, rf11, computeSub]; exact hdf10
  let rf12 := (computeAdd .Q64 (rb11.readReg64 .rdi) (rb11.readReg64 .rdx) false rb11.rflags.df).2
  let rb12 := (rb11.writeReg64 .rdi (rb11.readReg64 .rdi + rb11.readReg64 .rdx)).setRFlags rf12
  have hsbf := step_add_reg64_reg64 (cfg := cfg) (pc := base + 0xbf#64) (bs := [0x48#8, 0x01#8, 0xd7#8])
    (dst := .rdi) (src := .rdx) (rb := rb11) (hext _) (by decide) (by decide) (by decide)
  refine step_bind hcbf (by simpa [rb12, rf12, bv64_add_ofNat] using hsbf) (by sep_perm) ?_
  have hdf12 : rb12.rflags.df = false := by dsimp only [rb12, rf12, computeAdd]; exact hdf11
  have hsc2 : X86.Reaches cfg (base + 0xc2#64)
      (X86.codeAt (base + 0xc2#64) [0xeb#8, 0xdf#8] ∗ X86.regsOwn rb12)
      (fun pc' => ⌜pc' = base + 0xa3#64⌝ ∗ X86.regsOwn rb12) := by
    have h := step_jmp_rel (cfg := cfg) (pc := base + 0xc2#64) (disp := 0xffffffffffffffdf#64)
      (bs := [0xeb#8, 0xdf#8]) (rb := rb12) (hext _) (by decide) (by decide) (by decide)
    have ha : (base + 0xc2#64) + BitVec.ofNat 64 2 + 0xffffffffffffffdf#64 = base + 0xa3#64 := by bv_omega
    dsimp only [List.length_cons, List.length_nil] at h; rw [ha] at h; exact h
  refine step_bind hcc2 hsc2 (by sep_perm) ?_
  have hgo := memset_large_from_a3 (d := d) (rbM := rb12) (retAddr := retAddr) (cap := cap) hprog hreal hdf hlenEq hdstLim hgt (by omega) hbsB8Len hfB8
    (by change rb10.readReg64 .rdi + rb10.readReg64 .rdx = _; rw [hrdi10, hrdx10])
    (by
      change rb10.readReg64 .rcx - rb10.readReg64 .rdx = _
      have hrcx10 : rb10.readReg64 .rcx = BitVec.ofNat 64 n := by
        rw [agreeExcept_af_regs hag10]; exact (hreg8 .rcx).trans hrcx7
      rw [hrcx10, hrdx10]
      apply BitVec.eq_of_toNat_eq
      have hnLt : n < 2 ^ 64 := by rw [← hlenEq]; exact (rb.readReg64 .rdx).isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)
    hrax10
    (by change rb10.readReg64 .r8 = _; rw [agreeExcept_af_regs hag10]; exact (hreg8 .r8).trans hr8_7)
    (by change rb10.readReg64 .rsp = _; rw [agreeExcept_af_regs hag10]; exact (hreg8 .rsp).trans hrsp7)
    hdf12
    (fun r hr => by
      have hm := hcal7 r hr; have h8 := hreg8 r; have h10 := agreeExcept_af_regs hag10 r
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> exact h10.trans (h8.trans hm))
  exact X86.Reaches.mono_pre (X86.Entails.trans (X86.sepConj_elim_right _ _) (by sep_perm)) hgo

private theorem decode_test_edi_0f :
    X86.decode [0xf7#8, 0xc7#8, 0x0f#8, 0x00#8, 0x00#8, 0x00#8] =
      some (.test .D32 (.reg .rdi) (.imm 0xf#64), 6) := by decide

private theorem decode_mov_mr_m8 :
    X86.decode [0x48#8, 0x89#8, 0x44#8, 0x17#8, 0xf8#8] =
      some (.mov .Q64 (.mem { base := some .rdi, index := some (.rdx, .s1), disp := 0xfffffffffffffff8#64 }) (.reg .rax), 5) := by
  decide

private theorem computeLogicFlags_zf_zero (df : Bool) :
    (computeLogicFlags .D32 (BitVec.ofNat 64 0) df).1.zf = true := by
  dsimp only [computeLogicFlags, opSizeMask]; decide

private theorem bv64_add_neg8 (n : Nat) (h8 : 8 ≤ n) (hlt : n < 2 ^ 64) :
    BitVec.ofNat 64 n + 0xfffffffffffffff8#64 = BitVec.ofNat 64 (n - 8) := by
  have hneg : (0xfffffffffffffff8#64 : BitVec 64) = -8#64 := by decide
  rw [hneg, ← BitVec.sub_eq_add_neg]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by simp only [BitVec.le_def, BitVec.toNat_ofNat]; omega)]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
    show (8 : Nat) % 2 ^ 64 = 8 by decide, Nat.mod_eq_of_lt (by omega : n - 8 < 2 ^ 64)]

private theorem memset_large_branch {cfg : RunCfg} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {dst retAddr : BitVec 64} {c : BitVec 8} {n cap : Nat} {rb rb7 : X86Regs} {bs99 : List (BitVec 8)}
    (hprog : cfg.prog = X86.Program.pureMem)
    (hreal : codeAtomRealizesSlice memsetAtom pl slice = true)
    (hdf : rb.rflags.df = false)
    (hlenEq : (rb.readReg64 .rdx).toNat = n)
    (hdstLim : dst.toNat + n ≤ 2 ^ 64)
    (hgt : 126 < n)
    (hbs99Len : bs99.length = n) (hf99 : Filled bs99 0 (n - 8) c)
    (hzf7 : rb7.rflags.zf = decide (dst.toNat % 16 = 0))
    (hrdi7 : rb7.readReg64 .rdi = dst)
    (hrcx7 : rb7.readReg64 .rcx = BitVec.ofNat 64 n)
    (hrax7 : rb7.readReg64 .rax = broadcastByte64 c)
    (hr8_7 : rb7.readReg64 .r8 = dst)
    (hrsp7 : rb7.readReg64 .rsp = rb.readReg64 .rsp)
    (hdf7 : rb7.rflags.df = false)
    (hcal7 : ∀ r ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List Reg64), rb7.readReg64 r = rb.readReg64 r) :
    let base := pl.atomAddr memsetAtomId
    let rsp := rb.readReg64 .rsp
    X86.Reaches cfg (base + 0xa1#64)
      (X86.codeAt base slice ∗ X86.regsOwn rb7 ∗ X86.retSlot rsp retAddr ∗
        X86.stackBytes rsp cap ∗ X86.ptsTo dst .full bs99)
      (fun pc' => ⌜pc' = retAddr⌝ ∗
        ∃ₛ rbOut : X86Regs,
          ⌜SysvPreserved sysv6Cc rb rbOut⌝ ∗
          X86.regsOwn rbOut ∗ X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗
          ⌜readCallConvRets sysv6Cc rbOut = [.int .w64 dst]⌝ ∗
          X86.ptsTo dst .full (List.replicate n c)) := by
  intro base rsp
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  have hca1 := memset_hno hreal 0xa1 2 [0x75#8, 0x0b#8] (by decide) (by decide) (by decide)
  by_cases hmod0 : dst.toNat % 16 = 0
  · have hjne : evalCond .ne rb7.rflags = false := by
      simp [evalCond, hzf7, hmod0]
    have hsa1 : X86.Reaches cfg (base + 0xa1#64)
        (X86.codeAt (base + 0xa1#64) [0x75#8, 0x0b#8] ∗ X86.regsOwn rb7)
        (fun pc' => ⌜pc' = base + 0xa3#64⌝ ∗ X86.regsOwn rb7) := by
      have h := step_jcc_rel (cfg := cfg) (pc := base + 0xa1#64) (disp := 0xb#64)
        (bs := [0x75#8, 0x0b#8]) (cc := .ne) (rb := rb7) (hext _) (by decide) (by decide) (by decide)
      simpa [hjne, bv64_add_ofNat] using h
    refine step_bind hca1 hsa1 (by sep_perm) ?_
    exact X86.Reaches.mono_pre (by sep_perm)
      (memset_large_from_a3 (d := 0) (rbM := rb7) (retAddr := retAddr) (cap := cap)
        hprog hreal hdf hlenEq hdstLim hgt (by decide) hbs99Len hf99
        (by rw [hrdi7, BitVec.add_zero]) (by simpa using hrcx7) hrax7 hr8_7 hrsp7 hdf7 hcal7)
  · have hjne : evalCond .ne rb7.rflags = true := by
      simp [evalCond, hzf7, hmod0]
    have hsa1 : X86.Reaches cfg (base + 0xa1#64)
        (X86.codeAt (base + 0xa1#64) [0x75#8, 0x0b#8] ∗ X86.regsOwn rb7)
        (fun pc' => ⌜pc' = base + 0xae#64⌝ ∗ X86.regsOwn rb7) := by
      have h := step_jcc_rel (cfg := cfg) (pc := base + 0xa1#64) (disp := 0xb#64)
        (bs := [0x75#8, 0x0b#8]) (cc := .ne) (rb := rb7) (hext _) (by decide) (by decide) (by decide)
      simpa [hjne, bv64_add_ofNat] using h
    refine step_bind hca1 hsa1 (by sep_perm) ?_
    exact X86.Reaches.mono_pre (by sep_perm)
      (memset_large_misaligned (rb7 := rb7) (retAddr := retAddr) (cap := cap)
        hprog hreal hdf hlenEq hdstLim hgt hmod0 hbs99Len hf99
        hrdi7 hrcx7 hrax7 hr8_7 hrsp7 hdf7 hcal7)

/-- Large `memset` path (`n > 126`) starting at `base + 0x90`. -/
private theorem memset_large_path {cfg : RunCfg} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {dst retAddr : BitVec 64} {c : BitVec 8} {oldBs : List (BitVec 8)} {cap : Nat} {rb rb4 : X86Regs}
    (hprog : cfg.prog = X86.Program.pureMem)
    (hreal : codeAtomRealizesSlice memsetAtom pl slice = true)
    (hdf : rb.rflags.df = false)
    (hlenEq : (rb.readReg64 .rdx).toNat = oldBs.length)
    (hdstLim : dst.toNat + oldBs.length ≤ 2 ^ 64)
    (hgt : 126 < oldBs.length)
    (hrdi4 : rb4.readReg64 .rdi = dst)
    (hrdx3 : rb4.readReg64 .rdx = rb.readReg64 .rdx)
    (hrax3 : rb4.readReg64 .rax = broadcastByte64 c)
    (hrsp3 : rb4.readReg64 .rsp = rb.readReg64 .rsp)
    (hdf4 : rb4.rflags.df = false)
    (hcal3 : ∀ r ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List Reg64), rb4.readReg64 r = rb.readReg64 r) :
    let base := pl.atomAddr memsetAtomId
    let rsp := rb.readReg64 .rsp
    let n := oldBs.length
    X86.Reaches cfg (base + 0x90#64)
      (X86.codeAt base slice ∗ X86.regsOwn rb4 ∗ X86.retSlot rsp retAddr ∗
        X86.stackBytes rsp cap ∗ X86.ptsTo dst .full oldBs)
      (fun pc' => ⌜pc' = retAddr⌝ ∗
        ∃ₛ rbOut : X86Regs,
          ⌜SysvPreserved sysv6Cc rb rbOut⌝ ∗
          X86.regsOwn rbOut ∗ X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗
          ⌜readCallConvRets sysv6Cc rbOut = [.int .w64 dst]⌝ ∗
          X86.ptsTo dst .full (List.replicate n c)) := by
  intro base rsp n
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  have hno := memset_hno hreal
  have hc90 := hno 0x90 6 [0xf7#8, 0xc7#8, 0x0f#8, 0x00#8, 0x00#8, 0x00#8] (by decide) (by decide) (by decide)
  have hc96 := hno 0x96 3 [0x49#8, 0x89#8, 0xf8#8] (by decide) (by decide) (by decide)
  have hc99 := hno 0x99 5 [0x48#8, 0x89#8, 0x44#8, 0x17#8, 0xf8#8] (by decide) (by decide) (by decide)
  have hc9e := hno 0x9e 3 [0x48#8, 0x89#8, 0xd1#8] (by decide) (by decide) (by decide)
  have hs90 := step_test_reg32_imm (cfg := cfg) (pc := base + 0x90#64) (imm := 0xf#64)
    (bs := [0xf7#8, 0xc7#8, 0x0f#8, 0x00#8, 0x00#8, 0x00#8]) (r := .rdi) (rb := rb4)
    (hext _) (by decide) (by decide) decode_test_edi_0f
  dsimp only [List.length_cons, List.length_nil] at hs90
  rw [hrdi4, bv64_add_ofNat] at hs90
  refine step_bind_exists_pure hc90 hs90 (by sep_perm) fun rb5 hag5 => ?_
  have hreg5 : ∀ r, rb5.readReg64 r = rb4.readReg64 r := fun r => agreeExcept_af_regs hag5 r
  have hdf5 : rb5.rflags.df = false := by
    have h := agreeExcept_af_df hag5
    change rb5.rflags.df = (computeLogicFlags .D32 _ rb4.rflags.df).1.df at h
    unfold computeLogicFlags at h; exact h.trans hdf4
  have hzf5 : rb5.rflags.zf = decide (dst.toNat % 16 = 0) := by
    rw [agreeExcept_af_zf hag5]; dsimp only [X86Regs.setRFlags]
    rw [bv64_mask32_and15]
    by_cases hm : dst.toNat % 16 = 0
    · rw [hm, decide_eq_true rfl]; exact computeLogicFlags_zf_zero _
    · rw [decide_eq_false hm]
      have hnz : (BitVec.ofNat 64 (dst.toNat % 16) &&& opSizeMask .D32) ≠ 0#64 := by
        rw [opSizeMask_D32_and_small _ (by omega)]
        intro heq; have h2 := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at h2; omega
      simp [computeLogicFlags, hnz]
  let rb6 := rb5.writeReg64 .r8 dst
  refine step_bind hc96 (step_mov64_eq (rb := rb5) (rb' := rb6) (dst := .r8) (src := .rdi)
    (hext _) (by decide) (by decide) (by decide) (bv64_add_ofNat _ _ _)
    ((hreg5 .rdi).trans hrdi4) rfl) (by sep_perm) ?_
  let bs99 := overwriteBytes oldBs (n - 8) 8 c
  have hbs99Len : bs99.length = n := overwriteBytes_length (by omega)
  have hf99 : Filled bs99 0 (n - 8) c := by
    have h := filled_overwrite_hi (filled_init oldBs c) (off := n - 8) (len := 8) (by omega) (by omega)
    simpa [bs99, n, Nat.min_eq_right (by omega : n - 8 ≤ n)] using h
  have hrdxOf : rb.readReg64 .rdx = BitVec.ofNat 64 n := by
    apply BitVec.eq_of_toNat_eq; rw [hlenEq]
    simp only [BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt (by rw [← hlenEq]; exact (rb.readReg64 .rdx).isLt)).symm
  have hs99 := step_memset_store_slice (cfg := cfg) (pc := base + 0x99#64) (dst := dst)
    (insnBs := [0x48#8, 0x89#8, 0x44#8, 0x17#8, 0xf8#8]) (sz := .Q64)
    (ea := { base := some .rdi, index := some (.rdx, .s1), disp := 0xfffffffffffffff8#64 })
    (src := .reg .rax) (rb := rb6) (cur := oldBs) (off := n - 8) (c := c)
    (hext _) (by decide) (by decide) decode_mov_mr_m8
    (fun s hrb => by
      dsimp only [evalEffectiveOffset, Scale.shift]
      have hrdi6 : s.readReg64 .rdi = dst :=
        (congrArg (·.readReg64 .rdi) hrb).trans ((hreg5 .rdi).trans hrdi4)
      have hrdx6 : s.readReg64 .rdx = rb.readReg64 .rdx :=
        (congrArg (·.readReg64 .rdx) hrb).trans ((hreg5 .rdx).trans hrdx3)
      rw [hrdi6, hrdx6, BitVec.shiftLeft_zero, hrdxOf]
      have hnLt : n < 2 ^ 64 := by dsimp only [n]; rw [← hlenEq]; exact (rb.readReg64 .rdx).isLt
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [BitVec.add_assoc, bv64_add_neg8 n (by omega) hnLt])
    rfl (fun s hrb => by
      dsimp only [readOperand, CpuState.readRegSize]
      exact congrArg Except.ok ((congrArg (·.readReg64 .rax) hrb).trans ((hreg5 .rax).trans hrax3)))
    (by change n - 8 + 8 ≤ n; omega) hdstLim
  dsimp only [List.length_cons, List.length_nil, OpSize.bytes] at hs99
  rw [bv64_add_ofNat] at hs99
  refine step_bind hc99 hs99 (by sep_perm) ?_
  let rb7 := rb6.writeReg64 .rcx (rb.readReg64 .rdx)
  refine step_bind hc9e (step_mov64_eq (rb := rb6) (rb' := rb7) (dst := .rcx) (src := .rdx)
    (hext _) (by decide) (by decide) (by decide) (bv64_add_ofNat _ _ _)
    ((hreg5 .rdx).trans hrdx3) rfl) (by sep_perm) ?_
  have hcal7 : ∀ r ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List Reg64), rb7.readReg64 r = rb.readReg64 r := by
    intro r hr; have hm := hcal3 r hr; have h5 := hreg5 r
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> exact h5.trans hm
  exact X86.Reaches.mono_pre (X86.Entails.trans (X86.sepConj_elim_right _ _) (by sep_perm))
    (memset_large_branch (rb7 := rb7) (retAddr := retAddr) (cap := cap)
      hprog hreal hdf hlenEq hdstLim hgt hbs99Len hf99 hzf5
      ((hreg5 .rdi).trans hrdi4) (by change rb.readReg64 .rdx = _; exact hrdxOf)
      ((hreg5 .rax).trans hrax3) rfl ((hreg5 .rsp).trans hrsp3) hdf5 hcal7)

private theorem memset_small_store_f {cfg : RunCfg} {pl : LinkPlacement}
    {dst : BitVec 64} {c : BitVec 8} {n : Nat} {rb rbS : X86Regs}
    (hprog : cfg.prog = X86.Program.pureMem)
    (hcEq : (rb.readReg64 .rsi).truncate 8 = c)
    (hdstLim : dst.toNat + n ≤ 2 ^ 64)
    (offPc : Nat) (insnBs : List (BitVec 8)) (sz : OpSize)
    (disp : BitVec 64) (src : Operand) (cur : List (BitVec 8)) (off : Nat)
    (hdi : rbS.readReg64 .rdi = dst) (hsi : rbS.readReg64 .rsi = rb.readReg64 .rsi)
    (hax : rbS.readReg64 .rax = broadcastByte64 c)
    (hpos : 1 ≤ insnBs.length) (hle : insnBs.length ≤ 15)
    (hdec : X86.decode insnBs = some (.mov sz (.mem { base := some .rdi, index := none, disp := disp }) src, insnBs.length))
    (hdisp : disp = BitVec.ofNat 64 off)
    (hsrcEq : match sz with | .B8 => src = .reg8 .sil | _ => src = .reg .rax)
    (hcl : cur.length = n) (hbd : off + sz.bytes ≤ n) :
    let base := pl.atomAddr memsetAtomId
    X86.Reaches cfg (base + BitVec.ofNat 64 offPc)
      (X86.codeAt (base + BitVec.ofNat 64 offPc) insnBs ∗ X86.regsOwn rbS ∗ X86.ptsTo dst .full cur)
      (fun pc' => ⌜pc' = base + BitVec.ofNat 64 (offPc + insnBs.length)⌝ ∗ X86.regsOwn rbS ∗
        X86.ptsTo dst .full (overwriteBytes cur off sz.bytes c)) := by
  intro base
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  have h := step_memset_store_slice (cfg := cfg) (pc := base + BitVec.ofNat 64 offPc) (dst := dst)
    (insnBs := insnBs) (sz := sz) (ea := { base := some .rdi, index := none, disp := disp })
    (src := src) (rb := rbS) (cur := cur) (off := off) (c := c)
    (hext _) hpos hle hdec
    (fun s hrb => by
      have hdi' : s.readReg64 .rdi = dst := (congrArg (·.readReg64 .rdi) hrb).trans hdi
      dsimp only [evalEffectiveOffset]
      simp only [Bool.false_eq_true, ↓reduceIte, hdi', hdisp]; bv_omega)
    rfl
    (fun s hrb => by
      have hsi' : s.regs.get .rsi = rb.readReg64 .rsi := (congrArg (·.readReg64 .rsi) hrb).trans hsi
      have hax' : s.regs.get .rax = broadcastByte64 c := (congrArg (·.readReg64 .rax) hrb).trans hax
      cases sz <;> (dsimp only at hsrcEq ⊢; rw [hsrcEq]; dsimp only [readOperand, CpuState.readRegSize, CpuState.readReg8,
        CpuState.readReg16, CpuState.readReg32, CpuState.readReg64, Reg8.toReg64, Reg8.isHigh])
      · simp only [Bool.false_eq_true, ↓reduceIte]; rw [hsi', ← hcEq]; congr 2
      · rw [hax']
      · rw [hax']
      · rw [hax'])
    (by rw [hcl]; exact hbd) (by rw [hcl]; exact hdstLim)
  simpa [bv64_add_ofNat] using h

private theorem memset_small_store_b {cfg : RunCfg} {pl : LinkPlacement}
    {dst : BitVec 64} {c : BitVec 8} {n : Nat} {rb rbS : X86Regs}
    (hprog : cfg.prog = X86.Program.pureMem)
    (hcEq : (rb.readReg64 .rsi).truncate 8 = c)
    (hdstLim : dst.toNat + n ≤ 2 ^ 64)
    (_hnLe : n ≤ 126)
    (offPc : Nat) (insnBs : List (BitVec 8)) (sz : OpSize)
    (disp : BitVec 64) (src : Operand) (cur : List (BitVec 8)) (back : Nat)
    (hdi : rbS.readReg64 .rdi = dst) (hsi : rbS.readReg64 .rsi = rb.readReg64 .rsi)
    (hdx : rbS.readReg64 .rdx = BitVec.ofNat 64 n) (hax : rbS.readReg64 .rax = broadcastByte64 c)
    (hpos : 1 ≤ insnBs.length) (hle : insnBs.length ≤ 15)
    (hdec : X86.decode insnBs = some (.mov sz (.mem { base := some .rdi, index := some (.rdx, .s1), disp := disp }) src, insnBs.length))
    (hdisp : disp = 0#64 - BitVec.ofNat 64 back)
    (hsrcEq : match sz with | .B8 => src = .reg8 .sil | _ => src = .reg .rax)
    (hcl : cur.length = n) (hbn : back ≤ n) (hszb : sz.bytes ≤ back) :
    let base := pl.atomAddr memsetAtomId
    X86.Reaches cfg (base + BitVec.ofNat 64 offPc)
      (X86.codeAt (base + BitVec.ofNat 64 offPc) insnBs ∗ X86.regsOwn rbS ∗ X86.ptsTo dst .full cur)
      (fun pc' => ⌜pc' = base + BitVec.ofNat 64 (offPc + insnBs.length)⌝ ∗ X86.regsOwn rbS ∗
        X86.ptsTo dst .full (overwriteBytes cur (n - back) sz.bytes c)) := by
  intro base
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  have h := step_memset_store_slice (cfg := cfg) (pc := base + BitVec.ofNat 64 offPc) (dst := dst)
    (insnBs := insnBs) (sz := sz) (ea := { base := some .rdi, index := some (.rdx, .s1), disp := disp })
    (src := src) (rb := rbS) (cur := cur) (off := n - back) (c := c)
    (hext _) hpos hle hdec
    (fun s hrb => by
      have hdi' : s.readReg64 .rdi = dst := (congrArg (·.readReg64 .rdi) hrb).trans hdi
      have hdx' : s.readReg64 .rdx = BitVec.ofNat 64 n := (congrArg (·.readReg64 .rdx) hrb).trans hdx
      dsimp only [evalEffectiveOffset, Scale.shift]
      simp only [Bool.false_eq_true, ↓reduceIte, hdi', hdx', hdisp, BitVec.shiftLeft_zero]
      have hsub : BitVec.ofNat 64 n + (0#64 - BitVec.ofNat 64 back) = BitVec.ofNat 64 (n - back) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
      rw [BitVec.add_assoc, hsub])
    rfl
    (fun s hrb => by
      have hsi' : s.regs.get .rsi = rb.readReg64 .rsi := (congrArg (·.readReg64 .rsi) hrb).trans hsi
      have hax' : s.regs.get .rax = broadcastByte64 c := (congrArg (·.readReg64 .rax) hrb).trans hax
      cases sz <;> (dsimp only at hsrcEq ⊢; rw [hsrcEq]; dsimp only [readOperand, CpuState.readRegSize, CpuState.readReg8,
        CpuState.readReg16, CpuState.readReg32, CpuState.readReg64, Reg8.toReg64, Reg8.isHigh])
      · simp only [Bool.false_eq_true, ↓reduceIte]; rw [hsi', ← hcEq]; congr 2
      · rw [hax']
      · rw [hax']
      · rw [hax'])
    (by rw [hcl]; omega) (by rw [hcl]; exact hdstLim)
  simpa [bv64_add_ofNat] using h

private theorem memset_small_cmp_jbe {cfg : RunCfg} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {dst retAddr : BitVec 64} {c : BitVec 8} {n cap : Nat} {rb rbS : X86Regs}
    (hprog : cfg.prog = X86.Program.pureMem)
    (hreal : codeAtomRealizesSlice memsetAtom pl slice = true)
    (hdf : rb.rflags.df = false)
    (hnLe : n ≤ 126)
    (offCmp offJbe : Nat) (bsCmp bsJbe : List (BitVec 8))
    (immNat : Nat) (disp : BitVec 64) (cur : List (BitVec 8)) (lo hi : Nat)
    (hdi : rbS.readReg64 .rdi = dst) (hsi : rbS.readReg64 .rsi = rb.readReg64 .rsi)
    (hdx : rbS.readReg64 .rdx = BitVec.ofNat 64 n) (hax : rbS.readReg64 .rax = broadcastByte64 c)
    (hsp : rbS.readReg64 .rsp = rb.readReg64 .rsp) (hdfS : rbS.rflags.df = false)
    (hcalS : ∀ r ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List Reg64), rbS.readReg64 r = rb.readReg64 r)
    (hcCmp : X86.codeAt (pl.atomAddr memsetAtomId) slice ⊢ X86.codeAt (pl.atomAddr memsetAtomId + BitVec.ofNat 64 offCmp) bsCmp)
    (hcJbe : X86.codeAt (pl.atomAddr memsetAtomId) slice ⊢ X86.codeAt (pl.atomAddr memsetAtomId + BitVec.ofNat 64 offJbe) bsJbe)
    (hOff : offCmp + bsCmp.length = offJbe)
    (hTgt : offJbe + 2 + disp.toNat = 0x8c)
    (hJbeLen : bsJbe.length = 2)
    (hPos : 1 ≤ bsCmp.length) (hLe : bsCmp.length ≤ 15)
    (hDecCmp : X86.decode bsCmp = some (.alu .cmp .D32 (.reg .rdx) (.imm (BitVec.ofNat 64 immNat)), bsCmp.length))
    (hDecJbe : X86.decode bsJbe = some (.jccRel .be disp, 2))
    (hImmLt : immNat < 2 ^ 32)
    (hCurLen : cur.length = n) (hFil : Filled cur lo hi c) (hCov : n ≤ immNat → hi ≤ lo)
    (hCont : ∀ (rbN : X86Regs) (cur' : List (BitVec 8)), immNat < n →
      cur'.length = n → Filled cur' lo hi c →
      rbN.readReg64 .rdi = dst → rbN.readReg64 .rsi = rb.readReg64 .rsi →
      rbN.readReg64 .rdx = BitVec.ofNat 64 n → rbN.readReg64 .rax = broadcastByte64 c →
      rbN.readReg64 .rsp = rb.readReg64 .rsp → rbN.rflags.df = false →
      (∀ r ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List Reg64), rbN.readReg64 r = rb.readReg64 r) →
      X86.Reaches cfg (pl.atomAddr memsetAtomId + BitVec.ofNat 64 (offJbe + 2))
        (X86.codeAt (pl.atomAddr memsetAtomId) slice ∗ X86.regsOwn rbN ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          X86.stackBytes (rb.readReg64 .rsp) cap ∗ X86.ptsTo dst .full cur')
        (fun pc' => ⌜pc' = retAddr⌝ ∗
          ∃ₛ rbOut : X86Regs,
            ⌜SysvPreserved sysv6Cc rb rbOut⌝ ∗
            X86.regsOwn rbOut ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
            ⌜readCallConvRets sysv6Cc rbOut = [.int .w64 dst]⌝ ∗
            X86.ptsTo dst .full (List.replicate n c))) :
    let base := pl.atomAddr memsetAtomId
    let rsp := rb.readReg64 .rsp
    X86.Reaches cfg (base + BitVec.ofNat 64 offCmp)
      (X86.codeAt base slice ∗ X86.regsOwn rbS ∗ X86.retSlot rsp retAddr ∗
        X86.stackBytes rsp cap ∗ X86.ptsTo dst .full cur)
      (fun pc' => ⌜pc' = retAddr⌝ ∗
        ∃ₛ rbOut : X86Regs,
          ⌜SysvPreserved sysv6Cc rb rbOut⌝ ∗
          X86.regsOwn rbOut ∗ X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗
          ⌜readCallConvRets sysv6Cc rbOut = [.int .w64 dst]⌝ ∗
          X86.ptsTo dst .full (List.replicate n c)) := by
  intro base rsp
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  let imm := BitVec.ofNat 64 immNat
  let rfN := (computeSub .D32 ((rbS.readReg64 .rdx).truncate 32 |>.zeroExtend 64)
    (imm &&& opSizeMask .D32) false rbS.rflags.df).2
  let rbN := rbS.setRFlags rfN
  have hsCmp : X86.Reaches cfg (base + BitVec.ofNat 64 offCmp)
      (X86.codeAt (base + BitVec.ofNat 64 offCmp) bsCmp ∗ X86.regsOwn rbS)
      (fun pc' => ⌜pc' = base + BitVec.ofNat 64 offJbe⌝ ∗ X86.regsOwn rbN) := by
    have h := step_cmp_reg32_imm (cfg := cfg) (pc := base + BitVec.ofNat 64 offCmp)
      (imm := imm) (bs := bsCmp) (r := .rdx) (rb := rbS) (hext _) hPos hLe hDecCmp
    have ha : base + BitVec.ofNat 64 offCmp + BitVec.ofNat 64 bsCmp.length = base + BitVec.ofNat 64 offJbe := by
      rw [bv64_add_ofNat, hOff]
    rw [ha] at h; exact h
  refine step_bind hcCmp hsCmp (by sep_perm) ?_
  have hdfN : rbN.rflags.df = false := by dsimp only [rbN, rfN, computeSub]; exact hdfS
  have himmTo : imm.toNat = immNat := by
    dsimp only [imm]; simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have heval : evalCond .be rbN.rflags = decide (n ≤ immNat) := by
    dsimp only [rbN, rfN, X86Regs.setRFlags]
    rw [evalCond_jbe_subFlags32 (rbS.readReg64 .rdx) imm rbS.rflags.df
      (by rw [hdx]; simp only [BitVec.toNat_ofNat]; omega) (by rw [himmTo]; exact hImmLt)]
    rw [hdx, himmTo]; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
  by_cases hleN : n ≤ immNat
  · have hjbe : evalCond .be rbN.rflags = true := by rw [heval]; exact decide_eq_true hleN
    have hsJbe : X86.Reaches cfg (base + BitVec.ofNat 64 offJbe)
        (X86.codeAt (base + BitVec.ofNat 64 offJbe) bsJbe ∗ X86.regsOwn rbN)
        (fun pc' => ⌜pc' = base + 0x8c#64⌝ ∗ X86.regsOwn rbN) := by
      have h := step_jcc_rel (cfg := cfg) (pc := base + BitVec.ofNat 64 offJbe)
        (disp := disp) (bs := bsJbe) (cc := .be) (rb := rbN)
        (hext _) (by omega) (by omega) (by rw [hJbeLen]; exact hDecJbe)
      rw [hjbe, hJbeLen] at h
      have ha : base + BitVec.ofNat 64 offJbe + BitVec.ofNat 64 2 + disp = base + 0x8c#64 := by
        rw [bv64_add_ofNat, BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      simp only [↓reduceIte, ha] at h; exact h
    refine step_bind hcJbe hsJbe (by sep_perm) ?_
    have hcurEq : cur = List.replicate n c := by
      have := eq_replicate_of_filled hFil (hCov hleN); rw [hCurLen] at this; exact this
    refine X86.Reaches.mono_pre
      (by rw [show X86.ptsTo dst .full cur = X86.ptsTo dst .full (List.replicate n c) from
        congrArg (X86.ptsTo dst .full) hcurEq]
          exact X86.Entails.trans (X86.sepConj_elim_right _ _)
            (X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_elim_right _ _)) (by sep_perm)))
      (memset_ret_8c (rbE := rbN) hprog hreal hdf hdi hsp hdfN hcalS)
  · have hjbe : evalCond .be rbN.rflags = false := by rw [heval]; exact decide_eq_false hleN
    have hsJbe : X86.Reaches cfg (base + BitVec.ofNat 64 offJbe)
        (X86.codeAt (base + BitVec.ofNat 64 offJbe) bsJbe ∗ X86.regsOwn rbN)
        (fun pc' => ⌜pc' = base + BitVec.ofNat 64 (offJbe + 2)⌝ ∗ X86.regsOwn rbN) := by
      have h := step_jcc_rel (cfg := cfg) (pc := base + BitVec.ofNat 64 offJbe)
        (disp := disp) (bs := bsJbe) (cc := .be) (rb := rbN)
        (hext _) (by omega) (by omega) (by rw [hJbeLen]; exact hDecJbe)
      rw [hjbe, hJbeLen, bv64_add_ofNat] at h; simpa using h
    refine step_bind hcJbe hsJbe (by sep_perm) ?_
    refine X86.Reaches.mono_pre (X86.Entails.trans (X86.sepConj_elim_right _ _) (by sep_perm))
      (hCont rbN cur (by omega) hCurLen hFil hdi hsi hdx hax hsp hdfN hcalS)

/-- Small `memset` Tier 6 back half (`62 < n ≤ 126`) starting at `base + 0x78`. -/
private theorem memset_small_tier6_hi {cfg : RunCfg} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {dst retAddr : BitVec 64} {c : BitVec 8} {n cap : Nat} {rb rb10 : X86Regs} {cur16 : List (BitVec 8)}
    (hprog : cfg.prog = X86.Program.pureMem)
    (hreal : codeAtomRealizesSlice memsetAtom pl slice = true)
    (hdf : rb.rflags.df = false)
    (hcEq : (rb.readReg64 .rsi).truncate 8 = c)
    (hdstLim : dst.toNat + n ≤ 2 ^ 64)
    (hn62 : 62 < n) (hnLe : n ≤ 126)
    (hcur16L : cur16.length = n) (hf16' : Filled cur16 63 (n - 31) c)
    (hrdi10 : rb10.readReg64 .rdi = dst) (hrsi10 : rb10.readReg64 .rsi = rb.readReg64 .rsi)
    (hrdx10 : rb10.readReg64 .rdx = BitVec.ofNat 64 n) (hrax10 : rb10.readReg64 .rax = broadcastByte64 c)
    (hrsp10 : rb10.readReg64 .rsp = rb.readReg64 .rsp) (hdf10 : rb10.rflags.df = false)
    (hcal10 : ∀ r ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List Reg64), rb10.readReg64 r = rb.readReg64 r) :
    let base := pl.atomAddr memsetAtomId
    let rsp := rb.readReg64 .rsp
    X86.Reaches cfg (base + 0x78#64)
      (X86.codeAt base slice ∗ X86.regsOwn rb10 ∗ X86.retSlot rsp retAddr ∗
        X86.stackBytes rsp cap ∗ X86.ptsTo dst .full cur16)
      (fun pc' => ⌜pc' = retAddr⌝ ∗
        ∃ₛ rbOut : X86Regs,
          ⌜SysvPreserved sysv6Cc rb rbOut⌝ ∗
          X86.regsOwn rbOut ∗ X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗
          ⌜readCallConvRets sysv6Cc rbOut = [.int .w64 dst]⌝ ∗
          X86.ptsTo dst .full (List.replicate n c)) := by
  intro base rsp
  have hno := memset_hno hreal
  let b17 := overwriteBytes cur16 (n - 63) 8 c
  let b18 := overwriteBytes b17 (n - 55) 8 c
  let b19 := overwriteBytes b18 (n - 47) 8 c
  let b20 := overwriteBytes b19 (n - 39) 8 c
  have hb17L : b17.length = n := by rw [overwriteBytes_length (by rw [hcur16L]; omega), hcur16L]
  have hb18L : b18.length = n := by rw [overwriteBytes_length (by rw [hb17L]; omega), hb17L]
  have hb19L : b19.length = n := by rw [overwriteBytes_length (by rw [hb18L]; omega), hb18L]
  have hb20L : b20.length = n := by rw [overwriteBytes_length (by rw [hb19L]; omega), hb19L]
  have hb20Eq : b20 = List.replicate n c := by
    have hfAll : Filled b20 63 (n - 63) c := by
      intro i hi' hcond
      rw [overwriteBytes_getElem (by rw [hb19L]; omega)]
      by_cases hA : n - 39 ≤ i ∧ i < n - 39 + 8; · simp [hA]
      simp only [hA, ↓reduceIte]; rw [overwriteBytes_getElem (by rw [hb18L]; omega)]
      by_cases hB : n - 47 ≤ i ∧ i < n - 47 + 8; · simp [hB]
      simp only [hB, ↓reduceIte]; rw [overwriteBytes_getElem (by rw [hb17L]; omega)]
      by_cases hC : n - 55 ≤ i ∧ i < n - 55 + 8; · simp [hC]
      simp only [hC, ↓reduceIte]; rw [overwriteBytes_getElem (by rw [hcur16L]; omega)]
      by_cases hD : n - 63 ≤ i ∧ i < n - 63 + 8; · simp [hD]
      simp only [hD, ↓reduceIte]
      refine hf16' i (by rw [hcur16L]; rw [hb20L] at hi'; exact hi') ?_
      rcases hcond with h | h
      · left; exact h
      · right; omega
    have heq := eq_replicate_of_filled hfAll (by omega)
    rw [hb20L] at heq; exact heq
  have hc78 := hno 0x78 5 [0x48#8, 0x89#8, 0x44#8, 0x17#8, 0xc1#8] (by decide) (by decide) (by decide)
  have hc7d := hno 0x7d 5 [0x48#8, 0x89#8, 0x44#8, 0x17#8, 0xc9#8] (by decide) (by decide) (by decide)
  have hc82 := hno 0x82 5 [0x48#8, 0x89#8, 0x44#8, 0x17#8, 0xd1#8] (by decide) (by decide) (by decide)
  have hc87 := hno 0x87 5 [0x48#8, 0x89#8, 0x44#8, 0x17#8, 0xd9#8] (by decide) (by decide) (by decide)
  refine step_bind hc78 (memset_small_store_b hprog hcEq hdstLim hnLe 0x78 _ .Q64 0xffffffffffffffc1#64 (.reg .rax) cur16 63 hrdi10 hrsi10 hrdx10 hrax10
    (by decide) (by decide) (by decide) (by decide) rfl hcur16L (by omega) (by decide)) (by sep_perm) ?_
  refine step_bind hc7d (memset_small_store_b hprog hcEq hdstLim hnLe 0x7d _ .Q64 0xffffffffffffffc9#64 (.reg .rax) b17 55 hrdi10 hrsi10 hrdx10 hrax10
    (by decide) (by decide) (by decide) (by decide) rfl hb17L (by omega) (by decide)) (by sep_perm) ?_
  refine step_bind hc82 (memset_small_store_b hprog hcEq hdstLim hnLe 0x82 _ .Q64 0xffffffffffffffd1#64 (.reg .rax) b18 47 hrdi10 hrsi10 hrdx10 hrax10
    (by decide) (by decide) (by decide) (by decide) rfl hb18L (by omega) (by decide)) (by sep_perm) ?_
  refine step_bind hc87 (memset_small_store_b hprog hcEq hdstLim hnLe 0x87 _ .Q64 0xffffffffffffffd9#64 (.reg .rax) b19 39 hrdi10 hrsi10 hrdx10 hrax10
    (by decide) (by decide) (by decide) (by decide) rfl hb19L (by omega) (by decide)) (by sep_perm) ?_
  refine X86.Reaches.mono_pre
    (by rw [show X86.ptsTo dst .full b20 = X86.ptsTo dst .full (List.replicate n c) from
      congrArg (X86.ptsTo dst .full) hb20Eq]; sep_perm)
    (memset_ret_8c hprog hreal hdf hrdi10 hrsp10 hdf10 hcal10)

/-- Small `memset` Tier 6 front half (`62 < n ≤ 126`) starting at `base + 0x68`. -/
private theorem memset_small_tier6 {cfg : RunCfg} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {dst retAddr : BitVec 64} {c : BitVec 8} {n cap : Nat} {rb rb10 : X86Regs} {cur12 : List (BitVec 8)}
    (hprog : cfg.prog = X86.Program.pureMem)
    (hreal : codeAtomRealizesSlice memsetAtom pl slice = true)
    (hdf : rb.rflags.df = false)
    (hcEq : (rb.readReg64 .rsi).truncate 8 = c)
    (hdstLim : dst.toNat + n ≤ 2 ^ 64)
    (hn62 : 62 < n) (hnLe : n ≤ 126)
    (hcur12L : cur12.length = n) (hf12' : Filled cur12 31 (n - 31) c)
    (hrdi10 : rb10.readReg64 .rdi = dst) (hrsi10 : rb10.readReg64 .rsi = rb.readReg64 .rsi)
    (hrdx10 : rb10.readReg64 .rdx = BitVec.ofNat 64 n) (hrax10 : rb10.readReg64 .rax = broadcastByte64 c)
    (hrsp10 : rb10.readReg64 .rsp = rb.readReg64 .rsp) (hdf10 : rb10.rflags.df = false)
    (hcal10 : ∀ r ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List Reg64), rb10.readReg64 r = rb.readReg64 r) :
    let base := pl.atomAddr memsetAtomId
    let rsp := rb.readReg64 .rsp
    X86.Reaches cfg (base + 0x68#64)
      (X86.codeAt base slice ∗ X86.regsOwn rb10 ∗ X86.retSlot rsp retAddr ∗
        X86.stackBytes rsp cap ∗ X86.ptsTo dst .full cur12)
      (fun pc' => ⌜pc' = retAddr⌝ ∗
        ∃ₛ rbOut : X86Regs,
          ⌜SysvPreserved sysv6Cc rb rbOut⌝ ∗
          X86.regsOwn rbOut ∗ X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗
          ⌜readCallConvRets sysv6Cc rbOut = [.int .w64 dst]⌝ ∗
          X86.ptsTo dst .full (List.replicate n c)) := by
  intro base rsp
  have hno := memset_hno hreal
  let b13 := overwriteBytes cur12 31 8 c
  let b14 := overwriteBytes b13 39 8 c
  let b15 := overwriteBytes b14 47 8 c
  let b16 := overwriteBytes b15 55 8 c
  have hb13L : b13.length = n := by rw [overwriteBytes_length (by rw [hcur12L]; omega), hcur12L]
  have hb14L : b14.length = n := by rw [overwriteBytes_length (by rw [hb13L]; omega), hb13L]
  have hb15L : b15.length = n := by rw [overwriteBytes_length (by rw [hb14L]; omega), hb14L]
  have hb16L : b16.length = n := by rw [overwriteBytes_length (by rw [hb15L]; omega), hb15L]
  have hf16 : Filled b16 63 (n - 31) c := by
    have h1 := filled_overwrite_lo hf12' (off := 31) (len := 8) (by omega) (by rw [hcur12L]; omega)
    have h2 := filled_overwrite_lo h1 (off := 39) (len := 8) (by decide) (by rw [hb13L]; omega)
    have h3 := filled_overwrite_lo h2 (off := 47) (len := 8) (by decide) (by rw [hb14L]; omega)
    have h4 := filled_overwrite_lo h3 (off := 55) (len := 8) (by decide) (by rw [hb15L]; omega)
    have h63 : Nat.max (Nat.max (Nat.max (Nat.max 31 (31 + 8)) (39 + 8)) (47 + 8)) (55 + 8) = 63 := rfl
    rw [h63] at h4; exact h4
  have hc68 := hno 0x68 4 [0x48#8, 0x89#8, 0x47#8, 0x1f#8] (by decide) (by decide) (by decide)
  have hc6c := hno 0x6c 4 [0x48#8, 0x89#8, 0x47#8, 0x27#8] (by decide) (by decide) (by decide)
  have hc70 := hno 0x70 4 [0x48#8, 0x89#8, 0x47#8, 0x2f#8] (by decide) (by decide) (by decide)
  have hc74 := hno 0x74 4 [0x48#8, 0x89#8, 0x47#8, 0x37#8] (by decide) (by decide) (by decide)
  refine step_bind hc68 (memset_small_store_f hprog hcEq hdstLim 0x68 _ .Q64 0x1f#64 (.reg .rax) cur12 31 hrdi10 hrsi10 hrax10
    (by decide) (by decide) (by decide) rfl rfl hcur12L (by change 31 + 8 ≤ n; omega)) (by sep_perm) ?_
  refine step_bind hc6c (memset_small_store_f hprog hcEq hdstLim 0x6c _ .Q64 0x27#64 (.reg .rax) b13 39 hrdi10 hrsi10 hrax10
    (by decide) (by decide) (by decide) rfl rfl hb13L (by change 39 + 8 ≤ n; omega)) (by sep_perm) ?_
  refine step_bind hc70 (memset_small_store_f hprog hcEq hdstLim 0x70 _ .Q64 0x2f#64 (.reg .rax) b14 47 hrdi10 hrsi10 hrax10
    (by decide) (by decide) (by decide) rfl rfl hb14L (by change 47 + 8 ≤ n; omega)) (by sep_perm) ?_
  refine step_bind hc74 (memset_small_store_f hprog hcEq hdstLim 0x74 _ .Q64 0x37#64 (.reg .rax) b15 55 hrdi10 hrsi10 hrax10
    (by decide) (by decide) (by decide) rfl rfl hb15L (by change 55 + 8 ≤ n; omega)) (by sep_perm) ?_
  exact X86.Reaches.mono_pre (by sep_perm)
    (memset_small_tier6_hi hprog hreal hdf hcEq hdstLim hn62 hnLe hb16L hf16 hrdi10 hrsi10 hrdx10 hrax10 hrsp10 hdf10 hcal10)

/-- Small `memset` Tier 5 (`30 < n ≤ 126`) starting at `base + 0x51`. -/
private theorem memset_small_tier5 {cfg : RunCfg} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {dst retAddr : BitVec 64} {c : BitVec 8} {n cap : Nat} {rb rb9 : X86Regs} {cur8 : List (BitVec 8)}
    (hprog : cfg.prog = X86.Program.pureMem)
    (hreal : codeAtomRealizesSlice memsetAtom pl slice = true)
    (hdf : rb.rflags.df = false)
    (hcEq : (rb.readReg64 .rsi).truncate 8 = c)
    (hdstLim : dst.toNat + n ≤ 2 ^ 64)
    (hn30 : 30 < n) (hnLe : n ≤ 126)
    (hcur8L : cur8.length = n) (hf8' : Filled cur8 15 (n - 15) c)
    (hrdi9 : rb9.readReg64 .rdi = dst) (hrsi9 : rb9.readReg64 .rsi = rb.readReg64 .rsi)
    (hrdx9 : rb9.readReg64 .rdx = BitVec.ofNat 64 n) (hrax9 : rb9.readReg64 .rax = broadcastByte64 c)
    (hrsp9 : rb9.readReg64 .rsp = rb.readReg64 .rsp) (hdf9 : rb9.rflags.df = false)
    (hcal9 : ∀ r ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List Reg64), rb9.readReg64 r = rb.readReg64 r) :
    let base := pl.atomAddr memsetAtomId
    let rsp := rb.readReg64 .rsp
    X86.Reaches cfg (base + 0x51#64)
      (X86.codeAt base slice ∗ X86.regsOwn rb9 ∗ X86.retSlot rsp retAddr ∗
        X86.stackBytes rsp cap ∗ X86.ptsTo dst .full cur8)
      (fun pc' => ⌜pc' = retAddr⌝ ∗
        ∃ₛ rbOut : X86Regs,
          ⌜SysvPreserved sysv6Cc rb rbOut⌝ ∗
          X86.regsOwn rbOut ∗ X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗
          ⌜readCallConvRets sysv6Cc rbOut = [.int .w64 dst]⌝ ∗
          X86.ptsTo dst .full (List.replicate n c)) := by
  intro base rsp
  have hno := memset_hno hreal
  let b9 := overwriteBytes cur8 15 8 c
  let b10 := overwriteBytes b9 23 8 c
  let b11 := overwriteBytes b10 (n - 31) 8 c
  let b12 := overwriteBytes b11 (n - 23) 8 c
  have hb9L : b9.length = n := by rw [overwriteBytes_length (by rw [hcur8L]; omega), hcur8L]
  have hb10L : b10.length = n := by rw [overwriteBytes_length (by rw [hb9L]; omega), hb9L]
  have hb11L : b11.length = n := by rw [overwriteBytes_length (by rw [hb10L]; omega), hb10L]
  have hb12L : b12.length = n := by rw [overwriteBytes_length (by rw [hb11L]; omega), hb11L]
  have hf12 : Filled b12 31 (n - 31) c := by
    have h1 := filled_overwrite_lo hf8' (off := 15) (len := 8) (by omega) (by rw [hcur8L]; omega)
    have h2 := filled_overwrite_lo h1 (off := 23) (len := 8) (by decide) (by rw [hb9L]; omega)
    have h31 : Nat.max (Nat.max 15 (15 + 8)) (23 + 8) = 31 := rfl
    rw [h31] at h2
    intro i hi' hcond
    rw [overwriteBytes_getElem (by rw [hb11L]; omega)]
    by_cases hA : n - 23 ≤ i ∧ i < n - 23 + 8
    · simp [hA]
    · simp only [hA, ↓reduceIte]
      rw [overwriteBytes_getElem (by rw [hb10L]; omega)]
      by_cases hB : n - 31 ≤ i ∧ i < n - 31 + 8
      · simp [hB]
      · simp only [hB, ↓reduceIte]
        refine h2 i (by rw [hb10L]; rw [hb12L] at hi'; exact hi') ?_
        rcases hcond with h | h
        · left; exact h
        · right; omega
  have hc51 := hno 0x51 4 [0x48#8, 0x89#8, 0x47#8, 0x0f#8] (by decide) (by decide) (by decide)
  have hc55 := hno 0x55 4 [0x48#8, 0x89#8, 0x47#8, 0x17#8] (by decide) (by decide) (by decide)
  have hc59 := hno 0x59 5 [0x48#8, 0x89#8, 0x44#8, 0x17#8, 0xe1#8] (by decide) (by decide) (by decide)
  have hc5e := hno 0x5e 5 [0x48#8, 0x89#8, 0x44#8, 0x17#8, 0xe9#8] (by decide) (by decide) (by decide)
  refine step_bind hc51 (memset_small_store_f hprog hcEq hdstLim 0x51 _ .Q64 0xf#64 (.reg .rax) cur8 15 hrdi9 hrsi9 hrax9
    (by decide) (by decide) (by decide) rfl rfl hcur8L (by change 15 + 8 ≤ n; omega)) (by sep_perm) ?_
  refine step_bind hc55 (memset_small_store_f hprog hcEq hdstLim 0x55 _ .Q64 0x17#64 (.reg .rax) b9 23 hrdi9 hrsi9 hrax9
    (by decide) (by decide) (by decide) rfl rfl hb9L (by change 23 + 8 ≤ n; omega)) (by sep_perm) ?_
  refine step_bind hc59 (memset_small_store_b hprog hcEq hdstLim hnLe 0x59 _ .Q64 0xffffffffffffffe1#64 (.reg .rax) b10 31 hrdi9 hrsi9 hrdx9 hrax9
    (by decide) (by decide) (by decide) (by decide) rfl hb10L (by omega) (by decide)) (by sep_perm) ?_
  refine step_bind hc5e (memset_small_store_b hprog hcEq hdstLim hnLe 0x5e _ .Q64 0xffffffffffffffe9#64 (.reg .rax) b11 23 hrdi9 hrsi9 hrdx9 hrax9
    (by decide) (by decide) (by decide) (by decide) rfl hb11L (by omega) (by decide)) (by sep_perm) ?_
  refine X86.Reaches.mono_pre (by sep_perm)
    (memset_small_cmp_jbe hprog hreal hdf hnLe 0x63 0x66 [0x83#8, 0xfa#8, 0x3e#8] [0x76#8, 0x24#8] 0x3e 0x24#64 b12 31 (n - 31)
      hrdi9 hrsi9 hrdx9 hrax9 hrsp9 hdf9 hcal9
      (hno 0x63 3 _ (by decide) (by decide) (by decide))
      (hno 0x66 2 _ (by decide) (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hb12L hf12 (fun h => by omega) fun rb10 cur12 hn62 hcur12L hf12' hrdi10 hrsi10 hrdx10 hrax10 hrsp10 hdf10 hcal10 =>
      memset_small_tier6 hprog hreal hdf hcEq hdstLim hn62 hnLe hcur12L hf12' hrdi10 hrsi10 hrdx10 hrax10 hrsp10 hdf10 hcal10)

/-- Small `memset` Tiers 3 & 4 (`6 < n ≤ 126`) starting at `base + 0x37`. -/
private theorem memset_small_tier34 {cfg : RunCfg} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {dst retAddr : BitVec 64} {c : BitVec 8} {n cap : Nat} {rb rb7 : X86Regs} {cur4 : List (BitVec 8)}
    (hprog : cfg.prog = X86.Program.pureMem)
    (hreal : codeAtomRealizesSlice memsetAtom pl slice = true)
    (hdf : rb.rflags.df = false)
    (hcEq : (rb.readReg64 .rsi).truncate 8 = c)
    (hdstLim : dst.toNat + n ≤ 2 ^ 64)
    (hn6 : 6 < n) (hnLe : n ≤ 126)
    (hcur4L : cur4.length = n) (hf4' : Filled cur4 3 (n - 3) c)
    (hrdi7 : rb7.readReg64 .rdi = dst) (hrsi7 : rb7.readReg64 .rsi = rb.readReg64 .rsi)
    (hrdx7 : rb7.readReg64 .rdx = BitVec.ofNat 64 n) (hrax7 : rb7.readReg64 .rax = broadcastByte64 c)
    (hrsp7 : rb7.readReg64 .rsp = rb.readReg64 .rsp) (hdf7 : rb7.rflags.df = false)
    (hcal7 : ∀ r ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List Reg64), rb7.readReg64 r = rb.readReg64 r) :
    let base := pl.atomAddr memsetAtomId
    let rsp := rb.readReg64 .rsp
    X86.Reaches cfg (base + 0x37#64)
      (X86.codeAt base slice ∗ X86.regsOwn rb7 ∗ X86.retSlot rsp retAddr ∗
        X86.stackBytes rsp cap ∗ X86.ptsTo dst .full cur4)
      (fun pc' => ⌜pc' = retAddr⌝ ∗
        ∃ₛ rbOut : X86Regs,
          ⌜SysvPreserved sysv6Cc rb rbOut⌝ ∗
          X86.regsOwn rbOut ∗ X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗
          ⌜readCallConvRets sysv6Cc rbOut = [.int .w64 dst]⌝ ∗
          X86.ptsTo dst .full (List.replicate n c)) := by
  intro base rsp
  have hno := memset_hno hreal
  -- Tier 3 (`n ≥ 7`): `37` (4B front @3), `3a` (4B back @n-7), `3e..41` (`cmp $0xe, %edx; jbe 8c`)
  let b5 := overwriteBytes cur4 3 4 c
  let b6 := overwriteBytes b5 (n - 7) 4 c
  have hb5L : b5.length = n := by rw [overwriteBytes_length (by rw [hcur4L]; omega), hcur4L]
  have hb6L : b6.length = n := by rw [overwriteBytes_length (by rw [hb5L]; omega), hb5L]
  have hf6 : Filled b6 7 (n - 7) c := by
    have h1 := filled_overwrite_lo hf4' (off := 3) (len := 4) (by omega) (by rw [hcur4L]; omega)
    have h2 := filled_overwrite_hi h1 (off := n - 7) (len := 4) (by omega) (by rw [hb5L]; omega)
    simpa [b5, b6, Nat.max_eq_right (by omega : 3 ≤ 7), Nat.min_eq_right (by omega : n - 7 ≤ n - 3)] using h2
  have hc37 := hno 0x37 3 [0x89#8, 0x47#8, 0x03#8] (by decide) (by decide) (by decide)
  have hc3a := hno 0x3a 4 [0x89#8, 0x44#8, 0x17#8, 0xf9#8] (by decide) (by decide) (by decide)
  refine step_bind hc37 (memset_small_store_f hprog hcEq hdstLim 0x37 _ .D32 3#64 (.reg .rax) cur4 3 hrdi7 hrsi7 hrax7
    (by decide) (by decide) (by decide) rfl rfl hcur4L (by change 3 + 4 ≤ n; omega)) (by sep_perm) ?_
  refine step_bind hc3a (memset_small_store_b hprog hcEq hdstLim hnLe 0x3a _ .D32 0xfffffffffffffff9#64 (.reg .rax) b5 7 hrdi7 hrsi7 hrdx7 hrax7
    (by decide) (by decide) (by decide) (by decide) rfl hb5L (by omega) (by decide)) (by sep_perm) ?_
  refine X86.Reaches.mono_pre (by sep_perm)
    (memset_small_cmp_jbe hprog hreal hdf hnLe 0x3e 0x41 [0x83#8, 0xfa#8, 0x0e#8] [0x76#8, 0x49#8] 0xe 0x49#64 b6 7 (n - 7)
      hrdi7 hrsi7 hrdx7 hrax7 hrsp7 hdf7 hcal7
      (hno 0x3e 3 _ (by decide) (by decide) (by decide))
      (hno 0x41 2 _ (by decide) (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hb6L hf6 (fun h => by omega) fun rb8 cur6 hn14 hcur6L hf6' hrdi8 hrsi8 hrdx8 hrax8 hrsp8 hdf8 hcal8 => ?_)
  -- Tier 4 (`n ≥ 15`): `43` (8B front @7), `47` (8B back @n-15), `4c..4f` (`cmp $0x1e, %edx; jbe 8c`)
  let b7 := overwriteBytes cur6 7 8 c
  let b8 := overwriteBytes b7 (n - 15) 8 c
  have hb7L : b7.length = n := by rw [overwriteBytes_length (by rw [hcur6L]; omega), hcur6L]
  have hb8L : b8.length = n := by rw [overwriteBytes_length (by rw [hb7L]; omega), hb7L]
  have hf8 : Filled b8 15 (n - 15) c := by
    have h1 := filled_overwrite_lo hf6' (off := 7) (len := 8) (by omega) (by rw [hcur6L]; omega)
    have h2 := filled_overwrite_hi h1 (off := n - 15) (len := 8) (by omega) (by rw [hb7L]; omega)
    simpa [b7, b8, Nat.max_eq_right (by omega : 7 ≤ 15), Nat.min_eq_right (by omega : n - 15 ≤ n - 7)] using h2
  have hc43 := hno 0x43 4 [0x48#8, 0x89#8, 0x47#8, 0x07#8] (by decide) (by decide) (by decide)
  have hc47 := hno 0x47 5 [0x48#8, 0x89#8, 0x44#8, 0x17#8, 0xf1#8] (by decide) (by decide) (by decide)
  refine step_bind hc43 (memset_small_store_f hprog hcEq hdstLim 0x43 _ .Q64 7#64 (.reg .rax) cur6 7 hrdi8 hrsi8 hrax8
    (by decide) (by decide) (by decide) rfl rfl hcur6L (by change 7 + 8 ≤ n; omega)) (by sep_perm) ?_
  refine step_bind hc47 (memset_small_store_b hprog hcEq hdstLim hnLe 0x47 _ .Q64 0xfffffffffffffff1#64 (.reg .rax) b7 15 hrdi8 hrsi8 hrdx8 hrax8
    (by decide) (by decide) (by decide) (by decide) rfl hb7L (by omega) (by decide)) (by sep_perm) ?_
  refine X86.Reaches.mono_pre (by sep_perm)
    (memset_small_cmp_jbe hprog hreal hdf hnLe 0x4c 0x4f [0x83#8, 0xfa#8, 0x1e#8] [0x76#8, 0x3b#8] 0x1e 0x3b#64 b8 15 (n - 15)
      hrdi8 hrsi8 hrdx8 hrax8 hrsp8 hdf8 hcal8
      (hno 0x4c 3 _ (by decide) (by decide) (by decide))
      (hno 0x4f 2 _ (by decide) (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hb8L hf8 (fun h => by omega) fun rb9 cur8 hn30 hcur8L hf8' hrdi9 hrsi9 hrdx9 hrax9 hrsp9 hdf9 hcal9 =>
      memset_small_tier5 hprog hreal hdf hcEq hdstLim hn30 hnLe hcur8L hf8' hrdi9 hrsi9 hrdx9 hrax9 hrsp9 hdf9 hcal9)

/-- Small `memset` path (`n ≤ 126`) starting at `base + 0x18`. -/
private theorem memset_small_path {cfg : RunCfg} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {dst retAddr : BitVec 64} {c : BitVec 8} {oldBs : List (BitVec 8)} {cap : Nat} {rb rb4 : X86Regs}
    (hprog : cfg.prog = X86.Program.pureMem)
    (hreal : codeAtomRealizesSlice memsetAtom pl slice = true)
    (hdf : rb.rflags.df = false)
    (hcEq : (rb.readReg64 .rsi).truncate 8 = c)
    (hlenEq : (rb.readReg64 .rdx).toNat = oldBs.length)
    (hdstLim : dst.toNat + oldBs.length ≤ 2 ^ 64)
    (hnLe : oldBs.length ≤ 126)
    (hrdi3 : rb4.readReg64 .rdi = dst) (hrsi3 : rb4.readReg64 .rsi = rb.readReg64 .rsi)
    (hrdx3 : rb4.readReg64 .rdx = rb.readReg64 .rdx) (hrax3 : rb4.readReg64 .rax = broadcastByte64 c)
    (hrsp3 : rb4.readReg64 .rsp = rb.readReg64 .rsp) (hdf4 : rb4.rflags.df = false)
    (hcal3 : ∀ r ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List Reg64), rb4.readReg64 r = rb.readReg64 r) :
    let base := pl.atomAddr memsetAtomId
    let rsp := rb.readReg64 .rsp
    let n := oldBs.length
    X86.Reaches cfg (base + 0x18#64)
      (X86.codeAt base slice ∗ X86.regsOwn rb4 ∗ X86.retSlot rsp retAddr ∗
        X86.stackBytes rsp cap ∗ X86.ptsTo dst .full oldBs)
      (fun pc' => ⌜pc' = retAddr⌝ ∗
        ∃ₛ rbOut : X86Regs,
          ⌜SysvPreserved sysv6Cc rb rbOut⌝ ∗
          X86.regsOwn rbOut ∗ X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗
          ⌜readCallConvRets sysv6Cc rbOut = [.int .w64 dst]⌝ ∗
          X86.ptsTo dst .full (List.replicate n c)) := by
  intro base rsp n
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  have hno := memset_hno hreal
  have hc18 := hno 0x18 2 [0x85#8, 0xd2#8] (by decide) (by decide) (by decide)
  have hc1a := hno 0x1a 2 [0x74#8, 0x70#8] (by decide) (by decide) (by decide)
  have hs18 := step_test_reg32_self (cfg := cfg) (pc := base + 0x18#64) (bs := [0x85#8, 0xd2#8])
    (r := .rdx) (rb := rb4) (hext _) (by decide) (by decide) (by decide)
  refine step_bind_exists_pure hc18 (by simpa [bv64_add_ofNat] using hs18) (by sep_perm)
    fun rb5 hag5 => ?_
  have hreg5 : ∀ r, rb5.readReg64 r = rb4.readReg64 r := fun r => agreeExcept_af_regs hag5 r
  have hdf5 : rb5.rflags.df = false := by
    have h := agreeExcept_af_df hag5
    change rb5.rflags.df = (computeLogicFlags .D32 _ rb4.rflags.df).1.df at h
    unfold computeLogicFlags at h; exact h.trans hdf4
  have hrdxOf : rb.readReg64 .rdx = BitVec.ofNat 64 n := by
    apply BitVec.eq_of_toNat_eq; rw [hlenEq]; simp only [BitVec.toNat_ofNat]; omega
  have hcal5 : ∀ r ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List Reg64), rb5.readReg64 r = rb.readReg64 r :=
    fun r hr => (hreg5 r).trans (hcal3 r hr)
  -- 1a: je 8c
  by_cases hn0 : n = 0
  · have hje : evalCond .e rb5.rflags = true := by
      have hzf : rb5.rflags.zf = true := by
        rw [agreeExcept_af_zf hag5]; dsimp only [X86Regs.setRFlags]
        have h0 : rb4.readReg64 .rdx = 0#64 := by rw [hrdx3, hrdxOf, hn0]
        rw [h0]; rfl
      simp [evalCond, hzf]
    have hs1a : X86.Reaches cfg (base + 0x1a#64)
        (X86.codeAt (base + 0x1a#64) [0x74#8, 0x70#8] ∗ X86.regsOwn rb5)
        (fun pc' => ⌜pc' = base + 0x8c#64⌝ ∗ X86.regsOwn rb5) := by
      have h := step_jcc_rel (cfg := cfg) (pc := base + 0x1a#64) (disp := 0x70#64)
        (bs := [0x74#8, 0x70#8]) (cc := .e) (rb := rb5) (hext _) (by decide) (by decide) (by decide)
      simpa [hje, bv64_add_ofNat] using h
    refine step_bind hc1a hs1a (by sep_perm) ?_
    have hold0 : oldBs = List.replicate n c := by
      rw [List.eq_nil_of_length_eq_zero hn0, hn0]; rfl
    refine X86.Reaches.mono_pre
      (by rw [show X86.ptsTo dst .full oldBs = X86.ptsTo dst .full (List.replicate n c) from
        congrArg (X86.ptsTo dst .full) hold0]; sep_perm)
      (memset_ret_8c hprog hreal hdf ((hreg5 .rdi).trans hrdi3) ((hreg5 .rsp).trans hrsp3) hdf5 hcal5)
  · have hje : evalCond .e rb5.rflags = false := by
      have hzf : rb5.rflags.zf = false := by
        rw [agreeExcept_af_zf hag5]; dsimp only [X86Regs.setRFlags]
        have hnz : ((rb4.readReg64 .rdx).truncate 32).zeroExtend 64 &&& opSizeMask .D32 ≠ 0#64 := by
          intro h0
          have h1 : ((rb4.readReg64 .rdx).truncate 32).zeroExtend 64 = BitVec.ofNat 64 n := by
            rw [hrdx3, hrdxOf]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
          rw [h1] at h0
          have hm : (BitVec.ofNat 64 n &&& opSizeMask .D32) = BitVec.ofNat 64 n := by
            apply BitVec.eq_of_getLsbD_eq; intro i hi
            have hmask : ∀ k : Fin 64, (opSizeMask .D32).getLsbD k.val = decide (k.val < 32) := by decide +kernel
            simp only [BitVec.getLsbD_and, hmask ⟨i, hi⟩]
            by_cases h32 : i < 32
            · simp [h32]
            · simp only [h32, decide_false, Bool.and_false]
              rw [BitVec.getLsbD_ofNat]
              have hp : 2 ^ 32 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
              have hn32 : n < 2 ^ 32 := by omega
              simp only [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hn32 hp), Bool.and_false]
          rw [hm] at h0; have ht2 := congrArg BitVec.toNat h0; simp only [BitVec.toNat_ofNat] at ht2; omega
        simp [computeLogicFlags, hnz]
      simp [evalCond, hzf]
    have hs1a : X86.Reaches cfg (base + 0x1a#64)
        (X86.codeAt (base + 0x1a#64) [0x74#8, 0x70#8] ∗ X86.regsOwn rb5)
        (fun pc' => ⌜pc' = base + 0x1c#64⌝ ∗ X86.regsOwn rb5) := by
      have h := step_jcc_rel (cfg := cfg) (pc := base + 0x1a#64) (disp := 0x70#64)
        (bs := [0x74#8, 0x70#8]) (cc := .e) (rb := rb5) (hext _) (by decide) (by decide) (by decide)
      simpa [hje, bv64_add_ofNat] using h
    refine step_bind hc1a hs1a (by sep_perm) ?_
    have hrdi5 : rb5.readReg64 .rdi = dst := (hreg5 .rdi).trans hrdi3
    have hrsi5 : rb5.readReg64 .rsi = rb.readReg64 .rsi := (hreg5 .rsi).trans hrsi3
    have hrdx5 : rb5.readReg64 .rdx = BitVec.ofNat 64 n := ((hreg5 .rdx).trans hrdx3).trans hrdxOf
    have hrax5 : rb5.readReg64 .rax = broadcastByte64 c := (hreg5 .rax).trans hrax3
    have hrsp5 : rb5.readReg64 .rsp = rsp := (hreg5 .rsp).trans hrsp3
    -- Tier 1 (`n ≥ 1`): `1c` (1B front), `1f` (1B back), `24..27` (`cmp $2, %edx; jbe 8c`)
    let b1 := overwriteBytes oldBs 0 1 c
    let b2 := overwriteBytes b1 (n - 1) 1 c
    have hb1L : b1.length = n := overwriteBytes_length (by change 0 + 1 ≤ n; omega)
    have hb2L : b2.length = n := by rw [overwriteBytes_length (by rw [hb1L]; omega), hb1L]
    have hf2 : Filled b2 1 (n - 1) c := by
      have h1 := filled_overwrite_lo (filled_init oldBs c) (off := 0) (len := 1) (by omega) (by change 0 + 1 ≤ n; omega)
      have h2 := filled_overwrite_hi h1 (off := n - 1) (len := 1) (by omega) (by rw [hb1L]; omega)
      simpa [b1, b2, n, Nat.max_eq_right (by omega : 0 ≤ 1), Nat.min_eq_right (by omega : n - 1 ≤ n)] using h2
    have hc1c := hno 0x1c 3 [0x40#8, 0x88#8, 0x37#8] (by decide) (by decide) (by decide)
    have hc1f := hno 0x1f 5 [0x40#8, 0x88#8, 0x74#8, 0x17#8, 0xff#8] (by decide) (by decide) (by decide)
    refine step_bind hc1c (memset_small_store_f hprog hcEq hdstLim 0x1c _ .B8 0#64 (.reg8 .sil) oldBs 0 hrdi5 hrsi5 hrax5
      (by decide) (by decide) (by decide) rfl rfl rfl (by change 0 + 1 ≤ n; omega)) (by sep_perm) ?_
    refine step_bind hc1f (memset_small_store_b hprog hcEq hdstLim hnLe 0x1f _ .B8 0xffffffffffffffff#64 (.reg8 .sil) b1 1 hrdi5 hrsi5 hrdx5 hrax5
      (by decide) (by decide) (by decide) (by decide) rfl hb1L (by omega) (by decide)) (by sep_perm) ?_
    refine X86.Reaches.mono_pre (by sep_perm)
      (memset_small_cmp_jbe hprog hreal hdf hnLe 0x24 0x27 [0x83#8, 0xfa#8, 0x02#8] [0x76#8, 0x63#8] 2 0x63#64 b2 1 (n - 1)
        hrdi5 hrsi5 hrdx5 hrax5 hrsp5 hdf5 hcal5
        (hno 0x24 3 _ (by decide) (by decide) (by decide))
        (hno 0x27 2 _ (by decide) (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        hb2L hf2 (fun h => by omega) fun rb6 cur2 hn2 hcur2L hf2' hrdi6 hrsi6 hrdx6 hrax6 hrsp6 hdf6 hcal6 => ?_)
    -- Tier 2 (`n ≥ 3`): `29` (2B front @1), `2d` (2B back @n-3), `32..35` (`cmp $6, %edx; jbe 8c`)
    let b3 := overwriteBytes cur2 1 2 c
    let b4 := overwriteBytes b3 (n - 3) 2 c
    have hb3L : b3.length = n := by rw [overwriteBytes_length (by rw [hcur2L]; omega), hcur2L]
    have hb4L : b4.length = n := by rw [overwriteBytes_length (by rw [hb3L]; omega), hb3L]
    have hf4 : Filled b4 3 (n - 3) c := by
      have h1 := filled_overwrite_lo hf2' (off := 1) (len := 2) (by omega) (by rw [hcur2L]; omega)
      have h2 := filled_overwrite_hi h1 (off := n - 3) (len := 2) (by omega) (by rw [hb3L]; omega)
      simpa [b3, b4, Nat.max_eq_right (by omega : 1 ≤ 3), Nat.min_eq_right (by omega : n - 3 ≤ n - 1)] using h2
    have hc29 := hno 0x29 4 [0x66#8, 0x89#8, 0x47#8, 0x01#8] (by decide) (by decide) (by decide)
    have hc2d := hno 0x2d 5 [0x66#8, 0x89#8, 0x44#8, 0x17#8, 0xfd#8] (by decide) (by decide) (by decide)
    refine step_bind hc29 (memset_small_store_f hprog hcEq hdstLim 0x29 _ .W16 1#64 (.reg .rax) cur2 1 hrdi6 hrsi6 hrax6
      (by decide) (by decide) (by decide) rfl rfl hcur2L (by change 1 + 2 ≤ n; omega)) (by sep_perm) ?_
    refine step_bind hc2d (memset_small_store_b hprog hcEq hdstLim hnLe 0x2d _ .W16 0xfffffffffffffffd#64 (.reg .rax) b3 3 hrdi6 hrsi6 hrdx6 hrax6
      (by decide) (by decide) (by decide) (by decide) rfl hb3L (by omega) (by decide)) (by sep_perm) ?_
    refine X86.Reaches.mono_pre (by sep_perm)
      (memset_small_cmp_jbe hprog hreal hdf hnLe 0x32 0x35 [0x83#8, 0xfa#8, 0x06#8] [0x76#8, 0x55#8] 6 0x55#64 b4 3 (n - 3)
        hrdi6 hrsi6 hrdx6 hrax6 hrsp6 hdf6 hcal6
        (hno 0x32 3 _ (by decide) (by decide) (by decide))
        (hno 0x35 2 _ (by decide) (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        hb4L hf4 (fun h => by omega) fun rb7 cur4 hn6 hcur4L hf4' hrdi7 hrsi7 hrdx7 hrax7 hrsp7 hdf7 hcal7 =>
        memset_small_tier34 hprog hreal hdf hcEq hdstLim hn6 hnLe hcur4L hf4' hrdi7 hrsi7 hrdx7 hrax7 hrsp7 hdf7 hcal7)

public section

/-- Verified `memset(dst, c, n)` (`memsetAtom`): writes `n` copies of `c` into `dst` and returns `dst`. -/
theorem memset_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement}
    (dst : BitVec 64) (c : BitVec 8) (oldBs : List (BitVec 8))
    (hprog : cfg.prog = X86.Program.pureMem) :
    FnSpecAt cfg (pl.atomAddr memsetAtomId) (CodeAtomLoaded memsetAtom pl)
      (memsetFnSpec dst c oldBs) := by
  intro rb retAddr cap _ hdf _
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  let base := pl.atomAddr memsetAtomId
  let rsp := rb.readReg64 .rsp
  let n := oldBs.length
  dsimp only [memsetFnSpec]
  rw [readCallConvArgs_sysv6]; dsimp only []
  rw [← X86.sepConj_assoc, ← X86.sepConj_assoc, ← X86.sepConj_assoc, ← X86.sepConj_assoc, ← X86.sepConj_assoc]
  refine reaches_pure_mid fun ⟨hdstEq, hcEq, hlenEq, hdstLim⟩ => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (CodeAtomLoaded memsetAtom pl ∗ _)) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  have hidEq : X86.codeAt (pl.atomAddr memsetAtom.id) slice = X86.codeAt base slice := rfl
  refine X86.Reaches.mono_pre (by
      rw [hidEq]
      exact X86.Entails.trans
        (by sep_perm :
          _ ⊢ ((X86.codeAt base slice ∗ X86.regsOwn rb ∗ X86.retSlot rsp retAddr ∗
                X86.stackBytes rsp cap ∗ X86.ptsTo dst .full oldBs) ∗
               (tlsRes none ∗ x86V4Arch.ditInv .erased)))
        (X86.sepConj_elim_left _ _)) ?_
  have hno := memset_hno hreal
  have hc00 : X86.codeAt base slice ⊢ X86.codeAt base [0x48#8, 0x0f#8, 0xb6#8, 0xc6#8] := by
    have h := hno 0 4 [0x48#8, 0x0f#8, 0xb6#8, 0xc6#8] (by decide) (by decide) (by decide)
    rw [BitVec.add_zero] at h; exact h
  have hc04 := hno 4 10 [0x49#8, 0xb8#8, 0x01#8, 0x01#8, 0x01#8, 0x01#8, 0x01#8, 0x01#8, 0x01#8, 0x01#8]
    (by decide) (by decide) (by decide)
  have hc0e := hno 0xe 4 [0x49#8, 0x0f#8, 0xaf#8, 0xc0#8] (by decide) (by decide) (by decide)
  have hc12 := hno 0x12 4 [0x48#8, 0x83#8, 0xfa#8, 0x7e#8] (by decide) (by decide) (by decide)
  have hc16 := hno 0x16 2 [0x77#8, 0x78#8] (by decide) (by decide) (by decide)
  -- 00: movzbq %sil, %rax
  let rb1 := rb.writeReg64 .rax (c.zeroExtend 64)
  have hs00 : X86.Reaches cfg base
      (X86.codeAt base [0x48#8, 0x0f#8, 0xb6#8, 0xc6#8] ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = base + 4#64⌝ ∗ X86.regsOwn rb1) := by
    have h := step_movzx_reg64_reg8low (cfg := cfg) (pc := base)
      (bs := [0x48#8, 0x0f#8, 0xb6#8, 0xc6#8]) (dst := .rax) (src := .rsi) (rb := rb)
      (hext _) (by decide) (by decide) (by decide)
    rw [hcEq] at h; simpa [rb1] using h
  refine step_bind hc00 hs00 (by sep_perm) ?_
  -- 04: movabs $0x0101010101010101, %r8
  let rb2 := rb1.writeReg64 .r8 0x0101010101010101#64
  have hs04 := step_movabs_reg64_imm (cfg := cfg) (pc := base + 4#64)
    (imm := 0x0101010101010101#64)
    (bs := [0x49#8, 0xb8#8, 0x01#8, 0x01#8, 0x01#8, 0x01#8, 0x01#8, 0x01#8, 0x01#8, 0x01#8])
    (dst := .r8) (rb := rb1) (hext _) (by decide) (by decide) (by decide)
  refine step_bind hc04 (by simpa [rb2, bv64_add_ofNat] using hs04) (by sep_perm) ?_
  -- 0e: imul %r8, %rax
  have hs0e := step_imul2_reg (cfg := cfg) (pc := base + 0xe#64)
    (bs := [0x49#8, 0x0f#8, 0xaf#8, 0xc0#8]) (sz := .Q64) (dst := .rax) (src := .r8) (rb := rb2)
    (hext _) (by decide) (by decide) (by decide)
  refine step_bind_exists_pure hc0e (by simpa [bv64_add_ofNat] using hs0e) (by sep_perm)
    fun rb3 hag3 => ?_
  have hrax3 : rb3.readReg64 .rax = broadcastByte64 c := by
    have h := (hag3.1 .rax (by decide)).symm
    change rb3.readReg64 .rax =
      (BitVec.ofInt 64 (sInt .Q64 (c.zeroExtend 64) * sInt .Q64 0x0101010101010101#64) &&& opSizeMask .Q64) at h
    exact h.trans (imul_broadcast_eq c)
  have hrdi3 : rb3.readReg64 .rdi = dst := (hag3.1 .rdi (by decide)).symm.trans hdstEq
  have hrsi3 : rb3.readReg64 .rsi = rb.readReg64 .rsi := (hag3.1 .rsi (by decide)).symm
  have hrdx3 : rb3.readReg64 .rdx = rb.readReg64 .rdx := (hag3.1 .rdx (by decide)).symm
  have hrsp3 : rb3.readReg64 .rsp = rsp := (hag3.1 .rsp (by decide)).symm
  have hdf3 : rb3.rflags.df = false := hag3.2.2.1.2.2.2.2.2.2.symm.trans hdf
  have hcal3 : ∀ r ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List Reg64), rb3.readReg64 r = rb.readReg64 r := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hag3.1 .rbx (by decide)).symm
    · exact (hag3.1 .rbp (by decide)).symm
    · exact (hag3.1 .r12 (by decide)).symm
    · exact (hag3.1 .r13 (by decide)).symm
    · exact (hag3.1 .r14 (by decide)).symm
    · exact (hag3.1 .r15 (by decide)).symm
  -- 12: cmp $0x7e, %rdx
  let rf4 := (computeSub .Q64 (rb3.readReg64 .rdx) 0x7e#64 false rb3.rflags.df).2
  let rb4 := rb3.setRFlags rf4
  have hs12 : X86.Reaches cfg (base + 0x12#64)
      (X86.codeAt (base + 0x12#64) [0x48#8, 0x83#8, 0xfa#8, 0x7e#8] ∗ X86.regsOwn rb3)
      (fun pc' => ⌜pc' = base + 0x16#64⌝ ∗ X86.regsOwn rb4) := by
    have h := step_cmp_reg64_imm (cfg := cfg) (pc := base + 0x12#64) (imm := 0x7e#64)
      (bs := [0x48#8, 0x83#8, 0xfa#8, 0x7e#8]) (r := .rdx) (rb := rb3)
      (hext _) (by decide) (by decide) (by decide)
    simpa [rb4, rf4, bv64_add_ofNat] using h
  refine step_bind hc12 hs12 (by sep_perm) ?_
  have hdf4 : rb4.rflags.df = false := by dsimp only [rb4, rf4, computeSub]; exact hdf3
  -- 16: ja 90
  by_cases hgt : 126 < n
  · have hja : evalCond .a rb4.rflags = true := by
      dsimp only [rb4, rf4, X86Regs.setRFlags]; rw [evalCond_ja_subFlags]
      exact decide_eq_true (by rw [BitVec.lt_def, hrdx3, hlenEq]; simp only [BitVec.toNat_ofNat]; omega)
    have hs16 : X86.Reaches cfg (base + 0x16#64)
        (X86.codeAt (base + 0x16#64) [0x77#8, 0x78#8] ∗ X86.regsOwn rb4)
        (fun pc' => ⌜pc' = base + 0x90#64⌝ ∗ X86.regsOwn rb4) := by
      have h := step_jcc_rel (cfg := cfg) (pc := base + 0x16#64) (disp := 0x78#64)
        (bs := [0x77#8, 0x78#8]) (cc := .a) (rb := rb4) (hext _) (by decide) (by decide) (by decide)
      simpa [hja, bv64_add_ofNat] using h
    refine step_bind hc16 hs16 (by sep_perm) ?_
    exact X86.Reaches.mono_pre (by sep_perm)
      (memset_large_path (rb4 := rb4) hprog hreal hdf hlenEq hdstLim hgt hrdi3 hrdx3 hrax3 hrsp3 hdf4 hcal3)
  · have hja : evalCond .a rb4.rflags = false := by
      dsimp only [rb4, rf4, X86Regs.setRFlags]; rw [evalCond_ja_subFlags]
      exact decide_eq_false (by rw [BitVec.lt_def, hrdx3, hlenEq]; simp only [BitVec.toNat_ofNat]; omega)
    have hs16 : X86.Reaches cfg (base + 0x16#64)
        (X86.codeAt (base + 0x16#64) [0x77#8, 0x78#8] ∗ X86.regsOwn rb4)
        (fun pc' => ⌜pc' = base + 0x18#64⌝ ∗ X86.regsOwn rb4) := by
      have h := step_jcc_rel (cfg := cfg) (pc := base + 0x16#64) (disp := 0x78#64)
        (bs := [0x77#8, 0x78#8]) (cc := .a) (rb := rb4) (hext _) (by decide) (by decide) (by decide)
      simpa [hja, bv64_add_ofNat] using h
    refine step_bind hc16 hs16 (by sep_perm) ?_
    exact X86.Reaches.mono_pre (by sep_perm)
      (memset_small_path (rb4 := rb4) hprog hreal hdf hcEq hlenEq hdstLim (by omega) hrdi3 hrsi3 hrdx3 hrax3 hrsp3 hdf4 hcal3)

/-- Uninitialized-destination `memset(dst, c, n)` derived via `materialize_uninit`. -/
theorem memset_uninit_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement}
    (dst : BitVec 64) (c : BitVec 8) (n : Nat)
    (hprog : cfg.prog = X86.Program.pureMem) :
    FnSpecAt cfg (pl.atomAddr memsetAtomId) (CodeAtomLoaded memsetAtom pl)
      (memsetUninitFnSpec dst c n) := by
  intro rb retAddr cap halign hdf hcap
  dsimp only [memsetUninitFnSpec]
  rw [readCallConvArgs_sysv6]; dsimp only []
  rw [← X86.sepConj_assoc, ← X86.sepConj_assoc, ← X86.sepConj_assoc, ← X86.sepConj_assoc, ← X86.sepConj_assoc]
  refine reaches_pure_mid fun ⟨hd, hc, hlen, hdLim⟩ => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.ptsToUninit dst n ∗ _)) ?_
  refine X86.Reaches.materialize_uninit dst n fun oldBs holdLen => ?_
  have h := memset_fnSpecAt (pl := pl) dst c oldBs hprog rb retAddr cap halign hdf hcap
  dsimp only [memsetFnSpec] at h
  rw [readCallConvArgs_sysv6] at h; dsimp only [] at h
  rw [holdLen] at h
  refine X86.Reaches.mono_pre (by
      refine X86.Entails.trans (by sep_perm :
          _ ⊢ (CodeAtomLoaded memsetAtom pl ∗ tlsRes none ∗ x86V4Arch.ditInv .erased ∗
            X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
            X86.stackBytes (rb.readReg64 .rsp) cap ∗ X86.ptsTo dst .full oldBs)) ?_
      refine X86.Entails.trans (X86.pure_sepConj_intro_left (⟨hd, hc, hlen, hdLim⟩ :
          rb.readReg64 .rdi = dst ∧ (rb.readReg64 .rsi).truncate 8 = c ∧
          (rb.readReg64 .rdx).toNat = n ∧ dst.toNat + n ≤ 2 ^ 64)
        X86.Entails.rfl) ?_
      sep_perm) h

private theorem fnSpecAt_weaken_ctx {cfg : RunCfg} {addr : BitVec 64} {ctx1 ctx2 Drop : X86.SepProp}
    {fs : FnSpec} (hdrop : ctx2 ⊢ ctx1 ∗ Drop) (h : FnSpecAt cfg addr ctx1 fs) :
    FnSpecAt cfg addr ctx2 fs := by
  intro rb retAddr cap halign hdf hcap
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ hdrop) ?_
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ ((ctx1 ∗ tlsRes fs.tls ∗ x86V4Arch.ditInv fs.lm ∗ X86.regsOwn rb ∗
        X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
        fs.spec.pre (readCallConvArgs fs.cc rb)) ∗ Drop)) ?_
  exact X86.Reaches.conseq X86.Entails.rfl (fun _ => X86.sepConj_elim_left _ _)
    (X86.Reaches.frame Drop (h rb retAddr cap halign hdf hcap))

/-- Construct `MuslRustX86MemIface` from the loaded `memcpy`, `memmove`, and `memset` atoms. -/
theorem muslRustX86MemIface_of_atoms {pl : LinkPlacement}
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    (hpl : MuslRustX86MemPlacement pl) :
    MuslRustX86MemIface pl
      (CodeAtomLoaded memcpyAtom pl ∗ CodeAtomLoaded memmoveAtom pl ∗ CodeAtomLoaded memsetAtom pl)
      onExit oom onFault where
  memcpy_spec dst src qSrc srcBs dstOld :=
    fnSpecAt_weaken_ctx (Drop := CodeAtomLoaded memmoveAtom pl ∗ CodeAtomLoaded memsetAtom pl)
      (by sep_perm) (memcpy_fnSpecAt dst src qSrc srcBs dstOld rfl)
  memcpy_uninit_spec dst src qSrc srcBs :=
    fnSpecAt_weaken_ctx (Drop := CodeAtomLoaded memmoveAtom pl ∗ CodeAtomLoaded memsetAtom pl)
      (by sep_perm) (memcpy_uninit_fnSpecAt dst src qSrc srcBs rfl)
  memmove_spec dst src qSrc srcBs dstOld :=
    fnSpecAt_weaken_ctx (Drop := CodeAtomLoaded memsetAtom pl)
      (by sep_perm) (memmove_fnSpecAt dst src qSrc srcBs dstOld rfl hpl)
  memmove_uninit_spec dst src qSrc srcBs :=
    fnSpecAt_weaken_ctx (Drop := CodeAtomLoaded memsetAtom pl)
      (by sep_perm) (memmove_uninit_fnSpecAt dst src qSrc srcBs rfl hpl)
  memset_spec dst c oldBs :=
    fnSpecAt_weaken_ctx (Drop := CodeAtomLoaded memcpyAtom pl ∗ CodeAtomLoaded memmoveAtom pl)
      (by sep_perm) (memset_fnSpecAt dst c oldBs rfl)
  memset_uninit_spec dst c n :=
    fnSpecAt_weaken_ctx (Drop := CodeAtomLoaded memcpyAtom pl ∗ CodeAtomLoaded memmoveAtom pl)
      (by sep_perm) (memset_uninit_fnSpecAt dst c n rfl)

end

end VerifiedLibraries.MuslRustX86
