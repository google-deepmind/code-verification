/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Process
public import ProofLib.Arm64.Core.MtWpUnified
public import ProofLib.Arm64.Concurrent.Lib.Ghost
public import ProofLib.Arm64.Concurrent.Lib.Steps
public import ProofLib.Arm64.Concurrent.Lib.SpscRing
public import ProofLib.Arm64.Concurrent.Lib.SpinLock
public import ProofLib.Arm64.Concurrent.Lib.CompiledProtocols
public import ProofLib.Arm64.Concurrent.Lib.FutexBarrier

import CaseStudies.MiniThreadRT.Generated.MtAtoms
import ProofLib.Arm64.Concurrent.Lib.Ipm
import ProofLib.Arm64.Concurrent.Lib.SyscallSteps
import ProofLib.Arm64.Concurrent.Lib.AtomicBitset
import ProofLib.Arm64.Concurrent.Lib.TreiberStack
import ProofLib.Arm64.Concurrent.Lib.SeqLift
import Iris.BI.DerivedLaws

/-!
# Concurrent Specifications for `MiniThreadRT` Synchronization Primitives

Placement-generic (`pc : BitVec 64` with `pc.toNat % 4 = 0`, `{Extra : Nat → Iris.GFunctor}`)
`MtWpUnified` (`wpStop Program.pureMem`) specifications for all 10 synchronization functions in
`CaseStudies/MiniThreadRT/Implementation/mt/mt.c`:

1. **Spin-Mutex** (`mt_mutex_init`, `mt_mutex_lock`, `mt_mutex_unlock`) against `CompiledSpinLockInv`
   for arbitrary (possibly non-timeless) protected `R : MtIPropFor Extra`.
2. **64-bit Atomic Counter** (`mt_atomic_i64_init`, `mt_atomic_i64_add`, `mt_atomic_i64_load`)
   against the general open-invariant `CompiledAtomicI64Inv N a J` (both `Timeless` and `£ 1`
   non-timeless variants) plus an `AuthNatUR` additive-sum wrapper `AtomicSumInv`.
3. **WaitGroup** (`mt_wg_init`, `mt_wg_add`, `mt_wg_done`, `mt_wg_wait`) against
   `CompiledWgInv N wg γ M Q` for arbitrary `M < 2^31` (including `M = 0`) and arbitrary
   (possibly non-timeless) per-worker postconditions `Q : Fin M → MtIPropFor Extra`.
-/

set_option autoImplicit false
set_option maxRecDepth 200000
local stepindex Nat

open AsmCore AsmCore.Process Arm64 Arm64.Process
open AtomSep.MtIris
open AtomSep (MachineRegs)
open ProofLib.Arm64.Concurrent.Lib
open ProofLib.Arm64.Concurrent.Lib.Ipm
open Iris Iris.BI

namespace CaseStudies.MiniThreadRT.Proofs.Runtime

/-! ## 1. Compiled Machine Words & `MtAtoms` Consistency Checks -/

@[expose] public def mtMutexInitWords : List (BitVec 32) :=
  [0xb900001f#32, 0xd65f03c0#32]

@[expose] public def mtMutexLockWords : List (BitVec 32) :=
  [0x52800028#32, 0xb8a88009#32, 0x35ffffe9#32, 0xd65f03c0#32]

@[expose] public def mtMutexUnlockWords : List (BitVec 32) :=
  [0x889ffc1f#32, 0xd65f03c0#32]

@[expose] public def mtAtomicI64InitWords : List (BitVec 32) :=
  [0xf9000001#32, 0xd65f03c0#32]

@[expose] public def mtAtomicI64AddWords : List (BitVec 32) :=
  [0xf8e10000#32, 0xd65f03c0#32]

@[expose] public def mtAtomicI64LoadWords : List (BitVec 32) :=
  [0xc8dffc00#32, 0xd65f03c0#32]

@[expose] public def mtWgInitWords : List (BitVec 32) :=
  [0xb900001f#32, 0xd65f03c0#32]

@[expose] public def mtWgAddWords : List (BitVec 32) :=
  [0xb8e10008#32, 0xd65f03c0#32]

@[expose] public def mtWgDoneWords : List (BitVec 32) :=
  [ 0x12800008#32, 0xb8e80008#32, 0x7100051f#32, 0x540000a1#32,
    0x52801021#32, 0x12b00002#32, 0x52800c48#32, 0xd4000001#32,
    0xd65f03c0#32 ]

@[expose] public def mtWgWaitWords : List (BitVec 32) :=
  [ 0x88dffc02#32, 0x34000122#32, 0xaa0003e9#32, 0xaa1f03e3#32,
    0xaa0903e0#32, 0x52801001#32, 0x52800c48#32, 0xd4000001#32,
    0x88dffd22#32, 0x35ffff62#32, 0xd65f03c0#32 ]

section AtomConsistency
open CaseStudies.MiniThreadRT.Mt

private theorem mt_mutex_initAtom_eq :
    wordsToBytes mtMutexInitWords = mt_mutex_initAtom.bytes ∧ mt_mutex_initAtom.relocs = [] := by decide

private theorem mt_mutex_lockAtom_eq :
    wordsToBytes mtMutexLockWords = mt_mutex_lockAtom.bytes ∧ mt_mutex_lockAtom.relocs = [] := by decide

private theorem mt_mutex_unlockAtom_eq :
    wordsToBytes mtMutexUnlockWords = mt_mutex_unlockAtom.bytes ∧ mt_mutex_unlockAtom.relocs = [] := by decide

private theorem mt_atomic_i64_initAtom_eq :
    wordsToBytes mtAtomicI64InitWords = mt_atomic_i64_initAtom.bytes ∧ mt_atomic_i64_initAtom.relocs = [] := by decide

private theorem mt_atomic_i64_addAtom_eq :
    wordsToBytes mtAtomicI64AddWords = mt_atomic_i64_addAtom.bytes ∧ mt_atomic_i64_addAtom.relocs = [] := by decide

private theorem mt_atomic_i64_loadAtom_eq :
    wordsToBytes mtAtomicI64LoadWords = mt_atomic_i64_loadAtom.bytes ∧ mt_atomic_i64_loadAtom.relocs = [] := by decide

private theorem mt_wg_initAtom_eq :
    wordsToBytes mtWgInitWords = mt_wg_initAtom.bytes ∧ mt_wg_initAtom.relocs = [] := by decide

private theorem mt_wg_addAtom_eq :
    wordsToBytes mtWgAddWords = mt_wg_addAtom.bytes ∧ mt_wg_addAtom.relocs = [] := by decide

private theorem mt_wg_doneAtom_eq :
    wordsToBytes mtWgDoneWords = mt_wg_doneAtom.bytes ∧ mt_wg_doneAtom.relocs = [] := by decide

private theorem mt_wg_waitAtom_eq :
    wordsToBytes mtWgWaitWords = mt_wg_waitAtom.bytes ∧ mt_wg_waitAtom.relocs = [] := by decide

end AtomConsistency

/-! ## 2. Private Stepping & Logic Helpers -/

private theorem entails_of_eq {Extra : Nat → Iris.GFunctor} {P Q : MtIPropFor Extra}
    (h : P = Q) : P ⊢ Q := by rw [h]

private theorem entails_cut {Extra : Nat → Iris.GFunctor} {A B Q : MtIPropFor Extra}
    (h : A ⊢ B) : iprop(A ∗ (B -∗ Q)) ⊢ Q :=
  (sep_mono h .rfl).trans (sep_comm.mp.trans (wand_elim .rfl))

private theorem pure_observe {Extra : Nat → Iris.GFunctor} {A Q : MtIPropFor Extra} {φ : Prop}
    (h : A ⊢ ⌜φ⌝) : iprop(A ∗ (∀ (_ : φ), A -∗ Q)) ⊢ Q :=
  wand_elim ((and_intro h .rfl).trans (imp_elim (pure_elim' fun hφ =>
    imp_intro (and_elim_r.trans (wand_intro ((sep_mono .rfl (forall_elim hφ)).trans
      (sep_comm.mp.trans (wand_elim .rfl))))))))

private theorem pure_elim_sep_l {Extra : Nat → Iris.GFunctor} {φ : Prop} {P Q : MtIPropFor Extra}
    (h : φ → P ⊢ Q) : iprop(⌜φ⌝ ∗ P) ⊢ Q :=
  wand_elim (pure_elim' fun hφ => wand_intro (sep_comm.mp.trans (sep_elim_left.trans (h hφ))))

private theorem pure_intro_sep_l {Extra : Nat → Iris.GFunctor} {φ : Prop} {P : MtIPropFor Extra}
    (h : φ) : P ⊢ iprop(⌜φ⌝ ∗ P) :=
  emp_sep.mpr.trans (sep_mono (pure_intro h) .rfl)

private theorem exists_elim_sep_l {Extra : Nat → Iris.GFunctor} {α : Type}
    {Φ : α → MtIPropFor Extra} {P Q : MtIPropFor Extra}
    (h : ∀ x : α, iprop(Φ x ∗ P) ⊢ Q) : iprop((∃ x, Φ x) ∗ P) ⊢ Q :=
  wand_elim (exists_elim fun x => wand_intro (h x))

private theorem later_exists_inhabited {Extra : Nat → Iris.GFunctor} {α : Type} [Inhabited α]
    (Φ : α → MtIPropFor Extra) :
    BIBase.later iprop(∃ x : α, Φ x) ⊢ iprop(∃ x : α, BIBase.later (Φ x)) :=
  later_exists.mpr

private theorem bupd_fupd_bi {Extra : Nat → Iris.GFunctor} {E : CoPset} {P : MtIPropFor Extra} :
    iprop(|==> P) ⊢ iprop(|={E}=> P) :=
  bupd_fupd

private theorem exclTok_alloc_fupd_bi {Extra : Nat → Iris.GFunctor} [InConstG Extra ExclTokUR]
    (E : CoPset) :
    (iprop(emp) : MtIPropFor Extra) ⊢ iprop(|={E}=> ∃ γ : GName, exclTok (Extra := Extra) γ) :=
  exclTok_alloc_fupd E

private theorem inv_alloc_ns_bi {Extra : Nat → Iris.GFunctor}
    (N : AtomSep.MtIris.Namespace) (E : CoPset) (P : MtIPropFor Extra) :
    BIBase.later P ⊢ iprop(|={E}=> inv N.mask P) :=
  inv_alloc_ns N E P

private theorem evalAtomicOp_add_w64 (v d : BitVec 64) :
    evalAtomicOp .ADD .W64 v d = v + d := by
  simp only [evalAtomicOp, MemWidth.bytes]
  have hmask : (if 8 * 8 ≥ 64 then BitVec.allOnes 64 else (1#64 <<< (8 * 8)) - 1#64) =
      BitVec.allOnes 64 := by decide
  rw [hmask, BitVec.and_allOnes, BitVec.and_allOnes, BitVec.and_allOnes]

private theorem evalAtomicOp_add_w32 (a b : BitVec 32) (x : BitVec 64)
    (hx : x.truncate 32 = b) :
    (evalAtomicOp .ADD .W32 (a.zeroExtend 64) x).truncate 32 = a + b := by
  subst hx
  simp only [evalAtomicOp, MemWidth.bytes]
  have hmask : (if 4 * 8 ≥ 64 then BitVec.allOnes 64 else (1#64 <<< (4 * 8)) - 1#64) =
      0xffffffff#64 := by decide
  rw [hmask]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth,
    BitVec.toNat_and, BitVec.toNat_add]
  have h4 : (4294967295#64 : BitVec 64).toNat = 2 ^ 32 - 1 := rfl
  rw [h4, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod,
    Nat.and_two_pow_sub_one_eq_mod]
  have ha : a.toNat < 2 ^ 32 := a.isLt
  have hxlt : x.toNat < 2 ^ 64 := x.isLt
  omega

private theorem wpStop_pure_at {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    (base : BitVec 64) (ws : List (BitVec 32)) (i : Nat)
    {w : BitVec 32} {pc pc' : BitVec 64} (rb : MachineRegs) {rb' : MachineRegs}
    (halign : pc.toNat % 4 = 0) (hget : ws[i]? = some w)
    (haddr : pc = base + BitVec.ofNat 64 (4 * i))
    (heval : evalPureWord? pc w rb = some (pc', rb')) :
    iprop(codeWords (Extra := Extra) base ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗
      ((£ 1 : MtIPropFor Extra) -∗ regsOwnAt tid rb' -∗
        wpStop Program.pureMem stop tid E pc')) ⊢
      wpStop Program.pureMem stop tid E pc := by
  refine wpStop_step_run_lc (wpOneStep_evalPureWord halign heval)
    (R := iprop((£ 1 : MtIPropFor Extra) -∗ regsOwnAt tid rb' -∗
      wpStop Program.pureMem stop tid E pc'))
    ?_ ?_
  · mt_start as ⟨#hC, ⟨#hE, ⟨hR, hK⟩⟩⟩
    mt_frame
    mt_apply (codeWords_lookup (Extra := Extra) (pc := base) (addr := pc) (ws := ws) (w := w) i hget haddr)
    mt_exact hC
  · mt_start as ⟨hLc, ⟨hR, hK⟩⟩
    mt_specialize hK with hLc hR; mt_exact hK

private theorem wpStop_ret_at {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    (base : BitVec 64) (ws : List (BitVec 32)) (i : Nat)
    {pc : BitVec 64} (rb : MachineRegs)
    (halign : pc.toNat % 4 = 0) (hget : ws[i]? = some 0xd65f03c0#32)
    (haddr : pc = base + BitVec.ofNat 64 (4 * i)) :
    iprop(codeWords (Extra := Extra) base ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗
      (regsOwnAt tid rb -∗ wpStop Program.pureMem stop tid E rb.x30)) ⊢
      wpStop Program.pureMem stop tid E pc := by
  have heval : evalPureWord? pc 0xd65f03c0#32 rb = some (rb.x30, rb) := by
    dsimp only [evalPureWord?]
    rw [show Arm64.decode 0xd65f03c0#32 = some (.ret .x30) by decide]; rfl
  mt_start as ⟨#hC, ⟨#hE, ⟨hR, hK⟩⟩⟩
  mt_apply (wpStop_pure_at base ws i rb halign hget haddr heval)
  mt_frame; mt_intro _ hR'; mt_specialize hK with hR'; mt_exact hK

local macro "sync_norm" : tactic =>
  `(tactic| simp [
    AtomSep.applyOptPState, AtomSep.evalLogicalPure, AtomSep.evalAddSubImmPure,
    AtomSep.evalAddSubNoCarry, AtomSep.evalAddSubShiftPure, AtomSep.evalMoveWidePure,
    MachineRegs.readReg, MachineRegs.readReg32, MachineRegs.readReg64, MachineRegs.readGpr,
    MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr,
    shiftVal, shift64, RegWidth.ofBool, LogicalOp.ofBits, AddSubOp.ofBits, ShiftType.ofBits,
    Reg.fromZRBits, Reg.fromSPBits, Reg.lr, BitVec.zero_or])

private theorem writeReg_w32_x2 (rb : MachineRegs) (v : BitVec 32) :
    rb.writeReg .W32 .x2 (v.zeroExtend 64) = { rb with x2 := v.zeroExtend 64 } := by
  simp [MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]

private theorem writeReg_w32_x8 (rb : MachineRegs) (v : BitVec 32) :
    rb.writeReg .W32 .x8 (v.zeroExtend 64) = { rb with x8 := v.zeroExtend 64 } := by
  simp [MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]

private theorem writeReg_w32_x9 (rb : MachineRegs) (v : BitVec 32) :
    rb.writeReg .W32 .x9 (v.zeroExtend 64) = { rb with x9 := v.zeroExtend 64 } := by
  simp [MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]

private theorem writeReg_w64_x0 (rb : MachineRegs) (v : BitVec 64) :
    rb.writeReg .W64 .x0 v = { rb with x0 := v } := by
  simp [MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]

private theorem writeReg64_x0 (rb : MachineRegs) (v : BitVec 64) :
    rb.writeReg64 .x0 v = { rb with x0 := v } := by
  simp [MachineRegs.writeReg64, MachineRegs.writeGpr]

private theorem eval_cbnz_w9_m4_nz {pc : BitVec 64} {rb : MachineRegs}
    (hnz : rb.x9.truncate 32 ≠ 0#32) :
    evalPureWord? pc 0x35ffffe9#32 rb = some (pc - 4#64, rb) := by
  have hneq : ((rb.x9.truncate 32).zeroExtend 64 == 0#64) = false := beq_false_of_ne fun h =>
    hnz (by simpa using congrArg (BitVec.truncate 32) h)
  have hpc : pc + 0xfffffffffffffffc#64 = pc - 4#64 := by bv_omega
  dsimp only [evalPureWord?]
  rw [show Arm64.decode 0x35ffffe9#32 = some (.cbz .W32 true .x9 0xfffffffffffffffc#64) by decide]
  dsimp only [isPureRegInstr, AtomSep.evalPureInstr?, MachineRegs.readReg, MachineRegs.readReg32,
    MachineRegs.readReg64, MachineRegs.readGpr]
  change some (if ((BitVec.zeroExtend 64 (BitVec.truncate 32 rb.x9) == 0#64) != true) = true then
    pc + 0xfffffffffffffffc#64 else pc + 4#64, rb) = some (pc - 4#64, rb)
  simp only [hneq, hpc]; rfl

private theorem eval_cbz_w2_p24_nz {pc : BitVec 64} {rb : MachineRegs}
    (hnz : rb.x2.truncate 32 ≠ 0#32) :
    evalPureWord? pc 0x34000122#32 rb = some (pc + 4#64, rb) := by
  have hneq : ((rb.x2.truncate 32).zeroExtend 64 == 0#64) = false := beq_false_of_ne fun h =>
    hnz (by simpa using congrArg (BitVec.truncate 32) h)
  dsimp only [evalPureWord?]
  rw [show Arm64.decode 0x34000122#32 = some (.cbz .W32 false .x2 0x24#64) by decide]
  dsimp only [isPureRegInstr, AtomSep.evalPureInstr?, MachineRegs.readReg, MachineRegs.readReg32,
    MachineRegs.readReg64, MachineRegs.readGpr]
  change some (if (BitVec.zeroExtend 64 (BitVec.truncate 32 rb.x2) == 0#64) = true then
    pc + 0x24#64 else pc + 4#64, rb) = some (pc + 4#64, rb)
  simp only [hneq, Bool.false_eq_true, ↓reduceIte]

private theorem eval_cbnz_w2_m14_nz {pc : BitVec 64} {rb : MachineRegs}
    (hnz : rb.x2.truncate 32 ≠ 0#32) :
    evalPureWord? pc 0x35ffff62#32 rb = some (pc - 0x14#64, rb) := by
  have hneq : ((rb.x2.truncate 32).zeroExtend 64 == 0#64) = false := beq_false_of_ne fun h =>
    hnz (by simpa using congrArg (BitVec.truncate 32) h)
  have hpc : pc + 0xffffffffffffffec#64 = pc - 0x14#64 := by bv_omega
  dsimp only [evalPureWord?]
  rw [show Arm64.decode 0x35ffff62#32 = some (.cbz .W32 true .x2 0xffffffffffffffec#64) by decide]
  dsimp only [isPureRegInstr, AtomSep.evalPureInstr?, MachineRegs.readReg, MachineRegs.readReg32,
    MachineRegs.readReg64, MachineRegs.readGpr]
  change some (if ((BitVec.zeroExtend 64 (BitVec.truncate 32 rb.x2) == 0#64) != true) = true then
    pc + 0xffffffffffffffec#64 else pc + 4#64, rb) = some (pc - 0x14#64, rb)
  simp only [hneq, hpc]; rfl

/-! ## 3. Spin-Mutex (`mt_mutex_init`, `mt_mutex_lock`, `mt_mutex_unlock`) -/

/-- `mt_mutex_init`: stores `0#32` into `[x0]` and returns, preserving all registers. -/
public theorem mt_mutex_init_spec {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    {pc m : BitVec 64} {old : BitVec 32} {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0) (hx0 : rb.x0 = m) :
    iprop(codeWords (Extra := Extra) pc mtMutexInitWords ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗ ptsTo32 m (.own 1) old ∗
          (regsOwnAt tid rb -∗ exclMonAt tid none -∗ ptsTo32 m (.own 1) 0#32 -∗
            wpStop Program.pureMem stop tid E rb.x30)) ⊢
      wpStop Program.pureMem stop tid E pc := by
  have ha4 : (pc + 4#64).toNat % 4 = 0 := by bv_omega
  have hea : rb.readReg64 .x0 + 0#64 = m := by
    simp [MachineRegs.readReg64, MachineRegs.readGpr, hx0]
  have hzero : (rb.readReg64 .xzr).truncate 32 = 0#32 := by simp [MachineRegs.readReg64]
  refine wpStop_step_run_lc
    (wpOneStep_str32 (Extra := Extra) (old := old) (r := r) halign
      (by decide : Arm64.decode 0xb900001f#32 = some (.str .W32 .xzr (.Offset .x0 0#64)))
      (by decide) hea)
    (R := iprop(codeWords pc mtMutexInitWords ∗ erasedTrace ∗
      (regsOwnAt tid rb -∗ exclMonAt tid none -∗ ptsTo32 m (.own 1) 0#32 -∗
        wpStop Program.pureMem stop tid E rb.x30)))
    ?_ ?_
  · mt_start as ⟨#hCode, ⟨#hErased, ⟨hRegs, ⟨hExcl, ⟨hPt, hK⟩⟩⟩⟩⟩
    mt_frame
    mt_apply (codeWords_lookup (pc := pc) (addr := pc) (ws := mtMutexInitWords) 0 (by decide) (by bv_omega))
    mt_exact hCode
  · rw [hzero]
    mt_start as ⟨_, ⟨⟨hRegs', ⟨hPt', hExcl'⟩⟩, ⟨#hCode', ⟨#hErased', hK'⟩⟩⟩⟩
    mt_step
    mt_specialize hK' with hRegs' hExcl' hPt'
    mt_exact hK'

/-- `mt_mutex_lock`: acquires `CompiledSpinLockInv N m R` for arbitrary (possibly non-timeless)
    `R`, preserving callee-saved registers and clearing `exclMon` to `none`. -/
public theorem mt_mutex_lock_spec {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset}
    {pc m : BitVec 64} {R : MtIPropFor Extra} {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0) (hsub : N.mask ⊆ E) (hx0 : rb.x0 = m) :
    iprop(mtCpuLse ∗ codeWords (Extra := Extra) pc mtMutexLockWords ∗ CompiledSpinLockInv N m R ∗
          erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
          (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
            regsOwnAt tid rb' -∗ exclMonAt tid none -∗ R -∗
            wpStop Program.pureMem stop tid E rb.x30)) ⊢
      wpStop Program.pureMem stop tid E pc := by
  have ha4 : (pc + 4#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have ha8 : (pc + 8#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have ha12 : (pc + 12#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have hpc8 : pc + 4#64 + 4#64 = pc + 8#64 := by rw [BitVec.add_assoc]; rfl
  have hpc12 : pc + 8#64 + 4#64 = pc + 12#64 := by rw [BitVec.add_assoc]; rfl
  have hpc4 : pc + 8#64 - 4#64 = pc + 4#64 := by bv_omega
  let Post : MtIPropFor Extra := iprop(∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
    regsOwnAt tid rb' -∗ exclMonAt tid none -∗ R -∗ wpStop Program.pureMem stop tid E rb.x30)
  let Loop : MtIPropFor Extra := iprop(∀ (w9 : BitVec 64) (r' : ExclRes),
    (£ 1 : MtIPropFor Extra) -∗ regsOwnAt tid { rb with x8 := 1#64, x9 := w9 } -∗
    exclMonAt tid r' -∗ Post -∗ wpStop Program.pureMem stop tid E (pc + 4#64))
  have hLoop : iprop(mtCpuLse ∗ codeWords (Extra := Extra) pc mtMutexLockWords ∗
      CompiledSpinLockInv N m R ∗ erasedTrace) ⊢ Loop := by
    mt_start as ⟨#hLse, ⟨#hCode, ⟨#hLock, #hErased⟩⟩⟩
    mt_loeb as IH
    dsimp only [Loop]
    mt_intro %w9 %r' hLc hRegs hExcl hK
    mt_apply (compiledSpinLock_swpa_step_lc_later (prog := Program.pureMem) (stop := stop)
      (tid := tid) (N := N) (E := E) (pc := pc + 4#64) (l := m) (word := 0xb8a88009#32)
      (acq := true) (rel := false) (rs := .x8) (rn := .x0) (rt := .x9)
      (rb := { rb with x8 := 1#64, x9 := w9 }) (r := r') (R := R) (L := Loop)
      (F := iprop(codeWords pc mtMutexLockWords ∗ erasedTrace ∗ Post))
      ha4 (by decide) (by decide) hx0
      (by simp [MachineRegs.readReg64, MachineRegs.readGpr]) hsub .rfl fun old => ?_)
    · mt_frame
      mt_apply (codeWords_lookup (pc := pc) (addr := pc + 4#64) (ws := mtMutexLockWords) 1 (by decide) rfl)
      mt_exact hCode
    · have hrbOld : ({ rb with x8 := 1#64, x9 := w9 }).writeReg .W32 .x9 (old.zeroExtend 64) =
          { rb with x8 := 1#64, x9 := old.zeroExtend 64 } := by
        simpa using writeReg_w32_x9 { rb with x8 := 1#64, x9 := w9 } old
      rw [hpc8, hrbOld]
      by_cases hold : old = 0#32
      · subst hold; simp only [↓reduceIte, show (0#32 : BitVec 32).zeroExtend 64 = 0#64 from rfl]
        mt_start as ⟨_, ⟨hRegs', ⟨hExcl', ⟨hR, ⟨_, ⟨#hCode', ⟨#hErased', hK'⟩⟩⟩⟩⟩⟩⟩
        mt_step; sync_norm; rw [hpc12]; mt_step; sync_norm
        dsimp only [Post]
        mt_specialize hK' with %{ rb with x8 := 1#64, x9 := 0#64 }
        mt_apply (entails_cut (pure_intro (PROP := MtIPropFor Extra) (PreservesCalleeRegs.refl rb)))
        mt_splitl []; · mt_frame
        · mt_intro hCs; mt_specialize hK' with hCs hRegs' hExcl' hR; mt_exact hK'
      · simp only [hold, ↓reduceIte]
        mt_start as ⟨_, ⟨hRegs', ⟨hExcl', ⟨_, ⟨hIH, ⟨#hCode', ⟨#hErased', hK'⟩⟩⟩⟩⟩⟩⟩
        mt_step using (eval_cbnz_w9_m4_nz (rb := { rb with x8 := 1#64, x9 := old.zeroExtend 64 })
          (by simpa using hold)) with hLc'
        rw [hpc4]
        dsimp only [Loop]
        mt_specialize hIH with %(old.zeroExtend 64) %none hLc' hRegs' hExcl' hK'
        mt_exact hIH
  mt_start as ⟨#hLse, ⟨#hCode, ⟨#hLock, ⟨#hErased, ⟨hRegs, ⟨hExcl, hK⟩⟩⟩⟩⟩⟩
  mt_step with hLc
  mt_apply (entails_cut hLoop)
  mt_splitl []; · mt_frame
  · mt_intro hL
    dsimp only [Loop]
    mt_specialize hL with %rb.x9 %r hLc hRegs hExcl hK
    mt_exact hL

/-- `mt_mutex_unlock`: releases `R` back into `CompiledSpinLockInv N m R`, preserving all
    registers and clearing `exclMon` to `none`. -/
public theorem mt_mutex_unlock_spec {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset}
    {pc m : BitVec 64} {R : MtIPropFor Extra} {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0) (hsub : N.mask ⊆ E) (hx0 : rb.x0 = m) :
    iprop(codeWords (Extra := Extra) pc mtMutexUnlockWords ∗ CompiledSpinLockInv N m R ∗
          erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗ R ∗
          (regsOwnAt tid rb -∗ exclMonAt tid none -∗
            wpStop Program.pureMem stop tid E rb.x30)) ⊢
      wpStop Program.pureMem stop tid E pc := by
  have ha4 : (pc + 4#64).toNat % 4 = 0 := by bv_omega
  mt_start as ⟨#hCode, ⟨#hLock, ⟨#hErased, ⟨hRegs, ⟨hExcl, ⟨hR, hK⟩⟩⟩⟩⟩⟩
  mt_apply (compiledSpinLock_stlr_release_step_div (prog := Program.pureMem) (stop := stop)
    (tid := tid) (N := N) (E := E) (pc := pc) (l := m) (word := 0x889ffc1f#32)
    (rn := .x0) (rt := .xzr) (rb := rb) (r := r) (R := R)
    (F := iprop(codeWords pc mtMutexUnlockWords ∗ erasedTrace ∗
      (regsOwnAt tid rb -∗ exclMonAt tid none -∗ wpStop Program.pureMem stop tid E rb.x30)))
    halign (by decide) (by decide) hx0 rfl hsub .rfl ?_)
  · mt_frame
    mt_apply (codeWords_lookup (pc := pc) (addr := pc) (ws := mtMutexUnlockWords) 0 (by decide) (by bv_omega))
    mt_exact hCode
  · mt_start as ⟨hRegs', ⟨hExcl', ⟨#hCode', ⟨#hErased', hK'⟩⟩⟩⟩
    mt_step
    mt_specialize hK' with hRegs' hExcl'
    mt_exact hK'

/-! ## 4. 64-Bit Atomic Counter (`mt_atomic_i64_init`, `mt_atomic_i64_add`, `mt_atomic_i64_load`) -/

/-- `mt_atomic_i64_init`: stores `rb.x1` into `[x0]`, preserving all registers and clearing
    `exclMon` to `none`. -/
public theorem mt_atomic_i64_init_spec {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    {pc a : BitVec 64} {old : BitVec 64} {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0) (hx0 : rb.x0 = a) :
    iprop(codeWords (Extra := Extra) pc mtAtomicI64InitWords ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗ ptsTo64 a (.own 1) old ∗
          (regsOwnAt tid rb -∗ exclMonAt tid none -∗ ptsTo64 a (.own 1) rb.x1 -∗
            wpStop Program.pureMem stop tid E rb.x30)) ⊢
      wpStop Program.pureMem stop tid E pc := by
  have ha4 : (pc + 4#64).toNat % 4 = 0 := by bv_omega
  have hea : rb.readReg64 .x0 + 0#64 = a := by
    simp [MachineRegs.readReg64, MachineRegs.readGpr, hx0]
  have hx1 : rb.readReg64 .x1 = rb.x1 := rfl
  refine wpStop_step_run_lc
    (wpOneStep_str64 (Extra := Extra) (old := old) (r := r) halign
      (by decide : Arm64.decode 0xf9000001#32 = some (.str .W64 .x1 (.Offset .x0 0#64)))
      (by decide) hea)
    (R := iprop(codeWords pc mtAtomicI64InitWords ∗ erasedTrace ∗
      (regsOwnAt tid rb -∗ exclMonAt tid none -∗ ptsTo64 a (.own 1) rb.x1 -∗
        wpStop Program.pureMem stop tid E rb.x30)))
    ?_ ?_
  · mt_start as ⟨#hCode, ⟨#hErased, ⟨hRegs, ⟨hExcl, ⟨hPt, hK⟩⟩⟩⟩⟩
    mt_frame
    mt_apply (codeWords_lookup (pc := pc) (addr := pc) (ws := mtAtomicI64InitWords) 0 (by decide) (by bv_omega))
    mt_exact hCode
  · rw [hx1]
    mt_start as ⟨_, ⟨⟨hRegs', ⟨hExcl', hPt'⟩⟩, ⟨#hCode', ⟨#hErased', hK'⟩⟩⟩⟩
    mt_step
    mt_specialize hK' with hRegs' hExcl' hPt'
    mt_exact hK'

/-- Invariant body pairing `ptsTo64 a (.own 1) v` with an arbitrary user ghost predicate `J v`. -/
public def compiledAtomicI64Body {Extra : Nat → Iris.GFunctor}
    (a : BitVec 64) (J : BitVec 64 → MtIPropFor Extra) : MtIPropFor Extra :=
  iprop(∃ v : BitVec 64, ptsTo64 a (.own 1) v ∗ J v)

/-- General open-invariant protocol for a 64-bit aligned atomic cell `a`. -/
public def CompiledAtomicI64Inv {Extra : Nat → Iris.GFunctor}
    (N : AtomSep.MtIris.Namespace) (a : BitVec 64) (J : BitVec 64 → MtIPropFor Extra) : MtIPropFor Extra :=
  iprop(⌜a.toNat % 8 = 0⌝ ∗ inv N.mask (compiledAtomicI64Body a J))

public instance instPersistentCompiledAtomicI64Inv {Extra : Nat → Iris.GFunctor}
    (N : AtomSep.MtIris.Namespace) (a : BitVec 64) (J : BitVec 64 → MtIPropFor Extra) :
    Persistent (CompiledAtomicI64Inv (Extra := Extra) N a J) := by
  unfold CompiledAtomicI64Inv; infer_instance

/-- Allocate `CompiledAtomicI64Inv N a J` from `ptsTo64 a (.own 1) v0 ∗ J v0`. -/
public theorem compiledAtomicI64_alloc {Extra : Nat → Iris.GFunctor}
    (N : AtomSep.MtIris.Namespace) (E : CoPset) {a v0 : BitVec 64} (J : BitVec 64 → MtIPropFor Extra)
    (ha : a.toNat % 8 = 0) :
    iprop(ptsTo64 (Extra := Extra) a (.own 1) v0 ∗ J v0) ⊢
      iprop(|={E}=> CompiledAtomicI64Inv N a J) := by
  have hbody : iprop(ptsTo64 (Extra := Extra) a (.own 1) v0 ∗ J v0) ⊢
      BIBase.later (compiledAtomicI64Body a J) := by
    mt_start as ⟨hPt, hJ⟩
    mt_modintro; unfold compiledAtomicI64Body; mt_exists v0; mt_frame
  refine (hbody.trans (inv_alloc_ns N E (compiledAtomicI64Body a J))).trans
    (AtomSep.MtIris.fupd_mono ?_)
  unfold CompiledAtomicI64Inv
  exact pure_intro_sep_l ha

/-- `mt_atomic_i64_add` (general non-timeless `J`, using `£ 1`): atomically executes
    `ldaddal x1, x0, [x0]` against `CompiledAtomicI64Inv N a J`, returning the old value `v` in `x0`,
    preserving all other registers, and clearing `exclMon` to `none`. -/
public theorem mt_atomic_i64_add_spec_lc {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset}
    {pc a : BitVec 64} {J : BitVec 64 → MtIPropFor Extra}
    {P_in : MtIPropFor Extra} {P_out : BitVec 64 → MtIPropFor Extra}
    {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0) (hsub : N.mask ⊆ E) (hx0 : rb.x0 = a)
    (hshift : ∀ v : BitVec 64,
      iprop(J v ∗ P_in) ⊢ iprop(|={E \ N.mask}=> J (v + rb.x1) ∗ P_out v)) :
    iprop(mtCpuLse ∗ codeWords (Extra := Extra) pc mtAtomicI64AddWords ∗ CompiledAtomicI64Inv N a J ∗
          erasedTrace ∗ (£ 1 : MtIPropFor Extra) ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗ P_in ∗
          (∀ v : BitVec 64, (£ 1 : MtIPropFor Extra) -∗
            regsOwnAt tid { rb with x0 := v } -∗ exclMonAt tid none -∗ P_out v -∗
            wpStop Program.pureMem stop tid E rb.x30)) ⊢
      wpStop Program.pureMem stop tid E pc := by
  have ha4 : (pc + 4#64).toNat % 4 = 0 := mod4_add halign (by decide)
  let Post : MtIPropFor Extra := iprop(∀ v : BitVec 64, (£ 1 : MtIPropFor Extra) -∗
    regsOwnAt tid { rb with x0 := v } -∗ exclMonAt tid none -∗ P_out v -∗
    wpStop Program.pureMem stop tid E rb.x30)
  mt_start as ⟨#hLse, ⟨#hCode, ⟨#hInv, ⟨#hErased, ⟨hLc, ⟨hRegs, ⟨hExcl, ⟨hPin, hK⟩⟩⟩⟩⟩⟩⟩⟩
  dsimp only [CompiledAtomicI64Inv]
  mt_cases hInv as ⟨%ha, #hInvRaw⟩
  mt_apply (wpStop_step_inv_lc (I := compiledAtomicI64Body a J)
    (R := iprop(mtCpuLse ∗ codeWords pc mtAtomicI64AddWords ∗ erasedTrace ∗
      regsOwnAt tid rb ∗ exclMonAt tid r ∗ P_in ∗ Post))
    hsub .rfl ?_)
  · mt_frame
  · unfold compiledAtomicI64Body
    refine exists_elim_sep_l fun v => ?_
    have hevAdd : evalAtomicOp .ADD .W64 v (rb.readReg64 .x1) = v + rb.x1 := by
      simpa [MachineRegs.readReg64, MachineRegs.readGpr] using evalAtomicOp_add_w64 v rb.x1
    refine wpOneStepModeStop_div_run_of_tot
      (wpOneStep_atomicRmw64 (Extra := Extra) (old := v) (op := .ADD) (acq := true) (rel := true)
        (rs := .x1) (rn := .x0) (rt := .x0) (r := r) halign
        (by decide : Arm64.decode 0xf8e10000#32 = some (.atomicRmw .ADD .W64 true true .x1 .x0 .x0))
        (by decide) hx0 ha)
      (R := iprop(J v ∗ codeWords pc mtAtomicI64AddWords ∗ erasedTrace ∗ P_in ∗ Post))
      ?_ ?_
    · mt_start as ⟨⟨hPt, hJv⟩, ⟨#hLse, ⟨#hC, ⟨#hE, ⟨hR, ⟨hEx, ⟨hPi, hP⟩⟩⟩⟩⟩⟩⟩
      mt_frame
      mt_apply (codeWords_lookup (pc := pc) (addr := pc) (ws := mtAtomicI64AddWords) 0 (by decide) (BitVec.add_zero pc).symm)
      mt_exact hC
    · rw [threadContOf_runnable, hevAdd, writeReg_w64_x0]
      mt_start as ⟨hLc1, ⟨⟨hR1, ⟨hPt1, hEx1⟩⟩, ⟨hJv, ⟨#hC1, ⟨#hE1, ⟨hPi, hP⟩⟩⟩⟩⟩⟩
      mt_apply (entails_cut (hshift v))
      mt_splitl [hJv, hPi]; · mt_frame
      · mt_intro hMod; mt_mod hMod as hRes; mt_cases hRes as ⟨hJnew, hPout⟩
        mt_modintro
        mt_splitl [hPt1, hJnew]
        · mt_exists (v + rb.x1); mt_frame
        · mt_step; sync_norm
          dsimp only [Post]
          mt_specialize hP with %v hLc1 hR1 hEx1 hPout
          mt_exact hP

/-- `mt_atomic_i64_add` (`Timeless` `J`, zero `£ 1` required). -/
public theorem mt_atomic_i64_add_spec {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset}
    {pc a : BitVec 64} {J : BitVec 64 → MtIPropFor Extra} [∀ v, Timeless (J v)]
    {P_in : MtIPropFor Extra} {P_out : BitVec 64 → MtIPropFor Extra}
    {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0) (hsub : N.mask ⊆ E) (hx0 : rb.x0 = a)
    (hshift : ∀ v : BitVec 64,
      iprop(J v ∗ P_in) ⊢ iprop(|={E \ N.mask}=> J (v + rb.x1) ∗ P_out v)) :
    iprop(mtCpuLse ∗ codeWords (Extra := Extra) pc mtAtomicI64AddWords ∗ CompiledAtomicI64Inv N a J ∗
          erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗ P_in ∗
          (∀ v : BitVec 64,
            regsOwnAt tid { rb with x0 := v } -∗ exclMonAt tid none -∗ P_out v -∗
            wpStop Program.pureMem stop tid E rb.x30)) ⊢
      wpStop Program.pureMem stop tid E pc := by
  have ha4 : (pc + 4#64).toNat % 4 = 0 := mod4_add halign (by decide)
  let Post : MtIPropFor Extra := iprop(∀ v : BitVec 64,
    regsOwnAt tid { rb with x0 := v } -∗ exclMonAt tid none -∗ P_out v -∗
    wpStop Program.pureMem stop tid E rb.x30)
  conv => rhs; rw [← wpModeStop_div]
  mt_start as ⟨#hLse, ⟨#hCode, ⟨#hInv, ⟨#hErased, ⟨hRegs, ⟨hExcl, ⟨hPin, hK⟩⟩⟩⟩⟩⟩⟩
  dsimp only [CompiledAtomicI64Inv]
  mt_cases hInv as ⟨%ha, #hInvRaw⟩
  mt_apply (wpModeStop_step_inv (m := .div) (I := compiledAtomicI64Body a J)
    (R := iprop(mtCpuLse ∗ codeWords pc mtAtomicI64AddWords ∗ erasedTrace ∗
      regsOwnAt tid rb ∗ exclMonAt tid r ∗ P_in ∗ Post))
    hsub .rfl ?_)
  · mt_frame
  · unfold compiledAtomicI64Body
    refine (sep_mono (later_exists_inhabited _) .rfl).trans (exists_elim_sep_l fun v => ?_)
    refine wpOneStepModeStop_timeless_step
      (A := iprop(ptsTo64 a (.own 1) v ∗ J v))
      (R := iprop(mtCpuLse ∗ codeWords pc mtAtomicI64AddWords ∗ erasedTrace ∗
        regsOwnAt tid rb ∗ exclMonAt tid r ∗ P_in ∗ Post))
      .rfl ?_
    have hevAdd : evalAtomicOp .ADD .W64 v (rb.readReg64 .x1) = v + rb.x1 := by
      simpa [MachineRegs.readReg64, MachineRegs.readGpr] using evalAtomicOp_add_w64 v rb.x1
    refine wpOneStepModeStop_mode_run_of_tot
      (wpOneStep_atomicRmw64 (Extra := Extra) (old := v) (op := .ADD) (acq := true) (rel := true)
        (rs := .x1) (rn := .x0) (rt := .x0) (r := r) halign
        (by decide : Arm64.decode 0xf8e10000#32 = some (.atomicRmw .ADD .W64 true true .x1 .x0 .x0))
        (by decide) hx0 ha)
      (R := iprop(J v ∗ codeWords pc mtAtomicI64AddWords ∗ erasedTrace ∗ P_in ∗ Post))
      ?_ ?_
    · mt_start as ⟨⟨hPt, hJv⟩, ⟨#hLse, ⟨#hC, ⟨#hE, ⟨hR, ⟨hEx, ⟨hPi, hP⟩⟩⟩⟩⟩⟩⟩
      mt_frame
      mt_apply (codeWords_lookup (pc := pc) (addr := pc) (ws := mtAtomicI64AddWords) 0 (by decide) (BitVec.add_zero pc).symm)
      mt_exact hC
    · rw [threadContOf_runnable, wpModeStop_div, hevAdd, writeReg_w64_x0]
      mt_start as ⟨⟨hR1, ⟨hPt1, hEx1⟩⟩, ⟨hJv, ⟨#hC1, ⟨#hE1, ⟨hPi, hP⟩⟩⟩⟩⟩
      mt_apply (entails_cut (hshift v))
      mt_splitl [hJv, hPi]; · mt_frame
      · mt_intro hMod; mt_mod hMod as hRes; mt_cases hRes as ⟨hJnew, hPout⟩
        mt_modintro
        mt_splitl [hPt1, hJnew]
        · mt_modintro; mt_exists (v + rb.x1); mt_frame
        · mt_step; sync_norm
          dsimp only [Post]
          mt_specialize hP with %v hR1 hEx1 hPout
          mt_exact hP

/-- `mt_atomic_i64_load` (general non-timeless `J`, using `£ 1`): atomically executes
    `ldar x0, [x0]` against `CompiledAtomicI64Inv N a J`, returning the observed value `v` in `x0`
    and preserving all other registers. -/
public theorem mt_atomic_i64_load_spec_lc {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset}
    {pc a : BitVec 64} {J : BitVec 64 → MtIPropFor Extra}
    {P_in : MtIPropFor Extra} {P_out : BitVec 64 → MtIPropFor Extra}
    {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0) (hsub : N.mask ⊆ E) (hx0 : rb.x0 = a)
    (hshift : ∀ v : BitVec 64,
      iprop(J v ∗ P_in) ⊢ iprop(|={E \ N.mask}=> J v ∗ P_out v)) :
    iprop(codeWords (Extra := Extra) pc mtAtomicI64LoadWords ∗ CompiledAtomicI64Inv N a J ∗
          erasedTrace ∗ (£ 1 : MtIPropFor Extra) ∗ regsOwnAt tid rb ∗ P_in ∗
          (∀ v : BitVec 64, (£ 1 : MtIPropFor Extra) -∗
            regsOwnAt tid { rb with x0 := v } -∗ P_out v -∗
            wpStop Program.pureMem stop tid E rb.x30)) ⊢
      wpStop Program.pureMem stop tid E pc := by
  have ha4 : (pc + 4#64).toNat % 4 = 0 := mod4_add halign (by decide)
  let Post : MtIPropFor Extra := iprop(∀ v : BitVec 64, (£ 1 : MtIPropFor Extra) -∗
    regsOwnAt tid { rb with x0 := v } -∗ P_out v -∗ wpStop Program.pureMem stop tid E rb.x30)
  mt_start as ⟨#hCode, ⟨#hInv, ⟨#hErased, ⟨hLc, ⟨hRegs, ⟨hPin, hK⟩⟩⟩⟩⟩⟩
  dsimp only [CompiledAtomicI64Inv]
  mt_cases hInv as ⟨%ha, #hInvRaw⟩
  mt_apply (wpStop_step_inv_lc (I := compiledAtomicI64Body a J)
    (R := iprop(codeWords pc mtAtomicI64LoadWords ∗ erasedTrace ∗
      regsOwnAt tid rb ∗ P_in ∗ Post))
    hsub .rfl ?_)
  · mt_frame
  · unfold compiledAtomicI64Body
    refine exists_elim_sep_l fun v => ?_
    refine wpOneStepModeStop_div_run_of_tot
      (wpOneStep_ldar64 (Extra := Extra) (v := v) (dq := .own 1) halign
        (by decide : Arm64.decode 0xc8dffc00#32 = some (.ldarStlr .W64 true .x0 .x0))
        (by decide) hx0 ha)
      (R := iprop(J v ∗ codeWords pc mtAtomicI64LoadWords ∗ erasedTrace ∗ P_in ∗ Post))
      ?_ ?_
    · mt_start as ⟨⟨hPt, hJv⟩, ⟨#hC, ⟨#hE, ⟨hR, ⟨hPi, hP⟩⟩⟩⟩⟩
      mt_frame
      mt_apply (codeWords_lookup (pc := pc) (addr := pc) (ws := mtAtomicI64LoadWords) 0 (by decide) (BitVec.add_zero pc).symm)
      mt_exact hC
    · rw [threadContOf_runnable, writeReg64_x0]
      mt_start as ⟨hLc1, ⟨⟨hR1, hPt1⟩, ⟨hJv, ⟨#hC1, ⟨#hE1, ⟨hPi, hP⟩⟩⟩⟩⟩⟩
      mt_apply (entails_cut (hshift v))
      mt_splitl [hJv, hPi]; · mt_frame
      · mt_intro hMod; mt_mod hMod as hRes; mt_cases hRes as ⟨hJnew, hPout⟩
        mt_modintro
        mt_splitl [hPt1, hJnew]
        · mt_exists v; mt_frame
        · mt_step; sync_norm
          dsimp only [Post]
          mt_specialize hP with %v hLc1 hR1 hPout
          mt_exact hP

/-- `mt_atomic_i64_load` (`Timeless` `J`, zero `£ 1` required). -/
public theorem mt_atomic_i64_load_spec {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset}
    {pc a : BitVec 64} {J : BitVec 64 → MtIPropFor Extra} [∀ v, Timeless (J v)]
    {P_in : MtIPropFor Extra} {P_out : BitVec 64 → MtIPropFor Extra}
    {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0) (hsub : N.mask ⊆ E) (hx0 : rb.x0 = a)
    (hshift : ∀ v : BitVec 64,
      iprop(J v ∗ P_in) ⊢ iprop(|={E \ N.mask}=> J v ∗ P_out v)) :
    iprop(codeWords (Extra := Extra) pc mtAtomicI64LoadWords ∗ CompiledAtomicI64Inv N a J ∗
          erasedTrace ∗ regsOwnAt tid rb ∗ P_in ∗
          (∀ v : BitVec 64,
            regsOwnAt tid { rb with x0 := v } -∗ P_out v -∗
            wpStop Program.pureMem stop tid E rb.x30)) ⊢
      wpStop Program.pureMem stop tid E pc := by
  have ha4 : (pc + 4#64).toNat % 4 = 0 := mod4_add halign (by decide)
  let Post : MtIPropFor Extra := iprop(∀ v : BitVec 64,
    regsOwnAt tid { rb with x0 := v } -∗ P_out v -∗ wpStop Program.pureMem stop tid E rb.x30)
  conv => rhs; rw [← wpModeStop_div]
  mt_start as ⟨#hCode, ⟨#hInv, ⟨#hErased, ⟨hRegs, ⟨hPin, hK⟩⟩⟩⟩⟩
  dsimp only [CompiledAtomicI64Inv]
  mt_cases hInv as ⟨%ha, #hInvRaw⟩
  mt_apply (wpModeStop_step_inv (m := .div) (I := compiledAtomicI64Body a J)
    (R := iprop(codeWords pc mtAtomicI64LoadWords ∗ erasedTrace ∗
      regsOwnAt tid rb ∗ P_in ∗ Post))
    hsub .rfl ?_)
  · mt_frame
  · unfold compiledAtomicI64Body
    refine (sep_mono (later_exists_inhabited _) .rfl).trans (exists_elim_sep_l fun v => ?_)
    refine wpOneStepModeStop_timeless_step
      (A := iprop(ptsTo64 a (.own 1) v ∗ J v))
      (R := iprop(codeWords pc mtAtomicI64LoadWords ∗ erasedTrace ∗
        regsOwnAt tid rb ∗ P_in ∗ Post))
      .rfl ?_
    refine wpOneStepModeStop_mode_run_of_tot
      (wpOneStep_ldar64 (Extra := Extra) (v := v) (dq := .own 1) halign
        (by decide : Arm64.decode 0xc8dffc00#32 = some (.ldarStlr .W64 true .x0 .x0))
        (by decide) hx0 ha)
      (R := iprop(J v ∗ codeWords pc mtAtomicI64LoadWords ∗ erasedTrace ∗ P_in ∗ Post))
      ?_ ?_
    · mt_start as ⟨⟨hPt, hJv⟩, ⟨#hC, ⟨#hE, ⟨hR, ⟨hPi, hP⟩⟩⟩⟩⟩
      mt_frame
      mt_apply (codeWords_lookup (pc := pc) (addr := pc) (ws := mtAtomicI64LoadWords) 0 (by decide) (BitVec.add_zero pc).symm)
      mt_exact hC
    · rw [threadContOf_runnable, wpModeStop_div, writeReg64_x0]
      mt_start as ⟨⟨hR1, hPt1⟩, ⟨hJv, ⟨#hC1, ⟨#hE1, ⟨hPi, hP⟩⟩⟩⟩⟩
      mt_apply (entails_cut (hshift v))
      mt_splitl [hJv, hPi]; · mt_frame
      · mt_intro hMod; mt_mod hMod as hRes; mt_cases hRes as ⟨hJnew, hPout⟩
        mt_modintro
        mt_splitl [hPt1, hJnew]
        · mt_modintro; mt_exists v; mt_frame
        · mt_step; sync_norm
          dsimp only [Post]
          mt_specialize hP with %v hR1 hPout
          mt_exact hP

/-! ### 4b. Additive-Sum Convenience Protocol (`AtomicSumInv`) -/

/-- Ghost handle for an additive-sum 64-bit atomic counter backed by two `AuthNatUR` cameras:
    `rem` holds remaining contribution budget `total - done`, `done` holds completed sum `done`. -/
@[ext] public structure AtomicSumHandle where
  rem : GName
  done : GName

/-- `Timeless` predicate for `AtomicSumInv`: couples counter word `v` with `done ≤ total`. -/
public def atomicSumPred {Extra : Nat → Iris.GFunctor} [InConstG Extra AuthNatUR]
    (γ : AtomicSumHandle) (total : Nat) (v : BitVec 64) : MtIPropFor Extra :=
  iprop(∃ done : Nat, ⌜done ≤ total ∧ v = BitVec.ofNat 64 done⌝ ∗
    natAuth γ.rem (total - done) ∗ natAuth γ.done done)

public instance instTimelessAtomicSumPred {Extra : Nat → Iris.GFunctor} [InConstG Extra AuthNatUR]
    (γ : AtomicSumHandle) (total : Nat) (v : BitVec 64) :
    Timeless (atomicSumPred (Extra := Extra) γ total v) := by
  unfold atomicSumPred; infer_instance

/-- Reusable additive-sum atomic counter invariant for target sum `total`. -/
public def AtomicSumInv {Extra : Nat → Iris.GFunctor} [InConstG Extra AuthNatUR]
    (N : AtomSep.MtIris.Namespace) (a : BitVec 64) (γ : AtomicSumHandle) (total : Nat) : MtIPropFor Extra :=
  CompiledAtomicI64Inv N a (atomicSumPred γ total)

public instance instPersistentAtomicSumInv {Extra : Nat → Iris.GFunctor} [InConstG Extra AuthNatUR]
    (N : AtomSep.MtIris.Namespace) (a : BitVec 64) (γ : AtomicSumHandle) (total : Nat) :
    Persistent (AtomicSumInv (Extra := Extra) N a γ total) := by
  unfold AtomicSumInv; infer_instance

/-- Allocate `AtomicSumInv N a γ total` from zero-initialized `ptsTo64 a (.own 1) 0#64`,
    returning the full budget permit `natFrag γ.rem total`. -/
public theorem atomicSum_alloc {Extra : Nat → Iris.GFunctor} [InConstG Extra AuthNatUR]
    (N : AtomSep.MtIris.Namespace) (E : CoPset) {a : BitVec 64} (total : Nat) (ha : a.toNat % 8 = 0) :
    ptsTo64 (Extra := Extra) a (.own 1) 0#64 ⊢
      iprop(|={E}=> ∃ γ : AtomicSumHandle, AtomicSumInv N a γ total ∗ natFrag γ.rem total) := by
  mt_start as hPt
  mt_apply (entails_cut ((natAuth_alloc (Extra := Extra) total).trans (bupd_fupd_bi (E := E))))
  mt_splitl []; · mt_frame
  · mt_intro hM1; mt_mod hM1 as hR1; mt_cases hR1 as ⟨%gRem, ⟨hAuthRem, hFragRem⟩⟩
    mt_apply (entails_cut ((natAuth_alloc (Extra := Extra) 0).trans (bupd_fupd_bi (E := E))))
    mt_splitl []; · mt_frame
    · mt_intro hM2; mt_mod hM2 as hR2; mt_cases hR2 as ⟨%gDone, ⟨hAuthDone, _⟩⟩
      let γ : AtomicSumHandle := ⟨gRem, gDone⟩
      mt_apply (entails_cut (compiledAtomicI64_alloc N E (atomicSumPred γ total) ha))
      mt_splitl [hPt, hAuthRem, hAuthDone]
      · mt_frame; unfold atomicSumPred; mt_exists 0; mt_splitl []
        · mt_pure; exact ⟨Nat.zero_le total, rfl⟩
        · simp only [Nat.sub_zero]; mt_frame
      · mt_intro hM3; mt_mod hM3 as hInv0; mt_cases hInv0 as #hInv
        mt_modintro; mt_exists γ; unfold AtomicSumInv; mt_frame

/-- View shift for `mt_atomic_i64_add` on `AtomicSumInv`: exchanges contribution permit
    `natFrag γ.rem delta` for completion receipt `natFrag γ.done delta`. -/
public theorem atomicSum_add_shift {Extra : Nat → Iris.GFunctor} [InConstG Extra AuthNatUR]
    (E : CoPset) (γ : AtomicSumHandle) (total delta : Nat) (v : BitVec 64) :
    iprop(atomicSumPred (Extra := Extra) γ total v ∗ natFrag γ.rem delta) ⊢
      iprop(|={E}=> atomicSumPred γ total (v + BitVec.ofNat 64 delta) ∗ natFrag γ.done delta) := by
  mt_start as ⟨hPred, hFrag⟩
  dsimp only [atomicSumPred]
  mt_cases hPred as ⟨%done, ⟨%hP, ⟨hAuthRem, hAuthDone⟩⟩⟩
  rcases hP with ⟨hle, hv⟩
  mt_apply (pure_observe (natAuth_frag_le γ.rem (total - done) delta))
  mt_splitl [hAuthRem, hFrag]; · mt_frame
  · mt_intro %hdelta hPair; mt_cases hPair as ⟨hAuthRem, hFrag⟩
    have hremEq : total - done = (total - (done + delta)) + delta := by omega
    rw [hremEq]
    mt_apply (entails_cut ((natAuth_sub γ.rem (total - (done + delta)) delta).trans (bupd_fupd_bi (E := E))))
    mt_splitl [hAuthRem, hFrag]; · mt_frame
    · mt_intro hM1; mt_mod hM1 as hRem'
      mt_apply (entails_cut ((natAuth_add γ.done done delta).trans (bupd_fupd_bi (E := E))))
      mt_splitl [hAuthDone]; · mt_exact hAuthDone
      · mt_intro hM2; mt_mod hM2 as hPair2; mt_cases hPair2 as ⟨hDone', hFragDone⟩
        mt_modintro
        mt_splitl [hRem', hDone']
        · mt_exists (done + delta); mt_splitl []
          · mt_pure; exact ⟨by omega, by rw [hv, BitVec.ofNat_add]⟩
          · mt_frame
        · mt_exact hFragDone

/-- View shift for `mt_atomic_i64_load` on `AtomicSumInv`: holding the full receipt
    `natFrag γ.done total` forces `v = BitVec.ofNat 64 total`. -/
public theorem atomicSum_load_exact_shift {Extra : Nat → Iris.GFunctor} [InConstG Extra AuthNatUR]
    (E : CoPset) (γ : AtomicSumHandle) (total : Nat) (v : BitVec 64) :
    iprop(atomicSumPred (Extra := Extra) γ total v ∗ natFrag γ.done total) ⊢
      iprop(|={E}=> atomicSumPred γ total v ∗ (⌜v = BitVec.ofNat 64 total⌝ ∗ natFrag γ.done total)) := by
  mt_start as ⟨hPred, hFrag⟩
  dsimp only [atomicSumPred]
  mt_cases hPred as ⟨%done, ⟨%hP, ⟨hAuthRem, hAuthDone⟩⟩⟩
  rcases hP with ⟨hle, hv⟩
  mt_apply (pure_observe (natAuth_frag_le γ.done done total))
  mt_splitl [hAuthDone, hFrag]; · mt_frame
  · mt_intro %hge hPair; mt_cases hPair as ⟨hAuthDone, hFrag⟩
    have heq : done = total := by omega
    subst heq
    mt_modintro
    mt_splitl [hAuthRem, hAuthDone]
    · mt_exists done; mt_splitl []
      · mt_pure; exact ⟨hle, hv⟩
      · mt_frame
    · mt_splitl []
      · mt_pure; exact hv
      · mt_exact hFrag

/-! ## 5. WaitGroup (`mt_wg_init`, `mt_wg_add`, `mt_wg_done`, `mt_wg_wait`) -/

/-- `mt_wg_init`: stores `0#32` into `[x0]` and returns, preserving all registers. -/
public theorem mt_wg_init_spec {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    {pc wg : BitVec 64} {old : BitVec 32} {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0) (hx0 : rb.x0 = wg) :
    iprop(codeWords (Extra := Extra) pc mtWgInitWords ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗ ptsTo32 wg (.own 1) old ∗
          (regsOwnAt tid rb -∗ exclMonAt tid none -∗ ptsTo32 wg (.own 1) 0#32 -∗
            wpStop Program.pureMem stop tid E rb.x30)) ⊢
      wpStop Program.pureMem stop tid E pc :=
  mt_mutex_init_spec halign hx0

/-- Ghost handle for a compiled WaitGroup (`CompiledWgInv`). -/
@[ext] public structure CompiledWgHandle where
  added : GName   -- GhostVarUR Nat
  active : GName  -- AuthSetUR Nat
  waiter : GName  -- ExclTokUR

/-- Exclusive adder token tracking how many workers (`0 .. k - 1`) have been added so far. -/
public def WgAdder {Extra : Nat → Iris.GFunctor} [InConstG Extra (GhostVarUR Nat)]
    (γ : CompiledWgHandle) (k : Nat) : MtIPropFor Extra :=
  ghostHalf γ.added k

/-- Exclusive worker token authorizing worker `i` to call `mt_wg_done`. -/
public def WgWorkerTok {Extra : Nat → Iris.GFunctor} [InConstG Extra (AuthSetUR Nat)]
    (γ : CompiledWgHandle) (i : Nat) : MtIPropFor Extra :=
  setElem γ.active i

/-- Exclusive waiter token authorizing one `mt_wg_wait` caller to harvest `bigSepFin M Q`. -/
public def WgWaiter {Extra : Nat → Iris.GFunctor} [InConstG Extra ExclTokUR]
    (γ : CompiledWgHandle) : MtIPropFor Extra :=
  exclTok γ.waiter

public instance instTimelessWgAdder {Extra : Nat → Iris.GFunctor}
    [InConstG Extra (GhostVarUR Nat)] (γ : CompiledWgHandle) (k : Nat) :
    Timeless (WgAdder (Extra := Extra) γ k) := by
  unfold WgAdder; infer_instance

public instance instTimelessWgWorkerTok {Extra : Nat → Iris.GFunctor}
    [InConstG Extra (AuthSetUR Nat)] (γ : CompiledWgHandle) (i : Nat) :
    Timeless (WgWorkerTok (Extra := Extra) γ i) := by
  unfold WgWorkerTok; infer_instance

public instance instTimelessWgWaiter {Extra : Nat → Iris.GFunctor}
    [InConstG Extra ExclTokUR] (γ : CompiledWgHandle) :
    Timeless (WgWaiter (Extra := Extra) γ) := by
  unfold WgWaiter; infer_instance

/-- Cardinality of a boolean mask `S : Fin n → Bool`. -/
private def wgBoolCard : (n : Nat) → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, S => (if S 0 then 1 else 0) + wgBoolCard n (fun i => S i.succ)

/-- Active (added but not yet done) worker indices tracked in `AuthSetUR Nat`. -/
private def wgActiveSet (M added : Nat) (doneMask : Fin M → Bool) (k : Nat) : Prop :=
  ∃ h : k < M, k < added ∧ doneMask ⟨k, h⟩ = false

/-- WaitGroup invariant body for `M` workers with per-worker postconditions `Q`. -/
public def compiledWgBody {Extra : Nat → Iris.GFunctor}
    [InConstG Extra (GhostVarUR Nat)] [InConstG Extra (AuthSetUR Nat)]
    [InConstG Extra ExclTokUR]
    (wg : BitVec 64) (γ : CompiledWgHandle) (M : Nat)
    (Q : Fin M → MtIPropFor Extra) : MtIPropFor Extra :=
  iprop(∃ (added : Nat) (doneMask : Fin M → Bool) (taken : Bool),
    ⌜added ≤ M ∧
      (∀ i : Fin M, doneMask i = true → i.val < added) ∧
      (taken = true → added = M ∧ ∀ i : Fin M, doneMask i = true)⌝ ∗
    ptsTo32 wg (.own 1) (BitVec.ofNat 32 (added - wgBoolCard M doneMask)) ∗
    ghostHalf γ.added added ∗
    setAuth γ.active (wgActiveSet M added doneMask) ∗
    (if taken then exclTok γ.waiter else bigSepSub M doneMask Q))

/-- Persistent WaitGroup invariant in namespace `N` for `M < 2^31` workers with arbitrary
    (possibly non-timeless) per-worker postconditions `Q : Fin M → MtIPropFor Extra`. -/
public def CompiledWgInv {Extra : Nat → Iris.GFunctor}
    [InConstG Extra (GhostVarUR Nat)] [InConstG Extra (AuthSetUR Nat)]
    [InConstG Extra ExclTokUR]
    (N : AtomSep.MtIris.Namespace) (wg : BitVec 64) (γ : CompiledWgHandle) (M : Nat)
    (Q : Fin M → MtIPropFor Extra) : MtIPropFor Extra :=
  iprop(⌜wg.toNat % 4 = 0 ∧ wg.toNat + 4 ≤ USER_VA_LIMIT ∧ M < 2 ^ 31⌝ ∗
    inv N.mask (compiledWgBody wg γ M Q))

public instance instPersistentCompiledWgInv {Extra : Nat → Iris.GFunctor}
    [InConstG Extra (GhostVarUR Nat)] [InConstG Extra (AuthSetUR Nat)]
    [InConstG Extra ExclTokUR]
    (N : AtomSep.MtIris.Namespace) (wg : BitVec 64) (γ : CompiledWgHandle) (M : Nat)
    (Q : Fin M → MtIPropFor Extra) :
    Persistent (CompiledWgInv (Extra := Extra) N wg γ M Q) := by
  unfold CompiledWgInv; infer_instance

private theorem wgBoolCard_false (n : Nat) : wgBoolCard n (fun _ => false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [wgBoolCard] using ih

private theorem wgBoolCard_le (n : Nat) (S : Fin n → Bool) : wgBoolCard n S ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    have h := ih (fun i => S i.succ)
    simp only [wgBoolCard]; cases S 0 <;> simp <;> omega

private theorem wgBoolCard_le_of_lt (n : Nat) (S : Fin n → Bool) (k : Nat)
    (hlt : ∀ i : Fin n, S i = true → i.val < k) : wgBoolCard n S ≤ k := by
  induction n generalizing k with
  | zero => exact Nat.zero_le k
  | succ n ih =>
    simp only [wgBoolCard]
    cases h0 : S 0 with
    | true =>
      have hk0 : 0 < k := hlt 0 h0
      have htail := ih (fun j => S j.succ) (k - 1) fun j hj => by
        have h := hlt j.succ hj; simp at h; omega
      simp; omega
    | false =>
      cases k with
      | zero =>
        have htail : ∀ j : Fin n, S j.succ = false := fun j => by
          cases hj : S j.succ with
          | false => rfl
          | true => have h := hlt j.succ hj; simp at h
        have hzero : wgBoolCard n (fun j => S j.succ) = 0 := by
          have : (fun j : Fin n => S j.succ) = (fun _ => false) := funext htail
          rw [this, wgBoolCard_false]
        simp [hzero]
      | succ k' =>
        have htail := ih (fun j => S j.succ) k' fun j hj => by
          have h := hlt j.succ hj; simp at h; omega
        simp; omega

private theorem wgBoolCard_set_true (n : Nat) (S : Fin n → Bool) (i : Fin n)
    (hfalse : S i = false) :
    wgBoolCard n (fun j => if j = i then true else S j) = wgBoolCard n S + 1 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      simp only [wgBoolCard, ↓reduceIte, hfalse, Bool.false_eq_true]
      have hsub : (fun j : Fin n => if j.succ = 0 then true else S j.succ) =
          (fun j : Fin n => S j.succ) := funext fun j => by simp [Fin.succ_ne_zero]
      rw [hsub]; omega
    | succ i' =>
      have hne : (0 : Fin (n + 1)) ≠ i'.succ := (Fin.succ_ne_zero i').symm
      simp only [wgBoolCard, hne, ↓reduceIte]
      have hsub : (fun j : Fin n => if j.succ = i'.succ then true else S j.succ) =
          (fun j : Fin n => if j = i' then true else S j.succ) :=
        funext fun j => by simp [Fin.succ_inj]
      rw [hsub, ih (fun j => S j.succ) i' hfalse]; omega

private theorem wgBoolCard_eq_all_true (n : Nat) (S : Fin n → Bool)
    (heq : wgBoolCard n S = n) : ∀ i : Fin n, S i = true := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    have hle := wgBoolCard_le n (fun j => S j.succ)
    simp only [wgBoolCard] at heq
    cases h0 : S 0 with
    | false => rw [h0] at heq; simp at heq; omega
    | true =>
      rw [h0] at heq; simp at heq
      have htail := ih (fun j => S j.succ) (by omega)
      intro i
      cases i using Fin.cases with
      | zero => exact h0
      | succ j => exact htail j

/-- Allocate `CompiledWgInv N wg γ M Q` from zero-initialized `ptsTo32 wg (.own 1) 0#32`,
    returning `WgAdder γ 0 ∗ WgWaiter γ`. Works for any `M < 2^31` (including `M = 0`). -/
public theorem compiledWg_alloc {Extra : Nat → Iris.GFunctor}
    [InConstG Extra (GhostVarUR Nat)] [InConstG Extra (AuthSetUR Nat)]
    [InConstG Extra ExclTokUR]
    (N : AtomSep.MtIris.Namespace) (E : CoPset) {wg : BitVec 64} (M : Nat)
    (Q : Fin M → MtIPropFor Extra)
    (halign : wg.toNat % 4 = 0) (hva : wg.toNat + 4 ≤ USER_VA_LIMIT) (hM : M < 2 ^ 31) :
    ptsTo32 (Extra := Extra) wg (.own 1) 0#32 ⊢
      iprop(|={E}=> ∃ γ : CompiledWgHandle,
        CompiledWgInv N wg γ M Q ∗ WgAdder γ 0 ∗ WgWaiter γ) := by
  mt_start as hPt
  mt_apply (entails_cut ((ghostHalf_alloc (Extra := Extra) 0).trans (bupd_fupd_bi (E := E))))
  mt_splitl []; · mt_frame
  · mt_intro hM1; mt_mod hM1 as hR1; mt_cases hR1 as ⟨%gAdd, ⟨hAddIn, hAddOut⟩⟩
    mt_apply (entails_cut ((setAuth_alloc (Extra := Extra) (wgActiveSet M 0 (fun _ => false))).trans (bupd_fupd_bi (E := E))))
    mt_splitl []; · mt_frame
    · mt_intro hM2; mt_mod hM2 as hR2; mt_cases hR2 as ⟨%gAct, hAct⟩
      mt_apply (entails_cut (exclTok_alloc_fupd_bi (Extra := Extra) E))
      mt_splitl []; · mt_frame
      · mt_intro hM3; mt_mod hM3 as hR3; mt_cases hR3 as ⟨%gWait, hWait⟩
        let γ : CompiledWgHandle := ⟨gAdd, gAct, gWait⟩
        have hBody : iprop(ptsTo32 (Extra := Extra) wg (.own 1) 0#32 ∗
            ghostHalf gAdd 0 ∗ setAuth gAct (wgActiveSet M 0 (fun _ => false))) ⊢
            BIBase.later (compiledWgBody wg γ M Q) := by
          mt_start as ⟨hPt0, ⟨hAdd0, hAct0⟩⟩
          mt_modintro; unfold compiledWgBody
          mt_exists (0 : Nat), (fun _ : Fin M => false), false
          mt_splitl []
          · mt_pure; exact ⟨Nat.zero_le M, fun _ h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩
          · simp only [wgBoolCard_false, Nat.sub_zero, Bool.false_eq_true, ↓reduceIte]
            mt_frame; mt_apply (bigSepSub_false M Q).mpr; mt_frame
        mt_apply (entails_cut (hBody.trans (inv_alloc_ns_bi N E (compiledWgBody wg γ M Q))))
        mt_splitl [hPt, hAddIn, hAct]; · mt_frame
        · mt_intro hM4; mt_mod hM4 as hInv0; mt_cases hInv0 as #hInv
          mt_modintro; mt_exists γ
          mt_splitl []
          · unfold CompiledWgInv; mt_splitl []
            · mt_pure; exact ⟨halign, hva, hM⟩
            · mt_exact hInv
          · unfold WgAdder WgWaiter; mt_frame

/-- `mt_wg_add(&wg, 1)`: given `WgAdder γ k` (`k < M`), atomically increments the WaitGroup
    count, advances to `WgAdder γ (k + 1)`, and mints exclusive worker token `WgWorkerTok γ k`.
    Requires zero `£ 1` and works for arbitrary non-timeless `Q`. -/
public theorem mt_wg_add_one_spec {Extra : Nat → Iris.GFunctor}
    [InConstG Extra (GhostVarUR Nat)] [InConstG Extra (AuthSetUR Nat)]
    [InConstG Extra ExclTokUR]
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset}
    {pc wg : BitVec 64} {γ : CompiledWgHandle} {M k : Nat}
    {Q : Fin M → MtIPropFor Extra} {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0) (hsub : N.mask ⊆ E) (hx0 : rb.x0 = wg)
    (hx1 : rb.x1.truncate 32 = 1#32) (hk : k < M) :
    iprop(mtCpuLse ∗ codeWords (Extra := Extra) pc mtWgAddWords ∗ CompiledWgInv N wg γ M Q ∗
          erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗ WgAdder γ k ∗
          (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
            regsOwnAt tid rb' -∗ exclMonAt tid none -∗
            WgAdder γ (k + 1) -∗ WgWorkerTok γ k -∗
            wpStop Program.pureMem stop tid E rb.x30)) ⊢
      wpStop Program.pureMem stop tid E pc := by
  have ha4 : (pc + 4#64).toNat % 4 = 0 := mod4_add halign (by decide)
  let Post : MtIPropFor Extra := iprop(∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
    regsOwnAt tid rb' -∗ exclMonAt tid none -∗ WgAdder γ (k + 1) -∗ WgWorkerTok γ k -∗
    wpStop Program.pureMem stop tid E rb.x30)
  conv => rhs; rw [← wpModeStop_div]
  mt_start as ⟨#hLse, ⟨#hCode, ⟨#hInv, ⟨#hErased, ⟨hRegs, ⟨hExcl, ⟨hAdder, hK⟩⟩⟩⟩⟩⟩⟩
  dsimp only [CompiledWgInv]
  mt_cases hInv as ⟨%hWg, #hInvRaw⟩
  rcases hWg with ⟨hwgAlign, hwgVa, hM⟩
  mt_apply (wpModeStop_step_inv (m := .div) (I := compiledWgBody wg γ M Q)
    (R := iprop(mtCpuLse ∗ codeWords pc mtWgAddWords ∗ erasedTrace ∗
      regsOwnAt tid rb ∗ exclMonAt tid r ∗ WgAdder γ k ∗ Post))
    hsub .rfl ?_)
  · mt_frame
  · unfold compiledWgBody
    refine (sep_mono (later_exists_inhabited _) .rfl).trans (exists_elim_sep_l fun added => ?_)
    refine (sep_mono (later_exists_inhabited _) .rfl).trans (exists_elim_sep_l fun doneMask => ?_)
    refine (sep_mono (later_exists_inhabited _) .rfl).trans (exists_elim_sep_l fun taken => ?_)
    have hSplitLater :
        BIBase.later iprop(⌜added ≤ M ∧ (∀ i : Fin M, doneMask i = true → i.val < added) ∧
            (taken = true → added = M ∧ ∀ i : Fin M, doneMask i = true)⌝ ∗
          ptsTo32 (Extra := Extra) wg (.own 1) (BitVec.ofNat 32 (added - wgBoolCard M doneMask)) ∗
          ghostHalf γ.added added ∗
          setAuth γ.active (wgActiveSet M added doneMask) ∗
          (if taken then exclTok γ.waiter else bigSepSub M doneMask Q)) ⊢
        iprop(BIBase.later iprop(⌜added ≤ M ∧ (∀ i : Fin M, doneMask i = true → i.val < added) ∧
            (taken = true → added = M ∧ ∀ i : Fin M, doneMask i = true)⌝ ∗
          ptsTo32 wg (.own 1) (BitVec.ofNat 32 (added - wgBoolCard M doneMask)) ∗
          ghostHalf γ.added added ∗
          setAuth γ.active (wgActiveSet M added doneMask)) ∗
          BIBase.later (if taken then exclTok γ.waiter else bigSepSub M doneMask Q)) :=
      (later_mono (by mt_start as ⟨h1, ⟨h2, ⟨h3, ⟨h4, h5⟩⟩⟩⟩; mt_frame)).trans later_sep.mp
    refine (sep_mono hSplitLater .rfl).trans ?_
    refine wpOneStepModeStop_timeless_step
      (A := iprop(⌜added ≤ M ∧ (∀ i : Fin M, doneMask i = true → i.val < added) ∧
          (taken = true → added = M ∧ ∀ i : Fin M, doneMask i = true)⌝ ∗
        ptsTo32 wg (.own 1) (BitVec.ofNat 32 (added - wgBoolCard M doneMask)) ∗
        ghostHalf γ.added added ∗
        setAuth γ.active (wgActiveSet M added doneMask)))
      (R := iprop(BIBase.later (if taken then exclTok γ.waiter else bigSepSub M doneMask Q) ∗
        mtCpuLse ∗ codeWords pc mtWgAddWords ∗ erasedTrace ∗
        regsOwnAt tid rb ∗ exclMonAt tid r ∗ WgAdder γ k ∗ Post))
      (by mt_start as ⟨⟨hA, hB⟩, hC⟩; mt_frame) ?_
    refine sep_assoc.mp.trans (pure_elim_sep_l fun ⟨haddedLe, hdoneLt, htaken⟩ => ?_)
    have hCardLe : wgBoolCard M doneMask ≤ added := wgBoolCard_le_of_lt M doneMask added hdoneLt
    have hAddEval : (evalAtomicOp .ADD .W32
        ((BitVec.ofNat 32 (added - wgBoolCard M doneMask)).zeroExtend 64)
        (rb.readReg64 .x1)).truncate 32 =
        BitVec.ofNat 32 ((added + 1) - wgBoolCard M doneMask) := by
      have hx1' : (rb.readReg64 .x1).truncate 32 = 1#32 := hx1
      rw [evalAtomicOp_add_w32 _ 1#32 _ hx1']
      have hsubEq : added - wgBoolCard M doneMask + 1 = added + 1 - wgBoolCard M doneMask := by omega
      rw [← BitVec.ofNat_add, hsubEq]
    refine wpOneStepModeStop_mode_run_of_tot
      (wpOneStep_atomicRmw32 (Extra := Extra)
        (old := BitVec.ofNat 32 (added - wgBoolCard M doneMask))
        (op := .ADD) (acq := true) (rel := true)
        (rs := .x1) (rn := .x0) (rt := .x8) (r := r) halign
        (by decide : Arm64.decode 0xb8e10008#32 = some (.atomicRmw .ADD .W32 true true .x1 .x0 .x8))
        (by decide) hx0 hwgAlign)
      (R := iprop(ghostHalf γ.added added ∗ setAuth γ.active (wgActiveSet M added doneMask) ∗
        BIBase.later (if taken then exclTok γ.waiter else bigSepSub M doneMask Q) ∗
        codeWords pc mtWgAddWords ∗ erasedTrace ∗ WgAdder γ k ∗ Post))
      ?_ ?_
    · mt_start as ⟨⟨hPt, ⟨hAddIn, hAct⟩⟩, ⟨hRest, ⟨#hLse, ⟨#hC, ⟨#hE, ⟨hR, ⟨hEx, ⟨hAd, hP⟩⟩⟩⟩⟩⟩⟩⟩
      mt_frame
      mt_apply (codeWords_lookup (pc := pc) (addr := pc) (ws := mtWgAddWords) 0 (by decide) (by bv_omega))
      mt_exact hC
    · rw [threadContOf_runnable, wpModeStop_div, hAddEval]
      mt_start as ⟨⟨hR1, ⟨hPt1, hEx1⟩⟩, ⟨hAddIn, ⟨hAct, ⟨hPay, ⟨#hC1, ⟨#hE1, ⟨hAddOut, hP⟩⟩⟩⟩⟩⟩⟩
      dsimp only [WgAdder]
      mt_apply (pure_observe (ghostHalf_agree γ.added added k))
      mt_splitl [hAddIn, hAddOut]; · mt_frame
      · mt_intro %hEq hPair; mt_cases hPair as ⟨hAddIn, hAddOut⟩
        cases hEq.symm
        have hNotTaken : taken = false := by
          cases htk : taken with
          | false => rfl
          | true => have := (htaken htk).1; omega
        have hFresh : ¬ wgActiveSet M k doneMask k := fun ⟨_, hlt, _⟩ => Nat.lt_irrefl _ hlt
        have hDoneAt : doneMask ⟨k, hk⟩ = false := by
          cases hd : doneMask ⟨k, hk⟩ with
          | false => rfl
          | true => have := hdoneLt ⟨k, hk⟩ hd; simp at this
        have hSetEq : (fun x => wgActiveSet M k doneMask x ∨ x = k) =
            wgActiveSet M (k + 1) doneMask := by
          funext x; apply propext; constructor
          · rintro (⟨hxM, hxLt, hxF⟩ | rfl)
            · exact ⟨hxM, by omega, hxF⟩
            · exact ⟨hk, Nat.lt_succ_self _, hDoneAt⟩
          · rintro ⟨hxM, hxLt, hxF⟩
            by_cases hxa : x = k
            · exact Or.inr hxa
            · exact Or.inl ⟨hxM, by omega, hxF⟩
        mt_apply (entails_cut ((ghostHalf_update γ.added k k (k + 1)).trans (bupd_fupd_bi (E := E \ N.mask))))
        mt_splitl [hAddIn, hAddOut]; · mt_frame
        · mt_intro hM1; mt_mod hM1 as hP1; mt_cases hP1 as ⟨hAddIn', hAddOut'⟩
          mt_apply (entails_cut ((setAuth_insert γ.active hFresh).trans (bupd_fupd_bi (E := E \ N.mask))))
          mt_splitl [hAct]; · mt_exact hAct
          · mt_intro hM2; mt_mod hM2 as hP2; mt_cases hP2 as ⟨hAct', hTok⟩
            rw [hSetEq]
            mt_modintro
            mt_splitl [hPt1, hAddIn', hAct', hPay]
            · mt_modintro
              mt_exists (k + 1), doneMask, taken
              mt_splitl []
              · mt_pure
                exact ⟨by omega, fun i hi => Nat.lt_succ_of_lt (hdoneLt i hi),
                  fun ht => by rw [hNotTaken] at ht; cases ht⟩
              · mt_frame
            · rw [writeReg_w32_x8]
              mt_step; sync_norm
              dsimp only [Post]
              mt_specialize hP with %{ rb with x8 := (BitVec.ofNat 32 (k - wgBoolCard M doneMask)).zeroExtend 64 }
              mt_apply (entails_cut (pure_intro (PROP := MtIPropFor Extra) (PreservesCalleeRegs.refl rb)))
              mt_splitl []; · mt_frame
              · mt_intro hCs; unfold WgAdder WgWorkerTok
                mt_specialize hP with hCs hR1 hEx1 hAddOut' hTok
                mt_exact hP

/-- `mt_wg_done(&wg)`: given exclusive worker token `WgWorkerTok γ i.val` and postcondition `Q i`,
    atomically decrements the WaitGroup count, deposits `Q i` into `CompiledWgInv N wg γ M Q`,
    wakes waiters via `FUTEX_WAKE_PRIVATE` if the previous count was `1`, and returns preserving
    callee-saved registers with `exclMon = none`. -/
public theorem mt_wg_done_spec {Extra : Nat → Iris.GFunctor}
    [InConstG Extra (GhostVarUR Nat)] [InConstG Extra (AuthSetUR Nat)]
    [InConstG Extra ExclTokUR]
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset}
    {pc wg : BitVec 64} {γ : CompiledWgHandle} {M : Nat} {i : Fin M}
    {Q : Fin M → MtIPropFor Extra} {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0) (hsub : N.mask ⊆ E) (hx0 : rb.x0 = wg) :
    iprop(mtCpuLse ∗ codeWords (Extra := Extra) pc mtWgDoneWords ∗ CompiledWgInv N wg γ M Q ∗
          erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
          WgWorkerTok γ i.val ∗ Q i ∗
          (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
            regsOwnAt tid rb' -∗ exclMonAt tid none -∗
            wpStop Program.pureMem stop tid E rb.x30)) ⊢
      wpStop Program.pureMem stop tid E pc := by
  have ha4 : (pc + 4#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have ha8 : (pc + 8#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have ha12 : (pc + 12#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have ha16 : (pc + 16#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have ha20 : (pc + 20#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have ha24 : (pc + 24#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have ha28 : (pc + 28#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have ha32 : (pc + 32#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have hpc8 : pc + 4#64 + 4#64 = pc + 8#64 := by rw [BitVec.add_assoc]; rfl
  have hpc12 : pc + 8#64 + 4#64 = pc + 12#64 := by rw [BitVec.add_assoc]; rfl
  have hpc16 : pc + 12#64 + 4#64 = pc + 16#64 := by rw [BitVec.add_assoc]; rfl
  have hpc20 : pc + 16#64 + 4#64 = pc + 20#64 := by rw [BitVec.add_assoc]; rfl
  have hpc24 : pc + 20#64 + 4#64 = pc + 24#64 := by rw [BitVec.add_assoc]; rfl
  have hpc28 : pc + 24#64 + 4#64 = pc + 28#64 := by rw [BitVec.add_assoc]; rfl
  have hpc32 : pc + 28#64 + 4#64 = pc + 32#64 := by rw [BitVec.add_assoc]; rfl
  let Post : MtIPropFor Extra := iprop(∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
    regsOwnAt tid rb' -∗ exclMonAt tid none -∗ wpStop Program.pureMem stop tid E rb.x30)
  mt_start as ⟨#hLse, ⟨#hCode, ⟨#hInv, ⟨#hErased, ⟨hRegs, ⟨hExcl, ⟨hTok, ⟨hQi, hK⟩⟩⟩⟩⟩⟩⟩⟩
  dsimp only [CompiledWgInv]
  mt_cases hInv as ⟨%hWg, #hInvRaw⟩
  rcases hWg with ⟨hwgAlign, hwgVa, hM⟩
  mt_step with hLc0; sync_norm
  mt_apply (wpStop_step_inv_lc (I := compiledWgBody wg γ M Q)
    (R := iprop(mtCpuLse ∗ codeWords pc mtWgDoneWords ∗ erasedTrace ∗
      regsOwnAt tid { rb with x8 := 0xffffffff#64 } ∗ exclMonAt tid r ∗
      WgWorkerTok γ i.val ∗ Q i ∗ Post))
    hsub .rfl ?_)
  · mt_frame
  · unfold compiledWgBody
    refine exists_elim_sep_l fun added => exists_elim_sep_l fun doneMask =>
      exists_elim_sep_l fun taken => sep_assoc.mp.trans (pure_elim_sep_l fun ⟨haddedLe, hdoneLt, htaken⟩ => ?_)
    let oldVal : BitVec 32 := BitVec.ofNat 32 (added - wgBoolCard M doneMask)
    let rb1 : MachineRegs := { rb with x8 := 0xffffffff#64 }
    refine wpOneStepModeStop_div_run_of_tot
      (wpOneStep_atomicRmw32 (Extra := Extra) (old := oldVal)
        (op := .ADD) (acq := true) (rel := true)
        (rs := .x8) (rn := .x0) (rt := .x8) (rb := rb1) (r := r) ha4
        (by decide : Arm64.decode 0xb8e80008#32 = some (.atomicRmw .ADD .W32 true true .x8 .x0 .x8))
        (by decide) hx0 hwgAlign)
      (R := iprop(ghostHalf γ.added added ∗ setAuth γ.active (wgActiveSet M added doneMask) ∗
        (if taken then exclTok γ.waiter else bigSepSub M doneMask Q) ∗
        codeWords pc mtWgDoneWords ∗ erasedTrace ∗ WgWorkerTok γ i.val ∗ Q i ∗ Post))
      ?_ ?_
    · mt_start as ⟨⟨hPt, ⟨hAddIn, ⟨hAct, hPay⟩⟩⟩, ⟨#hLse, ⟨#hC, ⟨#hE, ⟨hR, ⟨hEx, ⟨hTk, ⟨hQ, hP⟩⟩⟩⟩⟩⟩⟩⟩
      mt_frame
      mt_apply (codeWords_lookup (pc := pc) (addr := pc + 4#64) (ws := mtWgDoneWords) 1 (by decide) rfl)
      mt_exact hC
    · rw [threadContOf_runnable]
      mt_start as ⟨_, ⟨⟨hR2, ⟨hPt2, hEx2⟩⟩, ⟨hAddIn, ⟨hAct, ⟨hPay, ⟨#hC2, ⟨#hE2, ⟨hTk2, ⟨hQ2, hP2⟩⟩⟩⟩⟩⟩⟩⟩⟩
      dsimp only [WgWorkerTok]
      mt_apply (pure_observe (setAuth_elem_mem γ.active (wgActiveSet M added doneMask) i.val))
      mt_splitl [hAct, hTk2]; · mt_frame
      · mt_intro %hMem hPair; mt_cases hPair as ⟨hAct, hTk2⟩
        obtain ⟨_, hiLt, hiFalse⟩ := hMem
        have hNotTaken : taken = false := by
          cases htk : taken with
          | false => rfl
          | true => have := (htaken htk).2 i; rw [hiFalse] at this; cases this
        subst hNotTaken; simp only [Bool.false_eq_true, ↓reduceIte]
        let doneMask' : Fin M → Bool := fun j => if j = i then true else doneMask j
        have hdoneLt' : ∀ j : Fin M, doneMask' j = true → j.val < added := by
          intro j hj; dsimp only [doneMask'] at hj
          by_cases hji : j = i
          · subst hji; exact hiLt
          · simp only [hji, ↓reduceIte] at hj; exact hdoneLt j hj
        have hCard' : wgBoolCard M doneMask' = wgBoolCard M doneMask + 1 :=
          wgBoolCard_set_true M doneMask i hiFalse
        have hCard'Le : wgBoolCard M doneMask' ≤ added := wgBoolCard_le_of_lt M doneMask' added hdoneLt'
        have hSubVal : (evalAtomicOp .ADD .W32 (oldVal.zeroExtend 64) (rb1.readReg64 .x8)).truncate 32 =
            BitVec.ofNat 32 (added - wgBoolCard M doneMask') := by
          rw [evalAtomicOp_add_w32 _ 0xffffffff#32 _ (by simp [rb1, MachineRegs.readReg64, MachineRegs.readGpr])]
          have hstep : added - wgBoolCard M doneMask = (added - wgBoolCard M doneMask') + 1 := by omega
          dsimp only [oldVal]; rw [hstep, BitVec.ofNat_add]; bv_omega
        rw [hSubVal]
        have hSetDelEq : (fun x => wgActiveSet M added doneMask x ∧ x ≠ i.val) =
            wgActiveSet M added doneMask' := by
          funext x; apply propext; constructor
          · rintro ⟨⟨hxM, hxLt, hxF⟩, hne⟩
            refine ⟨hxM, hxLt, ?_⟩
            dsimp only [doneMask']
            have hfinNe : (⟨x, hxM⟩ : Fin M) ≠ i := fun h => hne (congrArg Fin.val h)
            simp only [hfinNe, ↓reduceIte]; exact hxF
          · rintro ⟨hxM, hxLt, hxF⟩
            dsimp only [doneMask'] at hxF
            by_cases hfinEq : (⟨x, hxM⟩ : Fin M) = i
            · simp only [hfinEq, ↓reduceIte] at hxF; cases hxF
            · simp only [hfinEq, ↓reduceIte] at hxF
              exact ⟨⟨hxM, hxLt, hxF⟩, fun h => hfinEq (Fin.ext h)⟩
        mt_apply (entails_cut ((setAuth_delete γ.active (wgActiveSet M added doneMask) i.val).trans
          (bupd_fupd_bi (E := E \ N.mask))))
        mt_splitl [hAct, hTk2]; · mt_frame
        · mt_intro hM1; mt_mod hM1 as hAct'
          rw [hSetDelEq]
          mt_modintro
          mt_splitl [hPt2, hAddIn, hAct', hPay, hQ2]
          · mt_exists added, doneMask', false
            mt_splitl []
            · mt_pure; exact ⟨haddedLe, hdoneLt', fun h => by cases h⟩
            · simp only [Bool.false_eq_true, ↓reduceIte]
              mt_frame
              mt_apply (bigSepSub_insert Q i hiFalse).mp
              mt_frame
          · rw [hpc8, show rb1.writeReg .W32 .x8 (oldVal.zeroExtend 64) =
                { rb with x8 := oldVal.zeroExtend 64 } from by
                simpa [rb1] using writeReg_w32_x8 rb1 oldVal]
            let rb2 : MachineRegs := { rb with x8 := oldVal.zeroExtend 64 }
            let ps2 : PState :=
              (AtomSep.evalAddSubNoCarry .W32 .SUBS (oldVal.zeroExtend 64) 1#64).2.getD rb.pstate
            have hevCmp : evalPureWord? (pc + 8#64) 0x7100051f#32 rb2 =
                some (pc + 12#64, { rb2 with pstate := ps2 }) := by
              dsimp only [evalPureWord?]
              rw [show Arm64.decode 0x7100051f#32 = some (.addSubImm .W32 .SUBS .xzr .x8 1#12 false) by decide]
              simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure,
                AtomSep.evalAddSubNoCarry, AtomSep.applyOptPState, MachineRegs.readReg,
                MachineRegs.readReg32, MachineRegs.readReg64, MachineRegs.readGpr,
                MachineRegs.writeReg, MachineRegs.writeReg64,
                MachineRegs.setPState, rb2, ps2, hpc12]
            mt_apply (wpStop_pure_at pc mtWgDoneWords 2 rb2 ha8 (by decide) rfl hevCmp)
            mt_frame; mt_intro _ hR2
            have hps2Z : ps2.z = (oldVal == 1#32) := by
              have hr : (oldVal.zeroExtend 64).truncate 32 = oldVal := by
                apply BitVec.eq_of_toNat_eq; simp
              have h1 : (1#64 : BitVec 64).truncate 32 = 1#32 := rfl
              simp only [ps2, AtomSep.evalAddSubNoCarry, Option.getD_some, hr, h1]
              exact AtomSep.subPState_z oldVal 1#32
            by_cases hOld1 : oldVal = 1#32
            · have hzTrue : ps2.z = true := by rw [hps2Z, hOld1]; rfl
              have hevBne : evalPureWord? (pc + 12#64) 0x540000a1#32 { rb2 with pstate := ps2 } =
                  some (pc + 16#64, { rb2 with pstate := ps2 }) := by
                dsimp only [evalPureWord?]
                rw [show Arm64.decode 0x540000a1#32 = some (.bCond .NE 0x14#64) by decide]
                simp [isPureRegInstr, AtomSep.evalPureInstr?, AsmCore.ConditionHolds, hzTrue, hpc16]
              mt_apply (wpStop_pure_at pc mtWgDoneWords 3 { rb2 with pstate := ps2 } ha12 (by decide) rfl hevBne)
              mt_frame; mt_intro _ hR3
              have hevW1 : evalPureWord? (pc + 16#64) 0x52801021#32 { rb2 with pstate := ps2 } =
                  some (pc + 20#64, { rb2 with pstate := ps2, x1 := 0x81#64 }) := by
                dsimp only [evalPureWord?]
                rw [show Arm64.decode 0x52801021#32 = some (.moveWide .W32 .MOVZ .x1 0x81#16 0) by decide]
                simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalMoveWidePure,
                  MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr, hpc20]
              mt_apply (wpStop_pure_at pc mtWgDoneWords 4 { rb2 with pstate := ps2 } ha16 (by decide) rfl hevW1)
              mt_frame; mt_intro _ hR4
              have hevW2 : evalPureWord? (pc + 20#64) 0x12b00002#32 { rb2 with pstate := ps2, x1 := 0x81#64 } =
                  some (pc + 24#64, { rb2 with pstate := ps2, x1 := 0x81#64, x2 := 0x7fffffff#64 }) := by
                dsimp only [evalPureWord?]
                rw [show Arm64.decode 0x12b00002#32 = some (.moveWide .W32 .MOVN .x2 0x8000#16 16) by decide]
                simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalMoveWidePure,
                  MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr, hpc24]
              mt_apply (wpStop_pure_at pc mtWgDoneWords 5 { rb2 with pstate := ps2, x1 := 0x81#64 } ha20 (by decide) rfl hevW2)
              mt_frame; mt_intro _ hR5
              have hevW8 : evalPureWord? (pc + 24#64) 0x52800c48#32
                  { rb2 with pstate := ps2, x1 := 0x81#64, x2 := 0x7fffffff#64 } =
                  some (pc + 28#64, { rb2 with pstate := ps2, x1 := 0x81#64, x2 := 0x7fffffff#64, x8 := 98#64 }) := by
                dsimp only [evalPureWord?]
                rw [show Arm64.decode 0x52800c48#32 = some (.moveWide .W32 .MOVZ .x8 98#16 0) by decide]
                simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalMoveWidePure,
                  MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr, hpc28]
              mt_apply (wpStop_pure_at pc mtWgDoneWords 6 { rb2 with pstate := ps2, x1 := 0x81#64, x2 := 0x7fffffff#64 } ha24 (by decide) rfl hevW8)
              mt_frame; mt_intro _ hR6
              let rbSvc : MachineRegs :=
                { rb2 with pstate := ps2, x1 := 0x81#64, x2 := 0x7fffffff#64, x8 := 98#64 }
              mt_apply (wpStop_futex_wake_private_lc (prog := Program.pureMem) (stop := stop)
                (tid := tid) (E := E) (pc := pc + 28#64) (uaddr := wg) (rb := rbSvc)
                (F := iprop(codeWords pc mtWgDoneWords ∗ erasedTrace ∗ exclMonAt tid none ∗ Post))
                rfl ha28 rfl (by simp [rbSvc, FUTEX_WAKE_PRIVATE])
                hx0 hwgAlign hwgVa .rfl fun woke _ => ?_)
              · mt_frame
                mt_apply (codeWords_lookup (pc := pc) (addr := pc + 28#64) (ws := mtWgDoneWords) 7 (by decide) rfl)
                mt_exact hC2
              · rw [hpc32]
                mt_start as ⟨_, ⟨hR8, ⟨#hC8, ⟨#hE8, ⟨hEx8, hP8⟩⟩⟩⟩⟩
                mt_apply (wpStop_ret_at pc mtWgDoneWords 8 { rbSvc with x0 := BitVec.ofNat 64 woke } ha32 (by decide) rfl)
                mt_frame; mt_intro hR9
                dsimp only [Post]
                mt_specialize hP8 with %{ rbSvc with x0 := BitVec.ofNat 64 woke }
                mt_apply (entails_cut (pure_intro (PROP := MtIPropFor Extra) (PreservesCalleeRegs.refl rb)))
                mt_splitl []; · mt_frame
                · mt_intro hCs; mt_specialize hP8 with hCs hR9 hEx8; mt_exact hP8
            · have hzFalse : ps2.z = false := by rw [hps2Z]; exact beq_false_of_ne hOld1
              have hevBne : evalPureWord? (pc + 12#64) 0x540000a1#32 { rb2 with pstate := ps2 } =
                  some (pc + 32#64, { rb2 with pstate := ps2 }) := by
                dsimp only [evalPureWord?]
                rw [show Arm64.decode 0x540000a1#32 = some (.bCond .NE 0x14#64) by decide]
                have h32 : pc + 12#64 + 0x14#64 = pc + 32#64 := by rw [BitVec.add_assoc]; rfl
                simp [isPureRegInstr, AtomSep.evalPureInstr?, AsmCore.ConditionHolds, hzFalse, h32]
              mt_apply (wpStop_pure_at pc mtWgDoneWords 3 { rb2 with pstate := ps2 } ha12 (by decide) rfl hevBne)
              mt_frame; mt_intro _ hR3
              mt_apply (wpStop_ret_at pc mtWgDoneWords 8 { rb2 with pstate := ps2 } ha32 (by decide) rfl)
              mt_frame; mt_intro hR4
              dsimp only [Post]
              mt_specialize hP2 with %{ rb2 with pstate := ps2 }
              mt_apply (entails_cut (pure_intro (PROP := MtIPropFor Extra) (PreservesCalleeRegs.refl rb)))
              mt_splitl []; · mt_frame
              · mt_intro hCs; mt_specialize hP2 with hCs hR4 hEx2; mt_exact hP2

/-- Single-step `LDAR` poll on `CompiledWgInv` when all `M` workers have been added (`WgAdder γ M`)
    and `WgWaiter γ` is held: if `v = 0#32`, transitions `taken := true` and extracts `bigSepFin M Q`;
    if `v ≠ 0#32`, retains `WgAdder γ M ∗ WgWaiter γ`. -/
private theorem compiledWg_ldar_poll_step_lc {Extra : Nat → Iris.GFunctor}
    [InConstG Extra (GhostVarUR Nat)] [InConstG Extra (AuthSetUR Nat)]
    [InConstG Extra ExclTokUR]
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset}
    {pc wg : BitVec 64} {word : BitVec 32} {rn rt : Reg}
    {γ : CompiledWgHandle} {M : Nat} {Q : Fin M → MtIPropFor Extra}
    {rb : MachineRegs} {P F : MtIPropFor Extra}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldarStlr .W32 true rn rt))
    (hrn : rn ≠ .sp) (hea : rb.readReg64 rn = wg) (hsub : N.mask ⊆ E)
    (hsplit : P ⊢ iprop(CompiledWgInv N wg γ M Q ∗ (£ 1 : MtIPropFor Extra) ∗
      codeWord pc word ∗ regsOwnAt tid rb ∗ erasedTrace ∗ WgAdder γ M ∗ WgWaiter γ ∗ F))
    (hzero : iprop((£ 1 : MtIPropFor Extra) ∗
      regsOwnAt tid (rb.writeReg .W32 rt 0#64) ∗ WgAdder γ M ∗ bigSepFin M Q ∗ F) ⊢
      wpStop Program.pureMem stop tid E (pc + 4#64))
    (hnonzero : ∀ v : BitVec 32, v ≠ 0#32 →
      iprop((£ 1 : MtIPropFor Extra) ∗
        regsOwnAt tid (rb.writeReg .W32 rt (v.zeroExtend 64)) ∗
        WgAdder γ M ∗ WgWaiter γ ∗ F) ⊢
        wpStop Program.pureMem stop tid E (pc + 4#64)) :
    P ⊢ wpStop Program.pureMem stop tid E pc := by
  refine hsplit.trans ?_
  unfold CompiledWgInv
  refine sep_assoc.mp.trans (pure_elim_sep_l fun ⟨hwgAlign, _, hM⟩ => ?_)
  refine wpStop_step_inv_lc (I := compiledWgBody wg γ M Q)
    (R := iprop(codeWord pc word ∗ regsOwnAt tid rb ∗ erasedTrace ∗ WgAdder γ M ∗ WgWaiter γ ∗ F))
    hsub .rfl ?_
  unfold compiledWgBody
  refine exists_elim_sep_l fun added => exists_elim_sep_l fun doneMask =>
    exists_elim_sep_l fun taken => sep_assoc.mp.trans (pure_elim_sep_l fun ⟨haddedLe, hdoneLt, htaken⟩ => ?_)
  let v : BitVec 32 := BitVec.ofNat 32 (added - wgBoolCard M doneMask)
  refine wpOneStepModeStop_div_run_of_tot
    (wpOneStep_ldar32 (Extra := Extra) (v := v) (dq := .own 1) halign hdec hrn hea hwgAlign)
    (R := iprop(ghostHalf γ.added added ∗ setAuth γ.active (wgActiveSet M added doneMask) ∗
      (if taken then exclTok γ.waiter else bigSepSub M doneMask Q) ∗
      WgAdder γ M ∗ WgWaiter γ ∗ F))
    (by mt_start as ⟨⟨hPt, ⟨hAdd, ⟨hAct, hPay⟩⟩⟩, ⟨#hC, ⟨hR, ⟨#hE, ⟨hAd, ⟨hW, hF⟩⟩⟩⟩⟩⟩; mt_frame) ?_
  rw [threadContOf_runnable]
  mt_start as ⟨hLc1, ⟨⟨hR1, hPt1⟩, ⟨hAddIn, ⟨hAct, ⟨hPay, ⟨hAddOut, ⟨hWait, hF⟩⟩⟩⟩⟩⟩⟩
  dsimp only [WgAdder]
  mt_apply (pure_observe (ghostHalf_agree γ.added added M))
  mt_splitl [hAddIn, hAddOut]; · mt_frame
  · mt_intro %hEq hPair; mt_cases hPair as ⟨hAddIn, hAddOut⟩
    subst added
    cases taken with
    | true =>
      simp only [↓reduceIte]
      dsimp only [WgWaiter]
      mt_apply (pure_observe (exclTok_exclusive γ.waiter))
      mt_splitl [hPay, hWait]; · mt_frame
      · mt_intro %hFalse _; exact False.elim hFalse
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hCardLe : wgBoolCard M doneMask ≤ M := wgBoolCard_le_of_lt M doneMask M hdoneLt
      by_cases hv : v = 0#32
      · have hCardEq : wgBoolCard M doneMask = M := by
          have hvNat : (M - wgBoolCard M doneMask) % 2 ^ 32 = 0 := by
            have h := congrArg BitVec.toNat hv
            simpa [v] using h
          have hlt : M - wgBoolCard M doneMask < 2 ^ 32 := by omega
          rw [Nat.mod_eq_of_lt hlt] at hvNat
          omega
        have hallDone : ∀ j : Fin M, doneMask j = true :=
          wgBoolCard_eq_all_true M doneMask hCardEq
        mt_modintro
        mt_splitl [hPt1, hAddIn, hAct, hWait]
        · mt_exists M, doneMask, true
          mt_splitl []
          · mt_pure; exact ⟨haddedLe, hdoneLt, fun _ => ⟨rfl, hallDone⟩⟩
          · simp only [↓reduceIte]; dsimp only [WgWaiter]; mt_frame
        · rw [hv, show (0#32 : BitVec 32).zeroExtend 64 = 0#64 from rfl]
          mt_apply hzero
          unfold WgAdder; mt_frame
          mt_apply (bigSepSub_true M Q).mp
          rw [bigSepSub_congr Q hallDone]
          mt_exact hPay
      · mt_modintro
        mt_splitl [hPt1, hAddIn, hAct, hPay]
        · mt_exists M, doneMask, false
          mt_splitl []
          · mt_pure; exact ⟨haddedLe, hdoneLt, fun h => by cases h⟩
          · simp only [Bool.false_eq_true, ↓reduceIte]; mt_frame
        · mt_apply (hnonzero v hv)
          unfold WgAdder; mt_frame

/-- `mt_wg_wait(&wg)`: given `£ 1`, `WgAdder γ M`, and `WgWaiter γ`, waits until all `M`
    workers have called `mt_wg_done` (supporting `M = 0`, fast path, and slow `FUTEX_WAIT_PRIVATE`
    retry loop) and delivers `bigSepFin M Q` (arbitrary possibly non-timeless `Q`), preserving
    callee-saved registers. -/
public theorem mt_wg_wait_spec {Extra : Nat → Iris.GFunctor}
    [InConstG Extra (GhostVarUR Nat)] [InConstG Extra (AuthSetUR Nat)]
    [InConstG Extra ExclTokUR]
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset}
    {pc wg : BitVec 64} {γ : CompiledWgHandle} {M : Nat}
    {Q : Fin M → MtIPropFor Extra} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0) (hsub : N.mask ⊆ E) (hx0 : rb.x0 = wg) :
    iprop(codeWords (Extra := Extra) pc mtWgWaitWords ∗ CompiledWgInv N wg γ M Q ∗
          erasedTrace ∗ (£ 1 : MtIPropFor Extra) ∗ regsOwnAt tid rb ∗
          WgAdder γ M ∗ WgWaiter γ ∗
          (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
            regsOwnAt tid rb' -∗ WgAdder γ M -∗ bigSepFin M Q -∗
            wpStop Program.pureMem stop tid E rb.x30)) ⊢
      wpStop Program.pureMem stop tid E pc := by
  have ha4 : (pc + 4#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have ha8 : (pc + 8#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have ha12 : (pc + 12#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have ha16 : (pc + 0x10#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have ha20 : (pc + 0x14#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have ha24 : (pc + 0x18#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have ha28 : (pc + 0x1c#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have ha32 : (pc + 0x20#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have ha36 : (pc + 0x24#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have ha40 : (pc + 0x28#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have hpc8 : pc + 4#64 + 4#64 = pc + 8#64 := by rw [BitVec.add_assoc]; rfl
  have hpc12 : pc + 8#64 + 4#64 = pc + 12#64 := by rw [BitVec.add_assoc]; rfl
  have hpc16 : pc + 12#64 + 4#64 = pc + 0x10#64 := by rw [BitVec.add_assoc]; rfl
  have hpc20 : pc + 0x10#64 + 4#64 = pc + 0x14#64 := by rw [BitVec.add_assoc]; rfl
  have hpc24 : pc + 0x14#64 + 4#64 = pc + 0x18#64 := by rw [BitVec.add_assoc]; rfl
  have hpc28 : pc + 0x18#64 + 4#64 = pc + 0x1c#64 := by rw [BitVec.add_assoc]; rfl
  have hpc32 : pc + 0x1c#64 + 4#64 = pc + 0x20#64 := by rw [BitVec.add_assoc]; rfl
  have hpc36 : pc + 0x20#64 + 4#64 = pc + 0x24#64 := by rw [BitVec.add_assoc]; rfl
  have hpc40 : pc + 0x24#64 + 4#64 = pc + 0x28#64 := by rw [BitVec.add_assoc]; rfl
  have hpcLoop : pc + 0x24#64 - 0x14#64 = pc + 0x10#64 := by
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  have hpcFast : pc + 4#64 + 0x24#64 = pc + 0x28#64 := by rw [BitVec.add_assoc]; rfl
  let Post : MtIPropFor Extra := iprop(∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
    regsOwnAt tid rb' -∗ WgAdder γ M -∗ bigSepFin M Q -∗ wpStop Program.pureMem stop tid E rb.x30)
  let rbSlowBase : MachineRegs := { rb with x3 := 0#64, x9 := wg }
  let SlowLoop : MtIPropFor Extra := iprop(∀ (x0v x1v x2v x8v : BitVec 64),
    (£ 1 : MtIPropFor Extra) -∗
    regsOwnAt tid { rbSlowBase with x0 := x0v, x1 := x1v, x2 := x2v, x8 := x8v } -∗
    WgAdder γ M -∗ WgWaiter γ -∗ Post -∗
    wpStop Program.pureMem stop tid E (pc + 0x10#64))
  have hSlowLoop : iprop(codeWords (Extra := Extra) pc mtWgWaitWords ∗
      CompiledWgInv N wg γ M Q ∗ erasedTrace) ⊢ SlowLoop := by
    mt_start as ⟨#hCode, ⟨#hInv, #hErased⟩⟩
    mt_loeb as IH
    dsimp only [SlowLoop]
    mt_intro %x0v %x1v %x2v %x8v hLc hRegs hAdder hWaiter hK
    mt_step; sync_norm; rw [hpc20]; mt_step; sync_norm; rw [hpc24]; mt_step with hLc3; sync_norm; rw [hpc28]
    dsimp only [CompiledWgInv]
    mt_cases hInv as ⟨%hWg, #hInvRaw⟩
    rcases hWg with ⟨hwgAlign, hwgVa, hM⟩
    let rbSvc : MachineRegs := { rbSlowBase with x0 := wg, x1 := 0x80#64, x2 := x2v, x8 := 98#64 }
    have hOpenWait : compiledWgBody (Extra := Extra) wg γ M Q ⊢
        iprop(∃ v : BitVec 32, ptsTo32 wg (.own 1) v ∗
          (ptsTo32 wg (.own 1) v -∗ compiledWgBody wg γ M Q)) := by
      unfold compiledWgBody
      mt_start as ⟨%added, ⟨%doneMask, ⟨%taken, ⟨%hPure, ⟨hPt, ⟨hAdd, ⟨hAct, hPay⟩⟩⟩⟩⟩⟩⟩
      mt_exists (BitVec.ofNat 32 (added - wgBoolCard M doneMask))
      mt_splitl [hPt]; · mt_exact hPt
      · mt_intro hPt'
        mt_exists added, doneMask, taken
        mt_splitl []; · mt_pure; exact hPure
        · mt_frame
    mt_apply (wpStop_futex_wait_inv_lc (prog := Program.pureMem) (stop := stop)
      (tid := tid) (N := N.mask) (E := E) (pc := pc + 0x1c#64) (uaddr := wg) (dq := .own 1)
      (rb := rbSvc) (I := compiledWgBody wg γ M Q)
      (R := iprop(codeWords pc mtWgWaitWords ∗ CompiledWgInv N wg γ M Q ∗
        erasedTrace ∗ WgAdder γ M ∗ WgWaiter γ ∗ SlowLoop ∗ Post))
      rfl ha28 rfl (by simp [rbSvc, FUTEX_WAIT]) rfl rfl
      hwgAlign hwgVa hsub .rfl hOpenWait fun ret _ => ?_)
    · mt_frame; mt_splitl []
      · mt_apply (codeWords_lookup (pc := pc) (addr := pc + 0x1c#64) (ws := mtWgWaitWords) 7 (by decide) rfl)
        mt_exact hCode
      · unfold CompiledWgInv; mt_splitl []
        · mt_pure; exact ⟨hwgAlign, hwgVa, hM⟩
        · mt_exact hInv_2
    · rw [hpc32]
      mt_start as ⟨hLc4, ⟨hRegs4, ⟨#hCode4, ⟨#hInv4, ⟨#hErased4, ⟨hAdder4, ⟨hWaiter4, ⟨hIH4, hK4⟩⟩⟩⟩⟩⟩⟩⟩
      mt_apply (compiledWg_ldar_poll_step_lc (stop := stop) (tid := tid) (N := N) (E := E)
        (pc := pc + 0x20#64) (wg := wg) (word := 0x88dffd22#32) (rn := .x9) (rt := .x2)
        (γ := γ) (M := M) (Q := Q) (rb := { rbSvc with x0 := ret })
        (F := iprop(codeWords pc mtWgWaitWords ∗ erasedTrace ∗ SlowLoop ∗ Post))
        ha32 (by decide) (by decide) rfl hsub .rfl ?_ fun v hv => ?_)
      · mt_frame
        mt_apply (codeWords_lookup (pc := pc) (addr := pc + 0x20#64) (ws := mtWgWaitWords) 8 (by decide) rfl)
        mt_exact hCode4
      · let rbDone : MachineRegs := { rbSlowBase with x0 := ret, x1 := 0x80#64, x2 := 0#64, x8 := 98#64 }
        have hrbDone : ({ rbSvc with x0 := ret }).writeReg .W32 .x2 0#64 = rbDone := by
          simp [rbSvc, rbDone, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]
        rw [hpc36, hrbDone]
        mt_start as ⟨_, ⟨hRegs5, ⟨hAdder5, ⟨hBigQ, ⟨#hCode5, ⟨#hErased5, ⟨_, hK5⟩⟩⟩⟩⟩⟩⟩
        have hevCbnz0 : evalPureWord? (pc + 0x24#64) 0x35ffff62#32 rbDone =
            some (pc + 0x28#64, rbDone) := by
          dsimp only [evalPureWord?]
          rw [show Arm64.decode 0x35ffff62#32 = some (.cbz .W32 true .x2 0xffffffffffffffec#64) by decide]
          simp [isPureRegInstr, AtomSep.evalPureInstr?, MachineRegs.readReg, MachineRegs.readReg32,
            MachineRegs.readReg64, MachineRegs.readGpr, rbDone, hpc40]
        mt_apply (wpStop_pure_at pc mtWgWaitWords 9 rbDone ha36 (by decide) rfl hevCbnz0)
        mt_frame; mt_intro _ hRegs6
        mt_apply (wpStop_ret_at pc mtWgWaitWords 10 rbDone ha40 (by decide) rfl)
        mt_frame; mt_intro hRegs7
        dsimp only [Post]
        mt_specialize hK5 with %rbDone
        mt_apply (entails_cut (pure_intro (PROP := MtIPropFor Extra) (PreservesCalleeRegs.refl rb)))
        mt_splitl []; · mt_frame
        · mt_intro hCs; mt_specialize hK5 with hCs hRegs7 hAdder5 hBigQ; mt_exact hK5
      · let rbRetry : MachineRegs := { rbSlowBase with x0 := ret, x1 := 0x80#64, x2 := v.zeroExtend 64, x8 := 98#64 }
        have hrbRetry : ({ rbSvc with x0 := ret }).writeReg .W32 .x2 (v.zeroExtend 64) = rbRetry := by
          simp [rbSvc, rbRetry, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]
        rw [hpc36, hrbRetry]
        mt_start as ⟨_, ⟨hRegs5, ⟨hAdder5, ⟨hWaiter5, ⟨#hCode5, ⟨#hErased5, ⟨hIH5, hK5⟩⟩⟩⟩⟩⟩⟩
        mt_apply (wpStop_pure_at pc mtWgWaitWords 9 rbRetry ha36 (by decide) rfl
          (eval_cbnz_w2_m14_nz (rb := rbRetry) (by simpa [rbRetry] using hv)))
        mt_frame; mt_intro hLc6 hRegs6
        rw [hpcLoop]
        dsimp only [SlowLoop]
        mt_specialize hIH5 with %ret %0x80#64 %(v.zeroExtend 64) %98#64 hLc6 hRegs6 hAdder5 hWaiter5 hK5
        mt_exact hIH5
  mt_start as ⟨#hCode, ⟨#hInv, ⟨#hErased, ⟨hLc, ⟨hRegs, ⟨hAdder, ⟨hWaiter, hK⟩⟩⟩⟩⟩⟩⟩
  mt_apply (compiledWg_ldar_poll_step_lc (stop := stop) (tid := tid) (N := N) (E := E)
    (pc := pc) (wg := wg) (word := 0x88dffc02#32) (rn := .x0) (rt := .x2)
    (γ := γ) (M := M) (Q := Q) (rb := rb)
    (F := iprop(codeWords pc mtWgWaitWords ∗ CompiledWgInv N wg γ M Q ∗ erasedTrace ∗ Post))
    halign (by decide) (by decide) hx0 hsub .rfl ?_ fun v hv => ?_)
  · mt_frame
    mt_apply (codeWords_lookup (pc := pc) (addr := pc) (ws := mtWgWaitWords) 0 (by decide) (BitVec.add_zero pc).symm)
    mt_exact hCode
  · rw [show rb.writeReg .W32 .x2 0#64 = { rb with x2 := 0#64 } from by
      simpa using writeReg_w32_x2 rb 0#32]
    mt_start as ⟨_, ⟨hRegs1, ⟨hAdder1, ⟨hBigQ, ⟨#hCode1, ⟨#hInv1, ⟨#hErased1, hK1⟩⟩⟩⟩⟩⟩⟩
    have hevCbz0 : evalPureWord? (pc + 4#64) 0x34000122#32 { rb with x2 := 0#64 } =
        some (pc + 0x28#64, { rb with x2 := 0#64 }) := by
      dsimp only [evalPureWord?]
      rw [show Arm64.decode 0x34000122#32 = some (.cbz .W32 false .x2 0x24#64) by decide]
      simp [isPureRegInstr, AtomSep.evalPureInstr?, MachineRegs.readReg, MachineRegs.readReg32,
        MachineRegs.readReg64, MachineRegs.readGpr, hpcFast]
    mt_apply (wpStop_pure_at pc mtWgWaitWords 1 { rb with x2 := 0#64 } ha4 (by decide) rfl hevCbz0)
    mt_frame; mt_intro _ hRegs2
    mt_apply (wpStop_ret_at pc mtWgWaitWords 10 { rb with x2 := 0#64 } ha40 (by decide) rfl)
    mt_frame; mt_intro hRegs3
    dsimp only [Post]
    mt_specialize hK1 with %{ rb with x2 := 0#64 }
    mt_apply (entails_cut (pure_intro (PROP := MtIPropFor Extra) (PreservesCalleeRegs.refl rb)))
    mt_splitl []; · mt_frame
    · mt_intro hCs; mt_specialize hK1 with hCs hRegs3 hAdder1 hBigQ; mt_exact hK1
  · rw [show rb.writeReg .W32 .x2 (v.zeroExtend 64) = { rb with x2 := v.zeroExtend 64 } from
      writeReg_w32_x2 rb v]
    mt_start as ⟨_, ⟨hRegs1, ⟨hAdder1, ⟨hWaiter1, ⟨#hCode1, ⟨#hInv1, ⟨#hErased1, hK1⟩⟩⟩⟩⟩⟩⟩
    mt_step using (eval_cbz_w2_p24_nz (rb := { rb with x2 := v.zeroExtend 64 }) (by simpa using hv))
    rw [hpc8]; mt_step; sync_norm; rw [hpc12]; mt_step with hLc4; sync_norm; rw [hpc16, hx0]
    mt_apply (entails_cut hSlowLoop)
    mt_splitl []; · mt_frame
    · mt_intro hSL
      dsimp only [SlowLoop]
      mt_specialize hSL with %wg %rb.x1 %(v.zeroExtend 64) %rb.x8 hLc4 hRegs1 hAdder1 hWaiter1 hK1
      mt_exact hSL

end CaseStudies.MiniThreadRT.Proofs.Runtime
