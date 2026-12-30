/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Concurrent.Lib.SpinLock
public import ProofLib.Arm64.Concurrent.Lib.SyscallSteps
import Iris.BI.DerivedLaws
import Iris.BI.DerivedLawsLater

/-!
# Verified Futex-Backed Synchronization Primitives (`ProofLib.Arm64.Concurrent.Lib.FutexSync`)

- **Layer / Role**: Untrusted AArch64 concurrency library (`Role::Proof`, 0 TCB).
- **Purpose**: Exercises `SYS_futex` (`FUTEX_WAIT_PRIVATE` / `FUTEX_WAKE_PRIVATE`) from
  `SyscallSteps` on top of bare `MtWpUnified` and the native Slot-13 `ExclMonUR` (`exclMonAt`),
  supporting arbitrary (possibly non-timeless) protected resources via later credits (`£ 1`):
  1. **3-state blocking `FutexMutex`** (`0` = unlocked, `1` = locked uncontended, `2` = locked
     contended; Drepper-style `CASAL` fast path + `SWPAL` / `FUTEX_WAIT_PRIVATE` slow path +
     `SWPAL` / conditional `FUTEX_WAKE_PRIVATE` release):
     `futexMutex_alloc`, `futexMutex_newLock` (any `WpMode`), `futexMutex_acquire` (`.div`),
     `futexMutex_release` (any `WpMode`), `futexMutex_isLock : IsLock (Extra := Extra) GName`.
  2. **Blocking one-shot `FutexLatch`** (for thread join / single-shot resource handoff using
     `OneShotUR Unit` + `ExclTokUR`, `STLR` + `FUTEX_WAKE_PRIVATE` signal and `LDAR` +
     `FUTEX_WAIT_PRIVATE` wait):
     `futexLatch_alloc`, `futexLatch_signal` (any `WpMode`), `futexLatch_signal_frame_div`,
     `futexLatch_wait` (`.div`), `futexLatch_wait_frame`.
-/

set_option autoImplicit false

public section

local stepindex Nat

namespace ProofLib.Arm64.Concurrent.Lib

open _root_.Arm64 _root_.Arm64.Process AsmCore AsmCore.Process
open AtomSep.MtIris
open AtomSep (MachineRegs)
open Iris Iris.BI

/-! ## 0. Local BI Framing & Löb Helpers -/

private theorem uPred_eq_of_bientails {Extra : Nat → Iris.GFunctor} {P Q : MtIPropFor Extra}
    (h : P ⊣⊢ Q) : P = Q := by
  cases P; cases Q
  congr
  funext n x
  exact propext ⟨h.1 n x, h.2 n x⟩

local instance {Extra : Nat → Iris.GFunctor} :
    Std.Associative (α := MtIPropFor Extra) (BIBase.sep (PROP := MtIPropFor Extra)) :=
  ⟨fun _ _ _ => uPred_eq_of_bientails sep_assoc⟩

local instance {Extra : Nat → Iris.GFunctor} :
    Std.Commutative (α := MtIPropFor Extra) (BIBase.sep (PROP := MtIPropFor Extra)) :=
  ⟨fun _ _ => uPred_eq_of_bientails sep_comm⟩

private theorem entails_of_eq {Extra : Nat → Iris.GFunctor} {P Q : MtIPropFor Extra} (h : P = Q) :
    P ⊢ Q :=
  BIBase.Entails.of_eq h

private theorem sep_swap12 {Extra : Nat → Iris.GFunctor} {A B C : MtIPropFor Extra} :
    iprop(A ∗ B ∗ C) ⊢ iprop(B ∗ A ∗ C) :=
  entails_of_eq (by ac_rfl)

private theorem sep_dup_l {Extra : Nat → Iris.GFunctor} {P Q : MtIPropFor Extra} [Persistent P]
    (h : P ⊢ Q) : P ⊢ iprop(Q ∗ P) :=
  (persistent_sep_dup (P := P)).mp.trans (sep_mono h .rfl)

private theorem codeWords_dup_lookup {Extra : Nat → Iris.GFunctor}
    {base addr : BitVec 64} {ws : List (BitVec 32)} {w : BitVec 32}
    (i : Nat) (hget : ws[i]? = some w) (haddr : addr = base + BitVec.ofNat 64 (4 * i)) :
    codeWords (Extra := Extra) base ws ⊢ iprop(codeWord addr w ∗ codeWords base ws) :=
  sep_dup_l (codeWords_lookup i hget haddr)

private theorem pure_elim_sep_l {Extra : Nat → Iris.GFunctor} {φ : Prop}
    {P Q : MtIPropFor Extra} (h : φ → P ⊢ Q) : iprop(⌜φ⌝ ∗ P) ⊢ Q :=
  wand_elim (pure_elim' fun hφ => wand_intro (sep_elim_right.trans (h hφ)))

private theorem pure_intro_sep_l {Extra : Nat → Iris.GFunctor} {φ : Prop}
    {P : MtIPropFor Extra} (h : φ) : P ⊢ iprop(⌜φ⌝ ∗ P) :=
  emp_sep.mpr.trans (sep_mono (pure_intro h) .rfl)

private theorem exists_elim_sep_l {Extra : Nat → Iris.GFunctor} {α : Type}
    {Φ : α → MtIPropFor Extra} {P Q : MtIPropFor Extra}
    (h : ∀ x : α, iprop(Φ x ∗ P) ⊢ Q) : iprop((∃ x, Φ x) ∗ P) ⊢ Q :=
  wand_elim (exists_elim fun x => wand_intro (h x))

private theorem or_elim_sep_l {Extra : Nat → Iris.GFunctor} {A B P Q : MtIPropFor Extra}
    (h1 : iprop(A ∗ P) ⊢ Q) (h2 : iprop(B ∗ P) ⊢ Q) : iprop((A ∨ B) ∗ P) ⊢ Q :=
  wand_elim (or_elim (wand_intro h1) (wand_intro h2))

private theorem wpStop_loeb_at {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {α : Type}
    {P : α → MtIPropFor Extra}
    (h : ∀ x : α,
      iprop(▷ (∀ y : α, P y -∗ wpStop prog stop tid E pc) ∗ P x) ⊢
        wpStop prog stop tid E pc) :
    ∀ x : α, P x ⊢ wpStop prog stop tid E pc := by
  have hgen : (iprop(emp) : MtIPropFor Extra) ⊢
      iprop(∀ y : α, P y -∗ wpStop prog stop tid E pc) :=
    mtU_loeb (forall_intro fun x => wand_intro (h x))
  intro x
  refine emp_sep.mpr.trans ((sep_mono hgen .rfl).trans ?_)
  exact (sep_mono (forall_elim x) .rfl).trans wand_elim_left

/-- One-step pure-register helper for `wpModeStop` that looks up `ws[i]?` from persistent
    `codeWords`, executes `wpOneStep_evalPureWord`, and rewrites `pc' = pcNext`. -/
private theorem wpModeStop_pure_step {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {base pc pc' pcNext : BitVec 64}
    {ws : List (BitVec 32)} {w : BitVec 32} {rb rb' : MachineRegs}
    {P R : MtIPropFor Extra}
    (i : Nat) (hget : ws[i]? = some w) (haddr : pc = base + BitVec.ofNat 64 (4 * i))
    (halign : pc.toNat % 4 = 0)
    (heval : evalPureWord? pc w rb = some (pc', rb'))
    (hpc : pc' = pcNext)
    (hsplit : P ⊢ iprop(codeWords base ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗ R))
    (hcont : iprop(codeWords base ws ∗ erasedTrace ∗ regsOwnAt tid rb' ∗ R) ⊢
      wpModeStop m prog stop tid E pcNext) :
    P ⊢ wpModeStop m prog stop tid E pc := by
  refine wpModeStop_step_run (R := iprop(codeWords base ws ∗ erasedTrace ∗ R))
    (wpOneStep_evalPureWord halign heval) ?_ ?_
  · refine hsplit.trans ?_
    refine (sep_mono (codeWords_dup_lookup i hget haddr) (sep_mono (sep_dup_l .rfl) .rfl)).trans ?_
    exact entails_of_eq (by ac_rfl)
  · refine wpModeStop_congr_pc hpc ?_
    exact (entails_of_eq (by ac_rfl)).trans hcont

/-- One-step pure-register helper for `wpStop` (`.div`) minting `£ 1`. -/
private theorem wpStop_pure_step_lc {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {base pc pc' pcNext : BitVec 64}
    {ws : List (BitVec 32)} {w : BitVec 32} {rb rb' : MachineRegs}
    {P R : MtIPropFor Extra}
    (i : Nat) (hget : ws[i]? = some w) (haddr : pc = base + BitVec.ofNat 64 (4 * i))
    (halign : pc.toNat % 4 = 0)
    (heval : evalPureWord? pc w rb = some (pc', rb'))
    (hpc : pc' = pcNext)
    (hsplit : P ⊢ iprop(codeWords base ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗ R))
    (hcont : iprop((£ 1 : MtIPropFor Extra) ∗ codeWords base ws ∗ erasedTrace ∗
                   regsOwnAt tid rb' ∗ R) ⊢ wpStop prog stop tid E pcNext) :
    P ⊢ wpStop prog stop tid E pc := by
  refine wpStop_step_run_lc (R := iprop(codeWords base ws ∗ erasedTrace ∗ R))
    (wpOneStep_evalPureWord halign heval) ?_ ?_
  · refine hsplit.trans ?_
    refine (sep_mono (codeWords_dup_lookup i hget haddr) (sep_mono (sep_dup_l .rfl) .rfl)).trans ?_
    exact entails_of_eq (by ac_rfl)
  · refine wpStop_congr_pc hpc ?_
    exact (entails_of_eq (by ac_rfl)).trans hcont

/-- One-step pure-register helper for `wpStop` (`.div`) stripping `▷ L` and minting `£ 1`. -/
private theorem wpStop_pure_step_later {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {base pc pc' pcNext : BitVec 64}
    {ws : List (BitVec 32)} {w : BitVec 32} {rb rb' : MachineRegs}
    {P L R : MtIPropFor Extra}
    (i : Nat) (hget : ws[i]? = some w) (haddr : pc = base + BitVec.ofNat 64 (4 * i))
    (halign : pc.toNat % 4 = 0)
    (heval : evalPureWord? pc w rb = some (pc', rb'))
    (hpc : pc' = pcNext)
    (hsplit : P ⊢ iprop(codeWords base ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗ ▷ L ∗ R))
    (hcont : iprop((£ 1 : MtIPropFor Extra) ∗ codeWords base ws ∗ erasedTrace ∗
                   regsOwnAt tid rb' ∗ L ∗ R) ⊢ wpStop prog stop tid E pcNext) :
    P ⊢ wpStop prog stop tid E pc := by
  refine wpStop_step_run_later (L := L) (R := iprop(codeWords base ws ∗ erasedTrace ∗ R))
    (wpOneStep_evalPureWord halign heval) ?_ ?_
  · refine hsplit.trans ?_
    refine (sep_mono (codeWords_dup_lookup i hget haddr) (sep_mono (sep_dup_l .rfl) .rfl)).trans ?_
    exact entails_of_eq (by ac_rfl)
  · refine wpStop_congr_pc hpc ?_
    exact (entails_of_eq (by ac_rfl)).trans hcont

/-! ## 1. Machine Code & Decode / Evaluation Lemmas -/

/-- `STLR WZR, [X0]; RET` initializer for `FutexMutex`. -/
@[expose] def futexMutexNewWords : List (BitVec 32) :=
  [ 0x889ffc1f#32   -- +0: stlr wzr, [x0]
  , 0xd65f03c0#32 ] -- +4: ret

/-- 3-state blocking futex mutex `acquire` (16 instructions, 64 bytes). -/
@[expose] def futexMutexAcquireWords : List (BitVec 32) :=
  [ 0x91000004#32   -- +0:  add   x4, x0, #0
  , 0x52800001#32   -- +4:  movz  w1, #0
  , 0x52800022#32   -- +8:  movz  w2, #1
  , 0x88e1fc82#32   -- +12: casal w1, w2, [x4]
  , 0x34000161#32   -- +16: cbz   w1, #44      (-> +60)
  , 0x52800042#32   -- +20: movz  w2, #2       (loop)
  , 0xb8e28081#32   -- +24: swpal w2, w1, [x4]
  , 0x34000101#32   -- +28: cbz   w1, #32      (-> +60)
  , 0x91000080#32   -- +32: add   x0, x4, #0
  , 0x52801001#32   -- +36: movz  w1, #128     (FUTEX_WAIT_PRIVATE)
  , 0x52800042#32   -- +40: movz  w2, #2
  , 0xd2800003#32   -- +44: movz  x3, #0
  , 0xd2800c48#32   -- +48: movz  x8, #98      (SYS_FUTEX)
  , 0xd4000001#32   -- +52: svc   #0
  , 0x17fffff7#32   -- +56: b     #-36         (-> +20)
  , 0xd65f03c0#32 ] -- +60: ret                (done)

/-- 3-state blocking futex mutex `release` (9 instructions, 36 bytes). -/
@[expose] def futexMutexReleaseWords : List (BitVec 32) :=
  [ 0x52800002#32   -- +0:  movz  w2, #0
  , 0xb8e28001#32   -- +4:  swpal w2, w1, [x0]
  , 0x51000421#32   -- +8:  sub   w1, w1, #1
  , 0x340000a1#32   -- +12: cbz   w1, #20      (-> +32)
  , 0x52801021#32   -- +16: movz  w1, #129     (FUTEX_WAKE_PRIVATE)
  , 0x52800022#32   -- +20: movz  w2, #1
  , 0xd2800c48#32   -- +24: movz  x8, #98      (SYS_FUTEX)
  , 0xd4000001#32   -- +28: svc   #0
  , 0xd65f03c0#32 ] -- +32: ret

/-- Blocking one-shot futex latch `signal` (7 instructions, 28 bytes). -/
@[expose] def futexLatchSignalWords : List (BitVec 32) :=
  [ 0x52800021#32   -- +0:  movz w1, #1
  , 0x889ffc01#32   -- +4:  stlr w1, [x0]
  , 0x52801021#32   -- +8:  movz w1, #129      (FUTEX_WAKE_PRIVATE)
  , 0x52800022#32   -- +12: movz w2, #1
  , 0xd2800c48#32   -- +16: movz x8, #98       (SYS_FUTEX)
  , 0xd4000001#32   -- +20: svc  #0
  , 0xd65f03c0#32 ] -- +24: ret

/-- Blocking one-shot futex latch `wait` (11 instructions, 44 bytes). -/
@[expose] def futexLatchWaitWords : List (BitVec 32) :=
  [ 0x91000004#32   -- +0:  add  x4, x0, #0
  , 0x88dffc81#32   -- +4:  ldar w1, [x4]      (loop)
  , 0x35000101#32   -- +8:  cbnz w1, #32       (-> +40)
  , 0x91000080#32   -- +12: add  x0, x4, #0
  , 0x52801001#32   -- +16: movz w1, #128      (FUTEX_WAIT_PRIVATE)
  , 0x52800002#32   -- +20: movz w2, #0
  , 0xd2800003#32   -- +24: movz x3, #0
  , 0xd2800c48#32   -- +28: movz x8, #98       (SYS_FUTEX)
  , 0xd4000001#32   -- +32: svc  #0
  , 0x17fffff8#32   -- +36: b    #-32          (-> +4)
  , 0xd65f03c0#32 ] -- +40: ret

private theorem trunc_zext_32 (v : BitVec 32) : (v.zeroExtend 64).truncate 32 = v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
  have hv := v.isLt
  omega

private theorem writeReg_w32_x1 (rb : MachineRegs) (v : BitVec 32) :
    rb.writeReg .W32 (.gpr 1#5) (v.zeroExtend 64) = { rb with x1 := v.zeroExtend 64 } := by
  change { rb with x1 := ((v.zeroExtend 64).truncate 32).zeroExtend 64 } = _
  rw [trunc_zext_32]

private theorem eval_add_x4_x0_0 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x91000004#32 rb =
      some (pc + 4#64, { rb with x4 := rb.x0 }) := by
  change some (pc + 4#64, { rb with x4 := rb.x0 + 0#64 }) = _
  rw [BitVec.add_zero]

private theorem eval_add_x0_x4_0 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x91000080#32 rb =
      some (pc + 4#64, { rb with x0 := rb.x4 }) := by
  change some (pc + 4#64, { rb with x0 := rb.x4 + 0#64 }) = _
  rw [BitVec.add_zero]

private theorem eval_sub_w1_w1_1 (pc : BitVec 64) (rb : MachineRegs) (v r : BitVec 32)
    (hx1 : rb.x1 = v.zeroExtend 64) (hr : v - 1#32 = r) :
    evalPureWord? pc 0x51000421#32 rb =
      some (pc + 4#64, { rb with x1 := r.zeroExtend 64 }) := by
  have hval : (((rb.x1.truncate 32).zeroExtend 64).truncate 32 -
      ((1#12 : BitVec 12).zeroExtend 64).truncate 32) = r := by
    rw [hx1, trunc_zext_32, trunc_zext_32]; exact hr
  change some (pc + 4#64, rb.writeReg .W32 (.gpr 1#5)
    ((((rb.x1.truncate 32).zeroExtend 64).truncate 32 -
      ((1#12 : BitVec 12).zeroExtend 64).truncate 32).zeroExtend 64)) = _
  rw [hval, writeReg_w32_x1]

private theorem beq_zext_32_zero_false {v : BitVec 32} (hne : v ≠ 0#32) :
    (v.zeroExtend 64 == 0#64) = false := by
  rw [beq_eq_false_iff_ne]
  intro h; exact hne ((zeroExtend_32_64_eq_iff v 0#32).mp h)

private theorem eval_cbz_w1_32_not_taken (pc : BitVec 64) (rb : MachineRegs) (v : BitVec 32)
    (hx1 : rb.x1 = v.zeroExtend 64) (hne : v ≠ 0#32) :
    evalPureWord? pc 0x34000101#32 rb = some (pc + 4#64, rb) := by
  change some (if (rb.x1.truncate 32).zeroExtend 64 == 0#64 then pc + 32#64 else pc + 4#64, rb) = _
  rw [hx1, trunc_zext_32, beq_zext_32_zero_false hne]
  rfl

private theorem eval_cbz_w1_44_not_taken (pc : BitVec 64) (rb : MachineRegs) (v : BitVec 32)
    (hx1 : rb.x1 = v.zeroExtend 64) (hne : v ≠ 0#32) :
    evalPureWord? pc 0x34000161#32 rb = some (pc + 4#64, rb) := by
  change some (if (rb.x1.truncate 32).zeroExtend 64 == 0#64 then pc + 44#64 else pc + 4#64, rb) = _
  rw [hx1, trunc_zext_32, beq_zext_32_zero_false hne]
  rfl

/-- Shared 5-instruction `FUTEX_WAKE_PRIVATE(x0, 1); RET` epilogue helper (used by both
    `futexMutex_release` and `futexLatch_signal`). -/
private theorem wpModeStop_futex_wake1_ret {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {base pc l : BitVec 64} {ws : List (BitVec 32)} {i0 : Nat}
    {rb : MachineRegs} {P F : MtIPropFor Extra}
    (hthreads : prog.threading = .multiThread)
    (halign : pc.toNat % 4 = 0)
    (hl : l.toNat % 4 = 0)
    (hva : l.toNat + 4 ≤ USER_VA_LIMIT)
    (hx0 : rb.x0 = l)
    (hpc0 : pc = base + BitVec.ofNat 64 (4 * i0))
    (hw0 : ws[i0]? = some 0x52801021#32)
    (hw1 : ws[i0 + 1]? = some 0x52800022#32)
    (hw2 : ws[i0 + 2]? = some 0xd2800c48#32)
    (hw3 : ws[i0 + 3]? = some svc0WordU)
    (hw4 : ws[i0 + 4]? = some 0xd65f03c0#32)
    (hsplit : P ⊢ iprop(codeWords base ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗ F))
    (hcont : ∀ rb' : MachineRegs, PreservesCalleeRegs rb rb' →
      iprop(regsOwnAt tid rb' ∗ F) ⊢ wpModeStop m prog stop tid E rb.x30) :
    P ⊢ wpModeStop m prog stop tid E pc := by
  have haddr : ∀ d : Nat, pc + BitVec.ofNat 64 (4 * d) = base + BitVec.ofNat 64 (4 * (i0 + d)) := by
    intro d; rw [hpc0]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  -- movz w1, #129
  let rb1 : MachineRegs := { rb with x1 := 129#64 }
  refine wpModeStop_pure_step (rb' := rb1) i0 hw0 hpc0 halign rfl rfl hsplit ?_
  -- movz w2, #1
  let rb2 : MachineRegs := { rb1 with x2 := 1#64 }
  refine wpModeStop_pure_step (rb' := rb2) (i0 + 1) hw1 (haddr 1)
    (mod4_add halign (by decide)) rfl (by bv_omega : pc + 4#64 + 4#64 = pc + 8#64) .rfl ?_
  -- movz x8, #98
  let rb3 : MachineRegs := { rb2 with x8 := 98#64 }
  refine wpModeStop_pure_step (rb' := rb3) (i0 + 2) hw2 (haddr 2)
    (mod4_add halign (by decide)) rfl (by bv_omega : pc + 8#64 + 4#64 = pc + 12#64) .rfl ?_
  -- svc #0 (FUTEX_WAKE_PRIVATE)
  refine wpModeStop_step_run (R := iprop(codeWords base ws ∗ erasedTrace ∗ F))
    (wpOneStep_futex_wake_private (rb := rb3) (uaddr := l)
      hthreads (mod4_add halign (by decide)) rfl
      (show (129#64 : BitVec 64).truncate 32 = FUTEX_WAKE_PRIVATE by decide) hx0 hl hva)
    ((sep_mono (codeWords_dup_lookup (i0 + 3) hw3 (haddr 3)) (sep_mono (sep_dup_l .rfl) .rfl)).trans
      (entails_of_eq (by ac_rfl))) ?_
  refine exists_elim_sep_l fun nw => ?_
  refine sep_assoc.mp.trans (pure_elim_sep_l fun _ => ?_)
  refine wpModeStop_congr_pc (by bv_omega : pc + 12#64 + 4#64 = pc + 16#64) ?_
  -- ret
  let rb4 : MachineRegs := { rb3 with x0 := BitVec.ofNat 64 nw }
  refine wpModeStop_pure_step (R := F) (rb' := rb4) (i0 + 4) hw4 (haddr 4)
    (mod4_add halign (by decide)) rfl rfl (entails_of_eq (by ac_rfl)) ?_
  exact sep_elim_right.trans (sep_elim_right.trans (hcont rb4 (PreservesCalleeRegs.refl rb)))

/-- Shared 6-instruction `FUTEX_WAIT_PRIVATE(x4, val, 0)` sequence helper (used by both
    `futexMutex_acquire` and `futexLatch_wait`). -/
private theorem wpStop_futex_wait_seq {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset}
    {base pc l : BitVec 64} {ws : List (BitVec 32)} {i0 : Nat}
    {w2Word : BitVec 32} {val2 : BitVec 64}
    {rb : MachineRegs} {I P F : MtIPropFor Extra}
    (hthreads : prog.threading = .multiThread)
    (halign : pc.toNat % 4 = 0)
    (hsub : N.mask ⊆ E)
    (hl : l.toNat % 4 = 0)
    (hva : l.toNat + 4 ≤ USER_VA_LIMIT)
    (hx4 : rb.x4 = l)
    (hpc0 : pc = base + BitVec.ofNat 64 (4 * i0))
    (hw0 : ws[i0]? = some 0x91000080#32)
    (hw1 : ws[i0 + 1]? = some 0x52801001#32)
    (hw2 : ws[i0 + 2]? = some w2Word)
    (heval_w2 : ∀ pc' rb', evalPureWord? pc' w2Word rb' = some (pc' + 4#64, { rb' with x2 := val2 }))
    (hw3 : ws[i0 + 3]? = some 0xd2800003#32)
    (hw4 : ws[i0 + 4]? = some 0xd2800c48#32)
    (hw5 : ws[i0 + 5]? = some svc0WordU)
    (hopen : I ⊢ iprop(∃ v : BitVec 32, ptsTo32 l (.own 1) v ∗ (ptsTo32 l (.own 1) v -∗ I)))
    (hsplit : P ⊢ iprop(codeWords base ws ∗ inv N.mask I ∗ erasedTrace ∗ regsOwnAt tid rb ∗ F))
    (hcont : ∀ rb' : MachineRegs, rb'.x4 = l → PreservesCalleeRegs rb rb' →
      iprop((£ 1 : MtIPropFor Extra) ∗ regsOwnAt tid rb' ∗ F) ⊢
        wpStop prog stop tid E (pc + 24#64)) :
    P ⊢ wpStop prog stop tid E pc := by
  have haddr : ∀ d : Nat, pc + BitVec.ofNat 64 (4 * d) = base + BitVec.ofNat 64 (4 * (i0 + d)) := by
    intro d; rw [hpc0]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  -- add x0, x4, #0
  let rb1 : MachineRegs := { rb with x0 := rb.x4 }
  refine wpStop_pure_step_lc (R := iprop(inv N.mask I ∗ F)) (rb' := rb1) i0 hw0 hpc0
    halign (eval_add_x0_x4_0 pc rb) rfl (hsplit.trans (entails_of_eq (by ac_rfl))) ?_
  refine sep_elim_right.trans ?_
  -- movz w1, #128
  let rb2 : MachineRegs := { rb1 with x1 := 128#64 }
  refine wpStop_pure_step_lc (R := iprop(inv N.mask I ∗ F)) (rb' := rb2) (i0 + 1) hw1 (haddr 1)
    (mod4_add halign (by decide)) rfl (by bv_omega : pc + 4#64 + 4#64 = pc + 8#64) .rfl ?_
  refine sep_elim_right.trans ?_
  -- movz w2, #val2
  let rb3 : MachineRegs := { rb2 with x2 := val2 }
  refine wpStop_pure_step_lc (R := iprop(inv N.mask I ∗ F)) (rb' := rb3) (i0 + 2) hw2 (haddr 2)
    (mod4_add halign (by decide)) (heval_w2 (pc + 8#64) rb2)
    (by bv_omega : pc + 8#64 + 4#64 = pc + 12#64) .rfl ?_
  refine sep_elim_right.trans ?_
  -- movz x3, #0
  let rb4 : MachineRegs := { rb3 with x3 := 0#64 }
  refine wpStop_pure_step_lc (R := iprop(inv N.mask I ∗ F)) (rb' := rb4) (i0 + 3) hw3 (haddr 3)
    (mod4_add halign (by decide)) rfl (by bv_omega : pc + 12#64 + 4#64 = pc + 16#64) .rfl ?_
  refine sep_elim_right.trans ?_
  -- movz x8, #98 (keep £ 1 for `wpStop_futex_wait_inv_lc`)
  let rb5 : MachineRegs := { rb4 with x8 := 98#64 }
  refine wpStop_pure_step_lc (R := iprop(inv N.mask I ∗ F)) (rb' := rb5) (i0 + 4) hw4 (haddr 4)
    (mod4_add halign (by decide)) rfl (by bv_omega : pc + 16#64 + 4#64 = pc + 20#64) .rfl ?_
  -- svc #0 (FUTEX_WAIT_PRIVATE)
  refine wpStop_futex_wait_inv_lc (I := I) (dq := .own 1) (rb := rb5) (uaddr := l) (R := F)
    hthreads (mod4_add halign (by decide)) rfl
    (show ((128#64 : BitVec 64).truncate 32 &&& 0xffffff7f#32) = FUTEX_WAIT by decide)
    rfl hx4 hl hva hsub ?_ hopen fun ret _ => ?_
  · refine (sep_mono .rfl (sep_mono (codeWords_lookup (i0 + 5) hw5 (haddr 5)) .rfl)).trans ?_
    exact entails_of_eq (by ac_rfl)
  · refine wpStop_congr_pc (by bv_omega : pc + 20#64 + 4#64 = pc + 24#64) ?_
    exact (entails_of_eq (by ac_rfl)).trans
      (hcont { rb5 with x0 := ret } hx4 (PreservesCalleeRegs.refl rb))

/-! ## 2. 3-State Blocking `FutexMutex` -/

/-- Logical states of the 3-state futex mutex word (`0`, `1`, `2`). -/
inductive FutexMutexState where
  | unlocked
  | locked
  | contended
  deriving DecidableEq, Inhabited, Repr

/-- 32-bit wire encoding of `FutexMutexState`. -/
@[expose] def FutexMutexState.toWord : FutexMutexState → BitVec 32
  | .unlocked  => 0#32
  | .locked    => 1#32
  | .contended => 2#32

private def futexMutexPayload {Extra : Nat → Iris.GFunctor} [InConstG Extra ExclTokUR]
    (γ : GName) (R : MtIPropFor Extra) : FutexMutexState → MtIPropFor Extra
  | .unlocked  => iprop(R ∗ exclTok γ)
  | .locked    => iprop(emp)
  | .contended => iprop(emp)

/-- 3-state futex mutex Iris invariant. -/
def futexMutexInv {Extra : Nat → Iris.GFunctor} [InConstG Extra ExclTokUR]
    (γ : GName) (l : BitVec 64) (R : MtIPropFor Extra) : MtIPropFor Extra :=
  iprop(∃ st : FutexMutexState,
    ptsTo32 l (.own 1) st.toWord ∗ futexMutexPayload γ R st)

/-- Persistent 3-state futex mutex predicate (bundling `mtCpuLse` for `CASAL`/`SWPAL`). -/
def isFutexMutex {Extra : Nat → Iris.GFunctor} [InConstG Extra ExclTokUR]
    (N : AtomSep.MtIris.Namespace) (γ : GName) (l : BitVec 64) (R : MtIPropFor Extra) : MtIPropFor Extra :=
  iprop(⌜l.toNat % 4 = 0 ∧ l.toNat + 4 ≤ USER_VA_LIMIT⌝ ∗ mtCpuLse ∗
        inv N.mask (futexMutexInv γ l R))

/-- Exclusive lock-holder token for `FutexMutex`. -/
def futexMutexLocked {Extra : Nat → Iris.GFunctor} [InConstG Extra ExclTokUR]
    (γ : GName) : MtIPropFor Extra :=
  exclTok γ

section FutexMutexProofs

variable {Extra : Nat → Iris.GFunctor} [InConstG Extra ExclTokUR]

instance instPersistentIsFutexMutex (N : AtomSep.MtIris.Namespace) (γ : GName) (l : BitVec 64)
    (R : MtIPropFor Extra) : Persistent (isFutexMutex N γ l R) := by
  unfold isFutexMutex; infer_instance

instance instTimelessFutexMutexLocked (γ : GName) :
    Timeless (futexMutexLocked (Extra := Extra) γ) := by
  unfold futexMutexLocked; infer_instance

theorem futexMutexLocked_exclusive (γ : GName) :
    iprop(futexMutexLocked (Extra := Extra) γ ∗ futexMutexLocked γ) ⊢ ⌜False⌝ :=
  exclTok_exclusive γ

private theorem isFutexMutex_elim {N : AtomSep.MtIris.Namespace} {γ : GName} {l : BitVec 64}
    {R P Q : MtIPropFor Extra}
    (h : l.toNat % 4 = 0 → l.toNat + 4 ≤ USER_VA_LIMIT →
      iprop(mtCpuLse ∗ inv N.mask (futexMutexInv γ l R) ∗ P) ⊢ Q) :
    iprop(isFutexMutex N γ l R ∗ P) ⊢ Q := by
  unfold isFutexMutex
  exact (entails_of_eq (by ac_rfl : _ =
    iprop(⌜l.toNat % 4 = 0 ∧ l.toNat + 4 ≤ USER_VA_LIMIT⌝ ∗
      (mtCpuLse ∗ inv N.mask (futexMutexInv γ l R) ∗ P)))).trans
    (pure_elim_sep_l fun ⟨hl, hva⟩ => h hl hva)

private theorem futexMutexInv_unpack (γ : GName) (l : BitVec 64) (R : MtIPropFor Extra) :
    futexMutexInv (Extra := Extra) γ l R ⊢
      iprop(∃ st : FutexMutexState,
        ptsTo32 l (.own 1) st.toWord ∗ futexMutexPayload γ R st) := .rfl

private theorem futexMutexInv_pack (γ : GName) (l : BitVec 64) (R : MtIPropFor Extra)
    (st : FutexMutexState) :
    iprop(ptsTo32 (Extra := Extra) l (.own 1) st.toWord ∗ futexMutexPayload γ R st) ⊢
      futexMutexInv γ l R := by
  unfold futexMutexInv
  exact exists_intro (Ψ := fun st : FutexMutexState =>
    iprop(ptsTo32 l (.own 1) st.toWord ∗ futexMutexPayload γ R st)) st

private theorem futexMutexInv_unlocked (γ : GName) (l : BitVec 64) (R : MtIPropFor Extra) :
    iprop(ptsTo32 (Extra := Extra) l (.own 1) 0#32 ∗ R ∗ exclTok γ) ⊢
      futexMutexInv γ l R :=
  futexMutexInv_pack γ l R .unlocked

private theorem futexMutexInv_locked (γ : GName) (l : BitVec 64) (R : MtIPropFor Extra) :
    ptsTo32 (Extra := Extra) l (.own 1) 1#32 ⊢ futexMutexInv γ l R :=
  sep_emp.mpr.trans (futexMutexInv_pack γ l R .locked)

private theorem futexMutexInv_contended (γ : GName) (l : BitVec 64) (R : MtIPropFor Extra) :
    ptsTo32 (Extra := Extra) l (.own 1) 2#32 ⊢ futexMutexInv γ l R :=
  sep_emp.mpr.trans (futexMutexInv_pack γ l R .contended)

private theorem futexMutexInv_open_ptsTo (γ : GName) (l : BitVec 64) (R : MtIPropFor Extra) :
    futexMutexInv (Extra := Extra) γ l R ⊢
      iprop(∃ v : BitVec 32,
        ptsTo32 l (.own 1) v ∗ (ptsTo32 l (.own 1) v -∗ futexMutexInv γ l R)) := by
  refine (futexMutexInv_unpack γ l R).trans (exists_elim fun st => ?_)
  refine (sep_mono .rfl (wand_intro ?_)).trans
    (exists_intro (Ψ := fun v : BitVec 32 =>
      iprop(ptsTo32 l (.own 1) v ∗ (ptsTo32 l (.own 1) v -∗ futexMutexInv γ l R))) st.toWord)
  exact sep_comm.mp.trans (futexMutexInv_pack γ l R st)

/-- Ghost allocation of a `FutexMutex` from `mtCpuLse` and a zeroed, 4-byte-aligned user-VA word. -/
theorem futexMutex_alloc (N : AtomSep.MtIris.Namespace) (E : CoPset) {l : BitVec 64} (R : MtIPropFor Extra)
    (hl : l.toNat % 4 = 0) (hva : l.toNat + 4 ≤ USER_VA_LIMIT) :
    iprop(mtCpuLse (Extra := Extra) ∗ ptsTo32 l (.own 1) 0#32 ∗ R) ⊢
      |={E, E}=> iprop(∃ γ : GName, isFutexMutex N γ l R) := by
  refine fupd_step (exclTok_alloc_fupd (Extra := Extra) E) emp_sep.mpr ?_
  refine exists_elim_sep_l fun γ => ?_
  refine fupd_step (later_intro.trans (inv_alloc_ns (Extra := Extra) N E (futexMutexInv γ l R)))
    (R := iprop(mtCpuLse (Extra := Extra))) ?_ ?_
  · refine (entails_of_eq (by ac_rfl : _ =
      iprop((ptsTo32 l (.own 1) 0#32 ∗ R ∗ exclTok γ) ∗ mtCpuLse))).trans ?_
    exact sep_mono (futexMutexInv_unlocked γ l R) .rfl
  · refine ((entails_of_eq (by ac_rfl : _ =
      iprop(mtCpuLse ∗ inv N.mask (futexMutexInv γ l R)))).trans ?_).trans Iris.fupd_intro
    have hok : l.toNat % 4 = 0 ∧ l.toNat + 4 ≤ USER_VA_LIMIT := ⟨hl, hva⟩
    refine (pure_intro_sep_l hok).trans ?_
    exact exists_intro (Ψ := fun γ : GName => isFutexMutex N γ l R) γ

/-- Specification of `futexMutexNewWords` (`STLR WZR, [X0]; RET`, valid in `.tot` and `.div`). -/
theorem futexMutex_newLock {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {l newPc : BitVec 64} {old : BitVec 32}
    {R : MtIPropFor Extra} {rb : MachineRegs} {r : ExclRes}
    (halign : newPc.toNat % 4 = 0)
    (hl : l.toNat % 4 = 0)
    (hva : l.toNat + 4 ≤ USER_VA_LIMIT)
    (hx0 : rb.x0 = l) :
    iprop(mtCpuLse ∗ codeWords newPc futexMutexNewWords ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗ ptsTo32 l (.own 1) old ∗ R ∗
          (∀ γ : GName, isFutexMutex N γ l R -∗ regsOwnAt tid rb -∗ exclMonAt tid none -∗
            wpModeStop m prog stop tid E rb.x30)) ⊢
      wpModeStop m prog stop tid E newPc := by
  let K : MtIPropFor Extra :=
    iprop(∀ γ : GName, isFutexMutex N γ l R -∗ regsOwnAt tid rb -∗ exclMonAt tid none -∗
      wpModeStop m prog stop tid E rb.x30)
  change iprop(mtCpuLse ∗ codeWords newPc futexMutexNewWords ∗ erasedTrace ∗
               regsOwnAt tid rb ∗ exclMonAt tid r ∗ ptsTo32 l (.own 1) old ∗ R ∗ K) ⊢ _
  -- +0: stlr wzr, [x0]
  refine wpModeStop_step_run
    (R := iprop(mtCpuLse ∗ codeWords newPc futexMutexNewWords ∗ erasedTrace ∗ R ∗ K))
    (wpOneStep_stlr32 (word := 0x889ffc1f#32) (old := old)
      (rn := .gpr 0#5) (rt := .xzr) (r := r) halign (by decide) (by decide) hx0 hl)
    ((entails_of_eq (by ac_rfl : _ =
      iprop(codeWords newPc futexMutexNewWords ∗ erasedTrace ∗ mtCpuLse ∗
            regsOwnAt tid rb ∗ exclMonAt tid r ∗ ptsTo32 l (.own 1) old ∗ R ∗ K))).trans
      ((sep_mono (codeWords_dup_lookup 0 rfl (by bv_omega : newPc = newPc + BitVec.ofNat 64 (4 * 0)))
        (sep_mono (sep_dup_l .rfl) .rfl)).trans (entails_of_eq (by ac_rfl)))) ?_
  rw [show (rb.readReg64 .xzr).truncate 32 = 0#32 from rfl]
  refine wpModeStop_fupd_step (futexMutex_alloc (Extra := Extra) N E R hl hva)
    (R := iprop(codeWords newPc futexMutexNewWords ∗ erasedTrace ∗
                regsOwnAt tid rb ∗ exclMonAt tid none ∗ K))
    (entails_of_eq (by ac_rfl)) ?_
  refine exists_elim_sep_l fun γ => ?_
  -- +4: ret
  refine wpModeStop_pure_step
    (R := iprop(isFutexMutex N γ l R ∗ exclMonAt tid none ∗ K))
    (rb' := rb) 1 rfl
    (by bv_omega : newPc + 4#64 = newPc + BitVec.ofNat 64 (4 * 1))
    (mod4_add halign (by decide)) rfl rfl (entails_of_eq (by ac_rfl)) ?_
  refine sep_elim_right.trans (sep_elim_right.trans ?_)
  refine (entails_of_eq (by ac_rfl : _ =
    iprop(K ∗ isFutexMutex N γ l R ∗ regsOwnAt tid rb ∗ exclMonAt tid none))).trans ?_
  dsimp only [K]
  refine (sep_mono (forall_elim γ) .rfl).trans ?_
  refine sep_assoc.mpr.trans ((sep_mono wand_elim_left .rfl).trans ?_)
  refine sep_assoc.mpr.trans ((sep_mono wand_elim_left .rfl).trans ?_)
  exact wand_elim_left

/-- Specification of `futexMutexAcquireWords` (`.div`, arbitrary non-timeless `R`). -/
theorem futexMutex_acquire {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {γ : GName}
    {l acqPc : BitVec 64} {R : MtIPropFor Extra} {rb : MachineRegs} {r : ExclRes}
    (hthreads : prog.threading = .multiThread)
    (halign : acqPc.toNat % 4 = 0)
    (hsub : N.mask ⊆ E)
    (hx0 : rb.x0 = l) :
    iprop(codeWords acqPc futexMutexAcquireWords ∗ isFutexMutex N γ l R ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗
          (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
            regsOwnAt tid rb' -∗ exclMonAt tid none -∗ futexMutexLocked γ -∗ R -∗
            wpStop prog stop tid E rb.x30)) ⊢
      wpStop prog stop tid E acqPc := by
  let K : MtIPropFor Extra :=
    iprop(∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
      regsOwnAt tid rb' -∗ exclMonAt tid none -∗ futexMutexLocked γ -∗ R -∗
      wpStop prog stop tid E rb.x30)
  change iprop(codeWords acqPc futexMutexAcquireWords ∗ isFutexMutex N γ l R ∗ erasedTrace ∗
               regsOwnAt tid rb ∗ exclMonAt tid r ∗ K) ⊢ _
  refine sep_swap12.trans (isFutexMutex_elim fun hl hva => ?_)
  -- Shared return helper at `+60: ret`
  have hdone : ∀ rb' : MachineRegs, PreservesCalleeRegs rb rb' →
      iprop(codeWords acqPc futexMutexAcquireWords ∗ erasedTrace ∗
            regsOwnAt tid rb' ∗ exclMonAt tid none ∗ exclTok γ ∗ R ∗ K) ⊢
        wpStop prog stop tid E (acqPc + 60#64) := by
    intro rb' hpres
    refine wpStop_pure_step_lc
      (R := iprop(exclMonAt tid none ∗ exclTok γ ∗ R ∗ K)) (rb' := rb') 15 rfl
      (by bv_omega : acqPc + 60#64 = acqPc + BitVec.ofNat 64 (4 * 15))
      (mod4_add halign (by decide))
      (by change some (rb'.x30, _) = some (rb.x30, _); rw [hpres.x30_eq])
      rfl .rfl ?_
    refine sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans ?_))
    refine (entails_of_eq (by ac_rfl : _ =
      iprop(K ∗ regsOwnAt tid rb' ∗ exclMonAt tid none ∗ exclTok γ ∗ R))).trans ?_
    dsimp only [K]
    unfold futexMutexLocked
    refine (sep_mono (forall_elim rb') .rfl).trans ?_
    refine (sep_mono ((pure_intro_sep_l hpres).trans wand_elim_right) .rfl).trans ?_
    refine sep_assoc.mpr.trans ((sep_mono wand_elim_left .rfl).trans ?_)
    refine sep_assoc.mpr.trans ((sep_mono wand_elim_left .rfl).trans ?_)
    refine sep_assoc.mpr.trans ((sep_mono wand_elim_left .rfl).trans ?_)
    exact wand_elim_left
  -- Slow-path Löb loop at `+20`
  let loopP : MachineRegs → MtIPropFor Extra := fun rb' =>
    iprop(⌜rb'.x4 = l ∧ PreservesCalleeRegs rb rb'⌝ ∗
          mtCpuLse ∗ codeWords acqPc futexMutexAcquireWords ∗ inv N.mask (futexMutexInv γ l R) ∗
          erasedTrace ∗ regsOwnAt tid rb' ∗ exclMonAt tid none ∗ K)
  let IH : MtIPropFor Extra :=
    iprop(∀ y : MachineRegs, loopP y -∗ wpStop prog stop tid E (acqPc + 20#64))
  have hloop : ∀ rb', loopP rb' ⊢ wpStop prog stop tid E (acqPc + 20#64) := by
    refine wpStop_loeb_at (P := loopP) fun rb' => ?_
    change iprop(▷ IH ∗
      (⌜rb'.x4 = l ∧ PreservesCalleeRegs rb rb'⌝ ∗
       mtCpuLse ∗ codeWords acqPc futexMutexAcquireWords ∗ inv N.mask (futexMutexInv γ l R) ∗
       erasedTrace ∗ regsOwnAt tid rb' ∗ exclMonAt tid none ∗ K)) ⊢ _
    refine sep_comm.mp.trans (sep_assoc.mp.trans (pure_elim_sep_l fun ⟨hx4', hpres⟩ => ?_))
    -- +20: movz w2, #2 (strips ▷ from IH and mints £ 1)
    let rbl1 : MachineRegs := { rb' with x2 := 2#64 }
    refine wpStop_pure_step_later
      (ws := futexMutexAcquireWords) (rb := rb')
      (L := IH)
      (R := iprop(mtCpuLse ∗ inv N.mask (futexMutexInv γ l R) ∗ exclMonAt tid none ∗ K))
      (rb' := rbl1) 5 rfl
      (by bv_omega : acqPc + 20#64 = acqPc + BitVec.ofNat 64 (4 * 5))
      (mod4_add halign (by decide)) rfl
      (by bv_omega : acqPc + 20#64 + 4#64 = acqPc + 24#64)
      (entails_of_eq (by ac_rfl)) ?_
    -- +24: swpal w2, w1, [x4]
    refine wpStop_step_inv_lc (I := futexMutexInv γ l R)
      (R := iprop(mtCpuLse ∗ codeWords acqPc futexMutexAcquireWords ∗ inv N.mask (futexMutexInv γ l R) ∗
                  erasedTrace ∗ regsOwnAt tid rbl1 ∗ IH ∗ exclMonAt tid none ∗ K)) hsub
      ((entails_of_eq (by ac_rfl : _ =
        iprop(inv N.mask (futexMutexInv γ l R) ∗
              (£ 1 : MtIPropFor Extra) ∗ mtCpuLse ∗ codeWords acqPc futexMutexAcquireWords ∗
              erasedTrace ∗ regsOwnAt tid rbl1 ∗ IH ∗ exclMonAt tid none ∗ K))).trans
        ((sep_mono (sep_dup_l .rfl) .rfl).trans (entails_of_eq (by ac_rfl)))) ?_
    refine (sep_mono (futexMutexInv_unpack γ l R) .rfl).trans (exists_elim_sep_l fun st => ?_)
    refine wpOneStepModeStop_div_run_of_tot
      (R := iprop(futexMutexPayload γ R st ∗ mtCpuLse ∗ codeWords acqPc futexMutexAcquireWords ∗
                  inv N.mask (futexMutexInv γ l R) ∗ erasedTrace ∗ IH ∗ K))
      (wpOneStep_atomicRmw32 (word := 0xb8e28081#32) (old := st.toWord)
        (op := .SWP) (acq := true) (rel := true) (rs := .gpr 2#5) (rn := .gpr 4#5) (rt := .gpr 1#5)
        (rb := rbl1) (r := none)
        (mod4_add halign (by decide)) (by decide) (by decide) hx4' hl)
      ((entails_of_eq (by ac_rfl : _ =
        iprop(mtCpuLse ∗ codeWords acqPc futexMutexAcquireWords ∗ erasedTrace ∗
              ptsTo32 l (.own 1) st.toWord ∗ futexMutexPayload γ R st ∗
              inv N.mask (futexMutexInv γ l R) ∗ regsOwnAt tid rbl1 ∗ IH ∗
              exclMonAt tid none ∗ K))).trans
        ((sep_mono (sep_dup_l .rfl)
          (sep_mono (codeWords_dup_lookup 6 rfl
            (by bv_omega : acqPc + 24#64 = acqPc + BitVec.ofNat 64 (4 * 6)))
            (sep_mono (sep_dup_l .rfl) .rfl))).trans (entails_of_eq (by ac_rfl)))) ?_
    rw [threadContOf_runnable, writeReg_w32_x1, evalAtomicOp_swp32,
      show (rbl1.readReg64 (.gpr 2#5)).truncate 32 = 2#32 from rfl]
    refine ((entails_of_eq (by ac_rfl : _ =
      iprop(ptsTo32 l (.own 1) 2#32 ∗
            ((£ 1 : MtIPropFor Extra) ∗ regsOwnAt tid { rbl1 with x1 := st.toWord.zeroExtend 64 } ∗
             exclMonAt tid none ∗ futexMutexPayload γ R st ∗ mtCpuLse ∗
             codeWords acqPc futexMutexAcquireWords ∗ inv N.mask (futexMutexInv γ l R) ∗
             erasedTrace ∗ IH ∗ K)))).trans
      (sep_mono (futexMutexInv_contended (Extra := Extra) γ l R) ?_)).trans Iris.fupd_intro
    refine wpStop_congr_pc (by bv_omega : acqPc + 24#64 + 4#64 = acqPc + 28#64) ?_
    by_cases hu : st = .unlocked
    · subst hu
      simp only [FutexMutexState.toWord, futexMutexPayload,
        show (0#32 : BitVec 32).zeroExtend 64 = 0#64 from rfl]
      let rbl2 : MachineRegs := { rbl1 with x1 := 0#64 }
      -- +28: cbz w1, #32 (taken -> +60)
      refine wpStop_pure_step_lc
        (R := iprop((£ 1 : MtIPropFor Extra) ∗ exclMonAt tid none ∗ R ∗ exclTok γ ∗
                    mtCpuLse ∗ inv N.mask (futexMutexInv γ l R) ∗ IH ∗ K))
        (rb' := rbl2) 7 rfl
        (by bv_omega : acqPc + 28#64 = acqPc + BitVec.ofNat 64 (4 * 7))
        (mod4_add halign (by decide)) rfl
        (by bv_omega : acqPc + 28#64 + 32#64 = acqPc + 60#64)
        (entails_of_eq (by ac_rfl)) ?_
      refine (entails_of_eq (by ac_rfl : _ =
        iprop((£ 1 : MtIPropFor Extra) ∗ (£ 1 : MtIPropFor Extra) ∗
              mtCpuLse ∗ inv N.mask (futexMutexInv γ l R) ∗ IH ∗
              (codeWords acqPc futexMutexAcquireWords ∗ erasedTrace ∗
               regsOwnAt tid rbl2 ∗ exclMonAt tid none ∗ exclTok γ ∗ R ∗ K)))).trans ?_
      refine sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans ?_))))
      exact hdone rbl2 hpres
    · have hne : st.toWord ≠ 0#32 := by cases st <;> first | exact absurd rfl hu | decide
      let rbl2 : MachineRegs := { rbl1 with x1 := st.toWord.zeroExtend 64 }
      -- +28: cbz w1, #32 (not taken -> +32)
      refine wpStop_pure_step_lc
        (R := iprop((£ 1 : MtIPropFor Extra) ∗ exclMonAt tid none ∗ futexMutexPayload γ R st ∗
                    mtCpuLse ∗ inv N.mask (futexMutexInv γ l R) ∗ IH ∗ K))
        (rb' := rbl2) 7 rfl
        (by bv_omega : acqPc + 28#64 = acqPc + BitVec.ofNat 64 (4 * 7))
        (mod4_add halign (by decide))
        (eval_cbz_w1_32_not_taken (acqPc + 28#64) rbl2 st.toWord rfl hne)
        (by bv_omega : acqPc + 28#64 + 4#64 = acqPc + 32#64)
        (entails_of_eq (by ac_rfl)) ?_
      -- +32..+52: FUTEX_WAIT_PRIVATE(x4, 2, 0)
      let Fw : MtIPropFor Extra :=
        iprop(mtCpuLse ∗ codeWords acqPc futexMutexAcquireWords ∗ inv N.mask (futexMutexInv γ l R) ∗
              erasedTrace ∗ exclMonAt tid none ∗ IH ∗ K)
      refine wpStop_futex_wait_seq (base := acqPc) (ws := futexMutexAcquireWords) (i0 := 8)
        (val2 := 2#64) (rb := rbl2) (I := futexMutexInv γ l R) (F := Fw)
        hthreads (mod4_add halign (by decide)) hsub hl hva hx4'
        (by bv_omega) rfl rfl rfl (fun _ _ => rfl) rfl rfl rfl
        (futexMutexInv_open_ptsTo γ l R) ?_ fun rbl3 hx4'' hp3 => ?_
      · -- Drop unused credits & payload, duplicate persistent `codeWords`, `inv`, `erasedTrace`
        refine (entails_of_eq (by ac_rfl : _ =
          iprop((£ 1 : MtIPropFor Extra) ∗ (£ 1 : MtIPropFor Extra) ∗ futexMutexPayload γ R st ∗
                codeWords acqPc futexMutexAcquireWords ∗ inv N.mask (futexMutexInv γ l R) ∗
                erasedTrace ∗ mtCpuLse ∗ regsOwnAt tid rbl2 ∗ exclMonAt tid none ∗ IH ∗ K))).trans ?_
        refine sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans ?_))
        refine (sep_mono (sep_dup_l .rfl) (sep_mono (sep_dup_l .rfl)
          (sep_mono (sep_dup_l .rfl) .rfl))).trans ?_
        dsimp only [Fw]
        exact entails_of_eq (by ac_rfl)
      · refine wpStop_congr_pc (by bv_omega : acqPc + 32#64 + 24#64 = acqPc + 56#64) ?_
        dsimp only [Fw]
        -- +56: b #-36 (-> +20)
        refine wpStop_pure_step_lc
          (R := iprop((£ 1 : MtIPropFor Extra) ∗ mtCpuLse ∗ inv N.mask (futexMutexInv γ l R) ∗
                      exclMonAt tid none ∗ IH ∗ K))
          (rb' := rbl3) 14 rfl
          (by bv_omega : acqPc + 56#64 = acqPc + BitVec.ofNat 64 (4 * 14))
          (mod4_add halign (by decide)) rfl
          (by bv_omega : acqPc + 56#64 + (-36#64) = acqPc + 20#64)
          (entails_of_eq (by ac_rfl)) ?_
        have hst' : rbl3.x4 = l ∧ PreservesCalleeRegs rb rbl3 := ⟨hx4'', hpres.trans hp3⟩
        -- Apply Löb IH to `rbl3`
        refine (entails_of_eq (by ac_rfl : _ =
          iprop((£ 1 : MtIPropFor Extra) ∗ (£ 1 : MtIPropFor Extra) ∗
                IH ∗ (mtCpuLse ∗ codeWords acqPc futexMutexAcquireWords ∗ inv N.mask (futexMutexInv γ l R) ∗
                      erasedTrace ∗ regsOwnAt tid rbl3 ∗ exclMonAt tid none ∗ K)))).trans ?_
        refine sep_elim_right.trans (sep_elim_right.trans ?_)
        dsimp only [IH]
        refine (sep_mono (forall_elim rbl3) (pure_intro_sep_l hst')).trans ?_
        exact wand_elim_left
  -- Fast path: +0: add x4, x0, #0; +4: movz w1, #0; +8: movz w2, #1
  let rb1 : MachineRegs := { rb with x4 := rb.x0 }
  refine wpStop_pure_step_lc (ws := futexMutexAcquireWords)
    (R := iprop(mtCpuLse ∗ inv N.mask (futexMutexInv γ l R) ∗ exclMonAt tid r ∗ K))
    (rb' := rb1) 0 rfl
    (by bv_omega : acqPc = acqPc + BitVec.ofNat 64 (4 * 0))
    halign (eval_add_x4_x0_0 acqPc rb) rfl (entails_of_eq (by ac_rfl)) ?_
  refine sep_elim_right.trans ?_
  let rb2 : MachineRegs := { rb1 with x1 := 0#64 }
  refine wpStop_pure_step_lc
    (R := iprop(mtCpuLse ∗ inv N.mask (futexMutexInv γ l R) ∗ exclMonAt tid r ∗ K))
    (rb' := rb2) 1 rfl
    (by bv_omega : acqPc + 4#64 = acqPc + BitVec.ofNat 64 (4 * 1))
    (mod4_add halign (by decide)) rfl
    (by bv_omega : acqPc + 4#64 + 4#64 = acqPc + 8#64) .rfl ?_
  refine sep_elim_right.trans ?_
  let rb3 : MachineRegs := { rb2 with x2 := 1#64 }
  refine wpStop_pure_step_lc
    (R := iprop(mtCpuLse ∗ inv N.mask (futexMutexInv γ l R) ∗ exclMonAt tid r ∗ K))
    (rb' := rb3) 2 rfl
    (by bv_omega : acqPc + 8#64 = acqPc + BitVec.ofNat 64 (4 * 2))
    (mod4_add halign (by decide)) rfl
    (by bv_omega : acqPc + 8#64 + 4#64 = acqPc + 12#64) .rfl ?_
  -- +12: casal w1, w2, [x4] (keep £ 1 to open invariant, keep persistent inv for slow path)
  refine wpStop_step_inv_lc (I := futexMutexInv γ l R)
    (R := iprop(mtCpuLse ∗ codeWords acqPc futexMutexAcquireWords ∗ inv N.mask (futexMutexInv γ l R) ∗
                erasedTrace ∗ regsOwnAt tid rb3 ∗ exclMonAt tid r ∗ K)) hsub
    ((entails_of_eq (by ac_rfl : _ =
      iprop(inv N.mask (futexMutexInv γ l R) ∗ (£ 1 : MtIPropFor Extra) ∗
            mtCpuLse ∗ codeWords acqPc futexMutexAcquireWords ∗ erasedTrace ∗
            regsOwnAt tid rb3 ∗ exclMonAt tid r ∗ K))).trans
      ((sep_mono (sep_dup_l .rfl) .rfl).trans (entails_of_eq (by ac_rfl)))) ?_
  refine (sep_mono (futexMutexInv_unpack γ l R) .rfl).trans (exists_elim_sep_l fun st => ?_)
  refine wpOneStepModeStop_div_run_of_tot
    (R := iprop(futexMutexPayload γ R st ∗ mtCpuLse ∗ codeWords acqPc futexMutexAcquireWords ∗
                inv N.mask (futexMutexInv γ l R) ∗ erasedTrace ∗ K))
    (wpOneStep_cas32 (word := 0x88e1fc82#32) (old := st.toWord)
      (acq := true) (rel := true) (rs := .gpr 1#5) (rn := .gpr 4#5) (rt := .gpr 2#5)
      (rb := rb3) (r := r)
      (mod4_add halign (by decide)) (by decide) (by decide) hx0 hl)
    ((entails_of_eq (by ac_rfl : _ =
      iprop(mtCpuLse ∗ codeWords acqPc futexMutexAcquireWords ∗ erasedTrace ∗
            ptsTo32 l (.own 1) st.toWord ∗ futexMutexPayload γ R st ∗
            inv N.mask (futexMutexInv γ l R) ∗ regsOwnAt tid rb3 ∗
            exclMonAt tid r ∗ K))).trans
      ((sep_mono (sep_dup_l .rfl)
        (sep_mono (codeWords_dup_lookup 3 rfl
          (by bv_omega : acqPc + 12#64 = acqPc + BitVec.ofNat 64 (4 * 3)))
          (sep_mono (sep_dup_l .rfl) .rfl))).trans (entails_of_eq (by ac_rfl)))) ?_
  rw [threadContOf_runnable, writeReg_w32_x1,
    show (rb3.readReg64 (.gpr 1#5)).truncate 32 = 0#32 from rfl,
    show (rb3.readReg64 (.gpr 2#5)).truncate 32 = 1#32 from rfl]
  by_cases hu : st = .unlocked
  · subst hu
    simp only [FutexMutexState.toWord, futexMutexPayload, BEq.rfl, ↓reduceIte,
      show (0#32 : BitVec 32).zeroExtend 64 = 0#64 from rfl]
    refine ((entails_of_eq (by ac_rfl : _ =
      iprop(ptsTo32 l (.own 1) 1#32 ∗
            ((£ 1 : MtIPropFor Extra) ∗ regsOwnAt tid { rb3 with x1 := 0#64 } ∗
             exclMonAt tid none ∗ R ∗ exclTok γ ∗ mtCpuLse ∗
             codeWords acqPc futexMutexAcquireWords ∗ inv N.mask (futexMutexInv γ l R) ∗
             erasedTrace ∗ K)))).trans
      (sep_mono (futexMutexInv_locked (Extra := Extra) γ l R) ?_)).trans Iris.fupd_intro
    refine wpStop_congr_pc (by bv_omega : acqPc + 12#64 + 4#64 = acqPc + 16#64) ?_
    let rb4 : MachineRegs := { rb3 with x1 := 0#64 }
    -- +16: cbz w1, #44 (taken -> +60)
    refine wpStop_pure_step_lc
      (R := iprop((£ 1 : MtIPropFor Extra) ∗ exclMonAt tid none ∗ R ∗ exclTok γ ∗
                  mtCpuLse ∗ inv N.mask (futexMutexInv γ l R) ∗ K))
      (rb' := rb4) 4 rfl
      (by bv_omega : acqPc + 16#64 = acqPc + BitVec.ofNat 64 (4 * 4))
      (mod4_add halign (by decide)) rfl
      (by bv_omega : acqPc + 16#64 + 44#64 = acqPc + 60#64)
      (entails_of_eq (by ac_rfl)) ?_
    refine (entails_of_eq (by ac_rfl : _ =
      iprop((£ 1 : MtIPropFor Extra) ∗ (£ 1 : MtIPropFor Extra) ∗
            mtCpuLse ∗ inv N.mask (futexMutexInv γ l R) ∗
            (codeWords acqPc futexMutexAcquireWords ∗ erasedTrace ∗
             regsOwnAt tid rb4 ∗ exclMonAt tid none ∗ exclTok γ ∗ R ∗ K)))).trans ?_
    refine sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans ?_)))
    exact hdone rb4 (PreservesCalleeRegs.refl rb)
  · have hne : st.toWord ≠ 0#32 := by cases st <;> first | exact absurd rfl hu | decide
    have hbe : (st.toWord == 0#32) = false := beq_eq_false_iff_ne.mpr hne
    simp only [hbe, Bool.false_eq_true, ↓reduceIte]
    refine ((entails_of_eq (by ac_rfl : _ =
      iprop((ptsTo32 l (.own 1) st.toWord ∗ futexMutexPayload γ R st) ∗
            ((£ 1 : MtIPropFor Extra) ∗ regsOwnAt tid { rb3 with x1 := st.toWord.zeroExtend 64 } ∗
             exclMonAt tid none ∗ mtCpuLse ∗ codeWords acqPc futexMutexAcquireWords ∗
             inv N.mask (futexMutexInv γ l R) ∗ erasedTrace ∗ K)))).trans
      (sep_mono (futexMutexInv_pack (Extra := Extra) γ l R st) ?_)).trans Iris.fupd_intro
    refine wpStop_congr_pc (by bv_omega : acqPc + 12#64 + 4#64 = acqPc + 16#64) ?_
    let rb4 : MachineRegs := { rb3 with x1 := st.toWord.zeroExtend 64 }
    -- +16: cbz w1, #44 (not taken -> +20)
    refine wpStop_pure_step_lc
      (R := iprop((£ 1 : MtIPropFor Extra) ∗ exclMonAt tid none ∗
                  mtCpuLse ∗ inv N.mask (futexMutexInv γ l R) ∗ K))
      (rb' := rb4) 4 rfl
      (by bv_omega : acqPc + 16#64 = acqPc + BitVec.ofNat 64 (4 * 4))
      (mod4_add halign (by decide))
      (eval_cbz_w1_44_not_taken (acqPc + 16#64) rb4 st.toWord rfl hne)
      (by bv_omega : acqPc + 16#64 + 4#64 = acqPc + 20#64)
      (entails_of_eq (by ac_rfl)) ?_
    refine (entails_of_eq (by ac_rfl : _ =
      iprop((£ 1 : MtIPropFor Extra) ∗ (£ 1 : MtIPropFor Extra) ∗
            (mtCpuLse ∗ codeWords acqPc futexMutexAcquireWords ∗ inv N.mask (futexMutexInv γ l R) ∗
             erasedTrace ∗ regsOwnAt tid rb4 ∗ exclMonAt tid none ∗ K)))).trans ?_
    refine sep_elim_right.trans (sep_elim_right.trans ?_)
    have hst0 : rb4.x4 = l ∧ PreservesCalleeRegs rb rb4 := ⟨hx0, PreservesCalleeRegs.refl rb⟩
    exact (pure_intro_sep_l hst0).trans (hloop rb4)

/-- Specification of `futexMutexReleaseWords`, valid in **both** `.tot` and `.div` and for
    arbitrary (possibly non-timeless) `R`. -/
theorem futexMutex_release {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {γ : GName}
    {l relPc : BitVec 64} {R : MtIPropFor Extra} {rb : MachineRegs} {r : ExclRes}
    (hthreads : prog.threading = .multiThread)
    (halign : relPc.toNat % 4 = 0)
    (hsub : N.mask ⊆ E)
    (hx0 : rb.x0 = l) :
    iprop(codeWords relPc futexMutexReleaseWords ∗ isFutexMutex N γ l R ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗ futexMutexLocked γ ∗ R ∗
          (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
            regsOwnAt tid rb' -∗ exclMonAt tid none -∗
            wpModeStop m prog stop tid E rb.x30)) ⊢
      wpModeStop m prog stop tid E relPc := by
  let K : MtIPropFor Extra :=
    iprop(∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
      regsOwnAt tid rb' -∗ exclMonAt tid none -∗
      wpModeStop m prog stop tid E rb.x30)
  change iprop(codeWords relPc futexMutexReleaseWords ∗ isFutexMutex N γ l R ∗ erasedTrace ∗
               regsOwnAt tid rb ∗ exclMonAt tid r ∗ futexMutexLocked γ ∗ R ∗ K) ⊢ _
  unfold futexMutexLocked
  refine sep_swap12.trans (isFutexMutex_elim fun hl hva => ?_)
  -- +0: movz w2, #0
  let rb1 : MachineRegs := { rb with x2 := 0#64 }
  refine wpModeStop_pure_step (ws := futexMutexReleaseWords) (rb := rb)
    (R := iprop(mtCpuLse ∗ inv N.mask (futexMutexInv γ l R) ∗ exclMonAt tid r ∗ exclTok γ ∗ R ∗ K))
    (rb' := rb1) 0 rfl
    (by bv_omega : relPc = relPc + BitVec.ofNat 64 (4 * 0))
    halign rfl rfl (entails_of_eq (by ac_rfl)) ?_
  -- +4: swpal w2, w1, [x0]
  refine wpModeStop_step_inv (I := futexMutexInv γ l R)
    (R := iprop(mtCpuLse ∗ codeWords relPc futexMutexReleaseWords ∗ erasedTrace ∗ regsOwnAt tid rb1 ∗
                exclMonAt tid r ∗ exclTok γ ∗ R ∗ K))
    hsub (entails_of_eq (by ac_rfl)) ?_
  refine (sep_mono ((later_mono (futexMutexInv_unpack γ l R)).trans later_exists.mpr) .rfl).trans
    (exists_elim_sep_l fun st => ?_)
  refine (sep_mono later_sep.mp .rfl).trans ?_
  cases st with
  | unlocked =>
    simp only [futexMutexPayload]
    refine (sep_mono (sep_mono .rfl later_sep.mp) .rfl).trans ?_
    refine wpOneStepModeStop_timeless_step (A := exclTok (Extra := Extra) γ)
      (R := iprop(▷ ptsTo32 l (.own 1) 0#32 ∗ ▷ R ∗ mtCpuLse ∗ codeWords relPc futexMutexReleaseWords ∗
                  erasedTrace ∗ regsOwnAt tid rb1 ∗ exclMonAt tid r ∗ exclTok γ ∗ R ∗ K))
      (entails_of_eq (by ac_rfl)) ?_
    refine (entails_of_eq (by ac_rfl : _ =
      iprop((exclTok γ ∗ exclTok γ) ∗
            (▷ ptsTo32 l (.own 1) 0#32 ∗ ▷ R ∗ mtCpuLse ∗ codeWords relPc futexMutexReleaseWords ∗
             erasedTrace ∗ regsOwnAt tid rb1 ∗ exclMonAt tid r ∗ R ∗ K)))).trans ?_
    exact (sep_mono (exclTok_exclusive (Extra := Extra) γ) .rfl).trans (pure_elim_sep_l False.elim)
  | locked =>
    simp only [FutexMutexState.toWord]
    refine wpOneStepModeStop_timeless_step (A := ptsTo32 (Extra := Extra) l (.own 1) 1#32)
      (R := iprop(▷ futexMutexPayload γ R .locked ∗ mtCpuLse ∗ codeWords relPc futexMutexReleaseWords ∗
                  erasedTrace ∗ regsOwnAt tid rb1 ∗ exclMonAt tid r ∗ exclTok γ ∗ R ∗ K))
      (entails_of_eq (by ac_rfl)) ?_
    refine wpOneStepModeStop_mode_run_of_tot
      (R := iprop(▷ futexMutexPayload γ R .locked ∗ codeWords relPc futexMutexReleaseWords ∗
                  erasedTrace ∗ exclTok γ ∗ R ∗ K))
      (wpOneStep_atomicRmw32 (word := 0xb8e28001#32) (old := 1#32)
        (op := .SWP) (acq := true) (rel := true) (rs := .gpr 2#5) (rn := .gpr 0#5) (rt := .gpr 1#5)
        (rb := rb1) (r := r)
        (mod4_add halign (by decide)) (by decide) (by decide) hx0 hl)
      ((entails_of_eq (by ac_rfl : _ =
        iprop(codeWords relPc futexMutexReleaseWords ∗ erasedTrace ∗
              mtCpuLse ∗ ptsTo32 l (.own 1) 1#32 ∗ ▷ futexMutexPayload γ R .locked ∗
              regsOwnAt tid rb1 ∗ exclMonAt tid r ∗ exclTok γ ∗ R ∗ K))).trans
        ((sep_mono (codeWords_dup_lookup 1 rfl
          (by bv_omega : relPc + 4#64 = relPc + BitVec.ofNat 64 (4 * 1)))
          (sep_mono (sep_dup_l .rfl) .rfl)).trans (entails_of_eq (by ac_rfl)))) ?_
    rw [threadContOf_runnable, writeReg_w32_x1, evalAtomicOp_swp32,
      show (rb1.readReg64 (.gpr 2#5)).truncate 32 = 0#32 from rfl,
      show (1#32 : BitVec 32).zeroExtend 64 = 1#64 from rfl]
    refine ((entails_of_eq (by ac_rfl : _ =
      iprop((ptsTo32 l (.own 1) 0#32 ∗ R ∗ exclTok γ) ∗
            (▷ futexMutexPayload γ R .locked ∗ codeWords relPc futexMutexReleaseWords ∗
             erasedTrace ∗ regsOwnAt tid { rb1 with x1 := 1#64 } ∗
             exclMonAt tid none ∗ K)))).trans
      (sep_mono ((futexMutexInv_unlocked (Extra := Extra) γ l R).trans later_intro) ?_)).trans
      Iris.fupd_intro
    refine sep_elim_right.trans ?_
    refine wpModeStop_congr_pc (by bv_omega : relPc + 4#64 + 4#64 = relPc + 8#64) ?_
    -- +8: sub w1, w1, #1 (= 0)
    let rb2 : MachineRegs := { rb1 with x1 := 1#64 }
    let rb3 : MachineRegs := { rb2 with x1 := 0#64 }
    refine wpModeStop_pure_step (R := iprop(exclMonAt tid none ∗ K)) (rb' := rb3) 2 rfl
      (by bv_omega : relPc + 8#64 = relPc + BitVec.ofNat 64 (4 * 2))
      (mod4_add halign (by decide))
      (eval_sub_w1_w1_1 (relPc + 8#64) rb2 1#32 0#32 rfl (by decide))
      (by bv_omega : relPc + 8#64 + 4#64 = relPc + 12#64) .rfl ?_
    -- +12: cbz w1, #20 (taken -> +32, skip FUTEX_WAKE)
    refine wpModeStop_pure_step (R := iprop(exclMonAt tid none ∗ K)) (rb' := rb3) 3 rfl
      (by bv_omega : relPc + 12#64 = relPc + BitVec.ofNat 64 (4 * 3))
      (mod4_add halign (by decide)) rfl
      (by bv_omega : relPc + 12#64 + 20#64 = relPc + 32#64) .rfl ?_
    -- +32: ret
    refine wpModeStop_pure_step (R := iprop(exclMonAt tid none ∗ K)) (rb' := rb3) 8 rfl
      (by bv_omega : relPc + 32#64 = relPc + BitVec.ofNat 64 (4 * 8))
      (mod4_add halign (by decide)) rfl rfl .rfl ?_
    refine sep_elim_right.trans (sep_elim_right.trans ?_)
    refine (entails_of_eq (by ac_rfl : _ =
      iprop(K ∗ regsOwnAt tid rb3 ∗ exclMonAt tid none))).trans ?_
    dsimp only [K]
    refine (sep_mono (forall_elim rb3) .rfl).trans ?_
    refine (sep_mono ((pure_intro_sep_l (PreservesCalleeRegs.refl rb)).trans wand_elim_right) .rfl).trans ?_
    refine sep_assoc.mpr.trans ((sep_mono wand_elim_left .rfl).trans ?_)
    exact wand_elim_left
  | contended =>
    simp only [FutexMutexState.toWord]
    refine wpOneStepModeStop_timeless_step (A := ptsTo32 (Extra := Extra) l (.own 1) 2#32)
      (R := iprop(▷ futexMutexPayload γ R .contended ∗ mtCpuLse ∗ codeWords relPc futexMutexReleaseWords ∗
                  erasedTrace ∗ regsOwnAt tid rb1 ∗ exclMonAt tid r ∗ exclTok γ ∗ R ∗ K))
      (entails_of_eq (by ac_rfl)) ?_
    refine wpOneStepModeStop_mode_run_of_tot
      (R := iprop(▷ futexMutexPayload γ R .contended ∗ codeWords relPc futexMutexReleaseWords ∗
                  erasedTrace ∗ exclTok γ ∗ R ∗ K))
      (wpOneStep_atomicRmw32 (word := 0xb8e28001#32) (old := 2#32)
        (op := .SWP) (acq := true) (rel := true) (rs := .gpr 2#5) (rn := .gpr 0#5) (rt := .gpr 1#5)
        (rb := rb1) (r := r)
        (mod4_add halign (by decide)) (by decide) (by decide) hx0 hl)
      ((entails_of_eq (by ac_rfl : _ =
        iprop(codeWords relPc futexMutexReleaseWords ∗ erasedTrace ∗
              mtCpuLse ∗ ptsTo32 l (.own 1) 2#32 ∗ ▷ futexMutexPayload γ R .contended ∗
              regsOwnAt tid rb1 ∗ exclMonAt tid r ∗ exclTok γ ∗ R ∗ K))).trans
        ((sep_mono (codeWords_dup_lookup 1 rfl
          (by bv_omega : relPc + 4#64 = relPc + BitVec.ofNat 64 (4 * 1)))
          (sep_mono (sep_dup_l .rfl) .rfl)).trans (entails_of_eq (by ac_rfl)))) ?_
    rw [threadContOf_runnable, writeReg_w32_x1, evalAtomicOp_swp32,
      show (rb1.readReg64 (.gpr 2#5)).truncate 32 = 0#32 from rfl,
      show (2#32 : BitVec 32).zeroExtend 64 = 2#64 from rfl]
    refine ((entails_of_eq (by ac_rfl : _ =
      iprop((ptsTo32 l (.own 1) 0#32 ∗ R ∗ exclTok γ) ∗
            (▷ futexMutexPayload γ R .contended ∗ codeWords relPc futexMutexReleaseWords ∗
             erasedTrace ∗ regsOwnAt tid { rb1 with x1 := 2#64 } ∗
             exclMonAt tid none ∗ K)))).trans
      (sep_mono ((futexMutexInv_unlocked (Extra := Extra) γ l R).trans later_intro) ?_)).trans
      Iris.fupd_intro
    refine sep_elim_right.trans ?_
    refine wpModeStop_congr_pc (by bv_omega : relPc + 4#64 + 4#64 = relPc + 8#64) ?_
    -- +8: sub w1, w1, #1 (= 1)
    let rb2 : MachineRegs := { rb1 with x1 := 2#64 }
    let rb3 : MachineRegs := { rb2 with x1 := 1#64 }
    refine wpModeStop_pure_step (R := iprop(exclMonAt tid none ∗ K)) (rb' := rb3) 2 rfl
      (by bv_omega : relPc + 8#64 = relPc + BitVec.ofNat 64 (4 * 2))
      (mod4_add halign (by decide))
      (eval_sub_w1_w1_1 (relPc + 8#64) rb2 2#32 1#32 rfl (by decide))
      (by bv_omega : relPc + 8#64 + 4#64 = relPc + 12#64) .rfl ?_
    -- +12: cbz w1, #20 (not taken -> +16)
    refine wpModeStop_pure_step (R := iprop(exclMonAt tid none ∗ K)) (rb' := rb3) 3 rfl
      (by bv_omega : relPc + 12#64 = relPc + BitVec.ofNat 64 (4 * 3))
      (mod4_add halign (by decide)) rfl
      (by bv_omega : relPc + 12#64 + 4#64 = relPc + 16#64) .rfl ?_
    -- +16..+32: FUTEX_WAKE_PRIVATE(x0, 1); ret
    refine wpModeStop_futex_wake1_ret (base := relPc) (ws := futexMutexReleaseWords) (i0 := 4)
      (rb := rb3) (F := iprop(exclMonAt tid none ∗ K)) hthreads (mod4_add halign (by decide))
      hl hva hx0 (by bv_omega) rfl rfl rfl rfl rfl .rfl fun rb4 hp4 => ?_
    refine (entails_of_eq (by ac_rfl : _ =
      iprop(K ∗ regsOwnAt tid rb4 ∗ exclMonAt tid none))).trans ?_
    dsimp only [K]
    refine (sep_mono (forall_elim rb4) .rfl).trans ?_
    refine (sep_mono ((pure_intro_sep_l hp4).trans wand_elim_right) .rfl).trans ?_
    refine sep_assoc.mpr.trans ((sep_mono wand_elim_left .rfl).trans ?_)
    exact wand_elim_left

/-- Verified `IsLock` instance for the 3-state blocking `FutexMutex` over native Slot-13
    `ExclMonUR`. -/
def futexMutex_isLock : IsLock (Extra := Extra) GName where
  isLock := isFutexMutex
  locked := futexMutexLocked
  permit := fun _ => iprop(emp)
  isLock_persistent := inferInstance
  locked_timeless := inferInstance
  locked_exclusive := futexMutexLocked_exclusive
  acquireWords := futexMutexAcquireWords
  releaseWords := futexMutexReleaseWords
  acquire_spec := fun {prog stop tid N E γ l acqPc R rb r} hthreads halign hsub hx0 => by
    refine Entails.trans ?_
      (futexMutex_acquire (γ := γ) (R := R) (r := r) hthreads halign hsub hx0)
    refine (entails_of_eq (by ac_rfl : _ =
      iprop((emp : MtIPropFor Extra) ∗
            (codeWords acqPc futexMutexAcquireWords ∗ isFutexMutex N γ l R ∗ erasedTrace ∗
             regsOwnAt tid rb ∗ exclMonAt tid r ∗
             (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
               regsOwnAt tid rb' -∗ exclMonAt tid none -∗ futexMutexLocked γ -∗ R -∗
               wpStop prog stop tid E rb.x30))))).trans sep_elim_right
  release_spec := fun {m prog stop tid N E γ l relPc R rb r} hthreads halign hsub hx0 => by
    refine Entails.trans ?_
      (futexMutex_release (m := m) (γ := γ) (R := R) (r := r) hthreads halign hsub hx0)
    refine sep_mono .rfl (sep_mono .rfl (sep_mono .rfl
      (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl ?_))))))
    refine forall_intro fun rb' => wand_intro (wand_intro (wand_intro ?_))
    refine (sep_mono (sep_mono (sep_mono (forall_elim rb') .rfl) .rfl) .rfl).trans ?_
    refine (sep_mono (sep_mono wand_elim_left .rfl) .rfl).trans ?_
    refine (sep_mono wand_elim_left .rfl).trans ?_
    refine wand_elim_left.trans ?_
    exact sep_emp.mpr.trans wand_elim_left

@[simp] theorem futexMutex_isLock_isLock :
    (futexMutex_isLock (Extra := Extra)).isLock = isFutexMutex := by rfl
@[simp] theorem futexMutex_isLock_locked :
    (futexMutex_isLock (Extra := Extra)).locked = futexMutexLocked := by rfl
@[simp] theorem futexMutex_isLock_permit (γ : GName) :
    (futexMutex_isLock (Extra := Extra)).permit γ = iprop(emp) := by rfl
@[simp] theorem futexMutex_isLock_acquireWords :
    (futexMutex_isLock (Extra := Extra)).acquireWords = futexMutexAcquireWords := by rfl
@[simp] theorem futexMutex_isLock_releaseWords :
    (futexMutex_isLock (Extra := Extra)).releaseWords = futexMutexReleaseWords := by rfl

end FutexMutexProofs

/-! ## 3. Blocking One-Shot `FutexLatch` -/

/-- Ghost-name bundle identifying an allocated `FutexLatch`. -/
structure LatchHandle where
  os    : GName
  claim : GName
  deriving DecidableEq, Repr

/-- Exclusive token authorizing a single `futexLatch_signal` transferring `P`. -/
def latchSignaler {Extra : Nat → Iris.GFunctor} [InConstG Extra (OneShotUR Unit)]
    (γ : LatchHandle) : MtIPropFor Extra :=
  pending (α := Unit) γ.os

/-- Exclusive token authorizing a single `futexLatch_wait` receiving `P`. -/
def latchWaiter {Extra : Nat → Iris.GFunctor} [InConstG Extra ExclTokUR]
    (γ : LatchHandle) : MtIPropFor Extra :=
  exclTok γ.claim

/-- One-shot blocking futex latch invariant: `0` before signal, `1` (with `shot γ.os ()` and
    either unclaimed `P` or the spent `exclTok γ.claim`) after signal. -/
def futexLatchInv {Extra : Nat → Iris.GFunctor}
    [InConstG Extra (OneShotUR Unit)] [InConstG Extra ExclTokUR]
    (γ : LatchHandle) (l : BitVec 64) (P : MtIPropFor Extra) : MtIPropFor Extra :=
  iprop(ptsTo32 l (.own 1) 0#32 ∨
        (ptsTo32 l (.own 1) 1#32 ∗ shot γ.os () ∗ (P ∨ exclTok γ.claim)))

/-- Persistent one-shot futex latch predicate. -/
def isFutexLatch {Extra : Nat → Iris.GFunctor}
    [InConstG Extra (OneShotUR Unit)] [InConstG Extra ExclTokUR]
    (N : AtomSep.MtIris.Namespace) (γ : LatchHandle) (l : BitVec 64) (P : MtIPropFor Extra) : MtIPropFor Extra :=
  iprop(⌜l.toNat % 4 = 0 ∧ l.toNat + 4 ≤ USER_VA_LIMIT⌝ ∗ inv N.mask (futexLatchInv γ l P))

section FutexLatchProofs

variable {Extra : Nat → Iris.GFunctor}
variable [InConstG Extra (OneShotUR Unit)] [InConstG Extra ExclTokUR]

omit [InConstG Extra ExclTokUR] in
instance instTimelessLatchSignaler (γ : LatchHandle) :
    Timeless (latchSignaler (Extra := Extra) γ) := by
  unfold latchSignaler; infer_instance

omit [InConstG Extra (OneShotUR Unit)] in
instance instTimelessLatchWaiter (γ : LatchHandle) :
    Timeless (latchWaiter (Extra := Extra) γ) := by
  unfold latchWaiter; infer_instance

instance instPersistentIsFutexLatch (N : AtomSep.MtIris.Namespace) (γ : LatchHandle) (l : BitVec 64)
    (P : MtIPropFor Extra) : Persistent (isFutexLatch N γ l P) := by
  unfold isFutexLatch; infer_instance

private theorem isFutexLatch_elim {N : AtomSep.MtIris.Namespace} {γ : LatchHandle} {l : BitVec 64}
    {P R Q : MtIPropFor Extra}
    (h : l.toNat % 4 = 0 → l.toNat + 4 ≤ USER_VA_LIMIT →
      iprop(inv N.mask (futexLatchInv γ l P) ∗ R) ⊢ Q) :
    iprop(isFutexLatch N γ l P ∗ R) ⊢ Q := by
  unfold isFutexLatch
  exact sep_assoc.mp.trans (pure_elim_sep_l fun ⟨hl, hva⟩ => h hl hva)

private theorem futexLatchInv_unpack (γ : LatchHandle) (l : BitVec 64) (P : MtIPropFor Extra) :
    futexLatchInv (Extra := Extra) γ l P ⊢
      iprop(ptsTo32 l (.own 1) 0#32 ∨
            (ptsTo32 l (.own 1) 1#32 ∗ shot γ.os () ∗ (P ∨ exclTok γ.claim))) := .rfl

private theorem futexLatchInv_unsignaled (γ : LatchHandle) (l : BitVec 64) (P : MtIPropFor Extra) :
    ptsTo32 (Extra := Extra) l (.own 1) 0#32 ⊢ futexLatchInv γ l P :=
  or_intro_l

private theorem futexLatchInv_ready (γ : LatchHandle) (l : BitVec 64) (P : MtIPropFor Extra) :
    iprop(ptsTo32 (Extra := Extra) l (.own 1) 1#32 ∗ shot γ.os () ∗ P) ⊢
      futexLatchInv γ l P :=
  (sep_mono .rfl (sep_mono .rfl or_intro_l)).trans or_intro_r

private theorem futexLatchInv_claimed (γ : LatchHandle) (l : BitVec 64) (P : MtIPropFor Extra) :
    iprop(ptsTo32 (Extra := Extra) l (.own 1) 1#32 ∗ shot γ.os () ∗ exclTok γ.claim) ⊢
      futexLatchInv γ l P :=
  (sep_mono .rfl (sep_mono .rfl or_intro_r)).trans or_intro_r

private theorem futexLatchInv_open_ptsTo (γ : LatchHandle) (l : BitVec 64) (P : MtIPropFor Extra) :
    futexLatchInv (Extra := Extra) γ l P ⊢
      iprop(∃ v : BitVec 32,
        ptsTo32 l (.own 1) v ∗ (ptsTo32 l (.own 1) v -∗ futexLatchInv γ l P)) := by
  refine (futexLatchInv_unpack γ l P).trans (or_elim ?_ ?_)
  · refine (sep_emp.mpr.trans (sep_mono .rfl (wand_intro ?_))).trans
      (exists_intro (Ψ := fun v : BitVec 32 =>
        iprop(ptsTo32 l (.own 1) v ∗ (ptsTo32 l (.own 1) v -∗ futexLatchInv γ l P))) 0#32)
    exact sep_elim_right.trans (futexLatchInv_unsignaled γ l P)
  · refine (sep_mono .rfl (wand_intro ?_)).trans
      (exists_intro (Ψ := fun v : BitVec 32 =>
        iprop(ptsTo32 l (.own 1) v ∗ (ptsTo32 l (.own 1) v -∗ futexLatchInv γ l P))) 1#32)
    exact sep_comm.mp.trans or_intro_r

/-- Ghost allocation of a `FutexLatch` from a zeroed, 4-byte-aligned user-VA word. -/
theorem futexLatch_alloc (N : AtomSep.MtIris.Namespace) (E : CoPset) {l : BitVec 64} (P : MtIPropFor Extra)
    (hl : l.toNat % 4 = 0) (hva : l.toNat + 4 ≤ USER_VA_LIMIT) :
    ptsTo32 (Extra := Extra) l (.own 1) 0#32 ⊢
      |={E, E}=> iprop(∃ γ : LatchHandle,
        isFutexLatch N γ l P ∗ latchSignaler γ ∗ latchWaiter γ) := by
  refine fupd_step (pending_alloc_fupd (Extra := Extra) (α := Unit) E) emp_sep.mpr ?_
  refine exists_elim_sep_l fun γos => ?_
  refine fupd_step (exclTok_alloc_fupd (Extra := Extra) E) emp_sep.mpr ?_
  refine exists_elim_sep_l fun γcl => ?_
  let γ : LatchHandle := ⟨γos, γcl⟩
  refine fupd_step (later_intro.trans (inv_alloc_ns (Extra := Extra) N E (futexLatchInv γ l P)))
    (R := iprop(pending (α := Unit) γos ∗ exclTok γcl))
    ((entails_of_eq (by ac_rfl)).trans (sep_mono (futexLatchInv_unsignaled γ l P) .rfl)) ?_
  refine (Entails.trans ?_ Iris.fupd_intro)
  have hok : l.toNat % 4 = 0 ∧ l.toNat + 4 ≤ USER_VA_LIMIT := ⟨hl, hva⟩
  refine (pure_intro_sep_l hok).trans ?_
  refine (Entails.trans ?_ (exists_intro (Ψ := fun γ : LatchHandle =>
    iprop(isFutexLatch N γ l P ∗ latchSignaler γ ∗ latchWaiter γ)) γ))
  unfold isFutexLatch latchSignaler latchWaiter
  exact entails_of_eq (by ac_rfl)

/-- Specification of `futexLatchSignalWords` (valid in **both** `.tot` and `.div`, arbitrary
    non-timeless `P`): stores `1` with `STLR`, deposits `P`, and calls `FUTEX_WAKE_PRIVATE(l, 1)`. -/
theorem futexLatch_signal {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {γ : LatchHandle}
    {l sigPc : BitVec 64} {P : MtIPropFor Extra} {rb : MachineRegs} {r : ExclRes}
    (hthreads : prog.threading = .multiThread)
    (halign : sigPc.toNat % 4 = 0)
    (hsub : N.mask ⊆ E)
    (hx0 : rb.x0 = l) :
    iprop(codeWords sigPc futexLatchSignalWords ∗ isFutexLatch N γ l P ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗ latchSignaler γ ∗ P ∗
          (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
            regsOwnAt tid rb' -∗ exclMonAt tid none -∗
            wpModeStop m prog stop tid E rb.x30)) ⊢
      wpModeStop m prog stop tid E sigPc := by
  let K : MtIPropFor Extra :=
    iprop(∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
      regsOwnAt tid rb' -∗ exclMonAt tid none -∗
      wpModeStop m prog stop tid E rb.x30)
  change iprop(codeWords sigPc futexLatchSignalWords ∗ isFutexLatch N γ l P ∗ erasedTrace ∗
               regsOwnAt tid rb ∗ exclMonAt tid r ∗ latchSignaler γ ∗ P ∗ K) ⊢ _
  unfold latchSignaler
  refine sep_swap12.trans (isFutexLatch_elim fun hl hva => ?_)
  -- +0: movz w1, #1
  let rb1 : MachineRegs := { rb with x1 := 1#64 }
  refine wpModeStop_pure_step (ws := futexLatchSignalWords) (rb := rb)
    (R := iprop(inv N.mask (futexLatchInv γ l P) ∗ exclMonAt tid r ∗ pending (α := Unit) γ.os ∗ P ∗ K))
    (rb' := rb1) 0 rfl
    (by bv_omega : sigPc = sigPc + BitVec.ofNat 64 (4 * 0))
    halign rfl rfl (entails_of_eq (by ac_rfl)) ?_
  -- +4: stlr w1, [x0]
  refine wpModeStop_step_inv (I := futexLatchInv γ l P)
    (R := iprop(codeWords sigPc futexLatchSignalWords ∗ erasedTrace ∗ regsOwnAt tid rb1 ∗
                exclMonAt tid r ∗ pending (α := Unit) γ.os ∗ P ∗ K))
    hsub (entails_of_eq (by ac_rfl)) ?_
  refine (sep_mono ((later_mono (futexLatchInv_unpack γ l P)).trans later_or.mp) .rfl).trans
    (or_elim_sep_l ?_ ?_)
  · refine wpOneStepModeStop_timeless_step (A := ptsTo32 (Extra := Extra) l (.own 1) 0#32)
      (R := iprop(codeWords sigPc futexLatchSignalWords ∗ erasedTrace ∗ regsOwnAt tid rb1 ∗
                  exclMonAt tid r ∗ pending (α := Unit) γ.os ∗ P ∗ K))
      .rfl ?_
    refine wpOneStepModeStop_mode_run_of_tot
      (R := iprop(codeWords sigPc futexLatchSignalWords ∗ erasedTrace ∗
                  pending (α := Unit) γ.os ∗ P ∗ K))
      (wpOneStep_stlr32 (word := 0x889ffc01#32) (old := 0#32)
        (rn := .gpr 0#5) (rt := .gpr 1#5) (rb := rb1) (r := r)
        (mod4_add halign (by decide)) (by decide) (by decide) hx0 hl)
      ((entails_of_eq (by ac_rfl : _ =
        iprop(codeWords sigPc futexLatchSignalWords ∗ erasedTrace ∗
              ptsTo32 l (.own 1) 0#32 ∗ regsOwnAt tid rb1 ∗ exclMonAt tid r ∗
              pending (α := Unit) γ.os ∗ P ∗ K))).trans
        ((sep_mono (codeWords_dup_lookup 1 rfl
          (by bv_omega : sigPc + 4#64 = sigPc + BitVec.ofNat 64 (4 * 1)))
          (sep_mono (sep_dup_l .rfl) .rfl)).trans (entails_of_eq (by ac_rfl)))) ?_
    rw [threadContOf_runnable, show (rb1.readReg64 (.gpr 1#5)).truncate 32 = 1#32 from rfl]
    refine fupd_bupd_step (pending_shoot (Extra := Extra) γ.os ())
      (R := iprop(regsOwnAt tid rb1 ∗ exclMonAt tid none ∗ ptsTo32 l (.own 1) 1#32 ∗
                  codeWords sigPc futexLatchSignalWords ∗ erasedTrace ∗ P ∗ K))
      (entails_of_eq (by ac_rfl)) ?_
    refine ((entails_of_eq (by ac_rfl : _ =
      iprop((ptsTo32 l (.own 1) 1#32 ∗ shot γ.os () ∗ P) ∗
            (codeWords sigPc futexLatchSignalWords ∗ erasedTrace ∗
             regsOwnAt tid rb1 ∗ exclMonAt tid none ∗ K)))).trans
      (sep_mono ((futexLatchInv_ready (Extra := Extra) γ l P).trans later_intro) ?_)).trans
      Iris.fupd_intro
    refine wpModeStop_congr_pc (by bv_omega : sigPc + 4#64 + 4#64 = sigPc + 8#64) ?_
    -- +8..+24: FUTEX_WAKE_PRIVATE(x0, 1); ret
    refine wpModeStop_futex_wake1_ret (base := sigPc) (ws := futexLatchSignalWords) (i0 := 2)
      (rb := rb1) (F := iprop(exclMonAt tid none ∗ K)) hthreads (mod4_add halign (by decide))
      hl hva hx0 (by bv_omega) rfl rfl rfl rfl rfl .rfl fun rb2 hp2 => ?_
    refine (entails_of_eq (by ac_rfl : _ =
      iprop(K ∗ regsOwnAt tid rb2 ∗ exclMonAt tid none))).trans ?_
    dsimp only [K]
    refine (sep_mono (forall_elim rb2) .rfl).trans ?_
    refine (sep_mono ((pure_intro_sep_l hp2).trans wand_elim_right) .rfl).trans ?_
    refine sep_assoc.mpr.trans ((sep_mono wand_elim_left .rfl).trans ?_)
    exact wand_elim_left
  · refine (sep_mono (later_sep.mp.trans (sep_mono .rfl later_sep.mp)) .rfl).trans ?_
    refine wpOneStepModeStop_timeless_step (A := shot (Extra := Extra) γ.os ())
      (R := iprop(▷ ptsTo32 l (.own 1) 1#32 ∗ ▷ (P ∨ exclTok γ.claim) ∗
                  codeWords sigPc futexLatchSignalWords ∗ erasedTrace ∗ regsOwnAt tid rb1 ∗
                  exclMonAt tid r ∗ pending (α := Unit) γ.os ∗ P ∗ K))
      (entails_of_eq (by ac_rfl)) ?_
    refine (entails_of_eq (by ac_rfl : _ =
      iprop((pending (α := Unit) γ.os ∗ shot γ.os ()) ∗
            (▷ ptsTo32 l (.own 1) 1#32 ∗ ▷ (P ∨ exclTok γ.claim) ∗
             codeWords sigPc futexLatchSignalWords ∗ erasedTrace ∗ regsOwnAt tid rb1 ∗
             exclMonAt tid r ∗ P ∗ K)))).trans ?_
    exact (sep_mono (pending_shot_false (Extra := Extra) γ.os ()) .rfl).trans
      (pure_elim_sep_l False.elim)

/-- Explicit-frame `.div` (`wpStop`) helper for `futexLatch_signal`. -/
theorem futexLatch_signal_frame_div {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {γ : LatchHandle}
    {l sigPc : BitVec 64} {P Q F : MtIPropFor Extra} {rb : MachineRegs} {r : ExclRes}
    (hthreads : prog.threading = .multiThread)
    (halign : sigPc.toNat % 4 = 0)
    (hsub : N.mask ⊆ E)
    (hx0 : rb.x0 = l)
    (hsplit : Q ⊢ iprop(codeWords sigPc futexLatchSignalWords ∗ isFutexLatch N γ l P ∗
                        erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
                        latchSignaler γ ∗ P ∗ F))
    (hcont : ∀ rb' : MachineRegs, PreservesCalleeRegs rb rb' →
      iprop(regsOwnAt tid rb' ∗ exclMonAt tid none ∗ F) ⊢ wpStop prog stop tid E rb.x30) :
    Q ⊢ wpStop prog stop tid E sigPc := by
  have hs := futexLatch_signal (m := .div) (prog := prog) (stop := stop)
    (tid := tid) (γ := γ) (P := P) (r := r) hthreads halign hsub hx0
  simp only [wpModeStop_div] at hs
  refine hsplit.trans (Entails.trans ?_ hs)
  refine sep_mono .rfl (sep_mono .rfl (sep_mono .rfl
    (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl ?_))))))
  refine forall_intro fun rb' => wand_intro_left (pure_elim_sep_l fun hp =>
    wand_intro (wand_intro ?_))
  exact (entails_of_eq (by ac_rfl)).trans (hcont rb' hp)

/-- Specification of `futexLatchWaitWords` (`.div`, arbitrary non-timeless `P`): loops with `LDAR`
    and `FUTEX_WAIT_PRIVATE(l, 0, 0)` until signaled, then exchanges `latchWaiter γ` for `P`. -/
theorem futexLatch_wait {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {γ : LatchHandle}
    {l waitPc : BitVec 64} {P : MtIPropFor Extra} {rb : MachineRegs}
    (hthreads : prog.threading = .multiThread)
    (halign : waitPc.toNat % 4 = 0)
    (hsub : N.mask ⊆ E)
    (hx0 : rb.x0 = l) :
    iprop(codeWords waitPc futexLatchWaitWords ∗ isFutexLatch N γ l P ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ latchWaiter γ ∗
          (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
            regsOwnAt tid rb' -∗ P -∗ wpStop prog stop tid E rb.x30)) ⊢
      wpStop prog stop tid E waitPc := by
  let K : MtIPropFor Extra :=
    iprop(∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
      regsOwnAt tid rb' -∗ P -∗ wpStop prog stop tid E rb.x30)
  change iprop(codeWords waitPc futexLatchWaitWords ∗ isFutexLatch N γ l P ∗ erasedTrace ∗
               regsOwnAt tid rb ∗ latchWaiter γ ∗ K) ⊢ _
  unfold latchWaiter
  refine sep_swap12.trans (isFutexLatch_elim fun hl hva => ?_)
  -- +0: add x4, x0, #0 (mints initial £ 1)
  refine wpStop_pure_step_lc (ws := futexLatchWaitWords)
    (R := iprop(inv N.mask (futexLatchInv γ l P) ∗ exclTok γ.claim ∗ K))
    (rb' := { rb with x4 := rb.x0 }) 0 rfl
    (by bv_omega : waitPc = waitPc + BitVec.ofNat 64 (4 * 0))
    halign (eval_add_x4_x0_0 waitPc rb) rfl (entails_of_eq (by ac_rfl)) ?_
  let loopP : MachineRegs → MtIPropFor Extra := fun rb' =>
    iprop(⌜rb'.x4 = l ∧ PreservesCalleeRegs rb rb'⌝ ∗
          codeWords waitPc futexLatchWaitWords ∗ inv N.mask (futexLatchInv γ l P) ∗
          erasedTrace ∗ (£ 1 : MtIPropFor Extra) ∗
          regsOwnAt tid rb' ∗ exclTok γ.claim ∗ K)
  let IH : MtIPropFor Extra :=
    iprop(∀ y : MachineRegs, loopP y -∗ wpStop prog stop tid E (waitPc + 4#64))
  have hloop : ∀ rb', loopP rb' ⊢ wpStop prog stop tid E (waitPc + 4#64) := by
    refine wpStop_loeb_at (P := loopP) fun rb' => ?_
    change iprop(▷ IH ∗
      (⌜rb'.x4 = l ∧ PreservesCalleeRegs rb rb'⌝ ∗
       codeWords waitPc futexLatchWaitWords ∗ inv N.mask (futexLatchInv γ l P) ∗
       erasedTrace ∗ (£ 1 : MtIPropFor Extra) ∗
       regsOwnAt tid rb' ∗ exclTok γ.claim ∗ K)) ⊢ _
    refine sep_comm.mp.trans (sep_assoc.mp.trans (pure_elim_sep_l fun ⟨hx4', hpres⟩ => ?_))
    -- +4: ldar w1, [x4] (opens invariant with £ 1, strips ▷ from IH, mints fresh £ 1)
    refine wpStop_step_inv_lc (I := futexLatchInv γ l P)
      (R := iprop(codeWords waitPc futexLatchWaitWords ∗ inv N.mask (futexLatchInv γ l P) ∗
                  erasedTrace ∗ regsOwnAt tid rb' ∗ exclTok γ.claim ∗ K ∗ ▷ IH))
      hsub
      ((entails_of_eq (by ac_rfl : _ =
        iprop(inv N.mask (futexLatchInv γ l P) ∗ (£ 1 : MtIPropFor Extra) ∗
              codeWords waitPc futexLatchWaitWords ∗ erasedTrace ∗
              regsOwnAt tid rb' ∗ exclTok γ.claim ∗ K ∗ ▷ IH))).trans
        ((sep_mono (sep_dup_l .rfl) .rfl).trans (entails_of_eq (by ac_rfl)))) ?_
    refine (sep_mono (futexLatchInv_unpack γ l P) .rfl).trans (or_elim_sep_l ?_ ?_)
    · -- Unsignaled (`0`): close invariant, sleep via `FUTEX_WAIT_PRIVATE(l, 0, 0)`, loop
      refine wpOneStepModeStop_div_run_later_of_tot
        (L := IH)
        (R := iprop(codeWords waitPc futexLatchWaitWords ∗ inv N.mask (futexLatchInv γ l P) ∗
                    erasedTrace ∗ exclTok γ.claim ∗ K))
        (wpOneStep_ldar32 (word := 0x88dffc81#32) (v := 0#32)
          (rn := .gpr 4#5) (rt := .gpr 1#5) (dq := .own 1) (rb := rb')
          (mod4_add halign (by decide)) (by decide) (by decide) hx4' hl)
        ((entails_of_eq (by ac_rfl : _ =
          iprop(codeWords waitPc futexLatchWaitWords ∗ erasedTrace ∗
                ptsTo32 l (.own 1) 0#32 ∗ inv N.mask (futexLatchInv γ l P) ∗
                regsOwnAt tid rb' ∗ exclTok γ.claim ∗ K ∗ ▷ IH))).trans
          ((sep_mono (codeWords_dup_lookup 1 rfl
            (by bv_omega : waitPc + 4#64 = waitPc + BitVec.ofNat 64 (4 * 1)))
            (sep_mono (sep_dup_l .rfl) .rfl)).trans (entails_of_eq (by ac_rfl)))) ?_
      rw [threadContOf_runnable, writeReg_w32_x1,
        show (0#32 : BitVec 32).zeroExtend 64 = 0#64 from rfl]
      refine ((entails_of_eq (by ac_rfl : _ =
        iprop(ptsTo32 l (.own 1) 0#32 ∗
              ((£ 1 : MtIPropFor Extra) ∗ regsOwnAt tid { rb' with x1 := 0#64 } ∗ IH ∗
               codeWords waitPc futexLatchWaitWords ∗ inv N.mask (futexLatchInv γ l P) ∗
               erasedTrace ∗ exclTok γ.claim ∗ K)))).trans
        (sep_mono (futexLatchInv_unsignaled (Extra := Extra) γ l P) ?_)).trans Iris.fupd_intro
      refine wpStop_congr_pc (by bv_omega : waitPc + 4#64 + 4#64 = waitPc + 8#64) ?_
      -- +8: cbnz w1, #32 (not taken -> +12)
      let rb1 : MachineRegs := { rb' with x1 := 0#64 }
      refine wpStop_pure_step_lc
        (R := iprop((£ 1 : MtIPropFor Extra) ∗ IH ∗ inv N.mask (futexLatchInv γ l P) ∗
                    exclTok γ.claim ∗ K))
        (rb' := rb1) 2 rfl
        (by bv_omega : waitPc + 8#64 = waitPc + BitVec.ofNat 64 (4 * 2))
        (mod4_add halign (by decide)) rfl
        (by bv_omega : waitPc + 8#64 + 4#64 = waitPc + 12#64)
        (entails_of_eq (by ac_rfl)) ?_
      -- +12..+32: FUTEX_WAIT_PRIVATE(x4, 0, 0)
      let Fw : MtIPropFor Extra :=
        iprop(codeWords waitPc futexLatchWaitWords ∗ inv N.mask (futexLatchInv γ l P) ∗
              erasedTrace ∗ exclTok γ.claim ∗ IH ∗ K)
      refine wpStop_futex_wait_seq (base := waitPc) (ws := futexLatchWaitWords) (i0 := 3)
        (val2 := 0#64) (rb := rb1) (I := futexLatchInv γ l P) (F := Fw)
        hthreads (mod4_add halign (by decide)) hsub hl hva hx4'
        (by bv_omega) rfl rfl rfl (fun _ _ => rfl) rfl rfl rfl
        (futexLatchInv_open_ptsTo γ l P) ?_ fun rb2 hx4'' hp2 => ?_
      · refine (entails_of_eq (by ac_rfl : _ =
          iprop((£ 1 : MtIPropFor Extra) ∗ (£ 1 : MtIPropFor Extra) ∗
                codeWords waitPc futexLatchWaitWords ∗ inv N.mask (futexLatchInv γ l P) ∗
                erasedTrace ∗ regsOwnAt tid rb1 ∗ exclTok γ.claim ∗ IH ∗ K))).trans ?_
        refine sep_elim_right.trans (sep_elim_right.trans ?_)
        refine (sep_mono (sep_dup_l .rfl) (sep_mono (sep_dup_l .rfl)
          (sep_mono (sep_dup_l .rfl) .rfl))).trans ?_
        dsimp only [Fw]
        exact entails_of_eq (by ac_rfl)
      · refine wpStop_congr_pc (by bv_omega : waitPc + 12#64 + 24#64 = waitPc + 36#64) ?_
        dsimp only [Fw]
        -- +36: b #-32 (-> +4)
        refine wpStop_pure_step_lc
          (R := iprop((£ 1 : MtIPropFor Extra) ∗ inv N.mask (futexLatchInv γ l P) ∗
                      exclTok γ.claim ∗ IH ∗ K))
          (rb' := rb2) 9 rfl
          (by bv_omega : waitPc + 36#64 = waitPc + BitVec.ofNat 64 (4 * 9))
          (mod4_add halign (by decide)) rfl
          (by bv_omega : waitPc + 36#64 + (-32#64) = waitPc + 4#64)
          (entails_of_eq (by ac_rfl)) ?_
        have hst' : rb2.x4 = l ∧ PreservesCalleeRegs rb rb2 := ⟨hx4'', hpres.trans hp2⟩
        refine (entails_of_eq (by ac_rfl : _ =
          iprop((£ 1 : MtIPropFor Extra) ∗
                IH ∗ (codeWords waitPc futexLatchWaitWords ∗ inv N.mask (futexLatchInv γ l P) ∗
                      erasedTrace ∗ (£ 1 : MtIPropFor Extra) ∗
                      regsOwnAt tid rb2 ∗ exclTok γ.claim ∗ K)))).trans ?_
        refine sep_elim_right.trans ?_
        dsimp only [IH]
        refine (sep_mono (forall_elim rb2) (pure_intro_sep_l hst')).trans ?_
        exact wand_elim_left
    · -- Signaled (`1`): claim `P`, deposit `exclTok γ.claim`, branch to `ret`
      refine (entails_of_eq (by ac_rfl : _ =
        iprop((P ∨ exclTok γ.claim) ∗
              (ptsTo32 l (.own 1) 1#32 ∗ shot γ.os () ∗
               codeWords waitPc futexLatchWaitWords ∗ inv N.mask (futexLatchInv γ l P) ∗
               erasedTrace ∗ regsOwnAt tid rb' ∗ exclTok γ.claim ∗ K ∗ ▷ IH)))).trans
        (or_elim_sep_l ?_ ?_)
      · refine wpOneStepModeStop_div_run_of_tot
          (R := iprop(P ∗ shot γ.os () ∗ codeWords waitPc futexLatchWaitWords ∗
                      inv N.mask (futexLatchInv γ l P) ∗ erasedTrace ∗ exclTok γ.claim ∗ K ∗ ▷ IH))
          (wpOneStep_ldar32 (word := 0x88dffc81#32) (v := 1#32)
            (rn := .gpr 4#5) (rt := .gpr 1#5) (dq := .own 1) (rb := rb')
            (mod4_add halign (by decide)) (by decide) (by decide) hx4' hl)
          ((entails_of_eq (by ac_rfl : _ =
            iprop(codeWords waitPc futexLatchWaitWords ∗ erasedTrace ∗
                  ptsTo32 l (.own 1) 1#32 ∗ P ∗ shot γ.os () ∗
                  inv N.mask (futexLatchInv γ l P) ∗ regsOwnAt tid rb' ∗
                  exclTok γ.claim ∗ K ∗ ▷ IH))).trans
            ((sep_mono (codeWords_dup_lookup 1 rfl
              (by bv_omega : waitPc + 4#64 = waitPc + BitVec.ofNat 64 (4 * 1)))
              (sep_mono (sep_dup_l .rfl) .rfl)).trans (entails_of_eq (by ac_rfl)))) ?_
        rw [threadContOf_runnable, writeReg_w32_x1,
          show (1#32 : BitVec 32).zeroExtend 64 = 1#64 from rfl]
        refine ((entails_of_eq (by ac_rfl : _ =
          iprop((ptsTo32 l (.own 1) 1#32 ∗ shot γ.os () ∗ exclTok γ.claim) ∗
                ((£ 1 : MtIPropFor Extra) ∗ regsOwnAt tid { rb' with x1 := 1#64 } ∗ P ∗
                 codeWords waitPc futexLatchWaitWords ∗ inv N.mask (futexLatchInv γ l P) ∗
                 erasedTrace ∗ K ∗ ▷ IH)))).trans
          (sep_mono (futexLatchInv_claimed (Extra := Extra) γ l P) ?_)).trans Iris.fupd_intro
        refine wpStop_congr_pc (by bv_omega : waitPc + 4#64 + 4#64 = waitPc + 8#64) ?_
        -- +8: cbnz w1, #32 (taken -> +40)
        let rb1 : MachineRegs := { rb' with x1 := 1#64 }
        refine wpStop_pure_step_lc
          (R := iprop((£ 1 : MtIPropFor Extra) ∗ P ∗ inv N.mask (futexLatchInv γ l P) ∗ K ∗ ▷ IH))
          (rb' := rb1) 2 rfl
          (by bv_omega : waitPc + 8#64 = waitPc + BitVec.ofNat 64 (4 * 2))
          (mod4_add halign (by decide)) rfl
          (by bv_omega : waitPc + 8#64 + 32#64 = waitPc + 40#64)
          (entails_of_eq (by ac_rfl)) ?_
        -- +40: ret
        refine wpStop_pure_step_lc (ws := futexLatchWaitWords) (w := 0xd65f03c0#32)
          (rb := rb1) (pc' := rb.x30)
          (R := iprop((£ 1 : MtIPropFor Extra) ∗ (£ 1 : MtIPropFor Extra) ∗ P ∗
                      inv N.mask (futexLatchInv γ l P) ∗ K ∗ ▷ IH))
          (rb' := rb1) 10 rfl
          (by bv_omega : waitPc + 40#64 = waitPc + BitVec.ofNat 64 (4 * 10))
          (mod4_add halign (by decide))
          (by change some (rb'.x30, _) = some (rb.x30, _); rw [hpres.x30_eq])
          rfl (entails_of_eq (by ac_rfl)) ?_
        refine (entails_of_eq (by ac_rfl : _ =
          iprop((£ 1 : MtIPropFor Extra) ∗ (£ 1 : MtIPropFor Extra) ∗ (£ 1 : MtIPropFor Extra) ∗
                codeWords waitPc futexLatchWaitWords ∗ erasedTrace ∗
                inv N.mask (futexLatchInv γ l P) ∗ ▷ IH ∗
                (K ∗ regsOwnAt tid rb1 ∗ P)))).trans ?_
        refine sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans
          (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans ?_))))))
        dsimp only [K]
        refine (sep_mono (forall_elim rb1) .rfl).trans ?_
        refine (sep_mono ((pure_intro_sep_l hpres).trans wand_elim_right) .rfl).trans ?_
        refine sep_assoc.mpr.trans ((sep_mono wand_elim_left .rfl).trans ?_)
        exact wand_elim_left
      · refine (entails_of_eq (by ac_rfl : _ =
          iprop((exclTok γ.claim ∗ exclTok γ.claim) ∗
                (ptsTo32 l (.own 1) 1#32 ∗ shot γ.os () ∗
                 codeWords waitPc futexLatchWaitWords ∗ inv N.mask (futexLatchInv γ l P) ∗
                 erasedTrace ∗ regsOwnAt tid rb' ∗ K ∗ ▷ IH)))).trans ?_
        exact (sep_mono (exclTok_exclusive (Extra := Extra) γ.claim) .rfl).trans
          (pure_elim_sep_l False.elim)
  have hst0 : ({ rb with x4 := rb.x0 } : MachineRegs).x4 = l ∧
      PreservesCalleeRegs rb { rb with x4 := rb.x0 } := ⟨hx0, PreservesCalleeRegs.refl rb⟩
  refine (pure_intro_sep_l hst0).trans (Entails.trans ?_ (hloop { rb with x4 := rb.x0 }))
  dsimp only [loopP]
  exact entails_of_eq (by ac_rfl)

/-- Explicit-frame helper for `futexLatch_wait`. -/
theorem futexLatch_wait_frame {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {γ : LatchHandle}
    {l waitPc : BitVec 64} {P Q F : MtIPropFor Extra} {rb : MachineRegs}
    (hthreads : prog.threading = .multiThread)
    (halign : waitPc.toNat % 4 = 0)
    (hsub : N.mask ⊆ E)
    (hx0 : rb.x0 = l)
    (hsplit : Q ⊢ iprop(codeWords waitPc futexLatchWaitWords ∗ isFutexLatch N γ l P ∗
                        erasedTrace ∗ regsOwnAt tid rb ∗ latchWaiter γ ∗ F))
    (hcont : ∀ rb' : MachineRegs, PreservesCalleeRegs rb rb' →
      iprop(regsOwnAt tid rb' ∗ P ∗ F) ⊢ wpStop prog stop tid E rb.x30) :
    Q ⊢ wpStop prog stop tid E waitPc := by
  refine hsplit.trans (Entails.trans ?_
    (futexLatch_wait (γ := γ) (P := P) hthreads halign hsub hx0))
  refine sep_mono .rfl (sep_mono .rfl (sep_mono .rfl
    (sep_mono .rfl (sep_mono .rfl ?_))))
  refine forall_intro fun rb' => wand_intro_left (pure_elim_sep_l fun hp =>
    wand_intro (wand_intro ?_))
  exact (entails_of_eq (by ac_rfl)).trans (hcont rb' hp)

end FutexLatchProofs

end ProofLib.Arm64.Concurrent.Lib
