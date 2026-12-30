/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Concurrent.Lib.SpinLock
import Iris.BI.DerivedLaws
import Iris.BI.DerivedLawsLater

/-!
# Verified Wraparound-Safe AArch64 Ticket Lock (`ProofLib.Arm64.Concurrent.Lib.TicketLock`)

- **Layer / Role**: Untrusted AArch64 concurrency library (`Role::Proof`, 0 TCB).
- **Layout**: 8 bytes at 4-byte-aligned `l`: `l` holds `next : u32`, `l + 4` holds `owner : u32`.
- **Implementation**: LSE `LDADDAL` (wait-free ticket fetch-and-add) + `LDAR` spin loop + `STLR`
  release on native Slot-13 `ExclMonUR` (`exclMonAt`) and bare `MtWpUnified`, valid for any
  (possibly non-timeless) protected resource `R : MtIPropFor Extra`.
- **Wraparound safety**: Logical ticket counters `o, n : Nat` are unbounded (supporting arbitrarily
  many total acquisitions across 32-bit wraparound). Reusable `ticketPermit γ c` tokens (initialized
  to `ticketMaxWaiters = 2^32 - 1` at allocation, 1 consumed by `acquire`, 1 returned by `release`)
  maintain `n - o < 2^32`, ensuring `BitVec.ofNat 32 o = BitVec.ofNat 32 k ↔ o = k` for every
  active waiter `o ≤ k < n`.
- **FIFO & mutual-exclusion proofs**:
  - `ticketLocked_exclusive`, `ticketLockedAny_exclusive`, `waitTok_exclusive`
  - `ticketLock_fifo_holder_lt_waiter` (current holder `k1` strictly precedes any waiter `k2`)
  - `ticketLock_fifo_no_overtake` (no waiter `k2 ≤ k1` can remain waiting while `k1` holds the lock)
  - `ticketLock_fifo_served_le_waiter`, `ticketLock_fifo_served_le_holder`,
    `ticketLock_fifo_holder_served`
  - `ticketLock_alloc`, `ticketLock_newLock` (any `WpMode`), `ticketLock_take_ticket` (any `WpMode`),
    `ticketLock_wait_ticket` (`.div`), `ticketLock_acquire` (`.div`), `ticketLock_release`
    (any `WpMode`), `ticketLock_isLock : IsLock TicketHandle`, and bare `MtWpUnified` corollaries.
-/

set_option autoImplicit false

public section

local stepindex Nat

namespace ProofLib.Arm64.Concurrent.Lib

open _root_.Arm64 _root_.Arm64.Process AsmCore AsmCore.Process
open AtomSep.MtIris
open AtomSep (MachineRegs)
open Iris Iris.BI

/-! ## 0. Private BI & Löb Helpers -/

private theorem mtIProp_eq_of_equiv {Extra : Nat → Iris.GFunctor} {P Q : MtIPropFor Extra}
    (h : P ⊣⊢ Q) : P = Q := by
  cases P with | mk hP mP =>
  cases Q with | mk hQ mQ =>
  congr 1
  funext n x
  exact propext ⟨h.mp n x, h.mpr n x⟩

local instance {Extra : Nat → Iris.GFunctor} :
    Std.Associative (BIBase.sep (PROP := MtIPropFor Extra)) where
  assoc _ _ _ := mtIProp_eq_of_equiv sep_assoc

local instance {Extra : Nat → Iris.GFunctor} :
    Std.Commutative (BIBase.sep (PROP := MtIPropFor Extra)) where
  comm _ _ := mtIProp_eq_of_equiv sep_comm

private theorem entails_of_eq {Extra : Nat → Iris.GFunctor} {P Q : MtIPropFor Extra}
    (h : P = Q) : P ⊢ Q :=
  h ▸ .rfl

private theorem sep_mono_l {Extra : Nat → Iris.GFunctor} {P P' Q : MtIPropFor Extra}
    (h : P ⊢ P') : iprop(P ∗ Q) ⊢ iprop(P' ∗ Q) :=
  sep_mono h .rfl

private theorem sep_mono_r {Extra : Nat → Iris.GFunctor} {P Q Q' : MtIPropFor Extra}
    (h : Q ⊢ Q') : iprop(P ∗ Q) ⊢ iprop(P ∗ Q') :=
  sep_mono .rfl h

private theorem pure_elim_l {Extra : Nat → Iris.GFunctor} {φ : Prop} {P Q : MtIPropFor Extra}
    (h : φ → P ⊢ Q) : iprop(⌜φ⌝ ∗ P) ⊢ Q :=
  pure_elim φ sep_elim_left fun hφ => sep_elim_right.trans (h hφ)

private theorem wand_intro_r {Extra : Nat → Iris.GFunctor} {P Q R : MtIPropFor Extra}
    (h : iprop(P ∗ Q) ⊢ R) : P ⊢ iprop(Q -∗ R) :=
  wand_intro h

private theorem wand_pure_intro_r {Extra : Nat → Iris.GFunctor} {φ : Prop}
    {P Q : MtIPropFor Extra} (h : φ → P ⊢ Q) : P ⊢ iprop(⌜φ⌝ -∗ Q) :=
  wand_intro (sep_comm.mp.trans (pure_elim_l h))

private theorem sep_step {Extra : Nat → Iris.GFunctor} {P A B R Q : MtIPropFor Extra}
    (h : A ⊢ B) (hsplit : P ⊢ iprop(A ∗ R)) (hcont : iprop(B ∗ R) ⊢ Q) :
    P ⊢ Q :=
  hsplit.trans ((sep_mono_l h).trans hcont)

private theorem sep_step_persist {Extra : Nat → Iris.GFunctor} {P A B R Q : MtIPropFor Extra}
    [Persistent A] (h : A ⊢ B) (hsplit : P ⊢ iprop(A ∗ R))
    (hcont : iprop(B ∗ A ∗ R) ⊢ Q) :
    P ⊢ Q :=
  hsplit.trans ((sep_mono_l (persistent_sep_dup_mp.trans (sep_mono_l h))).trans
    (sep_assoc.mp.trans hcont))

private theorem dup_persist {Extra : Nat → Iris.GFunctor} {P A R Q : MtIPropFor Extra}
    [Persistent A] (hsplit : P ⊢ iprop(A ∗ R))
    (hcont : iprop(A ∗ A ∗ R) ⊢ Q) :
    P ⊢ Q :=
  hsplit.trans ((sep_mono_l persistent_sep_dup_mp).trans (sep_assoc.mp.trans hcont))

private theorem prep_step {Extra : Nat → Iris.GFunctor}
    {pc addr : BitVec 64} {ws : List (BitVec 32)} {w : BitVec 32}
    {P R Q : MtIPropFor Extra}
    (i : Nat) (hget : ws[i]? = some w) (haddr : addr = pc + BitVec.ofNat 64 (4 * i))
    (hsplit : P ⊢ iprop(codeWords (Extra := Extra) pc ws ∗ erasedTrace ∗ R))
    (hcont : iprop(codeWord (Extra := Extra) addr w ∗ erasedTrace ∗
      codeWords pc ws ∗ erasedTrace ∗ R) ⊢ Q) :
    P ⊢ Q := by
  refine hsplit.trans ?_
  refine (sep_mono (persistent_sep_dup_mp.trans (sep_mono_l (codeWords_lookup i hget haddr)))
    (sep_mono_l persistent_sep_dup_mp)).trans ?_
  exact (entails_of_eq (by ac_rfl)).trans hcont

private theorem pure_have {Extra : Nat → Iris.GFunctor} {P A R Q : MtIPropFor Extra} {φ : Prop}
    (h : A ⊢ (⌜φ⌝ : MtIPropFor Extra))
    (hsplit : P ⊢ iprop(A ∗ R))
    (hcont : φ → iprop(A ∗ R) ⊢ Q) :
    P ⊢ Q := by
  refine hsplit.trans ?_
  refine (sep_mono_l ((and_intro h .rfl).trans persistent_and_sep_mp)).trans ?_
  exact sep_assoc.mp.trans (pure_elim_l hcont)

private theorem pure_elim_step {Extra : Nat → Iris.GFunctor}
    {P R Q : MtIPropFor Extra} {φ : Prop}
    (hsplit : P ⊢ iprop(⌜φ⌝ ∗ R)) (hcont : φ → R ⊢ Q) :
    P ⊢ Q :=
  hsplit.trans (pure_elim_l hcont)

private theorem exists_step {Extra : Nat → Iris.GFunctor} {α : Type}
    {P R Q : MtIPropFor Extra} {F : α → MtIPropFor Extra}
    (hsplit : P ⊢ iprop((∃ a, F a) ∗ R))
    (hcont : ∀ a, iprop(F a ∗ R) ⊢ Q) :
    P ⊢ Q :=
  hsplit.trans (sep_exists_right.mp.trans (exists_elim hcont))

private theorem forall_step {Extra : Nat → Iris.GFunctor} {α : Type}
    {P R Q : MtIPropFor Extra} {F : α → MtIPropFor Extra} (x : α)
    (hsplit : P ⊢ iprop((∀ a, F a) ∗ R)) (hcont : iprop(F x ∗ R) ⊢ Q) :
    P ⊢ Q :=
  sep_step (forall_elim x) hsplit hcont

private theorem or_elim_step {Extra : Nat → Iris.GFunctor}
    {P A B R Q : MtIPropFor Extra}
    (hsplit : P ⊢ iprop((A ∨ B) ∗ R))
    (hL : iprop(A ∗ R) ⊢ Q) (hR : iprop(B ∗ R) ⊢ Q) :
    P ⊢ Q :=
  hsplit.trans (sep_or_right.mp.trans (or_elim hL hR))

private theorem wand_step {Extra : Nat → Iris.GFunctor} {P A B R Q : MtIPropFor Extra}
    (hsplit : P ⊢ iprop((A -∗ B) ∗ A ∗ R)) (hcont : iprop(B ∗ R) ⊢ Q) :
    P ⊢ Q :=
  hsplit.trans (sep_assoc.mpr.trans ((sep_mono_l wand_elim_left).trans hcont))

private theorem wand_pure_step {Extra : Nat → Iris.GFunctor} {P B R Q : MtIPropFor Extra}
    {φ : Prop} (hφ : φ) (hsplit : P ⊢ iprop((⌜φ⌝ -∗ B) ∗ R))
    (hcont : iprop(B ∗ R) ⊢ Q) :
    P ⊢ Q := by
  refine hsplit.trans ?_
  refine (sep_mono_l ?_).trans hcont
  exact emp_sep.mpr.trans ((sep_mono_l (pure_intro hφ)).trans wand_elim_right)

private theorem fupd_inv_open {Extra : Nat → Iris.GFunctor} {N E : CoPset}
    {P I R Q : MtIPropFor Extra} (hsub : N ⊆ E)
    (hsplit : P ⊢ iprop(inv N I ∗ R))
    (hbody : iprop(▷ I ∗ R) ⊢ |={E \ N, E \ N}=> iprop(▷ I ∗ Q)) :
    P ⊢ |={E, E}=> Q := by
  refine hsplit.trans ?_
  refine (sep_mono_l (inv_acc N E hsub I)).trans ?_
  refine fupd_sep_frame_r.trans (AtomSep.MtIris.fupd_elim ?_)
  refine (entails_of_eq (by ac_rfl) :
    iprop((▷ I ∗ (▷ I -∗ |={E \ N, E}=> emp)) ∗ R) ⊢
      iprop((▷ I ∗ R) ∗ (▷ I -∗ |={E \ N, E}=> emp))).trans ?_
  refine (sep_mono_l hbody).trans ?_
  refine fupd_sep_frame_r.trans (AtomSep.MtIris.fupd_elim ?_)
  refine (entails_of_eq (by ac_rfl) :
    iprop((▷ I ∗ Q) ∗ (▷ I -∗ |={E \ N, E}=> emp)) ⊢
      iprop(((▷ I -∗ |={E \ N, E}=> emp) ∗ ▷ I) ∗ Q)).trans ?_
  refine (sep_mono_l wand_elim_left).trans ?_
  refine fupd_sep_frame_r.trans (AtomSep.MtIris.fupd_mono ?_)
  exact emp_sep.mp

private theorem wpStop_loeb_at {Extra : Nat → Iris.GFunctor} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {α : Type}
    {P : α → MtIPropFor Extra}
    (h : ∀ x, iprop(▷ (∀ y, P y -∗ wpStop prog stop tid E pc) ∗ P x) ⊢
      wpStop prog stop tid E pc) :
    ∀ x, P x ⊢ wpStop prog stop tid E pc := by
  let Q : BitVec 64 → MtIPropFor Extra := fun pc' => iprop(∃ x : α, ⌜pc' = pc⌝ ∗ P x)
  have hQ : ∀ pc', Q pc' ⊢ wpStop prog stop tid E pc' := by
    refine wpStop_loeb (P := Q) ?_
    refine forall_intro fun pc' => wand_intro_r ?_
    dsimp only [Q]
    refine sep_exists_left.mp.trans (exists_elim fun x => ?_)
    refine (entails_of_eq (by ac_rfl) :
      iprop(▷ (∀ pc', (∃ x, ⌜pc' = pc⌝ ∗ P x) -∗ wpStop prog stop tid E pc') ∗ (⌜pc' = pc⌝ ∗ P x)) ⊢
        iprop(⌜pc' = pc⌝ ∗ ▷ (∀ pc', (∃ x, ⌜pc' = pc⌝ ∗ P x) -∗ wpStop prog stop tid E pc') ∗ P x)).trans ?_
    refine pure_elim_l fun hpc => ?_
    cases hpc
    refine (sep_mono_l (later_mono ?_)).trans (h x)
    refine forall_intro fun y => wand_intro_r ?_
    refine (sep_mono_l (forall_elim pc)).trans ?_
    refine (sep_mono_r ?_).trans wand_elim_left
    exact (emp_sep.mpr.trans (sep_mono_l (pure_intro rfl))).trans
      (exists_intro (Ψ := fun y => iprop(⌜pc = pc⌝ ∗ P y)) y)
  intro x
  exact ((emp_sep.mpr.trans (sep_mono_l (pure_intro rfl))).trans
    (exists_intro (Ψ := fun x => iprop(⌜pc = pc⌝ ∗ P x)) x)).trans (hQ pc)

/-! ## 1. Machine Code & Decode / Evaluation Lemmas -/

/-- Maximum number of concurrently active (waiting or holding) ticket-lock threads (`2^32 - 1`). -/
@[expose] def ticketMaxWaiters : Nat := 2 ^ 32 - 1

/-- Ticket lock initializer (4 instructions, 16 bytes):
    `stlr wzr, [x0]; add x1, x0, #4; stlr wzr, [x1]; ret`. -/
@[expose] def ticketLockNewWords : List (BitVec 32) :=
  [ 0x889ffc1f#32   -- +0:  stlr wzr, [x0]
  , 0x91001001#32   -- +4:  add  x1, x0, #4
  , 0x889ffc3f#32   -- +8:  stlr wzr, [x1]
  , 0xd65f03c0#32 ] -- +12: ret

/-- Ticket lock `acquire` (7 instructions, 28 bytes):
    `movz w2, #1; ldaddal w2, w1, [x0]; add x3, x0, #4; spin: ldar w2, [x3]; sub w2, w2, w1;
     cbnz w2, spin; ret`. -/
@[expose] def ticketLockAcquireWords : List (BitVec 32) :=
  [ 0x52800022#32   -- +0:  movz    w2, #1
  , 0xb8e20001#32   -- +4:  ldaddal w2, w1, [x0]
  , 0x91001003#32   -- +8:  add     x3, x0, #4
  , 0x88dffc62#32   -- +12: ldar    w2, [x3]
  , 0x4b010042#32   -- +16: sub     w2, w2, w1
  , 0x35ffffc2#32   -- +20: cbnz    w2, #-8  (-> +12)
  , 0xd65f03c0#32 ] -- +24: ret

/-- Ticket lock `release` (5 instructions, 20 bytes):
    `add x3, x0, #4; ldar w2, [x3]; add w2, w2, #1; stlr w2, [x3]; ret`. -/
@[expose] def ticketLockReleaseWords : List (BitVec 32) :=
  [ 0x91001003#32   -- +0:  add  x3, x0, #4
  , 0x88dffc62#32   -- +4:  ldar w2, [x3]
  , 0x11000442#32   -- +8:  add  w2, w2, #1
  , 0x889ffc62#32   -- +12: stlr w2, [x3]
  , 0xd65f03c0#32 ] -- +16: ret

private theorem trunc_zext_32 (v : BitVec 32) : (v.zeroExtend 64).truncate 32 = v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
  have hv := v.isLt
  omega

private theorem ofNat32_add_one (n : Nat) :
    BitVec.ofNat 32 n + 1#32 = BitVec.ofNat 32 (n + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem ofNat32_sub_ne_zero {o k : Nat} (hle : o ≤ k) (hne : o ≠ k)
    (hlt : k - o < 2 ^ 32) :
    BitVec.ofNat 32 o - BitVec.ofNat 32 k ≠ 0#32 := by
  intro h
  have heq : BitVec.ofNat 32 o = BitVec.ofNat 32 k := by bv_omega
  have ht := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_ofNat] at ht
  omega

private theorem writeReg_w32_x1 (rb : MachineRegs) (v : BitVec 32) :
    rb.writeReg .W32 (.gpr 1#5) (v.zeroExtend 64) = { rb with x1 := v.zeroExtend 64 } := by
  change { rb with x1 := ((v.zeroExtend 64).truncate 32).zeroExtend 64 } = _
  rw [trunc_zext_32]

private theorem writeReg_w32_x2 (rb : MachineRegs) (v : BitVec 32) :
    rb.writeReg .W32 (.gpr 2#5) (v.zeroExtend 64) = { rb with x2 := v.zeroExtend 64 } := by
  change { rb with x2 := ((v.zeroExtend 64).truncate 32).zeroExtend 64 } = _
  rw [trunc_zext_32]

private theorem eval_add_x1_x0_4 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x91001001#32 rb =
      some (pc + 4#64, { rb with x1 := rb.x0 + 4#64 }) := rfl

private theorem eval_add_x3_x0_4 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x91001003#32 rb =
      some (pc + 4#64, { rb with x3 := rb.x0 + 4#64 }) := rfl

private theorem eval_add_w2_w2_1 (pc : BitVec 64) (rb : MachineRegs) (v : BitVec 32)
    (hx2 : rb.x2 = v.zeroExtend 64) :
    evalPureWord? pc 0x11000442#32 rb =
      some (pc + 4#64, { rb with x2 := (v + 1#32).zeroExtend 64 }) := by
  change some (pc + 4#64, rb.writeReg .W32 (.gpr 2#5)
    ((((rb.x2.truncate 32).zeroExtend 64).truncate 32 +
      ((1#12 : BitVec 12).zeroExtend 64).truncate 32).zeroExtend 64)) = _
  rw [hx2, trunc_zext_32, trunc_zext_32, writeReg_w32_x2]
  rfl

private theorem eval_sub_w2_w2_w1 (pc : BitVec 64) (rb : MachineRegs) (a b : BitVec 32)
    (hx2 : rb.x2 = a.zeroExtend 64) (hx1 : rb.x1 = b.zeroExtend 64) :
    evalPureWord? pc 0x4b010042#32 rb =
      some (pc + 4#64, { rb with x2 := (a - b).zeroExtend 64 }) := by
  have hsh : Arm64.shiftVal .W32 (b.zeroExtend 64) .LSL 0 = b.zeroExtend 64 := by
    change ((b.zeroExtend 64).truncate 32 <<< (0 : Nat)).zeroExtend 64 = b.zeroExtend 64
    rw [trunc_zext_32, BitVec.shiftLeft_zero]
  have hval : (((rb.x2.truncate 32).zeroExtend 64).truncate 32 -
      (Arm64.shiftVal .W32 ((rb.x1.truncate 32).zeroExtend 64) .LSL 0).truncate 32) = a - b := by
    rw [hx2, hx1, trunc_zext_32, trunc_zext_32, trunc_zext_32, hsh, trunc_zext_32]
  change some (pc + 4#64, rb.writeReg .W32 (.gpr 2#5)
    ((((rb.x2.truncate 32).zeroExtend 64).truncate 32 -
      (Arm64.shiftVal .W32 ((rb.x1.truncate 32).zeroExtend 64) .LSL 0).truncate 32).zeroExtend 64)) = _
  rw [hval, writeReg_w32_x2]

private theorem eval_cbnz_w2_m8_taken (pc : BitVec 64) (rb : MachineRegs) (v : BitVec 32)
    (hx2 : rb.x2 = v.zeroExtend 64) (hne : v ≠ 0#32) :
    evalPureWord? pc 0x35ffffc2#32 rb = some (pc + (-8#64), rb) := by
  have hz : (v.zeroExtend 64 == 0#64) = false := by
    rw [beq_eq_false_iff_ne]
    intro h
    exact hne ((zeroExtend_32_64_eq_iff v 0#32).mp h)
  change some (if (((rb.x2.truncate 32).zeroExtend 64 == 0#64) != true)
    then pc + (-8#64) else pc + 4#64, rb) = _
  rw [hx2, trunc_zext_32, hz]
  rfl

/-! ## 2. Ghost Handle, Predicates, & Invariant -/

/-- Ghost-name bundle identifying an allocated ticket lock. -/
structure TicketHandle where
  owner   : GName
  wait    : GName
  permits : GName
  deriving DecidableEq, Repr

/-- Reusable concurrency permit bounding active (waiting + holding) threads to `< 2^32`. -/
def ticketPermit {Extra : Nat → Iris.GFunctor} [InConstG Extra AuthNatUR]
    (γ : TicketHandle) (c : Nat) : MtIPropFor Extra :=
  natFrag γ.permits c

/-- Exclusive waiting token for logical ticket `k`. -/
def waitTok {Extra : Nat → Iris.GFunctor} [InConstG Extra (AuthSetUR Nat)]
    (γ : TicketHandle) (k : Nat) : MtIPropFor Extra :=
  setElem γ.wait k

/-- Exclusive lock-holder token witnessing that the holder owns logical ticket `k`. -/
def ticketLocked {Extra : Nat → Iris.GFunctor} [InConstG Extra MonoNatUR]
    (γ : TicketHandle) (k : Nat) : MtIPropFor Extra :=
  monoNatAuth γ.owner (.own Qp.threeQuarters) k

/-- Existentially quantified lock-holder token (used by `ticketLock_isLock`). -/
def ticketLockedAny {Extra : Nat → Iris.GFunctor} [InConstG Extra MonoNatUR]
    (γ : TicketHandle) : MtIPropFor Extra :=
  iprop(∃ k : Nat, ticketLocked γ k)

/-- Persistent lower-bound witness that the serving counter `owner` has reached at least `k`. -/
def servedAtLeast {Extra : Nat → Iris.GFunctor} [InConstG Extra MonoNatUR]
    (γ : TicketHandle) (k : Nat) : MtIPropFor Extra :=
  monoNatLb γ.owner k

private def ticketLockCore {Extra : Nat → Iris.GFunctor}
    [InConstG Extra (AuthSetUR Nat)] [InConstG Extra MonoNatUR] [InConstG Extra AuthNatUR]
    (γ : TicketHandle) (l : BitVec 64) (o n : Nat) : MtIPropFor Extra :=
  iprop(⌜o ≤ n ∧ n - o < 2 ^ 32⌝ ∗
        ptsTo32 l (.own 1) (BitVec.ofNat 32 n) ∗
        ptsTo32 (l + 4#64) (.own 1) (BitVec.ofNat 32 o) ∗
        setAuth γ.wait (fun k => o ≤ k ∧ k < n) ∗
        monoNatAuth γ.owner (.own Qp.quarter) o ∗
        natAuth γ.permits ticketMaxWaiters ∗
        natFrag γ.permits (n - o))

private def ticketLockDisj {Extra : Nat → Iris.GFunctor}
    [InConstG Extra (AuthSetUR Nat)] [InConstG Extra MonoNatUR]
    (γ : TicketHandle) (o : Nat) (R : MtIPropFor Extra) : MtIPropFor Extra :=
  iprop((R ∗ monoNatAuth γ.owner (.own Qp.threeQuarters) o) ∨ setElem γ.wait o)

/-- Wraparound-safe 32-bit ticket-lock Iris invariant. -/
def ticketLockInv {Extra : Nat → Iris.GFunctor}
    [InConstG Extra (AuthSetUR Nat)] [InConstG Extra MonoNatUR] [InConstG Extra AuthNatUR]
    (γ : TicketHandle) (l : BitVec 64) (R : MtIPropFor Extra) : MtIPropFor Extra :=
  iprop(∃ (o n : Nat), ticketLockCore γ l o n ∗ ticketLockDisj γ o R)

/-- Persistent ticket-lock predicate (bundling `mtCpuLse` for `LDADDAL`). -/
def isTicketLock {Extra : Nat → Iris.GFunctor}
    [InConstG Extra (AuthSetUR Nat)] [InConstG Extra MonoNatUR] [InConstG Extra AuthNatUR]
    (N : AtomSep.MtIris.Namespace) (γ : TicketHandle) (l : BitVec 64) (R : MtIPropFor Extra) : MtIPropFor Extra :=
  iprop(⌜l.toNat % 4 = 0⌝ ∗ mtCpuLse ∗ inv N.mask (ticketLockInv γ l R))

/-! ## 3. Instances, Permit Algebra, Exclusivity, & FIFO Theorems -/

section TokenLemmas

variable {Extra : Nat → Iris.GFunctor}

instance instTimelessTicketPermit [InConstG Extra AuthNatUR] (γ : TicketHandle) (c : Nat) :
    Timeless (ticketPermit (Extra := Extra) γ c) := by
  unfold ticketPermit; infer_instance

theorem ticketPermit_zero [InConstG Extra AuthNatUR] (γ : TicketHandle) :
    ticketPermit (Extra := Extra) γ 0 = iprop(emp) :=
  natFrag_zero γ.permits

theorem ticketPermit_split [InConstG Extra AuthNatUR] (γ : TicketHandle) (a b : Nat) :
    ticketPermit (Extra := Extra) γ (a + b) ⊢ iprop(ticketPermit γ a ∗ ticketPermit γ b) :=
  natFrag_split γ.permits a b

theorem ticketPermit_combine [InConstG Extra AuthNatUR] (γ : TicketHandle) (a b : Nat) :
    iprop(ticketPermit (Extra := Extra) γ a ∗ ticketPermit γ b) ⊢ ticketPermit γ (a + b) :=
  natFrag_combine γ.permits a b

instance instTimelessWaitTok [InConstG Extra (AuthSetUR Nat)] (γ : TicketHandle) (k : Nat) :
    Timeless (waitTok (Extra := Extra) γ k) := by
  unfold waitTok; infer_instance

theorem waitTok_exclusive [InConstG Extra (AuthSetUR Nat)] (γ : TicketHandle) (k : Nat) :
    iprop(waitTok (Extra := Extra) γ k ∗ waitTok γ k) ⊢ ⌜False⌝ :=
  setElem_exclusive γ.wait k

instance instTimelessTicketLocked [InConstG Extra MonoNatUR] (γ : TicketHandle) (k : Nat) :
    Timeless (ticketLocked (Extra := Extra) γ k) := by
  unfold ticketLocked; infer_instance

instance instTimelessTicketLockedAny [InConstG Extra MonoNatUR] (γ : TicketHandle) :
    Timeless (ticketLockedAny (Extra := Extra) γ) := by
  unfold ticketLockedAny; infer_instance

instance instTimelessServedAtLeast [InConstG Extra MonoNatUR] (γ : TicketHandle) (k : Nat) :
    Timeless (servedAtLeast (Extra := Extra) γ k) := by
  unfold servedAtLeast; infer_instance

instance instPersistentServedAtLeast [InConstG Extra MonoNatUR] (γ : TicketHandle) (k : Nat) :
    Persistent (servedAtLeast (Extra := Extra) γ k) := by
  unfold servedAtLeast; infer_instance

/-- Unconditional mutual exclusion: no two threads can simultaneously hold any tickets. -/
theorem ticketLocked_exclusive [InConstG Extra MonoNatUR] (γ : TicketHandle) (k1 k2 : Nat) :
    iprop(ticketLocked (Extra := Extra) γ k1 ∗ ticketLocked γ k2) ⊢ ⌜False⌝ :=
  (monoNat_auth_valid_2 γ.owner (.own Qp.threeQuarters) (.own Qp.threeQuarters) k1 k2).trans
    (pure_mono fun h => dfrac_threeQuarters_op_invalid h.1)

theorem ticketLockedAny_exclusive [InConstG Extra MonoNatUR] (γ : TicketHandle) :
    iprop(ticketLockedAny (Extra := Extra) γ ∗ ticketLockedAny γ) ⊢ ⌜False⌝ := by
  unfold ticketLockedAny
  refine sep_exists_right.mp.trans (exists_elim fun k1 => ?_)
  refine sep_exists_left.mp.trans (exists_elim fun k2 => ?_)
  exact ticketLocked_exclusive (Extra := Extra) γ k1 k2

theorem ticketLock_fifo_holder_served [InConstG Extra MonoNatUR] (γ : TicketHandle) (k : Nat) :
    ticketLocked (Extra := Extra) γ k ⊢ iprop(ticketLocked γ k ∗ servedAtLeast γ k) :=
  monoNat_lb_get γ.owner (.own Qp.threeQuarters) k

theorem ticketLock_fifo_served_le_holder [InConstG Extra MonoNatUR] (γ : TicketHandle)
    (k1 k2 : Nat) :
    iprop(servedAtLeast (Extra := Extra) γ k1 ∗ ticketLocked γ k2) ⊢ ⌜k1 ≤ k2⌝ :=
  sep_comm.mp.trans (monoNat_lb_valid γ.owner (.own Qp.threeQuarters) k2 k1)

theorem servedAtLeast_le [InConstG Extra MonoNatUR] (γ : TicketHandle) {k1 k2 : Nat}
    (h : k1 ≤ k2) :
    servedAtLeast (Extra := Extra) γ k2 ⊢ servedAtLeast γ k1 :=
  monoNat_lb_le γ.owner h

end TokenLemmas

section TicketLockProofs

variable {Extra : Nat → Iris.GFunctor}
variable [InConstG Extra (AuthSetUR Nat)] [InConstG Extra MonoNatUR] [InConstG Extra AuthNatUR]

private instance instTimelessTicketLockCore (γ : TicketHandle) (l : BitVec 64) (o n : Nat) :
    Timeless (ticketLockCore (Extra := Extra) γ l o n) := by
  unfold ticketLockCore; infer_instance

instance instPersistentIsTicketLock (N : AtomSep.MtIris.Namespace) (γ : TicketHandle) (l : BitVec 64)
    (R : MtIPropFor Extra) : Persistent (isTicketLock N γ l R) := by
  unfold isTicketLock; infer_instance

private theorem ticketLockInv_pack (γ : TicketHandle) (l : BitVec 64) (R : MtIPropFor Extra)
    (o n : Nat) :
    iprop(ticketLockCore (Extra := Extra) γ l o n ∗ ticketLockDisj γ o R) ⊢
      ticketLockInv γ l R := by
  unfold ticketLockInv
  exact (exists_intro (Ψ := fun n => iprop(ticketLockCore γ l o n ∗ ticketLockDisj γ o R)) n).trans
    (exists_intro (Ψ := fun o => iprop(∃ n, ticketLockCore γ l o n ∗ ticketLockDisj γ o R)) o)

private theorem ticketLockInv_pack_later (γ : TicketHandle) (l : BitVec 64) (R : MtIPropFor Extra)
    (o n : Nat) :
    iprop(ticketLockCore (Extra := Extra) γ l o n ∗ ▷ ticketLockDisj γ o R) ⊢
      iprop(▷ ticketLockInv γ l R) :=
  (sep_mono_l later_intro).trans
    (later_sep.mpr.trans (later_mono (ticketLockInv_pack γ l R o n)))

private theorem ticketLockInv_unpack_later (γ : TicketHandle) (l : BitVec 64)
    (R : MtIPropFor Extra) :
    iprop(▷ ticketLockInv (Extra := Extra) γ l R) ⊢
      iprop(∃ (o n : Nat), ▷ ticketLockCore γ l o n ∗ ▷ ticketLockDisj γ o R) := by
  unfold ticketLockInv
  refine later_exists.mpr.trans (exists_mono fun o => ?_)
  refine later_exists.mpr.trans (exists_mono fun n => ?_)
  exact later_sep.mp

private theorem ticketLockCore_pack (γ : TicketHandle) (l : BitVec 64) (o n : Nat)
    (hb : o ≤ n ∧ n - o < 2 ^ 32) :
    iprop(ptsTo32 (Extra := Extra) l (.own 1) (BitVec.ofNat 32 n) ∗
          ptsTo32 (l + 4#64) (.own 1) (BitVec.ofNat 32 o) ∗
          setAuth γ.wait (fun k => o ≤ k ∧ k < n) ∗
          monoNatAuth γ.owner (.own Qp.quarter) o ∗
          natAuth γ.permits ticketMaxWaiters ∗
          natFrag γ.permits (n - o)) ⊢
      ticketLockCore γ l o n := by
  unfold ticketLockCore
  exact emp_sep.mpr.trans (sep_mono_l (pure_intro hb))

omit [InConstG Extra AuthNatUR] in
private theorem ticketLockDisj_left (γ : TicketHandle) (o : Nat) (R : MtIPropFor Extra) :
    iprop(R ∗ monoNatAuth (Extra := Extra) γ.owner (.own Qp.threeQuarters) o) ⊢
      ticketLockDisj γ o R :=
  or_intro_l

omit [InConstG Extra AuthNatUR] in
private theorem ticketLockDisj_right (γ : TicketHandle) (o : Nat) (R : MtIPropFor Extra) :
    setElem (Extra := Extra) γ.wait o ⊢ ticketLockDisj γ o R :=
  or_intro_r

/-- **FIFO ordering (holder strictly precedes waiter)**: whenever ticket `k1` holds the lock and
    ticket `k2` is still waiting, `k1 < k2` (returning both tokens intact). -/
theorem ticketLock_fifo_holder_lt_waiter {N : AtomSep.MtIris.Namespace} {E : CoPset}
    {γ : TicketHandle} {l : BitVec 64} {R : MtIPropFor Extra} {k1 k2 : Nat}
    (hsub : N.mask ⊆ E) :
    iprop(isTicketLock N γ l R ∗ ticketLocked γ k1 ∗ waitTok γ k2) ⊢
      |={E, E}=> iprop(⌜k1 < k2⌝ ∗ ticketLocked γ k1 ∗ waitTok γ k2) := by
  unfold isTicketLock
  refine pure_elim_step (R := iprop(mtCpuLse ∗ inv N.mask (ticketLockInv γ l R) ∗
    ticketLocked γ k1 ∗ waitTok γ k2)) (entails_of_eq (by ac_rfl)) fun _ => ?_
  refine sep_elim_right.trans ?_
  refine fupd_inv_open hsub .rfl ?_
  refine sep_step (ticketLockInv_unpack_later γ l R) .rfl ?_
  refine exists_step .rfl fun o => ?_
  refine exists_step .rfl fun n => ?_
  refine fupd_timeless_elim (A := ticketLockCore (Extra := Extra) γ l o n) sep_assoc.mp ?_
  unfold ticketLockCore ticketLocked waitTok
  refine pure_elim_step (R := iprop(ptsTo32 l (.own 1) (BitVec.ofNat 32 n) ∗
    ptsTo32 (l + 4#64) (.own 1) (BitVec.ofNat 32 o) ∗
    setAuth γ.wait (fun k => o ≤ k ∧ k < n) ∗
    monoNatAuth γ.owner (.own Qp.quarter) o ∗
    natAuth γ.permits ticketMaxWaiters ∗
    natFrag γ.permits (n - o) ∗
    ▷ ticketLockDisj γ o R ∗
    monoNatAuth γ.owner (.own Qp.threeQuarters) k1 ∗
    setElem γ.wait k2)) (entails_of_eq (by ac_rfl)) fun hb => ?_
  refine pure_have
    (monoNat_auth_agree (Extra := Extra) γ.owner (.own Qp.quarter) (.own Qp.threeQuarters) o k1)
    (R := iprop(ptsTo32 l (.own 1) (BitVec.ofNat 32 n) ∗
      ptsTo32 (l + 4#64) (.own 1) (BitVec.ofNat 32 o) ∗
      setAuth γ.wait (fun k => o ≤ k ∧ k < n) ∗
      natAuth γ.permits ticketMaxWaiters ∗
      natFrag γ.permits (n - o) ∗
      ▷ ticketLockDisj γ o R ∗
      setElem γ.wait k2)) (entails_of_eq (by ac_rfl)) fun hok => ?_
  refine pure_have
    (setAuth_elem_mem (Extra := Extra) γ.wait (fun k => o ≤ k ∧ k < n) k2)
    (R := iprop(ptsTo32 l (.own 1) (BitVec.ofNat 32 n) ∗
      ptsTo32 (l + 4#64) (.own 1) (BitVec.ofNat 32 o) ∗
      monoNatAuth γ.owner (.own Qp.quarter) o ∗
      natAuth γ.permits ticketMaxWaiters ∗
      natFrag γ.permits (n - o) ∗
      ▷ ticketLockDisj γ o R ∗
      monoNatAuth γ.owner (.own Qp.threeQuarters) k1)) (entails_of_eq (by ac_rfl)) fun hk2 => ?_
  subst hok
  unfold ticketLockDisj
  refine sep_step later_or.mp
    (R := iprop(ptsTo32 l (.own 1) (BitVec.ofNat 32 n) ∗
      ptsTo32 (l + 4#64) (.own 1) (BitVec.ofNat 32 o) ∗
      setAuth γ.wait (fun k => o ≤ k ∧ k < n) ∗
      monoNatAuth γ.owner (.own Qp.quarter) o ∗
      natAuth γ.permits ticketMaxWaiters ∗
      natFrag γ.permits (n - o) ∗
      monoNatAuth γ.owner (.own Qp.threeQuarters) o ∗
      setElem γ.wait k2)) (entails_of_eq (by ac_rfl)) ?_
  refine or_elim_step .rfl ?_ ?_
  · refine sep_step later_sep.mp .rfl ?_
    refine fupd_timeless_elim
      (A := monoNatAuth (Extra := Extra) γ.owner (.own Qp.threeQuarters) o)
      (R := iprop(▷ R ∗ ptsTo32 l (.own 1) (BitVec.ofNat 32 n) ∗
        ptsTo32 (l + 4#64) (.own 1) (BitVec.ofNat 32 o) ∗
        setAuth γ.wait (fun k => o ≤ k ∧ k < n) ∗
        monoNatAuth γ.owner (.own Qp.quarter) o ∗
        natAuth γ.permits ticketMaxWaiters ∗
        natFrag γ.permits (n - o) ∗
        monoNatAuth γ.owner (.own Qp.threeQuarters) o ∗
        setElem γ.wait k2)) (entails_of_eq (by ac_rfl)) ?_
    refine pure_have
      (monoNat_auth_valid_2 (Extra := Extra) γ.owner
        (.own Qp.threeQuarters) (.own Qp.threeQuarters) o o)
      (R := iprop(▷ R ∗ ptsTo32 l (.own 1) (BitVec.ofNat 32 n) ∗
        ptsTo32 (l + 4#64) (.own 1) (BitVec.ofNat 32 o) ∗
        setAuth γ.wait (fun k => o ≤ k ∧ k < n) ∗
        monoNatAuth γ.owner (.own Qp.quarter) o ∗
        natAuth γ.permits ticketMaxWaiters ∗
        natFrag γ.permits (n - o) ∗
        setElem γ.wait k2)) (entails_of_eq (by ac_rfl)) fun hv => ?_
    exact False.elim (dfrac_threeQuarters_op_invalid hv.1)
  · refine fupd_timeless_elim (A := setElem (Extra := Extra) γ.wait o) .rfl ?_
    by_cases heq : o = k2
    · subst heq
      refine pure_have (setElem_exclusive (Extra := Extra) γ.wait o)
        (R := iprop(ptsTo32 l (.own 1) (BitVec.ofNat 32 n) ∗
          ptsTo32 (l + 4#64) (.own 1) (BitVec.ofNat 32 o) ∗
          setAuth γ.wait (fun k => o ≤ k ∧ k < n) ∗
          monoNatAuth γ.owner (.own Qp.quarter) o ∗
          natAuth γ.permits ticketMaxWaiters ∗
          natFrag γ.permits (n - o) ∗
          monoNatAuth γ.owner (.own Qp.threeQuarters) o)) (entails_of_eq (by ac_rfl)) fun hf => ?_
      exact False.elim hf
    · have hlt : o < k2 := by omega
      refine sep_step (ticketLockCore_pack (Extra := Extra) γ l o n hb)
        (R := iprop(setElem γ.wait o ∗
          monoNatAuth γ.owner (.own Qp.threeQuarters) o ∗ setElem γ.wait k2))
        (entails_of_eq (by ac_rfl)) ?_
      refine sep_step ((ticketLockDisj_right (Extra := Extra) γ o R).trans later_intro)
        (R := iprop(ticketLockCore γ l o n ∗
          monoNatAuth γ.owner (.own Qp.threeQuarters) o ∗ setElem γ.wait k2))
        (entails_of_eq (by ac_rfl)) ?_
      refine sep_step (ticketLockInv_pack_later (Extra := Extra) γ l R o n)
        (R := iprop(monoNatAuth γ.owner (.own Qp.threeQuarters) o ∗ setElem γ.wait k2))
        (entails_of_eq (by ac_rfl)) ?_
      refine Entails.trans ?_ AtomSep.MtIris.fupd_intro
      exact sep_mono_r (emp_sep.mpr.trans (sep_mono_l (pure_intro hlt)))

/-- **FIFO no-overtaking**: a thread holding ticket `k1` cannot enter the critical section while
    any earlier (or equal) ticket `k2 ≤ k1` is still waiting. -/
theorem ticketLock_fifo_no_overtake {N : AtomSep.MtIris.Namespace} {E : CoPset}
    {γ : TicketHandle} {l : BitVec 64} {R : MtIPropFor Extra} {k1 k2 : Nat}
    (hsub : N.mask ⊆ E) (hle : k2 ≤ k1) :
    iprop(isTicketLock N γ l R ∗ ticketLocked γ k1 ∗ waitTok γ k2) ⊢
      |={E, E}=> (⌜False⌝ : MtIPropFor Extra) := by
  refine (ticketLock_fifo_holder_lt_waiter (Extra := Extra) (k1 := k1) (k2 := k2) hsub).trans ?_
  refine AtomSep.MtIris.fupd_mono ?_
  exact pure_elim_l fun hlt => False.elim (by omega)

/-- **FIFO monotonicity (served counter never passes a waiter)**: if `owner` has reached at least
    `k1` and ticket `k2` is still waiting, then `k1 ≤ k2`. -/
theorem ticketLock_fifo_served_le_waiter {N : AtomSep.MtIris.Namespace} {E : CoPset}
    {γ : TicketHandle} {l : BitVec 64} {R : MtIPropFor Extra} {k1 k2 : Nat}
    (hsub : N.mask ⊆ E) :
    iprop(isTicketLock N γ l R ∗ servedAtLeast γ k1 ∗ waitTok γ k2) ⊢
      |={E, E}=> iprop(⌜k1 ≤ k2⌝ ∗ waitTok γ k2) := by
  unfold isTicketLock
  refine pure_elim_step (R := iprop(mtCpuLse ∗ inv N.mask (ticketLockInv γ l R) ∗
    servedAtLeast γ k1 ∗ waitTok γ k2)) (entails_of_eq (by ac_rfl)) fun _ => ?_
  refine sep_elim_right.trans ?_
  refine fupd_inv_open hsub .rfl ?_
  refine sep_step (ticketLockInv_unpack_later γ l R) .rfl ?_
  refine exists_step .rfl fun o => ?_
  refine exists_step .rfl fun n => ?_
  refine fupd_timeless_elim (A := ticketLockCore (Extra := Extra) γ l o n) sep_assoc.mp ?_
  unfold ticketLockCore servedAtLeast waitTok
  refine pure_elim_step (R := iprop(ptsTo32 l (.own 1) (BitVec.ofNat 32 n) ∗
    ptsTo32 (l + 4#64) (.own 1) (BitVec.ofNat 32 o) ∗
    setAuth γ.wait (fun k => o ≤ k ∧ k < n) ∗
    monoNatAuth γ.owner (.own Qp.quarter) o ∗
    natAuth γ.permits ticketMaxWaiters ∗
    natFrag γ.permits (n - o) ∗
    ▷ ticketLockDisj γ o R ∗
    monoNatLb γ.owner k1 ∗
    setElem γ.wait k2)) (entails_of_eq (by ac_rfl)) fun hb => ?_
  refine pure_have
    (monoNat_lb_valid (Extra := Extra) γ.owner (.own Qp.quarter) o k1)
    (R := iprop(ptsTo32 l (.own 1) (BitVec.ofNat 32 n) ∗
      ptsTo32 (l + 4#64) (.own 1) (BitVec.ofNat 32 o) ∗
      setAuth γ.wait (fun k => o ≤ k ∧ k < n) ∗
      natAuth γ.permits ticketMaxWaiters ∗
      natFrag γ.permits (n - o) ∗
      ▷ ticketLockDisj γ o R ∗
      setElem γ.wait k2)) (entails_of_eq (by ac_rfl)) fun hk1 => ?_
  refine pure_have
    (setAuth_elem_mem (Extra := Extra) γ.wait (fun k => o ≤ k ∧ k < n) k2)
    (R := iprop(ptsTo32 l (.own 1) (BitVec.ofNat 32 n) ∗
      ptsTo32 (l + 4#64) (.own 1) (BitVec.ofNat 32 o) ∗
      monoNatAuth γ.owner (.own Qp.quarter) o ∗
      natAuth γ.permits ticketMaxWaiters ∗
      natFrag γ.permits (n - o) ∗
      ▷ ticketLockDisj γ o R ∗
      monoNatLb γ.owner k1)) (entails_of_eq (by ac_rfl)) fun hk2 => ?_
  have hle : k1 ≤ k2 := Nat.le_trans hk1 hk2.1
  refine sep_step (ticketLockCore_pack (Extra := Extra) γ l o n hb)
    (R := iprop(▷ ticketLockDisj γ o R ∗ monoNatLb γ.owner k1 ∗ setElem γ.wait k2))
    (entails_of_eq (by ac_rfl)) ?_
  refine sep_step (ticketLockInv_pack_later (Extra := Extra) γ l R o n)
    (R := iprop(monoNatLb γ.owner k1 ∗ setElem γ.wait k2))
    (entails_of_eq (by ac_rfl)) ?_
  refine Entails.trans ?_ AtomSep.MtIris.fupd_intro
  refine sep_mono_r ?_
  exact sep_elim_right.trans (emp_sep.mpr.trans (sep_mono_l (pure_intro hle)))

/-! ## 4. Allocation, `newLock`, `take_ticket`, `wait_ticket`, `acquire`, & `release` -/

/-- Ghost allocation of a ticket lock from `mtCpuLse` and two zeroed 4-byte-aligned words at `l`
    and `l + 4`, returning `isTicketLock N γ l R` and all `ticketMaxWaiters` (`2^32 - 1`) reusable
    permits. -/
theorem ticketLock_alloc (N : AtomSep.MtIris.Namespace) (E : CoPset) {l : BitVec 64} (R : MtIPropFor Extra)
    (hl : l.toNat % 4 = 0) :
    iprop(mtCpuLse (Extra := Extra) ∗ ptsTo32 l (.own 1) 0#32 ∗
          ptsTo32 (l + 4#64) (.own 1) 0#32 ∗ R) ⊢
      |={E, E}=> iprop(∃ γ : TicketHandle,
        isTicketLock N γ l R ∗ ticketPermit γ ticketMaxWaiters) := by
  refine fupd_bupd_step (monoNat_alloc (Extra := Extra) 0) emp_sep.mpr ?_
  refine exists_step .rfl fun γo => ?_
  refine sep_step (monoNat_auth_split (Extra := Extra) γo dfrac_quarter_op_threeQuarters 0) .rfl ?_
  refine fupd_bupd_step (setAuth_alloc (Extra := Extra) (fun k : Nat => 0 ≤ k ∧ k < 0))
    emp_sep.mpr ?_
  refine exists_step .rfl fun γw => ?_
  refine fupd_bupd_step (natAuth_alloc (Extra := Extra) ticketMaxWaiters) emp_sep.mpr ?_
  refine exists_step .rfl fun γp => ?_
  let γ : TicketHandle := ⟨γo, γw, γp⟩
  have hnf0 : (iprop(emp) : MtIPropFor Extra) ⊢ natFrag γ.permits (0 - 0) := by
    change _ ⊢ natFrag γp 0; rw [natFrag_zero]
  refine sep_step hnf0 emp_sep.mpr ?_
  refine sep_step
    (ticketLockCore_pack (Extra := Extra) γ l 0 0 ⟨Nat.le_refl 0, by decide⟩)
    (R := iprop(mtCpuLse ∗ R ∗ monoNatAuth γ.owner (.own Qp.threeQuarters) 0 ∗
      natFrag γ.permits ticketMaxWaiters))
    (entails_of_eq (by ac_rfl)) ?_
  refine sep_step (ticketLockDisj_left (Extra := Extra) γ 0 R)
    (R := iprop(mtCpuLse ∗ ticketLockCore γ l 0 0 ∗ natFrag γ.permits ticketMaxWaiters))
    (entails_of_eq (by ac_rfl)) ?_
  refine sep_step (ticketLockInv_pack (Extra := Extra) γ l R 0 0)
    (R := iprop(mtCpuLse ∗ natFrag γ.permits ticketMaxWaiters))
    (entails_of_eq (by ac_rfl)) ?_
  refine fupd_step (later_intro.trans (inv_alloc_ns (Extra := Extra) N E (ticketLockInv γ l R)))
    .rfl ?_
  refine Entails.trans ?_ AtomSep.MtIris.fupd_intro
  refine Entails.trans ?_
    (exists_intro (Ψ := fun γ => iprop(isTicketLock N γ l R ∗ ticketPermit γ ticketMaxWaiters)) γ)
  unfold isTicketLock ticketPermit
  exact (entails_of_eq (by ac_rfl : _ =
    iprop((mtCpuLse ∗ inv N.mask (ticketLockInv γ l R)) ∗ natFrag γ.permits ticketMaxWaiters))).trans
    (sep_mono_l (emp_sep.mpr.trans (sep_mono_l (pure_intro hl))))

/-- Specification of `ticketLockNewWords` (valid in both `.tot` and `.div`). -/
theorem ticketLock_newLock {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {l newPc : BitVec 64} {old1 old2 : BitVec 32}
    {R : MtIPropFor Extra} {rb : MachineRegs} {r : ExclRes}
    (halign : newPc.toNat % 4 = 0)
    (hl : l.toNat % 4 = 0)
    (hx0 : rb.x0 = l) :
    iprop(mtCpuLse ∗ codeWords newPc ticketLockNewWords ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗
          ptsTo32 l (.own 1) old1 ∗ ptsTo32 (l + 4#64) (.own 1) old2 ∗ R ∗
          (∀ (γ : TicketHandle) (rb' : MachineRegs), ⌜PreservesCalleeRegs rb rb'⌝ -∗
            isTicketLock N γ l R -∗ ticketPermit γ ticketMaxWaiters -∗
            regsOwnAt tid rb' -∗ exclMonAt tid none -∗
            wpModeStop m prog stop tid E rb.x30)) ⊢
      wpModeStop m prog stop tid E newPc := by
  let C : MtIPropFor Extra := codeWords newPc ticketLockNewWords
  let K : MtIPropFor Extra :=
    iprop(∀ (γ : TicketHandle) (rb' : MachineRegs), ⌜PreservesCalleeRegs rb rb'⌝ -∗
      isTicketLock N γ l R -∗ ticketPermit γ ticketMaxWaiters -∗
      regsOwnAt tid rb' -∗ exclMonAt tid none -∗
      wpModeStop m prog stop tid E rb.x30)
  change iprop(mtCpuLse ∗ codeWords newPc ticketLockNewWords ∗ erasedTrace ∗
    regsOwnAt tid rb ∗ exclMonAt tid r ∗
    ptsTo32 l (.own 1) old1 ∗ ptsTo32 (l + 4#64) (.own 1) old2 ∗ R ∗ K) ⊢ _
  -- +0: stlr wzr, [x0]
  refine prep_step (pc := newPc) (ws := ticketLockNewWords) 0 rfl
    (by bv_omega : newPc = newPc + BitVec.ofNat 64 (4 * 0))
    (R := iprop(mtCpuLse ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
      ptsTo32 l (.own 1) old1 ∗ ptsTo32 (l + 4#64) (.own 1) old2 ∗ R ∗ K))
    (entails_of_eq (by ac_rfl)) ?_
  refine wpModeStop_step_run
    (wpOneStep_stlr32 (word := 0x889ffc1f#32) (rn := .gpr 0#5) (rt := .xzr)
      (old := old1) (r := r) halign (by decide) (by decide) hx0 hl)
    (R := iprop(mtCpuLse ∗ C ∗ erasedTrace ∗ ptsTo32 (l + 4#64) (.own 1) old2 ∗ R ∗ K))
    (entails_of_eq (by dsimp only [C]; ac_rfl)) ?_
  rw [show (rb.readReg64 .xzr).truncate 32 = 0#32 from rfl]
  -- +4: add x1, x0, #4
  refine prep_step (pc := newPc) (ws := ticketLockNewWords) 1 rfl
    (by bv_omega : newPc + 4#64 = newPc + BitVec.ofNat 64 (4 * 1))
    (R := iprop(mtCpuLse ∗ regsOwnAt tid rb ∗ ptsTo32 l (.own 1) 0#32 ∗ exclMonAt tid none ∗
      ptsTo32 (l + 4#64) (.own 1) old2 ∗ R ∗ K))
    (entails_of_eq (by dsimp only [C]; ac_rfl)) ?_
  refine wpModeStop_step_run
    (wpOneStep_evalPureWord (mod4_add halign (by decide))
      (eval_add_x1_x0_4 (newPc + 4#64) rb))
    (R := iprop(mtCpuLse ∗ C ∗ erasedTrace ∗ ptsTo32 l (.own 1) 0#32 ∗ exclMonAt tid none ∗
      ptsTo32 (l + 4#64) (.own 1) old2 ∗ R ∗ K))
    (entails_of_eq (by dsimp only [C]; ac_rfl)) ?_
  refine wpModeStop_congr_pc (by bv_omega : newPc + 4#64 + 4#64 = newPc + 8#64) ?_
  -- +8: stlr wzr, [x1]
  let rb1 : MachineRegs := { rb with x1 := rb.x0 + 4#64 }
  refine prep_step (pc := newPc) (ws := ticketLockNewWords) 2 rfl
    (by bv_omega : newPc + 8#64 = newPc + BitVec.ofNat 64 (4 * 2))
    (R := iprop(mtCpuLse ∗ regsOwnAt tid rb1 ∗ ptsTo32 l (.own 1) 0#32 ∗ exclMonAt tid none ∗
      ptsTo32 (l + 4#64) (.own 1) old2 ∗ R ∗ K))
    (entails_of_eq (by dsimp only [C]; ac_rfl)) ?_
  refine wpModeStop_step_run
    (wpOneStep_stlr32 (word := 0x889ffc3f#32) (rn := .gpr 1#5) (rt := .xzr)
      (old := old2) (rb := rb1) (r := none)
      (mod4_add halign (by decide)) (by decide) (by decide)
      (show rb1.x1 = l + 4#64 by simp [rb1, hx0]) (mod4_add hl (by decide)))
    (R := iprop(mtCpuLse ∗ C ∗ erasedTrace ∗ ptsTo32 l (.own 1) 0#32 ∗ R ∗ K))
    (entails_of_eq (by dsimp only [C]; ac_rfl)) ?_
  rw [show (rb1.readReg64 .xzr).truncate 32 = 0#32 from rfl]
  refine wpModeStop_congr_pc (by bv_omega : newPc + 8#64 + 4#64 = newPc + 12#64) ?_
  -- Allocate invariant
  refine wpModeStop_fupd_step (ticketLock_alloc (Extra := Extra) N E R hl)
    (R := iprop(C ∗ erasedTrace ∗ regsOwnAt tid rb1 ∗ exclMonAt tid none ∗ K))
    (entails_of_eq (by dsimp only [C]; ac_rfl)) ?_
  refine exists_step .rfl fun γ => ?_
  -- +12: ret
  refine prep_step (pc := newPc) (ws := ticketLockNewWords) 3 rfl
    (by bv_omega : newPc + 12#64 = newPc + BitVec.ofNat 64 (4 * 3))
    (R := iprop(isTicketLock N γ l R ∗ ticketPermit γ ticketMaxWaiters ∗
      regsOwnAt tid rb1 ∗ exclMonAt tid none ∗ K))
    (entails_of_eq (by dsimp only [C]; ac_rfl)) ?_
  refine wpModeStop_step_run
    (wpOneStep_evalPureWord (word := 0xd65f03c0#32)
      (rb := rb1) (pc' := rb.x30) (rb' := rb1)
      (mod4_add halign (by decide)) rfl)
    (R := iprop(C ∗ erasedTrace ∗ isTicketLock N γ l R ∗ ticketPermit γ ticketMaxWaiters ∗
      exclMonAt tid none ∗ K))
    (entails_of_eq (by dsimp only [C]; ac_rfl)) ?_
  have hp : PreservesCalleeRegs rb rb1 := PreservesCalleeRegs.refl rb
  dsimp only [K]
  refine forall_step γ
    (R := iprop(isTicketLock N γ l R ∗ ticketPermit γ ticketMaxWaiters ∗
      regsOwnAt tid rb1 ∗ exclMonAt tid none ∗ C ∗ erasedTrace))
    (entails_of_eq (by dsimp only [C]; ac_rfl)) ?_
  refine forall_step rb1 .rfl ?_
  refine wand_pure_step hp .rfl ?_
  refine wand_step .rfl ?_
  refine wand_step .rfl ?_
  refine wand_step .rfl ?_
  refine wand_step .rfl ?_
  exact sep_elim_left

/-- **Wait-free ticket issuance** (`+0..+8` of `ticketLockAcquireWords`, valid in **both** `.tot`
    and `.div`): atomically fetches-and-adds `next` via `LDADDAL`, consuming `ticketPermit γ 1`
    and yielding `waitTok γ k` with `X1 = (BitVec.ofNat 32 k).zeroExtend 64`. -/
theorem ticketLock_take_ticket {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {γ : TicketHandle}
    {l acqPc : BitVec 64} {R : MtIPropFor Extra} {rb : MachineRegs} {r : ExclRes}
    (halign : acqPc.toNat % 4 = 0)
    (hsub : N.mask ⊆ E)
    (hx0 : rb.x0 = l) :
    iprop(codeWords acqPc ticketLockAcquireWords ∗ isTicketLock N γ l R ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗ ticketPermit γ 1 ∗
          (∀ (k : Nat) (rb' : MachineRegs),
            ⌜rb'.x0 = l ∧ rb'.x1 = (BitVec.ofNat 32 k).zeroExtend 64 ∧
             PreservesCalleeRegs rb rb'⌝ -∗
            regsOwnAt tid rb' -∗ exclMonAt tid none -∗ waitTok γ k -∗
            wpModeStop m prog stop tid E (acqPc + 8#64))) ⊢
      wpModeStop m prog stop tid E acqPc := by
  let C : MtIPropFor Extra := codeWords acqPc ticketLockAcquireWords
  let I : MtIPropFor Extra := inv N.mask (ticketLockInv γ l R)
  let K : MtIPropFor Extra :=
    iprop(∀ (k : Nat) (rb' : MachineRegs),
      ⌜rb'.x0 = l ∧ rb'.x1 = (BitVec.ofNat 32 k).zeroExtend 64 ∧
       PreservesCalleeRegs rb rb'⌝ -∗
      regsOwnAt tid rb' -∗ exclMonAt tid none -∗ waitTok γ k -∗
      wpModeStop m prog stop tid E (acqPc + 8#64))
  unfold isTicketLock ticketPermit
  change iprop(C ∗ (⌜l.toNat % 4 = 0⌝ ∗ mtCpuLse ∗ I) ∗ erasedTrace ∗
    regsOwnAt tid rb ∗ exclMonAt tid r ∗ natFrag γ.permits 1 ∗ K) ⊢ _
  refine pure_elim_step (φ := l.toNat % 4 = 0)
    (R := iprop(mtCpuLse ∗ C ∗ I ∗ erasedTrace ∗ regsOwnAt tid rb ∗
      exclMonAt tid r ∗ natFrag γ.permits 1 ∗ K)) (entails_of_eq (by ac_rfl)) fun hl => ?_
  -- +0: movz w2, #1
  refine prep_step (pc := acqPc) (ws := ticketLockAcquireWords) 0 rfl
    (by bv_omega : acqPc = acqPc + BitVec.ofNat 64 (4 * 0))
    (R := iprop(mtCpuLse ∗ I ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗ natFrag γ.permits 1 ∗ K))
    (entails_of_eq (by dsimp only [C]; ac_rfl)) ?_
  let rb1 : MachineRegs := { rb with x2 := 1#64 }
  refine wpModeStop_step_run
    (wpOneStep_evalPureWord (word := 0x52800022#32)
      (rb := rb) (pc' := acqPc + 4#64) (rb' := rb1) halign rfl)
    (R := iprop(mtCpuLse ∗ C ∗ erasedTrace ∗ I ∗ exclMonAt tid r ∗ natFrag γ.permits 1 ∗ K))
    (entails_of_eq (by dsimp only [C]; ac_rfl)) ?_
  -- +4: ldaddal w2, w1, [x0]
  refine prep_step (pc := acqPc) (ws := ticketLockAcquireWords) 1 rfl
    (by bv_omega : acqPc + 4#64 = acqPc + BitVec.ofNat 64 (4 * 1))
    (R := iprop(mtCpuLse ∗ I ∗ regsOwnAt tid rb1 ∗ exclMonAt tid r ∗ natFrag γ.permits 1 ∗ K))
    (entails_of_eq (by dsimp only [C]; ac_rfl)) ?_
  refine wpModeStop_step_inv hsub
    (R := iprop(mtCpuLse ∗ codeWord (acqPc + 4#64) 0xb8e20001#32 ∗ erasedTrace ∗ C ∗ erasedTrace ∗
      regsOwnAt tid rb1 ∗ exclMonAt tid r ∗ natFrag γ.permits 1 ∗ K))
    (entails_of_eq (by dsimp only [C, I]; ac_rfl)) ?_
  refine sep_step (ticketLockInv_unpack_later γ l R) .rfl ?_
  refine exists_step .rfl fun o => ?_
  refine exists_step .rfl fun n => ?_
  refine wpOneStepModeStop_timeless_step (A := ticketLockCore (Extra := Extra) γ l o n)
    sep_assoc.mp ?_
  unfold ticketLockCore
  refine pure_elim_step (φ := o ≤ n ∧ n - o < 2 ^ 32)
    (R := iprop(ptsTo32 l (.own 1) (BitVec.ofNat 32 n) ∗
      ptsTo32 (l + 4#64) (.own 1) (BitVec.ofNat 32 o) ∗
      setAuth γ.wait (fun k => o ≤ k ∧ k < n) ∗
      monoNatAuth γ.owner (.own Qp.quarter) o ∗
      natAuth γ.permits ticketMaxWaiters ∗
      natFrag γ.permits (n - o) ∗
      ▷ ticketLockDisj γ o R ∗
      mtCpuLse ∗ codeWord (acqPc + 4#64) 0xb8e20001#32 ∗ erasedTrace ∗ C ∗ erasedTrace ∗
      regsOwnAt tid rb1 ∗ exclMonAt tid r ∗ natFrag γ.permits 1 ∗ K))
    (entails_of_eq (by ac_rfl)) fun hb => ?_
  refine wpOneStepModeStop_mode_run_of_tot
    (wpOneStep_atomicRmw32 (word := 0xb8e20001#32) (op := .ADD)
      (acq := true) (rel := true) (rs := .gpr 2#5) (rn := .gpr 0#5) (rt := .gpr 1#5)
      (old := BitVec.ofNat 32 n) (rb := rb1) (r := r)
      (mod4_add halign (by decide)) (by decide) (by decide) hx0 hl)
    (R := iprop(ptsTo32 (l + 4#64) (.own 1) (BitVec.ofNat 32 o) ∗
      setAuth γ.wait (fun k => o ≤ k ∧ k < n) ∗
      monoNatAuth γ.owner (.own Qp.quarter) o ∗
      natAuth γ.permits ticketMaxWaiters ∗
      natFrag γ.permits (n - o) ∗
      ▷ ticketLockDisj γ o R ∗ C ∗ erasedTrace ∗ natFrag γ.permits 1 ∗ K))
    (entails_of_eq (by ac_rfl)) ?_
  rw [threadContOf_runnable, writeReg_w32_x1, evalAtomicOp_add32]
  have hw2 : (rb1.readReg64 (.gpr 2#5)).truncate 32 = 1#32 := rfl
  rw [hw2, ofNat32_add_one]
  let rb2 : MachineRegs := { rb1 with x1 := (BitVec.ofNat 32 n).zeroExtend 64 }
  -- Combine permit and verify `n + 1 - o < 2^32`
  refine sep_step (natFrag_combine (Extra := Extra) γ.permits (n - o) 1)
    (R := iprop(regsOwnAt tid rb2 ∗ ptsTo32 l (.own 1) (BitVec.ofNat 32 (n + 1)) ∗
      exclMonAt tid none ∗ ptsTo32 (l + 4#64) (.own 1) (BitVec.ofNat 32 o) ∗
      setAuth γ.wait (fun k => o ≤ k ∧ k < n) ∗
      monoNatAuth γ.owner (.own Qp.quarter) o ∗
      natAuth γ.permits ticketMaxWaiters ∗
      ▷ ticketLockDisj γ o R ∗ C ∗ erasedTrace ∗ K))
    (entails_of_eq (by ac_rfl)) ?_
  refine pure_have (natAuth_frag_le (Extra := Extra) γ.permits ticketMaxWaiters (n - o + 1))
    (R := iprop(regsOwnAt tid rb2 ∗ ptsTo32 l (.own 1) (BitVec.ofNat 32 (n + 1)) ∗
      exclMonAt tid none ∗ ptsTo32 (l + 4#64) (.own 1) (BitVec.ofNat 32 o) ∗
      setAuth γ.wait (fun k => o ≤ k ∧ k < n) ∗
      monoNatAuth γ.owner (.own Qp.quarter) o ∗
      ▷ ticketLockDisj γ o R ∗ C ∗ erasedTrace ∗ K))
    (entails_of_eq (by ac_rfl)) fun hple => ?_
  have hsub_eq : n - o + 1 = n + 1 - o := by omega
  rw [hsub_eq]
  have hb' : o ≤ n + 1 ∧ n + 1 - o < 2 ^ 32 := by
    simp only [ticketMaxWaiters] at hple; omega
  -- Insert fresh ticket `n` into `γ.wait`
  refine fupd_bupd_step
    (setAuth_insert (Extra := Extra) γ.wait (S := fun k => o ≤ k ∧ k < n) (k := n) (by omega))
    (R := iprop(natAuth γ.permits ticketMaxWaiters ∗ natFrag γ.permits (n + 1 - o) ∗
      regsOwnAt tid rb2 ∗ ptsTo32 l (.own 1) (BitVec.ofNat 32 (n + 1)) ∗
      exclMonAt tid none ∗ ptsTo32 (l + 4#64) (.own 1) (BitVec.ofNat 32 o) ∗
      monoNatAuth γ.owner (.own Qp.quarter) o ∗
      ▷ ticketLockDisj γ o R ∗ C ∗ erasedTrace ∗ K))
    (entails_of_eq (by ac_rfl)) ?_
  rw [setAuth_congr (Extra := Extra) γ.wait (S2 := fun k => o ≤ k ∧ k < n + 1)
    (fun x => by constructor <;> intro h <;> omega)]
  refine sep_step (ticketLockCore_pack (Extra := Extra) γ l o (n + 1) hb')
    (R := iprop(▷ ticketLockDisj γ o R ∗ setElem γ.wait n ∗
      regsOwnAt tid rb2 ∗ exclMonAt tid none ∗ C ∗ erasedTrace ∗ K))
    (entails_of_eq (by ac_rfl)) ?_
  refine sep_step (ticketLockInv_pack_later (Extra := Extra) γ l R o (n + 1))
    (R := iprop(setElem γ.wait n ∗ regsOwnAt tid rb2 ∗ exclMonAt tid none ∗ C ∗ erasedTrace ∗ K))
    (entails_of_eq (by ac_rfl)) ?_
  refine Entails.trans ?_ AtomSep.MtIris.fupd_intro
  refine sep_mono_r ?_
  refine wpModeStop_congr_pc (by bv_omega : acqPc + 4#64 + 4#64 = acqPc + 8#64) ?_
  have hinfo : PreservesCalleeRegs rb rb2 ∧ rb2.x0 = l ∧
      rb2.x1 = (BitVec.ofNat 32 n).zeroExtend 64 := ⟨PreservesCalleeRegs.refl rb, hx0, rfl⟩
  dsimp only [K]
  unfold waitTok
  refine forall_step n
    (R := iprop(regsOwnAt tid rb2 ∗ exclMonAt tid none ∗ setElem γ.wait n ∗ C ∗ erasedTrace))
    (entails_of_eq (by ac_rfl)) ?_
  refine forall_step rb2 .rfl ?_
  refine wand_pure_step hinfo .rfl ?_
  refine wand_step .rfl ?_
  refine wand_step .rfl ?_
  refine wand_step .rfl ?_
  exact sep_elim_left

/-- **Ticket spin-wait** (`+8..+24` of `ticketLockAcquireWords`, `.div`): spins with `LDAR` until
    `owner` matches ticket `k`, exchanging `waitTok γ k` for `ticketLocked γ k ∗ servedAtLeast γ k ∗ R`
    (with no `Timeless R` requirement). -/
theorem ticketLock_wait_ticket {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {γ : TicketHandle} {k : Nat}
    {l acqPc : BitVec 64} {R : MtIPropFor Extra} {rb : MachineRegs} {r : ExclRes}
    (halign : acqPc.toNat % 4 = 0)
    (hsub : N.mask ⊆ E)
    (hx0 : rb.x0 = l)
    (hx1 : rb.x1 = (BitVec.ofNat 32 k).zeroExtend 64) :
    iprop(codeWords acqPc ticketLockAcquireWords ∗ isTicketLock N γ l R ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗ waitTok γ k ∗
          (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
            regsOwnAt tid rb' -∗ exclMonAt tid r -∗ ticketLocked γ k -∗ servedAtLeast γ k -∗ R -∗
            wpStop prog stop tid E rb.x30)) ⊢
      wpStop prog stop tid E (acqPc + 8#64) := by
  let C : MtIPropFor Extra := codeWords acqPc ticketLockAcquireWords
  let I : MtIPropFor Extra := inv N.mask (ticketLockInv γ l R)
  let K : MtIPropFor Extra :=
    iprop(∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
      regsOwnAt tid rb' -∗ exclMonAt tid r -∗ ticketLocked γ k -∗ servedAtLeast γ k -∗ R -∗
      wpStop prog stop tid E rb.x30)
  unfold isTicketLock
  change iprop(C ∗ (⌜l.toNat % 4 = 0⌝ ∗ mtCpuLse ∗ I) ∗ erasedTrace ∗
    regsOwnAt tid rb ∗ exclMonAt tid r ∗ waitTok γ k ∗ K) ⊢ _
  refine pure_elim_step (φ := l.toNat % 4 = 0)
    (R := iprop(mtCpuLse ∗ C ∗ I ∗ erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗ waitTok γ k ∗ K))
    (entails_of_eq (by ac_rfl)) fun hl => ?_
  refine sep_elim_right.trans ?_
  -- +8: add x3, x0, #4 (mints initial £ 1 for the spin loop)
  refine prep_step (pc := acqPc) (ws := ticketLockAcquireWords) 2 rfl
    (by bv_omega : acqPc + 8#64 = acqPc + BitVec.ofNat 64 (4 * 2))
    (R := iprop(I ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗ waitTok γ k ∗ K))
    (entails_of_eq (by dsimp only [C]; ac_rfl)) ?_
  refine wpStop_step_run_lc
    (wpOneStep_evalPureWord (mod4_add halign (by decide))
      (eval_add_x3_x0_4 (acqPc + 8#64) rb))
    (R := iprop(C ∗ erasedTrace ∗ I ∗ exclMonAt tid r ∗ waitTok γ k ∗ K))
    (entails_of_eq (by dsimp only [C]; ac_rfl)) ?_
  refine wpStop_congr_pc (by bv_omega : acqPc + 8#64 + 4#64 = acqPc + 12#64) ?_
  -- Löb induction at spin header `acqPc + 12`
  let loopP : MachineRegs → MtIPropFor Extra := fun rb' =>
    iprop(⌜rb'.x1 = (BitVec.ofNat 32 k).zeroExtend 64 ∧ rb'.x3 = l + 4#64 ∧
           PreservesCalleeRegs rb rb'⌝ ∗
          C ∗ I ∗ erasedTrace ∗ (£ 1 : MtIPropFor Extra) ∗
          regsOwnAt tid rb' ∗ exclMonAt tid r ∗ waitTok γ k ∗ K)
  have hloop : ∀ rb', loopP rb' ⊢ wpStop prog stop tid E (acqPc + 12#64) := by
    let IH : MtIPropFor Extra :=
      iprop(∀ y : MachineRegs, loopP y -∗ wpStop prog stop tid E (acqPc + 12#64))
    refine wpStop_loeb_at (P := loopP) fun rb' => ?_
    change iprop(▷ IH ∗ loopP rb') ⊢ _
    dsimp only [loopP]
    refine pure_elim_step
      (φ := rb'.x1 = (BitVec.ofNat 32 k).zeroExtend 64 ∧ rb'.x3 = l + 4#64 ∧
            PreservesCalleeRegs rb rb')
      (R := iprop(▷ IH ∗ C ∗ I ∗ erasedTrace ∗ (£ 1 : MtIPropFor Extra) ∗
        regsOwnAt tid rb' ∗ exclMonAt tid r ∗ waitTok γ k ∗ K))
      (entails_of_eq (by ac_rfl)) fun hst => ?_
    rcases hst with ⟨hx1', hx3', hpres⟩
    -- +12: ldar w2, [x3] (opens invariant with £ 1, strips ▷ from IH, mints fresh £ 1)
    refine prep_step (pc := acqPc) (ws := ticketLockAcquireWords) 3 rfl
      (by bv_omega : acqPc + 12#64 = acqPc + BitVec.ofNat 64 (4 * 3))
      (R := iprop(▷ IH ∗ I ∗ (£ 1 : MtIPropFor Extra) ∗
        regsOwnAt tid rb' ∗ exclMonAt tid r ∗ waitTok γ k ∗ K))
      (entails_of_eq (by dsimp only [C]; ac_rfl)) ?_
    refine dup_persist (A := I)
      (R := iprop(codeWord (acqPc + 12#64) 0x88dffc62#32 ∗ erasedTrace ∗ C ∗ erasedTrace ∗
        ▷ IH ∗ (£ 1 : MtIPropFor Extra) ∗
        regsOwnAt tid rb' ∗ exclMonAt tid r ∗ waitTok γ k ∗ K))
      (entails_of_eq (by dsimp only [C]; ac_rfl)) ?_
    refine wpStop_step_inv_lc hsub
      (R := iprop(codeWord (acqPc + 12#64) 0x88dffc62#32 ∗ erasedTrace ∗ C ∗ erasedTrace ∗
        I ∗ ▷ IH ∗ regsOwnAt tid rb' ∗ exclMonAt tid r ∗ waitTok γ k ∗ K))
      (entails_of_eq (by dsimp only [I]; ac_rfl)) ?_
    have hunp : ticketLockInv (Extra := Extra) γ l R ⊢
        iprop(∃ (o n : Nat), ticketLockCore γ l o n ∗ ticketLockDisj γ o R) := .rfl
    refine sep_step hunp .rfl ?_
    refine exists_step .rfl fun o => ?_
    refine exists_step .rfl fun n => ?_
    unfold ticketLockCore
    refine pure_elim_step (φ := o ≤ n ∧ n - o < 2 ^ 32)
      (R := iprop(ptsTo32 l (.own 1) (BitVec.ofNat 32 n) ∗
        ptsTo32 (l + 4#64) (.own 1) (BitVec.ofNat 32 o) ∗
        setAuth γ.wait (fun j => o ≤ j ∧ j < n) ∗
        monoNatAuth γ.owner (.own Qp.quarter) o ∗
        natAuth γ.permits ticketMaxWaiters ∗
        natFrag γ.permits (n - o) ∗
        ticketLockDisj γ o R ∗
        codeWord (acqPc + 12#64) 0x88dffc62#32 ∗ erasedTrace ∗ C ∗ erasedTrace ∗
        I ∗ ▷ IH ∗ regsOwnAt tid rb' ∗ exclMonAt tid r ∗ waitTok γ k ∗ K))
      (entails_of_eq (by ac_rfl)) fun hb => ?_
    unfold waitTok
    refine pure_have (setAuth_elem_mem (Extra := Extra) γ.wait (fun j => o ≤ j ∧ j < n) k)
      (R := iprop(ptsTo32 l (.own 1) (BitVec.ofNat 32 n) ∗
        ptsTo32 (l + 4#64) (.own 1) (BitVec.ofNat 32 o) ∗
        monoNatAuth γ.owner (.own Qp.quarter) o ∗
        natAuth γ.permits ticketMaxWaiters ∗
        natFrag γ.permits (n - o) ∗
        ticketLockDisj γ o R ∗
        codeWord (acqPc + 12#64) 0x88dffc62#32 ∗ erasedTrace ∗ C ∗ erasedTrace ∗
        I ∗ ▷ IH ∗ regsOwnAt tid rb' ∗ exclMonAt tid r ∗ K))
      (entails_of_eq (by ac_rfl)) fun hkmem => ?_
    refine wpOneStepModeStop_div_run_later_of_tot
      (L := IH)
      (wpOneStep_ldar32 (word := 0x88dffc62#32) (rn := .gpr 3#5) (rt := .gpr 2#5)
        (v := BitVec.ofNat 32 o) (dq := .own 1) (rb := rb')
        (mod4_add halign (by decide)) (by decide) (by decide) hx3' (mod4_add hl (by decide)))
      (R := iprop(ptsTo32 l (.own 1) (BitVec.ofNat 32 n) ∗
        setAuth γ.wait (fun j => o ≤ j ∧ j < n) ∗
        monoNatAuth γ.owner (.own Qp.quarter) o ∗
        natAuth γ.permits ticketMaxWaiters ∗
        natFrag γ.permits (n - o) ∗
        ticketLockDisj γ o R ∗ C ∗ erasedTrace ∗
        I ∗ exclMonAt tid r ∗ setElem γ.wait k ∗ K))
      (entails_of_eq (by ac_rfl)) ?_
    rw [threadContOf_runnable, writeReg_w32_x2]
    let rb1 : MachineRegs := { rb' with x2 := (BitVec.ofNat 32 o).zeroExtend 64 }
    by_cases hok : o = k
    · -- Our turn! Claim `R` and `ticketLocked γ k`, deposit `setElem γ.wait k`.
      subst hok
      unfold ticketLockDisj
      refine or_elim_step
        (R := iprop((£ 1 : MtIPropFor Extra) ∗ regsOwnAt tid rb1 ∗
          ptsTo32 (l + 4#64) (.own 1) (BitVec.ofNat 32 o) ∗ IH ∗
          ptsTo32 l (.own 1) (BitVec.ofNat 32 n) ∗
          setAuth γ.wait (fun j => o ≤ j ∧ j < n) ∗
          monoNatAuth γ.owner (.own Qp.quarter) o ∗
          natAuth γ.permits ticketMaxWaiters ∗
          natFrag γ.permits (n - o) ∗ C ∗ erasedTrace ∗
          I ∗ exclMonAt tid r ∗ setElem γ.wait o ∗ K))
        (entails_of_eq (by ac_rfl)) ?_ ?_
      · refine sep_step (monoNat_lb_get (Extra := Extra) γ.owner (.own Qp.threeQuarters) o)
          (R := iprop(R ∗ (£ 1 : MtIPropFor Extra) ∗ regsOwnAt tid rb1 ∗
            ptsTo32 (l + 4#64) (.own 1) (BitVec.ofNat 32 o) ∗ IH ∗
            ptsTo32 l (.own 1) (BitVec.ofNat 32 n) ∗
            setAuth γ.wait (fun j => o ≤ j ∧ j < n) ∗
            monoNatAuth γ.owner (.own Qp.quarter) o ∗
            natAuth γ.permits ticketMaxWaiters ∗
            natFrag γ.permits (n - o) ∗ C ∗ erasedTrace ∗
            I ∗ exclMonAt tid r ∗ setElem γ.wait o ∗ K))
          (entails_of_eq (by ac_rfl)) ?_
        refine sep_step (ticketLockCore_pack (Extra := Extra) γ l o n hb)
          (R := iprop(monoNatAuth γ.owner (.own Qp.threeQuarters) o ∗ monoNatLb γ.owner o ∗
            R ∗ (£ 1 : MtIPropFor Extra) ∗ regsOwnAt tid rb1 ∗ IH ∗
            C ∗ erasedTrace ∗ I ∗ exclMonAt tid r ∗ setElem γ.wait o ∗ K))
          (entails_of_eq (by ac_rfl)) ?_
        refine sep_step (ticketLockDisj_right (Extra := Extra) γ o R)
          (R := iprop(ticketLockCore γ l o n ∗
            monoNatAuth γ.owner (.own Qp.threeQuarters) o ∗ monoNatLb γ.owner o ∗
            R ∗ (£ 1 : MtIPropFor Extra) ∗ regsOwnAt tid rb1 ∗ IH ∗
            C ∗ erasedTrace ∗ I ∗ exclMonAt tid r ∗ K))
          (entails_of_eq (by ac_rfl)) ?_
        refine sep_step (ticketLockInv_pack (Extra := Extra) γ l R o n)
          (R := iprop(monoNatAuth γ.owner (.own Qp.threeQuarters) o ∗ monoNatLb γ.owner o ∗
            R ∗ (£ 1 : MtIPropFor Extra) ∗ regsOwnAt tid rb1 ∗ IH ∗
            C ∗ erasedTrace ∗ I ∗ exclMonAt tid r ∗ K))
          (entails_of_eq (by ac_rfl)) ?_
        refine Entails.trans ?_ AtomSep.MtIris.fupd_intro
        refine sep_mono_r ?_
        refine wpStop_congr_pc (by bv_omega : acqPc + 12#64 + 4#64 = acqPc + 16#64) ?_
        -- +16: sub w2, w2, w1 (= 0)
        refine prep_step (pc := acqPc) (ws := ticketLockAcquireWords) 4 rfl
          (by bv_omega : acqPc + 16#64 = acqPc + BitVec.ofNat 64 (4 * 4))
          (R := iprop(monoNatAuth γ.owner (.own Qp.threeQuarters) o ∗ monoNatLb γ.owner o ∗
            R ∗ (£ 1 : MtIPropFor Extra) ∗ regsOwnAt tid rb1 ∗ IH ∗ I ∗ exclMonAt tid r ∗ K))
          (entails_of_eq (by dsimp only [C]; ac_rfl)) ?_
        refine wpStop_step_run_lc
          (wpOneStep_evalPureWord (mod4_add halign (by decide))
            (eval_sub_w2_w2_w1 (acqPc + 16#64) rb1 (BitVec.ofNat 32 o) (BitVec.ofNat 32 o)
              rfl hx1'))
          (R := iprop(C ∗ erasedTrace ∗
            monoNatAuth γ.owner (.own Qp.threeQuarters) o ∗ monoNatLb γ.owner o ∗
            R ∗ (£ 1 : MtIPropFor Extra) ∗ IH ∗ I ∗ exclMonAt tid r ∗ K))
          (entails_of_eq (by dsimp only [C]; ac_rfl)) ?_
        rw [show BitVec.ofNat 32 o - BitVec.ofNat 32 o = 0#32 by bv_omega,
          show (0#32 : BitVec 32).zeroExtend 64 = 0#64 from rfl]
        refine wpStop_congr_pc (by bv_omega : acqPc + 16#64 + 4#64 = acqPc + 20#64) ?_
        -- +20: cbnz w2, #-8 (not taken -> +24)
        let rb2 : MachineRegs := { rb1 with x2 := 0#64 }
        refine prep_step (pc := acqPc) (ws := ticketLockAcquireWords) 5 rfl
          (by bv_omega : acqPc + 20#64 = acqPc + BitVec.ofNat 64 (4 * 5))
          (R := iprop((£ 1 : MtIPropFor Extra) ∗ regsOwnAt tid rb2 ∗
            monoNatAuth γ.owner (.own Qp.threeQuarters) o ∗ monoNatLb γ.owner o ∗
            R ∗ (£ 1 : MtIPropFor Extra) ∗ IH ∗ I ∗ exclMonAt tid r ∗ K))
          (entails_of_eq (by dsimp only [C]; ac_rfl)) ?_
        refine wpStop_step_run_lc
          (wpOneStep_evalPureWord (word := 0x35ffffc2#32)
            (rb := rb2) (pc' := acqPc + 20#64 + 4#64) (rb' := rb2)
            (mod4_add halign (by decide)) rfl)
          (R := iprop(C ∗ erasedTrace ∗ (£ 1 : MtIPropFor Extra) ∗
            monoNatAuth γ.owner (.own Qp.threeQuarters) o ∗ monoNatLb γ.owner o ∗
            R ∗ (£ 1 : MtIPropFor Extra) ∗ IH ∗ I ∗ exclMonAt tid r ∗ K))
          (entails_of_eq (by dsimp only [C]; ac_rfl)) ?_
        refine wpStop_congr_pc (by bv_omega : acqPc + 20#64 + 4#64 = acqPc + 24#64) ?_
        -- +24: ret
        refine prep_step (pc := acqPc) (ws := ticketLockAcquireWords) 6 rfl
          (by bv_omega : acqPc + 24#64 = acqPc + BitVec.ofNat 64 (4 * 6))
          (R := iprop((£ 1 : MtIPropFor Extra) ∗ regsOwnAt tid rb2 ∗ (£ 1 : MtIPropFor Extra) ∗
            monoNatAuth γ.owner (.own Qp.threeQuarters) o ∗ monoNatLb γ.owner o ∗
            R ∗ (£ 1 : MtIPropFor Extra) ∗ IH ∗ I ∗ exclMonAt tid r ∗ K))
          (entails_of_eq (by dsimp only [C]; ac_rfl)) ?_
        refine wpStop_step_run_lc
          (wpOneStep_evalPureWord (word := 0xd65f03c0#32)
            (rb := rb2) (pc' := rb.x30) (rb' := rb2)
            (mod4_add halign (by decide))
            (by change some (rb'.x30, _) = some (rb.x30, _); rw [hpres.x30_eq]))
          (R := iprop(C ∗ erasedTrace ∗ (£ 1 : MtIPropFor Extra) ∗ (£ 1 : MtIPropFor Extra) ∗
            monoNatAuth γ.owner (.own Qp.threeQuarters) o ∗ monoNatLb γ.owner o ∗
            R ∗ (£ 1 : MtIPropFor Extra) ∗ IH ∗ I ∗ exclMonAt tid r ∗ K))
          (entails_of_eq (by dsimp only [C]; ac_rfl)) ?_
        have hpres_f : PreservesCalleeRegs rb rb2 := hpres
        dsimp only [K]
        unfold ticketLocked servedAtLeast
        refine forall_step rb2
          (R := iprop(regsOwnAt tid rb2 ∗ exclMonAt tid r ∗
            monoNatAuth γ.owner (.own Qp.threeQuarters) o ∗ monoNatLb γ.owner o ∗ R ∗
            (£ 1 : MtIPropFor Extra) ∗ C ∗ erasedTrace ∗ (£ 1 : MtIPropFor Extra) ∗
            (£ 1 : MtIPropFor Extra) ∗ (£ 1 : MtIPropFor Extra) ∗ IH ∗ I))
          (entails_of_eq (by ac_rfl)) ?_
        refine wand_pure_step hpres_f .rfl ?_
        refine wand_step .rfl ?_
        refine wand_step .rfl ?_
        refine wand_step .rfl ?_
        refine wand_step .rfl ?_
        refine wand_step .rfl ?_
        exact sep_elim_left
      · refine pure_have (setElem_exclusive (Extra := Extra) γ.wait o)
          (R := iprop((£ 1 : MtIPropFor Extra) ∗ regsOwnAt tid rb1 ∗
            ptsTo32 (l + 4#64) (.own 1) (BitVec.ofNat 32 o) ∗ IH ∗
            ptsTo32 l (.own 1) (BitVec.ofNat 32 n) ∗
            setAuth γ.wait (fun j => o ≤ j ∧ j < n) ∗
            monoNatAuth γ.owner (.own Qp.quarter) o ∗
            natAuth γ.permits ticketMaxWaiters ∗
            natFrag γ.permits (n - o) ∗ C ∗ erasedTrace ∗
            I ∗ exclMonAt tid r ∗ K))
          (entails_of_eq (by ac_rfl)) fun hf => ?_
        exact False.elim hf
    · -- Not our turn yet: close invariant unchanged and loop
      refine sep_step (ticketLockCore_pack (Extra := Extra) γ l o n hb)
        (R := iprop(ticketLockDisj γ o R ∗ (£ 1 : MtIPropFor Extra) ∗ regsOwnAt tid rb1 ∗ IH ∗
          C ∗ erasedTrace ∗ I ∗ exclMonAt tid r ∗ setElem γ.wait k ∗ K))
        (entails_of_eq (by ac_rfl)) ?_
      refine sep_step (ticketLockInv_pack (Extra := Extra) γ l R o n)
        (R := iprop((£ 1 : MtIPropFor Extra) ∗ regsOwnAt tid rb1 ∗ IH ∗
          C ∗ erasedTrace ∗ I ∗ exclMonAt tid r ∗ setElem γ.wait k ∗ K))
        (entails_of_eq (by ac_rfl)) ?_
      refine Entails.trans ?_ AtomSep.MtIris.fupd_intro
      refine sep_mono_r ?_
      refine wpStop_congr_pc (by bv_omega : acqPc + 12#64 + 4#64 = acqPc + 16#64) ?_
      -- +16: sub w2, w2, w1 (≠ 0 by wraparound bound `k - o < 2^32`)
      refine prep_step (pc := acqPc) (ws := ticketLockAcquireWords) 4 rfl
        (by bv_omega : acqPc + 16#64 = acqPc + BitVec.ofNat 64 (4 * 4))
        (R := iprop((£ 1 : MtIPropFor Extra) ∗ regsOwnAt tid rb1 ∗ IH ∗
          I ∗ exclMonAt tid r ∗ setElem γ.wait k ∗ K))
        (entails_of_eq (by dsimp only [C]; ac_rfl)) ?_
      refine wpStop_step_run_lc
        (wpOneStep_evalPureWord (mod4_add halign (by decide))
          (eval_sub_w2_w2_w1 (acqPc + 16#64) rb1 (BitVec.ofNat 32 o) (BitVec.ofNat 32 k)
            rfl hx1'))
        (R := iprop(C ∗ erasedTrace ∗ (£ 1 : MtIPropFor Extra) ∗ IH ∗
          I ∗ exclMonAt tid r ∗ setElem γ.wait k ∗ K))
        (entails_of_eq (by dsimp only [C]; ac_rfl)) ?_
      refine wpStop_congr_pc (by bv_omega : acqPc + 16#64 + 4#64 = acqPc + 20#64) ?_
      -- +20: cbnz w2, #-8 (taken -> +12)
      let diff : BitVec 32 := BitVec.ofNat 32 o - BitVec.ofNat 32 k
      have hdiff : diff ≠ 0#32 := ofNat32_sub_ne_zero hkmem.1 hok (by omega)
      let rb2 : MachineRegs := { rb1 with x2 := diff.zeroExtend 64 }
      refine prep_step (pc := acqPc) (ws := ticketLockAcquireWords) 5 rfl
        (by bv_omega : acqPc + 20#64 = acqPc + BitVec.ofNat 64 (4 * 5))
        (R := iprop((£ 1 : MtIPropFor Extra) ∗ regsOwnAt tid rb2 ∗ (£ 1 : MtIPropFor Extra) ∗ IH ∗
          I ∗ exclMonAt tid r ∗ setElem γ.wait k ∗ K))
        (entails_of_eq (by dsimp only [C]; ac_rfl)) ?_
      refine wpStop_step_run_lc
        (wpOneStep_evalPureWord (mod4_add halign (by decide))
          (eval_cbnz_w2_m8_taken (acqPc + 20#64) rb2 diff rfl hdiff))
        (R := iprop(C ∗ erasedTrace ∗ (£ 1 : MtIPropFor Extra) ∗ (£ 1 : MtIPropFor Extra) ∗ IH ∗
          I ∗ exclMonAt tid r ∗ setElem γ.wait k ∗ K))
        (entails_of_eq (by dsimp only [C]; ac_rfl)) ?_
      refine wpStop_congr_pc (by bv_omega : acqPc + 20#64 + (-8#64) = acqPc + 12#64) ?_
      dsimp only [IH]
      refine forall_step rb2
        (R := iprop((£ 1 : MtIPropFor Extra) ∗ regsOwnAt tid rb2 ∗ C ∗ erasedTrace ∗
          (£ 1 : MtIPropFor Extra) ∗ (£ 1 : MtIPropFor Extra) ∗ I ∗ exclMonAt tid r ∗
          setElem γ.wait k ∗ K))
        (entails_of_eq (by ac_rfl)) ?_
      have hst' : rb2.x1 = (BitVec.ofNat 32 k).zeroExtend 64 ∧ rb2.x3 = l + 4#64 ∧
          PreservesCalleeRegs rb rb2 := ⟨hx1', hx3', hpres⟩
      refine (sep_mono_r ?_).trans wand_elim_left
      dsimp only [loopP]
      unfold waitTok
      refine (entails_of_eq (by ac_rfl) : _ ⊢
        iprop((C ∗ I ∗ erasedTrace ∗ (£ 1 : MtIPropFor Extra) ∗ regsOwnAt tid rb2 ∗
               exclMonAt tid r ∗ setElem γ.wait k ∗ K) ∗
              ((£ 1 : MtIPropFor Extra) ∗ (£ 1 : MtIPropFor Extra)))).trans ?_
      exact sep_elim_left.trans (emp_sep.mpr.trans (sep_mono_l (pure_intro hst')))
  refine Entails.trans ?_ (hloop { rb with x3 := rb.x0 + 4#64 })
  dsimp only [loopP]
  have hst0 : ({ rb with x3 := rb.x0 + 4#64 } : MachineRegs).x1 =
        (BitVec.ofNat 32 k).zeroExtend 64 ∧
      ({ rb with x3 := rb.x0 + 4#64 } : MachineRegs).x3 = l + 4#64 ∧
      PreservesCalleeRegs rb { rb with x3 := rb.x0 + 4#64 } :=
    ⟨hx1, congrArg (· + 4#64) hx0, PreservesCalleeRegs.refl rb⟩
  refine (entails_of_eq (by ac_rfl) : _ ⊢
    iprop(C ∗ I ∗ erasedTrace ∗ (£ 1 : MtIPropFor Extra) ∗
          regsOwnAt tid { rb with x3 := rb.x0 + 4#64 } ∗ exclMonAt tid r ∗
          waitTok γ k ∗ K)).trans ?_
  exact emp_sep.mpr.trans (sep_mono_l (pure_intro hst0))

/-- Full ticket-indexed `acquire` specification for `ticketLockAcquireWords`. -/
theorem ticketLock_acquire {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {γ : TicketHandle}
    {l acqPc : BitVec 64} {R : MtIPropFor Extra} {rb : MachineRegs} {r : ExclRes}
    (halign : acqPc.toNat % 4 = 0)
    (hsub : N.mask ⊆ E)
    (hx0 : rb.x0 = l) :
    iprop(codeWords acqPc ticketLockAcquireWords ∗ isTicketLock N γ l R ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗ ticketPermit γ 1 ∗
          (∀ (k : Nat) (rb' : MachineRegs), ⌜PreservesCalleeRegs rb rb'⌝ -∗
            regsOwnAt tid rb' -∗ exclMonAt tid none -∗ ticketLocked γ k -∗
            servedAtLeast γ k -∗ R -∗
            wpStop prog stop tid E rb.x30)) ⊢
      wpStop prog stop tid E acqPc := by
  have htake := ticketLock_take_ticket (m := .div) (prog := prog) (stop := stop)
    (tid := tid) (γ := γ) (R := R) (r := r) halign hsub hx0
  simp only [wpModeStop_div] at htake
  refine Entails.trans ?_ htake
  let C : MtIPropFor Extra := codeWords acqPc ticketLockAcquireWords
  let L : MtIPropFor Extra := isTicketLock N γ l R
  let K : MtIPropFor Extra :=
    iprop(∀ (k : Nat) (rb' : MachineRegs), ⌜PreservesCalleeRegs rb rb'⌝ -∗
      regsOwnAt tid rb' -∗ exclMonAt tid none -∗ ticketLocked γ k -∗
      servedAtLeast γ k -∗ R -∗ wpStop prog stop tid E rb.x30)
  change iprop(C ∗ L ∗ erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗ ticketPermit γ 1 ∗ K) ⊢ _
  refine dup_persist (A := C) .rfl ?_
  refine dup_persist (A := L)
    (R := iprop(C ∗ C ∗ erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗ ticketPermit γ 1 ∗ K))
    (entails_of_eq (by ac_rfl)) ?_
  refine dup_persist (A := erasedTrace)
    (R := iprop(L ∗ L ∗ C ∗ C ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗ ticketPermit γ 1 ∗ K))
    (entails_of_eq (by ac_rfl)) ?_
  refine (entails_of_eq (by ac_rfl) : _ ⊢
    iprop(C ∗ L ∗ erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗ ticketPermit γ 1 ∗
      (C ∗ L ∗ erasedTrace ∗ K))).trans ?_
  refine sep_mono_r (sep_mono_r (sep_mono_r (sep_mono_r (sep_mono_r (sep_mono_r ?_)))))
  refine forall_intro fun k => forall_intro fun rb1 => ?_
  refine wand_pure_intro_r fun hinfo => ?_
  rcases hinfo with ⟨hx0', hx1', hp1⟩
  refine wand_intro_r (wand_intro_r (wand_intro_r ?_))
  refine Entails.trans ?_
    (ticketLock_wait_ticket (γ := γ) (k := k) (R := R) (r := none) halign hsub hx0' hx1')
  refine (entails_of_eq (by ac_rfl) : _ ⊢
    iprop(C ∗ L ∗ erasedTrace ∗ regsOwnAt tid rb1 ∗ exclMonAt tid none ∗ waitTok γ k ∗ K)).trans ?_
  refine sep_mono_r (sep_mono_r (sep_mono_r (sep_mono_r (sep_mono_r (sep_mono_r ?_)))))
  refine forall_intro fun rb2 => ?_
  refine wand_pure_intro_r fun hp2 => ?_
  refine wand_intro_r (wand_intro_r (wand_intro_r (wand_intro_r (wand_intro_r ?_))))
  rw [hp1.x30_eq]
  have hp : PreservesCalleeRegs rb rb2 := hp1.trans hp2
  dsimp only [K]
  refine forall_step k
    (R := iprop(regsOwnAt tid rb2 ∗ exclMonAt tid none ∗ ticketLocked γ k ∗
      servedAtLeast γ k ∗ R))
    (entails_of_eq (by ac_rfl)) ?_
  refine forall_step rb2 .rfl ?_
  refine wand_pure_step hp .rfl ?_
  refine wand_step .rfl ?_
  refine wand_step .rfl ?_
  refine wand_step .rfl ?_
  refine wand_step .rfl ?_
  exact wand_elim_left

/-- Ticket-indexed `release` specification for `ticketLockReleaseWords`, valid in **both** `.tot`
    and `.div` and for arbitrary (possibly non-timeless) `R`. Advances `owner` from `k` to `k + 1`,
    returns `ticketPermit γ 1`, and witnesses `servedAtLeast γ (k + 1)`. -/
theorem ticketLock_release {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {γ : TicketHandle} {k : Nat}
    {l relPc : BitVec 64} {R : MtIPropFor Extra} {rb : MachineRegs} {r : ExclRes}
    (halign : relPc.toNat % 4 = 0)
    (hsub : N.mask ⊆ E)
    (hx0 : rb.x0 = l) :
    iprop(codeWords relPc ticketLockReleaseWords ∗ isTicketLock N γ l R ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗ ticketLocked γ k ∗ R ∗
          (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
            regsOwnAt tid rb' -∗ exclMonAt tid none -∗ ticketPermit γ 1 -∗
            servedAtLeast γ (k + 1) -∗
            wpModeStop m prog stop tid E rb.x30)) ⊢
      wpModeStop m prog stop tid E relPc := by
  let C : MtIPropFor Extra := codeWords relPc ticketLockReleaseWords
  let I : MtIPropFor Extra := inv N.mask (ticketLockInv γ l R)
  let K : MtIPropFor Extra :=
    iprop(∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
      regsOwnAt tid rb' -∗ exclMonAt tid none -∗ ticketPermit γ 1 -∗
      servedAtLeast γ (k + 1) -∗ wpModeStop m prog stop tid E rb.x30)
  unfold isTicketLock ticketLocked
  change iprop(C ∗ (⌜l.toNat % 4 = 0⌝ ∗ mtCpuLse ∗ I) ∗ erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
    monoNatAuth γ.owner (.own Qp.threeQuarters) k ∗ R ∗ K) ⊢ _
  refine pure_elim_step (φ := l.toNat % 4 = 0)
    (R := iprop(mtCpuLse ∗ C ∗ I ∗ erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
      monoNatAuth γ.owner (.own Qp.threeQuarters) k ∗ R ∗ K))
    (entails_of_eq (by ac_rfl)) fun hl => ?_
  refine sep_elim_right.trans ?_
  -- +0: add x3, x0, #4
  refine prep_step (pc := relPc) (ws := ticketLockReleaseWords) 0 rfl
    (by bv_omega : relPc = relPc + BitVec.ofNat 64 (4 * 0))
    (R := iprop(I ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
      monoNatAuth γ.owner (.own Qp.threeQuarters) k ∗ R ∗ K))
    (entails_of_eq (by dsimp only [C]; ac_rfl)) ?_
  refine wpModeStop_step_run
    (wpOneStep_evalPureWord halign (eval_add_x3_x0_4 relPc rb))
    (R := iprop(C ∗ erasedTrace ∗ I ∗ exclMonAt tid r ∗
      monoNatAuth γ.owner (.own Qp.threeQuarters) k ∗ R ∗ K))
    (entails_of_eq (by dsimp only [C]; ac_rfl)) ?_
  let rb1 : MachineRegs := { rb with x3 := rb.x0 + 4#64 }
  have hx3 : rb1.x3 = l + 4#64 := congrArg (· + 4#64) hx0
  -- +4: ldar w2, [x3] (reads `ofNat 32 k` since we hold `threeQuarters` of `owner = k`)
  refine prep_step (pc := relPc) (ws := ticketLockReleaseWords) 1 rfl
    (by bv_omega : relPc + 4#64 = relPc + BitVec.ofNat 64 (4 * 1))
    (R := iprop(I ∗ regsOwnAt tid rb1 ∗ exclMonAt tid r ∗
      monoNatAuth γ.owner (.own Qp.threeQuarters) k ∗ R ∗ K))
    (entails_of_eq (by dsimp only [C]; ac_rfl)) ?_
  refine dup_persist (A := I)
    (R := iprop(codeWord (relPc + 4#64) 0x88dffc62#32 ∗ erasedTrace ∗ C ∗ erasedTrace ∗
      regsOwnAt tid rb1 ∗ exclMonAt tid r ∗
      monoNatAuth γ.owner (.own Qp.threeQuarters) k ∗ R ∗ K))
    (entails_of_eq (by dsimp only [C]; ac_rfl)) ?_
  refine wpModeStop_step_inv hsub
    (R := iprop(codeWord (relPc + 4#64) 0x88dffc62#32 ∗ erasedTrace ∗ C ∗ erasedTrace ∗
      I ∗ regsOwnAt tid rb1 ∗ exclMonAt tid r ∗
      monoNatAuth γ.owner (.own Qp.threeQuarters) k ∗ R ∗ K))
    (entails_of_eq (by dsimp only [I]; ac_rfl)) ?_
  refine sep_step (ticketLockInv_unpack_later γ l R) .rfl ?_
  refine exists_step .rfl fun o => ?_
  refine exists_step .rfl fun n => ?_
  refine wpOneStepModeStop_timeless_step (A := ticketLockCore (Extra := Extra) γ l o n)
    sep_assoc.mp ?_
  unfold ticketLockCore
  refine pure_elim_step (φ := o ≤ n ∧ n - o < 2 ^ 32)
    (R := iprop(ptsTo32 l (.own 1) (BitVec.ofNat 32 n) ∗
      ptsTo32 (l + 4#64) (.own 1) (BitVec.ofNat 32 o) ∗
      setAuth γ.wait (fun j => o ≤ j ∧ j < n) ∗
      monoNatAuth γ.owner (.own Qp.quarter) o ∗
      natAuth γ.permits ticketMaxWaiters ∗
      natFrag γ.permits (n - o) ∗
      ▷ ticketLockDisj γ o R ∗
      codeWord (relPc + 4#64) 0x88dffc62#32 ∗ erasedTrace ∗ C ∗ erasedTrace ∗
      I ∗ regsOwnAt tid rb1 ∗ exclMonAt tid r ∗
      monoNatAuth γ.owner (.own Qp.threeQuarters) k ∗ R ∗ K))
    (entails_of_eq (by ac_rfl)) fun hb => ?_
  refine pure_have
    (monoNat_auth_agree (Extra := Extra) γ.owner (.own Qp.quarter) (.own Qp.threeQuarters) o k)
    (R := iprop(ptsTo32 l (.own 1) (BitVec.ofNat 32 n) ∗
      ptsTo32 (l + 4#64) (.own 1) (BitVec.ofNat 32 o) ∗
      setAuth γ.wait (fun j => o ≤ j ∧ j < n) ∗
      natAuth γ.permits ticketMaxWaiters ∗
      natFrag γ.permits (n - o) ∗
      ▷ ticketLockDisj γ o R ∗
      codeWord (relPc + 4#64) 0x88dffc62#32 ∗ erasedTrace ∗ C ∗ erasedTrace ∗
      I ∗ regsOwnAt tid rb1 ∗ exclMonAt tid r ∗ R ∗ K))
    (entails_of_eq (by ac_rfl)) fun hok => ?_
  subst hok
  refine wpOneStepModeStop_mode_run_of_tot
    (wpOneStep_ldar32 (word := 0x88dffc62#32) (rn := .gpr 3#5) (rt := .gpr 2#5)
      (v := BitVec.ofNat 32 o) (dq := .own 1) (rb := rb1)
      (mod4_add halign (by decide)) (by decide) (by decide) hx3 (mod4_add hl (by decide)))
    (R := iprop(ptsTo32 l (.own 1) (BitVec.ofNat 32 n) ∗
      setAuth γ.wait (fun j => o ≤ j ∧ j < n) ∗
      monoNatAuth γ.owner (.own Qp.quarter) o ∗
      natAuth γ.permits ticketMaxWaiters ∗
      natFrag γ.permits (n - o) ∗
      ▷ ticketLockDisj γ o R ∗ C ∗ erasedTrace ∗
      I ∗ exclMonAt tid r ∗ monoNatAuth γ.owner (.own Qp.threeQuarters) o ∗ R ∗ K))
    (entails_of_eq (by ac_rfl)) ?_
  rw [threadContOf_runnable, writeReg_w32_x2]
  let rb2 : MachineRegs := { rb1 with x2 := (BitVec.ofNat 32 o).zeroExtend 64 }
  refine sep_step (ticketLockCore_pack (Extra := Extra) γ l o n hb)
    (R := iprop(▷ ticketLockDisj γ o R ∗ regsOwnAt tid rb2 ∗ C ∗ erasedTrace ∗
      I ∗ exclMonAt tid r ∗ monoNatAuth γ.owner (.own Qp.threeQuarters) o ∗ R ∗ K))
    (entails_of_eq (by ac_rfl)) ?_
  refine sep_step (ticketLockInv_pack_later (Extra := Extra) γ l R o n)
    (R := iprop(regsOwnAt tid rb2 ∗ C ∗ erasedTrace ∗
      I ∗ exclMonAt tid r ∗ monoNatAuth γ.owner (.own Qp.threeQuarters) o ∗ R ∗ K))
    (entails_of_eq (by ac_rfl)) ?_
  refine Entails.trans ?_ AtomSep.MtIris.fupd_intro
  refine sep_mono_r ?_
  refine wpModeStop_congr_pc (by bv_omega : relPc + 4#64 + 4#64 = relPc + 8#64) ?_
  -- +8: add w2, w2, #1
  refine prep_step (pc := relPc) (ws := ticketLockReleaseWords) 2 rfl
    (by bv_omega : relPc + 8#64 = relPc + BitVec.ofNat 64 (4 * 2))
    (R := iprop(regsOwnAt tid rb2 ∗ I ∗ exclMonAt tid r ∗
      monoNatAuth γ.owner (.own Qp.threeQuarters) o ∗ R ∗ K))
    (entails_of_eq (by dsimp only [C]; ac_rfl)) ?_
  refine wpModeStop_step_run
    (wpOneStep_evalPureWord (mod4_add halign (by decide))
      (eval_add_w2_w2_1 (relPc + 8#64) rb2 (BitVec.ofNat 32 o) rfl))
    (R := iprop(C ∗ erasedTrace ∗ I ∗ exclMonAt tid r ∗
      monoNatAuth γ.owner (.own Qp.threeQuarters) o ∗ R ∗ K))
    (entails_of_eq (by dsimp only [C]; ac_rfl)) ?_
  rw [ofNat32_add_one]
  refine wpModeStop_congr_pc (by bv_omega : relPc + 8#64 + 4#64 = relPc + 12#64) ?_
  -- +12: stlr w2, [x3] (advances `owner` from `o` to `o + 1`, deletes `o` from `wait`, deposits `R`)
  let rb3 : MachineRegs := { rb2 with x2 := (BitVec.ofNat 32 (o + 1)).zeroExtend 64 }
  refine prep_step (pc := relPc) (ws := ticketLockReleaseWords) 3 rfl
    (by bv_omega : relPc + 12#64 = relPc + BitVec.ofNat 64 (4 * 3))
    (R := iprop(regsOwnAt tid rb3 ∗ I ∗ exclMonAt tid r ∗
      monoNatAuth γ.owner (.own Qp.threeQuarters) o ∗ R ∗ K))
    (entails_of_eq (by dsimp only [C]; ac_rfl)) ?_
  refine wpModeStop_step_inv hsub
    (R := iprop(codeWord (relPc + 12#64) 0x889ffc62#32 ∗ erasedTrace ∗ C ∗ erasedTrace ∗
      regsOwnAt tid rb3 ∗ exclMonAt tid r ∗
      monoNatAuth γ.owner (.own Qp.threeQuarters) o ∗ R ∗ K))
    (entails_of_eq (by dsimp only [C, I]; ac_rfl)) ?_
  refine sep_step (ticketLockInv_unpack_later γ l R) .rfl ?_
  refine exists_step .rfl fun o' => ?_
  refine exists_step .rfl fun n' => ?_
  refine wpOneStepModeStop_timeless_step (A := ticketLockCore (Extra := Extra) γ l o' n')
    sep_assoc.mp ?_
  unfold ticketLockCore
  refine pure_elim_step (φ := o' ≤ n' ∧ n' - o' < 2 ^ 32)
    (R := iprop(ptsTo32 l (.own 1) (BitVec.ofNat 32 n') ∗
      ptsTo32 (l + 4#64) (.own 1) (BitVec.ofNat 32 o') ∗
      setAuth γ.wait (fun j => o' ≤ j ∧ j < n') ∗
      monoNatAuth γ.owner (.own Qp.quarter) o' ∗
      natAuth γ.permits ticketMaxWaiters ∗
      natFrag γ.permits (n' - o') ∗
      ▷ ticketLockDisj γ o' R ∗
      codeWord (relPc + 12#64) 0x889ffc62#32 ∗ erasedTrace ∗ C ∗ erasedTrace ∗
      regsOwnAt tid rb3 ∗ exclMonAt tid r ∗
      monoNatAuth γ.owner (.own Qp.threeQuarters) o ∗ R ∗ K))
    (entails_of_eq (by ac_rfl)) fun hb' => ?_
  refine pure_have
    (monoNat_auth_agree (Extra := Extra) γ.owner (.own Qp.quarter) (.own Qp.threeQuarters) o' o)
    (R := iprop(ptsTo32 l (.own 1) (BitVec.ofNat 32 n') ∗
      ptsTo32 (l + 4#64) (.own 1) (BitVec.ofNat 32 o') ∗
      setAuth γ.wait (fun j => o' ≤ j ∧ j < n') ∗
      natAuth γ.permits ticketMaxWaiters ∗
      natFrag γ.permits (n' - o') ∗
      ▷ ticketLockDisj γ o' R ∗
      codeWord (relPc + 12#64) 0x889ffc62#32 ∗ erasedTrace ∗ C ∗ erasedTrace ∗
      regsOwnAt tid rb3 ∗ exclMonAt tid r ∗ R ∗ K))
    (entails_of_eq (by ac_rfl)) fun hoo' => ?_
  subst hoo'
  unfold ticketLockDisj
  refine sep_step later_or.mp
    (R := iprop(ptsTo32 l (.own 1) (BitVec.ofNat 32 n') ∗
      ptsTo32 (l + 4#64) (.own 1) (BitVec.ofNat 32 o') ∗
      setAuth γ.wait (fun j => o' ≤ j ∧ j < n') ∗
      monoNatAuth γ.owner (.own Qp.quarter) o' ∗
      natAuth γ.permits ticketMaxWaiters ∗
      natFrag γ.permits (n' - o') ∗
      codeWord (relPc + 12#64) 0x889ffc62#32 ∗ erasedTrace ∗ C ∗ erasedTrace ∗
      regsOwnAt tid rb3 ∗ exclMonAt tid r ∗
      monoNatAuth γ.owner (.own Qp.threeQuarters) o' ∗ R ∗ K))
    (entails_of_eq (by ac_rfl)) ?_
  refine or_elim_step .rfl ?_ ?_
  · refine sep_step later_sep.mp .rfl ?_
    refine wpOneStepModeStop_timeless_step
      (A := monoNatAuth (Extra := Extra) γ.owner (.own Qp.threeQuarters) o')
      (R := iprop(▷ R ∗ ptsTo32 l (.own 1) (BitVec.ofNat 32 n') ∗
        ptsTo32 (l + 4#64) (.own 1) (BitVec.ofNat 32 o') ∗
        setAuth γ.wait (fun j => o' ≤ j ∧ j < n') ∗
        monoNatAuth γ.owner (.own Qp.quarter) o' ∗
        natAuth γ.permits ticketMaxWaiters ∗
        natFrag γ.permits (n' - o') ∗
        codeWord (relPc + 12#64) 0x889ffc62#32 ∗ erasedTrace ∗ C ∗ erasedTrace ∗
        regsOwnAt tid rb3 ∗ exclMonAt tid r ∗
        monoNatAuth γ.owner (.own Qp.threeQuarters) o' ∗ R ∗ K))
      (entails_of_eq (by ac_rfl)) ?_
    refine pure_have
      (monoNat_auth_valid_2 (Extra := Extra) γ.owner
        (.own Qp.threeQuarters) (.own Qp.threeQuarters) o' o')
      (R := iprop(▷ R ∗ ptsTo32 l (.own 1) (BitVec.ofNat 32 n') ∗
        ptsTo32 (l + 4#64) (.own 1) (BitVec.ofNat 32 o') ∗
        setAuth γ.wait (fun j => o' ≤ j ∧ j < n') ∗
        monoNatAuth γ.owner (.own Qp.quarter) o' ∗
        natAuth γ.permits ticketMaxWaiters ∗
        natFrag γ.permits (n' - o') ∗
        codeWord (relPc + 12#64) 0x889ffc62#32 ∗ erasedTrace ∗ C ∗ erasedTrace ∗
        regsOwnAt tid rb3 ∗ exclMonAt tid r ∗ R ∗ K))
      (entails_of_eq (by ac_rfl)) fun hv => ?_
    exact False.elim (dfrac_threeQuarters_op_invalid hv.1)
  · refine wpOneStepModeStop_timeless_step (A := setElem (Extra := Extra) γ.wait o') .rfl ?_
    refine pure_have (setAuth_elem_mem (Extra := Extra) γ.wait (fun j => o' ≤ j ∧ j < n') o')
      (R := iprop(ptsTo32 l (.own 1) (BitVec.ofNat 32 n') ∗
        ptsTo32 (l + 4#64) (.own 1) (BitVec.ofNat 32 o') ∗
        monoNatAuth γ.owner (.own Qp.quarter) o' ∗
        natAuth γ.permits ticketMaxWaiters ∗
        natFrag γ.permits (n' - o') ∗
        codeWord (relPc + 12#64) 0x889ffc62#32 ∗ erasedTrace ∗ C ∗ erasedTrace ∗
        regsOwnAt tid rb3 ∗ exclMonAt tid r ∗
        monoNatAuth γ.owner (.own Qp.threeQuarters) o' ∗ R ∗ K))
      (entails_of_eq (by ac_rfl)) fun hom => ?_
    refine wpOneStepModeStop_mode_run_of_tot
      (wpOneStep_stlr32 (word := 0x889ffc62#32) (rn := .gpr 3#5) (rt := .gpr 2#5)
        (old := BitVec.ofNat 32 o') (rb := rb3) (r := r)
        (mod4_add halign (by decide)) (by decide) (by decide) hx3 (mod4_add hl (by decide)))
      (R := iprop(ptsTo32 l (.own 1) (BitVec.ofNat 32 n') ∗
        setAuth γ.wait (fun j => o' ≤ j ∧ j < n') ∗ setElem γ.wait o' ∗
        monoNatAuth γ.owner (.own Qp.quarter) o' ∗
        natAuth γ.permits ticketMaxWaiters ∗
        natFrag γ.permits (n' - o') ∗ C ∗ erasedTrace ∗
        monoNatAuth γ.owner (.own Qp.threeQuarters) o' ∗ R ∗ K))
      (entails_of_eq (by ac_rfl)) ?_
    rw [threadContOf_runnable]
    have hw2 : (rb3.readReg64 (.gpr 2#5)).truncate 32 = BitVec.ofNat 32 (o' + 1) :=
      trunc_zext_32 _
    rw [hw2]
    refine fupd_bupd_step (setAuth_delete (Extra := Extra) γ.wait (fun j => o' ≤ j ∧ j < n') o')
      (R := iprop(regsOwnAt tid rb3 ∗ ptsTo32 (l + 4#64) (.own 1) (BitVec.ofNat 32 (o' + 1)) ∗
        exclMonAt tid none ∗ ptsTo32 l (.own 1) (BitVec.ofNat 32 n') ∗
        monoNatAuth γ.owner (.own Qp.quarter) o' ∗
        natAuth γ.permits ticketMaxWaiters ∗
        natFrag γ.permits (n' - o') ∗ C ∗ erasedTrace ∗
        monoNatAuth γ.owner (.own Qp.threeQuarters) o' ∗ R ∗ K))
      (entails_of_eq (by ac_rfl)) ?_
    rw [setAuth_congr (Extra := Extra) γ.wait (S2 := fun j => o' + 1 ≤ j ∧ j < n')
      (fun x => by constructor <;> intro h <;> omega)]
    refine fupd_bupd_step
      (monoNat_update_2 (Extra := Extra) γ.owner dfrac_quarter_op_threeQuarters (Nat.le_succ o'))
      (R := iprop(setAuth γ.wait (fun j => o' + 1 ≤ j ∧ j < n') ∗
        regsOwnAt tid rb3 ∗ ptsTo32 (l + 4#64) (.own 1) (BitVec.ofNat 32 (o' + 1)) ∗
        exclMonAt tid none ∗ ptsTo32 l (.own 1) (BitVec.ofNat 32 n') ∗
        natAuth γ.permits ticketMaxWaiters ∗
        natFrag γ.permits (n' - o') ∗ C ∗ erasedTrace ∗ R ∗ K))
      (entails_of_eq (by ac_rfl)) ?_
    refine sep_step (monoNat_lb_get (Extra := Extra) γ.owner (.own Qp.quarter) (o' + 1))
      (R := iprop(monoNatAuth γ.owner (.own Qp.threeQuarters) (o' + 1) ∗
        setAuth γ.wait (fun j => o' + 1 ≤ j ∧ j < n') ∗
        regsOwnAt tid rb3 ∗ ptsTo32 (l + 4#64) (.own 1) (BitVec.ofNat 32 (o' + 1)) ∗
        exclMonAt tid none ∗ ptsTo32 l (.own 1) (BitVec.ofNat 32 n') ∗
        natAuth γ.permits ticketMaxWaiters ∗
        natFrag γ.permits (n' - o') ∗ C ∗ erasedTrace ∗ R ∗ K))
      (entails_of_eq (by ac_rfl)) ?_
    have hnsplit : n' - o' = (n' - (o' + 1)) + 1 := by omega
    rw [hnsplit]
    refine sep_step (natFrag_split (Extra := Extra) γ.permits (n' - (o' + 1)) 1)
      (R := iprop(monoNatAuth γ.owner (.own Qp.quarter) (o' + 1) ∗ monoNatLb γ.owner (o' + 1) ∗
        monoNatAuth γ.owner (.own Qp.threeQuarters) (o' + 1) ∗
        setAuth γ.wait (fun j => o' + 1 ≤ j ∧ j < n') ∗
        regsOwnAt tid rb3 ∗ ptsTo32 (l + 4#64) (.own 1) (BitVec.ofNat 32 (o' + 1)) ∗
        exclMonAt tid none ∗ ptsTo32 l (.own 1) (BitVec.ofNat 32 n') ∗
        natAuth γ.permits ticketMaxWaiters ∗ C ∗ erasedTrace ∗ R ∗ K))
      (entails_of_eq (by ac_rfl)) ?_
    have hb'' : o' + 1 ≤ n' ∧ n' - (o' + 1) < 2 ^ 32 := by omega
    refine sep_step (ticketLockCore_pack (Extra := Extra) γ l (o' + 1) n' hb'')
      (R := iprop(R ∗ monoNatAuth γ.owner (.own Qp.threeQuarters) (o' + 1) ∗
        natFrag γ.permits 1 ∗ monoNatLb γ.owner (o' + 1) ∗
        regsOwnAt tid rb3 ∗ exclMonAt tid none ∗ C ∗ erasedTrace ∗ K))
      (entails_of_eq (by ac_rfl)) ?_
    refine sep_step ((ticketLockDisj_left (Extra := Extra) γ (o' + 1) R).trans later_intro)
      (R := iprop(ticketLockCore γ l (o' + 1) n' ∗
        natFrag γ.permits 1 ∗ monoNatLb γ.owner (o' + 1) ∗
        regsOwnAt tid rb3 ∗ exclMonAt tid none ∗ C ∗ erasedTrace ∗ K))
      (entails_of_eq (by ac_rfl)) ?_
    refine sep_step (ticketLockInv_pack_later (Extra := Extra) γ l R (o' + 1) n')
      (R := iprop(natFrag γ.permits 1 ∗ monoNatLb γ.owner (o' + 1) ∗
        regsOwnAt tid rb3 ∗ exclMonAt tid none ∗ C ∗ erasedTrace ∗ K))
      (entails_of_eq (by ac_rfl)) ?_
    refine Entails.trans ?_ AtomSep.MtIris.fupd_intro
    refine sep_mono_r ?_
    refine wpModeStop_congr_pc (by bv_omega : relPc + 12#64 + 4#64 = relPc + 16#64) ?_
    -- +16: ret
    refine prep_step (pc := relPc) (ws := ticketLockReleaseWords) 4 rfl
      (by bv_omega : relPc + 16#64 = relPc + BitVec.ofNat 64 (4 * 4))
      (R := iprop(natFrag γ.permits 1 ∗ monoNatLb γ.owner (o' + 1) ∗
        regsOwnAt tid rb3 ∗ exclMonAt tid none ∗ K))
      (entails_of_eq (by dsimp only [C]; ac_rfl)) ?_
    refine wpModeStop_step_run
      (wpOneStep_evalPureWord (word := 0xd65f03c0#32)
        (rb := rb3) (pc' := rb.x30) (rb' := rb3)
        (mod4_add halign (by decide)) rfl)
      (R := iprop(C ∗ erasedTrace ∗ natFrag γ.permits 1 ∗ monoNatLb γ.owner (o' + 1) ∗
        exclMonAt tid none ∗ K))
      (entails_of_eq (by dsimp only [C]; ac_rfl)) ?_
    have hp : PreservesCalleeRegs rb rb3 := PreservesCalleeRegs.refl rb
    dsimp only [K]
    unfold ticketPermit servedAtLeast
    refine forall_step rb3
      (R := iprop(regsOwnAt tid rb3 ∗ exclMonAt tid none ∗
        natFrag γ.permits 1 ∗ monoNatLb γ.owner (o' + 1) ∗ C ∗ erasedTrace))
      (entails_of_eq (by dsimp only [C]; ac_rfl)) ?_
    refine wand_pure_step hp .rfl ?_
    refine wand_step .rfl ?_
    refine wand_step .rfl ?_
    refine wand_step .rfl ?_
    refine wand_step .rfl ?_
    exact sep_elim_left

/-! ## 5. `IsLock` Instance & Bare `MtWpUnified` Corollaries -/

/-- Verified `IsLock` instance for the wraparound-safe AArch64 LSE ticket lock on native Slot-13
    `ExclMonUR` (`exclMonAt`). -/
def ticketLock_isLock : IsLock (Extra := Extra) TicketHandle where
  isLock := isTicketLock
  locked := ticketLockedAny
  permit := fun γ => ticketPermit γ 1
  isLock_persistent := inferInstance
  locked_timeless := inferInstance
  locked_exclusive := ticketLockedAny_exclusive
  acquireWords := ticketLockAcquireWords
  releaseWords := ticketLockReleaseWords
  acquire_spec := fun {prog stop tid N E γ l acqPc R rb r} _ halign hsub hx0 => by
    refine Entails.trans ?_
      (ticketLock_acquire (γ := γ) (R := R) (r := r) halign hsub hx0)
    refine sep_mono_r (sep_mono_r (sep_mono_r (sep_mono_r (sep_mono_r (sep_mono_r ?_)))))
    refine forall_intro fun k => forall_intro fun rb' => ?_
    refine wand_pure_intro_r fun hp => ?_
    refine wand_intro_r (wand_intro_r (wand_intro_r (wand_intro_r (wand_intro_r ?_))))
    let K : MtIPropFor Extra :=
      iprop(∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
        regsOwnAt tid rb' -∗ exclMonAt tid none -∗ ticketLockedAny γ -∗ R -∗
        wpStop prog stop tid E rb.x30)
    have hpack : ticketLocked (Extra := Extra) γ k ⊢ ticketLockedAny γ :=
      exists_intro (Ψ := fun k => ticketLocked γ k) k
    refine sep_step hpack
      (R := iprop(K ∗ regsOwnAt tid rb' ∗ exclMonAt tid none ∗ servedAtLeast γ k ∗ R))
      (entails_of_eq (by dsimp only [K]; ac_rfl)) ?_
    dsimp only [K]
    refine forall_step rb'
      (R := iprop(regsOwnAt tid rb' ∗ exclMonAt tid none ∗ ticketLockedAny γ ∗ R ∗
        servedAtLeast γ k))
      (entails_of_eq (by ac_rfl)) ?_
    refine wand_pure_step hp .rfl ?_
    refine wand_step .rfl ?_
    refine wand_step .rfl ?_
    refine wand_step .rfl ?_
    refine wand_step .rfl ?_
    exact sep_elim_left
  release_spec := fun {m prog stop tid N E γ l relPc R rb r} _ halign hsub hx0 => by
    let K : MtIPropFor Extra :=
      iprop(∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
        regsOwnAt tid rb' -∗ exclMonAt tid none -∗ ticketPermit γ 1 -∗
        wpModeStop m prog stop tid E rb.x30)
    unfold ticketLockedAny
    refine exists_step
      (R := iprop(codeWords relPc ticketLockReleaseWords ∗ isTicketLock N γ l R ∗ erasedTrace ∗
        regsOwnAt tid rb ∗ exclMonAt tid r ∗ R ∗ K))
      (entails_of_eq (by dsimp only [K]; ac_rfl)) fun k => ?_
    refine (entails_of_eq (by ac_rfl) : _ ⊢
      iprop(codeWords relPc ticketLockReleaseWords ∗ isTicketLock N γ l R ∗ erasedTrace ∗
            regsOwnAt tid rb ∗ exclMonAt tid r ∗ ticketLocked γ k ∗ R ∗ K)).trans ?_
    refine Entails.trans ?_
      (ticketLock_release (m := m) (γ := γ) (k := k) (R := R) (r := r) halign hsub hx0)
    refine sep_mono_r (sep_mono_r (sep_mono_r (sep_mono_r (sep_mono_r (sep_mono_r (sep_mono_r ?_))))))
    refine forall_intro fun rb' => ?_
    refine wand_pure_intro_r fun hp => ?_
    refine wand_intro_r (wand_intro_r (wand_intro_r (wand_intro_r ?_)))
    dsimp only [K]
    refine forall_step rb'
      (R := iprop(regsOwnAt tid rb' ∗ exclMonAt tid none ∗ ticketPermit γ 1 ∗
        servedAtLeast γ (k + 1)))
      (entails_of_eq (by ac_rfl)) ?_
    refine wand_pure_step hp .rfl ?_
    refine wand_step .rfl ?_
    refine wand_step .rfl ?_
    refine wand_step .rfl ?_
    exact sep_elim_left

@[simp] theorem ticketLock_isLock_isLock :
    (ticketLock_isLock (Extra := Extra)).isLock = isTicketLock := by rfl
@[simp] theorem ticketLock_isLock_locked :
    (ticketLock_isLock (Extra := Extra)).locked = ticketLockedAny := by rfl
@[simp] theorem ticketLock_isLock_permit (γ : TicketHandle) :
    (ticketLock_isLock (Extra := Extra)).permit γ = ticketPermit γ 1 := by rfl
@[simp] theorem ticketLock_isLock_acquireWords :
    (ticketLock_isLock (Extra := Extra)).acquireWords = ticketLockAcquireWords := by rfl
@[simp] theorem ticketLock_isLock_releaseWords :
    (ticketLock_isLock (Extra := Extra)).releaseWords = ticketLockReleaseWords := by rfl

/-- Direct bare `MtWpUnified.wp` ticket-indexed `acquire` corollary. -/
theorem ticketLock_acquire_wp {prog : Arm64.Program}
    {Φ : TermOutcome → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {γ : TicketHandle}
    {l acqPc : BitVec 64} {R : MtIPropFor Extra} {rb : MachineRegs} {r : ExclRes}
    (halign : acqPc.toNat % 4 = 0) (hsub : N.mask ⊆ E) (hx0 : rb.x0 = l) :
    iprop(codeWords acqPc ticketLockAcquireWords ∗ isTicketLock N γ l R ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗ ticketPermit γ 1 ∗
          (∀ (k : Nat) (rb' : MachineRegs), ⌜PreservesCalleeRegs rb rb'⌝ -∗
            regsOwnAt tid rb' -∗ exclMonAt tid none -∗ ticketLocked γ k -∗
            servedAtLeast γ k -∗ R -∗
            wp prog Φ tid E rb.x30)) ⊢
      wp prog Φ tid E acqPc := by
  simpa only [wp_eq, wpGen_eq] using
    ticketLock_acquire (Extra := Extra) (prog := prog)
      (stop := termStop (fun _ t tr => Φ t tr)) (γ := γ) (R := R) (r := r) halign hsub hx0

/-- Direct bare `MtWpUnified.wpMode` ticket-indexed `release` corollary (`.tot` and `.div`). -/
theorem ticketLock_release_wpMode {m : WpMode} {prog : Arm64.Program}
    {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {γ : TicketHandle} {k : Nat}
    {l relPc : BitVec 64} {R : MtIPropFor Extra} {rb : MachineRegs} {r : ExclRes}
    (halign : relPc.toNat % 4 = 0) (hsub : N.mask ⊆ E) (hx0 : rb.x0 = l) :
    iprop(codeWords relPc ticketLockReleaseWords ∗ isTicketLock N γ l R ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗ ticketLocked γ k ∗ R ∗
          (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
            regsOwnAt tid rb' -∗ exclMonAt tid none -∗ ticketPermit γ 1 -∗
            servedAtLeast γ (k + 1) -∗
            wpMode m prog Φ_exit tid E rb.x30)) ⊢
      wpMode m prog Φ_exit tid E relPc := by
  cases m with
  | tot =>
    simp only [wpMode_tot, twpGen_eq, ← wpModeStop_tot]
    exact ticketLock_release (Extra := Extra) (m := .tot) (prog := prog)
      (stop := termStop Φ_exit) (γ := γ) (k := k) (R := R) (r := r) halign hsub hx0
  | div =>
    simp only [wpMode_div, wpGen_eq, ← wpModeStop_div]
    exact ticketLock_release (Extra := Extra) (m := .div) (prog := prog)
      (stop := termStop Φ_exit) (γ := γ) (k := k) (R := R) (r := r) halign hsub hx0

end TicketLockProofs

end ProofLib.Arm64.Concurrent.Lib
