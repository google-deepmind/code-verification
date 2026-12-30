/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Core.MtWorld
public import ProofLib.Arm64.Core.MtInvariants
public import ProofLib.Arm64.Core.MtWpUnified
public import ProofLib.Arm64.Concurrent.Lib.Steps
public import ProofLib.Arm64.Concurrent.Lib.SpinLock
import ProofLib.Arm64.Concurrent.Lib.SyscallSteps
import ProofLib.Arm64.Concurrent.Lib.SpscRing

/-!
# Blocking AArch64 Futex Condition Variable (`FutexCondvar`)

Zero-TCB (`Role::Proof`) Iris verification of a classic Linux/POSIX blocking
AArch64 condition variable built over `FUTEX_WAIT_PRIVATE` / `FUTEX_WAKE_PRIVATE`,
polymorphic over:
- arbitrary extra ghost cameras `{Extra : Nat → Iris.GFunctor}` (zero extra
  cameras required by the condition variable itself),
- any abstract lock implementation `L : IsLock Handle` (including `llscSpinLock`,
  `lseSpinLock`, `ticketLock_isLock`, and `futexMutex_isLock`), and
- arbitrary (possibly non-timeless) lock invariants `R : MtIPropFor Extra`.

## Memory Layout & Invariant

A condition variable is a single 4-byte-aligned 32-bit generation counter at
`cv : BitVec 64` (`cv.toNat % 4 = 0`, `cv.toNat + 4 ≤ USER_VA_LIMIT`).
Its invariant `isCondvar N cv` owns the counter word exclusively:
`⌜cv.toNat % 4 = 0 ∧ cv.toNat + 4 ≤ USER_VA_LIMIT⌝ ∗ inv N.mask (∃ v, ptsTo32 cv (.own 1) v)`.

## Operations

- `condvarNewWords` (`condvar_new`, any `WpMode`): `STLR WZR, [X0]; RET`.
- `condvarSignalWords` (`condvar_signal`, any `WpMode`): atomically increments the
  generation counter with `LDADDAL W1, WZR, [X0]` and wakes up to `1` waiter via
  `FUTEX_WAKE_PRIVATE(cv, 1)`. Preserves `PreservesCalleeRegs`.
- `condvarBroadcastWords` (`condvar_broadcast`, any `WpMode`): atomically increments
  the generation counter with `LDADDAL W1, WZR, [X0]` and wakes up to `0x7fffffff`
  (`INT_MAX`) waiters via `FUTEX_WAKE_PRIVATE(cv, 0x7fffffff)`. Preserves
  `PreservesCalleeRegs`.
- `condvarWaitWords` (`condvar_wait`, `condvar_wait_later`, `condvar_wait_frame`,
  `condvar_wait_loop`, `.div` mode): full AAPCS64 non-leaf routine (`X0 = cv`,
  `X1 = lockAddr`, `X2 = relPc`, `X3 = acqPc`) using a 48-byte stack frame
  (`condvarWaitFrame rb.sp`) to preserve full `PreservesCalleeRegs`. Loads the
  generation counter with `LDAR`, invokes `L.release` via `BLR`, sleeps via
  `FUTEX_WAIT_PRIVATE(cv, seq, NULL)`, and reacquires `L.acquire` via `BLR`.
  Because the condition-variable and lock invariants are never opened
  simultaneously, their namespaces need not be disjoint (`N.mask ⊆ E` and
  `Nlock.mask ⊆ E` suffice).
-/

open Iris.BI
open AtomSep
open AtomSep.MtIris

namespace ProofLib.Arm64.Concurrent.Lib

local instance {Extra : Nat → Iris.GFunctor} :
    Std.Associative (BIBase.sep (PROP := MtIPropFor Extra)) where
  assoc _ _ _ := sep_assoc.to_eq

local instance {Extra : Nat → Iris.GFunctor} :
    Std.Commutative (BIBase.sep (PROP := MtIPropFor Extra)) where
  comm _ _ := sep_comm.to_eq

-- ============================================================================
-- Section 1: AArch64 Machine-Code Word Sequences
-- ============================================================================

/-- `condvar_new(x0 = cv)`: initializes `*cv := 0` with `STLR` and returns.
```
  0x00: STLR WZR, [X0]   ; 0x889ffc1f
  0x04: RET              ; 0xd65f03c0
``` -/
@[expose] public def condvarNewWords : List (BitVec 32) :=
  [ 0x889ffc1f#32  -- stlr wzr, [x0]
  , 0xd65f03c0#32  -- ret
  ]

/-- `condvar_signal(x0 = cv)`: atomically increments `*cv` via `LDADDAL` and wakes
up to `1` waiter via `FUTEX_WAKE_PRIVATE(cv, 1)`. Preserves `PreservesCalleeRegs`.
```
  0x00: MOVZ    W1, #1             ; 0x52800021
  0x04: LDADDAL W1, WZR, [X0]      ; 0xb8e1001f
  0x08: MOVZ    W1, #129           ; 0x52801021  (FUTEX_WAKE_PRIVATE)
  0x0c: MOVZ    W2, #1             ; 0x52800022
  0x10: MOVZ    X3, #0             ; 0xd2800003
  0x14: MOVZ    X8, #98            ; 0xd2800c48  (SYS_FUTEX)
  0x18: SVC     #0                 ; 0xd4000001
  0x1c: RET                        ; 0xd65f03c0
``` -/
@[expose] public def condvarSignalWords : List (BitVec 32) :=
  [ 0x52800021#32  -- movz w1, #1
  , 0xb8e1001f#32  -- ldaddal w1, wzr, [x0]
  , 0x52801021#32  -- movz w1, #129 (FUTEX_WAKE_PRIVATE)
  , 0x52800022#32  -- movz w2, #1
  , 0xd2800003#32  -- movz x3, #0
  , 0xd2800c48#32  -- movz x8, #98 (SYS_FUTEX)
  , svc0WordU      -- svc #0
  , 0xd65f03c0#32  -- ret
  ]

/-- `condvar_broadcast(x0 = cv)`: atomically increments `*cv` via `LDADDAL` and
wakes up to `0x7fffffff` (`INT_MAX`) waiters via `FUTEX_WAKE_PRIVATE(cv, INT_MAX)`.
Preserves `PreservesCalleeRegs`.
```
  0x00: MOVZ    W1, #1             ; 0x52800021
  0x04: LDADDAL W1, WZR, [X0]      ; 0xb8e1001f
  0x08: MOVZ    W1, #129           ; 0x52801021  (FUTEX_WAKE_PRIVATE)
  0x0c: MOVZ    W2, #0xffff        ; 0x529fffe2
  0x10: MOVK    W2, #0x7fff, lsl 16; 0x72afffe2  (w2 = 0x7fffffff)
  0x14: MOVZ    X3, #0             ; 0xd2800003
  0x18: MOVZ    X8, #98            ; 0xd2800c48  (SYS_FUTEX)
  0x1c: SVC     #0                 ; 0xd4000001
  0x20: RET                        ; 0xd65f03c0
``` -/
@[expose] public def condvarBroadcastWords : List (BitVec 32) :=
  [ 0x52800021#32  -- movz w1, #1
  , 0xb8e1001f#32  -- ldaddal w1, wzr, [x0]
  , 0x52801021#32  -- movz w1, #129 (FUTEX_WAKE_PRIVATE)
  , 0x529fffe2#32  -- movz w2, #0xffff
  , 0x72afffe2#32  -- movk w2, #0x7fff, lsl #16 (w2 = 0x7fffffff)
  , 0xd2800003#32  -- movz x3, #0
  , 0xd2800c48#32  -- movz x8, #98 (SYS_FUTEX)
  , svc0WordU      -- svc #0
  , 0xd65f03c0#32  -- ret
  ]

/-- `condvar_wait(x0 = cv, x1 = lockAddr, x2 = relPc, x3 = acqPc)`:
polymorphic blocking wait routine using a 48-byte AAPCS64 stack frame
(`condvarWaitFrame sp`, saving `x19`–`x22` and `x30` at `[sp - 48 .. sp - 16]`)
to preserve full `PreservesCalleeRegs` across indirect calls (`BLR`) to `L.release`
and `L.acquire`. -/
@[expose] public def condvarWaitWords : List (BitVec 32) :=
  [ 0xd100c3ff#32  --  0: sub sp, sp, #48
  , 0x910003e9#32  --  1: add x9, sp, #0
  , 0xf9000133#32  --  2: str x19, [x9, #0]
  , 0xf9000534#32  --  3: str x20, [x9, #8]
  , 0xf9000935#32  --  4: str x21, [x9, #16]
  , 0xf9000d36#32  --  5: str x22, [x9, #24]
  , 0xf900113e#32  --  6: str x30, [x9, #32]
  , 0xaa0003f3#32  --  7: mov x19, x0
  , 0xaa0103f4#32  --  8: mov x20, x1
  , 0xaa0303f5#32  --  9: mov x21, x3
  , 0x88dffe76#32  -- 10: ldar w22, [x19]
  , 0xaa1403e0#32  -- 11: mov x0, x20
  , 0xd63f0040#32  -- 12: blr x2
  , 0xaa1303e0#32  -- 13: mov x0, x19
  , 0x52801001#32  -- 14: movz w1, #128 (FUTEX_WAIT_PRIVATE)
  , 0xaa1603e2#32  -- 15: mov x2, x22
  , 0xd2800003#32  -- 16: movz x3, #0
  , 0xd2800c48#32  -- 17: movz x8, #98 (SYS_FUTEX)
  , svc0WordU      -- 18: svc #0
  , 0xaa1403e0#32  -- 19: mov x0, x20
  , 0xd63f02a0#32  -- 20: blr x21
  , 0x910003e9#32  -- 21: add x9, sp, #0
  , 0xf9400133#32  -- 22: ldr x19, [x9, #0]
  , 0xf9400534#32  -- 23: ldr x20, [x9, #8]
  , 0xf9400935#32  -- 24: ldr x21, [x9, #16]
  , 0xf9400d36#32  -- 25: ldr x22, [x9, #24]
  , 0xf940113e#32  -- 26: ldr x30, [x9, #32]
  , 0x9100c3ff#32  -- 27: add sp, sp, #48
  , 0xd65f03c0#32  -- 28: ret
  ]

-- ============================================================================
-- Section 2: Invariant, Stack Frame, and Allocation
-- ============================================================================

section CondvarPreds
variable {Extra : Nat → Iris.GFunctor}

/-- Condition-variable invariant body: exclusive ownership of the 32-bit
generation counter word at `cv`. -/
public def condvarInv (cv : BitVec 64) : MtIPropFor Extra :=
  iprop(∃ v : BitVec 32, ptsTo32 cv (.own 1) v)

public instance instTimelessCondvarInv (cv : BitVec 64) :
    Timeless (condvarInv (Extra := Extra) cv) := by
  unfold condvarInv; infer_instance

/-- Persistent condition-variable knowledge at namespace `N` and 4-byte-aligned
user-VA address `cv` (bundling `mtCpuLse` for `LDADDAL`). Requires no extra ghost cameras. -/
public def isCondvar (N : AtomSep.MtIris.Namespace) (cv : BitVec 64) : MtIPropFor Extra :=
  iprop(⌜cv.toNat % 4 = 0 ∧ cv.toNat + 4 ≤ Arm64.USER_VA_LIMIT⌝ ∗ mtCpuLse ∗
        inv N.mask (condvarInv cv))

public instance instPersistentIsCondvar (N : AtomSep.MtIris.Namespace) (cv : BitVec 64) :
    Persistent (isCondvar (Extra := Extra) N cv) := by
  unfold isCondvar; infer_instance

/-- Caller-owned 5-slot (40-byte) spill region inside a 48-byte AAPCS64 stack
frame `[sp - 48 .. sp - 8]` used by `condvarWaitWords` to save and restore
`x19`, `x20`, `x21`, `x22`, and `x30`. -/
public def condvarWaitFrame (sp : BitVec 64) : MtIPropFor Extra :=
  iprop(∃ s0 s1 s2 s3 s4 : BitVec 64,
    ptsTo64 (sp - 48#64) (.own 1) s0 ∗
    ptsTo64 (sp - 40#64) (.own 1) s1 ∗
    ptsTo64 (sp - 32#64) (.own 1) s2 ∗
    ptsTo64 (sp - 24#64) (.own 1) s3 ∗
    ptsTo64 (sp - 16#64) (.own 1) s4)

public instance instTimelessCondvarWaitFrame (sp : BitVec 64) :
    Timeless (condvarWaitFrame (Extra := Extra) sp) := by
  unfold condvarWaitFrame; infer_instance

private theorem sep_ac {P Q : MtIPropFor Extra} (h : P = Q) : P ⊢ Q := h ▸ .rfl

private theorem pers_dup {P : MtIPropFor Extra} [Persistent P] : P ⊢ iprop(P ∗ P) :=
  (and_intro .rfl .rfl).trans
    (persistent_and_affinely_sep_left.1.trans (sep_mono affinely_elim .rfl))

private theorem sep_drop_l {P Q : MtIPropFor Extra} : iprop(P ∗ Q) ⊢ Q :=
  (sep_mono (affine (P := P)) .rfl).trans emp_sep.1

private theorem sep_drop_r {P Q : MtIPropFor Extra} : iprop(P ∗ Q) ⊢ P :=
  (sep_mono .rfl (affine (P := Q))).trans sep_emp.1

private theorem elim_pure_in {φ : Prop} {P R Q : MtIPropFor Extra}
    (hsplit : P ⊢ iprop(⌜φ⌝ ∗ R)) (h : φ → R ⊢ Q) : P ⊢ Q :=
  hsplit.trans (mtU_sep_pure_elim_l h)

private theorem elim_exists_in {α : Type} {Φ : α → MtIPropFor Extra}
    {P R Q : MtIPropFor Extra}
    (hsplit : P ⊢ iprop((∃ a : α, Φ a) ∗ R))
    (h : ∀ a : α, iprop(Φ a ∗ R) ⊢ Q) : P ⊢ Q :=
  hsplit.trans (sep_exists_right.1.trans (exists_elim h))

private def savedWaitSlots (sp v19 v20 v21 v22 v30 : BitVec 64) : MtIPropFor Extra :=
  iprop(ptsTo64 (sp - 48#64) (.own 1) v19 ∗
        ptsTo64 (sp - 40#64) (.own 1) v20 ∗
        ptsTo64 (sp - 32#64) (.own 1) v21 ∗
        ptsTo64 (sp - 24#64) (.own 1) v22 ∗
        ptsTo64 (sp - 16#64) (.own 1) v30)

private theorem elim_condvarWaitFrame {sp : BitVec 64} {R Q : MtIPropFor Extra}
    (h : ∀ s0 s1 s2 s3 s4 : BitVec 64,
      iprop(savedWaitSlots (Extra := Extra) sp s0 s1 s2 s3 s4 ∗ R) ⊢ Q) :
    iprop(condvarWaitFrame (Extra := Extra) sp ∗ R) ⊢ Q := by
  unfold condvarWaitFrame
  refine elim_exists_in .rfl fun s0 => elim_exists_in .rfl fun s1 =>
    elim_exists_in .rfl fun s2 => elim_exists_in .rfl fun s3 =>
    elim_exists_in .rfl fun s4 => ?_
  exact h s0 s1 s2 s3 s4

private theorem pack_condvarWaitFrame (sp s0 s1 s2 s3 s4 : BitVec 64) :
    savedWaitSlots (Extra := Extra) sp s0 s1 s2 s3 s4 ⊢ condvarWaitFrame (Extra := Extra) sp := by
  unfold savedWaitSlots condvarWaitFrame
  refine BIBase.Entails.trans ?_ (exists_intro (PROP := MtIPropFor Extra) s0)
  refine BIBase.Entails.trans ?_ (exists_intro (PROP := MtIPropFor Extra) s1)
  refine BIBase.Entails.trans ?_ (exists_intro (PROP := MtIPropFor Extra) s2)
  refine BIBase.Entails.trans ?_ (exists_intro (PROP := MtIPropFor Extra) s3)
  exact exists_intro (PROP := MtIPropFor Extra) (Ψ := fun x =>
    iprop(ptsTo64 (sp - 48#64) (.own 1) s0 ∗ ptsTo64 (sp - 40#64) (.own 1) s1 ∗
      ptsTo64 (sp - 32#64) (.own 1) s2 ∗ ptsTo64 (sp - 24#64) (.own 1) s3 ∗
      ptsTo64 (sp - 16#64) (.own 1) x)) s4

private theorem ptsTo64_of_pair32 (addr : BitVec 64) (w0 w1 : BitVec 32) :
    iprop(ptsTo32 (Extra := Extra) addr (.own 1) w0 ∗
          ptsTo32 (addr + 4#64) (.own 1) w1)
      ⊢ iprop(∃ v : BitVec 64, ptsTo64 (Extra := Extra) addr (.own 1) v) := by
  let v : BitVec 64 := (w1.zeroExtend 64 <<< 32) ||| w0.zeroExtend 64
  have hlo : v.truncate 32 = w0 := by
    apply BitVec.eq_of_getElem_eq; intro i hi; simp [v]
  have hhi : v.extractLsb' 32 32 = w1 := by
    apply BitVec.eq_of_getElem_eq; intro i hi
    have hlt : 32 + i < 64 := by omega
    have hge : ¬ (32 + i < 32) := by omega
    simp [v, hi, hlt, hge]
  have h := ptsTo64_of_ptsTo32 (Extra := Extra) addr (.own 1) v
  rw [hlo, hhi] at h
  exact h.trans (exists_intro v)

/-- Construct `condvarWaitFrame sp` from 10 adjacent 32-bit stack words at
`[sp - 48 .. sp - 12]` (requiring no direct import of `ptsTo64`). -/
public theorem condvarWaitFrame_of_ptsTo32 (sp : BitVec 64)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 : BitVec 32) :
    iprop(ptsTo32 (Extra := Extra) (sp - 48#64) (.own 1) w0 ∗
          ptsTo32 (sp - 44#64) (.own 1) w1 ∗
          ptsTo32 (sp - 40#64) (.own 1) w2 ∗
          ptsTo32 (sp - 36#64) (.own 1) w3 ∗
          ptsTo32 (sp - 32#64) (.own 1) w4 ∗
          ptsTo32 (sp - 28#64) (.own 1) w5 ∗
          ptsTo32 (sp - 24#64) (.own 1) w6 ∗
          ptsTo32 (sp - 20#64) (.own 1) w7 ∗
          ptsTo32 (sp - 16#64) (.own 1) w8 ∗
          ptsTo32 (sp - 12#64) (.own 1) w9)
      ⊢ condvarWaitFrame (Extra := Extra) sp := by
  have ha0 : sp - 48#64 + 4#64 = sp - 44#64 := by bv_omega
  have ha1 : sp - 40#64 + 4#64 = sp - 36#64 := by bv_omega
  have ha2 : sp - 32#64 + 4#64 = sp - 28#64 := by bv_omega
  have ha3 : sp - 24#64 + 4#64 = sp - 20#64 := by bv_omega
  have ha4 : sp - 16#64 + 4#64 = sp - 12#64 := by bv_omega
  have hp0 := ptsTo64_of_pair32 (Extra := Extra) (sp - 48#64) w0 w1
  have hp1 := ptsTo64_of_pair32 (Extra := Extra) (sp - 40#64) w2 w3
  have hp2 := ptsTo64_of_pair32 (Extra := Extra) (sp - 32#64) w4 w5
  have hp3 := ptsTo64_of_pair32 (Extra := Extra) (sp - 24#64) w6 w7
  have hp4 := ptsTo64_of_pair32 (Extra := Extra) (sp - 16#64) w8 w9
  rw [ha0] at hp0; rw [ha1] at hp1; rw [ha2] at hp2; rw [ha3] at hp3; rw [ha4] at hp4
  refine (sep_ac (by ac_rfl)).trans
    ((sep_mono hp0 (sep_mono hp1 (sep_mono hp2 (sep_mono hp3 hp4)))).trans ?_)
  refine elim_exists_in .rfl fun s0 => ?_
  refine elim_exists_in (sep_ac (Q := iprop((∃ v, ptsTo64 (sp - 40#64) (.own 1) v) ∗
    (ptsTo64 (sp - 48#64) (.own 1) s0 ∗ (∃ v, ptsTo64 (sp - 32#64) (.own 1) v) ∗
     (∃ v, ptsTo64 (sp - 24#64) (.own 1) v) ∗ (∃ v, ptsTo64 (sp - 16#64) (.own 1) v))))
    (by ac_rfl)) fun s1 => ?_
  refine elim_exists_in (sep_ac (Q := iprop((∃ v, ptsTo64 (sp - 32#64) (.own 1) v) ∗
    (ptsTo64 (sp - 48#64) (.own 1) s0 ∗ ptsTo64 (sp - 40#64) (.own 1) s1 ∗
     (∃ v, ptsTo64 (sp - 24#64) (.own 1) v) ∗ (∃ v, ptsTo64 (sp - 16#64) (.own 1) v))))
    (by ac_rfl)) fun s2 => ?_
  refine elim_exists_in (sep_ac (Q := iprop((∃ v, ptsTo64 (sp - 24#64) (.own 1) v) ∗
    (ptsTo64 (sp - 48#64) (.own 1) s0 ∗ ptsTo64 (sp - 40#64) (.own 1) s1 ∗
     ptsTo64 (sp - 32#64) (.own 1) s2 ∗ (∃ v, ptsTo64 (sp - 16#64) (.own 1) v))))
    (by ac_rfl)) fun s3 => ?_
  refine elim_exists_in (sep_ac (Q := iprop((∃ v, ptsTo64 (sp - 16#64) (.own 1) v) ∗
    (ptsTo64 (sp - 48#64) (.own 1) s0 ∗ ptsTo64 (sp - 40#64) (.own 1) s1 ∗
     ptsTo64 (sp - 32#64) (.own 1) s2 ∗ ptsTo64 (sp - 24#64) (.own 1) s3)))
    (by ac_rfl)) fun s4 => ?_
  exact (sep_ac (by dsimp only [savedWaitSlots]; ac_rfl)).trans
    (pack_condvarWaitFrame sp s0 s1 s2 s3 s4)

/-- View-shift allocating `isCondvar N cv` from `mtCpuLse` and exclusive ownership of any
4-byte-aligned user-VA word `ptsTo32 cv (.own 1) v`. -/
public theorem condvar_alloc (N : AtomSep.MtIris.Namespace) (E : CoPset) {cv : BitVec 64} {v : BitVec 32}
    (halign : cv.toNat % 4 = 0) (hva : cv.toNat + 4 ≤ Arm64.USER_VA_LIMIT) :
    iprop(mtCpuLse (Extra := Extra) ∗ ptsTo32 cv (.own 1) v) ⊢ |={E, E}=> isCondvar N cv := by
  have h1 : ptsTo32 (Extra := Extra) cv (.own 1) v ⊢ condvarInv cv := exists_intro v
  have h2 : iprop(condvarInv (Extra := Extra) cv) ⊢ |={E, E}=> inv N.mask (condvarInv cv) :=
    later_intro.trans (inv_alloc_ns N E (condvarInv cv))
  refine fupd_step (h1.trans h2) (R := iprop(mtCpuLse (Extra := Extra))) sep_comm.mp ?_
  refine Entails.trans ?_ fupd_intro
  unfold isCondvar
  exact (sep_ac (by ac_rfl)).trans (mtU_sep_pure_intro_l ⟨halign, hva⟩ .rfl)

/-- CPS helper allocating `isCondvar N cv` directly inside `wpModeStop` (any `m`). -/
public theorem condvar_alloc_wpMode {m : WpMode} {prog : Arm64.Program}
    {stop : Arm64.Process.MtState → List Arm64.Effect → Prop} {tid : Arm64.Process.Tid}
    {N : AtomSep.MtIris.Namespace} {E : CoPset} {pc cv : BitVec 64} {v : BitVec 32}
    {R : MtIPropFor Extra}
    (halign : cv.toNat % 4 = 0) (hva : cv.toNat + 4 ≤ Arm64.USER_VA_LIMIT)
    (hcont : iprop(isCondvar N cv ∗ R) ⊢ wpModeStop m prog stop tid E pc) :
    iprop(mtCpuLse (Extra := Extra) ∗ ptsTo32 cv (.own 1) v ∗ R) ⊢ wpModeStop m prog stop tid E pc :=
  wpModeStop_fupd_step (condvar_alloc N E halign hva) (sep_ac (by ac_rfl)) hcont

end CondvarPreds

-- ============================================================================
-- Section 3: Private Instruction-Stepping, Wake, and Wait-Phase Helpers
-- ============================================================================

section PrivateHelpers
variable {Extra : Nat → Iris.GFunctor}

private def PreservesX23to29 (a b : MachineRegs) : Prop :=
  b.x23 = a.x23 ∧ b.x24 = a.x24 ∧ b.x25 = a.x25 ∧ b.x26 = a.x26 ∧
  b.x27 = a.x27 ∧ b.x28 = a.x28 ∧ b.x29 = a.x29

private theorem PreservesX23to29.of_callee {a b : MachineRegs}
    (h : PreservesCalleeRegs a b) : PreservesX23to29 a b :=
  ⟨h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1,
   h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1⟩

private theorem PreservesX23to29.trans {a b c : MachineRegs}
    (h1 : PreservesX23to29 a b) (h2 : PreservesX23to29 b c) : PreservesX23to29 a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
   h2.2.2.2.1.trans h1.2.2.2.1, h2.2.2.2.2.1.trans h1.2.2.2.2.1,
   h2.2.2.2.2.2.1.trans h1.2.2.2.2.2.1, h2.2.2.2.2.2.2.trans h1.2.2.2.2.2.2⟩

private theorem mod4_add_nat {pc : BitVec 64} (h : pc.toNat % 4 = 0) (i : Nat) :
    (pc + BitVec.ofNat 64 (4 * i)).toNat % 4 = 0 := by
  have h4 : (BitVec.ofNat 64 (4 * i)).toNat % 4 = 0 := by simp [BitVec.toNat_ofNat]
  exact mod4_add h h4

private theorem codeWords_at {pc : BitVec 64} {ws : List (BitVec 32)} {w : BitVec 32}
    (i : Nat) (hget : ws[i]? = some w) :
    codeWords (Extra := Extra) pc ws ⊢ codeWord (pc + BitVec.ofNat 64 (4 * i)) w :=
  codeWords_lookup i hget rfl

private theorem wand_pure_elim {φ : Prop} {P : MtIPropFor Extra} (h : φ) :
    iprop(⌜φ⌝ -∗ P) ⊢ P :=
  (emp_sep.2.trans (sep_mono ((mtU_sep_pure_intro_l h .rfl).trans sep_drop_r) .rfl)).trans
    wand_elim_right

private theorem wpModeStop_pure_idx {m : WpMode} {prog : Arm64.Program}
    {stop : Arm64.Process.MtState → List Arm64.Effect → Prop} {tid : Arm64.Process.Tid}
    {E : CoPset} {pc pc' : BitVec 64} {ws : List (BitVec 32)} {w : BitVec 32}
    {rb rb' : MachineRegs} {F : MtIPropFor Extra}
    (i : Nat) (halign : pc.toNat % 4 = 0) (hget : ws[i]? = some w)
    (heval : evalPureWord? (pc + BitVec.ofNat 64 (4 * i)) w rb = some (pc', rb'))
    (hcont : iprop(codeWords pc ws ∗ erasedTrace ∗ regsOwnAt tid rb' ∗ F) ⊢
      wpModeStop m prog stop tid E pc') :
    iprop(codeWords pc ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗ F) ⊢
      wpModeStop m prog stop tid E (pc + BitVec.ofNat 64 (4 * i)) := by
  refine wpModeStop_step_run
    (R := iprop(codeWords pc ws ∗ erasedTrace ∗ F))
    (wpOneStep_evalPureWord (mod4_add_nat halign i) heval) ?_ ?_
  · refine (sep_mono pers_dup (sep_mono pers_dup .rfl)).trans ?_
    refine (sep_ac (Q := iprop((codeWords pc ws ∗ regsOwnAt tid rb ∗ erasedTrace) ∗
      codeWords pc ws ∗ erasedTrace ∗ F)) (by ac_rfl)).trans ?_
    exact sep_mono (sep_mono (codeWords_at i hget) .rfl) .rfl
  · exact (sep_ac (by ac_rfl)).trans hcont

private theorem wpStop_pure_idx_lc {prog : Arm64.Program}
    {stop : Arm64.Process.MtState → List Arm64.Effect → Prop} {tid : Arm64.Process.Tid}
    {E : CoPset} {pc pc' : BitVec 64} {ws : List (BitVec 32)} {w : BitVec 32}
    {rb rb' : MachineRegs} {F : MtIPropFor Extra}
    (i : Nat) (halign : pc.toNat % 4 = 0) (hget : ws[i]? = some w)
    (heval : evalPureWord? (pc + BitVec.ofNat 64 (4 * i)) w rb = some (pc', rb'))
    (hcont : iprop((£ 1 : MtIPropFor Extra) ∗ codeWords pc ws ∗ erasedTrace ∗
        regsOwnAt tid rb' ∗ F) ⊢ wpStop prog stop tid E pc') :
    iprop(codeWords pc ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗ F) ⊢
      wpStop prog stop tid E (pc + BitVec.ofNat 64 (4 * i)) := by
  refine wpStop_step_run_lc
    (R := iprop(codeWords pc ws ∗ erasedTrace ∗ F))
    (wpOneStep_evalPureWord (mod4_add_nat halign i) heval) ?_ ?_
  · refine (sep_mono pers_dup (sep_mono pers_dup .rfl)).trans ?_
    refine (sep_ac (Q := iprop((codeWords pc ws ∗ regsOwnAt tid rb ∗ erasedTrace) ∗
      codeWords pc ws ∗ erasedTrace ∗ F)) (by ac_rfl)).trans ?_
    exact sep_mono (sep_mono (codeWords_at i hget) .rfl) .rfl
  · exact (sep_ac (by ac_rfl)).trans hcont

private theorem wpStop_pure_idx_later {prog : Arm64.Program}
    {stop : Arm64.Process.MtState → List Arm64.Effect → Prop} {tid : Arm64.Process.Tid}
    {E : CoPset} {pc pc' : BitVec 64} {ws : List (BitVec 32)} {w : BitVec 32}
    {rb rb' : MachineRegs} {L F : MtIPropFor Extra}
    (i : Nat) (halign : pc.toNat % 4 = 0) (hget : ws[i]? = some w)
    (heval : evalPureWord? (pc + BitVec.ofNat 64 (4 * i)) w rb = some (pc', rb'))
    (hcont : iprop(codeWords pc ws ∗ erasedTrace ∗ regsOwnAt tid rb' ∗ L ∗ F) ⊢
      wpStop prog stop tid E pc') :
    iprop(codeWords pc ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗ ▷ L ∗ F) ⊢
      wpStop prog stop tid E (pc + BitVec.ofNat 64 (4 * i)) := by
  refine wpStop_step_run_later
    (L := L) (R := iprop(codeWords pc ws ∗ erasedTrace ∗ F))
    (wpOneStep_evalPureWord (mod4_add_nat halign i) heval) ?_ ?_
  · refine (sep_mono pers_dup (sep_mono pers_dup .rfl)).trans ?_
    refine (sep_ac (Q := iprop((codeWords pc ws ∗ regsOwnAt tid rb ∗ erasedTrace) ∗
      ▷ L ∗ codeWords pc ws ∗ erasedTrace ∗ F)) (by ac_rfl)).trans ?_
    exact sep_mono (sep_mono (codeWords_at i hget) .rfl) .rfl
  · exact sep_drop_l.trans ((sep_ac (by ac_rfl)).trans hcont)

private theorem wpStop_str64_idx {prog : Arm64.Program}
    {stop : Arm64.Process.MtState → List Arm64.Effect → Prop} {tid : Arm64.Process.Tid}
    {E : CoPset} {pc ea off : BitVec 64} {ws : List (BitVec 32)} {w : BitVec 32}
    {old : BitVec 64} {rn rt : Arm64.Reg} {rb : MachineRegs} {r : ExclRes}
    {F : MtIPropFor Extra}
    (i : Nat) (halign : pc.toNat % 4 = 0) (hget : ws[i]? = some w)
    (hdec : Arm64.decode w = some (.str .W64 rt (.Offset rn off)))
    (hrn : rn ≠ .sp) (hea : rb.readReg64 rn + off = ea)
    (hcont : iprop(codeWords pc ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗
        exclMonAt tid none ∗ ptsTo64 ea (.own 1) (rb.readReg64 rt) ∗ F) ⊢
      wpStop prog stop tid E (pc + BitVec.ofNat 64 (4 * (i + 1)))) :
    iprop(codeWords pc ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗
        exclMonAt tid r ∗ ptsTo64 ea (.own 1) old ∗ F) ⊢
      wpStop prog stop tid E (pc + BitVec.ofNat 64 (4 * i)) := by
  have hpc : pc + BitVec.ofNat 64 (4 * i) + 4#64 = pc + BitVec.ofNat 64 (4 * (i + 1)) := by
    bv_omega
  rw [← wpModeStop_div]
  refine wpModeStop_step_run (m := .div)
    (R := iprop(codeWords pc ws ∗ erasedTrace ∗ F))
    (wpOneStep_str64 (old := old) (r := r) (mod4_add_nat halign i) hdec hrn hea) ?_ ?_
  · refine (sep_mono pers_dup (sep_mono pers_dup .rfl)).trans ?_
    refine (sep_ac (Q := iprop((codeWords pc ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗
      exclMonAt tid r ∗ ptsTo64 ea (.own 1) old) ∗ codeWords pc ws ∗ erasedTrace ∗ F))
      (by ac_rfl)).trans ?_
    exact sep_mono (sep_mono (codeWords_at i hget) .rfl) .rfl
  · rw [hpc, wpModeStop_div]
    exact (sep_ac (by ac_rfl)).trans hcont

private theorem wpStop_ldr64_idx {prog : Arm64.Program}
    {stop : Arm64.Process.MtState → List Arm64.Effect → Prop} {tid : Arm64.Process.Tid}
    {E : CoPset} {pc ea off : BitVec 64} {ws : List (BitVec 32)} {w : BitVec 32}
    {v : BitVec 64} {rn rt : Arm64.Reg} {rb rb' : MachineRegs} {F : MtIPropFor Extra}
    (i : Nat) (halign : pc.toNat % 4 = 0) (hget : ws[i]? = some w)
    (hdec : Arm64.decode w = some (.ldr .W64 .W64 false rt (.Offset rn off)))
    (hrn : rn ≠ .sp) (hea : rb.readReg64 rn + off = ea)
    (hrb' : rb.writeReg64 rt v = rb')
    (hcont : iprop(codeWords pc ws ∗ erasedTrace ∗
        regsOwnAt tid rb' ∗ ptsTo64 ea (.own 1) v ∗ F) ⊢
      wpStop prog stop tid E (pc + BitVec.ofNat 64 (4 * (i + 1)))) :
    iprop(codeWords pc ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗
        ptsTo64 ea (.own 1) v ∗ F) ⊢
      wpStop prog stop tid E (pc + BitVec.ofNat 64 (4 * i)) := by
  have hpc : pc + BitVec.ofNat 64 (4 * i) + 4#64 = pc + BitVec.ofNat 64 (4 * (i + 1)) := by
    bv_omega
  rw [← wpModeStop_div]
  refine wpModeStop_step_run (m := .div)
    (R := iprop(codeWords pc ws ∗ erasedTrace ∗ F))
    (wpOneStep_ldr64 (dq := .own 1) (v := v) (mod4_add_nat halign i) hdec hrn hea) ?_ ?_
  · refine (sep_mono pers_dup (sep_mono pers_dup .rfl)).trans ?_
    refine (sep_ac (Q := iprop((codeWords pc ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗
      ptsTo64 ea (.own 1) v) ∗ codeWords pc ws ∗ erasedTrace ∗ F)) (by ac_rfl)).trans ?_
    exact sep_mono (sep_mono (codeWords_at i hget) .rfl) .rfl
  · rw [hpc, hrb', wpModeStop_div]
    exact (sep_ac (by ac_rfl)).trans hcont

-- Explicit pure instruction evaluation lemmas

private theorem eval_ret (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xd65f03c0#32 rb = some (rb.x30, rb) := rfl

private theorem eval_movz_w1_1 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x52800021#32 rb = some (pc + 4#64, { rb with x1 := 1#64 }) := rfl

private theorem eval_movz_w1_128 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x52801001#32 rb = some (pc + 4#64, { rb with x1 := 128#64 }) := rfl

private theorem eval_movz_w1_129 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x52801021#32 rb = some (pc + 4#64, { rb with x1 := 129#64 }) := rfl

private theorem eval_movz_w2_1 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x52800022#32 rb = some (pc + 4#64, { rb with x2 := 1#64 }) := rfl

private theorem eval_movz_w2_ffff (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x529fffe2#32 rb = some (pc + 4#64, { rb with x2 := 0x0000ffff#64 }) := rfl

private theorem eval_movk_w2_7fff (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x72afffe2#32 { rb with x2 := 0x0000ffff#64 } =
      some (pc + 4#64, { rb with x2 := 0x7fffffff#64 }) := by
  have hdec : Arm64.decode 0x72afffe2#32 = some (.moveWide .W32 .MOVK .x2 0x7fff#16 16) := by decide
  rw [evalPureWord?, hdec]
  simp [isPureRegInstr, evalPureInstr?, evalMoveWidePure, MachineRegs.readReg,
        MachineRegs.readReg32, MachineRegs.readReg64, MachineRegs.readGpr,
        MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]

private theorem eval_movz_x3_0 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xd2800003#32 rb = some (pc + 4#64, { rb with x3 := 0#64 }) := rfl

private theorem eval_movz_x8_98 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xd2800c48#32 rb = some (pc + 4#64, { rb with x8 := 98#64 }) := rfl

private theorem eval_sub_sp_48 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xd100c3ff#32 rb = some (pc + 4#64, { rb with sp := rb.sp - 48#64 }) := rfl

private theorem eval_add_sp_48 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x9100c3ff#32 rb = some (pc + 4#64, { rb with sp := rb.sp + 48#64 }) := rfl

private theorem eval_add_x9_sp (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x910003e9#32 rb = some (pc + 4#64, { rb with x9 := rb.sp }) := by
  have h : evalPureWord? pc 0x910003e9#32 rb = some (pc + 4#64, { rb with x9 := rb.sp + 0#64 }) := rfl
  rw [h]; simp

private theorem eval_blr_x2 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xd63f0040#32 rb = some (rb.x2, { rb with x30 := pc + 4#64 }) := rfl

private theorem eval_blr_x21 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xd63f02a0#32 rb = some (rb.x21, { rb with x30 := pc + 4#64 }) := rfl

private theorem eval_mov64_of_decode (pc : BitVec 64) (w : BitVec 32)
    (rd rm : Arm64.Reg) (rb : MachineRegs)
    (hdec : Arm64.decode w = some (.logicalShift .W64 .ORR rd .xzr rm .LSL 0)) :
    evalPureWord? pc w rb = some (pc + 4#64, rb.writeReg64 rd (rb.readReg64 rm)) := by
  rw [evalPureWord?, hdec]
  simp [isPureRegInstr, evalPureInstr?, evalLogicalShiftPure, evalLogicalPure, applyOptPState,
        Arm64.shiftVal, Arm64.shift64, MachineRegs.readReg, MachineRegs.readReg64,
        MachineRegs.writeReg]

/-- Shared prefix for `condvar_signal` and `condvar_broadcast`:
`[0] MOVZ W1, #1; [1] LDADDAL W1, WZR, [X0]; [2] MOVZ W1, #129`. -/
private theorem condvar_wake_prefix {m : WpMode} {prog : Arm64.Program}
    {stop : Arm64.Process.MtState → List Arm64.Effect → Prop} {tid : Arm64.Process.Tid}
    {N : AtomSep.MtIris.Namespace} {E : CoPset} {cv pc : BitVec 64} {ws : List (BitVec 32)}
    {rb : MachineRegs} {r : ExclRes} {F : MtIPropFor Extra}
    (halign : pc.toNat % 4 = 0) (hsub : N.mask ⊆ E) (hx0 : rb.x0 = cv)
    (hw0 : ws[0]? = some 0x52800021#32) (hw1 : ws[1]? = some 0xb8e1001f#32)
    (hw2 : ws[2]? = some 0x52801021#32)
    (hcont : cv.toNat % 4 = 0 → cv.toNat + 4 ≤ Arm64.USER_VA_LIMIT →
      iprop(codeWords pc ws ∗ erasedTrace ∗
          regsOwnAt tid { rb with x1 := 129#64 } ∗ exclMonAt tid none ∗ F) ⊢
        wpModeStop m prog stop tid E (pc + 12#64)) :
    iprop(codeWords pc ws ∗ isCondvar N cv ∗ erasedTrace ∗
        regsOwnAt tid rb ∗ exclMonAt tid r ∗ F) ⊢
      wpModeStop m prog stop tid E pc := by
  unfold isCondvar
  refine elim_pure_in (sep_ac (Q := iprop(⌜cv.toNat % 4 = 0 ∧ cv.toNat + 4 ≤ Arm64.USER_VA_LIMIT⌝ ∗
    (mtCpuLse ∗ codeWords pc ws ∗ inv N.mask (condvarInv cv) ∗ erasedTrace ∗
     regsOwnAt tid rb ∗ exclMonAt tid r ∗ F))) (by ac_rfl)) fun ⟨hcv_align, hcv_va⟩ => ?_
  refine wpModeStop_congr_pc (show pc = pc + BitVec.ofNat 64 (4 * 0) by bv_omega) ?_
  refine (sep_ac (Q := iprop(codeWords pc ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗
    (mtCpuLse ∗ inv N.mask (condvarInv cv) ∗ exclMonAt tid r ∗ F))) (by ac_rfl)).trans
    (wpModeStop_pure_idx (m := m) 0 halign hw0 (eval_movz_w1_1 _ _) ?_)
  have hpc1 : pc + BitVec.ofNat 64 (4 * 0) + 4#64 = pc + BitVec.ofNat 64 (4 * 1) := by bv_omega
  rw [hpc1]
  have hdec_ldaddal : Arm64.decode 0xb8e1001f#32 =
      some (.atomicRmw .ADD .W32 true true .x1 .x0 .xzr) := by decide
  let rb1 : MachineRegs := { rb with x1 := 1#64 }
  refine wpModeStop_step_inv hsub
    (sep_ac (Q := iprop(inv N.mask (condvarInv cv) ∗
      (mtCpuLse ∗ codeWords pc ws ∗ erasedTrace ∗ regsOwnAt tid rb1 ∗ exclMonAt tid r ∗ F))) (by ac_rfl)) ?_
  refine wpOneStepModeStop_timeless_step (A := condvarInv cv) .rfl ?_
  unfold condvarInv
  refine elim_exists_in .rfl fun v => ?_
  have hstep := wpOneStep_atomicRmw32 (Extra := Extra) (prog := prog) (stop := stop)
    (W := wpModeStop m prog stop) (tid := tid) (E := E \ N.mask)
    (mod4_add_nat halign 1) hdec_ldaddal (by decide) (show rb1.readReg64 .x0 = cv from hx0)
    hcv_align (old := v) (r := r)
  have hwr_xzr : rb1.writeReg .W32 .xzr (v.zeroExtend 64) = rb1 := rfl
  have hadd_v : (AsmCore.evalAtomicOp .ADD .W32 (v.zeroExtend 64) (rb1.readReg64 .x1)).truncate 32 =
      v + 1#32 := by rw [evalAtomicOp_add32]; rfl
  rw [hwr_xzr, hadd_v] at hstep
  refine wpOneStepModeStop_mode_run_of_tot
    (R := iprop(codeWords pc ws ∗ erasedTrace ∗ F)) hstep ?_ ?_
  · refine (sep_mono .rfl (sep_mono .rfl (sep_mono pers_dup (sep_mono pers_dup .rfl)))).trans ?_
    refine (sep_ac (Q := iprop((mtCpuLse ∗ codeWords pc ws ∗ regsOwnAt tid rb1 ∗ ptsTo32 cv (.own 1) v ∗
      exclMonAt tid r ∗ erasedTrace) ∗ codeWords pc ws ∗ erasedTrace ∗ F)) (by ac_rfl)).trans ?_
    exact sep_mono (sep_mono .rfl (sep_mono (codeWords_at 1 hw1) .rfl)) .rfl
  · refine (sep_ac (Q := iprop(ptsTo32 cv (.own 1) (v + 1#32) ∗
      (codeWords pc ws ∗ erasedTrace ∗ regsOwnAt tid rb1 ∗ exclMonAt tid none ∗ F)))
      (by ac_rfl)).trans ?_
    refine (sep_mono ((exists_intro (v + 1#32)).trans later_intro) ?_).trans fupd_intro
    rw [threadContOf_runnable]
    have hpc2 : pc + BitVec.ofNat 64 (4 * 1) + 4#64 = pc + BitVec.ofNat 64 (4 * 2) := by bv_omega
    rw [hpc2]
    refine wpModeStop_pure_idx (m := m) 2 halign hw2 (eval_movz_w1_129 _ _) ?_
    have hpc3 : pc + BitVec.ofNat 64 (4 * 2) + 4#64 = pc + 12#64 := by bv_omega
    rw [hpc3]
    exact hcont hcv_align hcv_va

/-- Shared suffix for `condvar_signal` and `condvar_broadcast`:
`[k] MOVZ X3, #0; [k+1] MOVZ X8, #98; [k+2] SVC #0; [k+3] RET`. -/
private theorem condvar_wake_suffix {m : WpMode} {prog : Arm64.Program}
    {stop : Arm64.Process.MtState → List Arm64.Effect → Prop} {tid : Arm64.Process.Tid}
    {E : CoPset} {cv pc : BitVec 64} {ws : List (BitVec 32)}
    {rb0 rb : MachineRegs}
    (k : Nat) (hthreads : prog.threading = .multiThread)
    (halign : pc.toNat % 4 = 0)
    (hcv_align : cv.toNat % 4 = 0) (hcv_va : cv.toNat + 4 ≤ Arm64.USER_VA_LIMIT)
    (hpres : PreservesCalleeRegs rb0 rb)
    (hx0 : rb.x0 = cv) (hx1 : rb.x1 = 129#64)
    (hw0 : ws[k]? = some 0xd2800003#32) (hw1 : ws[k + 1]? = some 0xd2800c48#32)
    (hw2 : ws[k + 2]? = some svc0WordU) (hw3 : ws[k + 3]? = some 0xd65f03c0#32) :
    iprop(codeWords (Extra := Extra) pc ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid none ∗
        (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb0 rb'⌝ -∗
          regsOwnAt tid rb' -∗ exclMonAt tid none -∗
          wpModeStop m prog stop tid E rb0.x30)) ⊢
      wpModeStop m prog stop tid E (pc + BitVec.ofNat 64 (4 * k)) := by
  refine wpModeStop_pure_idx (m := m) k halign hw0 (eval_movz_x3_0 _ _) ?_
  have hpc1 : pc + BitVec.ofNat 64 (4 * k) + 4#64 = pc + BitVec.ofNat 64 (4 * (k + 1)) := by
    bv_omega
  rw [hpc1]
  refine wpModeStop_pure_idx (m := m) (k + 1) halign hw1 (eval_movz_x8_98 _ _) ?_
  have hpc2 : pc + BitVec.ofNat 64 (4 * (k + 1)) + 4#64 =
      pc + BitVec.ofNat 64 (4 * (k + 2)) := by bv_omega
  rw [hpc2]
  let rb_svc : MachineRegs := { rb with x3 := 0#64, x8 := 98#64 }
  have hsvc := wpOneStep_futex_wake_private (Extra := Extra) (prog := prog) (stop := stop)
    (W := wpModeStop m prog stop) (tid := tid) (E := E)
    (pc := pc + BitVec.ofNat 64 (4 * (k + 2))) (uaddr := cv) (rb := rb_svc)
    hthreads (mod4_add_nat halign (k + 2)) rfl
    (by simp [rb_svc, hx1, AsmCore.FUTEX_WAKE_PRIVATE]) hx0 hcv_align hcv_va
  refine wpModeStop_step_run
    (R := iprop(codeWords pc ws ∗ erasedTrace ∗ exclMonAt tid none ∗
      (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb0 rb'⌝ -∗
        regsOwnAt tid rb' -∗ exclMonAt tid none -∗
        wpModeStop m prog stop tid E rb0.x30)))
    hsvc ?_ ?_
  · refine (sep_mono pers_dup (sep_mono pers_dup .rfl)).trans ?_
    refine (sep_ac (Q := iprop((codeWords pc ws ∗ regsOwnAt tid rb_svc ∗ erasedTrace) ∗
      codeWords pc ws ∗ erasedTrace ∗ exclMonAt tid none ∗
      (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb0 rb'⌝ -∗
        regsOwnAt tid rb' -∗ exclMonAt tid none -∗
        wpModeStop m prog stop tid E rb0.x30))) (by ac_rfl)).trans ?_
    exact sep_mono (sep_mono (codeWords_at (k + 2) hw2) .rfl) .rfl
  · refine elim_exists_in .rfl fun n => sep_assoc.1.trans (mtU_sep_pure_elim_l fun _ => ?_)
    have hpc3 : pc + BitVec.ofNat 64 (4 * (k + 2)) + 4#64 =
        pc + BitVec.ofNat 64 (4 * (k + 3)) := by bv_omega
    rw [hpc3]
    let rb_ret : MachineRegs := { rb_svc with x0 := BitVec.ofNat 64 n }
    refine (sep_ac (Q := iprop(codeWords pc ws ∗ erasedTrace ∗ regsOwnAt tid rb_ret ∗
      (exclMonAt tid none ∗
       ∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb0 rb'⌝ -∗
         regsOwnAt tid rb' -∗ exclMonAt tid none -∗
         wpModeStop m prog stop tid E rb0.x30))) (by ac_rfl)).trans
      (wpModeStop_pure_idx (m := m) (k + 3) halign hw3 (eval_ret _ rb_ret) ?_)
    have hpres' : PreservesCalleeRegs rb0 rb_ret :=
      hpres.trans (by simp [PreservesCalleeRegs, rb_ret, rb_svc])
    rw [hpres'.x30_eq]
    refine (sep_ac (Q := iprop((codeWords pc ws ∗ erasedTrace) ∗
      (((∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb0 rb'⌝ -∗
          regsOwnAt tid rb' -∗ exclMonAt tid none -∗
          wpModeStop m prog stop tid E rb0.x30) ∗
        regsOwnAt tid rb_ret) ∗ exclMonAt tid none))) (by ac_rfl)).trans ?_
    refine sep_drop_l.trans ?_
    refine (sep_mono (sep_mono ((forall_elim rb_ret).trans (wand_pure_elim hpres')) .rfl) .rfl).trans ?_
    exact (sep_mono wand_elim_left .rfl).trans wand_elim_left

/-- Phase 1 of `condvar_wait` (`[0..12]`): prologue frame save, `LDAR W22, [X19]`,
and `BLR X2` into `L.release`, stripping one `▷` from `L`. -/
private theorem condvar_wait_phase1 {prog : Arm64.Program}
    {stop : Arm64.Process.MtState → List Arm64.Effect → Prop} {tid : Arm64.Process.Tid}
    {N : AtomSep.MtIris.Namespace} {E : CoPset} {cv l waitPc relPc acqPc : BitVec 64}
    {rb : MachineRegs} {r : ExclRes} {L F : MtIPropFor Extra}
    (halignWait : waitPc.toNat % 4 = 0) (hsubCv : N.mask ⊆ E) (hcv_align : cv.toNat % 4 = 0)
    (hx0 : rb.x0 = cv) (hx1 : rb.x1 = l) (hx2 : rb.x2 = relPc) (hx3 : rb.x3 = acqPc)
    (hcont : ∀ (seq : BitVec 32) (rb_rel : MachineRegs),
      rb_rel.x0 = l → rb_rel.x19 = cv → rb_rel.x20 = l → rb_rel.x21 = acqPc →
      rb_rel.x22 = seq.zeroExtend 64 → rb_rel.sp = rb.sp - 48#64 →
      rb_rel.x30 = waitPc + 52#64 → PreservesX23to29 rb rb_rel →
      iprop(codeWords waitPc condvarWaitWords ∗ inv N.mask (condvarInv cv) ∗ erasedTrace ∗
            regsOwnAt tid rb_rel ∗ exclMonAt tid none ∗
            savedWaitSlots rb.sp rb.x19 rb.x20 rb.x21 rb.x22 rb.x30 ∗ L ∗ F)
        ⊢ wpStop prog stop tid E relPc) :
    iprop(codeWords waitPc condvarWaitWords ∗ inv N.mask (condvarInv cv) ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗ condvarWaitFrame rb.sp ∗ ▷ L ∗ F)
      ⊢ wpStop prog stop tid E waitPc := by
  refine (sep_ac (Q := iprop(condvarWaitFrame rb.sp ∗
    (codeWords waitPc condvarWaitWords ∗ inv N.mask (condvarInv cv) ∗ erasedTrace ∗
     regsOwnAt tid rb ∗ exclMonAt tid r ∗ ▷ L ∗ F))) (by ac_rfl)).trans ?_
  refine elim_condvarWaitFrame fun s0 s1 s2 s3 s4 => ?_
  unfold savedWaitSlots
  have hsp0 : (rb.sp - 48#64) + 0#64 = rb.sp - 48#64 := by bv_omega
  have hsp1 : (rb.sp - 48#64) + 8#64 = rb.sp - 40#64 := by bv_omega
  have hsp2 : (rb.sp - 48#64) + 16#64 = rb.sp - 32#64 := by bv_omega
  have hsp3 : (rb.sp - 48#64) + 24#64 = rb.sp - 24#64 := by bv_omega
  have hsp4 : (rb.sp - 48#64) + 32#64 = rb.sp - 16#64 := by bv_omega
  -- [0] SUB SP, SP, #48 — strips `▷ L` to `L`
  refine wpStop_congr_pc (show waitPc = waitPc + BitVec.ofNat 64 (4 * 0) by bv_omega) ?_
  refine (sep_ac (Q := iprop(codeWords waitPc condvarWaitWords ∗ erasedTrace ∗
    regsOwnAt tid rb ∗ ▷ L ∗
    (inv N.mask (condvarInv cv) ∗ exclMonAt tid r ∗ F ∗
     ptsTo64 (rb.sp - 48#64) (.own 1) s0 ∗ ptsTo64 (rb.sp - 40#64) (.own 1) s1 ∗
     ptsTo64 (rb.sp - 32#64) (.own 1) s2 ∗ ptsTo64 (rb.sp - 24#64) (.own 1) s3 ∗
     ptsTo64 (rb.sp - 16#64) (.own 1) s4))) (by ac_rfl)).trans ?_
  refine wpStop_pure_idx_later 0 halignWait rfl (eval_sub_sp_48 _ _) ?_
  have hpc1 : waitPc + BitVec.ofNat 64 (4 * 0) + 4#64 = waitPc + BitVec.ofNat 64 (4 * 1) := by
    bv_omega
  rw [hpc1]
  -- [1] ADD X9, SP, #0
  refine wpStop_pure_idx_lc 1 halignWait rfl (eval_add_x9_sp _ _) (sep_drop_l.trans ?_)
  have hpc2 : waitPc + BitVec.ofNat 64 (4 * 1) + 4#64 = waitPc + BitVec.ofNat 64 (4 * 2) := by
    bv_omega
  rw [hpc2]
  let rb1 : MachineRegs := { rb with sp := rb.sp - 48#64, x9 := rb.sp - 48#64 }
  let P1F : MtIPropFor Extra := iprop(inv N.mask (condvarInv cv) ∗ L ∗ F)
  -- [2..6] STR X19, X20, X21, X22, X30
  refine (sep_ac (Q := iprop(codeWords waitPc condvarWaitWords ∗ erasedTrace ∗ regsOwnAt tid rb1 ∗
    exclMonAt tid r ∗ ptsTo64 (rb.sp - 48#64) (.own 1) s0 ∗
    (P1F ∗ ptsTo64 (rb.sp - 40#64) (.own 1) s1 ∗ ptsTo64 (rb.sp - 32#64) (.own 1) s2 ∗
     ptsTo64 (rb.sp - 24#64) (.own 1) s3 ∗ ptsTo64 (rb.sp - 16#64) (.own 1) s4)))
    (by dsimp only [P1F]; ac_rfl)).trans
    (wpStop_str64_idx (rn := .x9) (rt := .x19) (off := 0#64) 2 halignWait
      (show condvarWaitWords[2]? = some 0xf9000133#32 from rfl) (by decide) (by decide) hsp0 ?_)
  refine (sep_ac (Q := iprop(codeWords waitPc condvarWaitWords ∗ erasedTrace ∗ regsOwnAt tid rb1 ∗
    exclMonAt tid none ∗ ptsTo64 (rb.sp - 40#64) (.own 1) s1 ∗
    (P1F ∗ ptsTo64 (rb.sp - 48#64) (.own 1) rb.x19 ∗ ptsTo64 (rb.sp - 32#64) (.own 1) s2 ∗
     ptsTo64 (rb.sp - 24#64) (.own 1) s3 ∗ ptsTo64 (rb.sp - 16#64) (.own 1) s4))) (by ac_rfl)).trans
    (wpStop_str64_idx (rn := .x9) (rt := .x20) (off := 8#64) 3 halignWait
      (show condvarWaitWords[3]? = some 0xf9000534#32 from rfl) (by decide) (by decide) hsp1 ?_)
  refine (sep_ac (Q := iprop(codeWords waitPc condvarWaitWords ∗ erasedTrace ∗ regsOwnAt tid rb1 ∗
    exclMonAt tid none ∗ ptsTo64 (rb.sp - 32#64) (.own 1) s2 ∗
    (P1F ∗ ptsTo64 (rb.sp - 48#64) (.own 1) rb.x19 ∗ ptsTo64 (rb.sp - 40#64) (.own 1) rb.x20 ∗
     ptsTo64 (rb.sp - 24#64) (.own 1) s3 ∗ ptsTo64 (rb.sp - 16#64) (.own 1) s4))) (by ac_rfl)).trans
    (wpStop_str64_idx (rn := .x9) (rt := .x21) (off := 16#64) 4 halignWait
      (show condvarWaitWords[4]? = some 0xf9000935#32 from rfl) (by decide) (by decide) hsp2 ?_)
  refine (sep_ac (Q := iprop(codeWords waitPc condvarWaitWords ∗ erasedTrace ∗ regsOwnAt tid rb1 ∗
    exclMonAt tid none ∗ ptsTo64 (rb.sp - 24#64) (.own 1) s3 ∗
    (P1F ∗ ptsTo64 (rb.sp - 48#64) (.own 1) rb.x19 ∗ ptsTo64 (rb.sp - 40#64) (.own 1) rb.x20 ∗
     ptsTo64 (rb.sp - 32#64) (.own 1) rb.x21 ∗ ptsTo64 (rb.sp - 16#64) (.own 1) s4)))
    (by ac_rfl)).trans
    (wpStop_str64_idx (rn := .x9) (rt := .x22) (off := 24#64) 5 halignWait
      (show condvarWaitWords[5]? = some 0xf9000d36#32 from rfl) (by decide) (by decide) hsp3 ?_)
  refine (sep_ac (Q := iprop(codeWords waitPc condvarWaitWords ∗ erasedTrace ∗ regsOwnAt tid rb1 ∗
    exclMonAt tid none ∗ ptsTo64 (rb.sp - 16#64) (.own 1) s4 ∗
    (P1F ∗ ptsTo64 (rb.sp - 48#64) (.own 1) rb.x19 ∗ ptsTo64 (rb.sp - 40#64) (.own 1) rb.x20 ∗
     ptsTo64 (rb.sp - 32#64) (.own 1) rb.x21 ∗ ptsTo64 (rb.sp - 24#64) (.own 1) rb.x22)))
    (by ac_rfl)).trans
    (wpStop_str64_idx (rn := .x9) (rt := .x30) (off := 32#64) 6 halignWait
      (show condvarWaitWords[6]? = some 0xf900113e#32 from rfl) (by decide) (by decide) hsp4 ?_)
  -- [7..9] MOV X19, X0; MOV X20, X1; MOV X21, X3
  let P1Rest : MtIPropFor Extra :=
    iprop(exclMonAt tid none ∗ savedWaitSlots rb.sp rb.x19 rb.x20 rb.x21 rb.x22 rb.x30 ∗ L ∗ F)
  have hmov7 : evalPureWord? (waitPc + BitVec.ofNat 64 (4 * 7)) 0xaa0003f3#32 rb1 =
      some (waitPc + BitVec.ofNat 64 (4 * 7) + 4#64, { rb1 with x19 := cv }) := by
    rw [eval_mov64_of_decode _ _ .x19 .x0 rb1 (by decide)]
    simp [rb1, hx0, MachineRegs.readReg64, MachineRegs.readGpr,
      MachineRegs.writeReg64, MachineRegs.writeGpr]
  refine (sep_ac (Q := iprop(codeWords waitPc condvarWaitWords ∗ erasedTrace ∗ regsOwnAt tid rb1 ∗
    (inv N.mask (condvarInv cv) ∗ P1Rest)))
    (by dsimp only [P1F, P1Rest, savedWaitSlots]; ac_rfl)).trans
    (wpStop_pure_idx_lc 7 halignWait rfl hmov7 (sep_drop_l.trans ?_))
  have hpc8 : waitPc + BitVec.ofNat 64 (4 * 7) + 4#64 = waitPc + BitVec.ofNat 64 (4 * 8) := by
    bv_omega
  rw [hpc8]
  let rb2 : MachineRegs := { rb1 with x19 := cv }
  have hmov8 : evalPureWord? (waitPc + BitVec.ofNat 64 (4 * 8)) 0xaa0103f4#32 rb2 =
      some (waitPc + BitVec.ofNat 64 (4 * 8) + 4#64, { rb2 with x20 := l }) := by
    rw [eval_mov64_of_decode _ _ .x20 .x1 rb2 (by decide)]
    simp [rb2, rb1, hx1, MachineRegs.readReg64, MachineRegs.readGpr,
      MachineRegs.writeReg64, MachineRegs.writeGpr]
  refine wpStop_pure_idx_lc 8 halignWait rfl hmov8 (sep_drop_l.trans ?_)
  have hpc9 : waitPc + BitVec.ofNat 64 (4 * 8) + 4#64 = waitPc + BitVec.ofNat 64 (4 * 9) := by
    bv_omega
  rw [hpc9]
  let rb3 : MachineRegs := { rb2 with x20 := l }
  have hmov9 : evalPureWord? (waitPc + BitVec.ofNat 64 (4 * 9)) 0xaa0303f5#32 rb3 =
      some (waitPc + BitVec.ofNat 64 (4 * 9) + 4#64, { rb3 with x21 := acqPc }) := by
    rw [eval_mov64_of_decode _ _ .x21 .x3 rb3 (by decide)]
    simp [rb3, rb2, rb1, hx3, MachineRegs.readReg64, MachineRegs.readGpr,
      MachineRegs.writeReg64, MachineRegs.writeGpr]
  refine wpStop_pure_idx_lc 9 halignWait rfl hmov9 (sep_drop_l.trans ?_)
  have hpc10 : waitPc + BitVec.ofNat 64 (4 * 9) + 4#64 = waitPc + BitVec.ofNat 64 (4 * 10) := by
    bv_omega
  rw [hpc10]
  -- [10] LDAR W22, [X19]
  let rb4 : MachineRegs := { rb3 with x21 := acqPc }
  have hdec_ldar : Arm64.decode 0x88dffe76#32 = some (.ldarStlr .W32 true .x19 .x22) := by decide
  rw [← wpModeStop_div]
  refine wpModeStop_step_inv (m := .div) hsubCv
    ((sep_ac (Q := iprop(inv N.mask (condvarInv cv) ∗
      (codeWords waitPc condvarWaitWords ∗ erasedTrace ∗ regsOwnAt tid rb4 ∗ P1Rest)))
      (by ac_rfl)).trans ((sep_mono pers_dup .rfl).trans sep_assoc.1)) ?_
  refine wpOneStepModeStop_timeless_step (A := condvarInv cv) .rfl ?_
  unfold condvarInv
  refine elim_exists_in .rfl fun seq => ?_
  have hldar := wpOneStep_ldar32 (Extra := Extra) (prog := prog) (stop := stop)
    (W := wpModeStop .div prog stop) (tid := tid) (E := E \ N.mask)
    (pc := waitPc + BitVec.ofNat 64 (4 * 10)) (ea := cv) (word := 0x88dffe76#32)
    (v := seq) (rn := .x19) (rt := .x22) (dq := .own 1) (rb := rb4)
    (mod4_add_nat halignWait 10) hdec_ldar (by decide) rfl hcv_align
  refine wpOneStepModeStop_mode_run_of_tot
    (R := iprop(codeWords waitPc condvarWaitWords ∗ erasedTrace ∗
      inv N.mask (condvarInv cv) ∗ P1Rest)) hldar ?_ ?_
  · refine (sep_ac (Q := iprop(codeWords waitPc condvarWaitWords ∗ erasedTrace ∗
      (ptsTo32 cv (.own 1) seq ∗ regsOwnAt tid rb4 ∗ inv N.mask (condvarInv cv) ∗ P1Rest)))
      (by ac_rfl)).trans ?_
    refine (sep_mono pers_dup (sep_mono pers_dup .rfl)).trans ?_
    refine (sep_ac (Q := iprop((codeWords waitPc condvarWaitWords ∗ regsOwnAt tid rb4 ∗
      ptsTo32 cv (.own 1) seq ∗ erasedTrace) ∗
      (codeWords waitPc condvarWaitWords ∗ erasedTrace ∗ inv N.mask (condvarInv cv) ∗ P1Rest)))
      (by ac_rfl)).trans ?_
    exact sep_mono (sep_mono (codeWords_at 10 rfl) .rfl) .rfl
  · refine (sep_ac (Q := iprop(ptsTo32 cv (.own 1) seq ∗
      (codeWords waitPc condvarWaitWords ∗ erasedTrace ∗
       regsOwnAt tid (rb4.writeReg .W32 .x22 (seq.zeroExtend 64)) ∗
       inv N.mask (condvarInv cv) ∗ P1Rest))) (by ac_rfl)).trans ?_
    refine (sep_mono ((exists_intro seq).trans later_intro) ?_).trans fupd_intro
    rw [threadContOf_runnable, wpModeStop_div]
    have hpc11 : waitPc + BitVec.ofNat 64 (4 * 10) + 4#64 = waitPc + BitVec.ofNat 64 (4 * 11) := by
      bv_omega
    rw [hpc11]
    let rb5 : MachineRegs := { rb4 with x22 := seq.zeroExtend 64 }
    have hrb5_eq : rb4.writeReg .W32 .x22 (seq.zeroExtend 64) = rb5 := by
      simp [rb5, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]
    rw [hrb5_eq]
    -- [11] MOV X0, X20
    have hmov11 : evalPureWord? (waitPc + BitVec.ofNat 64 (4 * 11)) 0xaa1403e0#32 rb5 =
        some (waitPc + BitVec.ofNat 64 (4 * 11) + 4#64, { rb5 with x0 := l }) := by
      rw [eval_mov64_of_decode _ _ .x0 .x20 rb5 (by decide)]
      simp [rb5, rb4, rb3, MachineRegs.readReg64, MachineRegs.readGpr,
        MachineRegs.writeReg64, MachineRegs.writeGpr]
    refine wpStop_pure_idx_lc 11 halignWait rfl hmov11 (sep_drop_l.trans ?_)
    have hpc12 : waitPc + BitVec.ofNat 64 (4 * 11) + 4#64 = waitPc + BitVec.ofNat 64 (4 * 12) := by
      bv_omega
    rw [hpc12]
    -- [12] BLR X2 -> relPc
    let rb6 : MachineRegs := { rb5 with x0 := l }
    refine wpStop_pure_idx_lc 12 halignWait rfl (eval_blr_x2 _ rb6) (sep_drop_l.trans ?_)
    refine wpStop_congr_pc (show rb6.x2 = relPc from hx2) ?_
    have hlr : waitPc + BitVec.ofNat 64 (4 * 12) + 4#64 = waitPc + 52#64 := by bv_omega
    exact (sep_ac (by dsimp only [P1Rest]; ac_rfl)).trans
      (hcont seq { rb6 with x30 := waitPc + BitVec.ofNat 64 (4 * 12) + 4#64 }
        rfl rfl rfl rfl rfl rfl hlr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

/-- Phase 2 of `condvar_wait` (`[13..20]`): `FUTEX_WAIT_PRIVATE(cv, seq, NULL)`
and `BLR X21` into `L.acquire`. -/
private theorem condvar_wait_phase2 {prog : Arm64.Program}
    {stop : Arm64.Process.MtState → List Arm64.Effect → Prop} {tid : Arm64.Process.Tid}
    {N : AtomSep.MtIris.Namespace} {E : CoPset} {cv l waitPc acqPc : BitVec 64}
    {rb : MachineRegs} {F : MtIPropFor Extra}
    (hthreads : prog.threading = .multiThread)
    (halignWait : waitPc.toNat % 4 = 0) (hsubCv : N.mask ⊆ E)
    (hcv_align : cv.toNat % 4 = 0) (hcv_va : cv.toNat + 4 ≤ Arm64.USER_VA_LIMIT)
    (hx19 : rb.x19 = cv) (hx20 : rb.x20 = l) (hx21 : rb.x21 = acqPc)
    (hcont : ∀ rb_acq : MachineRegs,
      rb_acq.x0 = l → rb_acq.sp = rb.sp → rb_acq.x30 = waitPc + 84#64 →
      PreservesX23to29 rb rb_acq →
      iprop(codeWords waitPc condvarWaitWords ∗ erasedTrace ∗ regsOwnAt tid rb_acq ∗ F)
        ⊢ wpStop prog stop tid E acqPc) :
    iprop(codeWords waitPc condvarWaitWords ∗ inv N.mask (condvarInv cv) ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ F)
      ⊢ wpStop prog stop tid E (waitPc + 52#64) := by
  refine wpStop_congr_pc (show waitPc + 52#64 = waitPc + BitVec.ofNat 64 (4 * 13) by bv_omega) ?_
  -- [13] MOV X0, X19
  have hmov13 : evalPureWord? (waitPc + BitVec.ofNat 64 (4 * 13)) 0xaa1303e0#32 rb =
      some (waitPc + BitVec.ofNat 64 (4 * 13) + 4#64, { rb with x0 := cv }) := by
    rw [eval_mov64_of_decode _ _ .x0 .x19 rb (by decide)]
    simp [hx19, MachineRegs.readReg64, MachineRegs.readGpr,
      MachineRegs.writeReg64, MachineRegs.writeGpr]
  refine (sep_ac (Q := iprop(codeWords waitPc condvarWaitWords ∗ erasedTrace ∗ regsOwnAt tid rb ∗
    (inv N.mask (condvarInv cv) ∗ F))) (by ac_rfl)).trans
    (wpStop_pure_idx_lc 13 halignWait rfl hmov13 (sep_drop_l.trans ?_))
  have hpc14 : waitPc + BitVec.ofNat 64 (4 * 13) + 4#64 = waitPc + BitVec.ofNat 64 (4 * 14) := by
    bv_omega
  rw [hpc14]
  -- [14] MOVZ W1, #128
  let rb1 : MachineRegs := { rb with x0 := cv }
  refine wpStop_pure_idx_lc 14 halignWait rfl (eval_movz_w1_128 _ rb1) (sep_drop_l.trans ?_)
  have hpc15 : waitPc + BitVec.ofNat 64 (4 * 14) + 4#64 = waitPc + BitVec.ofNat 64 (4 * 15) := by
    bv_omega
  rw [hpc15]
  -- [15] MOV X2, X22
  let rb2 : MachineRegs := { rb1 with x1 := 128#64 }
  have hmov15 : evalPureWord? (waitPc + BitVec.ofNat 64 (4 * 15)) 0xaa1603e2#32 rb2 =
      some (waitPc + BitVec.ofNat 64 (4 * 15) + 4#64, { rb2 with x2 := rb.x22 }) := by
    rw [eval_mov64_of_decode _ _ .x2 .x22 rb2 (by decide)]
    simp [rb2, rb1, MachineRegs.readReg64, MachineRegs.readGpr,
      MachineRegs.writeReg64, MachineRegs.writeGpr]
  refine wpStop_pure_idx_lc 15 halignWait rfl hmov15 (sep_drop_l.trans ?_)
  have hpc16 : waitPc + BitVec.ofNat 64 (4 * 15) + 4#64 = waitPc + BitVec.ofNat 64 (4 * 16) := by
    bv_omega
  rw [hpc16]
  -- [16] MOVZ X3, #0
  let rb3 : MachineRegs := { rb2 with x2 := rb.x22 }
  refine wpStop_pure_idx_lc 16 halignWait rfl (eval_movz_x3_0 _ rb3) (sep_drop_l.trans ?_)
  have hpc17 : waitPc + BitVec.ofNat 64 (4 * 16) + 4#64 = waitPc + BitVec.ofNat 64 (4 * 17) := by
    bv_omega
  rw [hpc17]
  -- [17] MOVZ X8, #98 (keep minted `£ 1`)
  let rb4 : MachineRegs := { rb3 with x3 := 0#64 }
  refine wpStop_pure_idx_lc 17 halignWait rfl (eval_movz_x8_98 _ rb4) ?_
  have hpc18 : waitPc + BitVec.ofNat 64 (4 * 17) + 4#64 = waitPc + BitVec.ofNat 64 (4 * 18) := by
    bv_omega
  rw [hpc18]
  -- [18] SVC #0 (`FUTEX_WAIT_PRIVATE`)
  let rb5 : MachineRegs := { rb4 with x8 := 98#64 }
  have hop : (rb5.x1.truncate 32 &&& 0xffffff7f#32) = Arm64.Process.FUTEX_WAIT := by
    change ((128#64 : BitVec 64).truncate 32 &&& 0xffffff7f#32) = Arm64.Process.FUTEX_WAIT
    decide
  have hopen : condvarInv (Extra := Extra) cv ⊢
      iprop(∃ v : BitVec 32, ptsTo32 cv (.own 1) v ∗ (ptsTo32 cv (.own 1) v -∗ condvarInv cv)) := by
    unfold condvarInv
    refine exists_elim fun v => ?_
    refine BIBase.Entails.trans ?_
      (exists_intro (PROP := MtIPropFor Extra)
        (Ψ := fun w => iprop(ptsTo32 cv (.own 1) w ∗
          (ptsTo32 cv (.own 1) w -∗ ∃ u, ptsTo32 cv (.own 1) u))) v)
    exact sep_emp.2.trans (sep_mono .rfl (wand_intro_left (sep_drop_r.trans (exists_intro v))))
  refine wpStop_futex_wait_inv_lc (N := N.mask) (I := condvarInv cv) (dq := .own 1) (rb := rb5)
    (R := iprop(codeWords waitPc condvarWaitWords ∗ erasedTrace ∗ F))
    hthreads (mod4_add_nat halignWait 18) rfl hop rfl rfl hcv_align hcv_va hsubCv ?_ hopen ?_
  · refine (sep_ac (Q := iprop(codeWords waitPc condvarWaitWords ∗ erasedTrace ∗
      ((£ 1 : MtIPropFor Extra) ∗ regsOwnAt tid rb5 ∗ inv N.mask (condvarInv cv) ∗ F)))
      (by ac_rfl)).trans ?_
    refine (sep_mono pers_dup (sep_mono pers_dup .rfl)).trans ?_
    refine (sep_ac (Q := iprop(codeWords waitPc condvarWaitWords ∗
      (inv N.mask (condvarInv cv) ∗ (£ 1 : MtIPropFor Extra) ∗ regsOwnAt tid rb5 ∗ erasedTrace ∗
       (codeWords waitPc condvarWaitWords ∗ erasedTrace ∗ F)))) (by ac_rfl)).trans ?_
    exact (sep_mono (codeWords_at 18 rfl) .rfl).trans (sep_ac (by ac_rfl))
  intro ret _
  refine sep_drop_l.trans ?_
  have hpc19 : waitPc + BitVec.ofNat 64 (4 * 18) + 4#64 = waitPc + BitVec.ofNat 64 (4 * 19) := by
    bv_omega
  rw [hpc19]
  -- [19] MOV X0, X20
  let rb6 : MachineRegs := { rb5 with x0 := ret }
  have hmov19 : evalPureWord? (waitPc + BitVec.ofNat 64 (4 * 19)) 0xaa1403e0#32 rb6 =
      some (waitPc + BitVec.ofNat 64 (4 * 19) + 4#64, { rb6 with x0 := l }) := by
    rw [eval_mov64_of_decode _ _ .x0 .x20 rb6 (by decide)]
    simp [rb6, rb5, rb4, rb3, rb2, rb1, hx20, MachineRegs.readReg64, MachineRegs.readGpr,
      MachineRegs.writeReg64, MachineRegs.writeGpr]
  refine (sep_ac (Q := iprop(codeWords waitPc condvarWaitWords ∗ erasedTrace ∗
    regsOwnAt tid rb6 ∗ F)) (by ac_rfl)).trans
    (wpStop_pure_idx_lc 19 halignWait rfl hmov19 (sep_drop_l.trans ?_))
  have hpc20 : waitPc + BitVec.ofNat 64 (4 * 19) + 4#64 = waitPc + BitVec.ofNat 64 (4 * 20) := by
    bv_omega
  rw [hpc20]
  -- [20] BLR X21 -> acqPc
  let rb7 : MachineRegs := { rb6 with x0 := l }
  refine wpStop_pure_idx_lc 20 halignWait rfl (eval_blr_x21 _ rb7) (sep_drop_l.trans ?_)
  refine wpStop_congr_pc (show rb7.x21 = acqPc from hx21) ?_
  have hlr : waitPc + BitVec.ofNat 64 (4 * 20) + 4#64 = waitPc + 84#64 := by bv_omega
  exact hcont { rb7 with x30 := waitPc + BitVec.ofNat 64 (4 * 20) + 4#64 }
    rfl rfl hlr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Phase 3 of `condvar_wait` (`[21..28]`): restore `x19`–`x22` and `x30`,
reclaim the 48-byte stack frame, and `RET`. -/
private theorem condvar_wait_phase3 {prog : Arm64.Program}
    {stop : Arm64.Process.MtState → List Arm64.Effect → Prop} {tid : Arm64.Process.Tid}
    {E : CoPset} {waitPc sp0 v19 v20 v21 v22 v30 : BitVec 64}
    {rb : MachineRegs} {F : MtIPropFor Extra}
    (halignWait : waitPc.toNat % 4 = 0) (hsp : rb.sp = sp0 - 48#64)
    (hcont : ∀ rb_fin : MachineRegs,
      rb_fin.x19 = v19 → rb_fin.x20 = v20 → rb_fin.x21 = v21 →
      rb_fin.x22 = v22 → rb_fin.x30 = v30 → rb_fin.sp = sp0 →
      PreservesX23to29 rb rb_fin →
      iprop(regsOwnAt tid rb_fin ∗ condvarWaitFrame sp0 ∗ F)
        ⊢ wpStop prog stop tid E v30) :
    iprop(codeWords waitPc condvarWaitWords ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          savedWaitSlots sp0 v19 v20 v21 v22 v30 ∗ F)
      ⊢ wpStop prog stop tid E (waitPc + 84#64) := by
  have hsp0 : (sp0 - 48#64) + 0#64 = sp0 - 48#64 := by bv_omega
  have hsp1 : (sp0 - 48#64) + 8#64 = sp0 - 40#64 := by bv_omega
  have hsp2 : (sp0 - 48#64) + 16#64 = sp0 - 32#64 := by bv_omega
  have hsp3 : (sp0 - 48#64) + 24#64 = sp0 - 24#64 := by bv_omega
  have hsp4 : (sp0 - 48#64) + 32#64 = sp0 - 16#64 := by bv_omega
  refine wpStop_congr_pc (show waitPc + 84#64 = waitPc + BitVec.ofNat 64 (4 * 21) by bv_omega) ?_
  -- [21] ADD X9, SP, #0
  refine wpStop_pure_idx_lc 21 halignWait rfl (eval_add_x9_sp _ rb) (sep_drop_l.trans ?_)
  have hpc22 : waitPc + BitVec.ofNat 64 (4 * 21) + 4#64 = waitPc + BitVec.ofNat 64 (4 * 22) := by
    bv_omega
  rw [hpc22]
  -- [22..26] LDR X19, X20, X21, X22, X30
  let rb1 : MachineRegs := { rb with x9 := rb.sp }
  let rb2 : MachineRegs := { rb1 with x19 := v19 }
  let rb3 : MachineRegs := { rb2 with x20 := v20 }
  let rb4 : MachineRegs := { rb3 with x21 := v21 }
  let rb5 : MachineRegs := { rb4 with x22 := v22 }
  let rb6 : MachineRegs := { rb5 with x30 := v30 }
  have h1_x9 : rb1.readReg64 .x9 = sp0 - 48#64 := hsp
  refine (sep_ac (Q := iprop(codeWords waitPc condvarWaitWords ∗ erasedTrace ∗ regsOwnAt tid rb1 ∗
    ptsTo64 (sp0 - 48#64) (.own 1) v19 ∗
    (F ∗ ptsTo64 (sp0 - 40#64) (.own 1) v20 ∗ ptsTo64 (sp0 - 32#64) (.own 1) v21 ∗
     ptsTo64 (sp0 - 24#64) (.own 1) v22 ∗ ptsTo64 (sp0 - 16#64) (.own 1) v30)))
    (by dsimp only [savedWaitSlots]; ac_rfl)).trans
    (wpStop_ldr64_idx (rn := .x9) (rt := .x19) (off := 0#64) (rb' := rb2) 22 halignWait
      (show condvarWaitWords[22]? = some 0xf9400133#32 from rfl)
      (by decide) (by decide) (by rw [h1_x9]; exact hsp0) rfl ?_)
  refine (sep_ac (Q := iprop(codeWords waitPc condvarWaitWords ∗ erasedTrace ∗ regsOwnAt tid rb2 ∗
    ptsTo64 (sp0 - 40#64) (.own 1) v20 ∗
    (F ∗ ptsTo64 (sp0 - 48#64) (.own 1) v19 ∗ ptsTo64 (sp0 - 32#64) (.own 1) v21 ∗
     ptsTo64 (sp0 - 24#64) (.own 1) v22 ∗ ptsTo64 (sp0 - 16#64) (.own 1) v30))) (by ac_rfl)).trans
    (wpStop_ldr64_idx (rn := .x9) (rt := .x20) (off := 8#64) (rb' := rb3) 23 halignWait
      (show condvarWaitWords[23]? = some 0xf9400534#32 from rfl)
      (by decide) (by decide) (by rw [show rb2.readReg64 .x9 = sp0 - 48#64 from h1_x9]; exact hsp1) rfl ?_)
  refine (sep_ac (Q := iprop(codeWords waitPc condvarWaitWords ∗ erasedTrace ∗ regsOwnAt tid rb3 ∗
    ptsTo64 (sp0 - 32#64) (.own 1) v21 ∗
    (F ∗ ptsTo64 (sp0 - 48#64) (.own 1) v19 ∗ ptsTo64 (sp0 - 40#64) (.own 1) v20 ∗
     ptsTo64 (sp0 - 24#64) (.own 1) v22 ∗ ptsTo64 (sp0 - 16#64) (.own 1) v30))) (by ac_rfl)).trans
    (wpStop_ldr64_idx (rn := .x9) (rt := .x21) (off := 16#64) (rb' := rb4) 24 halignWait
      (show condvarWaitWords[24]? = some 0xf9400935#32 from rfl)
      (by decide) (by decide) (by rw [show rb3.readReg64 .x9 = sp0 - 48#64 from h1_x9]; exact hsp2) rfl ?_)
  refine (sep_ac (Q := iprop(codeWords waitPc condvarWaitWords ∗ erasedTrace ∗ regsOwnAt tid rb4 ∗
    ptsTo64 (sp0 - 24#64) (.own 1) v22 ∗
    (F ∗ ptsTo64 (sp0 - 48#64) (.own 1) v19 ∗ ptsTo64 (sp0 - 40#64) (.own 1) v20 ∗
     ptsTo64 (sp0 - 32#64) (.own 1) v21 ∗ ptsTo64 (sp0 - 16#64) (.own 1) v30))) (by ac_rfl)).trans
    (wpStop_ldr64_idx (rn := .x9) (rt := .x22) (off := 24#64) (rb' := rb5) 25 halignWait
      (show condvarWaitWords[25]? = some 0xf9400d36#32 from rfl)
      (by decide) (by decide) (by rw [show rb4.readReg64 .x9 = sp0 - 48#64 from h1_x9]; exact hsp3) rfl ?_)
  refine (sep_ac (Q := iprop(codeWords waitPc condvarWaitWords ∗ erasedTrace ∗ regsOwnAt tid rb5 ∗
    ptsTo64 (sp0 - 16#64) (.own 1) v30 ∗
    (F ∗ ptsTo64 (sp0 - 48#64) (.own 1) v19 ∗ ptsTo64 (sp0 - 40#64) (.own 1) v20 ∗
     ptsTo64 (sp0 - 32#64) (.own 1) v21 ∗ ptsTo64 (sp0 - 24#64) (.own 1) v22))) (by ac_rfl)).trans
    (wpStop_ldr64_idx (rn := .x9) (rt := .x30) (off := 32#64) (rb' := rb6) 26 halignWait
      (show condvarWaitWords[26]? = some 0xf940113e#32 from rfl)
      (by decide) (by decide) (by rw [show rb5.readReg64 .x9 = sp0 - 48#64 from h1_x9]; exact hsp4) rfl ?_)
  -- [27] ADD SP, SP, #48
  refine (sep_ac (Q := iprop(codeWords waitPc condvarWaitWords ∗ erasedTrace ∗ regsOwnAt tid rb6 ∗
    (savedWaitSlots sp0 v19 v20 v21 v22 v30 ∗ F)))
    (by dsimp only [savedWaitSlots]; ac_rfl)).trans
    (wpStop_pure_idx_lc 27 halignWait rfl (eval_add_sp_48 _ rb6) (sep_drop_l.trans ?_))
  have hpc28 : waitPc + BitVec.ofNat 64 (4 * 27) + 4#64 = waitPc + BitVec.ofNat 64 (4 * 28) := by
    bv_omega
  rw [hpc28]
  -- [28] RET
  let rb_fin : MachineRegs := { rb6 with sp := rb6.sp + 48#64 }
  refine wpStop_pure_idx_lc 28 halignWait rfl (eval_ret _ rb_fin) (sep_drop_l.trans ?_)
  have hfin_lr : rb_fin.x30 = v30 := rfl
  have hfin_sp : rb_fin.sp = sp0 := by
    change rb.sp + 48#64 = sp0; rw [hsp]; bv_omega
  rw [hfin_lr]
  refine (sep_ac (Q := iprop((codeWords waitPc condvarWaitWords ∗ erasedTrace) ∗
    (savedWaitSlots sp0 v19 v20 v21 v22 v30 ∗ (regsOwnAt tid rb_fin ∗ F)))) (by ac_rfl)).trans ?_
  refine sep_drop_l.trans
    ((sep_mono (pack_condvarWaitFrame sp0 v19 v20 v21 v22 v30) .rfl).trans ?_)
  exact (sep_ac (by ac_rfl)).trans
    (hcont rb_fin rfl rfl rfl rfl rfl hfin_sp ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

end PrivateHelpers

-- ============================================================================
-- Section 4: Verified Condition-Variable Operations
-- ============================================================================

section CondvarSpecs
variable {Extra : Nat → Iris.GFunctor}

/-- `condvar_new(x0 = cv)`: initializes `*cv := 0` with `STLR`, allocates
`isCondvar N cv`, and returns to `rb.x30` in any `WpMode` (`.tot` or `.div`). -/
public theorem condvar_new {m : WpMode} {prog : Arm64.Program}
    {stop : Arm64.Process.MtState → List Arm64.Effect → Prop} {tid : Arm64.Process.Tid}
    {N : AtomSep.MtIris.Namespace} {E : CoPset} {cv newPc : BitVec 64} {old : BitVec 32}
    {rb : MachineRegs} {r : ExclRes}
    (halign : newPc.toNat % 4 = 0) (hcv : cv.toNat % 4 = 0)
    (hva : cv.toNat + 4 ≤ Arm64.USER_VA_LIMIT) (hx0 : rb.x0 = cv) :
    iprop(mtCpuLse (Extra := Extra) ∗
          codeWords newPc condvarNewWords ∗
          erasedTrace ∗
          regsOwnAt tid rb ∗
          exclMonAt tid r ∗
          ptsTo32 cv (.own 1) old ∗
          (isCondvar N cv -∗ regsOwnAt tid rb -∗ exclMonAt tid none -∗
            wpModeStop m prog stop tid E rb.x30))
      ⊢ wpModeStop m prog stop tid E newPc := by
  have hdec_stlr : Arm64.decode 0x889ffc1f#32 = some (.ldarStlr .W32 false .x0 .xzr) := by decide
  have hw0 : condvarNewWords[0]? = some 0x889ffc1f#32 := rfl
  have hw1 : condvarNewWords[1]? = some 0xd65f03c0#32 := rfl
  have hstep := wpOneStep_stlr32 (Extra := Extra) (prog := prog) (stop := stop)
    (W := wpModeStop m prog stop) (tid := tid) (E := E)
    (pc := newPc) (ea := cv) (word := 0x889ffc1f#32) (old := old)
    (rn := .x0) (rt := .xzr) (rb := rb) (r := r)
    halign hdec_stlr (by decide) hx0 hcv
  refine wpModeStop_step_run
    (R := iprop(mtCpuLse ∗ codeWords newPc condvarNewWords ∗ erasedTrace ∗
      (isCondvar N cv -∗ regsOwnAt tid rb -∗ exclMonAt tid none -∗
        wpModeStop m prog stop tid E rb.x30)))
    hstep ?_ ?_
  · refine (sep_mono .rfl (sep_mono pers_dup (sep_mono pers_dup .rfl))).trans ?_
    refine (sep_ac (Q := iprop((codeWords newPc condvarNewWords ∗ regsOwnAt tid rb ∗
      ptsTo32 cv (.own 1) old ∗ exclMonAt tid r ∗ erasedTrace) ∗
      mtCpuLse ∗ codeWords newPc condvarNewWords ∗ erasedTrace ∗
      (isCondvar N cv -∗ regsOwnAt tid rb -∗ exclMonAt tid none -∗
        wpModeStop m prog stop tid E rb.x30))) (by ac_rfl)).trans ?_
    have hc0 : codeWords (Extra := Extra) newPc condvarNewWords ⊢ codeWord newPc 0x889ffc1f#32 :=
      codeWords_lookup 0 hw0 (by bv_omega)
    exact sep_mono (sep_mono hc0 .rfl) .rfl
  · refine (sep_ac (Q := iprop(mtCpuLse ∗ ptsTo32 cv (.own 1) (BitVec.truncate 32 (rb.readReg64 .xzr)) ∗
      (codeWords newPc condvarNewWords ∗ erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid none ∗
       (isCondvar N cv -∗ regsOwnAt tid rb -∗ exclMonAt tid none -∗
         wpModeStop m prog stop tid E rb.x30)))) (by ac_rfl)).trans
      (condvar_alloc_wpMode (N := N) hcv hva ?_)
    have hpc1 : newPc + 4#64 = newPc + BitVec.ofNat 64 (4 * 1) := by bv_omega
    rw [hpc1]
    refine (sep_ac (Q := iprop(codeWords newPc condvarNewWords ∗ erasedTrace ∗ regsOwnAt tid rb ∗
      (isCondvar N cv ∗ exclMonAt tid none ∗
       (isCondvar N cv -∗ regsOwnAt tid rb -∗ exclMonAt tid none -∗
         wpModeStop m prog stop tid E rb.x30)))) (by ac_rfl)).trans
      (wpModeStop_pure_idx (m := m) 1 halign hw1 (eval_ret _ rb) ?_)
    refine (sep_ac (Q := iprop((codeWords newPc condvarNewWords ∗ erasedTrace) ∗
      (((isCondvar N cv -∗ regsOwnAt tid rb -∗ exclMonAt tid none -∗
          wpModeStop m prog stop tid E rb.x30) ∗ isCondvar N cv) ∗
        regsOwnAt tid rb) ∗ exclMonAt tid none)) (by ac_rfl)).trans ?_
    exact sep_drop_l.trans
      ((sep_mono (sep_mono wand_elim_left .rfl) .rfl).trans
        ((sep_mono wand_elim_left .rfl).trans wand_elim_left))

/-- `condvar_signal(x0 = cv)`: atomically increments `*cv` via `LDADDAL` and
wakes up to `1` waiter via `FUTEX_WAKE_PRIVATE(cv, 1)`. Mode-polymorphic
(`m : WpMode`) and preserves `PreservesCalleeRegs`. -/
public theorem condvar_signal {m : WpMode} {prog : Arm64.Program}
    {stop : Arm64.Process.MtState → List Arm64.Effect → Prop} {tid : Arm64.Process.Tid}
    {N : AtomSep.MtIris.Namespace} {E : CoPset} {cv sigPc : BitVec 64}
    {rb : MachineRegs} {r : ExclRes}
    (hthreads : prog.threading = .multiThread)
    (halign : sigPc.toNat % 4 = 0) (hsub : N.mask ⊆ E) (hx0 : rb.x0 = cv) :
    iprop(codeWords (Extra := Extra) sigPc condvarSignalWords ∗
          isCondvar N cv ∗
          erasedTrace ∗
          regsOwnAt tid rb ∗
          exclMonAt tid r ∗
          (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
            regsOwnAt tid rb' -∗ exclMonAt tid none -∗
            wpModeStop m prog stop tid E rb.x30))
      ⊢ wpModeStop m prog stop tid E sigPc := by
  refine condvar_wake_prefix halign hsub hx0 rfl rfl rfl fun hcv_align hcv_va => ?_
  have hpc3 : sigPc + 12#64 = sigPc + BitVec.ofNat 64 (4 * 3) := by bv_omega
  rw [hpc3]
  refine wpModeStop_pure_idx (m := m) 3 halign
    (show condvarSignalWords[3]? = some 0x52800022#32 from rfl)
    (eval_movz_w2_1 _ _) ?_
  have hpc4 : sigPc + BitVec.ofNat 64 (4 * 3) + 4#64 = sigPc + BitVec.ofNat 64 (4 * 4) := by
    bv_omega
  rw [hpc4]
  exact condvar_wake_suffix 4 hthreads halign hcv_align hcv_va
    (by simp [PreservesCalleeRegs]) hx0 rfl rfl rfl rfl rfl

/-- Frame-friendly corollary of `condvar_signal` (any `WpMode`). -/
public theorem condvar_signal_frame {m : WpMode} {prog : Arm64.Program}
    {stop : Arm64.Process.MtState → List Arm64.Effect → Prop} {tid : Arm64.Process.Tid}
    {N : AtomSep.MtIris.Namespace} {E : CoPset} {cv sigPc : BitVec 64}
    {P F : MtIPropFor Extra} {rb : MachineRegs} {r : ExclRes}
    (hthreads : prog.threading = .multiThread)
    (halign : sigPc.toNat % 4 = 0) (hsub : N.mask ⊆ E) (hx0 : rb.x0 = cv)
    (hsplit : P ⊢ iprop(codeWords sigPc condvarSignalWords ∗ isCondvar N cv ∗
      erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗ F))
    (hcont : ∀ rb' : MachineRegs, PreservesCalleeRegs rb rb' →
      iprop(regsOwnAt tid rb' ∗ exclMonAt tid none ∗ F) ⊢ wpModeStop m prog stop tid E rb.x30) :
    P ⊢ wpModeStop m prog stop tid E sigPc := by
  have hwand : F ⊢ iprop(∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
      regsOwnAt tid rb' -∗ exclMonAt tid none -∗ wpModeStop m prog stop tid E rb.x30) := by
    refine forall_intro fun rb' => wand_intro_left (elim_pure_in
      (sep_ac (Q := iprop(⌜PreservesCalleeRegs rb rb'⌝ ∗ F)) (by ac_rfl)) fun hpres => ?_)
    refine wand_intro_left (wand_intro_left ?_)
    exact (sep_ac (by ac_rfl)).trans (hcont rb' hpres)
  refine hsplit.trans ((sep_ac (Q := iprop((codeWords sigPc condvarSignalWords ∗ isCondvar N cv ∗
    erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r) ∗ F)) (by ac_rfl)).trans
    ((sep_mono .rfl hwand).trans ((sep_ac (by ac_rfl)).trans
      (condvar_signal hthreads halign hsub hx0))))

/-- `condvar_broadcast(x0 = cv)`: atomically increments `*cv` via `LDADDAL` and
wakes up to `0x7fffffff` (`INT_MAX`) waiters via `FUTEX_WAKE_PRIVATE(cv, 0x7fffffff)`.
Mode-polymorphic (`m : WpMode`) and preserves `PreservesCalleeRegs`. -/
public theorem condvar_broadcast {m : WpMode} {prog : Arm64.Program}
    {stop : Arm64.Process.MtState → List Arm64.Effect → Prop} {tid : Arm64.Process.Tid}
    {N : AtomSep.MtIris.Namespace} {E : CoPset} {cv bcastPc : BitVec 64}
    {rb : MachineRegs} {r : ExclRes}
    (hthreads : prog.threading = .multiThread)
    (halign : bcastPc.toNat % 4 = 0) (hsub : N.mask ⊆ E) (hx0 : rb.x0 = cv) :
    iprop(codeWords (Extra := Extra) bcastPc condvarBroadcastWords ∗
          isCondvar N cv ∗
          erasedTrace ∗
          regsOwnAt tid rb ∗
          exclMonAt tid r ∗
          (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
            regsOwnAt tid rb' -∗ exclMonAt tid none -∗
            wpModeStop m prog stop tid E rb.x30))
      ⊢ wpModeStop m prog stop tid E bcastPc := by
  refine condvar_wake_prefix halign hsub hx0 rfl rfl rfl fun hcv_align hcv_va => ?_
  have hpc3 : bcastPc + 12#64 = bcastPc + BitVec.ofNat 64 (4 * 3) := by bv_omega
  rw [hpc3]
  refine wpModeStop_pure_idx (m := m) 3 halign
    (show condvarBroadcastWords[3]? = some 0x529fffe2#32 from rfl)
    (eval_movz_w2_ffff _ _) ?_
  have hpc4 : bcastPc + BitVec.ofNat 64 (4 * 3) + 4#64 = bcastPc + BitVec.ofNat 64 (4 * 4) := by
    bv_omega
  rw [hpc4]
  refine wpModeStop_pure_idx (m := m) 4 halign
    (show condvarBroadcastWords[4]? = some 0x72afffe2#32 from rfl)
    (eval_movk_w2_7fff _ { rb with x1 := 129#64 }) ?_
  have hpc5 : bcastPc + BitVec.ofNat 64 (4 * 4) + 4#64 = bcastPc + BitVec.ofNat 64 (4 * 5) := by
    bv_omega
  rw [hpc5]
  exact condvar_wake_suffix 5 hthreads halign hcv_align hcv_va
    (by simp [PreservesCalleeRegs]) hx0 rfl rfl rfl rfl rfl

/-- Frame-friendly corollary of `condvar_broadcast` (any `WpMode`). -/
public theorem condvar_broadcast_frame {m : WpMode} {prog : Arm64.Program}
    {stop : Arm64.Process.MtState → List Arm64.Effect → Prop} {tid : Arm64.Process.Tid}
    {N : AtomSep.MtIris.Namespace} {E : CoPset} {cv bcastPc : BitVec 64}
    {P F : MtIPropFor Extra} {rb : MachineRegs} {r : ExclRes}
    (hthreads : prog.threading = .multiThread)
    (halign : bcastPc.toNat % 4 = 0) (hsub : N.mask ⊆ E) (hx0 : rb.x0 = cv)
    (hsplit : P ⊢ iprop(codeWords bcastPc condvarBroadcastWords ∗ isCondvar N cv ∗
      erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗ F))
    (hcont : ∀ rb' : MachineRegs, PreservesCalleeRegs rb rb' →
      iprop(regsOwnAt tid rb' ∗ exclMonAt tid none ∗ F) ⊢ wpModeStop m prog stop tid E rb.x30) :
    P ⊢ wpModeStop m prog stop tid E bcastPc := by
  have hwand : F ⊢ iprop(∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
      regsOwnAt tid rb' -∗ exclMonAt tid none -∗ wpModeStop m prog stop tid E rb.x30) := by
    refine forall_intro fun rb' => wand_intro_left (elim_pure_in
      (sep_ac (Q := iprop(⌜PreservesCalleeRegs rb rb'⌝ ∗ F)) (by ac_rfl)) fun hpres => ?_)
    refine wand_intro_left (wand_intro_left ?_)
    exact (sep_ac (by ac_rfl)).trans (hcont rb' hpres)
  refine hsplit.trans ((sep_ac (Q := iprop((codeWords bcastPc condvarBroadcastWords ∗ isCondvar N cv ∗
    erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r) ∗ F)) (by ac_rfl)).trans
    ((sep_mono .rfl hwand).trans ((sep_ac (by ac_rfl)).trans
      (condvar_broadcast hthreads halign hsub hx0))))

/-- Polymorphic blocking `condvar_wait` with a `▷`-guarded continuation
(ideal for `while (!pred) condvar_wait(...)` Löb induction loops).

Polymorphic over any lock implementation `{Handle : Type} (L : IsLock Handle)`
and any (possibly non-timeless) lock invariant `R : MtIPropFor Extra`.
Namespaces `N` (condvar) and `Nlock` (lock) need not be disjoint (`N.mask ⊆ E`
and `Nlock.mask ⊆ E` suffice because the invariants are never opened simultaneously). -/
public theorem condvar_wait_later {Handle : Type} (L : IsLock (Extra := Extra) Handle)
    {prog : Arm64.Program} {stop : Arm64.Process.MtState → List Arm64.Effect → Prop}
    {tid : Arm64.Process.Tid} {N Nlock : AtomSep.MtIris.Namespace} {E : CoPset}
    {γ : Handle} {cv l waitPc relPc acqPc : BitVec 64}
    {R : MtIPropFor Extra} {rb : MachineRegs} {r : ExclRes}
    (hthreads : prog.threading = .multiThread)
    (halignWait : waitPc.toNat % 4 = 0)
    (halignRel : relPc.toNat % 4 = 0)
    (halignAcq : acqPc.toNat % 4 = 0)
    (hsubCv : N.mask ⊆ E) (hsubLock : Nlock.mask ⊆ E)
    (hx0 : rb.x0 = cv) (hx1 : rb.x1 = l) (hx2 : rb.x2 = relPc) (hx3 : rb.x3 = acqPc) :
    iprop(codeWords waitPc condvarWaitWords ∗
          codeWords relPc L.releaseWords ∗
          codeWords acqPc L.acquireWords ∗
          isCondvar N cv ∗
          L.isLock Nlock γ l R ∗
          erasedTrace ∗
          regsOwnAt tid rb ∗
          exclMonAt tid r ∗
          L.locked γ ∗
          R ∗
          condvarWaitFrame rb.sp ∗
          ▷ (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
            regsOwnAt tid rb' -∗ exclMonAt tid none -∗
            L.locked γ -∗ R -∗ condvarWaitFrame rb.sp -∗
            wpStop prog stop tid E rb.x30))
      ⊢ wpStop prog stop tid E waitPc := by
  let K : MtIPropFor Extra :=
    iprop(∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
      regsOwnAt tid rb' -∗ exclMonAt tid none -∗
      L.locked γ -∗ R -∗ condvarWaitFrame rb.sp -∗
      wpStop prog stop tid E rb.x30)
  unfold isCondvar
  refine elim_pure_in (sep_ac (Q := iprop(⌜cv.toNat % 4 = 0 ∧ cv.toNat + 4 ≤ Arm64.USER_VA_LIMIT⌝ ∗
    (mtCpuLse ∗ (codeWords waitPc condvarWaitWords ∗ codeWords relPc L.releaseWords ∗
     codeWords acqPc L.acquireWords ∗ inv N.mask (condvarInv cv) ∗ L.isLock Nlock γ l R ∗
     erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗ L.locked γ ∗ R ∗
     condvarWaitFrame rb.sp ∗ ▷ K)))) (by ac_rfl)) fun ⟨hcv_align, hcv_va⟩ => ?_
  refine sep_drop_l.trans ?_
  -- Phase 1 (`[0..12]`): save frame, `LDAR` seq, `BLR` to `L.release`
  refine (sep_ac (Q := iprop(codeWords waitPc condvarWaitWords ∗ inv N.mask (condvarInv cv) ∗
    erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗ condvarWaitFrame rb.sp ∗ ▷ K ∗
    (codeWords relPc L.releaseWords ∗ codeWords acqPc L.acquireWords ∗
     L.isLock Nlock γ l R ∗ L.locked γ ∗ R))) (by ac_rfl)).trans ?_
  refine condvar_wait_phase1 halignWait hsubCv hcv_align hx0 hx1 hx2 hx3
    fun _seq rb_rel hr_x0 hr_x19 hr_x20 hr_x21 _hr_x22 hr_sp hr_x30 hr_23 => ?_
  -- Call `L.release` via `IsLock.release_frame_div`
  refine L.release_frame_div (N := Nlock) (γ := γ) (l := l) (R := R) (rb := rb_rel) (r := none)
    hthreads halignRel hsubLock hr_x0
    (F := iprop(codeWords waitPc condvarWaitWords ∗ codeWords acqPc L.acquireWords ∗
      inv N.mask (condvarInv cv) ∗ L.isLock Nlock γ l R ∗ erasedTrace ∗ K ∗
      savedWaitSlots rb.sp rb.x19 rb.x20 rb.x21 rb.x22 rb.x30)) ?_ ?_
  · refine (sep_ac (Q := iprop(erasedTrace ∗ L.isLock Nlock γ l R ∗
      (codeWords waitPc condvarWaitWords ∗ codeWords relPc L.releaseWords ∗
       codeWords acqPc L.acquireWords ∗ inv N.mask (condvarInv cv) ∗
       regsOwnAt tid rb_rel ∗ exclMonAt tid none ∗ L.locked γ ∗ R ∗ K ∗
       savedWaitSlots rb.sp rb.x19 rb.x20 rb.x21 rb.x22 rb.x30))) (by ac_rfl)).trans ?_
    exact (sep_mono pers_dup (sep_mono pers_dup .rfl)).trans (sep_ac (by ac_rfl))
  intro rb_mid hpres_mid
  rw [hr_x30]
  -- Phase 2 (`[13..20]`): `FUTEX_WAIT_PRIVATE`, `BLR` to `L.acquire`
  refine (sep_ac (Q := iprop(codeWords waitPc condvarWaitWords ∗ inv N.mask (condvarInv cv) ∗
    erasedTrace ∗ regsOwnAt tid rb_mid ∗
    (codeWords acqPc L.acquireWords ∗ L.isLock Nlock γ l R ∗ exclMonAt tid none ∗
     L.permit γ ∗ K ∗ savedWaitSlots rb.sp rb.x19 rb.x20 rb.x21 rb.x22 rb.x30))) (by ac_rfl)).trans ?_
  refine condvar_wait_phase2 hthreads halignWait hsubCv hcv_align hcv_va
    (hpres_mid.x19_eq.trans hr_x19) (hpres_mid.x20_eq.trans hr_x20)
    (hpres_mid.x21_eq.trans hr_x21) fun rb_acq ha_x0 ha_sp ha_x30 ha_23 => ?_
  -- Call `L.acquire` via `IsLock.acquire_frame`
  refine L.acquire_frame (N := Nlock) (γ := γ) (l := l) (R := R) (rb := rb_acq) (r := none)
    hthreads halignAcq hsubLock ha_x0
    (F := iprop(codeWords waitPc condvarWaitWords ∗ erasedTrace ∗ K ∗
      savedWaitSlots rb.sp rb.x19 rb.x20 rb.x21 rb.x22 rb.x30)) ?_ ?_
  · refine (sep_ac (Q := iprop(erasedTrace ∗
      (codeWords waitPc condvarWaitWords ∗ codeWords acqPc L.acquireWords ∗
       L.isLock Nlock γ l R ∗ regsOwnAt tid rb_acq ∗ exclMonAt tid none ∗
       L.permit γ ∗ K ∗ savedWaitSlots rb.sp rb.x19 rb.x20 rb.x21 rb.x22 rb.x30)))
      (by ac_rfl)).trans ?_
    exact (sep_mono pers_dup .rfl).trans (sep_ac (by ac_rfl))
  intro rb_epi hpres_epi
  rw [ha_x30]
  -- Phase 3 (`[21..28]`): restore `x19..x22, x30`, pop stack frame, `RET`
  have hepi_sp : rb_epi.sp = rb.sp - 48#64 :=
    hpres_epi.sp_eq.trans (ha_sp.trans (hpres_mid.sp_eq.trans hr_sp))
  refine (sep_ac (Q := iprop(codeWords waitPc condvarWaitWords ∗ erasedTrace ∗
    regsOwnAt tid rb_epi ∗ savedWaitSlots rb.sp rb.x19 rb.x20 rb.x21 rb.x22 rb.x30 ∗
    (exclMonAt tid none ∗ L.locked γ ∗ R ∗ K))) (by ac_rfl)).trans ?_
  refine condvar_wait_phase3 halignWait hepi_sp
    fun rb_fin hf19 hf20 hf21 hf22 hf30 hfsp hf23 => ?_
  have h23 : PreservesX23to29 rb rb_fin :=
    hr_23.trans ((PreservesX23to29.of_callee hpres_mid).trans
      (ha_23.trans ((PreservesX23to29.of_callee hpres_epi).trans hf23)))
  have hpres_fin : PreservesCalleeRegs rb rb_fin :=
    ⟨hf19, hf20, hf21, hf22, h23.1, h23.2.1, h23.2.2.1, h23.2.2.2.1,
     h23.2.2.2.2.1, h23.2.2.2.2.2.1, h23.2.2.2.2.2.2, hf30, hfsp⟩
  refine (sep_ac (Q := iprop((((((K ∗ regsOwnAt tid rb_fin) ∗ exclMonAt tid none) ∗
    L.locked γ) ∗ R) ∗ condvarWaitFrame rb.sp))) (by ac_rfl)).trans ?_
  refine (sep_mono (sep_mono (sep_mono (sep_mono (sep_mono
    ((forall_elim rb_fin).trans (wand_pure_elim hpres_fin)) .rfl) .rfl) .rfl) .rfl) .rfl).trans ?_
  refine (sep_mono (sep_mono (sep_mono (sep_mono wand_elim_left .rfl) .rfl) .rfl) .rfl).trans ?_
  refine (sep_mono (sep_mono (sep_mono wand_elim_left .rfl) .rfl) .rfl).trans ?_
  refine (sep_mono (sep_mono wand_elim_left .rfl) .rfl).trans ?_
  exact (sep_mono wand_elim_left .rfl).trans wand_elim_left

/-- Polymorphic blocking `condvar_wait`: releases lock `L`, waits on `cv` via
`FUTEX_WAIT_PRIVATE`, reacquires `L`, and restores `L.locked γ ∗ R ∗ condvarWaitFrame rb.sp`
with full `PreservesCalleeRegs`. Works for any `L : IsLock Handle` and any
(possibly non-timeless) `R : MtIPropFor Extra`. -/
public theorem condvar_wait {Handle : Type} (L : IsLock (Extra := Extra) Handle)
    {prog : Arm64.Program} {stop : Arm64.Process.MtState → List Arm64.Effect → Prop}
    {tid : Arm64.Process.Tid} {N Nlock : AtomSep.MtIris.Namespace} {E : CoPset}
    {γ : Handle} {cv l waitPc relPc acqPc : BitVec 64}
    {R : MtIPropFor Extra} {rb : MachineRegs} {r : ExclRes}
    (hthreads : prog.threading = .multiThread)
    (halignWait : waitPc.toNat % 4 = 0)
    (halignRel : relPc.toNat % 4 = 0)
    (halignAcq : acqPc.toNat % 4 = 0)
    (hsubCv : N.mask ⊆ E) (hsubLock : Nlock.mask ⊆ E)
    (hx0 : rb.x0 = cv) (hx1 : rb.x1 = l) (hx2 : rb.x2 = relPc) (hx3 : rb.x3 = acqPc) :
    iprop(codeWords waitPc condvarWaitWords ∗
          codeWords relPc L.releaseWords ∗
          codeWords acqPc L.acquireWords ∗
          isCondvar N cv ∗
          L.isLock Nlock γ l R ∗
          erasedTrace ∗
          regsOwnAt tid rb ∗
          exclMonAt tid r ∗
          L.locked γ ∗
          R ∗
          condvarWaitFrame rb.sp ∗
          (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
            regsOwnAt tid rb' -∗ exclMonAt tid none -∗
            L.locked γ -∗ R -∗ condvarWaitFrame rb.sp -∗
            wpStop prog stop tid E rb.x30))
      ⊢ wpStop prog stop tid E waitPc :=
  ((sep_ac (Q := iprop((∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
      regsOwnAt tid rb' -∗ exclMonAt tid none -∗
      L.locked γ -∗ R -∗ condvarWaitFrame rb.sp -∗
      wpStop prog stop tid E rb.x30) ∗
    (codeWords waitPc condvarWaitWords ∗ codeWords relPc L.releaseWords ∗
     codeWords acqPc L.acquireWords ∗ isCondvar N cv ∗ L.isLock Nlock γ l R ∗
     erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗ L.locked γ ∗ R ∗
     condvarWaitFrame rb.sp))) (by ac_rfl)).trans
    ((sep_mono later_intro .rfl).trans (sep_ac (by ac_rfl)))).trans
    (condvar_wait_later L hthreads halignWait halignRel halignAcq hsubCv hsubLock hx0 hx1 hx2 hx3)

/-- Frame-friendly corollary of `condvar_wait`. -/
public theorem condvar_wait_frame {Handle : Type} (L : IsLock (Extra := Extra) Handle)
    {prog : Arm64.Program} {stop : Arm64.Process.MtState → List Arm64.Effect → Prop}
    {tid : Arm64.Process.Tid} {N Nlock : AtomSep.MtIris.Namespace} {E : CoPset}
    {γ : Handle} {cv l waitPc relPc acqPc : BitVec 64}
    {R P F : MtIPropFor Extra} {rb : MachineRegs} {r : ExclRes}
    (hthreads : prog.threading = .multiThread)
    (halignWait : waitPc.toNat % 4 = 0)
    (halignRel : relPc.toNat % 4 = 0)
    (halignAcq : acqPc.toNat % 4 = 0)
    (hsubCv : N.mask ⊆ E) (hsubLock : Nlock.mask ⊆ E)
    (hx0 : rb.x0 = cv) (hx1 : rb.x1 = l) (hx2 : rb.x2 = relPc) (hx3 : rb.x3 = acqPc)
    (hsplit : P ⊢ iprop(codeWords waitPc condvarWaitWords ∗
      codeWords relPc L.releaseWords ∗ codeWords acqPc L.acquireWords ∗
      isCondvar N cv ∗ L.isLock Nlock γ l R ∗ erasedTrace ∗
      regsOwnAt tid rb ∗ exclMonAt tid r ∗ L.locked γ ∗ R ∗
      condvarWaitFrame rb.sp ∗ F))
    (hcont : ∀ rb' : MachineRegs, PreservesCalleeRegs rb rb' →
      iprop(regsOwnAt tid rb' ∗ exclMonAt tid none ∗ L.locked γ ∗ R ∗
        condvarWaitFrame rb.sp ∗ F) ⊢ wpStop prog stop tid E rb.x30) :
    P ⊢ wpStop prog stop tid E waitPc := by
  have hwand : F ⊢ iprop(∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
      regsOwnAt tid rb' -∗ exclMonAt tid none -∗ L.locked γ -∗ R -∗
      condvarWaitFrame rb.sp -∗ wpStop prog stop tid E rb.x30) := by
    refine forall_intro fun rb' => wand_intro_left (elim_pure_in
      (sep_ac (Q := iprop(⌜PreservesCalleeRegs rb rb'⌝ ∗ F)) (by ac_rfl)) fun hpres => ?_)
    refine wand_intro_left (wand_intro_left (wand_intro_left (wand_intro_left (wand_intro_left ?_))))
    exact (sep_ac (by ac_rfl)).trans (hcont rb' hpres)
  refine hsplit.trans ((sep_ac (Q := iprop((codeWords waitPc condvarWaitWords ∗
    codeWords relPc L.releaseWords ∗ codeWords acqPc L.acquireWords ∗
    isCondvar N cv ∗ L.isLock Nlock γ l R ∗ erasedTrace ∗
    regsOwnAt tid rb ∗ exclMonAt tid r ∗ L.locked γ ∗ R ∗
    condvarWaitFrame rb.sp) ∗ F)) (by ac_rfl)).trans
    ((sep_mono .rfl hwand).trans ((sep_ac (by ac_rfl)).trans
      (condvar_wait L hthreads halignWait halignRel halignAcq hsubCv hsubLock hx0 hx1 hx2 hx3))))

/-- POSIX `while (!pred) condvar_wait(...)` loop combinator over any
`L : IsLock Handle` and any (possibly non-timeless) lock invariant `R`.

Hides Löb induction completely: the loop body `hiter` receives a retry wand that
invokes `condvar_wait` at `waitPc` and supplies the unguarded loop continuation
back to `loopPc` upon return, supporting both direct tail-returns (`rb_w.x30 = loopPc`)
and `BL waitPc; B loopPc` loops. -/
public theorem condvar_wait_loop {Handle : Type} (L : IsLock (Extra := Extra) Handle)
    {prog : Arm64.Program} {stop : Arm64.Process.MtState → List Arm64.Effect → Prop}
    {tid : Arm64.Process.Tid} {N Nlock : AtomSep.MtIris.Namespace} {E : CoPset}
    {γ : Handle} {cv l waitPc relPc acqPc loopPc : BitVec 64}
    {R : MtIPropFor Extra} (Inv : MachineRegs → ExclRes → MtIPropFor Extra)
    (hthreads : prog.threading = .multiThread)
    (halignWait : waitPc.toNat % 4 = 0)
    (halignRel : relPc.toNat % 4 = 0)
    (halignAcq : acqPc.toNat % 4 = 0)
    (hsubCv : N.mask ⊆ E) (hsubLock : Nlock.mask ⊆ E)
    (hiter : ∀ (rb : MachineRegs) (r : ExclRes),
      iprop(codeWords waitPc condvarWaitWords ∗
            codeWords relPc L.releaseWords ∗
            codeWords acqPc L.acquireWords ∗
            isCondvar N cv ∗
            L.isLock Nlock γ l R ∗
            erasedTrace ∗
            regsOwnAt tid rb ∗
            exclMonAt tid r ∗
            L.locked γ ∗
            R ∗
            Inv rb r ∗
            (∀ (rb_w : MachineRegs) (r_w : ExclRes) (F : MtIPropFor Extra),
              ⌜rb_w.x0 = cv ∧ rb_w.x1 = l ∧ rb_w.x2 = relPc ∧ rb_w.x3 = acqPc⌝ -∗
              regsOwnAt tid rb_w -∗ exclMonAt tid r_w -∗
              L.locked γ -∗ R -∗ condvarWaitFrame rb_w.sp -∗ F -∗
              (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb_w rb'⌝ -∗
                regsOwnAt tid rb' -∗ exclMonAt tid none -∗
                L.locked γ -∗ R -∗ condvarWaitFrame rb_w.sp -∗ F -∗
                (∀ (rb_next : MachineRegs) (r_next : ExclRes),
                  regsOwnAt tid rb_next -∗ exclMonAt tid r_next -∗
                  L.locked γ -∗ R -∗ Inv rb_next r_next -∗
                  wpStop prog stop tid E loopPc) -∗
                wpStop prog stop tid E rb_w.x30) -∗
              wpStop prog stop tid E waitPc))
        ⊢ wpStop prog stop tid E loopPc) :
    ∀ (rb : MachineRegs) (r : ExclRes),
      iprop(codeWords waitPc condvarWaitWords ∗
            codeWords relPc L.releaseWords ∗
            codeWords acqPc L.acquireWords ∗
            isCondvar N cv ∗
            L.isLock Nlock γ l R ∗
            erasedTrace ∗
            regsOwnAt tid rb ∗
            exclMonAt tid r ∗
            L.locked γ ∗
            R ∗
            Inv rb r)
        ⊢ wpStop prog stop tid E loopPc := by
  let Ctx : MtIPropFor Extra :=
    iprop(codeWords waitPc condvarWaitWords ∗ codeWords relPc L.releaseWords ∗
      codeWords acqPc L.acquireWords ∗ isCondvar N cv ∗ L.isLock Nlock γ l R ∗ erasedTrace)
  haveI : Persistent Ctx := by dsimp only [Ctx]; infer_instance
  let LoopK : MtIPropFor Extra :=
    iprop(∀ (rb : MachineRegs) (r : ExclRes),
      regsOwnAt tid rb -∗ exclMonAt tid r -∗ L.locked γ -∗ R -∗ Inv rb r -∗
      wpStop prog stop tid E loopPc)
  have hloeb : (iprop(emp) : MtIPropFor Extra) ⊢ iprop(Ctx -∗ LoopK) := by
    refine mtU_loeb ?_
    refine wand_intro_left ?_
    refine forall_intro fun rb => forall_intro fun r =>
      wand_intro_left (wand_intro_left (wand_intro_left (wand_intro_left (wand_intro_left ?_))))
    have hretry : iprop(Ctx ∗ ▷ (Ctx -∗ LoopK)) ⊢
        iprop(∀ (rb_w : MachineRegs) (r_w : ExclRes) (F : MtIPropFor Extra),
          ⌜rb_w.x0 = cv ∧ rb_w.x1 = l ∧ rb_w.x2 = relPc ∧ rb_w.x3 = acqPc⌝ -∗
          regsOwnAt tid rb_w -∗ exclMonAt tid r_w -∗
          L.locked γ -∗ R -∗ condvarWaitFrame rb_w.sp -∗ F -∗
          (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb_w rb'⌝ -∗
            regsOwnAt tid rb' -∗ exclMonAt tid none -∗
            L.locked γ -∗ R -∗ condvarWaitFrame rb_w.sp -∗ F -∗
            LoopK -∗ wpStop prog stop tid E rb_w.x30) -∗
          wpStop prog stop tid E waitPc) := by
      refine forall_intro fun rb_w => forall_intro fun r_w => forall_intro fun F => ?_
      refine wand_intro_left (elim_pure_in (sep_ac (Q := iprop(
        ⌜rb_w.x0 = cv ∧ rb_w.x1 = l ∧ rb_w.x2 = relPc ∧ rb_w.x3 = acqPc⌝ ∗
        (Ctx ∗ ▷ (Ctx -∗ LoopK)))) (by ac_rfl)) fun ⟨hx0, hx1, hx2, hx3⟩ => ?_)
      refine wand_intro_left (wand_intro_left (wand_intro_left (wand_intro_left
        (wand_intro_left (wand_intro_left (wand_intro_left ?_))))))
      let Kret : MtIPropFor Extra :=
        iprop(∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb_w rb'⌝ -∗
          regsOwnAt tid rb' -∗ exclMonAt tid none -∗
          L.locked γ -∗ R -∗ condvarWaitFrame rb_w.sp -∗ F -∗ LoopK -∗
          wpStop prog stop tid E rb_w.x30)
      have hlater : iprop(▷ (Ctx -∗ LoopK) ∗ Ctx ∗ F ∗ Kret) ⊢
          iprop(▷ (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb_w rb'⌝ -∗
            regsOwnAt tid rb' -∗ exclMonAt tid none -∗
            L.locked γ -∗ R -∗ condvarWaitFrame rb_w.sp -∗
            wpStop prog stop tid E rb_w.x30)) := by
        refine (sep_mono .rfl (later_intro (P := iprop(Ctx ∗ F ∗ Kret)))).trans ?_
        refine later_sep.2.trans (later_mono ?_)
        refine (sep_ac (Q := iprop(((Ctx -∗ LoopK) ∗ Ctx) ∗ (F ∗ Kret))) (by ac_rfl)).trans ?_
        refine (sep_mono wand_elim_left .rfl).trans ?_
        refine forall_intro fun rb' => wand_intro_left (elim_pure_in (sep_ac (Q := iprop(
          ⌜PreservesCalleeRegs rb_w rb'⌝ ∗ (LoopK ∗ F ∗ Kret))) (by ac_rfl)) fun hpres => ?_)
        refine wand_intro_left (wand_intro_left (wand_intro_left (wand_intro_left (wand_intro_left ?_))))
        refine (sep_ac (Q := iprop(((((((Kret ∗ regsOwnAt tid rb') ∗ exclMonAt tid none) ∗
          L.locked γ) ∗ R) ∗ condvarWaitFrame rb_w.sp) ∗ F) ∗ LoopK)) (by ac_rfl)).trans ?_
        refine (sep_mono (sep_mono (sep_mono (sep_mono (sep_mono (sep_mono (sep_mono
          ((forall_elim rb').trans (wand_pure_elim hpres)) .rfl) .rfl) .rfl) .rfl) .rfl) .rfl) .rfl).trans ?_
        refine (sep_mono (sep_mono (sep_mono (sep_mono (sep_mono (sep_mono
          wand_elim_left .rfl) .rfl) .rfl) .rfl) .rfl) .rfl).trans ?_
        refine (sep_mono (sep_mono (sep_mono (sep_mono (sep_mono
          wand_elim_left .rfl) .rfl) .rfl) .rfl) .rfl).trans ?_
        refine (sep_mono (sep_mono (sep_mono (sep_mono wand_elim_left .rfl) .rfl) .rfl) .rfl).trans ?_
        refine (sep_mono (sep_mono (sep_mono wand_elim_left .rfl) .rfl) .rfl).trans ?_
        refine (sep_mono (sep_mono wand_elim_left .rfl) .rfl).trans ?_
        exact (sep_mono wand_elim_left .rfl).trans wand_elim_left
      refine (sep_ac (Q := iprop(Ctx ∗
        (regsOwnAt tid rb_w ∗ exclMonAt tid r_w ∗ L.locked γ ∗ R ∗ condvarWaitFrame rb_w.sp ∗
         (▷ (Ctx -∗ LoopK) ∗ F ∗ Kret)))) (by dsimp only [Kret]; ac_rfl)).trans ?_
      refine (sep_mono pers_dup .rfl).trans ?_
      refine (sep_ac (Q := iprop((Ctx ∗ regsOwnAt tid rb_w ∗ exclMonAt tid r_w ∗
        L.locked γ ∗ R ∗ condvarWaitFrame rb_w.sp) ∗
        (▷ (Ctx -∗ LoopK) ∗ Ctx ∗ F ∗ Kret))) (by ac_rfl)).trans ?_
      exact (sep_mono .rfl hlater).trans ((sep_ac (by dsimp only [Ctx]; ac_rfl)).trans
        (condvar_wait_later L hthreads halignWait halignRel halignAcq hsubCv hsubLock hx0 hx1 hx2 hx3))
    refine (sep_ac (Q := iprop(Ctx ∗ (▷ (Ctx -∗ LoopK) ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
      L.locked γ ∗ R ∗ Inv rb r))) (by ac_rfl)).trans ?_
    refine (sep_mono pers_dup .rfl).trans ?_
    refine (sep_ac (Q := iprop((Ctx ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗ L.locked γ ∗ R ∗ Inv rb r) ∗
      (Ctx ∗ ▷ (Ctx -∗ LoopK)))) (by ac_rfl)).trans ?_
    exact (sep_mono .rfl hretry).trans ((sep_ac (by dsimp only [Ctx, LoopK]; ac_rfl)).trans (hiter rb r))
  intro rb r
  refine (sep_ac (Q := iprop(Ctx ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗ L.locked γ ∗ R ∗ Inv rb r))
    (by dsimp only [Ctx]; ac_rfl)).trans ?_
  refine (emp_sep.2.trans (sep_mono hloeb .rfl)).trans ?_
  refine (sep_ac (Q := iprop(((((((Ctx -∗ LoopK) ∗ Ctx) ∗ regsOwnAt tid rb) ∗
    exclMonAt tid r) ∗ L.locked γ) ∗ R) ∗ Inv rb r)) (by ac_rfl)).trans ?_
  refine (sep_mono (sep_mono (sep_mono (sep_mono (sep_mono
    wand_elim_left .rfl) .rfl) .rfl) .rfl) .rfl).trans ?_
  refine (sep_mono (sep_mono (sep_mono (sep_mono (sep_mono
    ((forall_elim rb).trans (forall_elim r)) .rfl) .rfl) .rfl) .rfl) .rfl).trans ?_
  refine (sep_mono (sep_mono (sep_mono (sep_mono wand_elim_left .rfl) .rfl) .rfl) .rfl).trans ?_
  refine (sep_mono (sep_mono (sep_mono wand_elim_left .rfl) .rfl) .rfl).trans ?_
  refine (sep_mono (sep_mono wand_elim_left .rfl) .rfl).trans ?_
  exact (sep_mono wand_elim_left .rfl).trans wand_elim_left

end CondvarSpecs

end ProofLib.Arm64.Concurrent.Lib
