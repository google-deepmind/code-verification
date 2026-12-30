/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.ABI.V2
public import VerifiedLibraries.Musl.Proofs.TsdDefs
import ProofLib.Arm64.ABI.FrameAuto

/-!
# Reusable Single-Threaded `pthread` State Predicates & Contracts (`VerifiedLibraries.Musl.Proofs.Pthread.Defs`)

Shared separation-logic ownership predicates and AAPCS64 `AbiSpec` contracts for stock Zig 0.17.1
/ musl 1.2.5 single-threaded `pthread` primitives:
1. One-time initialization (`PthreadOnceInv`, `pthreadOnceInitSpec`, `doCleanup{Push,Pop}Spec`,
   `pthreadCleanup{Push,PopNoop}Spec`, `pthreadOnce{WithCleanup,Spec,RealSpec}`).
2. Mutexes (`MutexHeader`, `MutexOwn`, `pthreadMutex{InitUnaligned,Init,Destroy,Lock,Unlock}Spec`).
3. Read-write locks, PTC lock, & thread attributes (`RwlockHeader`, `RwlockOwn`, `PtcLockFree`,
   `PtcLockHeld`, `pthreadRwlock{InitUnaligned,Init,Destroy,Tryrdlock,Timedrdlock,Rdlock,
   Trywrlock,Timedwrlock,Wrlock,Unlock}Spec`, `acquirePtcSpec`, `releasePtcSpec`,
   `pthreadAttr{Init,InitExact,Setstacksize,Destroy}Spec`).
4. Thread-specific data (`TsdKeyArray`, `findFreeTsdKey`, `pthread{Getspecific,GetspecificFrac,
   Setspecific,KeyCreate}Spec`, `nodtorSpec`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Pthread

open Arm64 Arm64.Process AtomSep AtomSep.Pure AtomSep.ABI.V2
open VerifiedLibraries.Musl

public section

/-! ## 1. `pthread_once` & Cleanup Hooks -/

/-- One-shot `pthread_once_t` control-word invariant: either uninitialized (`0`, full ownership
    paired with `PreInv`) or completed (`2`, discarded/persistent ownership paired with
    persistent `DoneInv`). -/
@[expose] def PthreadOnceInv (oncePtr : BitVec 64) (PreInv DoneInv : SepProp) : SepProp :=
  ⌜oncePtr ≠ 0#64 ∧ oncePtr.toNat % 4 = 0 ∧ oncePtr.toNat + 4 ≤ 2 ^ 64⌝ ∗
  ((ptsToU32 oncePtr .full 0#32 ∗ PreInv) ∨ₛ (ptsToU32 oncePtr .discarded 2#32 ∗ DoneInv))

/-- Contract for the `void (*init_routine)(void)` callback passed to `pthread_once`: consumes
    `PreInv` alongside borrowed auxiliary state `R_aux` and establishes `DoneInv` while preserving
    `R_aux`. -/
@[expose] def pthreadOnceInitSpec (stackNeed : Nat) (PreInv DoneInv R_aux : SepProp) : AbiSpec where
  stackNeed := stackNeed
  pre := fun _ => PreInv ∗ R_aux
  post := fun _ _ => DoneInv ∗ R_aux

/-- Parameterized contract for `__do_cleanup_push(cb)`: transitions `CleanState` plus the
    8-byte `cb->__prev` slot (`cb + 0x10`) into the active cleanup-frame state `CleanActive cb`. -/
@[expose] def doCleanupPushSpec (CleanState : SepProp) (CleanActive : BitVec 64 → SepProp)
    (cb : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = cb⌝ ∗ CleanState ∗ ptsToUninit (cb + 0x10#64) 8
  post := fun _ _ => CleanActive cb

/-- Parameterized contract for `__do_cleanup_pop(cb)`: transitions `CleanActive cb` back to
    `CleanState` and releases the 8-byte `cb->__prev` slot (`cb + 0x10`). -/
@[expose] def doCleanupPopSpec (CleanState : SepProp) (CleanActive : BitVec 64 → SepProp)
    (cb : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = cb⌝ ∗ CleanActive cb
  post := fun _ _ => CleanState ∗ ptsToUninit (cb + 0x10#64) 8

/-- Weak `ret` stub contract for `__do_cleanup_push` / `__do_cleanup_pop`. -/
@[expose] def doCleanupStubSpec : AbiSpec where
  stackNeed := 0
  pre := fun _ => emp
  post := fun _ _ => emp

/-- Real `pthread_create.o` `__do_cleanup_push(cb)` contract threading `CancelBufAt tp`. -/
@[expose] def doCleanupPushRealSpec (tp oldCb cb : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = cb ∧ (tp - 0x60#64).toNat + 8 ≤ 2 ^ 64 ∧ (cb + 0x10#64).toNat + 8 ≤ 2 ^ 64⌝ ∗
    tpidrOwn .discarded tp ∗ CancelBufAt tp oldCb ∗ ptsToUninit (cb + 0x10#64) 8
  post := fun _ _ =>
    tpidrOwn .discarded tp ∗ CancelBufAt tp cb ∗ ptsToU64 (cb + 0x10#64) .full oldCb

/-- Real `pthread_create.o` `__do_cleanup_pop(cb)` contract restoring `CancelBufAt tp`. -/
@[expose] def doCleanupPopRealSpec (tp oldCb cb : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = cb ∧ (tp - 0x60#64).toNat + 8 ≤ 2 ^ 64 ∧ (cb + 0x10#64).toNat + 8 ≤ 2 ^ 64⌝ ∗
    tpidrOwn .discarded tp ∗ CancelBufAt tp cb ∗ ptsToU64 (cb + 0x10#64) .full oldCb
  post := fun _ _ =>
    tpidrOwn .discarded tp ∗ CancelBufAt tp oldCb ∗ ptsToU64 (cb + 0x10#64) .full oldCb

/-- Parameterized `_pthread_cleanup_push(cb, fn, arg)` contract. -/
@[expose] def pthreadCleanupPushSpec (CleanState : SepProp) (CleanActive : BitVec 64 → SepProp)
    (cb : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = cb ∧ cb ≠ 0#64 ∧ cb.toNat % 8 = 0 ∧ cb.toNat + 16 ≤ 2 ^ 64⌝ ∗
    CleanState ∗ ptsToUninit cb 16 ∗ ptsToUninit (cb + 0x10#64) 8
  post := fun rb _ =>
    ptsTo cb .full (leBytes64 rb.x1 ++ leBytes64 rb.x2) ∗ CleanActive cb

/-- Parameterized `_pthread_cleanup_pop(cb, execute = 0)` contract. -/
@[expose] def pthreadCleanupPopNoopSpec (CleanState : SepProp) (CleanActive : BitVec 64 → SepProp)
    (cb : BitVec 64) : AbiSpec where
  stackNeed := 32
  pre := fun rb =>
    ⌜rb.x0 = cb ∧ rb.x1.truncate 32 = 0#32⌝ ∗ CleanActive cb
  post := fun _ _ => CleanState ∗ ptsToUninit (cb + 0x10#64) 8

/-- Parameterized `__pthread_once_full(oncePtr, initFn)` first-call (`0 -> 2`) contract. -/
@[expose] def pthreadOnceFullZeroSpec (oncePtr initFn : BitVec 64) (initStackNeed : Nat)
    (CleanState PreInv DoneInv R_aux : SepProp) : AbiSpec where
  stackNeed := 80 + max 32 initStackNeed
  pre := fun rb =>
    ⌜rb.x0 = oncePtr ∧ rb.x1 = initFn ∧
      oncePtr ≠ 0#64 ∧ oncePtr.toNat % 4 = 0 ∧ oncePtr.toNat + 4 ≤ 2 ^ 64⌝ ∗
    ptsToU32 oncePtr .full 0#32 ∗ CleanState ∗ PreInv ∗ R_aux
  post := fun _ _ =>
    ptsToU32 oncePtr .discarded 2#32 ∗ CleanState ∗ DoneInv ∗ R_aux

/-- Parameterized `pthread_once(oncePtr, initFn)` contract threading an arbitrary cleanup-hook
    state `CleanState` alongside `PthreadOnceInv` and `R_aux`. -/
@[expose] def pthreadOnceWithCleanupSpec (oncePtr initFn : BitVec 64) (initStackNeed : Nat)
    (CleanState PreInv DoneInv R_aux : SepProp) : AbiSpec where
  stackNeed := 96 + max 32 initStackNeed
  pre := fun rb =>
    ⌜rb.x0 = oncePtr ∧ rb.x1 = initFn⌝ ∗
    PthreadOnceInv oncePtr PreInv DoneInv ∗ CleanState ∗ R_aux
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
    PthreadOnceInv oncePtr PreInv DoneInv ∗ DoneInv ∗ CleanState ∗ R_aux

/-- `pthread_once(oncePtr, initFn)` contract for weak-stub cleanup hooks (`CleanState = emp`). -/
@[expose] def pthreadOnceSpec (oncePtr initFn : BitVec 64) (initStackNeed : Nat)
    (PreInv DoneInv R_aux : SepProp) : AbiSpec where
  stackNeed := 96 + max 32 initStackNeed
  pre := fun rb =>
    ⌜rb.x0 = oncePtr ∧ rb.x1 = initFn⌝ ∗
    PthreadOnceInv oncePtr PreInv DoneInv ∗ R_aux
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
    PthreadOnceInv oncePtr PreInv DoneInv ∗ DoneInv ∗ R_aux

/-- `pthread_once(oncePtr, initFn)` contract for `pthread_create.o` real cleanup hooks threading
    `tpidrOwn .discarded tp ∗ CancelBufAt tp oldCb`. -/
@[expose] def pthreadOnceRealSpec (oncePtr initFn tp oldCb : BitVec 64) (initStackNeed : Nat)
    (PreInv DoneInv R_aux : SepProp) : AbiSpec where
  stackNeed := 96 + max 32 initStackNeed
  pre := fun rb =>
    ⌜rb.x0 = oncePtr ∧ rb.x1 = initFn ∧ (tp - 0x60#64).toNat + 8 ≤ 2 ^ 64⌝ ∗
    PthreadOnceInv oncePtr PreInv DoneInv ∗
    tpidrOwn .discarded tp ∗ CancelBufAt tp oldCb ∗ R_aux
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
    PthreadOnceInv oncePtr PreInv DoneInv ∗ DoneInv ∗
    tpidrOwn .discarded tp ∗ CancelBufAt tp oldCb ∗ R_aux

/-! ## 2. `pthread_mutex_*` -/

/-- First 3 words (`_m_type = 0`, `_m_lock = lockWord`, `_m_waiters = 0`) of a normal
    single-threaded `pthread_mutex_t`. -/
@[expose] def MutexHeader (lockPtr : BitVec 64) (lockWord : BitVec 32) : SepProp :=
  ptsToU32 lockPtr .full 0#32 ∗
  ptsToU32 (lockPtr + 4#64) .full lockWord ∗
  ptsToU32 (lockPtr + 8#64) .full 0#32

/-- Full 40-byte 8-byte-aligned ownership of a normal single-threaded `pthread_mutex_t`
    (`0#32` unlocked, `0x10#32` locked). -/
@[expose] def MutexOwn (lockPtr : BitVec 64) (lockWord : BitVec 32) : SepProp :=
  ⌜lockPtr ≠ 0#64 ∧ lockPtr.toNat % 8 = 0 ∧ lockPtr.toNat + 40 ≤ 2 ^ 64⌝ ∗
  MutexHeader lockPtr lockWord ∗
  ptsToUninit (lockPtr + 12#64) 28

/-- `pthread_mutex_init(lock, NULL)` unaligned contract: zeroes all 40 bytes and returns `0`. -/
@[expose] def pthreadMutexInitUnalignedSpec (lockPtr : BitVec 64) : AbiSpec where
  stackNeed := 48
  pre := fun rb =>
    ⌜rb.x0 = lockPtr ∧ rb.x1 = 0#64 ∧ lockPtr.toNat + 40 ≤ 2 ^ 64⌝ ∗
    ptsToUninit lockPtr 40
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
    ptsTo lockPtr .full (List.replicate 40 0#8)

/-- `pthread_mutex_init(lock, NULL)` aligned contract producing `MutexOwn lock 0#32`. -/
@[expose] def pthreadMutexInitSpec (lockPtr : BitVec 64) : AbiSpec where
  stackNeed := 48
  pre := fun rb =>
    ⌜rb.x0 = lockPtr ∧ rb.x1 = 0#64 ∧
      lockPtr ≠ 0#64 ∧ lockPtr.toNat % 8 = 0 ∧ lockPtr.toNat + 40 ≤ 2 ^ 64⌝ ∗
    ptsToUninit lockPtr 40
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
    MutexOwn lockPtr 0#32

/-- `pthread_mutex_destroy(lock)` contract on an unlocked normal `MutexOwn lock 0#32`, releasing
    all 40 bytes back as `ptsToUninit lock 40`. -/
@[expose] def pthreadMutexDestroySpec (lockPtr : BitVec 64) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0 = lockPtr⌝ ∗
    MutexOwn lockPtr 0#32
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
    ptsToUninit lockPtr 40

/-- Uncontended `pthread_mutex_lock(lock)` fast-path contract (`0#32 -> 0x10#32`). -/
@[expose] def pthreadMutexLockSpec (lockPtr : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = lockPtr ∧ lockPtr ≠ 0#64 ∧ lockPtr.toNat % 8 = 0 ∧ lockPtr.toNat + 12 ≤ 2 ^ 64⌝ ∗
    MutexHeader lockPtr 0#32
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
    MutexHeader lockPtr 0x10#32

/-- Uncontended `pthread_mutex_unlock(lock)` fast-path contract (`0x10#32 -> 0#32`). -/
@[expose] def pthreadMutexUnlockSpec (lockPtr : BitVec 64) : AbiSpec where
  stackNeed := 96
  pre := fun rb =>
    ⌜rb.x0 = lockPtr ∧ lockPtr ≠ 0#64 ∧ lockPtr.toNat % 8 = 0 ∧ lockPtr.toNat + 12 ≤ 2 ^ 64⌝ ∗
    MutexHeader lockPtr 0x10#32
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
    MutexHeader lockPtr 0#32

/-! ## 3. `pthread_rwlock_*`, `__acquire_ptc`/`__release_ptc`, & `pthread_attr_*` -/

/-- First 3 words (`_rw_lock = lockWord`, `_rw_waiters = 0`, `_rw_shared = 0`) of a
    single-threaded `pthread_rwlock_t`. -/
@[expose] def RwlockHeader (lockPtr : BitVec 64) (lockWord : BitVec 32) : SepProp :=
  ptsToU32 lockPtr .full lockWord ∗
  ptsToU32 (lockPtr + 4#64) .full 0#32 ∗
  ptsToU32 (lockPtr + 8#64) .full 0#32

/-- Full 56-byte 8-byte-aligned ownership of a single-threaded `pthread_rwlock_t`. -/
@[expose] def RwlockOwn (lockPtr : BitVec 64) (lockWord : BitVec 32) : SepProp :=
  ⌜lockPtr ≠ 0#64 ∧ lockPtr.toNat % 8 = 0 ∧ lockPtr.toNat + 56 ≤ 2 ^ 64⌝ ∗
  RwlockHeader lockPtr lockWord ∗
  ptsToUninit (lockPtr + 12#64) 44

/-- Unlocked state of musl's internal `.bss.lock` (`__acquire_ptc` / `__release_ptc`). -/
@[expose] def PtcLockFree (ptcLockAddr : BitVec 64) : SepProp :=
  RwlockHeader ptcLockAddr 0#32

/-- Read-locked state (`1`) of musl's internal `.bss.lock` (`__acquire_ptc` / `__release_ptc`). -/
@[expose] def PtcLockHeld (ptcLockAddr : BitVec 64) : SepProp :=
  RwlockHeader ptcLockAddr 1#32

/-- Next lock word written by `pthread_rwlock_unlock`: `0#32` when write-locked (`0x7fffffff`)
    or releasing the last reader (`1`), else `cur - 1#32`. -/
@[expose] def rwlockUnlockNext (cur : BitVec 32) : BitVec 32 :=
  if cur = 0x7fffffff#32 then 0#32 else cur - 1#32

/-- `pthread_rwlock_init(rw, NULL)` unaligned contract: zeroes all 56 bytes and returns `0`. -/
@[expose] def pthreadRwlockInitUnalignedSpec (lockPtr : BitVec 64) : AbiSpec where
  stackNeed := 64
  pre := fun rb =>
    ⌜rb.x0 = lockPtr ∧ rb.x1 = 0#64 ∧ lockPtr.toNat + 56 ≤ 2 ^ 64⌝ ∗
    ptsToUninit lockPtr 56
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
    ptsTo lockPtr .full (List.replicate 56 0#8)

/-- `pthread_rwlock_init(rw, NULL)` aligned contract producing `RwlockOwn lockPtr 0#32`. -/
@[expose] def pthreadRwlockInitSpec (lockPtr : BitVec 64) : AbiSpec where
  stackNeed := 64
  pre := fun rb =>
    ⌜rb.x0 = lockPtr ∧ rb.x1 = 0#64 ∧
      lockPtr ≠ 0#64 ∧ lockPtr.toNat % 8 = 0 ∧ lockPtr.toNat + 56 ≤ 2 ^ 64⌝ ∗
    ptsToUninit lockPtr 56
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
    RwlockOwn lockPtr 0#32

/-- `pthread_rwlock_destroy(rw)` contract (2-insn no-op returning `0`). -/
@[expose] def pthreadRwlockDestroySpec : AbiSpec where
  stackNeed := 0
  pre := fun _ => emp
  post := fun _ rb' => ⌜rb'.x0 = 0#64⌝

/-- Uncontended `pthread_rwlock_tryrdlock(rw)` for any non-write-locked, non-saturated `cur`. -/
@[expose] def pthreadRwlockTryrdlockSpec (lockPtr : BitVec 64) (cur : BitVec 32) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = lockPtr ∧ lockPtr.toNat % 4 = 0 ∧ lockPtr.toNat + 4 ≤ 2 ^ 64 ∧
      (cur &&& 0x7fffffff#32) ≠ 0x7ffffffe#32 ∧ (cur &&& 0x7fffffff#32) ≠ 0x7fffffff#32⌝ ∗
    ptsToU32 lockPtr .full cur
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
    ptsToU32 lockPtr .full (cur + 1#32)

/-- Uncontended `__pthread_rwlock_timedrdlock(rw, at)` for any non-saturated `cur`. -/
@[expose] def pthreadRwlockTimedrdlockSpec (lockPtr : BitVec 64) (cur : BitVec 32) : AbiSpec where
  stackNeed := 48
  pre := fun rb =>
    ⌜rb.x0 = lockPtr ∧ lockPtr.toNat % 4 = 0 ∧ lockPtr.toNat + 4 ≤ 2 ^ 64 ∧
      (cur &&& 0x7fffffff#32) ≠ 0x7ffffffe#32 ∧ (cur &&& 0x7fffffff#32) ≠ 0x7fffffff#32⌝ ∗
    ptsToU32 lockPtr .full cur
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
    ptsToU32 lockPtr .full (cur + 1#32)

/-- Uncontended `pthread_rwlock_rdlock(rw)` for any non-saturated `cur`. -/
@[expose] def pthreadRwlockRdlockSpec (lockPtr : BitVec 64) (cur : BitVec 32) : AbiSpec where
  stackNeed := 48
  pre := fun rb =>
    ⌜rb.x0 = lockPtr ∧ lockPtr.toNat % 4 = 0 ∧ lockPtr.toNat + 4 ≤ 2 ^ 64 ∧
      (cur &&& 0x7fffffff#32) ≠ 0x7ffffffe#32 ∧ (cur &&& 0x7fffffff#32) ≠ 0x7fffffff#32⌝ ∗
    ptsToU32 lockPtr .full cur
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
    ptsToU32 lockPtr .full (cur + 1#32)

/-- Uncontended `pthread_rwlock_trywrlock(rw)` (`0#32 -> 0x7fffffff#32`). -/
@[expose] def pthreadRwlockTrywrlockSpec (lockPtr : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = lockPtr ∧ lockPtr.toNat % 4 = 0 ∧ lockPtr.toNat + 4 ≤ 2 ^ 64⌝ ∗
    ptsToU32 lockPtr .full 0#32
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
    ptsToU32 lockPtr .full 0x7fffffff#32

/-- Uncontended `__pthread_rwlock_timedwrlock(rw, at)` (`0#32 -> 0x7fffffff#32`). -/
@[expose] def pthreadRwlockTimedwrlockSpec (lockPtr : BitVec 64) : AbiSpec where
  stackNeed := 32
  pre := fun rb =>
    ⌜rb.x0 = lockPtr ∧ lockPtr.toNat % 4 = 0 ∧ lockPtr.toNat + 4 ≤ 2 ^ 64⌝ ∗
    ptsToU32 lockPtr .full 0#32
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
    ptsToU32 lockPtr .full 0x7fffffff#32

/-- Uncontended `pthread_rwlock_wrlock(rw)` (`0#32 -> 0x7fffffff#32`). -/
@[expose] def pthreadRwlockWrlockSpec (lockPtr : BitVec 64) : AbiSpec where
  stackNeed := 32
  pre := fun rb =>
    ⌜rb.x0 = lockPtr ∧ lockPtr.toNat % 4 = 0 ∧ lockPtr.toNat + 4 ≤ 2 ^ 64⌝ ∗
    ptsToU32 lockPtr .full 0#32
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
    ptsToU32 lockPtr .full 0x7fffffff#32

/-- Uncontended `pthread_rwlock_unlock(rw)` for any active reader count `1 ≤ cur ≤ 0x7ffffffe`
    or write lock `cur = 0x7fffffff` (with zero waiters). -/
@[expose] def pthreadRwlockUnlockSpec (lockPtr : BitVec 64) (cur : BitVec 32) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = lockPtr ∧ lockPtr.toNat % 4 = 0 ∧ lockPtr.toNat + 12 ≤ 2 ^ 64 ∧
      ((1 ≤ cur.toNat ∧ cur.toNat ≤ 0x7ffffffe) ∨ cur = 0x7fffffff#32)⌝ ∗
    RwlockHeader lockPtr cur
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
    RwlockHeader lockPtr (rwlockUnlockNext cur)

/-- `__acquire_ptc()`: acquires read lock on `.bss.lock` (`0 -> 1`). -/
@[expose] def acquirePtcSpec (ptcLockAddr : BitVec 64) : AbiSpec where
  stackNeed := 48
  pre := fun _ => PtcLockFree ptcLockAddr
  post := fun _ _ => PtcLockHeld ptcLockAddr

/-- `__release_ptc()`: releases read lock on `.bss.lock` (`1 -> 0`). -/
@[expose] def releasePtcSpec (ptcLockAddr : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre := fun _ => PtcLockHeld ptcLockAddr
  post := fun _ _ => PtcLockFree ptcLockAddr

/-- `pthread_attr_init(attr)` exact contract populating `stackSize` at `[attr]` and `guardSize`
    at `[attr + 8]`, zeroing `[attr + 16 .. attr + 56)`, and returning `0`. -/
@[expose] def pthreadAttrInitExactSpec (ptcLockAddr stackSizeAddr guardSizeAddr : BitVec 64)
    (dqStack dqGuard : Dfrac) (stackSize guardSize : BitVec 32) (attrPtr : BitVec 64) :
    AbiSpec where
  stackNeed := 144
  pre := fun rb =>
    ⌜rb.x0 = attrPtr ∧ attrPtr.toNat + 56 ≤ 2 ^ 64 ∧
      stackSizeAddr.toNat + 4 ≤ 2 ^ 64 ∧ guardSizeAddr.toNat + 4 ≤ 2 ^ 64⌝ ∗
    ptsToUninit attrPtr 56 ∗
    PtcLockFree ptcLockAddr ∗
    ptsToU32 stackSizeAddr dqStack stackSize ∗
    ptsToU32 guardSizeAddr dqGuard guardSize
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
    ptsToU64 attrPtr .full (stackSize.zeroExtend 64) ∗
    ptsToU64 (attrPtr + 8#64) .full (guardSize.zeroExtend 64) ∗
    ptsTo (attrPtr + 16#64) .full (List.replicate 40 0#8) ∗
    PtcLockFree ptcLockAddr ∗
    ptsToU32 stackSizeAddr dqStack stackSize ∗
    ptsToU32 guardSizeAddr dqGuard guardSize

/-- `pthread_attr_init(attr)` opaque-buffer contract returning `ptsToUninit attrPtr 56`. -/
@[expose] def pthreadAttrInitSpec (ptcLockAddr stackSizeAddr guardSizeAddr : BitVec 64)
    (dqStack dqGuard : Dfrac) (stackSize guardSize : BitVec 32) (attrPtr : BitVec 64) :
    AbiSpec where
  stackNeed := 144
  pre := fun rb =>
    ⌜rb.x0 = attrPtr ∧ attrPtr.toNat + 56 ≤ 2 ^ 64 ∧
      stackSizeAddr.toNat + 4 ≤ 2 ^ 64 ∧ guardSizeAddr.toNat + 4 ≤ 2 ^ 64⌝ ∗
    ptsToUninit attrPtr 56 ∗
    PtcLockFree ptcLockAddr ∗
    ptsToU32 stackSizeAddr dqStack stackSize ∗
    ptsToU32 guardSizeAddr dqGuard guardSize
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
    ptsToUninit attrPtr 56 ∗
    PtcLockFree ptcLockAddr ∗
    ptsToU32 stackSizeAddr dqStack stackSize ∗
    ptsToU32 guardSizeAddr dqGuard guardSize

/-- `pthread_attr_setstacksize(attr, sz)` contract for any valid stack size
    `0x800 ≤ sz < 0x4000000000000800`: writes `sz` to `[attr]` and `0` to `[attr + 16]`,
    reclaiming the 56-byte `pthread_attr_t` buffer and returning `0`. -/
@[expose] def pthreadAttrSetstacksizeSpec (attrPtr sz : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = attrPtr ∧ rb.x1 = sz ∧ attrPtr.toNat + 56 ≤ 2 ^ 64 ∧
      0x800 ≤ sz.toNat ∧ sz.toNat < 0x4000000000000800⌝ ∗
    ptsToUninit attrPtr 56
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
    ptsToUninit attrPtr 56

/-- `pthread_attr_destroy(attr)` contract (2-insn no-op returning `0`). -/
@[expose] def pthreadAttrDestroySpec : AbiSpec where
  stackNeed := 0
  pre := fun _ => emp
  post := fun _ rb' => ⌜rb'.x0 = 0#64⌝

/-! ## 4. Thread-Specific Data (TSD) -/

/-- Recursive scan modeling musl `pthread_key_create`'s cyclic probe over the 128-entry
    `keys` destructor table starting at `start % 128`. -/
@[expose] def findFreeTsdKeyAux (keys : List (BitVec 64)) (cur : Nat) : Nat → Option Nat
  | 0 => none
  | fuel + 1 =>
    if keys.getD cur 0#64 == 0#64 then some cur
    else findFreeTsdKeyAux keys ((cur + 1) % 128) fuel

/-- First free slot index (`< 128`) in `keys` starting at `start % 128`, or `none` if all
    128 slots are non-zero (`EAGAIN`). -/
@[expose] def findFreeTsdKey (keys : List (BitVec 64)) (start : Nat) : Option Nat :=
  findFreeTsdKeyAux keys (start % 128) 128

/-- Ownership of musl's 128-entry (`1024`-byte) global TSD destructor table `.bss.keys`. -/
@[expose] def TsdKeyArray (keysAddr : BitVec 64) (keys : List (BitVec 64)) : SepProp :=
  ⌜keys.length = 128 ∧ keysAddr ≠ 0#64 ∧ keysAddr.toNat % 8 = 0 ∧
    keysAddr.toNat + 1024 ≤ 2 ^ 64⌝ ∗
  ptsTo keysAddr .full (keys.flatMap leBytes64)

/-- `pthread_getspecific(k)` contract for arbitrary key `k < 128` using `TsdTlsAt`. -/
@[expose] def pthreadGetspecificSpec (tp tsdPtr : BitVec 64) (tsdUsed : BitVec 8)
    (k : BitVec 32) (dqSlot : Dfrac) (slotVal : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0.truncate 32 = k ∧ k.toNat < 128 ∧
      (tp - 0x58#64).toNat + 8 ≤ 2 ^ 64 ∧
      tsdPtr ≠ 0#64 ∧ tsdPtr.toNat + 1024 ≤ 2 ^ 64⌝ ∗
    tpidrOwn .discarded tp ∗
    TsdTlsAt tp tsdPtr tsdUsed ∗
    ptsToU64 (tsdPtr + BitVec.ofNat 64 (8 * k.toNat)) dqSlot slotVal
  post := fun _ rb' =>
    ⌜rb'.x0 = slotVal⌝ ∗
    tpidrOwn .discarded tp ∗
    TsdTlsAt tp tsdPtr tsdUsed ∗
    ptsToU64 (tsdPtr + BitVec.ofNat 64 (8 * k.toNat)) dqSlot slotVal

/-- Fractional-`self->tsd` variant of `pthread_getspecific(k)` for arbitrary key `k < 128`. -/
@[expose] def pthreadGetspecificFracSpec (dqTp dqSlot : Dfrac) (tp tsdPtr : BitVec 64)
    (k : BitVec 32) (slotVal : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0.truncate 32 = k ∧ k.toNat < 128 ∧
      (tp - 0x58#64).toNat + 8 ≤ 2 ^ 64 ∧
      tsdPtr ≠ 0#64 ∧ tsdPtr.toNat + 1024 ≤ 2 ^ 64⌝ ∗
    tpidrOwn .discarded tp ∗
    ptsToU64 (tp - 0x58#64) dqTp tsdPtr ∗
    ptsToU64 (tsdPtr + BitVec.ofNat 64 (8 * k.toNat)) dqSlot slotVal
  post := fun _ rb' =>
    ⌜rb'.x0 = slotVal⌝ ∗
    tpidrOwn .discarded tp ∗
    ptsToU64 (tp - 0x58#64) dqTp tsdPtr ∗
    ptsToU64 (tsdPtr + BitVec.ofNat 64 (8 * k.toNat)) dqSlot slotVal

/-- `pthread_setspecific(k, newVal)` contract for arbitrary key `k < 128` using `TsdTlsAt`. -/
@[expose] def pthreadSetspecificSpec (tp tsdPtr : BitVec 64) (tsdUsed : BitVec 8)
    (k : BitVec 32) (oldVal newVal : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0.truncate 32 = k ∧ rb.x1 = newVal ∧ k.toNat < 128 ∧
      (tp - 0x58#64).toNat + 8 ≤ 2 ^ 64 ∧
      (tp - 0x96#64).toNat + 1 ≤ 2 ^ 64 ∧
      tsdPtr ≠ 0#64 ∧ tsdPtr.toNat + 1024 ≤ 2 ^ 64⌝ ∗
    tpidrOwn .discarded tp ∗
    TsdTlsAt tp tsdPtr tsdUsed ∗
    ptsToU64 (tsdPtr + BitVec.ofNat 64 (8 * k.toNat)) .full oldVal
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
    tpidrOwn .discarded tp ∗
    TsdTlsAt tp tsdPtr (if oldVal = newVal then tsdUsed else tsdUsed ||| 1#8) ∗
    ptsToU64 (tsdPtr + BitVec.ofNat 64 (8 * k.toNat)) .full newVal

/-- General `pthread_key_create(keyOutPtr, dtorFn)` contract for arbitrary `startKey < 128`,
    arbitrary `tsdPtr` (`0` initializes `self->tsd := tsdMainAddr`, non-zero preserves `tsdPtr`),
    both `dtorFn = 0` (`nodtorAddr`) and `dtorFn ≠ 0`, and both free-slot allocation (`ret = 0`)
    and full-table exhaustion (`ret = 11` / `EAGAIN`). -/
@[expose] def pthreadKeyCreateSpec
    (tp tsdPtr tsdMainAddr nodtorAddr keyLockAddr nextKeyAddr keysAddr keyOutPtr dtorFn : BitVec 64)
    (tsdUsed : BitVec 8) (oldKeyOut startKey : BitVec 32) (keys : List (BitVec 64)) : AbiSpec where
  stackNeed := 80
  pre := fun rb =>
    ⌜rb.x0 = keyOutPtr ∧ rb.x1 = dtorFn ∧ startKey.toNat < 128 ∧
      (tp - 0x58#64).toNat + 8 ≤ 2 ^ 64 ∧
      keyOutPtr.toNat + 4 ≤ 2 ^ 64 ∧
      nextKeyAddr.toNat + 4 ≤ 2 ^ 64 ∧
      keyLockAddr.toNat % 4 = 0 ∧ keyLockAddr.toNat + 12 ≤ 2 ^ 64⌝ ∗
    tpidrOwn .discarded tp ∗
    TsdTlsAt tp tsdPtr tsdUsed ∗
    ptsToU32 keyOutPtr .full oldKeyOut ∗
    ptsToU32 nextKeyAddr .full startKey ∗
    TsdKeyArray keysAddr keys ∗
    RwlockHeader keyLockAddr 0#32
  post := fun _ rb' =>
    let tsdPtr' := if tsdPtr = 0#64 then tsdMainAddr else tsdPtr
    let effDtor := if dtorFn = 0#64 then nodtorAddr else dtorFn
    match findFreeTsdKey keys startKey.toNat with
    | some k =>
      ⌜rb'.x0 = 0#64⌝ ∗
      tpidrOwn .discarded tp ∗
      TsdTlsAt tp tsdPtr' tsdUsed ∗
      ptsToU32 keyOutPtr .full (BitVec.ofNat 32 k) ∗
      ptsToU32 nextKeyAddr .full (BitVec.ofNat 32 k) ∗
      TsdKeyArray keysAddr (keys.set k effDtor) ∗
      RwlockHeader keyLockAddr 0#32
    | none =>
      ⌜rb'.x0 = 11#64⌝ ∗
      tpidrOwn .discarded tp ∗
      TsdTlsAt tp tsdPtr' tsdUsed ∗
      ptsToU32 keyOutPtr .full oldKeyOut ∗
      ptsToU32 nextKeyAddr .full startKey ∗
      TsdKeyArray keysAddr keys ∗
      RwlockHeader keyLockAddr 0#32

/-- `nodtor(p)` contract (1-insn `ret` no-op). -/
@[expose] def nodtorSpec : AbiSpec where
  stackNeed := 0
  pre := fun _ => emp
  post := fun _ _ => emp

#derive_abi_frames pthreadOnceInitSpec
#derive_abi_frames doCleanupPushSpec
#derive_abi_frames doCleanupPopSpec
#derive_abi_frames doCleanupStubSpec
#derive_abi_frames doCleanupPushRealSpec
#derive_abi_frames doCleanupPopRealSpec
#derive_abi_frames pthreadCleanupPushSpec
#derive_abi_frames pthreadCleanupPopNoopSpec
#derive_abi_frames pthreadOnceFullZeroSpec
#derive_abi_frames pthreadOnceWithCleanupSpec
#derive_abi_frames pthreadOnceSpec
#derive_abi_frames pthreadOnceRealSpec
#derive_abi_frames pthreadMutexInitUnalignedSpec
#derive_abi_frames pthreadMutexInitSpec
#derive_abi_frames pthreadMutexDestroySpec
#derive_abi_frames pthreadMutexLockSpec
#derive_abi_frames pthreadMutexUnlockSpec
#derive_abi_frames pthreadRwlockInitUnalignedSpec
#derive_abi_frames pthreadRwlockInitSpec
#derive_abi_frames pthreadRwlockDestroySpec
#derive_abi_frames pthreadRwlockTryrdlockSpec
#derive_abi_frames pthreadRwlockTimedrdlockSpec
#derive_abi_frames pthreadRwlockRdlockSpec
#derive_abi_frames pthreadRwlockTrywrlockSpec
#derive_abi_frames pthreadRwlockTimedwrlockSpec
#derive_abi_frames pthreadRwlockWrlockSpec
#derive_abi_frames pthreadRwlockUnlockSpec
#derive_abi_frames acquirePtcSpec
#derive_abi_frames releasePtcSpec
#derive_abi_frames pthreadAttrInitExactSpec
#derive_abi_frames pthreadAttrInitSpec
#derive_abi_frames pthreadAttrSetstacksizeSpec
#derive_abi_frames pthreadAttrDestroySpec
#derive_abi_frames pthreadGetspecificSpec
#derive_abi_frames pthreadGetspecificFracSpec
#derive_abi_frames pthreadSetspecificSpec
#derive_abi_frames pthreadKeyCreateSpec
#derive_abi_frames nodtorSpec

end

end VerifiedLibraries.Musl.Pthread
