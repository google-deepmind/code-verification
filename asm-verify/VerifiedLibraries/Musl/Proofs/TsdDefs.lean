/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Musl.Proofs.Interfaces

/-!
# Thread-Local Storage (`pthread` / TSD / `cancelbuf`) Ownership Predicates (`VerifiedLibraries.Musl.Proofs.TsdDefs`)

Shared thread-descriptor ownership predicates connecting musl's `__init_tp` / `__init_tls` /
`__init_libc` startup chain with single-threaded `pthread` primitives (`pthread_once`,
`pthread_key_create`, `pthread_getspecific`, `pthread_setspecific`):

- `TsdTlsAt tp tsdPtr tsdUsed`: owns `self->tsd` (`tp - 0x58`, 8B) and `self->tsd_used`
  (`tp - 0x96`, 1B) relative to a fixed thread pointer `tp = TPIDR_EL0`.
- `CancelBufAt tp cb`: owns `self->cancelbuf` (`tp - 0x60`, 8B) relative to `tp`.
- `TpAlignedCtx tp`: persistent pure witness `tpidrOwn .discarded tp ∗ ⌜(tp - 0xa4#64).toNat % 4 = 0⌝`.
- `ErrnoAt tp errnoVal`: explicit-`tp` ownership of `self->errno_val` (`tp - 0xa4`, 4B).
- `ThreadTlsFullOwn tsdPtr tsdUsed cb`: existential bundle over `tp` combining `TpAlignedCtx tp`,
  `ErrnoAt tp`, `TsdTlsAt tp tsdPtr tsdUsed`, and `CancelBufAt tp cb`.
- `PthreadTsdMainInit tsdBase`: zero-initialized 128-slot (`1024`-byte) `__pthread_tsd_main`
  backing array.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl

open Arm64 Arm64.Process AtomSep

public section

/-- Persistent witness pinning `TPIDR_EL0 = tp` and recording 4-byte alignment of `errno`
    (`tp - 0xa4`, i.e., `struct __pthread` offset `+0x24`). -/
@[expose] def TpAlignedCtx (tp : BitVec 64) : SepProp :=
  tpidrOwn .discarded tp ∗ ⌜(tp - 0xa4#64).toNat % 4 = 0⌝

instance instSepPersistentTpAlignedCtx (tp : BitVec 64) :
    SepPersistent (TpAlignedCtx tp) := by
  unfold TpAlignedCtx; infer_instance

/-- Ownership of `self->errno_val` (`tp - 0xa4`, 4 bytes) at a fixed thread pointer `tp`. -/
@[expose] def ErrnoAt (tp : BitVec 64) (errnoVal : BitVec 32) : SepProp :=
  ptsToU32 (tp - 0xa4#64) .full errnoVal

/-- Ownership of musl's thread-specific data header fields in `struct __pthread` at fixed
    `tp = TPIDR_EL0`: `self->tsd` (`tp - 0x58`, offset `+0x70`, 8 bytes) and `self->tsd_used`
    (`tp - 0x96`, offset `+0x32`, 1 byte). -/
@[expose] def TsdTlsAt (tp tsdPtr : BitVec 64) (tsdUsed : BitVec 8) : SepProp :=
  ptsToU64 (tp - 0x58#64) .full tsdPtr ∗ ptsTo (tp - 0x96#64) .full [tsdUsed]

/-- Ownership of `self->cancelbuf` (`tp - 0x60`, offset `+0x68`, 8 bytes) at fixed `tp`. -/
@[expose] def CancelBufAt (tp cb : BitVec 64) : SepProp :=
  ptsToU64 (tp - 0x60#64) .full cb

/-- Combined explicit-`tp` ownership of `errno`, TSD header (`self->tsd`, `self->tsd_used`),
    and `self->cancelbuf` alongside persistent `TpAlignedCtx tp`. -/
@[expose] def ThreadTlsAt (tp tsdPtr : BitVec 64) (tsdUsed : BitVec 8) (cb : BitVec 64) :
    SepProp :=
  TpAlignedCtx tp ∗ (∃ₛ errnoVal : BitVec 32, ErrnoAt tp errnoVal) ∗
    TsdTlsAt tp tsdPtr tsdUsed ∗ CancelBufAt tp cb

/-- Existential full thread-descriptor ownership produced by TSD-aware `__init_tp` / `__init_tls`
    / `__init_libc`, hiding the concrete `tp = TPIDR_EL0` while exposing `tsdPtr`, `tsdUsed`,
    and `cancelbuf`. -/
@[expose] def ThreadTlsFullOwn (tsdPtr : BitVec 64) (tsdUsed : BitVec 8) (cb : BitVec 64) :
    SepProp :=
  ∃ₛ tp : BitVec 64, ThreadTlsAt tp tsdPtr tsdUsed cb

/-- Zero-initialized 128-entry (`1024`-byte) `__pthread_tsd_main` array (8-byte aligned). -/
@[expose] def PthreadTsdMainInit (tsdBase : BitVec 64) : SepProp :=
  ⌜tsdBase.toNat % 8 = 0 ∧ tsdBase.toNat + 1024 ≤ 2 ^ 64⌝ ∗
  ptsTo tsdBase .full (List.replicate 1024 0#8)

/-- Project `ThreadTlsAt` down to `ErrnoOwn` (forgetting TSD and `cancelbuf` slots). -/
theorem threadTlsAt_to_errnoOwn (tp tsdPtr : BitVec 64) (tsdUsed : BitVec 8) (cb : BitVec 64) :
    ThreadTlsAt tp tsdPtr tsdUsed cb ⊢ ErrnoOwn := by
  unfold ThreadTlsAt TpAlignedCtx ErrnoAt ErrnoOwn
  refine Entails.trans (Q := (∃ₛ errnoVal : BitVec 32, ptsToU32 (tp - 0xa4#64) .full errnoVal) ∗
    (tpidrOwn .discarded tp ∗ ⌜(tp - 0xa4#64).toNat % 4 = 0⌝ ∗
      TsdTlsAt tp tsdPtr tsdUsed ∗ CancelBufAt tp cb)) (by sep_perm) ?_
  rw [sepExists_sepConj_left]
  refine sepExists_elim fun errnoVal => ?_
  refine Entails.trans ?_ (sepExists_intro _ tp)
  refine Entails.trans ?_ (sepExists_intro _ errnoVal)
  refine Entails.trans (Q := (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full errnoVal) ∗
    (⌜(tp - 0xa4#64).toNat % 4 = 0⌝ ∗ TsdTlsAt tp tsdPtr tsdUsed ∗ CancelBufAt tp cb)) (by sep_perm) ?_
  exact sepConj_elim_left _ _

/-- Project `ThreadTlsFullOwn` down to `ErrnoOwn`. -/
theorem threadTlsFullOwn_to_errnoOwn (tsdPtr : BitVec 64) (tsdUsed : BitVec 8) (cb : BitVec 64) :
    ThreadTlsFullOwn tsdPtr tsdUsed cb ⊢ ErrnoOwn := by
  unfold ThreadTlsFullOwn
  exact sepExists_elim fun tp => threadTlsAt_to_errnoOwn tp tsdPtr tsdUsed cb

end

end VerifiedLibraries.Musl
