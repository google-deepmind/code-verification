/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic
public import ProofLib.Arm64.ABI.V2
public import ProofLib.Arm64.Core.ObjUnit

import ProofLib.Arm64.ABI.FrameAuto
import ProofLib.Arm64.Sep.Tactics
import ProofLib.Core.Pure.Bytes

/-!
# Shared Musl `atexit` / `__stdio_exit` / `__do_fini` Predicates & Contracts
(`VerifiedLibraries.Musl.Proofs.StdioExit.Defs`)

Position-independent separation-logic predicates and AAPCS64 `AbiSpec` contracts shared across
both Zig-compiled and GCC-compiled musl 1.2.5 exit-path templates:
1. Single-threaded `__lock` / `__unlock` no-op contracts (`lockNoopSpec`, `unlockNoopSpec`).
2. Untouched musl `FILE` byte invariant (`UntouchedFileBytes`) and `atexit` static `struct fl`
   table invariants (`AtexitBuiltinMatches`, `AtexitState`, `AtexitDone`, `AtexitEmptyStateAt`,
   `AtexitOneStateAt`, `AtexitDoneStateAt`, `AtexitHeadNullAt`).
3. `AbiSpec` contracts for `__cxa_atexit`, `atexit`, `__funcs_on_exit` (general LIFO drain,
   empty, and 1-handler), `__ofl_lock`, `close_file` (null, untouched, and `f->seek` tail-call),
   `__stdio_exit` (generic per-stream and untouched-stream), and `__do_fini` with no-op
   `__cxa_finalize`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.StdioExit

open Arm64 Arm64.Process AtomSep AtomSep.Pure AtomSep.ObjLink

public section

/-! ## 1. Single-Threaded `__lock` / `__unlock` Contracts -/

/-- Single-threaded `__lock(l)`: under `ptsTo (libcAddr + 3#64) dqLibc [0#8]` (`need_locks == 0`),
    returns immediately without touching `*l` or stack. -/
@[expose] def lockNoopSpec (libcAddr : BitVec 64) (dqLibc : Dfrac) : AbiSpec where
  stackNeed := 0
  pre := fun _ => ptsTo (libcAddr + 3#64) dqLibc [0#8]
  post := fun _ _ => ptsTo (libcAddr + 3#64) dqLibc [0#8]

#derive_abi_frames lockNoopSpec

/-- Single-threaded `__unlock(l)`: when `*l = 0#32` (`ptsToU32 rb.x0 dqLock 0#32`),
    returns without modifying `*l` or touching stack. -/
@[expose] def unlockNoopSpec (dqLock : Dfrac) : AbiSpec where
  stackNeed := 0
  pre := fun rb => ptsToU32 rb.x0 dqLock 0#32
  post := fun rb _ => ptsToU32 rb.x0 dqLock 0#32

#derive_abi_frames unlockNoopSpec

/-! ## 2. `FILE` & `atexit` State Predicates -/

/-- Byte-slice invariant for an untouched `232`-byte musl `FILE` struct:
    `rpos = rend = 0` (`+0x08..+0x18`), `wpos = 0` (`+0x28`), `wbase = 0` (`+0x38`),
    and `lock = -1` (`+0x8c`, negative so `__lockfile` is skipped). -/
@[expose] def UntouchedFileBytes (fileBs : List (BitVec 8)) : Prop :=
  fileBs.length = 232 ∧
  AtomSep.Pure.readSlice fileBs 0x08 16 = List.replicate 16 0#8 ∧
  AtomSep.Pure.readSlice fileBs 0x28 8 = List.replicate 8 0#8 ∧
  AtomSep.Pure.readSlice fileBs 0x38 8 = List.replicate 8 0#8 ∧
  AtomSep.Pure.readSlice fileBs 0x8c 4 = [0xff#8, 0xff#8, 0xff#8, 0xff#8]

/-- Optional stream ownership for `stdioExitUntouchedSpec`: either a null stream pointer (`none`)
    or a non-null untouched `232`-byte `FILE` struct (`some (dq, fileBs)`). -/
@[expose] def UntouchedStreamOpt (ptr : BitVec 64) : Option (Dfrac × List (BitVec 8)) → SepProp
  | none => ⌜ptr = 0#64⌝
  | some (dq, fileBs) => ⌜ptr ≠ 0#64 ∧ UntouchedFileBytes fileBs⌝ ∗ ptsTo ptr dq fileBs

/-- Byte-slice invariant for musl `atexit.o`'s static `520`-byte `builtin` `struct fl` node:
    `next = NULL` at `+0`, `f[i] = entries[i].1` at `+8 + 8*i`, and `a[i] = entries[i].2`
    at `+264 + 8*i`. -/
@[expose] def AtexitBuiltinMatches (builtinBs : List (BitVec 8))
    (entries : List (BitVec 64 × BitVec 64)) : Prop :=
  builtinBs.length = 520 ∧
  AtomSep.Pure.readSlice builtinBs 0 8 = leBytes64 0#64 ∧
  ∀ (i : Nat) (hi : i < entries.length),
    AtomSep.Pure.readSlice builtinBs (8 + 8 * i) 8 = leBytes64 entries[i].1 ∧
    AtomSep.Pure.readSlice builtinBs (264 + 8 * i) 8 = leBytes64 entries[i].2

/-- Linear ownership of musl `atexit.o` globals holding `entries` (`entries.length ≤ 32`)
    in the static `builtin` node (`head` is either `0#64` when `entries = []`, or `builtinAddr`). -/
@[expose] def AtexitState (lockAddr headAddr slotAddr builtinAddr : BitVec 64)
    (entries : List (BitVec 64 × BitVec 64)) : SepProp :=
  ∃ₛ (headVal : BitVec 64) (builtinBs : List (BitVec 8)),
    ⌜entries.length ≤ 32 ∧
      (headVal = builtinAddr ∨ (headVal = 0#64 ∧ entries = [])) ∧
      AtexitBuiltinMatches builtinBs entries⌝ ∗
    ptsToU32 lockAddr .full 0#32 ∗
    ptsToU64 headAddr .full headVal ∗
    ptsToU32 slotAddr .full (BitVec.ofNat 32 entries.length) ∗
    ptsTo builtinAddr .full builtinBs

/-- Post-`__funcs_on_exit` linear ownership of musl `atexit.o` globals
    (`head = 0#64`, `lock = 0#32`, arbitrary `slotVal`, `520`-byte `builtin`). -/
@[expose] def AtexitDone (lockAddr headAddr slotAddr builtinAddr : BitVec 64) : SepProp :=
  ∃ₛ (slotVal : BitVec 32) (builtinBs : List (BitVec 8)),
    ⌜builtinBs.length = 520⌝ ∗
    ptsToU32 lockAddr .full 0#32 ∗
    ptsToU64 headAddr .full 0#64 ∗
    ptsToU32 slotAddr .full slotVal ∗
    ptsTo builtinAddr .full builtinBs

/-- Concrete initial empty `atexit` global state (`head = 0`, `slot = 0`, zeroed `520`-byte
    `builtin`, `lock = 0`). -/
@[expose] def AtexitEmptyStateAt (lockAddr headAddr slotAddr builtinAddr : BitVec 64) : SepProp :=
  ptsToU64 headAddr .full 0#64 ∗
  ptsToU32 slotAddr .full 0#32 ∗
  ptsTo builtinAddr .full (List.replicate 520 0#8) ∗
  ptsToU32 lockAddr .full 0#32

/-- Concrete `atexit` global state after registering a single handler `fn` via `atexit(fn)`
    (wrapping `callAddr` and argument `fn` in slot 0 of `builtin`). -/
@[expose] def AtexitOneStateAt (lockAddr headAddr slotAddr builtinAddr callAddr fn : BitVec 64) :
    SepProp :=
  ptsToU64 headAddr .full builtinAddr ∗
  ptsToU32 slotAddr .full 1#32 ∗
  ptsTo builtinAddr .full
    (AtomSep.Pure.writeSlice
      (AtomSep.Pure.writeSlice (List.replicate 520 0#8) 8 (leBytes64 callAddr))
      0x108 (leBytes64 fn)) ∗
  ptsToU32 lockAddr .full 0#32

/-- Concrete post-`__funcs_on_exit` state after draining a non-empty `builtin` list
    (`head = 0`, `slot = 32`, `lock = 0`, `520`-byte `builtin`). -/
@[expose] def AtexitDoneStateAt (lockAddr headAddr slotAddr builtinAddr : BitVec 64) : SepProp :=
  ∃ₛ builtinOut, ⌜builtinOut.length = 520⌝ ∗
    ptsToU64 headAddr .full 0#64 ∗
    ptsToU32 slotAddr .full 32#32 ∗
    ptsTo builtinAddr .full builtinOut ∗
    ptsToU32 lockAddr .full 0#32

/-- Empty `atexit` head pointer (`head = 0`). -/
@[expose] def AtexitHeadNullAt (headAddr : BitVec 64) : SepProp :=
  ptsToU64 headAddr .full 0#64

/-! ## 3. Pure & Spatial Lemmas for `AtexitBuiltinMatches` / `AtexitState` -/

theorem atexitBuiltinMatches_empty :
    AtexitBuiltinMatches (List.replicate 520 0#8) [] := by
  refine ⟨List.length_replicate, ?_, fun _ hi => by simp at hi⟩
  unfold AtomSep.Pure.readSlice
  rw [List.drop_zero, List.take_replicate, Nat.min_eq_left (by omega)]
  decide

theorem atexitBuiltinMatches_append {bs : List (BitVec 8)}
    {entries : List (BitVec 64 × BitVec 64)} {func arg : BitVec 64}
    (hmatch : AtexitBuiltinMatches bs entries) (hlt : entries.length < 32) :
    let bs1 := AtomSep.Pure.writeSlice bs (8 + 8 * entries.length) (leBytes64 func)
    let bs2 := AtomSep.Pure.writeSlice bs1 (264 + 8 * entries.length) (leBytes64 arg)
    AtexitBuiltinMatches bs2 (entries ++ [(func, arg)]) := by
  rcases hmatch with ⟨hlen, hnext, hget⟩
  dsimp only []
  have hlen_f : (leBytes64 func).length = 8 := leBytes64_length func
  have hlen_a : (leBytes64 arg).length = 8 := leBytes64_length arg
  have hb1 : 8 + 8 * entries.length + (leBytes64 func).length ≤ bs.length := by omega
  have hlen1 :
      (AtomSep.Pure.writeSlice bs (8 + 8 * entries.length) (leBytes64 func)).length = 520 := by
    rw [AtomSep.Pure.writeSlice_length hb1, hlen]
  have hb2 : 264 + 8 * entries.length + (leBytes64 arg).length ≤
      (AtomSep.Pure.writeSlice bs (8 + 8 * entries.length) (leBytes64 func)).length := by omega
  have hlen2 :
      (AtomSep.Pure.writeSlice (AtomSep.Pure.writeSlice bs (8 + 8 * entries.length) (leBytes64 func))
        (264 + 8 * entries.length) (leBytes64 arg)).length = 520 := by
    rw [AtomSep.Pure.writeSlice_length hb2, hlen1]
  refine ⟨hlen2, ?_, ?_⟩
  · rw [AtomSep.Pure.readSlice_writeSlice_disjoint hb2 (Or.inl (by omega)),
      AtomSep.Pure.readSlice_writeSlice_disjoint hb1 (Or.inl (by omega)), hnext]
  · intro i hi
    have hi' : i < entries.length + 1 := by simpa using hi
    by_cases hlt_i : i < entries.length
    · have hidx : (entries ++ [(func, arg)])[i] = entries[i] :=
        List.getElem_append_left hlt_i
      rw [hidx]
      constructor
      · rw [AtomSep.Pure.readSlice_writeSlice_disjoint hb2 (Or.inl (by omega)),
          AtomSep.Pure.readSlice_writeSlice_disjoint hb1 (Or.inl (by omega))]
        exact (hget i hlt_i).1
      · rw [AtomSep.Pure.readSlice_writeSlice_disjoint hb2 (Or.inl (by omega)),
          AtomSep.Pure.readSlice_writeSlice_disjoint hb1 (Or.inr (by omega))]
        exact (hget i hlt_i).2
    · have heq : i = entries.length := by omega
      subst heq
      have hidx : (entries ++ [(func, arg)])[entries.length] = (func, arg) := by
        rw [List.getElem_append_right (Nat.le_refl _)]; simp
      rw [hidx]
      constructor
      · rw [AtomSep.Pure.readSlice_writeSlice_disjoint hb2 (Or.inl (by omega))]
        simpa [hlen_f] using AtomSep.Pure.readSlice_writeSlice_same (bs := bs)
          (patch := leBytes64 func) (off := 8 + 8 * entries.length) hb1
      · simpa [hlen_a] using AtomSep.Pure.readSlice_writeSlice_same
          (bs := AtomSep.Pure.writeSlice bs (8 + 8 * entries.length) (leBytes64 func))
          (patch := leBytes64 arg) (off := 264 + 8 * entries.length) hb2

theorem atexitEmptyStateAt_to_state (lockAddr headAddr slotAddr builtinAddr : BitVec 64) :
    AtexitEmptyStateAt lockAddr headAddr slotAddr builtinAddr ⊢
      AtexitState lockAddr headAddr slotAddr builtinAddr [] := by
  unfold AtexitEmptyStateAt AtexitState
  refine Entails.trans ?_ (sepExists_intro _ 0#64)
  refine Entails.trans ?_ (sepExists_intro _ (List.replicate 520 0#8))
  exact pure_sepConj_intro_left ⟨Nat.zero_le 32, Or.inr ⟨rfl, rfl⟩, atexitBuiltinMatches_empty⟩
    (by sep_perm)

theorem atexitOneStateAt_to_state (lockAddr headAddr slotAddr builtinAddr callAddr fn : BitVec 64) :
    AtexitOneStateAt lockAddr headAddr slotAddr builtinAddr callAddr fn ⊢
      AtexitState lockAddr headAddr slotAddr builtinAddr [(callAddr, fn)] := by
  unfold AtexitOneStateAt AtexitState
  let bs1 := AtomSep.Pure.writeSlice
    (AtomSep.Pure.writeSlice (List.replicate 520 0#8) 8 (leBytes64 callAddr))
    0x108 (leBytes64 fn)
  have hm : AtexitBuiltinMatches bs1 [(callAddr, fn)] :=
    atexitBuiltinMatches_append (bs := List.replicate 520 0#8) (entries := [])
      atexitBuiltinMatches_empty (by decide)
  refine Entails.trans ?_ (sepExists_intro _ builtinAddr)
  refine Entails.trans ?_ (sepExists_intro _ bs1)
  exact pure_sepConj_intro_left ⟨by simp, Or.inl rfl, hm⟩ (by sep_perm)

theorem atexitDoneStateAt_to_done (lockAddr headAddr slotAddr builtinAddr : BitVec 64) :
    AtexitDoneStateAt lockAddr headAddr slotAddr builtinAddr ⊢
      AtexitDone lockAddr headAddr slotAddr builtinAddr := by
  unfold AtexitDoneStateAt AtexitDone
  refine sepExists_elim fun builtinOut => pure_sepConj_elim_left fun hlen => ?_
  refine Entails.trans ?_ (sepExists_intro _ 32#32)
  refine Entails.trans ?_ (sepExists_intro _ builtinOut)
  exact pure_sepConj_intro_left hlen (by sep_perm)

/-! ## 4. `atexit` / `__cxa_atexit` / `__funcs_on_exit` Contracts -/

/-- AAPCS64 callback contract for one registered `__cxa_atexit` destructor `func(arg)`
    consuming resource `preR` and producing `postR` with stack usage `cbStackNeed`. -/
@[expose] def atexitCallbackSpec (arg : BitVec 64) (cbStackNeed : Nat)
    (preR postR : SepProp) : AbiSpec where
  stackNeed := cbStackNeed
  pre := fun rb => ⌜rb.x0 = arg⌝ ∗ preR
  post := fun _ _ => postR

#derive_abi_frames atexitCallbackSpec

/-- General AAPCS64 contract for `__cxa_atexit(func, arg, dso)` when `entries.length < 32`
    (registers into static `builtin` without calling `calloc`), carrying `libc.need_locks = 0`
    explicitly in `pre`/`post`. -/
@[expose] def cxaAtexitSpec (stackNeed : Nat) (libcAddr : BitVec 64) (dqLibc : Dfrac)
    (lockAddr headAddr slotAddr builtinAddr : BitVec 64)
    (entries : List (BitVec 64 × BitVec 64)) (func arg : BitVec 64) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = func ∧ rb.x1 = arg ∧ entries.length < 32⌝ ∗
    ptsTo (libcAddr + 3#64) dqLibc [0#8] ∗
    AtexitState lockAddr headAddr slotAddr builtinAddr entries
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
    ptsTo (libcAddr + 3#64) dqLibc [0#8] ∗
    AtexitState lockAddr headAddr slotAddr builtinAddr (entries ++ [(func, arg)])

#derive_abi_frames cxaAtexitSpec

/-- Persistent-`ctx` variant of `cxaAtexitSpec` for callers that hold
    `ptsTo (libcAddr + 3#64) .discarded [0#8]` in `ctx`. -/
@[expose] def cxaAtexitCtxSpec (stackNeed : Nat)
    (lockAddr headAddr slotAddr builtinAddr : BitVec 64)
    (entries : List (BitVec 64 × BitVec 64)) (func arg : BitVec 64) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = func ∧ rb.x1 = arg ∧ entries.length < 32⌝ ∗
    AtexitState lockAddr headAddr slotAddr builtinAddr entries
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
    AtexitState lockAddr headAddr slotAddr builtinAddr (entries ++ [(func, arg)])

#derive_abi_frames cxaAtexitCtxSpec

/-- `AbiSpec` for `atexit(fn)` when no handlers are yet registered
    (`AtexitEmptyStateAt → AtexitOneStateAt`). -/
@[expose] def atexitFirstSpec (stackNeed : Nat) (libcAddr : BitVec 64) (dqLibc : Dfrac)
    (lockAddr headAddr slotAddr builtinAddr callAddr fn : BitVec 64) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = fn⌝ ∗
    ptsTo (libcAddr + 3#64) dqLibc [0#8] ∗
    AtexitEmptyStateAt lockAddr headAddr slotAddr builtinAddr
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
    ptsTo (libcAddr + 3#64) dqLibc [0#8] ∗
    AtexitOneStateAt lockAddr headAddr slotAddr builtinAddr callAddr fn

#derive_abi_frames atexitFirstSpec

/-- General AAPCS64 contract for `__funcs_on_exit()` (`stackNeed = 64 + cbStackNeed`)
    draining `entries` (`entries.length ≤ 32`) in LIFO order (`preR → postR`), carrying
    `libc.need_locks = 0` explicitly in `pre`/`post`. -/
@[expose] def funcsOnExitSpec (libcAddr : BitVec 64) (dqLibc : Dfrac)
    (lockAddr headAddr slotAddr builtinAddr : BitVec 64)
    (entries : List (BitVec 64 × BitVec 64)) (cbStackNeed : Nat)
    (preR postR : SepProp) : AbiSpec where
  stackNeed := 64 + cbStackNeed
  pre := fun _ =>
    ptsTo (libcAddr + 3#64) dqLibc [0#8] ∗
    AtexitState lockAddr headAddr slotAddr builtinAddr entries ∗ preR
  post := fun _ _ =>
    ptsTo (libcAddr + 3#64) dqLibc [0#8] ∗
    AtexitDone lockAddr headAddr slotAddr builtinAddr ∗ postR

#derive_abi_frames funcsOnExitSpec

/-- Persistent-`ctx` variant of `funcsOnExitSpec` for callers that hold
    `ptsTo (libcAddr + 3#64) .discarded [0#8]` in `ctx`. -/
@[expose] def funcsOnExitCtxSpec (lockAddr headAddr slotAddr builtinAddr : BitVec 64)
    (entries : List (BitVec 64 × BitVec 64)) (cbStackNeed : Nat)
    (preR postR : SepProp) : AbiSpec where
  stackNeed := 64 + cbStackNeed
  pre := fun _ => AtexitState lockAddr headAddr slotAddr builtinAddr entries ∗ preR
  post := fun _ _ => AtexitDone lockAddr headAddr slotAddr builtinAddr ∗ postR

#derive_abi_frames funcsOnExitCtxSpec

/-- `AbiSpec` for `__funcs_on_exit()` when `head = 0` (no handlers registered). -/
@[expose] def funcsOnExitEmptySpec (libcAddr : BitVec 64) (dqLibc : Dfrac)
    (headAddr : BitVec 64) : AbiSpec where
  stackNeed := 64
  pre := fun _ =>
    ptsTo (libcAddr + 3#64) dqLibc [0#8] ∗
    AtexitHeadNullAt headAddr
  post := fun _ _ =>
    ptsTo (libcAddr + 3#64) dqLibc [0#8] ∗
    AtexitHeadNullAt headAddr

#derive_abi_frames funcsOnExitEmptySpec

/-- `AbiSpec` for `__funcs_on_exit()` with 1 registered `atexit(fn)` handler (`P0 → P1`). -/
@[expose] def funcsOnExitOneSpec (libcAddr : BitVec 64) (dqLibc : Dfrac)
    (lockAddr headAddr slotAddr builtinAddr callAddr fn : BitVec 64)
    (sHandler : Nat) (P0 P1 : SepProp) : AbiSpec where
  stackNeed := 64 + sHandler
  pre := fun _ =>
    ptsTo (libcAddr + 3#64) dqLibc [0#8] ∗
    AtexitOneStateAt lockAddr headAddr slotAddr builtinAddr callAddr fn ∗ P0
  post := fun _ _ =>
    ptsTo (libcAddr + 3#64) dqLibc [0#8] ∗
    AtexitDoneStateAt lockAddr headAddr slotAddr builtinAddr ∗ P1

#derive_abi_frames funcsOnExitOneSpec

/-! ## 5. `__ofl_lock`, `close_file`, `__stdio_exit`, & `__do_fini` Contracts -/

/-- AAPCS64 contract for `__ofl_lock`: returns `oflHeadAddr` in `x0` (`stackNeed := 16`),
    carrying `libc.need_locks = 0` explicitly in `pre`/`post`. -/
@[expose] def oflLockSpec (libcAddr : BitVec 64) (dqLibc : Dfrac)
    (oflHeadAddr : BitVec 64) : AbiSpec where
  stackNeed := 16
  pre := fun _ => ptsTo (libcAddr + 3#64) dqLibc [0#8]
  post := fun _ rb' =>
    ⌜rb'.x0 = oflHeadAddr⌝ ∗ ptsTo (libcAddr + 3#64) dqLibc [0#8]

#derive_abi_frames oflLockSpec

/-- Persistent-`ctx` variant of `oflLockSpec` for callers holding `need_locks == 0` in `ctx`. -/
@[expose] def oflLockCtxSpec (oflHeadAddr : BitVec 64) : AbiSpec where
  stackNeed := 16
  pre := fun _ => emp
  post := fun _ rb' => ⌜rb'.x0 = oflHeadAddr⌝

#derive_abi_frames oflLockCtxSpec

/-- Null-pointer contract for `close_file(NULL)` (`stackNeed = 0` on GCC, `32` on Zig). -/
@[expose] def closeFileNullSpec (stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb => ⌜rb.x0 = 0#64⌝
  post := fun _ _ => emp

#derive_abi_frames closeFileNullSpec

/-- Untouched-`FILE` contract for `close_file(fPtr)` (`stackNeed := 32`): skips `__lockfile`,
    `f->write`, and `f->seek` without modifying the `232`-byte `FILE` struct. -/
@[expose] def closeFileUntouchedSpec (fPtr : BitVec 64) (dq : Dfrac)
    (fileBs : List (BitVec 8)) : AbiSpec where
  stackNeed := 32
  pre := fun rb => ⌜rb.x0 = fPtr ∧ fPtr ≠ 0#64 ∧ UntouchedFileBytes fileBs⌝ ∗ ptsTo fPtr dq fileBs
  post := fun _ _ => ptsTo fPtr dq fileBs

#derive_abi_frames closeFileUntouchedSpec

/-- Seek-path contract for `close_file(fPtr)` when `lock < 0`, `wpos = wbase`, and `rpos ≠ rend`:
    tail-calls `f->seek(f, rpos - rend, SEEK_CUR)` with `seekSpec`. -/
@[expose] def closeFileSeekSpec (fPtr : BitVec 64) (dq : Dfrac) (fileBs : List (BitVec 8))
    (seekSpec : AbiSpec) : AbiSpec where
  stackNeed := Nat.max 32 seekSpec.stackNeed
  pre := fun rb =>
    ⌜rb.x0 = fPtr ∧ fPtr ≠ 0#64 ∧ fileBs.length = 232 ∧
      (word32OfBytesLE fileBs 0x8c).msb = true ∧
      word64OfBytesLE fileBs 0x28 = word64OfBytesLE fileBs 0x38 ∧
      word64OfBytesLE fileBs 0x08 ≠ word64OfBytesLE fileBs 0x10⌝ ∗
    ptsTo fPtr dq fileBs ∗
    seekSpec.pre { rb with
      x0 := fPtr
      x1 := word64OfBytesLE fileBs 0x08 - word64OfBytesLE fileBs 0x10
      x2 := 1#64 }
  post := fun rb rb' =>
    ptsTo fPtr dq fileBs ∗
    seekSpec.post { rb with
      x0 := fPtr
      x1 := word64OfBytesLE fileBs 0x08 - word64OfBytesLE fileBs 0x10
      x2 := 1#64 } rb'

/-- Generic `AbiSpec` for `__stdio_exit` / `__stdio_exit_needed` when `ofl_head = 0` and
    `__stdin_used`/`__stdout_used`/`__stderr_used` point to `inPtr`/`outPtr`/`errPtr`,
    threading arbitrary per-stream `close_file` resources `Q0 → Q3`. -/
@[expose] def stdioExitGenericSpec (libcAddr : BitVec 64) (dqLibc : Dfrac)
    (oflHeadAddr stdinUsedAddr stdoutUsedAddr stderrUsedAddr : BitVec 64)
    (dqOfl dqStdin dqStdout dqStderr : Dfrac)
    (inPtr outPtr errPtr : BitVec 64)
    (sClose : Nat) (Q0 Q3 : SepProp) : AbiSpec where
  stackNeed := 32 + Nat.max 16 sClose
  pre := fun _ =>
    ptsTo (libcAddr + 3#64) dqLibc [0#8] ∗
    ptsToU64 oflHeadAddr dqOfl 0#64 ∗
    ptsToU64 stdinUsedAddr dqStdin inPtr ∗
    ptsToU64 stdoutUsedAddr dqStdout outPtr ∗
    ptsToU64 stderrUsedAddr dqStderr errPtr ∗
    Q0
  post := fun _ _ =>
    ptsTo (libcAddr + 3#64) dqLibc [0#8] ∗
    ptsToU64 oflHeadAddr dqOfl 0#64 ∗
    ptsToU64 stdinUsedAddr dqStdin inPtr ∗
    ptsToU64 stdoutUsedAddr dqStdout outPtr ∗
    ptsToU64 stderrUsedAddr dqStderr errPtr ∗
    Q3

#derive_abi_frames stdioExitGenericSpec

/-- Untouched-streams specialization of `stdioExitGenericSpec` where each of `stdin`, `stdout`,
    and `stderr` is either `NULL` or an untouched `232`-byte `FILE` struct (`stackNeed := 64`). -/
@[expose] def stdioExitUntouchedSpec (libcAddr : BitVec 64) (dqLibc : Dfrac)
    (oflHeadAddr stdinUsedAddr stdoutUsedAddr stderrUsedAddr : BitVec 64)
    (dqOfl dqStdin dqStdout dqStderr : Dfrac)
    (inPtr outPtr errPtr : BitVec 64)
    (inOpt outOpt errOpt : Option (Dfrac × List (BitVec 8))) : AbiSpec :=
  stdioExitGenericSpec libcAddr dqLibc oflHeadAddr stdinUsedAddr stdoutUsedAddr stderrUsedAddr
    dqOfl dqStdin dqStdout dqStderr inPtr outPtr errPtr 32
    (UntouchedStreamOpt inPtr inOpt ∗ UntouchedStreamOpt outPtr outOpt ∗
      UntouchedStreamOpt errPtr errOpt)
    (UntouchedStreamOpt inPtr inOpt ∗ UntouchedStreamOpt outPtr outOpt ∗
      UntouchedStreamOpt errPtr errOpt)

#derive_abi_frames stdioExitUntouchedSpec

/-- `AbiSpec` for GCC `__do_fini` when `__cxa_finalize` is non-zero and satisfies `dummyNoopSpec`,
    and `__deregister_frame_info = 0`: transitions `finalized` from `[0#8]` to `[1#8]` while
    preserving `dso_handle` (`8` bytes). -/
@[expose] def doFiniCxaNoopSpec (finalizedAddr dsoHandleAddr : BitVec 64)
    (dqDso : Dfrac) (dsoVal : BitVec 64) : AbiSpec where
  stackNeed := 16
  pre := fun _ =>
    ptsTo finalizedAddr .full [0#8] ∗
    ptsToU64 dsoHandleAddr dqDso dsoVal
  post := fun _ _ =>
    ptsTo finalizedAddr .full [1#8] ∗
    ptsToU64 dsoHandleAddr dqDso dsoVal

#derive_abi_frames doFiniCxaNoopSpec

/-! ## 6. Persistent-Context Absorption Helper -/

/-- Absorb a persistent assertion `P` held by `ctx` out of a contract's `pre` and `post`. -/
theorem abiCallOk_absorb_pers_pre {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx P : SepProp} [SepPersistent ctx]
    {sn : Nat} {pre0 : MachineRegs → SepProp} {post0 : MachineRegs → MachineRegs → SepProp}
    (hP : ctx ⊢ P)
    (hok : AbiCallOk onExit entry ctx
      { stackNeed := sn
        pre := fun rb => P ∗ pre0 rb
        post := fun rb rb' => P ∗ post0 rb rb' }) :
    AbiCallOk onExit entry ctx
      { stackNeed := sn, pre := pre0, post := post0 } := by
  rw [AbiCallOk.def_iff] at hok ⊢
  intro rb cap hsp hcap
  have hDup : ctx ⊢ ctx ∗ P :=
    Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right ctx hP)
  refine Reaches.conseq ?_ (fun pc' => ?_) (hok rb cap hsp hcap)
  · refine Entails.trans (sepConj_mono_left _ hDup) ?_
    dsimp only []
    sep_perm
  · refine sepConj_mono_right _ (sepExists_mono fun rb' => ?_)
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    dsimp only []
    exact sepConj_elim_right P _

end

end VerifiedLibraries.Musl.StdioExit
