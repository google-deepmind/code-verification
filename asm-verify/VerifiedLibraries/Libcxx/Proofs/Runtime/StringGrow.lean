/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic
public import ProofLib.Arm64.ABI.V2
public import VerifiedLibraries.CxxAbi.Proofs.NewDelete
public import VerifiedLibraries.Mallocng.Proofs.Iface
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.Libcxx.Proofs.Pure.SsoString
public import VerifiedLibraries.Libcxx.Proofs.Containers.StringAt
public import VerifiedLibraries.Libcxx.Generated.LibcxxAtoms

import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Libcxx.Generated.StringGrowDecomp

/-!
# LLVM `libc++` `basic_string<char>::__grow_by_and_replace` Proof

Placement-generic ProofLib V5 Tier 0 (`MidProg`) proof over abstract `pl : LinkPlacement` for
`std::__1::basic_string<char>::__grow_by_and_replace(size_t, size_t, size_t, size_t, size_t, size_t, const char*)`
(`std_1_basic_string_grow_by_and_replaceAtom`, 83 instructions, 6 relocations, 112-byte stack frame):

- Computes `newCap = growByAndReplaceCap curCap (old_cap + delta_cap)` where `curCap` is read
  from `*this` (`22` in SSO mode, `oldCap - 1` in Long mode) and rounded up via
  `Pure.alignAllocSize`.
- Exports an allocator-parametric, exact-capacity raw theorem
  (`libcxx_string_grow_by_and_replace_raw_liveVeneers_{fnSpecAt,abi_ok}`) over live-site veneers
  (`StringGrowLiveVeneersLoaded`, covering `[0xa0, 0xc4, 0xd8, 0xfc, 0x118]` while leaving the dead
  `__throw_length_error` site `0x148` unconstrained) and arbitrary `_Znwm` / `_ZdlPvm` contracts
  (`stringGrowNewSpec`, `stringGrowDeleteSpec`).
- Derives the budgeted and capped `AbiCallOk` / `@[fn_spec]` theorems directly on top of the raw
  V5 theorem.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.CxxAbi
open VerifiedLibraries.Mallocng
open VerifiedLibraries.MuslRust
open VerifiedLibraries.Libcxx.Generated.StringGrowDecomp

public section

/-! ## 1. Growth Capacity, Budget Bounds, & Capacity-Bounded Predicate -/

/-- Allocation byte capacity chosen by LLVM `22.1.8` `libc++`
    `basic_string<char>::__grow_by_and_replace` given current usable capacity `curCap`
    (`22` in SSO mode, `cap - 1` in Long mode) and requested minimum usable capacity `reqCap`
    (`old_cap + delta_cap`): rounds `max reqCap (2 * curCap) + 1` up via `Pure.alignAllocSize`. -/
@[expose] def growByAndReplaceCap (curCap reqCap : Nat) : Nat :=
  Pure.alignAllocSize (max reqCap (2 * curCap))

theorem growByAndReplaceCap_eq {curCap reqCap : Nat} (hcur : 22 ≤ curCap) :
    growByAndReplaceCap curCap reqCap = (max reqCap (2 * curCap) / 8 + 1) * 8 := by
  unfold growByAndReplaceCap Pure.alignAllocSize Pure.alignUp8
  have hge : 44 ≤ max reqCap (2 * curCap) := by omega
  have hne : (max reqCap (2 * curCap) + 1 + 7) / 8 * 8 ≠ 24 := by omega
  rw [ite_eq_right hne]
  omega

theorem growByAndReplaceCap_even (curCap reqCap : Nat) :
    growByAndReplaceCap curCap reqCap % 2 = 0 :=
  Pure.alignAllocSize_even _

theorem growByAndReplaceCap_ge_48 {curCap reqCap : Nat} (hcur : 22 ≤ curCap) :
    48 ≤ growByAndReplaceCap curCap reqCap := by
  rw [growByAndReplaceCap_eq hcur]
  omega

theorem growByAndReplaceCap_gt_req (curCap reqCap : Nat) :
    reqCap < growByAndReplaceCap curCap reqCap := by
  have h := Pure.alignAllocSize_ge (max reqCap (2 * curCap))
  unfold growByAndReplaceCap
  omega

theorem growByAndReplaceCap_le_double {curCap reqCap : Nat} (hcur : curCap ≤ reqCap) :
    growByAndReplaceCap curCap reqCap ≤ Pure.alignAllocSize (2 * reqCap) := by
  unfold growByAndReplaceCap Pure.alignAllocSize Pure.alignUp8
  have hle : max reqCap (2 * curCap) ≤ 2 * reqCap := by omega
  split <;> split <;> omega

/-- Worst-case physical-memory budget consumed by `__grow_by_and_replace` for any string
    whose current usable capacity satisfies `curCap ≤ req`: upper-bounds
    `Mallocng.Pure.mallocPhysCost c` over all `req < c ≤ Pure.alignAllocSize (2 * req)`,
    accounting for the drop in `mallocPhysCost` at `MMAP_THRESHOLD`. -/
@[expose] def growByAndReplaceMaxPhysCost (req : Nat) : Nat :=
  let maxNewCap := Pure.alignAllocSize (2 * req)
  if Mallocng.Pure.MMAP_THRESHOLD ≤ req then
    Mallocng.Pure.mallocPhysCost maxNewCap
  else
    max (min 1081344 (131072 + 48 * maxNewCap)) (Mallocng.Pure.mallocPhysCost maxNewCap)

/-- Worst-case VA-slot budget consumed by `__grow_by_and_replace` for any string whose
    current usable capacity satisfies `curCap ≤ req`: `12` when `req ≥ MMAP_THRESHOLD`
    (guaranteed individual `mmap`), `32` otherwise. -/
@[expose] def growByAndReplaceMaxSlotsCost (req : Nat) : Nat :=
  if Mallocng.Pure.MMAP_THRESHOLD ≤ req then 12 else 32

/-- Allocation budget guard for `__grow_by_and_replace` given available physical bytes
    `physAvail`, available VA slots `slotsAvail`, and requested minimum usable capacity `req`
    (`rb.x1.toNat + rb.x2.toNat`, with current usable capacity `≤ req`). -/
@[expose] def growByAndReplaceGuard (physAvail slotsAvail req : Nat) : Prop :=
  Pure.alignAllocSize (2 * req) ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
  growByAndReplaceMaxPhysCost req ≤ physAvail ∧
  growByAndReplaceMaxSlotsCost req ≤ slotsAvail

theorem mallocPhysCost_le_growByAndReplaceMaxPhysCost {req c : Nat}
    (hgt : req < c) (hle : c ≤ Pure.alignAllocSize (2 * req)) :
    Mallocng.Pure.mallocPhysCost c ≤ growByAndReplaceMaxPhysCost req := by
  unfold growByAndReplaceMaxPhysCost Mallocng.Pure.mallocPhysCost
  have hpage : ∀ a b : Nat, a ≤ b → Arm64.Process.pageAlignUp a ≤ Arm64.Process.pageAlignUp b := by
    intro a b hab
    unfold Arm64.Process.pageAlignUp Obj.pageSize
    omega
  by_cases hreq : Mallocng.Pure.MMAP_THRESHOLD ≤ req
  · rw [ite_eq_left hreq]
    have hc : ¬ c < Mallocng.Pure.MMAP_THRESHOLD := by omega
    have hm : ¬ Pure.alignAllocSize (2 * req) < Mallocng.Pure.MMAP_THRESHOLD := by omega
    rw [ite_eq_right hc, ite_eq_right hm]
    have hp := hpage (c + 20) (Pure.alignAllocSize (2 * req) + 20) (by omega)
    omega
  · rw [ite_eq_right hreq]
    by_cases hc : c < Mallocng.Pure.MMAP_THRESHOLD
    · rw [ite_eq_left hc]
      have h1 : min 1081344 (131072 + 48 * c) ≤
          min 1081344 (131072 + 48 * Pure.alignAllocSize (2 * req)) := by omega
      exact Nat.le_trans h1 (Nat.le_max_left _ _)
    · rw [ite_eq_right hc]
      have hm : ¬ Pure.alignAllocSize (2 * req) < Mallocng.Pure.MMAP_THRESHOLD := by omega
      rw [ite_eq_right hm]
      have hp := hpage (c + 20) (Pure.alignAllocSize (2 * req) + 20) (by omega)
      exact Nat.le_trans (by omega) (Nat.le_max_right _ _)

theorem mallocSlotsCost_le_growByAndReplaceMaxSlotsCost {req c : Nat} (hgt : req < c) :
    Mallocng.Pure.mallocSlotsCost c ≤ growByAndReplaceMaxSlotsCost req := by
  unfold growByAndReplaceMaxSlotsCost Mallocng.Pure.mallocSlotsCost
  by_cases hreq : Mallocng.Pure.MMAP_THRESHOLD ≤ req
  · rw [ite_eq_left hreq, ite_eq_right (by omega)]
    exact Nat.le_refl _
  · rw [ite_eq_right hreq]
    split <;> omega

/-- Owning LLVM `libc++` `std::string` at `strPtr` whose current usable capacity (`22` in SSO
    mode, `cap - 1` in Long mode) is at most `capBound`.
    Required by `__grow_by_and_replace`, which reads `this->capacity()` from `*this` and allocates
    `alignAllocSize (max (old_cap + delta_cap) (2 * this->capacity()))`. -/
@[expose] def LibcxxStringCapLeAt (block : BitVec 64 → Nat → SepProp)
    (strPtr : BitVec 64) (bs : List (BitVec 8)) (capBound : Nat) : SepProp :=
  LibcxxStringSsoAt strPtr bs ∨ₛ
  (∃ₛ cap : Nat, ∃ₛ dataPtr : BitVec 64,
    ⌜cap - 1 ≤ capBound⌝ ∗ LibcxxStringLongAt block strPtr bs cap dataPtr)

theorem libcxxStringCapLeAt_of_sso (block : BitVec 64 → Nat → SepProp)
    (strPtr : BitVec 64) (bs : List (BitVec 8)) (capBound : Nat) :
    LibcxxStringSsoAt strPtr bs ⊢ LibcxxStringCapLeAt block strPtr bs capBound :=
  sepOr_intro_left _ _

theorem libcxxStringCapLeAt_of_long (block : BitVec 64 → Nat → SepProp)
    (strPtr : BitVec 64) (bs : List (BitVec 8)) {cap capBound : Nat} (dataPtr : BitVec 64)
    (hle : cap - 1 ≤ capBound) :
    LibcxxStringLongAt block strPtr bs cap dataPtr ⊢
      LibcxxStringCapLeAt block strPtr bs capBound := by
  refine Entails.trans ?_ (sepOr_intro_right _ _)
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ dataPtr)
  exact pure_sepConj_intro_left hle Entails.rfl

theorem libcxxStringCapLeAt_to_stringAt (block : BitVec 64 → Nat → SepProp)
    (strPtr : BitVec 64) (bs : List (BitVec 8)) (capBound : Nat) :
    LibcxxStringCapLeAt block strPtr bs capBound ⊢ LibcxxStringAt block strPtr bs := by
  refine sepOr_elim (sepOr_intro_left _ _) ?_
  refine sepExists_elim fun cap => sepExists_elim fun dataPtr => ?_
  refine pure_sepConj_elim_left fun _ => ?_
  exact libcxxStringAt_of_long block strPtr bs cap dataPtr

theorem libcxxStringCapLeAt_mono (block : BitVec 64 → Nat → SepProp)
    (strPtr : BitVec 64) (bs : List (BitVec 8)) {b1 b2 : Nat} (hle : b1 ≤ b2) :
    LibcxxStringCapLeAt block strPtr bs b1 ⊢ LibcxxStringCapLeAt block strPtr bs b2 := by
  refine sepOr_elim (sepOr_intro_left _ _) ?_
  refine sepExists_elim fun cap => sepExists_elim fun dataPtr => ?_
  refine pure_sepConj_elim_left fun h => ?_
  exact libcxxStringCapLeAt_of_long block strPtr bs dataPtr (Nat.le_trans h hle)

/-! ## 2. Live-Veneer Bundle & Allocator-Parametric Raw Specifications -/

/-- Persistent bundle asserting that any linker range-extension veneers at the 5 live call sites
    (`0xa0` `_Znwm`, `0xc4` `memmove`, `0xd8` `memcpy`, `0xfc` `memmove`, `0x118` `_ZdlPvm`) of
    `std_1_basic_string_grow_by_and_replaceAtom` are 4-byte aligned and loaded in executable
    memory. The dead `__throw_length_error` site (`0x148`) is unconstrained. -/
@[expose] def StringGrowLiveVeneersLoaded (pl : LinkPlacement) : SepProp :=
  □ (∀ₛ (r : RelocSite) (v : BitVec 64),
    ⌜r ∈ std_1_basic_string_grow_by_and_replaceAtom.relocs ∧
     (r.kind = .call26 ∨ r.kind = .jump26) ∧
     (r.offset = 0xa0 ∨ r.offset = 0xc4 ∨ r.offset = 0xd8 ∨ r.offset = 0xfc ∨ r.offset = 0x118) ∧
     pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id r.offset = some v⌝ -∗
    (⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl.resolveTarget r.target r.addend)))

instance instSepPersistentStringGrowLiveVeneersLoaded (pl : LinkPlacement) :
    SepPersistent (StringGrowLiveVeneersLoaded pl) := by
  unfold StringGrowLiveVeneersLoaded
  infer_instance

/-- Discharge `StringGrowLiveVeneersLoaded` from `veneerAt = none` at the 5 live call sites
    (`0xa0`, `0xc4`, `0xd8`, `0xfc`, `0x118`), leaving the dead throw offset (`0x148`)
    unconstrained. -/
theorem stringGrowLiveVeneersLoaded_of_none {pl : LinkPlacement}
    (hA0 : pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id 0xa0 = none)
    (hC4 : pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id 0xc4 = none)
    (hD8 : pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id 0xd8 = none)
    (hFC : pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id 0xfc = none)
    (h118 : pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id 0x118 = none) :
    emp ⊢ StringGrowLiveVeneersLoaded pl := by
  unfold StringGrowLiveVeneersLoaded
  refine Entails.trans (SepPersistent.persistent (P := emp)) (pers_mono ?_)
  refine sepForall_intro fun r => sepForall_intro fun v => sepImp_intro ?_
  refine pure_sepConj_elim_right fun ⟨_, _, hOff, hVen⟩ => ?_
  rcases hOff with h | h | h | h | h
  · rw [h, hA0] at hVen; cases hVen
  · rw [h, hC4] at hVen; cases hVen
  · rw [h, hD8] at hVen; cases hVen
  · rw [h, hFC] at hVen; cases hVen
  · rw [h, h118] at hVen; cases hVen

/-- Weaken full `AtomVeneersLoaded` to `StringGrowLiveVeneersLoaded`. -/
theorem stringGrowLiveVeneersLoaded_of_atomVeneersLoaded {pl : LinkPlacement} :
    AtomVeneersLoaded std_1_basic_string_grow_by_and_replaceAtom pl ⊢
      StringGrowLiveVeneersLoaded pl := by
  unfold AtomVeneersLoaded StringGrowLiveVeneersLoaded
  refine pers_mono (sepForall_intro fun r => sepForall_intro fun v => sepImp_intro ?_)
  refine pure_sepConj_elim_right fun ⟨hMem, hKind, _, hVen⟩ => ?_
  have h1 : (∀ₛ (r0 : RelocSite) (v0 : BitVec 64),
      ⌜r0 ∈ std_1_basic_string_grow_by_and_replaceAtom.relocs ∧
       (r0.kind = .call26 ∨ r0.kind = .jump26) ∧
       pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id r0.offset = some v0⌝ -∗
      (⌜v0.toNat % 4 = 0⌝ ∗ VeneerLoaded v0 (pl.resolveTarget r0.target r0.addend))) ⊢
      (⌜r ∈ std_1_basic_string_grow_by_and_replaceAtom.relocs ∧
       (r.kind = .call26 ∨ r.kind = .jump26) ∧
       pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id r.offset = some v⌝ -∗
      (⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl.resolveTarget r.target r.addend))) :=
    Entails.trans (sepForall_elim _ r) (sepForall_elim _ v)
  exact Entails.trans h1 (Entails.trans (Entails.of_eq (sepConj_emp _).symm)
    (Entails.trans (sepConj_mono_right _ (pure_intro ⟨hMem, hKind, hVen⟩)) (sepImp_mp _ _)))

/-- Abstract allocator `_Znwm(reqBytes)` contract parameterized over arbitrary allocator states
    `(allocPre, allocMid)` and ownership predicate `block`. -/
@[expose] def stringGrowNewSpec (allocPre allocMid : SepProp)
    (block : BitVec 64 → Nat → SepProp) (reqBytes newStack : Nat) : AbiSpec where
  stackNeed := newStack
  pre := fun rb =>
    ⌜rb.x0 = BitVec.ofNat 64 reqBytes⌝ ∗ allocPre
  post := fun _ rb' =>
    let ptr := rb'.x0
    ⌜ptr ≠ 0#64 ∧ ptr.toNat + reqBytes ≤ USER_VA_LIMIT⌝ ∗
    ptsToUninit ptr reqBytes ∗
    block ptr reqBytes ∗
    allocMid

#derive_abi_frames stringGrowNewSpec

/-- Abstract allocator `_ZdlPvm(oldBuf, oldBytes)` contract parameterized over arbitrary allocator
    states `(allocMid, allocPost)` and ownership predicate `block`. -/
@[expose] def stringGrowDeleteSpec (allocMid allocPost : SepProp)
    (block : BitVec 64 → Nat → SepProp) (oldBuf : BitVec 64)
    (oldBytes deleteStack : Nat) : AbiSpec where
  stackNeed := deleteStack
  pre := fun rb =>
    ⌜rb.x0 = oldBuf ∧ rb.x1 = BitVec.ofNat 64 oldBytes ∧ oldBuf ≠ 0#64⌝ ∗
    ptsToUninit oldBuf oldBytes ∗
    block oldBuf oldBytes ∗
    allocMid
  post := fun _ _ => allocPost

#derive_abi_frames stringGrowDeleteSpec

/-- Allocator-parametric, exact-capacity AAPCS64 contract for
    `std::__1::basic_string<char>::__grow_by_and_replace(oldCap, deltaCap, oldSz, nCopy, nDel, nAdd, pNew)`
    (`std_1_basic_string_grow_by_and_replaceAtom`, 83 insns,
    `stackNeed := 112 + max newStack deleteStack`).
    Takes an explicit mode `isLong` (`LibcxxStringLongAt` when `isLong = true`, `LibcxxStringSsoAt`
    when `isLong = false`), pins `reqCap = rb.x1.toNat + rb.x2.toNat`, and guarantees exact output
    capacity `newCap = growByAndReplaceCap (if isLong then oldCap - 1 else 22) reqCap`. -/
@[expose] def libcxxStringGrowByAndReplaceRawSpec
    (block : BitVec 64 → Nat → SepProp)
    (isLong : Bool) (oldCap : Nat) (oldDataPtr : BitVec 64)
    (reqCap : Nat) (dq : Dfrac) (bs srcBs : List (BitVec 8))
    (allocPre allocPost : SepProp) (newStack deleteStack : Nat) : AbiSpec where
  stackNeed := 112 + Nat.max newStack deleteStack
  pre := fun rb =>
    let curCap := if isLong then oldCap - 1 else 22
    let newCap := growByAndReplaceCap curCap reqCap
    ⌜rb.x1.toNat + rb.x2.toNat = reqCap ∧
      rb.x3.toNat = bs.length ∧
      rb.x4.toNat + rb.x5.toNat ≤ bs.length ∧
      rb.x6.toNat = srcBs.length ∧
      bs.length - rb.x5.toNat + srcBs.length < newCap ∧
      newCap < 2 ^ 63⌝ ∗
    (if isLong then LibcxxStringLongAt block rb.x0 bs oldCap oldDataPtr
     else LibcxxStringSsoAt rb.x0 bs) ∗
    ptsTo rb.x7 dq srcBs ∗
    allocPre
  post := fun rb _ =>
    let curCap := if isLong then oldCap - 1 else 22
    let newCap := growByAndReplaceCap curCap reqCap
    let newBs := bs.take rb.x4.toNat ++ srcBs ++ bs.drop (rb.x4.toNat + rb.x5.toNat)
    (∃ₛ newPtr : BitVec 64,
      LibcxxStringLongAt block rb.x0 newBs newCap newPtr) ∗
    ptsTo rb.x7 dq srcBs ∗
    allocPost

#derive_abi_frames libcxxStringGrowByAndReplaceRawSpec

/-- V2 `CallSpec` (8 GPR args, void return) corresponding to
    `libcxxStringGrowByAndReplaceRawSpec`. -/
@[expose] def libcxxStringGrowByAndReplaceRawCallSpec
    (block : BitVec 64 → Nat → SepProp)
    (isLong : Bool) (oldCap : Nat) (oldDataPtr : BitVec 64)
    (reqCap : Nat) (dq : Dfrac) (bs srcBs : List (BitVec 8))
    (allocPre allocPost : SepProp) (newStack deleteStack : Nat) : CallSpec :=
  CallSpec.ofAbiSpec
    (CallSig.c 8 0 (112 + Nat.max newStack deleteStack) .sysv)
    (libcxxStringGrowByAndReplaceRawSpec block isLong oldCap oldDataPtr reqCap dq bs srcBs
      allocPre allocPost newStack deleteStack)

/-! ## 3. Public Budgeted & Capped `AbiSpec` Contracts -/

/-- Budgeted AAPCS64 contract for
    `std::__1::basic_string<char>::__grow_by_and_replace(oldCap, deltaCap, oldSz, nCopy, nDel, nAdd, pNew)`
    (`_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE21__grow_by_and_replaceEmmmmmmPKc`,
    83 insns). Guarantees the resulting string is Long with `cap' > rb.x1 + rb.x2` and preserves
    the exact worst-case heap budget slack. -/
@[expose] def libcxxStringGrowByAndReplaceBudgetSpec
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs srcBs : List (BitVec 8))
    (physAvail slotsAvail newStack deleteStack : Nat) : AbiSpec where
  stackNeed := 112 + Nat.max newStack deleteStack
  pre := fun rb =>
    let req := rb.x1.toNat + rb.x2.toNat
    ⌜rb.x3.toNat = bs.length ∧
      rb.x4.toNat + rb.x5.toNat ≤ bs.length ∧
      rb.x6.toNat = srcBs.length ∧
      bs.length - rb.x5.toNat + srcBs.length ≤ req ∧
      22 < req ∧
      req < 2 ^ 64 ∧
      growByAndReplaceGuard physAvail slotsAvail req⌝ ∗
    LibcxxStringCapLeAt block rb.x0 bs req ∗
    ptsTo rb.x7 dq srcBs ∗
    heap physAvail slotsAvail
  post := fun rb _ =>
    let req := rb.x1.toNat + rb.x2.toNat
    let newBs := bs.take rb.x4.toNat ++ srcBs ++ bs.drop (rb.x4.toNat + rb.x5.toNat)
    (∃ₛ cap' : Nat, ∃ₛ dataPtr' : BitVec 64,
      ⌜req < cap'⌝ ∗ LibcxxStringLongAt block rb.x0 newBs cap' dataPtr') ∗
    ptsTo rb.x7 dq srcBs ∗
    (∃ₛ phys' slots' : Nat,
      ⌜physAvail - growByAndReplaceMaxPhysCost req ≤ phys' ∧
        slotsAvail - growByAndReplaceMaxSlotsCost req ≤ slots'⌝ ∗
      heap phys' slots')

#derive_abi_frames libcxxStringGrowByAndReplaceBudgetSpec

/-- Parametric AAPCS64 contract for `__grow_by_and_replace` over caller-chosen `heapPre`/`heapPost`
    and `growGuard : Nat → Prop`, using `LibcxxStringCapLeAt` to bound the existing usable capacity
    by `rb.x1.toNat + rb.x2.toNat` (satisfied automatically at every `basic_string::append` call
    site, where `old_cap = this->capacity() < bs.length + srcBs.length = rb.x1 + rb.x2`). -/
@[expose] def libcxxStringGrowByAndReplaceCappedSpec (heapPre heapPost : SepProp)
    (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) (bs srcBs : List (BitVec 8))
    (growGuard : Nat → Prop := fun _ => True) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x3.toNat = bs.length ∧
      rb.x4.toNat + rb.x5.toNat ≤ bs.length ∧
      rb.x6.toNat = srcBs.length ∧
      bs.length - rb.x5.toNat + srcBs.length ≤ rb.x1.toNat + rb.x2.toNat ∧
      22 < rb.x1.toNat + rb.x2.toNat ∧
      rb.x1.toNat + rb.x2.toNat < 2 ^ 64 ∧
      growGuard (rb.x1.toNat + rb.x2.toNat)⌝ ∗
    LibcxxStringCapLeAt block rb.x0 bs (rb.x1.toNat + rb.x2.toNat) ∗
    ptsTo rb.x7 dq srcBs ∗
    heapPre
  post := fun rb _ =>
    LibcxxStringAt block rb.x0
      (bs.take rb.x4.toNat ++ srcBs ++ bs.drop (rb.x4.toNat + rb.x5.toNat)) ∗
    ptsTo rb.x7 dq srcBs ∗
    heapPost

#derive_abi_frames libcxxStringGrowByAndReplaceCappedSpec

end -- public section

/-! ## 4. Private V5 Tier-0 Environment, Live-Veneer Bridge, & `MidProg` Proof -/

private def stringGrowProg : MidProg :=
  MidProg.add MidProg.empty 4 { fn := stringGrow_l2, cc := 0 }

private def stringGrowSymAddr (pl : LinkPlacement) : SymId → BitVec 64 := fun s =>
  if s == 0 then pl.symAddr "_Znwm"
  else if s == 1 then pl.symAddr "memmove"
  else if s == 2 then pl.symAddr "memcpy"
  else if s == 3 then pl.symAddr "_ZdlPvm"
  else pl.atomAddr std_1_basic_string_grow_by_and_replaceAtom.id

private def stringGrowStackOf (newStack deleteStack : Nat) : SymId → Nat := fun s =>
  if s == 0 then newStack
  else if s == 1 then 0
  else if s == 2 then 0
  else if s == 3 then deleteStack
  else 112 + Nat.max newStack deleteStack

private def stringGrowNewV4Spec (allocPre allocMid : SepProp)
    (block : BitVec 64 → Nat → SepProp) (reqBytes : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 1 1 1
    (fun
      | [reqBv] => ⌜reqBv = BitVec.ofNat 64 reqBytes⌝ ∗ allocPre
      | _ => ⌜False⌝)
    (fun _ rets =>
      match rets with
      | [ptr] =>
        ⌜ptr ≠ 0#64 ∧ ptr.toNat + reqBytes ≤ USER_VA_LIMIT⌝ ∗
        ptsToUninit ptr reqBytes ∗
        block ptr reqBytes ∗
        allocMid
      | _ => ⌜False⌝)

private def stringGrowCopyV4Spec (dq : Dfrac) (slice : List (BitVec 8)) : V4CallSpec SepProp :=
  mkV4GprSpec 2 3 1
    (fun
      | [dst, src, len] =>
        ⌜slice.length = len.toNat ∧
          dst.toNat + len.toNat ≤ 2 ^ 64 ∧
          src.toNat + len.toNat ≤ 2 ^ 64⌝ ∗
        ptsToUninit dst len.toNat ∗
        ptsTo src dq slice
      | _ => ⌜False⌝)
    (fun args rets =>
      match args, rets with
      | [dst, src, _], [ret] =>
        ptsTo dst .full slice ∗
        ptsTo src dq slice ∗
        ⌜ret = dst⌝
      | _, _ => ⌜False⌝)

private def stringGrowDeleteV4Spec (allocMid allocPost : SepProp)
    (block : BitVec 64 → Nat → SepProp) (oldBuf : BitVec 64) (oldBytes : Nat) :
    V4CallSpec SepProp :=
  mkV4GprSpec 3 2 0
    (fun
      | [p, sz] =>
        ⌜p = oldBuf ∧ sz = BitVec.ofNat 64 oldBytes ∧ oldBuf ≠ 0#64⌝ ∗
        ptsToUninit oldBuf oldBytes ∗
        block oldBuf oldBytes ∗
        allocMid
      | _ => ⌜False⌝)
    (fun _ _ => allocPost)

private def stringGrowCfg : arm64V4Arch.CallCfg := { tlsBase := 0#64 }

private def stringGrowExt (pl : LinkPlacement)
    (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) (srcBs : List (BitVec 8))
    (isLong : Bool) (oldCap newCap : Nat) (oldDataPtr : BitVec 64)
    (allocPre allocMid allocPost : SepProp) : arm64V4Arch.EnvCtx :=
  { symAddr := stringGrowSymAddr pl
    calls := fun sym ccId spec =>
      (sym = 0 ∧ ccId = 1 ∧ spec = stringGrowNewV4Spec allocPre allocMid block newCap) ∨
      (sym = 1 ∧ ccId = 2 ∧ ∃ slice : List (BitVec 8), spec = stringGrowCopyV4Spec .full slice) ∨
      (sym = 2 ∧ ccId = 2 ∧ spec = stringGrowCopyV4Spec dq srcBs) ∨
      (sym = 3 ∧ ccId = 3 ∧ isLong = true ∧
        spec = stringGrowDeleteV4Spec allocMid allocPost block oldDataPtr oldCap)
    callsInd := fun _ _ _ => False
    callConvs := stringGrow_ccTable }

private theorem stringGrow_cc0 :
    stringGrow_ccTable.lookup 0 = some (aapcs64CallConv 8 0 0 0 false) := by decide
private theorem stringGrow_cc1 :
    stringGrow_ccTable.lookup 1 = some (aapcs64CallConv 1 1 0 0 false) := by decide
private theorem stringGrow_cc2 :
    stringGrow_ccTable.lookup 2 = some (aapcs64CallConv 3 1 0 0 false) := by decide
private theorem stringGrow_cc3 :
    stringGrow_ccTable.lookup 3 = some (aapcs64CallConv 2 0 0 0 false) := by decide
private theorem stringGrow_cc_eq :
    stringGrow_cc = aapcs64CallConv 8 0 0 0 false := by decide
private theorem stringGrow_frame_eq :
    stringGrow_hints.frameSize = 112 := by decide

private theorem stringGrow_liveOffsets_check :
    std_1_basic_string_grow_by_and_replaceAtom.relocs.all (fun r =>
      if r.kind == .call26 || r.kind == .jump26 then
        if stringGrow_hints.blocks.any
            (fun b => !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4))
        then r.offset == 0xa0 || r.offset == 0xc4 || r.offset == 0xd8 ||
             r.offset == 0xfc || r.offset == 0x118
        else true
      else true) = true := by
  decide

private theorem stringGrow_liveVeneers_to_atomLiveVeneers {pl : LinkPlacement} :
    StringGrowLiveVeneersLoaded pl ⊢
      AtomLiveVeneersLoaded std_1_basic_string_grow_by_and_replaceAtom stringGrow_hints pl := by
  unfold StringGrowLiveVeneersLoaded AtomLiveVeneersLoaded
  refine pers_mono (sepForall_intro fun r => sepForall_intro fun v => sepImp_intro ?_)
  refine pure_sepConj_elim_right fun ⟨hMem, hKind, hLive, hVen⟩ => ?_
  have hAll := List.all_eq_true.mp stringGrow_liveOffsets_check r hMem
  have hk : (r.kind == .call26 || r.kind == .jump26) = true := by
    rcases hKind with h | h <;> simp [h]
  have hl : stringGrow_hints.blocks.any (fun b =>
      !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) = true := by
    rcases hLive with ⟨b, hbMem, hbDead, hlo, hhi⟩
    exact List.any_eq_true.mpr ⟨b, hbMem, by simp [hbDead, hlo, hhi]⟩
  simp only [hk, hl, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hAll
  have hOff : r.offset = 0xa0 ∨ r.offset = 0xc4 ∨ r.offset = 0xd8 ∨
      r.offset = 0xfc ∨ r.offset = 0x118 := by
    rcases hAll with ((((h | h) | h) | h) | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  have h1 : (∀ₛ (r0 : RelocSite) (v0 : BitVec 64),
      ⌜r0 ∈ std_1_basic_string_grow_by_and_replaceAtom.relocs ∧
       (r0.kind = .call26 ∨ r0.kind = .jump26) ∧
       (r0.offset = 0xa0 ∨ r0.offset = 0xc4 ∨ r0.offset = 0xd8 ∨
        r0.offset = 0xfc ∨ r0.offset = 0x118) ∧
       pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id r0.offset = some v0⌝ -∗
      (⌜v0.toNat % 4 = 0⌝ ∗ VeneerLoaded v0 (pl.resolveTarget r0.target r0.addend))) ⊢
      (⌜r ∈ std_1_basic_string_grow_by_and_replaceAtom.relocs ∧
       (r.kind = .call26 ∨ r.kind = .jump26) ∧
       (r.offset = 0xa0 ∨ r.offset = 0xc4 ∨ r.offset = 0xd8 ∨
        r.offset = 0xfc ∨ r.offset = 0x118) ∧
       pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id r.offset = some v⌝ -∗
      (⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl.resolveTarget r.target r.addend))) :=
    Entails.trans (sepForall_elim _ r) (sepForall_elim _ v)
  exact Entails.trans h1 (Entails.trans (Entails.of_eq (sepConj_emp _).symm)
    (Entails.trans (sepConj_mono_right _ (pure_intro ⟨hMem, hKind, hOff, hVen⟩))
      (sepImp_mp _ _)))

private theorem stringGrowExtSound
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) (srcBs : List (BitVec 8))
    (isLong : Bool) (oldCap newCap : Nat) (oldDataPtr : BitVec 64)
    (allocPre allocMid allocPost : SepProp) (newStack deleteStack : Nat)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (stringGrowNewSpec allocPre allocMid block newCap newStack))
    (hmemmove : ∀ slice : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveUninitSpec .full slice))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hdel : isLong = true →
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (stringGrowDeleteSpec allocMid allocPost block oldDataPtr oldCap deleteStack)) :
    Arm64ExtSound onExit ctx
      (stringGrowExt pl block dq srcBs isLong oldCap newCap oldDataPtr allocPre allocMid allocPost)
      (stringGrowStackOf newStack deleteStack) .sysv := by
  intro sym ccId cc sig spec hCall hLk hSig
  rcases hCall with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, slice, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, hLong, rfl⟩
  · have hcc : cc = aapcs64CallConv 1 1 0 0 false := Option.some.inj (hLk.symm.trans stringGrow_cc1)
    subst hcc
    have hSigEq : sig = CallSig.c 1 1 newStack .sysv := by
      have h1 : callConvToCallSig? (aapcs64CallConv 1 1 0 0 false)
          (stringGrowStackOf newStack deleteStack 0) .sysv = some (CallSig.c 1 1 newStack .sysv) := by
        simp [stringGrowStackOf, callConvToCallSig?_aapcs64C]
      exact Option.some.inj (hSig.symm.trans h1)
    subst hSigEq
    exact fnSpecAt_of_abiCallOk_gpr (nArgs := 1) (nRets := 1) (stackNeed := newStack)
      (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hnew
  · have hcc : cc = aapcs64CallConv 3 1 0 0 false := Option.some.inj (hLk.symm.trans stringGrow_cc2)
    subst hcc
    have hSigEq : sig = CallSig.c 3 1 0 .sysv := by
      have h1 : callConvToCallSig? (aapcs64CallConv 3 1 0 0 false)
          (stringGrowStackOf newStack deleteStack 1) .sysv = some (CallSig.c 3 1 0 .sysv) := by
        simp [stringGrowStackOf, callConvToCallSig?_aapcs64C]
      exact Option.some.inj (hSig.symm.trans h1)
    subst hSigEq
    exact fnSpecAt_of_abiCallOk_gpr (nArgs := 3) (nRets := 1) (stackNeed := 0)
      (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) (hmemmove slice)
  · have hcc : cc = aapcs64CallConv 3 1 0 0 false := Option.some.inj (hLk.symm.trans stringGrow_cc2)
    subst hcc
    have hSigEq : sig = CallSig.c 3 1 0 .sysv := by
      have h1 : callConvToCallSig? (aapcs64CallConv 3 1 0 0 false)
          (stringGrowStackOf newStack deleteStack 2) .sysv = some (CallSig.c 3 1 0 .sysv) := by
        simp [stringGrowStackOf, callConvToCallSig?_aapcs64C]
      exact Option.some.inj (hSig.symm.trans h1)
    subst hSigEq
    exact fnSpecAt_of_abiCallOk_gpr (nArgs := 3) (nRets := 1) (stackNeed := 0)
      (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hmemcpy
  · have hcc : cc = aapcs64CallConv 2 0 0 0 false := Option.some.inj (hLk.symm.trans stringGrow_cc3)
    subst hcc
    have hSigEq : sig = CallSig.c 2 0 deleteStack .sysv := by
      have h1 : callConvToCallSig? (aapcs64CallConv 2 0 0 0 false)
          (stringGrowStackOf newStack deleteStack 3) .sysv = some (CallSig.c 2 0 deleteStack .sysv) := by
        simp [stringGrowStackOf, callConvToCallSig?_aapcs64C]
      exact Option.some.inj (hSig.symm.trans h1)
    subst hSigEq
    exact fnSpecAt_of_abiCallOk_gpr (nArgs := 2) (nRets := 0) (stackNeed := deleteStack)
      (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) (hdel hLong)

private theorem grow_no_ovf {curCap reqCap : Nat} {oldCapArg deltaCapArg : BitVec 64}
    (hReqEq : oldCapArg.toNat + deltaCapArg.toNat = reqCap)
    (hNewCapLt63 : growByAndReplaceCap curCap reqCap < 2 ^ 63) :
    evalOvfPred OvfPred.addU W.w64 (deltaCapArg + oldCapArg) 9#64 = false ∧
    (deltaCapArg + oldCapArg).toNat = reqCap := by
  have hGt := growByAndReplaceCap_gt_req curCap reqCap
  have hAdd : (deltaCapArg + oldCapArg).toNat = reqCap := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega
  refine ⟨?_, hAdd⟩
  simp only [evalOvfPred, W.bits, decide_eq_false_iff_not, hAdd]
  have h9 : (9#64 : BitVec 64).toNat = 9 := rfl
  omega

private theorem word64OfBytesLE_zero_truncate8 (b0 : BitVec 8) (rest : List (BitVec 8))
    (hlen : 7 ≤ rest.length) :
    (word64OfBytesLE (b0 :: rest) 0).truncate 8 = b0 := by
  rcases rest with _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _⟩⟩⟩⟩⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · simp only [word64OfBytesLE, word32OfBytesLE, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, BitVec.truncate, BitVec.setWidth_append]
    simp

private theorem grow_sso_word0_lsb {bs slack : List (BitVec 8)}
    (hlen : bs.length ≤ 22) (hslack : slack.length = 22 - bs.length) :
    let ssoBytes := [BitVec.ofNat 8 (bs.length * 2)] ++ bs ++ [0#8] ++ slack
    (word64OfBytesLE ssoBytes 0).truncate 8 &&& 1#8 = 0#8 ∧
    word64OfBytesLE ssoBytes 0 &&& 1#64 = 0#64 := by
  intro ssoBytes
  have hcons : ssoBytes = BitVec.ofNat 8 (bs.length * 2) :: (bs ++ [0#8] ++ slack) := by
    simp [ssoBytes]
  have hrest : 7 ≤ (bs ++ [0#8] ++ slack).length := by simp [hslack]; omega
  have htrunc : (word64OfBytesLE ssoBytes 0).truncate 8 = BitVec.ofNat 8 (bs.length * 2) := by
    rw [hcons]; exact word64OfBytesLE_zero_truncate8 _ _ hrest
  have h8 : BitVec.ofNat 8 (bs.length * 2) &&& 1#8 = 0#8 := by
    apply BitVec.eq_of_toNat_eq
    change ((bs.length * 2) % 2 ^ 8 &&& 1) = 0
    have hlt : bs.length * 2 < 256 := by omega
    rw [Nat.mod_eq_of_lt hlt, Nat.and_one_is_mod]
    omega
  refine ⟨by rw [htrunc]; exact h8, ?_⟩
  have hmod : (word64OfBytesLE ssoBytes 0).toNat % 2 = (BitVec.ofNat 8 (bs.length * 2)).toNat % 2 := by
    have ht := congrArg BitVec.toNat htrunc
    simp only [BitVec.truncate, BitVec.toNat_setWidth] at ht
    omega
  apply BitVec.eq_of_toNat_eq
  change (word64OfBytesLE ssoBytes 0).toNat &&& 1 = 0
  rw [Nat.and_one_is_mod, hmod]
  simp only [BitVec.toNat_ofNat]
  omega

private theorem ptsTo_24_eq_three_u64 (sPtr : BitVec 64) (bs24 : List (BitVec 8))
    (hlen : bs24.length = 24) :
    ptsTo sPtr .full bs24 =
      (ptsToU64 sPtr .full (word64OfBytesLE bs24 0) ∗
       ptsToU64 (sPtr + 8#64) .full (word64OfBytesLE bs24 8) ∗
       ptsToU64 (sPtr + 16#64) .full (word64OfBytesLE bs24 16)) := by
  have hsp : bs24 = bs24.take 8 ++ (bs24.drop 8).take 8 ++ bs24.drop 16 := by
    rw [List.append_assoc, show (bs24.drop 8).take 8 ++ bs24.drop 16 = bs24.drop 8 from by
      have h16 : bs24.drop 16 = (bs24.drop 8).drop 8 := by simp [List.drop_drop]
      rw [h16, List.take_append_drop], List.take_append_drop]
  have h0 : bs24.take 8 = leBytes64 (word64OfBytesLE bs24 0) := by
    have := AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs24) (off := 0) (by omega)
    simpa using this.symm
  have h1 : (bs24.drop 8).take 8 = leBytes64 (word64OfBytesLE bs24 8) := by
    exact (AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs24) (off := 8) (by omega)).symm
  have h2 : bs24.drop 16 = leBytes64 (word64OfBytesLE bs24 16) := by
    have htake : (bs24.drop 16).take 8 = bs24.drop 16 :=
      List.take_of_length_le (by simp [hlen])
    rw [← htake]
    exact (AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs24) (off := 16) (by omega)).symm
  calc ptsTo sPtr .full bs24
      = ptsTo sPtr .full
          (leBytes64 (word64OfBytesLE bs24 0) ++ leBytes64 (word64OfBytesLE bs24 8) ++
           leBytes64 (word64OfBytesLE bs24 16)) := by rw [← h0, ← h1, ← h2, ← hsp]
    _ = ptsToU64 sPtr .full (word64OfBytesLE bs24 0) ∗
        ptsToU64 (sPtr + 8#64) .full (word64OfBytesLE bs24 8) ∗
        ptsToU64 (sPtr + 16#64) .full (word64OfBytesLE bs24 16) := by
        rw [ptsTo_split3 (by simp)]
        simp only [leBytes64_len]
        rfl

private theorem sso_bytes_join_entails (sPtr : BitVec 64) (bs slack : List (BitVec 8))
    (hlen : bs.length ≤ 22) (hslack : slack.length = 22 - bs.length) :
    (ptsToU8 sPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
     ptsTo (sPtr + 1#64) .full bs ∗
     ptsToU8 (sPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
     ptsTo (sPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack) ⊢
      ptsTo sPtr .full ([BitVec.ofNat 8 (bs.length * 2)] ++ bs ++ [0#8] ++ slack) := by
  rw [ptsTo_append (by simp [hslack]; omega),
      ptsTo_append (by simp; omega),
      ptsTo_append (by simp; omega)]
  simp only [List.length_append, List.length_singleton, ptsToU8]
  have h2 : 1 + bs.length = bs.length + 1 := by omega
  have h3 : bs.length + 1 + 1 = bs.length + 2 := by omega
  rw [h2, h3]
  sep_perm

private theorem sso_bytes_split_entails (sPtr : BitVec 64) (bs slack : List (BitVec 8))
    (hlen : bs.length ≤ 22) (hslack : slack.length = 22 - bs.length) :
    ptsTo sPtr .full ([BitVec.ofNat 8 (bs.length * 2)] ++ bs ++ [0#8] ++ slack) ⊢
      (ptsToU8 sPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
       ptsTo (sPtr + 1#64) .full bs ∗
       ptsToU8 (sPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
       ptsTo (sPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack) := by
  rw [ptsTo_append (by simp [hslack]; omega),
      ptsTo_append (by simp; omega),
      ptsTo_append (by simp; omega)]
  simp only [List.length_append, List.length_singleton, ptsToU8]
  have h2 : 1 + bs.length = bs.length + 1 := by omega
  have h3 : bs.length + 1 + 1 = bs.length + 2 := by omega
  rw [h2, h3]
  sep_perm

private theorem grow_curCap_sso {bs slack : List (BitVec 8)}
    (hlen : bs.length ≤ 22) (hslack : slack.length = 22 - bs.length) :
    (BitVec.zeroExtend 32
      (BitVec.truncate 8 (word64OfBytesLE ([BitVec.ofNat 8 (bs.length * 2)] ++ bs ++ [0#8] ++ slack) 0))
      &&& 1#32 == 0#32) = true := by
  have h8 := (grow_sso_word0_lsb hlen hslack).1
  rw [beq_iff_eq]
  have hz : ∀ x : BitVec 8, BitVec.zeroExtend 32 x &&& 1#32 = BitVec.zeroExtend 32 (x &&& 1#8) := by
    decide
  rw [hz, h8]; decide

private theorem grow_long_hdr_props {oldCapAlloc : Nat}
    (heven : oldCapAlloc % 2 = 0) (hge : 24 ≤ oldCapAlloc) (hlt : oldCapAlloc < 2 ^ 64) :
    let hdr0 := BitVec.ofNat 64 oldCapAlloc ||| 1#64
    (BitVec.zeroExtend 32 (BitVec.truncate 8 hdr0) &&& 1#32 == 0#32) = false ∧
    (hdr0 &&& 18446744073709551614#64) = BitVec.ofNat 64 oldCapAlloc ∧
    (hdr0 &&& 18446744073709551614#64) - 1#64 = BitVec.ofNat 64 (oldCapAlloc - 1) ∧
    (hdr0 &&& 1#64) = 1#64 := by
  intro hdr0
  have hMod : (BitVec.ofNat 64 oldCapAlloc).toNat = oldCapAlloc := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have hBit1_64 : ∀ j : Fin 64, j.val ≠ 0 → Nat.testBit 1 j.val = false := by decide
  have hBitM_64 : ∀ j : Fin 64, j.val ≠ 0 →
      Nat.testBit 18446744073709551614 j.val = true := by decide
  have hBit1_32 : ∀ j : Fin 32, j.val ≠ 0 → Nat.testBit 1 j.val = false := by decide
  have hAndMask : hdr0 &&& 18446744073709551614#64 = BitVec.ofNat 64 oldCapAlloc := by
    dsimp only [hdr0]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_ofNat,
      hi, decide_true, Bool.true_and]
    by_cases h0 : i = 0
    · subst h0
      have h0e : oldCapAlloc.testBit 0 = false := by simp [Nat.testBit_zero, heven]
      rw [h0e]; decide
    · rw [hBit1_64 ⟨i, hi⟩ h0, hBitM_64 ⟨i, hi⟩ h0, Bool.or_false, Bool.and_true]
  have hAnd1 : hdr0 &&& 1#64 = 1#64 := by
    dsimp only [hdr0]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
    cases (1#64 : BitVec 64).getLsbD i <;> simp
  have hSub1 : (hdr0 &&& 18446744073709551614#64) - 1#64 = BitVec.ofNat 64 (oldCapAlloc - 1) := by
    rw [hAndMask]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, hMod, BitVec.toNat_ofNat]
    omega
  have hZext : (BitVec.zeroExtend 32 (BitVec.truncate 8 hdr0) &&& 1#32 == 0#32) = false := by
    rw [beq_eq_false_iff_ne]
    have h1 : BitVec.zeroExtend 32 (BitVec.truncate 8 hdr0) &&& 1#32 = 1#32 := by
      dsimp only [hdr0]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth,
        BitVec.getLsbD_or, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
      by_cases h0 : i = 0
      · subst h0; simp [Nat.testBit_zero]
      · simp [hBit1_32 ⟨i, hi⟩ h0]
    rw [h1]; decide
  exact ⟨hZext, hAndMask, hSub1, hAnd1⟩

private theorem grow_newCap_eq {curCap req : Nat} {curCapBv reqBv : BitVec 64}
    (hCurGe : 22 ≤ curCap) (hNewCapLt63 : growByAndReplaceCap curCap req < 2 ^ 63)
    (hCurToNat : curCapBv.toNat = curCap) (hReqBv : reqBv.toNat = req) :
    (9223372036854775795#64).ult curCapBv = false ∧
    (((if (curCapBv <<< 1).ult reqBv = true then reqBv
       else curCapBv <<< 1) &&& 18446744073709551608#64) + 8#64) =
      BitVec.ofNat 64 (growByAndReplaceCap curCap req) ∧
    (BitVec.ofNat 64 (growByAndReplaceCap curCap req) == 24#64) = false := by
  have hCapEq := growByAndReplaceCap_eq (reqCap := req) hCurGe
  have hmLt : max req (2 * curCap) < 2 ^ 63 := by omega
  have hShlToNat : (curCapBv <<< 1).toNat = 2 * curCap := by
    rw [BitVec.toNat_shiftLeft, hCurToNat]
    have hpow : curCap * 2 ^ 1 = 2 * curCap := by omega
    rw [Nat.shiftLeft_eq, hpow, Nat.mod_eq_of_lt (by omega)]
  have hUltThresh : (9223372036854775795#64).ult curCapBv = false := by
    simp only [BitVec.ult, decide_eq_false_iff_not, hCurToNat]
    have hT : (9223372036854775795#64 : BitVec 64).toNat = 9223372036854775795 := rfl
    omega
  have hMax : (if (curCapBv <<< 1).ult reqBv = true then reqBv
      else curCapBv <<< 1) = BitVec.ofNat 64 (max req (2 * curCap)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp only [BitVec.ult, hShlToNat, hReqBv]
    split <;> rename_i h
    · have : 2 * curCap < req := of_decide_eq_true h
      rw [hReqBv]; omega
    · have : ¬ (2 * curCap < req) := by intro hc; exact h (decide_eq_true hc)
      rw [hShlToNat]; omega
  have hRound : ((BitVec.ofNat 64 (max req (2 * curCap)) &&& 18446744073709551608#64) + 8#64) =
      BitVec.ofNat 64 (growByAndReplaceCap curCap req) := by
    rw [hCapEq]
    let m := max req (2 * curCap)
    have hAnd : (BitVec.ofNat 64 m &&& 18446744073709551608#64) = BitVec.ofNat 64 ((m / 8) * 8) := by
      have hMaskLow : ∀ j : Fin 64, j.val < 3 →
          Nat.testBit 18446744073709551608 j.val = false := by decide
      have hMaskHi : ∀ j : Fin 64, 3 ≤ j.val →
          Nat.testBit 18446744073709551608 j.val = true := by decide
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
      by_cases h3 : i < 3
      · rw [hMaskLow ⟨i, hi⟩ h3, Bool.and_false]
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
        have hLow : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases hLow with rfl | rfl | rfl
        · have h0 : m / 8 * 8 / 2 ^ 0 % 2 = 0 := by
            change m / 8 * 8 / 1 % 2 = 0; omega
          rw [h0]; rfl
        · have h1 : m / 8 * 8 / 2 ^ 1 % 2 = 0 := by
            change m / 8 * 8 / 2 % 2 = 0; omega
          rw [h1]; rfl
        · have h2 : m / 8 * 8 / 2 ^ 2 % 2 = 0 := by
            change m / 8 * 8 / 4 % 2 = 0; omega
          rw [h2]; rfl
      · have hge3 : 3 ≤ (⟨i, hi⟩ : Fin 64).val := Nat.le_of_not_lt h3
        rw [hMaskHi ⟨i, hi⟩ hge3, Bool.and_true]
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hpow : 2 ^ i = 8 * 2 ^ (i - 3) := by
          have hi3 : i = 3 + (i - 3) := by omega
          calc 2 ^ i = 2 ^ (3 + (i - 3)) := by rw [← hi3]
            _ = 2 ^ 3 * 2 ^ (i - 3) := Nat.pow_add 2 3 (i - 3)
            _ = 8 * 2 ^ (i - 3) := rfl
        rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
          Nat.mul_div_cancel _ (by omega)]
    change (BitVec.ofNat 64 m &&& 18446744073709551608#64) + 8#64 = BitVec.ofNat 64 ((m / 8 + 1) * 8)
    rw [hAnd]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have h8mod : 8 % 2 ^ 64 = 8 := by decide
    rw [h8mod, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have hNe24 : (BitVec.ofNat 64 (growByAndReplaceCap curCap req) == 24#64) = false := by
    rw [beq_eq_false_iff_ne]
    intro hEq
    have hGe48 := growByAndReplaceCap_ge_48 (reqCap := req) hCurGe
    have hNat := congrArg BitVec.toNat hEq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hNat
    have h24 : (24#64 : BitVec 64).toNat = 24 := rfl
    omega
  exact ⟨hUltThresh, by rw [hMax, hRound], hNe24⟩

private theorem ptsToUninit_split5 (base : BitVec 64) (a b c total : Nat)
    (hlt : a + b + c < total) (htot : total ≤ 2 ^ 64) :
    ptsToUninit base total ⊢
      (ptsToUninit base a ∗
       ptsToUninit (base + BitVec.ofNat 64 a) b ∗
       ptsToUninit (base + BitVec.ofNat 64 (a + b)) c ∗
       ptsToUninit (base + BitVec.ofNat 64 (a + b + c)) 1 ∗
       ptsToUninit (base + BitVec.ofNat 64 (a + b + c + 1)) (total - (a + b + c + 1))) := by
  have h1 : total = a + (b + (c + (1 + (total - (a + b + c + 1))))) := by omega
  have hEq : ptsToUninit base total =
      (ptsToUninit base a ∗
       ptsToUninit (base + BitVec.ofNat 64 a) b ∗
       ptsToUninit (base + BitVec.ofNat 64 (a + b)) c ∗
       ptsToUninit (base + BitVec.ofNat 64 (a + b + c)) 1 ∗
       ptsToUninit (base + BitVec.ofNat 64 (a + b + c + 1)) (total - (a + b + c + 1))) := by
    calc ptsToUninit base total
        = ptsToUninit base (a + (b + (c + (1 + (total - (a + b + c + 1)))))) := by rw [← h1]
      _ = ptsToUninit base a ∗
          ptsToUninit (base + BitVec.ofNat 64 a) b ∗
          ptsToUninit (base + BitVec.ofNat 64 (a + b)) c ∗
          ptsToUninit (base + BitVec.ofNat 64 (a + b + c)) 1 ∗
          ptsToUninit (base + BitVec.ofNat 64 (a + b + c + 1)) (total - (a + b + c + 1)) := by
          rw [ptsToUninit_add (by omega), ptsToUninit_add (by omega),
              ptsToUninit_add (by omega), ptsToUninit_add (by omega),
              BitVec.add_assoc, ← BitVec.ofNat_add,
              BitVec.add_assoc, ← BitVec.ofNat_add,
              BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [hEq]; exact Entails.refl _

private theorem ptsTo_split_prefix_mid_suffix (base : BitVec 64) (bs : List (BitVec 8))
    (nCopy nDel : Nat) (hcd : nCopy + nDel ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64) :
    ptsTo base .full bs =
      (ptsTo base .full (bs.take nCopy) ∗
       ptsTo (base + BitVec.ofNat 64 nCopy) .full ((bs.drop nCopy).take nDel) ∗
       ptsTo (base + BitVec.ofNat 64 (nCopy + nDel)) .full (bs.drop (nCopy + nDel))) := by
  have hsp : bs = bs.take nCopy ++ (bs.drop nCopy).take nDel ++ bs.drop (nCopy + nDel) := by
    rw [List.append_assoc, show (bs.drop nCopy).take nDel ++ bs.drop (nCopy + nDel) = bs.drop nCopy from by
      rw [show bs.drop (nCopy + nDel) = (bs.drop nCopy).drop nDel by simp [List.drop_drop],
          List.take_append_drop], List.take_append_drop]
  have h1 : (bs.take nCopy).length = nCopy := by simp; omega
  have h2 : ((bs.drop nCopy).take nDel).length = nDel := by simp; omega
  calc ptsTo base .full bs
      = ptsTo base .full (bs.take nCopy ++ (bs.drop nCopy).take nDel ++ bs.drop (nCopy + nDel)) := by
        rw [← hsp]
    _ = ptsTo base .full (bs.take nCopy) ∗
        ptsTo (base + BitVec.ofNat 64 nCopy) .full ((bs.drop nCopy).take nDel) ∗
        ptsTo (base + BitVec.ofNat 64 (nCopy + nDel)) .full (bs.drop (nCopy + nDel)) := by
        rw [ptsTo_split3 (by simp [h1, h2]; omega), h1, h2]

private theorem ptsTo_extract_va {addr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (hne : bs ≠ []) :
    ptsTo addr dq bs ⊢ ⌜addr.toNat + bs.length ≤ USER_VA_LIMIT⌝ ∗ ptsTo addr dq bs := by
  rw [← pers_and_eq_sepConj]
  exact sepAnd_intro (ptsTo_va_bound hne) (Entails.refl _)

private theorem ptsTo_merge_newBs_nul (base : BitVec 64)
    (bsPre srcBs bsSuf : List (BitVec 8))
    (hLen : bsPre.length + srcBs.length + bsSuf.length + 1 ≤ 2 ^ 64) :
    (ptsTo base .full bsPre ∗
     ptsTo (base + BitVec.ofNat 64 bsPre.length) .full srcBs ∗
     ptsTo (base + BitVec.ofNat 64 (bsPre.length + srcBs.length)) .full bsSuf ∗
     ptsTo (base + BitVec.ofNat 64 (bsPre.length + srcBs.length + bsSuf.length)) .full [0#8]) ⊢
      ptsTo base .full ((bsPre ++ srcBs ++ bsSuf) ++ [0#8]) := by
  rw [ptsTo_append (by simp; omega),
      ptsTo_append (by simp; omega),
      ptsTo_append (by simp; omega)]
  simp only [List.length_append]
  sep_perm

private abbrev stringGrowCtx (pl : LinkPlacement) (onExit : ProcessOutcome → Prop)
    (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) (srcBs : List (BitVec 8))
    (isLong : Bool) (oldCap newCap : Nat) (oldDataPtr : BitVec 64)
    (allocPre allocMid allocPost : SepProp) (ab : AllocaId → BitVec 64)
    (post : List Val → SepProp) : MidBlockCtx arm64V4Arch .erased :=
  { prog := stringGrowProg
    ext := stringGrowExt pl block dq srcBs isLong oldCap newCap oldDataPtr
      allocPre allocMid allocPost
    cfg := stringGrowCfg
    onExit := fun o _ => onExit o
    fn := stringGrow_l2
    ab := ab
    post := post }

private theorem stringGrow_block9_wp
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {block : BitVec 64 → Nat → SepProp} {dq : Dfrac} {bs srcBs : List (BitVec 8)}
    {isLong : Bool} {oldCap newCap : Nat} {oldDataPtr : BitVec 64}
    {allocPre allocMid allocPost : SepProp} {ab : AllocaId → BitVec 64}
    {strPtr nCopyArg nDelArg pNew newData w0 w1 w2 spill0 : BitVec 64}
    (hCopyDel : nCopyArg.toNat + nDelArg.toNat ≤ bs.length)
    (hNewCapEven : newCap % 2 = 0)
    (hNewCapGe48 : 48 ≤ newCap)
    (hNewLenLt : bs.length - nDelArg.toNat + srcBs.length < newCap)
    (hNewNe : newData ≠ 0#64)
    (hNewVa : newData.toNat + newCap ≤ USER_VA_LIMIT) :
    let newBs := bs.take nCopyArg.toNat ++ srcBs ++ bs.drop (nCopyArg.toNat + nDelArg.toNat)
    let post : List Val → SepProp := fun rets =>
      |==> (midAllocaRes «IPM».instIpmLogicAtomSep stringGrow_l2.allocas ab ∗
        matchGprList 0 rets fun _ =>
          (∃ₛ newPtr : BitVec 64,
            LibcxxStringLongAt block strPtr newBs newCap newPtr) ∗
          ptsTo pNew dq srcBs ∗
          allocPost)
    (ptsToU64 strPtr .full w0 ∗
     ptsToU64 (strPtr + 8#64) .full w1 ∗
     ptsToU64 (strPtr + 16#64) .full w2 ∗
     ptsTo newData .full (newBs ++ [0#8]) ∗
     ptsToUninit (newData + BitVec.ofNat 64 (newBs.length + 1)) (newCap - (newBs.length + 1)) ∗
     block newData newCap ∗
     ptsTo pNew dq srcBs ∗
     allocPost ∗
     ptsTo (ab 0) .full (leBytes64 spill0) ∗
     ptsTo (ab 0 + 8#64) .full (leBytes64 pNew) ∗
     ⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝) ⊢
      (stringGrowCtx pl onExit block dq srcBs isLong oldCap newCap oldDataPtr
        allocPre allocMid allocPost ab post).wpBlk 9
        [.int .w64 strPtr, .int .w64 (BitVec.ofNat 64 newBs.length),
         .int .w64 (BitVec.ofNat 64 newCap), .int .w64 newData] := by
  intro newBs post
  prog_steps_block
  dsimp only [stringGrowCtx, post]
  prog_reclaim
  dsimp only [matchGprList]
  have hNewBsLen : newBs.length = bs.length - nDelArg.toNat + srcBs.length := by
    simp only [newBs, List.length_append, List.length_take, List.length_drop]; omega
  refine Entails.trans (by sep_perm : _ ⊢
    ((ptsToU64 strPtr .full (BitVec.ofNat 64 newCap ||| 1#64) ∗
      ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 newBs.length) ∗
      ptsToU64 (strPtr + 16#64) .full newData ∗
      ptsTo newData .full (newBs ++ [0#8]) ∗
      ptsToUninit (newData + BitVec.ofNat 64 (newBs.length + 1)) (newCap - (newBs.length + 1)) ∗
      block newData newCap) ∗
     ptsTo pNew dq srcBs ∗ allocPost)) ?_
  refine sepConj_mono_left _ ?_
  refine Entails.trans ?_ (sepExists_intro _ newData)
  unfold LibcxxStringLongAt
  exact pure_sepConj_intro_left
    ⟨hNewCapEven, by omega, by omega, hNewNe, hNewVa⟩ Entails.rfl

private theorem stringGrow_block7_wp
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {block : BitVec 64 → Nat → SepProp} {dq : Dfrac} {bs srcBs : List (BitVec 8)}
    {isLong : Bool} {oldCap newCap : Nat} {oldDataPtr : BitVec 64}
    {allocPre allocMid allocPost : SepProp} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp}
    {strPtr nAddArg nCopyArg nDelArg oldSzArg hdr0 newData oldDataWord : BitVec 64}
    {R : SepProp}
    (hOldSz : oldSzArg.toNat = bs.length)
    (hCopyDel : nCopyArg.toNat + nDelArg.toNat ≤ bs.length)
    (hAddSz : nAddArg.toNat = srcBs.length)
    (hNewLenLt : bs.length - nDelArg.toNat + srcBs.length < newCap)
    (hNewCap64 : newCap < 2 ^ 64)
    (hCont :
      let newBs := bs.take nCopyArg.toNat ++ srcBs ++ bs.drop (nCopyArg.toNat + nDelArg.toNat)
      (ptsTo newData .full (newBs ++ [0#8]) ∗ R) ⊢
        if (hdr0 &&& 1#64 == 0#64) = true then
          (stringGrowCtx pl onExit block dq srcBs isLong oldCap newCap oldDataPtr
            allocPre allocMid allocPost ab post).wpBlk 9
            [.int .w64 strPtr, .int .w64 (BitVec.ofNat 64 newBs.length),
             .int .w64 (BitVec.ofNat 64 newCap), .int .w64 newData]
        else
          (stringGrowCtx pl onExit block dq srcBs isLong oldCap newCap oldDataPtr
            allocPre allocMid allocPost ab post).wpBlk 8
            [.int .w64 strPtr, .int .w64 (BitVec.ofNat 64 newBs.length),
             .int .w64 (BitVec.ofNat 64 newCap), .int .w64 newData, .int .w64 oldDataWord]) :
    (ptsTo newData .full (bs.take nCopyArg.toNat) ∗
     ptsTo (newData + BitVec.ofNat 64 nCopyArg.toNat) .full srcBs ∗
     ptsTo (newData + BitVec.ofNat 64 (nCopyArg.toNat + srcBs.length)) .full
       (bs.drop (nCopyArg.toNat + nDelArg.toNat)) ∗
     ptsToUninit (newData + BitVec.ofNat 64 (bs.length - nDelArg.toNat + srcBs.length)) 1 ∗
     R) ⊢
      (stringGrowCtx pl onExit block dq srcBs isLong oldCap newCap oldDataPtr
        allocPre allocMid allocPost ab post).wpBlk 7
        [.int .w64 strPtr, .int .w64 nAddArg, .int .w64 nCopyArg, .int .w64 hdr0,
         .int .w64 (oldSzArg - (nDelArg + nCopyArg)), .int .w64 (BitVec.ofNat 64 newCap),
         .int .w64 newData, .int .w64 oldDataWord] := by
  let newBs := bs.take nCopyArg.toNat ++ srcBs ++ bs.drop (nCopyArg.toNat + nDelArg.toNat)
  have hNewBsLen : newBs.length = bs.length - nDelArg.toNat + srcBs.length := by
    simp only [newBs, List.length_append, List.length_take, List.length_drop]; omega
  have hOldLt64 : bs.length < 2 ^ 64 := by
    have := oldSzArg.isLt; omega
  have hNewSzEq : nAddArg + nCopyArg + (oldSzArg - (nDelArg + nCopyArg)) =
      BitVec.ofNat 64 (bs.length - nDelArg.toNat + srcBs.length) := by
    apply BitVec.eq_of_toNat_eq
    have hSum : (nDelArg + nCopyArg).toNat = nDelArg.toNat + nCopyArg.toNat := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
    have hSub : (oldSzArg - (nDelArg + nCopyArg)).toNat =
        bs.length - (nDelArg.toNat + nCopyArg.toNat) := by
      rw [BitVec.toNat_sub, hOldSz, hSum]; omega
    have hAC : (nAddArg + nCopyArg).toNat = srcBs.length + nCopyArg.toNat := by
      rw [BitVec.toNat_add, hAddSz, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_add, hAC, hSub, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  prog_steps_block
  rw [hNewSzEq]
  have hPreLen : (bs.take nCopyArg.toNat).length = nCopyArg.toNat := by simp; omega
  have hSufLen : (bs.drop (nCopyArg.toNat + nDelArg.toNat)).length =
      bs.length - (nCopyArg.toNat + nDelArg.toNat) := by simp
  have hMerge : (ptsTo newData .full (bs.take nCopyArg.toNat) ∗
      ptsTo (newData + BitVec.ofNat 64 nCopyArg.toNat) .full srcBs ∗
      ptsTo (newData + BitVec.ofNat 64 (nCopyArg.toNat + srcBs.length)) .full
        (bs.drop (nCopyArg.toNat + nDelArg.toNat)) ∗
      ptsTo (newData + BitVec.ofNat 64 (bs.length - nDelArg.toNat + srcBs.length)) .full
        (Val.encodeLE MemW.w8 (Val.int W.w8 0#8))) ⊢
      ptsTo newData .full (newBs ++ [0#8]) := by
    have hEnc : Val.encodeLE MemW.w8 (Val.int W.w8 0#8) = [0#8] := rfl
    rw [hEnc]
    have hm := ptsTo_merge_newBs_nul newData (bs.take nCopyArg.toNat) srcBs
      (bs.drop (nCopyArg.toNat + nDelArg.toNat)) (by rw [hPreLen, hSufLen]; omega)
    rw [hPreLen, hSufLen,
      show nCopyArg.toNat + srcBs.length + (bs.length - (nCopyArg.toNat + nDelArg.toNat)) =
        bs.length - nDelArg.toNat + srcBs.length by omega] at hm
    exact hm
  refine Entails.trans (by sep_perm : _ ⊢
    ((ptsTo newData .full (bs.take nCopyArg.toNat) ∗
      ptsTo (newData + BitVec.ofNat 64 nCopyArg.toNat) .full srcBs ∗
      ptsTo (newData + BitVec.ofNat 64 (nCopyArg.toNat + srcBs.length)) .full
        (bs.drop (nCopyArg.toNat + nDelArg.toNat)) ∗
      ptsTo (newData + BitVec.ofNat 64 (bs.length - nDelArg.toNat + srcBs.length)) .full
        (Val.encodeLE MemW.w8 (Val.int W.w8 0#8))) ∗ R)) ?_
  refine Entails.trans (sepConj_mono_left _ hMerge) ?_
  rw [← hNewBsLen]
  exact hCont

private theorem stringGrow_block5_wp
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {block : BitVec 64 → Nat → SepProp} {dq : Dfrac} {bs srcBs : List (BitVec 8)}
    {isLong : Bool} {oldCap newCap : Nat} {oldDataPtr : BitVec 64}
    {allocPre allocMid allocPost : SepProp} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp}
    {strPtr nAddArg nCopyArg nDelArg oldSzArg hdr0 srcBase newData oldDataWord : BitVec 64}
    {R : SepProp}
    (hOldSz : oldSzArg.toNat = bs.length)
    (hCopyDel : nCopyArg.toNat + nDelArg.toNat ≤ bs.length)
    (hAddSz : nAddArg.toNat = srcBs.length)
    (hNewLenLt : bs.length - nDelArg.toNat + srcBs.length < newCap)
    (hSrcVa : srcBase.toNat + bs.length ≤ 2 ^ 64)
    (hNewVa : newData.toNat + newCap ≤ 2 ^ 64)
    (hCont :
      (ptsTo srcBase .full bs ∗
       ptsTo (newData + BitVec.ofNat 64 (nCopyArg.toNat + srcBs.length)) .full
         (bs.drop (nCopyArg.toNat + nDelArg.toNat)) ∗ R) ⊢
        (stringGrowCtx pl onExit block dq srcBs isLong oldCap newCap oldDataPtr
          allocPre allocMid allocPost ab post).wpBlk 7
          [.int .w64 strPtr, .int .w64 nAddArg, .int .w64 nCopyArg, .int .w64 hdr0,
           .int .w64 (oldSzArg - (nDelArg + nCopyArg)), .int .w64 (BitVec.ofNat 64 newCap),
           .int .w64 newData, .int .w64 oldDataWord]) :
    (ptsTo srcBase .full bs ∗
     ptsToUninit (newData + BitVec.ofNat 64 (nCopyArg.toNat + srcBs.length))
       (bs.length - (nCopyArg.toNat + nDelArg.toNat)) ∗ R) ⊢
      (stringGrowCtx pl onExit block dq srcBs isLong oldCap newCap oldDataPtr
        allocPre allocMid allocPost ab post).wpBlk 5
        [.int .w64 strPtr, .int .w64 nAddArg, .int .w64 nCopyArg, .int .w64 hdr0,
         .int .w64 nDelArg, .int .w64 oldSzArg, .int .w64 srcBase,
         .int .w64 (BitVec.ofNat 64 newCap), .int .w64 newData, .int .w64 oldDataWord] := by
  have hOldLt64 : bs.length < 2 ^ 64 := by have := oldSzArg.isLt; omega
  have hSumCD : (nDelArg + nCopyArg).toNat = nDelArg.toNat + nCopyArg.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have hTailToNat : (oldSzArg - (nDelArg + nCopyArg)).toNat =
      bs.length - (nCopyArg.toNat + nDelArg.toNat) := by
    rw [BitVec.toNat_sub, hOldSz, hSumCD]; omega
  prog_steps_block
  by_cases hEq : (oldSzArg == nDelArg + nCopyArg) = true
  · simp only [hEq, ↓reduceIte]
    have hSzEq : bs.length = nCopyArg.toNat + nDelArg.toNat := by
      have h1 := congrArg BitVec.toNat (beq_iff_eq.mp hEq)
      rw [hOldSz, hSumCD] at h1; omega
    have hDropNil : bs.drop (nCopyArg.toNat + nDelArg.toNat) = [] :=
      List.drop_eq_nil_of_le (by omega)
    have hZero : bs.length - (nCopyArg.toNat + nDelArg.toNat) = 0 := by omega
    rw [hZero, ptsToUninit_zero]
    refine Entails.trans ?_ hCont
    rw [hDropNil, ptsTo_nil]
    sep_perm
  · simp only [hEq, Bool.false_eq_true, ↓reduceIte]
    have hStrict : nCopyArg.toNat + nDelArg.toNat < bs.length :=
      Nat.lt_of_le_of_ne hCopyDel fun h =>
        hEq (beq_iff_eq.mpr (BitVec.eq_of_toNat_eq (by rw [hOldSz, hSumCD]; omega)))
    prog_steps_block
    have hSplitSrc := ptsTo_split_prefix_mid_suffix srcBase bs nCopyArg.toNat nDelArg.toNat
      hCopyDel (by omega)
    have hExtMm : (stringGrowExt pl block dq srcBs isLong oldCap newCap oldDataPtr
        allocPre allocMid allocPost).calls 1 2
        (stringGrowCopyV4Spec .full (bs.drop (nCopyArg.toNat + nDelArg.toNat))) :=
      Or.inr (Or.inl ⟨rfl, rfl, bs.drop (nCopyArg.toNat + nDelArg.toNat), rfl⟩)
    have hDstEq : newData + nCopyArg + nAddArg =
        newData + BitVec.ofNat 64 (nCopyArg.toNat + srcBs.length) := by
      rw [BitVec.add_assoc, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq,
        ← hAddSz, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have hSrcEq : srcBase + nCopyArg + nDelArg =
        srcBase + BitVec.ofNat 64 (nCopyArg.toNat + nDelArg.toNat) := by
      rw [BitVec.add_assoc, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq,
        BitVec.ofNat_toNat, BitVec.setWidth_eq]
    refine Entails.trans (by rw [hSplitSrc]; sep_perm : _ ⊢
      (ptsTo (srcBase + BitVec.ofNat 64 (nCopyArg.toNat + nDelArg.toNat)) .full
        (bs.drop (nCopyArg.toNat + nDelArg.toNat)) ∗
       ptsToUninit (newData + BitVec.ofNat 64 (nCopyArg.toNat + srcBs.length))
         (bs.length - (nCopyArg.toNat + nDelArg.toNat)) ∗
       ptsTo srcBase .full (bs.take nCopyArg.toNat) ∗
       ptsTo (srcBase + BitVec.ofNat 64 nCopyArg.toNat) .full
         ((bs.drop nCopyArg.toNat).take nDelArg.toNat) ∗ R)) ?_
    rw [← hDstEq, ← hSrcEq, ← hTailToNat]
    prog_ext_call! hExtMm => _r
    · refine ⟨by simp [hTailToNat], ?_, ?_⟩
      · rw [hDstEq, BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), hTailToNat]
        omega
      · rw [hSrcEq, BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), hTailToNat]
        omega
    · refine Entails.trans (by sep_perm : _ ⊢
        (⌜_r = newData + nCopyArg + nAddArg⌝ ∗
         (ptsTo (newData + nCopyArg + nAddArg) .full (bs.drop (nCopyArg.toNat + nDelArg.toNat)) ∗
          ptsTo (srcBase + nCopyArg + nDelArg) .full (bs.drop (nCopyArg.toNat + nDelArg.toNat)) ∗
          ptsTo srcBase .full (bs.take nCopyArg.toNat) ∗
          ptsTo (srcBase + BitVec.ofNat 64 nCopyArg.toNat) .full
            ((bs.drop nCopyArg.toNat).take nDelArg.toNat) ∗ R))) ?_
      refine pure_sepConj_elim_left fun _ => ?_
      prog_steps 2
      refine Entails.trans ?_ hCont
      rw [hDstEq, hSrcEq, hSplitSrc]
      sep_perm

private theorem stringGrow_block3_wp
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {block : BitVec 64 → Nat → SepProp} {dq : Dfrac} {bs srcBs : List (BitVec 8)}
    {isLong : Bool} {oldCap newCap : Nat} {oldDataPtr : BitVec 64}
    {allocPre allocMid allocPost : SepProp} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp}
    {strPtr nAddArg nCopyArg nDelArg oldSzArg hdr0 srcBase newData oldDataWord pNew : BitVec 64}
    {R : SepProp}
    (hCopyDel : nCopyArg.toNat + nDelArg.toNat ≤ bs.length)
    (hAddSz : nAddArg.toNat = srcBs.length)
    (hNewLenLt : bs.length - nDelArg.toNat + srcBs.length < newCap)
    (hNewVa : newData.toNat + newCap ≤ 2 ^ 64)
    (hCont :
      (ptsTo pNew dq srcBs ∗
       ptsTo (ab 0 + 8#64) .full (leBytes64 pNew) ∗
       ptsTo (newData + BitVec.ofNat 64 nCopyArg.toNat) .full srcBs ∗ R) ⊢
        (stringGrowCtx pl onExit block dq srcBs isLong oldCap newCap oldDataPtr
          allocPre allocMid allocPost ab post).wpBlk 5
          [.int .w64 strPtr, .int .w64 nAddArg, .int .w64 nCopyArg, .int .w64 hdr0,
           .int .w64 nDelArg, .int .w64 oldSzArg, .int .w64 srcBase,
           .int .w64 (BitVec.ofNat 64 newCap), .int .w64 newData, .int .w64 oldDataWord]) :
    (ptsTo pNew dq srcBs ∗
     ptsTo (ab 0 + 8#64) .full (leBytes64 pNew) ∗
     ptsToUninit (newData + BitVec.ofNat 64 nCopyArg.toNat) srcBs.length ∗ R) ⊢
      (stringGrowCtx pl onExit block dq srcBs isLong oldCap newCap oldDataPtr
        allocPre allocMid allocPost ab post).wpBlk 3
        [.int .w64 strPtr, .int .w64 nAddArg, .int .w64 nCopyArg, .int .w64 hdr0,
         .int .w64 nDelArg, .int .w64 oldSzArg, .int .w64 srcBase,
         .int .w64 (BitVec.ofNat 64 newCap), .int .w64 newData, .int .w64 oldDataWord] := by
  prog_steps_block
  by_cases hEq : (nAddArg == 0#64) = true
  · simp only [hEq, ↓reduceIte]
    have hAdd0 : srcBs.length = 0 := by
      have h1 := congrArg BitVec.toNat (beq_iff_eq.mp hEq)
      rw [hAddSz] at h1; exact h1
    have hSrcNil : srcBs = [] := List.eq_nil_of_length_eq_zero hAdd0
    rw [hAdd0, ptsToUninit_zero]
    refine Entails.trans ?_ hCont
    simp only [hSrcNil, ptsTo_nil]
    sep_perm
  · simp only [hEq, Bool.false_eq_true, ↓reduceIte]
    have hSrcNe : srcBs ≠ [] := by
      intro hNil
      apply hEq
      rw [beq_iff_eq]
      apply BitVec.eq_of_toNat_eq
      rw [hAddSz, hNil]; rfl
    refine Entails.trans (sepConj_mono_left _ (ptsTo_extract_va hSrcNe)) ?_
    refine Entails.trans (by sep_perm : _ ⊢
      (⌜pNew.toNat + srcBs.length ≤ USER_VA_LIMIT⌝ ∗
       (ptsTo pNew dq srcBs ∗ ptsTo (ab 0 + 8#64) .full (leBytes64 pNew) ∗
        ptsToUninit (newData + BitVec.ofNat 64 nCopyArg.toNat) srcBs.length ∗ R))) ?_
    refine pure_sepConj_elim_left fun hPNewVa => ?_
    prog_steps_block
    have hExtMc : (stringGrowExt pl block dq srcBs isLong oldCap newCap oldDataPtr
        allocPre allocMid allocPost).calls 2 2 (stringGrowCopyV4Spec dq srcBs) :=
      Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
    have hDstEq : newData + nCopyArg = newData + BitVec.ofNat 64 nCopyArg.toNat := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [← hDstEq, ← hAddSz]
    prog_ext_call! hExtMc => _r
    · refine ⟨hAddSz.symm, ?_, ?_⟩
      · rw [hDstEq, BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), hAddSz]
        omega
      · rw [hAddSz]; unfold USER_VA_LIMIT at hPNewVa; omega
    · refine Entails.trans (by sep_perm : _ ⊢
        (⌜_r = newData + nCopyArg⌝ ∗
         (ptsTo (newData + nCopyArg) .full srcBs ∗
          ptsTo pNew dq srcBs ∗
          ptsTo (ab 0 + 8#64) .full (leBytes64 pNew) ∗ R))) ?_
      refine pure_sepConj_elim_left fun _ => ?_
      prog_steps 2
      refine Entails.trans ?_ hCont
      rw [hDstEq]
      sep_perm

private theorem stringGrow_prefix_wp
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {block : BitVec 64 → Nat → SepProp} {dq : Dfrac} {bs srcBs : List (BitVec 8)}
    {isLong : Bool} {oldCap newCap : Nat} {oldDataPtr : BitVec 64}
    {allocPre allocMid allocPost : SepProp} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp}
    {strPtr nAddArg nCopyArg nDelArg oldSzArg hdr0 srcBase newData oldDataWord : BitVec 64}
    {R : SepProp}
    (hCopyDel : nCopyArg.toNat + nDelArg.toNat ≤ bs.length)
    (hNewLenLt : bs.length - nDelArg.toNat + srcBs.length < newCap)
    (hSrcVa : srcBase.toNat + bs.length ≤ 2 ^ 64)
    (hNewVa : newData.toNat + newCap ≤ 2 ^ 64)
    (hCont :
      (ptsTo srcBase .full bs ∗
       ptsTo newData .full (bs.take nCopyArg.toNat) ∗ R) ⊢
        (stringGrowCtx pl onExit block dq srcBs isLong oldCap newCap oldDataPtr
          allocPre allocMid allocPost ab post).wpBlk 3
          [.int .w64 strPtr, .int .w64 nAddArg, .int .w64 nCopyArg, .int .w64 hdr0,
           .int .w64 nDelArg, .int .w64 oldSzArg, .int .w64 srcBase,
           .int .w64 (BitVec.ofNat 64 newCap), .int .w64 newData, .int .w64 oldDataWord]) :
    (ptsTo srcBase .full bs ∗
     ptsToUninit newData nCopyArg.toNat ∗ R) ⊢
      if (nCopyArg == 0#64) = true then
        (stringGrowCtx pl onExit block dq srcBs isLong oldCap newCap oldDataPtr
          allocPre allocMid allocPost ab post).wpBlk 3
          [.int .w64 strPtr, .int .w64 nAddArg, .int .w64 nCopyArg, .int .w64 hdr0,
           .int .w64 nDelArg, .int .w64 oldSzArg, .int .w64 srcBase,
           .int .w64 (BitVec.ofNat 64 newCap), .int .w64 newData, .int .w64 oldDataWord]
      else
        (stringGrowCtx pl onExit block dq srcBs isLong oldCap newCap oldDataPtr
          allocPre allocMid allocPost ab post).wpBlk 2
          [.int .w64 strPtr, .int .w64 nAddArg, .int .w64 nCopyArg, .int .w64 hdr0,
           .int .w64 nDelArg, .int .w64 oldSzArg, .int .w64 srcBase,
           .int .w64 (BitVec.ofNat 64 newCap), .int .w64 newData, .int .w64 oldDataWord] := by
  by_cases hEq : (nCopyArg == 0#64) = true
  · simp only [hEq, ↓reduceIte]
    have hCopy0 : nCopyArg.toNat = 0 := congrArg BitVec.toNat (beq_iff_eq.mp hEq)
    rw [hCopy0, ptsToUninit_zero]
    refine Entails.trans ?_ hCont
    rw [hCopy0, List.take_zero, ptsTo_nil]
    sep_perm
  · simp only [hEq, Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    have hSplitSrc : ptsTo srcBase .full bs =
        (ptsTo srcBase .full (bs.take nCopyArg.toNat) ∗
         ptsTo (srcBase + BitVec.ofNat 64 nCopyArg.toNat) .full (bs.drop nCopyArg.toNat)) := by
      have h := ptsTo_append (addr := srcBase) (dq := .full)
        (bs1 := bs.take nCopyArg.toNat) (bs2 := bs.drop nCopyArg.toNat)
        (by simp; omega)
      rw [List.take_append_drop, show (bs.take nCopyArg.toNat).length = nCopyArg.toNat by simp; omega] at h
      exact h
    have hExtMm : (stringGrowExt pl block dq srcBs isLong oldCap newCap oldDataPtr
        allocPre allocMid allocPost).calls 1 2
        (stringGrowCopyV4Spec .full (bs.take nCopyArg.toNat)) :=
      Or.inr (Or.inl ⟨rfl, rfl, bs.take nCopyArg.toNat, rfl⟩)
    refine Entails.trans (by rw [hSplitSrc]; sep_perm : _ ⊢
      (ptsTo srcBase .full (bs.take nCopyArg.toNat) ∗
       ptsToUninit newData nCopyArg.toNat ∗
       ptsTo (srcBase + BitVec.ofNat 64 nCopyArg.toNat) .full (bs.drop nCopyArg.toNat) ∗ R)) ?_
    prog_ext_call! hExtMm => _r
    · exact ⟨by simp; omega, by omega, by omega⟩
    · refine Entails.trans (by sep_perm : _ ⊢
        (⌜_r = newData⌝ ∗
         (ptsTo newData .full (bs.take nCopyArg.toNat) ∗
          ptsTo srcBase .full (bs.take nCopyArg.toNat) ∗
          ptsTo (srcBase + BitVec.ofNat 64 nCopyArg.toNat) .full (bs.drop nCopyArg.toNat) ∗ R))) ?_
      refine pure_sepConj_elim_left fun _ => ?_
      prog_steps 2
      refine Entails.trans ?_ hCont
      rw [hSplitSrc]
      sep_perm

private theorem stringGrow_copy_all_wp
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {block : BitVec 64 → Nat → SepProp} {dq : Dfrac} {bs srcBs : List (BitVec 8)}
    {isLong : Bool} {oldCap newCap : Nat} {oldDataPtr : BitVec 64}
    {allocPre allocMid allocPost : SepProp} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp}
    {strPtr nAddArg nCopyArg nDelArg oldSzArg hdr0 srcBase newData oldDataWord pNew : BitVec 64}
    {R : SepProp}
    (hOldSz : oldSzArg.toNat = bs.length)
    (hCopyDel : nCopyArg.toNat + nDelArg.toNat ≤ bs.length)
    (hAddSz : nAddArg.toNat = srcBs.length)
    (hNewLenLt : bs.length - nDelArg.toNat + srcBs.length < newCap)
    (hSrcVa : srcBase.toNat + bs.length ≤ 2 ^ 64)
    (hNewVa : newData.toNat + newCap ≤ 2 ^ 64)
    (hNewCap64 : newCap < 2 ^ 64)
    (hCont :
      let newBs := bs.take nCopyArg.toNat ++ srcBs ++ bs.drop (nCopyArg.toNat + nDelArg.toNat)
      (ptsTo srcBase .full bs ∗
       ptsTo pNew dq srcBs ∗
       ptsTo (ab 0 + 8#64) .full (leBytes64 pNew) ∗
       ptsTo newData .full (newBs ++ [0#8]) ∗
       ptsToUninit (newData + BitVec.ofNat 64 (newBs.length + 1)) (newCap - (newBs.length + 1)) ∗
       R) ⊢
        if (hdr0 &&& 1#64 == 0#64) = true then
          (stringGrowCtx pl onExit block dq srcBs isLong oldCap newCap oldDataPtr
            allocPre allocMid allocPost ab post).wpBlk 9
            [.int .w64 strPtr, .int .w64 (BitVec.ofNat 64 newBs.length),
             .int .w64 (BitVec.ofNat 64 newCap), .int .w64 newData]
        else
          (stringGrowCtx pl onExit block dq srcBs isLong oldCap newCap oldDataPtr
            allocPre allocMid allocPost ab post).wpBlk 8
            [.int .w64 strPtr, .int .w64 (BitVec.ofNat 64 newBs.length),
             .int .w64 (BitVec.ofNat 64 newCap), .int .w64 newData, .int .w64 oldDataWord]) :
    (ptsTo srcBase .full bs ∗
     ptsTo pNew dq srcBs ∗
     ptsTo (ab 0 + 8#64) .full (leBytes64 pNew) ∗
     ptsToUninit newData newCap ∗ R) ⊢
      if (nCopyArg == 0#64) = true then
        (stringGrowCtx pl onExit block dq srcBs isLong oldCap newCap oldDataPtr
          allocPre allocMid allocPost ab post).wpBlk 3
          [.int .w64 strPtr, .int .w64 nAddArg, .int .w64 nCopyArg, .int .w64 hdr0,
           .int .w64 nDelArg, .int .w64 oldSzArg, .int .w64 srcBase,
           .int .w64 (BitVec.ofNat 64 newCap), .int .w64 newData, .int .w64 oldDataWord]
      else
        (stringGrowCtx pl onExit block dq srcBs isLong oldCap newCap oldDataPtr
          allocPre allocMid allocPost ab post).wpBlk 2
          [.int .w64 strPtr, .int .w64 nAddArg, .int .w64 nCopyArg, .int .w64 hdr0,
           .int .w64 nDelArg, .int .w64 oldSzArg, .int .w64 srcBase,
           .int .w64 (BitVec.ofNat 64 newCap), .int .w64 newData, .int .w64 oldDataWord] := by
  let newBs := bs.take nCopyArg.toNat ++ srcBs ++ bs.drop (nCopyArg.toNat + nDelArg.toNat)
  have hNewBsLen : newBs.length = bs.length - nDelArg.toNat + srcBs.length := by
    simp only [newBs, List.length_append, List.length_take, List.length_drop]; omega
  have hSplitNew := ptsToUninit_split5 newData nCopyArg.toNat srcBs.length
    (bs.length - (nCopyArg.toNat + nDelArg.toNat)) newCap (by omega) (by omega)
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_left _ hSplitNew)))) ?_
  rw [show nCopyArg.toNat + srcBs.length + (bs.length - (nCopyArg.toNat + nDelArg.toNat)) =
      bs.length - nDelArg.toNat + srcBs.length by omega, ← hNewBsLen]
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsTo srcBase .full bs ∗
     ptsToUninit newData nCopyArg.toNat ∗
     (ptsTo pNew dq srcBs ∗
      ptsTo (ab 0 + 8#64) .full (leBytes64 pNew) ∗
      ptsToUninit (newData + BitVec.ofNat 64 nCopyArg.toNat) srcBs.length ∗
      ptsToUninit (newData + BitVec.ofNat 64 (nCopyArg.toNat + srcBs.length))
        (bs.length - (nCopyArg.toNat + nDelArg.toNat)) ∗
      ptsToUninit (newData + BitVec.ofNat 64 newBs.length) 1 ∗
      ptsToUninit (newData + BitVec.ofNat 64 (newBs.length + 1)) (newCap - (newBs.length + 1)) ∗ R))) ?_
  refine stringGrow_prefix_wp hCopyDel hNewLenLt hSrcVa hNewVa ?_
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsTo pNew dq srcBs ∗
     ptsTo (ab 0 + 8#64) .full (leBytes64 pNew) ∗
     ptsToUninit (newData + BitVec.ofNat 64 nCopyArg.toNat) srcBs.length ∗
     (ptsTo srcBase .full bs ∗
      ptsTo newData .full (bs.take nCopyArg.toNat) ∗
      ptsToUninit (newData + BitVec.ofNat 64 (nCopyArg.toNat + srcBs.length))
        (bs.length - (nCopyArg.toNat + nDelArg.toNat)) ∗
      ptsToUninit (newData + BitVec.ofNat 64 newBs.length) 1 ∗
      ptsToUninit (newData + BitVec.ofNat 64 (newBs.length + 1)) (newCap - (newBs.length + 1)) ∗ R))) ?_
  refine stringGrow_block3_wp hCopyDel hAddSz hNewLenLt hNewVa ?_
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsTo srcBase .full bs ∗
     ptsToUninit (newData + BitVec.ofNat 64 (nCopyArg.toNat + srcBs.length))
       (bs.length - (nCopyArg.toNat + nDelArg.toNat)) ∗
     (ptsTo newData .full (bs.take nCopyArg.toNat) ∗
      ptsTo (newData + BitVec.ofNat 64 nCopyArg.toNat) .full srcBs ∗
      ptsToUninit (newData + BitVec.ofNat 64 newBs.length) 1 ∗
      ptsToUninit (newData + BitVec.ofNat 64 (newBs.length + 1)) (newCap - (newBs.length + 1)) ∗
      ptsTo pNew dq srcBs ∗
      ptsTo (ab 0 + 8#64) .full (leBytes64 pNew) ∗ R))) ?_
  refine stringGrow_block5_wp hOldSz hCopyDel hAddSz hNewLenLt hSrcVa hNewVa ?_
  rw [hNewBsLen]
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsTo newData .full (bs.take nCopyArg.toNat) ∗
     ptsTo (newData + BitVec.ofNat 64 nCopyArg.toNat) .full srcBs ∗
     ptsTo (newData + BitVec.ofNat 64 (nCopyArg.toNat + srcBs.length)) .full
       (bs.drop (nCopyArg.toNat + nDelArg.toNat)) ∗
     ptsToUninit (newData + BitVec.ofNat 64 (bs.length - nDelArg.toNat + srcBs.length)) 1 ∗
     (ptsTo srcBase .full bs ∗
      ptsTo pNew dq srcBs ∗
      ptsTo (ab 0 + 8#64) .full (leBytes64 pNew) ∗
      ptsToUninit (newData + BitVec.ofNat 64 (bs.length - nDelArg.toNat + srcBs.length + 1))
        (newCap - (bs.length - nDelArg.toNat + srcBs.length + 1)) ∗ R))) ?_
  refine stringGrow_block7_wp hOldSz hCopyDel hAddSz hNewLenLt hNewCap64 ?_
  rw [← hNewBsLen]
  refine Entails.trans (by sep_perm) hCont

private theorem string_grow_raw_wp
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (block : BitVec 64 → Nat → SepProp)
    (isLong : Bool) (oldCap : Nat) (oldDataPtr : BitVec 64)
    (reqCap : Nat) (dq : Dfrac) (bs srcBs : List (BitVec 8))
    (allocPre allocMid allocPost : SepProp)
    (strPtr oldCapArg deltaCapArg oldSzArg nCopyArg nDelArg nAddArg pNew : BitVec 64)
    (hReqEq : oldCapArg.toNat + deltaCapArg.toNat = reqCap)
    (hOldSz : oldSzArg.toNat = bs.length)
    (hCopyDel : nCopyArg.toNat + nDelArg.toNat ≤ bs.length)
    (hAddSz : nAddArg.toNat = srcBs.length)
    (hNewLenLt : bs.length - nDelArg.toNat + srcBs.length <
      growByAndReplaceCap (if isLong then oldCap - 1 else 22) reqCap)
    (hNewCapLt63 : growByAndReplaceCap (if isLong then oldCap - 1 else 22) reqCap < 2 ^ 63)
    (hsso : isLong = false → allocMid ⊢ allocPost) :
    let curCap := if isLong then oldCap - 1 else 22
    let newCap := growByAndReplaceCap curCap reqCap
    let newBs := bs.take nCopyArg.toNat ++ srcBs ++ bs.drop (nCopyArg.toNat + nDelArg.toNat)
    let ext := stringGrowExt pl block dq srcBs isLong oldCap newCap oldDataPtr
      allocPre allocMid allocPost
    ((if isLong then LibcxxStringLongAt block strPtr bs oldCap oldDataPtr
      else LibcxxStringSsoAt strPtr bs) ∗
     ptsTo pNew dq srcBs ∗
     allocPre) ⊢
      wpProgCall arm64V4Arch .erased stringGrowProg ext stringGrowCfg (fun o _ => onExit o) 4 0
        [.int .w64 strPtr, .int .w64 oldCapArg, .int .w64 deltaCapArg, .int .w64 oldSzArg,
         .int .w64 nCopyArg, .int .w64 nDelArg, .int .w64 nAddArg, .int .w64 pNew]
        (fun rets => matchGprList 0 rets fun _ =>
          (∃ₛ newPtr : BitVec 64,
            LibcxxStringLongAt block strPtr newBs newCap newPtr) ∗
          ptsTo pNew dq srcBs ∗
          allocPost) := by
  intro curCap newCap newBs ext
  have ⟨hNoOvf, hReqToNat⟩ := grow_no_ovf (curCap := curCap) hReqEq hNewCapLt63
  cases isLong
  · -- Case 1: SSO (`isLong = false`)
    simp only [Bool.false_eq_true, ↓reduceIte] at hNewLenLt hNewCapLt63 ⊢
    unfold LibcxxStringSsoAt
    refine Entails.trans (by sep_perm : _ ⊢
      (⌜bs.length ≤ 22⌝ ∗
       (ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length) ∗
        ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
        ptsTo (strPtr + 1#64) .full bs ∗
        ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
        ptsTo pNew dq srcBs ∗ allocPre))) ?_
    refine pure_sepConj_elim_left fun hSsoLen => ?_
    prog_materialize (strPtr + BitVec.ofNat 64 (bs.length + 2))
    intro slack hslack
    let ssoBytes := [BitVec.ofNat 8 (bs.length * 2)] ++ bs ++ [0#8] ++ slack
    have hSso24 : ssoBytes.length = 24 := by simp [ssoBytes, hslack]; omega
    have hSsoNe : ssoBytes ≠ [] := by intro h; rw [h] at hSso24; simp at hSso24
    have hJoin := sso_bytes_join_entails strPtr bs slack hSsoLen hslack
    refine Entails.trans (by sep_perm : _ ⊢
      ((ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
        ptsTo (strPtr + 1#64) .full bs ∗
        ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
        ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack) ∗
       ptsTo pNew dq srcBs ∗ allocPre)) ?_
    refine Entails.trans (sepConj_mono_left _ (Entails.trans hJoin (ptsTo_extract_va hSsoNe))) ?_
    refine Entails.trans (by sep_perm : _ ⊢
      (⌜strPtr.toNat + ssoBytes.length ≤ USER_VA_LIMIT⌝ ∗
       (ptsTo strPtr .full ssoBytes ∗ ptsTo pNew dq srcBs ∗ allocPre))) ?_
    refine pure_sepConj_elim_left fun hSsoVa => ?_
    rw [hSso24] at hSsoVa
    have hOldSsoVa : (strPtr + 1#64).toNat + bs.length ≤ 2 ^ 64 := by
      unfold USER_VA_LIMIT at hSsoVa
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
      omega
    rw [ptsTo_24_eq_three_u64 strPtr ssoBytes hSso24]
    prog_inline
    intro ab _
    prog_alloca_split (ab 0) into [8, 8]
    prog_steps_block
    simp only [hNoOvf, Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    have hCurSso : (BitVec.zeroExtend 32 (BitVec.truncate 8 (word64OfBytesLE ssoBytes 0)) &&&
        1#32 == 0#32) = true := grow_curCap_sso hSsoLen hslack
    have ⟨hUltT, hRawEq, hNe24⟩ := grow_newCap_eq (curCap := 22) (req := reqCap)
      (curCapBv := 22#64) (reqBv := deltaCapArg + oldCapArg)
      (by omega) hNewCapLt63 rfl hReqToNat
    have hNewCapEq : newCap = growByAndReplaceCap 22 reqCap := rfl
    have hNewCapGe48 : 48 ≤ newCap := by rw [hNewCapEq]; exact growByAndReplaceCap_ge_48 (by omega)
    have hNewCapLt64 : newCap < 2 ^ 64 := by rw [hNewCapEq]; omega
    have hExtNew : ext.calls 0 1 (stringGrowNewV4Spec allocPre allocMid block newCap) :=
      Or.inl ⟨rfl, rfl, rfl⟩
    prog_ext_call! hExtNew => newData
    · simp only [hCurSso, ↓reduceIte, hUltT, Bool.false_eq_true, hRawEq, hNe24, hNewCapEq]
    · prog_steps_block
      simp only [hCurSso, ↓reduceIte, hUltT, Bool.false_eq_true, hRawEq, hNe24]
      have hLsb0 : word64OfBytesLE ssoBytes 0 &&& 1#64 = 0#64 :=
        (grow_sso_word0_lsb hSsoLen hslack).2
      simp only [hLsb0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      refine Entails.trans (by sep_perm : _ ⊢
        (⌜newData ≠ 0#64 ∧ newData.toNat + newCap ≤ USER_VA_LIMIT⌝ ∗
         ((ptsToU64 strPtr .full (word64OfBytesLE ssoBytes 0) ∗
           ptsToU64 (strPtr + 8#64) .full (word64OfBytesLE ssoBytes 8) ∗
           ptsToU64 (strPtr + 16#64) .full (word64OfBytesLE ssoBytes 16)) ∗
          ptsTo pNew dq srcBs ∗
          ptsTo (ab 0 + 8#64) .full (leBytes64 pNew) ∗
          ptsToUninit newData newCap ∗
          block newData newCap ∗ allocMid ∗
          ptsTo (ab 0) .full (leBytes64 (word64OfBytesLE ssoBytes 0 &&& 18446744073709551614#64)) ∗
          ⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝))) ?_
      refine pure_sepConj_elim_left fun ⟨hNewNe, hNewVa⟩ => ?_
      have hNewVa64 : newData.toNat + newCap ≤ 2 ^ 64 := by
        unfold USER_VA_LIMIT at hNewVa; omega
      have hSsoSplit : (ptsToU64 strPtr .full (word64OfBytesLE ssoBytes 0) ∗
          ptsToU64 (strPtr + 8#64) .full (word64OfBytesLE ssoBytes 8) ∗
          ptsToU64 (strPtr + 16#64) .full (word64OfBytesLE ssoBytes 16)) ⊢
          (ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
           ptsTo (strPtr + 1#64) .full bs ∗
           ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
           ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack) := by
        rw [← ptsTo_24_eq_three_u64 strPtr ssoBytes hSso24]
        exact sso_bytes_split_entails strPtr bs slack hSsoLen hslack
      refine Entails.trans (sepConj_mono_left _ hSsoSplit) ?_
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsTo (strPtr + 1#64) .full bs ∗
         ptsTo pNew dq srcBs ∗
         ptsTo (ab 0 + 8#64) .full (leBytes64 pNew) ∗
         ptsToUninit newData newCap ∗
         (ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
          ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
          ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack ∗
          block newData newCap ∗ allocMid ∗
          ptsTo (ab 0) .full (leBytes64 (word64OfBytesLE ssoBytes 0 &&& 18446744073709551614#64)) ∗
          ⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝))) ?_
      refine stringGrow_copy_all_wp hOldSz hCopyDel hAddSz hNewLenLt hOldSsoVa hNewVa64 hNewCapLt64 ?_
      simp only [hLsb0, beq_self_eq_true, ↓reduceIte]
      have hRejoin : (ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
          ptsTo (strPtr + 1#64) .full bs ∗
          ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
          ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack) ⊢
          (ptsToU64 strPtr .full (word64OfBytesLE ssoBytes 0) ∗
           ptsToU64 (strPtr + 8#64) .full (word64OfBytesLE ssoBytes 8) ∗
           ptsToU64 (strPtr + 16#64) .full (word64OfBytesLE ssoBytes 16)) := by
        rw [← ptsTo_24_eq_three_u64 strPtr ssoBytes hSso24]
        exact hJoin
      refine Entails.trans (by dsimp only [newBs]; sep_perm : _ ⊢
        ((ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
          ptsTo (strPtr + 1#64) .full bs ∗
          ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
          ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack) ∗
         allocMid ∗
         (ptsTo newData .full (newBs ++ [0#8]) ∗
          ptsToUninit (newData + BitVec.ofNat 64 (newBs.length + 1)) (newCap - (newBs.length + 1)) ∗
          block newData newCap ∗
          ptsTo pNew dq srcBs ∗
          ptsTo (ab 0) .full (leBytes64 (word64OfBytesLE ssoBytes 0 &&& 18446744073709551614#64)) ∗
          ptsTo (ab 0 + 8#64) .full (leBytes64 pNew) ∗
          ⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝))) ?_
      refine Entails.trans (sepConj_mono hRejoin (sepConj_mono_left _ (hsso rfl))) ?_
      refine Entails.trans (by dsimp only [newBs]; sep_perm)
        (stringGrow_block9_wp
          (w0 := word64OfBytesLE ssoBytes 0)
          (w1 := word64OfBytesLE ssoBytes 8)
          (w2 := word64OfBytesLE ssoBytes 16)
          (spill0 := word64OfBytesLE ssoBytes 0 &&& 18446744073709551614#64)
          hCopyDel (growByAndReplaceCap_even 22 reqCap) hNewCapGe48 hNewLenLt hNewNe hNewVa)
  · -- Case 2: Long (`isLong = true`)
    simp only [↓reduceIte] at hNewLenLt hNewCapLt63 ⊢
    unfold LibcxxStringLongAt
    refine Entails.trans (by sep_perm : _ ⊢
      (⌜oldCap % 2 = 0 ∧ 24 ≤ oldCap ∧ bs.length < oldCap ∧
        oldDataPtr ≠ 0#64 ∧ oldDataPtr.toNat + oldCap ≤ USER_VA_LIMIT⌝ ∗
       (ptsToU64 strPtr .full (BitVec.ofNat 64 oldCap ||| 1#64) ∗
        ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
        ptsToU64 (strPtr + 16#64) .full oldDataPtr ∗
        ptsTo oldDataPtr .full (bs ++ [0#8]) ∗
        ptsToUninit (oldDataPtr + BitVec.ofNat 64 (bs.length + 1)) (oldCap - (bs.length + 1)) ∗
        block oldDataPtr oldCap ∗
        ptsTo pNew dq srcBs ∗ allocPre))) ?_
    refine pure_sepConj_elim_left fun ⟨hOldEven, hOldGe24, hBsLt, hOldNe, hOldVaLim⟩ => ?_
    have hOldCap64 : oldCap < 2 ^ 64 := by unfold USER_VA_LIMIT at hOldVaLim; omega
    have hOldDataVa : oldDataPtr.toNat + bs.length ≤ 2 ^ 64 := by
      unfold USER_VA_LIMIT at hOldVaLim; omega
    have ⟨hZextL, hMaskL, hSub1L, hAnd1L⟩ := grow_long_hdr_props hOldEven hOldGe24 hOldCap64
    have hCurGe22 : 22 ≤ oldCap - 1 := by omega
    have hCurToNat : (BitVec.ofNat 64 (oldCap - 1)).toNat = oldCap - 1 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have ⟨hUltT, hRawEq, hNe24⟩ := grow_newCap_eq (curCap := oldCap - 1) (req := reqCap)
      (curCapBv := BitVec.ofNat 64 (oldCap - 1)) (reqBv := deltaCapArg + oldCapArg)
      hCurGe22 hNewCapLt63 hCurToNat hReqToNat
    have hNewCapEq : newCap = growByAndReplaceCap (oldCap - 1) reqCap := rfl
    have hNewCapGe48 : 48 ≤ newCap := by rw [hNewCapEq]; exact growByAndReplaceCap_ge_48 hCurGe22
    have hNewCapLt64 : newCap < 2 ^ 64 := by rw [hNewCapEq]; omega
    prog_inline
    intro ab _
    prog_alloca_split (ab 0) into [8, 8]
    prog_steps_block
    simp only [hNoOvf, Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    have hExtNew : ext.calls 0 1 (stringGrowNewV4Spec allocPre allocMid block newCap) :=
      Or.inl ⟨rfl, rfl, rfl⟩
    prog_ext_call! hExtNew => newData
    · simp only [hZextL, Bool.false_eq_true, ↓reduceIte, hSub1L, hUltT, hRawEq, hNe24, hNewCapEq]
    · prog_steps_block
      simp only [hZextL, Bool.false_eq_true, ↓reduceIte, hSub1L, hUltT, hRawEq, hNe24]
      simp only [hMaskL, hAnd1L]
      have hOldDataEq : (if (1#64 != (0#64 : BitVec 64)) = true then oldDataPtr else strPtr + 1#64) =
          oldDataPtr := by simp
      rw [hOldDataEq]
      have hOldBufSplit : ptsTo oldDataPtr .full (bs ++ [0#8]) =
          (ptsTo oldDataPtr .full bs ∗
           ptsTo (oldDataPtr + BitVec.ofNat 64 bs.length) .full [0#8]) :=
        ptsTo_append (by simp; omega)
      refine Entails.trans (by rw [hOldBufSplit]; sep_perm : _ ⊢
        (⌜newData ≠ 0#64 ∧ newData.toNat + newCap ≤ USER_VA_LIMIT⌝ ∗
         (ptsTo oldDataPtr .full bs ∗
          ptsTo pNew dq srcBs ∗
          ptsTo (ab 0 + 8#64) .full (leBytes64 pNew) ∗
          ptsToUninit newData newCap ∗
          (ptsTo (oldDataPtr + BitVec.ofNat 64 bs.length) .full [0#8] ∗
           ptsToUninit (oldDataPtr + BitVec.ofNat 64 (bs.length + 1)) (oldCap - (bs.length + 1)) ∗
           block oldDataPtr oldCap ∗
           ptsToU64 strPtr .full (BitVec.ofNat 64 oldCap ||| 1#64) ∗
           ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
           ptsToU64 (strPtr + 16#64) .full oldDataPtr ∗
           block newData newCap ∗ allocMid ∗
           ptsTo (ab 0) .full (leBytes64 (BitVec.ofNat 64 oldCap)) ∗
           ⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝)))) ?_
      refine pure_sepConj_elim_left fun ⟨hNewNe, hNewVa⟩ => ?_
      have hNewVa64 : newData.toNat + newCap ≤ 2 ^ 64 := by
        unfold USER_VA_LIMIT at hNewVa; omega
      refine stringGrow_copy_all_wp hOldSz hCopyDel hAddSz hNewLenLt hOldDataVa hNewVa64 hNewCapLt64 ?_
      have hTbzL : (((BitVec.ofNat 64 oldCap ||| 1#64) &&& 1#64) == 0#64) = false := by
        rw [hAnd1L]; decide
      simp only [hTbzL, Bool.false_eq_true, ↓reduceIte]
      prog_steps_block
      have hOldReclaim :
          (ptsTo oldDataPtr .full bs ∗
           ptsTo (oldDataPtr + BitVec.ofNat 64 bs.length) .full [0#8] ∗
           ptsToUninit (oldDataPtr + BitVec.ofNat 64 (bs.length + 1)) (oldCap - (bs.length + 1))) ⊢
            |==> ptsToUninit oldDataPtr oldCap := by
        rw [← sepConj_assoc, ← hOldBufSplit]
        have h1 : ptsTo oldDataPtr .full (bs ++ [0#8]) ⊢
            |==> ptsToUninit oldDataPtr (bs.length + 1) :=
          stackFrame_ptsTo_to_uninit_len (by simp)
        have h2 : (ptsToUninit oldDataPtr (bs.length + 1) ∗
            ptsToUninit (oldDataPtr + BitVec.ofNat 64 (bs.length + 1)) (oldCap - (bs.length + 1))) ⊢
            ptsToUninit oldDataPtr oldCap := by
          have hsum : bs.length + 1 + (oldCap - (bs.length + 1)) = oldCap := by omega
          have hm := AtomSep.IPM.ptsToUninit_merge (addr := oldDataPtr) (m := bs.length + 1)
            (n := oldCap - (bs.length + 1))
          rw [hsum] at hm
          exact hm
        refine Entails.trans (sepConj_mono_left _ h1) ?_
        exact Entails.trans (bupd_frame_r _ _) (bupd_mono h2)
      refine Entails.trans (by dsimp only [newBs]; sep_perm : _ ⊢
        ((ptsTo oldDataPtr .full bs ∗
          ptsTo (oldDataPtr + BitVec.ofNat 64 bs.length) .full [0#8] ∗
          ptsToUninit (oldDataPtr + BitVec.ofNat 64 (bs.length + 1)) (oldCap - (bs.length + 1))) ∗
         (block oldDataPtr oldCap ∗ allocMid ∗
          ptsTo newData .full (newBs ++ [0#8]) ∗
          ptsToUninit (newData + BitVec.ofNat 64 (newBs.length + 1)) (newCap - (newBs.length + 1)) ∗
          ptsToU64 strPtr .full (BitVec.ofNat 64 oldCap ||| 1#64) ∗
          ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
          ptsToU64 (strPtr + 16#64) .full oldDataPtr ∗
          block newData newCap ∗ ptsTo pNew dq srcBs ∗
          ptsTo (ab 0) .full (leBytes64 (BitVec.ofNat 64 oldCap)) ∗
          ptsTo (ab 0 + 8#64) .full (leBytes64 pNew) ∗
          ⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝))) ?_
      refine Entails.trans (sepConj_mono_left _ hOldReclaim) ?_
      refine Entails.trans (bupd_frame_r _ _) ?_
      refine Entails.trans (bupd_mono ?_)
        (instElimBupdWpOpsProgCall arm64V4Arch stringGrowProg ext stringGrowCfg ab
          (fun o _ => onExit o) 3 3 [0, 2] [] _ _).elim_bupd
      have hExtDel : ext.calls 3 3
          (stringGrowDeleteV4Spec allocMid allocPost block oldDataPtr oldCap) :=
        Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩))
      prog_ext_call! hExtDel => _
      prog_steps 2
      refine Entails.trans (by dsimp only [newBs]; sep_perm)
        (stringGrow_block9_wp
            (w0 := BitVec.ofNat 64 oldCap ||| 1#64)
            (w1 := BitVec.ofNat 64 bs.length)
            (w2 := oldDataPtr)
            (spill0 := BitVec.ofNat 64 oldCap)
            hCopyDel (growByAndReplaceCap_even (oldCap - 1) reqCap) hNewCapGe48 hNewLenLt
            hNewNe hNewVa)

public section

/-! ## 5. Public Raw V5 Tier-0 Theorems (`FnSpecAt` & `AbiCallOk`) -/

/-- Placement-generic ProofLib V5 Tier 0 (`MidProg`) `FnSpecAt` theorem for
    `std::__1::basic_string<char>::__grow_by_and_replace`
    (`std_1_basic_string_grow_by_and_replaceAtom`, 83 insns), parameterized over arbitrary
    allocator states `(allocPre, allocMid, allocPost)` and requiring only live-site veneers
    (`0xa0`, `0xc4`, `0xd8`, `0xfc`, `0x118`; dead throw site `0x148` unconstrained). -/
theorem libcxx_string_grow_by_and_replace_raw_liveVeneers_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (isLong : Bool) (oldCap : Nat) (oldDataPtr : BitVec 64)
    (reqCap : Nat) (dq : Dfrac) (bs srcBs : List (BitVec 8))
    (allocPre allocMid allocPost : SepProp) (newStack deleteStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_grow_by_and_replaceAtom pl)
    (hven : ctx ⊢ StringGrowLiveVeneersLoaded pl)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (stringGrowNewSpec allocPre allocMid block
        (growByAndReplaceCap (if isLong then oldCap - 1 else 22) reqCap) newStack))
    (hmemmove : ∀ slice : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveUninitSpec .full slice))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hdel : isLong = true →
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (stringGrowDeleteSpec allocMid allocPost block oldDataPtr oldCap deleteStack))
    (hsso : isLong = false → allocMid ⊢ allocPost) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr std_1_basic_string_grow_by_and_replaceAtom.id)
      (libcxxStringGrowByAndReplaceRawCallSpec block isLong oldCap oldDataPtr reqCap dq
        bs srcBs allocPre allocPost newStack deleteStack) := by
  let curCap := if isLong then oldCap - 1 else 22
  let newCap := growByAndReplaceCap curCap reqCap
  let ext := stringGrowExt pl block dq srcBs isLong oldCap newCap oldDataPtr
    allocPre allocMid allocPost
  let stackOf := stringGrowStackOf newStack deleteStack
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    stringGrowExtSound block dq srcBs isLong oldCap newCap oldDataPtr
      allocPre allocMid allocPost newStack deleteStack hnew hmemmove hmemcpy hdel
  have hAtomVen : ctx ⊢ AtomLiveVeneersLoaded std_1_basic_string_grow_by_and_replaceAtom
      stringGrow_hints pl :=
    Entails.trans hven stringGrow_liveVeneers_to_atomLiveVeneers
  have hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd →
      envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig' : CallSig)
          (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c →
        callConvToCallSig? c (stackOf s) .sysv = some sig' →
        envCtx.calls s cId sp →
        ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig' sp)) →
      Arm64AbiLowerSoundTermNoTpidr onExit (ext.symAddr 4) ctx envCtx
        (aapcs64CallConv 8 0 0 0 false) (stackOf 4) .sysv stringGrow_l2 := by
    intro envCtx _ _ _ hEnvCalls
    let calleeStack : Arm64AtomCalleeDesc → Nat := fun d => stackOf d.sym
    have hStackLe : ∀ d ∈ stringGrow_hints.callees,
        calleeStack d ≤ Nat.max newStack deleteStack := by
      intro d hd
      simp only [stringGrow_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl
      · exact Nat.le_max_left _ _
      · exact Nat.zero_le _
      · exact Nat.zero_le _
      · exact Nat.le_max_right _ _
    have hLo := stringGrow_lowerSoundWith_liveVeneers onExit pl ctx envCtx
      (Nat.max newStack deleteStack) calleeStack hcode hAtomVen hStackLe
      (by
        intro desc calleeCc sig spec hMem hLk hSig hCall
        simp only [stringGrow_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl | rfl | rfl | rfl
        · refine ⟨rfl, ?_⟩
          have hSpec := hEnvCalls 0 1 calleeCc sig spec hLk hSig hCall
          simpa [ext, stringGrowExt, stringGrowSymAddr, LinkPlacement.resolveTarget] using hSpec
        · refine ⟨rfl, ?_⟩
          have hSpec := hEnvCalls 1 2 calleeCc sig spec hLk hSig hCall
          simpa [ext, stringGrowExt, stringGrowSymAddr, LinkPlacement.resolveTarget] using hSpec
        · refine ⟨rfl, ?_⟩
          have hSpec := hEnvCalls 2 2 calleeCc sig spec hLk hSig hCall
          simpa [ext, stringGrowExt, stringGrowSymAddr, LinkPlacement.resolveTarget] using hSpec
        · refine ⟨rfl, ?_⟩
          have hSpec := hEnvCalls 3 3 calleeCc sig spec hLk hSig hCall
          simpa [ext, stringGrowExt, stringGrowSymAddr, LinkPlacement.resolveTarget] using hSpec)
    have hEntryEq : pl.atomAddr std_1_basic_string_grow_by_and_replaceAtom.id = ext.symAddr 4 := rfl
    have hSnEq : stringGrow_hints.frameSize + Nat.max newStack deleteStack = stackOf 4 := by
      rw [stringGrow_frame_eq]
      rfl
    simpa [hEntryEq, stringGrow_cc_eq, hSnEq] using hLo.forget
  refine fnSpecAt_of_callSpec_singleMidFn_noTpidr
    (sym := 4) (ccId := 0) (nArgs := 8) (nRets := 0)
    (sn := 112 + Nat.max newStack deleteStack)
    (fn := stringGrow_l2)
    (spec := libcxxStringGrowByAndReplaceRawCallSpec block isLong oldCap oldDataPtr reqCap dq
      bs srcBs allocPre allocPost newStack deleteStack)
    hExt stringGrow_cc0 rfl (by simp [stackOf, stringGrowStackOf]) hLower ?_
  intro args
  dsimp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, libcxxStringGrowByAndReplaceRawCallSpec,
    CallSpec.ofAbiSpec, libcxxStringGrowByAndReplaceRawSpec]
  refine matchGprList_elim 8 args _
    (fun a => wpProgCall arm64V4Arch .erased stringGrowProg ext stringGrowCfg
      (fun o _ => onExit o) 4 0 a
      (fun rets => matchGprList 8 a fun xs => matchGprList 0 rets fun _ =>
        let rb := CallSig.regsOfVals
          (CallSig.c 8 0 (112 + Nat.max newStack deleteStack) .sysv).argLocs (xs.map AbiVal.gpr)
        let newBs := bs.take rb.x4.toNat ++ srcBs ++ bs.drop (rb.x4.toNat + rb.x5.toNat)
        (∃ₛ newPtr : BitVec 64,
          LibcxxStringLongAt block rb.x0 newBs newCap newPtr) ∗
        ptsTo rb.x7 dq srcBs ∗
        allocPost))
    fun xs hxs => ?_
  rcases xs with _ | ⟨strPtr, _ | ⟨oldCapArg, _ | ⟨deltaCapArg, _ | ⟨oldSzArg,
    _ | ⟨nCopyArg, _ | ⟨nDelArg, _ | ⟨nAddArg, _ | ⟨pNew, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try simp at hxs
  dsimp only [matchGprList, CallSig.c, CallSig.regsOfVals, RegLoc.write, writeGpr8,
    AbiVal.as64, List.map]
  refine pure_sepConj_elim_left fun ⟨hReqEq, hOldSz, hCopyDel, hAddSz, hNewLenLt, hNewCapLt63⟩ => ?_
  exact string_grow_raw_wp block isLong oldCap oldDataPtr reqCap dq bs srcBs
    allocPre allocMid allocPost strPtr oldCapArg deltaCapArg oldSzArg nCopyArg nDelArg nAddArg pNew
    hReqEq hOldSz hCopyDel hAddSz hNewLenLt hNewCapLt63 hsso

/-- Placement-generic ProofLib V5 Tier 0 (`MidProg`) `AbiCallOk` theorem for
    `std::__1::basic_string<char>::__grow_by_and_replace`
    (`std_1_basic_string_grow_by_and_replaceAtom`, 83 insns), derived directly from
    `libcxx_string_grow_by_and_replace_raw_liveVeneers_fnSpecAt`. -/
theorem libcxx_string_grow_by_and_replace_raw_liveVeneers_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (isLong : Bool) (oldCap : Nat) (oldDataPtr : BitVec 64)
    (reqCap : Nat) (dq : Dfrac) (bs srcBs : List (BitVec 8))
    (allocPre allocMid allocPost : SepProp) (newStack deleteStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_grow_by_and_replaceAtom pl)
    (hven : ctx ⊢ StringGrowLiveVeneersLoaded pl)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (stringGrowNewSpec allocPre allocMid block
        (growByAndReplaceCap (if isLong then oldCap - 1 else 22) reqCap) newStack))
    (hmemmove : ∀ slice : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveUninitSpec .full slice))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hdel : isLong = true →
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (stringGrowDeleteSpec allocMid allocPost block oldDataPtr oldCap deleteStack))
    (hsso : isLong = false → allocMid ⊢ allocPost) :
    AbiCallOk onExit (pl.atomAddr std_1_basic_string_grow_by_and_replaceAtom.id) ctx
      (libcxxStringGrowByAndReplaceRawSpec block isLong oldCap oldDataPtr reqCap dq
        bs srcBs allocPre allocPost newStack deleteStack) :=
  abiCallOk_of_fnSpecAt_c (nArgs := 8) (nRets := 0) (sn := 112 + Nat.max newStack deleteStack)
    rfl (Nat.le_refl _)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (libcxx_string_grow_by_and_replace_raw_liveVeneers_fnSpecAt block isLong oldCap oldDataPtr
      reqCap dq bs srcBs allocPre allocMid allocPost newStack deleteStack
      hcode hven hnew hmemmove hmemcpy hdel hsso)

/-! ## 6. Public Budgeted & `@[fn_spec]` Symbol Theorems -/

/-- Budgeted `AbiCallOk` theorem for `std_1_basic_string_grow_by_and_replaceAtom`
    (`basic_string<char>::__grow_by_and_replace`, 83 insns). -/
theorem libcxx_string_grow_by_and_replace_budget_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs srcBs : List (BitVec 8))
    (physAvail slotsAvail newStack deleteStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_grow_by_and_replaceAtom pl)
    (hven_new : pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id 0xa0 = none)
    (hven_memmove1 : pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id 0xc4 = none)
    (hven_memcpy : pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id 0xd8 = none)
    (hven_memmove2 : pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id 0xfc = none)
    (hven_del : pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id 0x118 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemmove : ∀ slice : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveUninitSpec .full slice))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hdel : ∀ (ptr : BitVec 64) (cap physAfter slotsAfter : Nat),
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (freeBlockBudgetSpec heap block ptr cap physAfter slotsAfter deleteStack)) :
    AbiCallOk onExit (pl.atomAddr std_1_basic_string_grow_by_and_replaceAtom.id) ctx
      (libcxxStringGrowByAndReplaceBudgetSpec heap block dq bs srcBs
        physAvail slotsAvail newStack deleteStack) := by
  have hVen : ctx ⊢ StringGrowLiveVeneersLoaded pl :=
    Entails.trans (affine_elim ctx)
      (stringGrowLiveVeneersLoaded_of_none hven_new hven_memmove1 hven_memcpy hven_memmove2 hven_del)
  have hAdaptNew : ∀ {req curCap : Nat},
      curCap ≤ req → 22 < req → growByAndReplaceGuard physAvail slotsAvail req →
      let newCap := growByAndReplaceCap curCap req
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (stringGrowNewSpec
          (heap physAvail slotsAvail)
          (heap (physAvail - Mallocng.Pure.mallocPhysCost newCap)
                (slotsAvail - Mallocng.Pure.mallocSlotsCost newCap))
          block newCap newStack) := by
    intro req curCap hCurLe hReqGt22 hGuard newCap
    have hGtReq : req < newCap := growByAndReplaceCap_gt_req curCap req
    have hLeDbl : newCap ≤ Pure.alignAllocSize (2 * req) := growByAndReplaceCap_le_double hCurLe
    have hMaxReq : newCap ≤ Mallocng.Pure.MAX_MALLOC_REQ := Nat.le_trans hLeDbl hGuard.1
    have hLt64 : newCap < 2 ^ 64 := by
      unfold Mallocng.Pure.MAX_MALLOC_REQ at hMaxReq; omega
    have hPhys : Mallocng.Pure.mallocPhysCost newCap ≤ physAvail :=
      Nat.le_trans (mallocPhysCost_le_growByAndReplaceMaxPhysCost hGtReq hLeDbl) hGuard.2.1
    have hSlots : Mallocng.Pure.mallocSlotsCost newCap ≤ slotsAvail :=
      Nat.le_trans (mallocSlotsCost_le_growByAndReplaceMaxSlotsCost hGtReq) hGuard.2.2
    rw [AbiCallOk.def_iff] at hnew ⊢
    intro rb stk halign hstk
    dsimp only [stringGrowNewSpec]
    refine Reaches.mono_pre (by sep_perm : _ ⊢
      (⌜rb.x0 = BitVec.ofNat 64 newCap⌝ ∗
       (ctx ∗ regsOwn rb ∗ StackBelow rb.sp stk ∗ heap physAvail slotsAvail))) ?_
    refine Reaches.pure_left fun hX0 => ?_
    have hReqEq : max rb.x0.toNat 1 = newCap := by
      rw [hX0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt64]; omega
    refine Reaches.conseq ?_ ?_ (hnew rb stk halign hstk)
    · dsimp only [cxxNewNonOomSpec]
      rw [hReqEq]
      refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
      exact pure_sepConj_intro_left ⟨hMaxReq, hPhys, hSlots⟩ Entails.rfl
    · intro pc'
      refine sepConj_mono_right _ (sepExists_mono fun rb' =>
        sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
      dsimp only [cxxNewNonOomSpec]
      rw [hReqEq]
      refine pure_sepConj_elim_left fun ⟨hNe, _, hVa, _⟩ => ?_
      exact pure_sepConj_intro_left ⟨hNe, hVa⟩ Entails.rfl
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [libcxxStringGrowByAndReplaceBudgetSpec]
  let req := rb0.x1.toNat + rb0.x2.toNat
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    (⌜rb0.x3.toNat = bs.length ∧
      rb0.x4.toNat + rb0.x5.toNat ≤ bs.length ∧
      rb0.x6.toNat = srcBs.length ∧
      bs.length - rb0.x5.toNat + srcBs.length ≤ req ∧
      22 < req ∧
      req < 2 ^ 64 ∧
      growByAndReplaceGuard physAvail slotsAvail req⌝ ∗
     (LibcxxStringCapLeAt block rb0.x0 bs req ∗
      ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (112 + Nat.max newStack deleteStack) ∗
      ptsTo rb0.x7 dq srcBs ∗ heap physAvail slotsAvail))) ?_
  refine Reaches.pure_left fun ⟨hOldSz, hCopyDel, hAddSz, hNewLeReq, hReqGt22, _hReq64, hGuard⟩ => ?_
  unfold LibcxxStringCapLeAt
  rw [sepOr_sepConj_left]
  refine Reaches.or_left ?_ ?_
  · -- SSO case
    let newCap := growByAndReplaceCap 22 req
    have hGtReq : req < newCap := growByAndReplaceCap_gt_req 22 req
    have hLeDbl : newCap ≤ Pure.alignAllocSize (2 * req) :=
      growByAndReplaceCap_le_double (by omega)
    have hNewCapLt63 : newCap < 2 ^ 63 := by
      have := Nat.le_trans hLeDbl hGuard.1
      unfold Mallocng.Pure.MAX_MALLOC_REQ at this; omega
    have hPhysLe := mallocPhysCost_le_growByAndReplaceMaxPhysCost hGtReq hLeDbl
    have hSlotsLe := mallocSlotsCost_le_growByAndReplaceMaxSlotsCost hGtReq
    let allocMid := heap (physAvail - Mallocng.Pure.mallocPhysCost newCap)
      (slotsAvail - Mallocng.Pure.mallocSlotsCost newCap)
    have hRaw := libcxx_string_grow_by_and_replace_raw_liveVeneers_abi_ok
      block false 0 0#64 req dq bs srcBs
      (heap physAvail slotsAvail) allocMid allocMid newStack deleteStack
      hcode hVen (hAdaptNew (by omega) hReqGt22 hGuard) hmemmove hmemcpy
      (fun h => by cases h) (fun _ => Entails.rfl)
    have hRun := hRaw rb0 (112 + Nat.max newStack deleteStack) hsp (Nat.le_refl _)
    refine Reaches.conseq ?_ ?_ hRun
    · dsimp only [libcxxStringGrowByAndReplaceRawSpec]
      refine Entails.trans (by sep_perm : _ ⊢
        (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (112 + Nat.max newStack deleteStack) ∗
         (LibcxxStringSsoAt rb0.x0 bs ∗ ptsTo rb0.x7 dq srcBs ∗ heap physAvail slotsAvail))) ?_
      refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
      exact pure_sepConj_intro_left
        ⟨rfl, hOldSz, hCopyDel, hAddSz, Nat.lt_of_le_of_lt hNewLeReq hGtReq, hNewCapLt63⟩
        Entails.rfl
    · intro pc'
      refine sepConj_mono_right _ (sepExists_mono fun rb' =>
        sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
      dsimp only [libcxxStringGrowByAndReplaceRawSpec]
      refine sepConj_mono ?_ (sepConj_mono Entails.rfl ?_)
      · refine sepExists_elim fun newPtr => ?_
        refine Entails.trans ?_ (sepExists_intro _ newCap)
        refine Entails.trans ?_ (sepExists_intro _ newPtr)
        exact pure_sepConj_intro_left hGtReq Entails.rfl
      · refine Entails.trans ?_
          (sepExists_intro _ (physAvail - Mallocng.Pure.mallocPhysCost newCap))
        refine Entails.trans ?_
          (sepExists_intro _ (slotsAvail - Mallocng.Pure.mallocSlotsCost newCap))
        exact pure_sepConj_intro_left ⟨Nat.sub_le_sub_left hPhysLe _, Nat.sub_le_sub_left hSlotsLe _⟩
          Entails.rfl
  · -- Long case
    rw [sepExists_sepConj_left]
    refine Reaches.exists_left fun oldCap => ?_
    rw [sepExists_sepConj_left]
    refine Reaches.exists_left fun oldDataPtr => ?_
    refine Reaches.mono_pre (by sep_perm : _ ⊢
      (⌜oldCap - 1 ≤ req⌝ ∗
       (LibcxxStringLongAt block rb0.x0 bs oldCap oldDataPtr ∗
        ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (112 + Nat.max newStack deleteStack) ∗
        ptsTo rb0.x7 dq srcBs ∗ heap physAvail slotsAvail))) ?_
    refine Reaches.pure_left fun hCapLe => ?_
    let newCap := growByAndReplaceCap (oldCap - 1) req
    have hGtReq : req < newCap := growByAndReplaceCap_gt_req (oldCap - 1) req
    have hLeDbl : newCap ≤ Pure.alignAllocSize (2 * req) := growByAndReplaceCap_le_double hCapLe
    have hNewCapLt63 : newCap < 2 ^ 63 := by
      have := Nat.le_trans hLeDbl hGuard.1
      unfold Mallocng.Pure.MAX_MALLOC_REQ at this; omega
    have hPhysLe := mallocPhysCost_le_growByAndReplaceMaxPhysCost hGtReq hLeDbl
    have hSlotsLe := mallocSlotsCost_le_growByAndReplaceMaxSlotsCost hGtReq
    let physMid := physAvail - Mallocng.Pure.mallocPhysCost newCap
    let slotsMid := slotsAvail - Mallocng.Pure.mallocSlotsCost newCap
    let allocMid := heap physMid slotsMid
    let allocPost := heap (physMid + Mallocng.Pure.freePhysRefund oldCap) slotsMid
    have hDelRaw : AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (stringGrowDeleteSpec allocMid allocPost block oldDataPtr oldCap deleteStack) := by
      refine AbiCallOk.conseq
        (spec := freeBlockBudgetSpec heap block oldDataPtr oldCap physMid slotsMid deleteStack)
        (Nat.le_refl _) ?_ ?_ (hdel oldDataPtr oldCap physMid slotsMid)
      · intro rb
        dsimp only [stringGrowDeleteSpec, freeBlockBudgetSpec]
        refine pure_sepConj_elim_left fun ⟨hX0, _, hNe⟩ => ?_
        exact pure_sepConj_intro_left ⟨hX0, hNe⟩ Entails.rfl
      · intro _ _
        exact Entails.rfl
    have hRaw := libcxx_string_grow_by_and_replace_raw_liveVeneers_abi_ok
      block true oldCap oldDataPtr req dq bs srcBs
      (heap physAvail slotsAvail) allocMid allocPost newStack deleteStack
      hcode hVen (hAdaptNew hCapLe hReqGt22 hGuard) hmemmove hmemcpy
      (fun _ => hDelRaw) (fun h => by cases h)
    have hRun := hRaw rb0 (112 + Nat.max newStack deleteStack) hsp (Nat.le_refl _)
    refine Reaches.conseq ?_ ?_ hRun
    · dsimp only [libcxxStringGrowByAndReplaceRawSpec]
      refine Entails.trans (by sep_perm : _ ⊢
        (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (112 + Nat.max newStack deleteStack) ∗
         (LibcxxStringLongAt block rb0.x0 bs oldCap oldDataPtr ∗
          ptsTo rb0.x7 dq srcBs ∗ heap physAvail slotsAvail))) ?_
      refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
      exact pure_sepConj_intro_left
        ⟨rfl, hOldSz, hCopyDel, hAddSz, Nat.lt_of_le_of_lt hNewLeReq hGtReq, hNewCapLt63⟩
        Entails.rfl
    · intro pc'
      refine sepConj_mono_right _ (sepExists_mono fun rb' =>
        sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
      dsimp only [libcxxStringGrowByAndReplaceRawSpec]
      refine sepConj_mono ?_ (sepConj_mono Entails.rfl ?_)
      · refine sepExists_elim fun newPtr => ?_
        refine Entails.trans ?_ (sepExists_intro _ newCap)
        refine Entails.trans ?_ (sepExists_intro _ newPtr)
        exact pure_sepConj_intro_left hGtReq Entails.rfl
      · refine Entails.trans ?_ (sepExists_intro _ (physMid + Mallocng.Pure.freePhysRefund oldCap))
        refine Entails.trans ?_ (sepExists_intro _ slotsMid)
        exact pure_sepConj_intro_left
          ⟨Nat.le_trans (Nat.sub_le_sub_left hPhysLe _) (Nat.le_add_right _ _),
           Nat.sub_le_sub_left hSlotsLe _⟩
          Entails.rfl

/-- Budgeted symbol-level `AbiCallOk` theorem for `__grow_by_and_replace`. -/
theorem libcxx_string_grow_by_and_replace_budget_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs srcBs : List (BitVec 8))
    (physAvail slotsAvail newStack deleteStack : Nat)
    (hsym : pl.symAddr
      "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE21__grow_by_and_replaceEmmmmmmPKc" =
      pl.atomAddr std_1_basic_string_grow_by_and_replaceAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_grow_by_and_replaceAtom pl)
    (hven_new : pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id 0xa0 = none)
    (hven_memmove1 : pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id 0xc4 = none)
    (hven_memcpy : pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id 0xd8 = none)
    (hven_memmove2 : pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id 0xfc = none)
    (hven_del : pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id 0x118 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemmove : ∀ slice : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveUninitSpec .full slice))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hdel : ∀ (ptr : BitVec 64) (cap physAfter slotsAfter : Nat),
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (freeBlockBudgetSpec heap block ptr cap physAfter slotsAfter deleteStack)) :
    AbiCallOk onExit
      (pl.symAddr
        "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE21__grow_by_and_replaceEmmmmmmPKc")
      ctx
      (libcxxStringGrowByAndReplaceBudgetSpec heap block dq bs srcBs
        physAvail slotsAvail newStack deleteStack) :=
  hsym ▸ libcxx_string_grow_by_and_replace_budget_atom_ok
    heap block dq bs srcBs physAvail slotsAvail newStack deleteStack
    hcode hven_new hven_memmove1 hven_memcpy hven_memmove2 hven_del
    hnew hmemmove hmemcpy hdel

/-- Adapter from `libcxxStringGrowByAndReplaceBudgetSpec` to the existential-heap
    `libcxxStringGrowByAndReplaceCappedSpec` contract. -/
theorem libcxx_string_grow_by_and_replace_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs srcBs : List (BitVec 8))
    (physAvail slotsAvail newStack deleteStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_grow_by_and_replaceAtom pl)
    (hven_new : pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id 0xa0 = none)
    (hven_memmove1 : pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id 0xc4 = none)
    (hven_memcpy : pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id 0xd8 = none)
    (hven_memmove2 : pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id 0xfc = none)
    (hven_del : pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id 0x118 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemmove : ∀ slice : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveUninitSpec .full slice))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hdel : ∀ (ptr : BitVec 64) (cap physAfter slotsAfter : Nat),
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (freeBlockBudgetSpec heap block ptr cap physAfter slotsAfter deleteStack)) :
    AbiCallOk onExit (pl.atomAddr std_1_basic_string_grow_by_and_replaceAtom.id) ctx
      (libcxxStringGrowByAndReplaceCappedSpec
        (heap physAvail slotsAvail) (∃ₛ phys' slots', heap phys' slots')
        block dq bs srcBs (growByAndReplaceGuard physAvail slotsAvail)
        (112 + Nat.max newStack deleteStack)) := by
  have hbud := libcxx_string_grow_by_and_replace_budget_atom_ok
    heap block dq bs srcBs physAvail slotsAvail newStack deleteStack
    hcode hven_new hven_memmove1 hven_memcpy hven_memmove2 hven_del
    hnew hmemmove hmemcpy hdel
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  have h := hbud rb0 (112 + Nat.max newStack deleteStack) hsp (Nat.le_refl _)
  refine Reaches.conseq Entails.rfl ?_ h
  intro pc'
  refine sepConj_mono_right _ (sepExists_mono fun rb' =>
    sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
  dsimp only [libcxxStringGrowByAndReplaceBudgetSpec, libcxxStringGrowByAndReplaceCappedSpec]
  refine sepConj_mono ?_ (sepConj_mono Entails.rfl ?_)
  · refine sepExists_elim fun cap' => sepExists_elim fun dataPtr' => ?_
    refine pure_sepConj_elim_left fun _ => ?_
    exact libcxxStringAt_of_long block rb0.x0 _ cap' dataPtr'
  · refine sepExists_elim fun phys' => sepExists_elim fun slots' => ?_
    refine pure_sepConj_elim_left fun _ => ?_
    exact Entails.trans (sepExists_intro (heap phys') slots')
      (sepExists_intro (fun p => ∃ₛ s, heap p s) phys')

/-- Registered `@[fn_spec]` contract for
    `std::__1::basic_string<char>::__grow_by_and_replace(size_t, size_t, size_t, size_t, size_t, size_t, const char*)`. -/
@[fn_spec "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE21__grow_by_and_replaceEmmmmmmPKc"]
theorem libcxx_string_grow_by_and_replace_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs srcBs : List (BitVec 8))
    (physAvail slotsAvail newStack deleteStack : Nat)
    (hsym : pl.symAddr
      "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE21__grow_by_and_replaceEmmmmmmPKc" =
      pl.atomAddr std_1_basic_string_grow_by_and_replaceAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_grow_by_and_replaceAtom pl)
    (hven_new : pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id 0xa0 = none)
    (hven_memmove1 : pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id 0xc4 = none)
    (hven_memcpy : pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id 0xd8 = none)
    (hven_memmove2 : pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id 0xfc = none)
    (hven_del : pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id 0x118 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemmove : ∀ slice : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveUninitSpec .full slice))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hdel : ∀ (ptr : BitVec 64) (cap physAfter slotsAfter : Nat),
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (freeBlockBudgetSpec heap block ptr cap physAfter slotsAfter deleteStack)) :
    AbiCallOk onExit
      (pl.symAddr
        "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE21__grow_by_and_replaceEmmmmmmPKc")
      ctx
      (libcxxStringGrowByAndReplaceCappedSpec
        (heap physAvail slotsAvail) (∃ₛ phys' slots', heap phys' slots')
        block dq bs srcBs (growByAndReplaceGuard physAvail slotsAvail)
        (112 + Nat.max newStack deleteStack)) :=
  hsym ▸ libcxx_string_grow_by_and_replace_atom_ok
    heap block dq bs srcBs physAvail slotsAvail newStack deleteStack
    hcode hven_new hven_memmove1 hven_memcpy hven_memmove2 hven_del
    hnew hmemmove hmemcpy hdel

end -- public section

end VerifiedLibraries.Libcxx
