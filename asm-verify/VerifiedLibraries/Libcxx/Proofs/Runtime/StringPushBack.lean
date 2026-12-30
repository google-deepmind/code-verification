/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic
public import ProofLib.Arm64.ABI.V2
public import VerifiedLibraries.Mallocng.Proofs.Iface
public import VerifiedLibraries.CxxAbi.Proofs.NewDelete
public import VerifiedLibraries.Libcxx.Proofs.Containers.StringAt
public import VerifiedLibraries.Libcxx.Generated.LibcxxAtoms
public import VerifiedLibraries.MuslRust.Proofs.Contracts

import ProofLib.Arm64.ABI.DeriveFnSpecs
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Libcxx.Generated.PushBackDecomp

set_option autoImplicit false

/-!
# LLVM `libc++` `std::__1::basic_string<char>::push_back(char)` Proof

Placement-generic ProofLib V5 Tier 0 (`MidProg`) machine-code proofs for
`std_1_basic_string_push_backAtom`
(`_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE9push_backEc`, 76 insns)
covering:

1. **Allocator-parametric, exact-capacity raw contract**
   (`libcxxStringPushBackRawSpec`, `libcxxStringPushBackRawCallSpec`,
   `libcxx_string_push_back_raw_liveVeneers_fnSpecAt`,
   `libcxx_string_push_back_raw_liveVeneers_abi_ok`):
   - In-place (`bs.length < pushBackUsableCap isLong oldCap`): preserves SSO/Long mode,
     exact capacity, buffer pointer, and allocator state `allocPre` with zero external calls.
   - Growth (`bs.length = pushBackUsableCap isLong oldCap`): allocates exact capacity
     `pushBackGrowCap bs.length` (`48` from SSO, `((2 * bs.length) / 8 + 1) * 8` from Long),
     copies `bs` via `memmove`, and frees `oldBuf` (exact size `oldCap`) iff `isLong = true`.
   - Requires only live-site veneers (`0xac`, `0xc4`, `0xd4`), leaving the dead throw site
     (`0x12c`) unconstrained.
2. **In-place fast path** (`libcxx_string_push_back_inplace_{atom,sym}_ok`, `stackNeed := 80`):
   zero external callees and zero heap usage whenever SSO (`bs.length < 22`) or Long
   (`bs.length + 1 < cap`) capacity suffices.
3. **Budgeted existential fast + growth path** (`libcxx_string_push_back_{atom,sym}_ok`,
   `stackNeed := 80 + max newStack deleteStack`): composes directly with `CxxAbi` `_Znwm` /
   `_ZdlPvm` and `MuslRust` `memmove`.
-/

namespace VerifiedLibraries.Libcxx

open AtomSep ObjLink Arm64 Arm64.Process AtomSep.ABI.V2
open VerifiedLibraries.Mallocng
open VerifiedLibraries.CxxAbi
open VerifiedLibraries.MuslRust
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Libcxx.Generated.PushBackDecomp

/-! ## 1. Growth Capacity & Mode Helpers -/

public section

/-- Allocation byte capacity chosen by LLVM `22.1.8` `libc++` `basic_string<char>::push_back`
    when the current buffer is full (SSO `len = 22 → 48`, Long `len = cap - 1 → ((2*len)/8 + 1)*8`). -/
@[expose] def pushBackGrowCap (len : Nat) : Nat :=
  ((2 * len) / 8 + 1) * 8

@[simp] theorem pushBackGrowCap_22 : pushBackGrowCap 22 = 48 := by decide

theorem pushBackGrowCap_mod2 (len : Nat) : pushBackGrowCap len % 2 = 0 := by
  unfold pushBackGrowCap; omega

theorem pushBackGrowCap_ge_48 {len : Nat} (h : 22 ≤ len) :
    48 ≤ pushBackGrowCap len := by
  unfold pushBackGrowCap; omega

theorem pushBackGrowCap_gt_succ {len : Nat} (h : 22 ≤ len) :
    len + 1 < pushBackGrowCap len := by
  unfold pushBackGrowCap; omega

/-- Usable payload byte capacity (excluding the trailing NUL) of a fixed-mode
    `basic_string<char>`: `22` in SSO mode (`isLong = false`), `oldCap - 1` in Long mode
    (`isLong = true`). -/
@[expose] def pushBackUsableCap (isLong : Bool) (oldCap : Nat) : Nat :=
  if isLong then oldCap - 1 else 22

/-! ## 2. Live-Site Veneers & Abstract Allocator Callee Specs -/

/-- Persistent bundle asserting that any linker range-extension veneers at the 3 live call sites
    (`0xac` `_Znwm`, `0xc4` `memmove`, `0xd4` `_ZdlPvm`) of `std_1_basic_string_push_backAtom`
    are 4-byte aligned and loaded in executable memory. The dead `__throw_length_error` site
    (`0x12c`) is unconstrained. -/
@[expose] def StringPushBackLiveVeneersLoaded (pl : LinkPlacement) : SepProp :=
  □ (∀ₛ (r : RelocSite) (v : BitVec 64),
    ⌜r ∈ std_1_basic_string_push_backAtom.relocs ∧ (r.kind = .call26 ∨ r.kind = .jump26) ∧
     (r.offset = 0xac ∨ r.offset = 0xc4 ∨ r.offset = 0xd4) ∧
     pl.veneerAt std_1_basic_string_push_backAtom.id r.offset = some v⌝ -∗
    (⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl.resolveTarget r.target r.addend)))

instance instSepPersistentStringPushBackLiveVeneersLoaded (pl : LinkPlacement) :
    SepPersistent (StringPushBackLiveVeneersLoaded pl) := by
  unfold StringPushBackLiveVeneersLoaded
  infer_instance

/-- Discharge `StringPushBackLiveVeneersLoaded` from `veneerAt = none` at the 3 live sites
    (`0xac`, `0xc4`, `0xd4`), leaving the dead throw site (`0x12c`) unconstrained. -/
theorem stringPushBackLiveVeneersLoaded_of_none {pl : LinkPlacement}
    (hNew : pl.veneerAt std_1_basic_string_push_backAtom.id 0xac = none)
    (hMemmove : pl.veneerAt std_1_basic_string_push_backAtom.id 0xc4 = none)
    (hDel : pl.veneerAt std_1_basic_string_push_backAtom.id 0xd4 = none) :
    emp ⊢ StringPushBackLiveVeneersLoaded pl := by
  unfold StringPushBackLiveVeneersLoaded
  refine Entails.trans (SepPersistent.persistent (P := emp)) (pers_mono ?_)
  refine sepForall_intro fun r => sepForall_intro fun v => sepImp_intro ?_
  refine pure_sepConj_elim_right fun ⟨_, _, hOff, hVen⟩ => ?_
  rcases hOff with h | h | h
  · rw [h, hNew] at hVen; cases hVen
  · rw [h, hMemmove] at hVen; cases hVen
  · rw [h, hDel] at hVen; cases hVen

/-- Weaken full `AtomVeneersLoaded std_1_basic_string_push_backAtom pl` to
    `StringPushBackLiveVeneersLoaded pl`. -/
theorem stringPushBackLiveVeneersLoaded_of_atomVeneersLoaded {pl : LinkPlacement} :
    AtomVeneersLoaded std_1_basic_string_push_backAtom pl ⊢
      StringPushBackLiveVeneersLoaded pl := by
  unfold AtomVeneersLoaded StringPushBackLiveVeneersLoaded
  refine pers_mono (sepForall_intro fun r => sepForall_intro fun v => sepImp_intro ?_)
  refine pure_sepConj_elim_right fun ⟨hMem, hKind, _, hVen⟩ => ?_
  have h1 : (∀ₛ (r0 : RelocSite) (v0 : BitVec 64),
      ⌜r0 ∈ std_1_basic_string_push_backAtom.relocs ∧
       (r0.kind = .call26 ∨ r0.kind = .jump26) ∧
       pl.veneerAt std_1_basic_string_push_backAtom.id r0.offset = some v0⌝ -∗
      (⌜v0.toNat % 4 = 0⌝ ∗ VeneerLoaded v0 (pl.resolveTarget r0.target r0.addend))) ⊢
      (⌜r ∈ std_1_basic_string_push_backAtom.relocs ∧
       (r.kind = .call26 ∨ r.kind = .jump26) ∧
       pl.veneerAt std_1_basic_string_push_backAtom.id r.offset = some v⌝ -∗
      (⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl.resolveTarget r.target r.addend))) :=
    Entails.trans (sepForall_elim _ r) (sepForall_elim _ v)
  exact Entails.trans h1 (Entails.trans (Entails.of_eq (sepConj_emp _).symm)
    (Entails.trans (sepConj_mono_right _ (pure_intro ⟨hMem, hKind, hVen⟩)) (sepImp_mp _ _)))

/-- Abstract allocator `_Znwm(reqBytes)` contract parameterized over arbitrary allocator states
    `(allocPre, allocMid)` and ownership predicate `block`. -/
@[expose] def stringPushBackNewSpec (allocPre allocMid : SepProp)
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

#derive_abi_frames stringPushBackNewSpec

/-- Abstract allocator `_ZdlPvm(oldBuf, oldBytes)` contract parameterized over arbitrary allocator
    states `(allocMid, allocPost)` and ownership predicate `block`. -/
@[expose] def stringPushBackDeleteSpec (allocMid allocPost : SepProp)
    (block : BitVec 64 → Nat → SepProp) (oldBuf : BitVec 64)
    (oldBytes deleteStack : Nat) : AbiSpec where
  stackNeed := deleteStack
  pre := fun rb =>
    ⌜rb.x0 = oldBuf ∧ rb.x1 = BitVec.ofNat 64 oldBytes ∧ oldBuf ≠ 0#64⌝ ∗
    ptsToUninit oldBuf oldBytes ∗
    block oldBuf oldBytes ∗
    allocMid
  post := fun _ _ => allocPost

#derive_abi_frames stringPushBackDeleteSpec

/-! ## 3. Public Specifications -/

/-- Allocator-parametric, exact-capacity AAPCS64 `AbiSpec` for
    `std::__1::basic_string<char>::push_back(char)` (`std_1_basic_string_push_backAtom`, 76 insns,
    `stackNeed := 80 + max newStack deleteStack`):
    - **In-place (`bs.length < pushBackUsableCap isLong oldCap`)**: preserves SSO/Long mode,
      `oldCap`, `oldBuf`, and `allocPre` with zero heap allocation or deallocation.
    - **Growth (`bs.length = pushBackUsableCap isLong oldCap`)**: allocates a Long buffer of
      exact capacity `pushBackGrowCap bs.length` (`48` from SSO, `((2 * bs.length) / 8 + 1) * 8`
      from Long), copies `bs` via `memmove`, and frees `oldBuf` (size `oldCap`) iff `isLong = true`,
      leaving `allocMid` (SSO → Long) or `allocPost` (Long → Long). -/
@[expose] def libcxxStringPushBackRawSpec
    (block : BitVec 64 → Nat → SepProp)
    (allocPre allocMid allocPost : SepProp)
    (bs : List (BitVec 8))
    (isLong : Bool) (oldCap : Nat) (oldBuf : BitVec 64)
    (newStack deleteStack : Nat := 0) : AbiSpec where
  stackNeed := 80 + Nat.max newStack deleteStack
  pre := fun rb =>
    (if isLong then LibcxxStringLongAt block rb.x0 bs oldCap oldBuf
     else LibcxxStringSsoAt rb.x0 bs) ∗
    allocPre
  post := fun rb _ =>
    let bs' := bs ++ [rb.x1.truncate 8]
    if bs.length < pushBackUsableCap isLong oldCap then
      (if isLong then LibcxxStringLongAt block rb.x0 bs' oldCap oldBuf
       else LibcxxStringSsoAt rb.x0 bs') ∗
      allocPre
    else
      (∃ₛ newBuf : BitVec 64,
        LibcxxStringLongAt block rb.x0 bs' (pushBackGrowCap bs.length) newBuf) ∗
      (if isLong then allocPost else allocMid)

#derive_abi_frames libcxxStringPushBackRawSpec

/-- V2 `CallSpec` view of `libcxxStringPushBackRawSpec`. -/
@[expose] def libcxxStringPushBackRawCallSpec
    (block : BitVec 64 → Nat → SepProp)
    (allocPre allocMid allocPost : SepProp)
    (bs : List (BitVec 8))
    (isLong : Bool) (oldCap : Nat) (oldBuf : BitVec 64)
    (newStack deleteStack : Nat := 0) : CallSpec :=
  CallSpec.ofAbiSpec (CallSig.c 2 0 (80 + Nat.max newStack deleteStack) .sysv)
    (libcxxStringPushBackRawSpec block allocPre allocMid allocPost bs isLong oldCap oldBuf
      newStack deleteStack)

/-- Owning `std::string` at `strPtr` that has at least 1 byte of free capacity (so `push_back`
    completes strictly in place without heap allocation or deallocation). -/
@[expose] def LibcxxStringHasRoomAt (block : BitVec 64 → Nat → SepProp)
    (strPtr : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  (⌜bs.length < 22⌝ ∗ LibcxxStringSsoAt strPtr bs) ∨ₛ
  (∃ₛ cap : Nat, ∃ₛ dataPtr : BitVec 64,
    ⌜bs.length + 1 < cap⌝ ∗ LibcxxStringLongAt block strPtr bs cap dataPtr)

/-- Any `LibcxxStringAt` with `bs.length < 22` automatically has room for an in-place `push_back`
    (since SSO holds up to 22 bytes and Long strings always have `cap ≥ 24`). -/
theorem libcxxStringAt_hasRoom_of_lt_22 {block : BitVec 64 → Nat → SepProp}
    {strPtr : BitVec 64} {bs : List (BitVec 8)} (hlt : bs.length < 22) :
    LibcxxStringAt block strPtr bs ⊢ LibcxxStringHasRoomAt block strPtr bs := by
  refine libcxxStringAt_cases ?_ ?_
  · refine Entails.trans ?_ (sepOr_intro_left _ _)
    exact pure_sepConj_intro_left hlt (Entails.refl _)
  · intro cap dataPtr
    refine Entails.trans ?_ (sepOr_intro_right _ _)
    refine Entails.trans ?_ (sepExists_intro _ cap)
    refine Entails.trans ?_ (sepExists_intro _ dataPtr)
    unfold LibcxxStringLongAt
    refine pure_sepConj_elim_left fun h => ?_
    exact pure_sepConj_intro_left (by omega) (pure_sepConj_intro_left h (Entails.refl _))

/-- Zero-callee, zero-heap AAPCS64 contract for `std::__1::basic_string<char>::push_back(char)`
    when existing capacity suffices (`stackNeed := 80`). -/
@[expose] def libcxxStringPushBackInplaceSpec (block : BitVec 64 → Nat → SepProp)
    (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 80
  pre := fun rb => LibcxxStringHasRoomAt block rb.x0 bs
  post := fun rb _ => LibcxxStringAt block rb.x0 (bs ++ [rb.x1.truncate 8])

#derive_abi_frames libcxxStringPushBackInplaceSpec

/-- Unified AAPCS64 contract for `std::__1::basic_string<char>::push_back(char)` covering both
    the in-place fast path and heap-growing slow path (`_Znwm`, `memmove`, `_ZdlPvm`).
    When `bs.length < 22`, the allocation budget preconditions hold vacuously and the heap
    budget is preserved unchanged. -/
@[expose] def libcxxStringPushBackSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat) (stackNeed : Nat := 80) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let newCap := pushBackGrowCap bs.length
    ⌜22 ≤ bs.length →
      newCap ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
      Mallocng.Pure.mallocPhysCost newCap ≤ physAvail ∧
      Mallocng.Pure.mallocSlotsCost newCap ≤ slotsAvail⌝ ∗
    LibcxxStringAt block rb.x0 bs ∗
    heap physAvail slotsAvail
  post := fun rb _ =>
    let newCap := pushBackGrowCap bs.length
    let minPhys := if 22 ≤ bs.length then physAvail - Mallocng.Pure.mallocPhysCost newCap else physAvail
    let minSlots := if 22 ≤ bs.length then slotsAvail - Mallocng.Pure.mallocSlotsCost newCap else slotsAvail
    LibcxxStringAt block rb.x0 (bs ++ [rb.x1.truncate 8]) ∗
    (∃ₛ phys' slots', ⌜minPhys ≤ phys' ∧ minSlots ≤ slots'⌝ ∗ heap phys' slots')

#derive_abi_frames libcxxStringPushBackSpec

end -- public section

/-! ## 4. Private Placement Masking & Live-Veneer Helpers -/

private abbrev pushBackThrowSym : String :=
  "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE20__throw_length_errorB9nqn220108Ev"

private theorem pushBackAtom_relocs_props :
    ∀ r ∈ std_1_basic_string_push_backAtom.relocs,
      r.kind = .call26 ∧
      (r.offset = 0xac → r.target = .sym "_Znwm" false ∧ r.addend = 0) ∧
      (r.offset = 0xc4 → r.target = .sym "memmove" false ∧ r.addend = 0) ∧
      (r.offset = 0xd4 → r.target = .sym "_ZdlPvm" false ∧ r.addend = 0) ∧
      (r.offset = 0x12c → r.target = .sym pushBackThrowSym true ∧ r.addend = 0) ∧
      (r.offset = 0xac ∨ r.offset = 0xc4 ∨ r.offset = 0xd4 ∨ r.offset = 0x12c) := by
  decide

private theorem pushBackAtom_noPair (off : Nat) :
    relaxableAdrpAddAt std_1_basic_string_push_backAtom off = none ∧
    relaxableGotPairAt std_1_basic_string_push_backAtom off = none ∧
    relaxableTlsIePairAt std_1_basic_string_push_backAtom off = none := by
  have hk : ∀ r, relocSiteAt std_1_basic_string_push_backAtom.relocs off = some r →
      r.kind = .call26 := fun r h =>
    (pushBackAtom_relocs_props r (relocSiteAt_some h).1).1
  refine ⟨?_, ?_, ?_⟩
  · unfold relaxableAdrpAddAt
    cases h : relocSiteAt std_1_basic_string_push_backAtom.relocs off with
    | none => rfl
    | some r => dsimp only; rw [hk r h]; rfl
  · unfold relaxableGotPairAt
    cases h : relocSiteAt std_1_basic_string_push_backAtom.relocs off with
    | none => rfl
    | some r => dsimp only; rw [hk r h]; rfl
  · unfold relaxableTlsIePairAt
    cases h : relocSiteAt std_1_basic_string_push_backAtom.relocs off with
    | none => rfl
    | some r => dsimp only; rw [hk r h]; rfl

private def pushBackMaskAllPl (pl : LinkPlacement) : LinkPlacement :=
  { pl with
    veneerAt := fun id off =>
      if id == std_1_basic_string_push_backAtom.id &&
         (off == 0xac || off == 0xc4 || off == 0xd4 || off == 0x12c) then none
      else pl.veneerAt id off
    symAddr := fun s =>
      if s == "_Znwm" then (pl.veneerAt std_1_basic_string_push_backAtom.id 0xac).getD (pl.symAddr s)
      else if s == "memmove" then (pl.veneerAt std_1_basic_string_push_backAtom.id 0xc4).getD (pl.symAddr s)
      else if s == "_ZdlPvm" then (pl.veneerAt std_1_basic_string_push_backAtom.id 0xd4).getD (pl.symAddr s)
      else if s == pushBackThrowSym then (pl.veneerAt std_1_basic_string_push_backAtom.id 0x12c).getD (pl.symAddr s)
      else pl.symAddr s }

private theorem pushBackAtom_singleReloc_maskAll (pl : LinkPlacement) (pc : BitVec 64) (off : Nat)
    (w0 wElf0 : BitVec 32) {r : RelocSite}
    (hr : relocSiteAt std_1_basic_string_push_backAtom.relocs off = some r) :
    singleRelocRealizesWord std_1_basic_string_push_backAtom.id pl pc off w0 wElf0 r =
      singleRelocRealizesWord std_1_basic_string_push_backAtom.id (pushBackMaskAllPl pl) pc off w0 wElf0 r := by
  have ⟨hmem, hoff⟩ := relocSiteAt_some hr
  have ⟨hkind, hac, hc4, hd4, h12c, hoffs⟩ := pushBackAtom_relocs_props r hmem
  subst hoff
  rcases hoffs with h | h | h | h
  · obtain ⟨htgt, hadd⟩ := hac h
    simp [singleRelocRealizesWord, hkind, htgt, hadd, h, pushBackMaskAllPl,
      LinkPlacement.isUndefWeakTarget, LinkPlacement.resolveTarget, LinkPlacement.targetBase]
  · obtain ⟨htgt, hadd⟩ := hc4 h
    simp [singleRelocRealizesWord, hkind, htgt, hadd, h, pushBackMaskAllPl,
      LinkPlacement.isUndefWeakTarget, LinkPlacement.resolveTarget, LinkPlacement.targetBase]
  · obtain ⟨htgt, hadd⟩ := hd4 h
    simp [singleRelocRealizesWord, hkind, htgt, hadd, h, pushBackMaskAllPl,
      LinkPlacement.isUndefWeakTarget, LinkPlacement.resolveTarget, LinkPlacement.targetBase]
  · obtain ⟨htgt, hadd⟩ := h12c h
    simp [singleRelocRealizesWord, hkind, htgt, hadd, h, pushBackMaskAllPl,
      LinkPlacement.isUndefWeakTarget, LinkPlacement.resolveTarget, LinkPlacement.targetBase, pushBackThrowSym]

private theorem pushBackAtom_realizesWords_maskAll (pl : LinkPlacement) (base : BitVec 64) :
    ∀ (n off : Nat) (atomRest sliceRest : List (BitVec 8)),
      codeAtomRealizesWords std_1_basic_string_push_backAtom pl base n off atomRest sliceRest =
        codeAtomRealizesWords std_1_basic_string_push_backAtom (pushBackMaskAllPl pl) base n off atomRest sliceRest
  | 0, _, _, _ => rfl
  | 1, off, atomRest, sliceRest => by
    simp only [codeAtomRealizesWords]
    cases h : relocSiteAt std_1_basic_string_push_backAtom.relocs off with
    | none => rfl
    | some r => exact pushBackAtom_singleReloc_maskAll pl _ off _ _ h
  | k' + 2, off, atomRest, sliceRest => by
    have ⟨h1, h2, h3⟩ := pushBackAtom_noPair off
    simp only [codeAtomRealizesWords, h1, h2, h3]
    congr 1
    · cases h : relocSiteAt std_1_basic_string_push_backAtom.relocs off with
      | none => rfl
      | some r => exact pushBackAtom_singleReloc_maskAll pl _ off _ _ h
    · exact pushBackAtom_realizesWords_maskAll pl base (k' + 1) (off + 4) _ _

private theorem pushBack_codeAtom_maskAll (pl : LinkPlacement) :
    CodeAtomLoaded std_1_basic_string_push_backAtom pl ⊢
      CodeAtomLoaded std_1_basic_string_push_backAtom (pushBackMaskAllPl pl) := by
  unfold CodeAtomLoaded
  refine sepExists_elim fun slice => pure_sepConj_elim_left fun hreal => ?_
  refine Entails.trans ?_ (sepExists_intro _ slice)
  refine pure_sepConj_intro_left ?_ (Entails.refl _)
  unfold codeAtomRealizesSlice at hreal ⊢
  simpa [pushBackMaskAllPl, pushBackAtom_realizesWords_maskAll pl (pl.atomAddr std_1_basic_string_push_backAtom.id)] using hreal

private theorem pushBack_isLive_offset_not_12c :
    ¬ isLiveAtomOffset pushBack_hints 0x12c := by
  intro hlive
  simp only [isLiveAtomOffset, pushBack_hints, List.mem_cons, List.not_mem_nil, or_false] at hlive
  rcases hlive with ⟨b, hb, hnd, hlo, hhi⟩
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (dsimp only at hnd hlo hhi; first | omega | cases hnd)

private theorem stringPushBackLiveVeneersLoaded_to_atomLiveVeneers (pl : LinkPlacement) :
    StringPushBackLiveVeneersLoaded pl ⊢
      AtomLiveVeneersLoaded std_1_basic_string_push_backAtom pushBack_hints pl := by
  unfold StringPushBackLiveVeneersLoaded AtomLiveVeneersLoaded
  refine pers_mono (sepForall_intro fun r => sepForall_intro fun v => sepImp_intro ?_)
  refine pure_sepConj_elim_right fun ⟨hMem, hKind, hLive, hVen⟩ => ?_
  have hOffs := (pushBackAtom_relocs_props r hMem).2.2.2.2.2
  have hLiveOff : r.offset = 0xac ∨ r.offset = 0xc4 ∨ r.offset = 0xd4 := by
    rcases hOffs with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · rw [h] at hLive; exact absurd hLive pushBack_isLive_offset_not_12c
  have h1 : (∀ₛ (r0 : RelocSite) (v0 : BitVec 64),
      ⌜r0 ∈ std_1_basic_string_push_backAtom.relocs ∧ (r0.kind = .call26 ∨ r0.kind = .jump26) ∧
       (r0.offset = 0xac ∨ r0.offset = 0xc4 ∨ r0.offset = 0xd4) ∧
       pl.veneerAt std_1_basic_string_push_backAtom.id r0.offset = some v0⌝ -∗
      (⌜v0.toNat % 4 = 0⌝ ∗ VeneerLoaded v0 (pl.resolveTarget r0.target r0.addend))) ⊢
      (⌜r ∈ std_1_basic_string_push_backAtom.relocs ∧ (r.kind = .call26 ∨ r.kind = .jump26) ∧
       (r.offset = 0xac ∨ r.offset = 0xc4 ∨ r.offset = 0xd4) ∧
       pl.veneerAt std_1_basic_string_push_backAtom.id r.offset = some v⌝ -∗
      (⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl.resolveTarget r.target r.addend))) :=
    Entails.trans (sepForall_elim _ r) (sepForall_elim _ v)
  exact Entails.trans h1 (Entails.trans (Entails.of_eq (sepConj_emp _).symm)
    (Entails.trans (sepConj_mono_right _ (pure_intro ⟨hMem, hKind, hLiveOff, hVen⟩)) (sepImp_mp _ _)))

/-! ## 5. Private ProofLib V5 Tier 0 (`MidProg`) Environment & Pure Helpers -/

private def pushBackProg : MidProg :=
  MidProg.add MidProg.empty 3 { fn := pushBack_l2, cc := 0 }

private def pushBackSymAddr (pl : LinkPlacement) : SymId → BitVec 64 := fun s =>
  if s == 0 then pl.symAddr "_Znwm"
  else if s == 1 then pl.symAddr "memmove"
  else if s == 2 then pl.symAddr "_ZdlPvm"
  else pl.atomAddr std_1_basic_string_push_backAtom.id

private def pushBackStackOf (newStack deleteStack : Nat) : SymId → Nat := fun s =>
  if s == 0 then newStack
  else if s == 1 then 0
  else if s == 2 then deleteStack
  else 80 + Nat.max newStack deleteStack

private def pushBackNewV4Spec (allocPre allocMid : SepProp)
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

private def pushBackMemmoveV4Spec (bs : List (BitVec 8)) : V4CallSpec SepProp :=
  mkV4GprSpec 2 3 1
    (fun
      | [dst, src, len] =>
        ⌜bs.length = len.toNat ∧
          dst.toNat + len.toNat ≤ 2 ^ 64 ∧
          src.toNat + len.toNat ≤ 2 ^ 64⌝ ∗
        ptsToUninit dst len.toNat ∗
        ptsTo src .full bs
      | _ => ⌜False⌝)
    (fun args rets =>
      match args, rets with
      | [dst, src, _], [ret] =>
        ptsTo dst .full bs ∗
        ptsTo src .full bs ∗
        ⌜ret = dst⌝
      | _, _ => ⌜False⌝)

private def pushBackDeleteV4Spec (allocMid allocPost : SepProp)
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

private def pushBackExt (pl : LinkPlacement)
    (block : BitVec 64 → Nat → SepProp)
    (allocPre allocMid allocPost : SepProp)
    (bs : List (BitVec 8))
    (isLong : Bool) (oldCap : Nat) (oldBuf : BitVec 64) : arm64V4Arch.EnvCtx :=
  { symAddr := pushBackSymAddr pl
    calls := fun sym ccId spec =>
      (sym = 0 ∧ ccId = 1 ∧ bs.length = pushBackUsableCap isLong oldCap ∧
        spec = pushBackNewV4Spec allocPre allocMid block (pushBackGrowCap bs.length)) ∨
      (sym = 1 ∧ ccId = 2 ∧ bs.length = pushBackUsableCap isLong oldCap ∧
        spec = pushBackMemmoveV4Spec bs) ∨
      (sym = 2 ∧ ccId = 3 ∧ isLong = true ∧ bs.length = pushBackUsableCap isLong oldCap ∧
        spec = pushBackDeleteV4Spec allocMid allocPost block oldBuf oldCap)
    callsInd := fun _ _ _ => False
    callConvs := pushBack_ccTable }

private theorem pushBack_cc0 :
    pushBack_ccTable.lookup 0 = some (aapcs64CallConv 2 0 0 0 false) := by decide
private theorem pushBack_cc1 :
    pushBack_ccTable.lookup 1 = some (aapcs64CallConv 1 1 0 0 false) := by decide
private theorem pushBack_cc2 :
    pushBack_ccTable.lookup 2 = some (aapcs64CallConv 3 1 0 0 false) := by decide
private theorem pushBack_cc3 :
    pushBack_ccTable.lookup 3 = some (aapcs64CallConv 2 0 0 0 false) := by decide

private theorem pushBackExtSound
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (allocPre allocMid allocPost : SepProp)
    (bs : List (BitVec 8))
    (isLong : Bool) (oldCap : Nat) (oldBuf : BitVec 64)
    (newStack deleteStack : Nat)
    (hnew : bs.length = pushBackUsableCap isLong oldCap →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (stringPushBackNewSpec allocPre allocMid block (pushBackGrowCap bs.length) newStack))
    (hmemmove : bs.length = pushBackUsableCap isLong oldCap →
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveUninitSpec .full bs))
    (hdel : isLong = true → bs.length = pushBackUsableCap isLong oldCap →
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (stringPushBackDeleteSpec allocMid allocPost block oldBuf oldCap deleteStack)) :
    Arm64ExtSound onExit ctx
      (pushBackExt pl block allocPre allocMid allocPost bs isLong oldCap oldBuf)
      (pushBackStackOf newStack deleteStack) .sysv := by
  intro sym ccId cc sig spec hCall hLk hSig
  rcases hCall with ⟨rfl, rfl, hEq, rfl⟩ | ⟨rfl, rfl, hEq, rfl⟩ | ⟨rfl, rfl, hLong, hEq, rfl⟩
  · have hcc : cc = aapcs64CallConv 1 1 0 0 false :=
      Option.some.inj (hLk.symm.trans pushBack_cc1)
    subst hcc
    have hSigEq : sig = CallSig.c 1 1 newStack .sysv := by
      have h1 : callConvToCallSig? (aapcs64CallConv 1 1 0 0 false)
          (pushBackStackOf newStack deleteStack 0) .sysv = some (CallSig.c 1 1 newStack .sysv) := by
        simp [pushBackStackOf, callConvToCallSig?_aapcs64C]
      exact Option.some.inj (hSig.symm.trans h1)
    subst hSigEq
    exact fnSpecAt_of_abiCallOk_gpr (nArgs := 1) (nRets := 1) (stackNeed := newStack)
      (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) (hnew hEq)
  · have hcc : cc = aapcs64CallConv 3 1 0 0 false :=
      Option.some.inj (hLk.symm.trans pushBack_cc2)
    subst hcc
    have hSigEq : sig = CallSig.c 3 1 0 .sysv := by
      have h1 : callConvToCallSig? (aapcs64CallConv 3 1 0 0 false)
          (pushBackStackOf newStack deleteStack 1) .sysv = some (CallSig.c 3 1 0 .sysv) := by
        simp [pushBackStackOf, callConvToCallSig?_aapcs64C]
      exact Option.some.inj (hSig.symm.trans h1)
    subst hSigEq
    exact fnSpecAt_of_abiCallOk_gpr (nArgs := 3) (nRets := 1) (stackNeed := 0)
      (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) (hmemmove hEq)
  · have hcc : cc = aapcs64CallConv 2 0 0 0 false :=
      Option.some.inj (hLk.symm.trans pushBack_cc3)
    subst hcc
    have hSigEq : sig = CallSig.c 2 0 deleteStack .sysv := by
      have h1 : callConvToCallSig? (aapcs64CallConv 2 0 0 0 false)
          (pushBackStackOf newStack deleteStack 2) .sysv = some (CallSig.c 2 0 deleteStack .sysv) := by
        simp [pushBackStackOf, callConvToCallSig?_aapcs64C]
      exact Option.some.inj (hSig.symm.trans h1)
    subst hSigEq
    exact fnSpecAt_of_abiCallOk_gpr (nArgs := 2) (nRets := 0) (stackNeed := deleteStack)
      (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) (hdel hLong hEq)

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
  have h1 : (bs24.drop 8).take 8 = leBytes64 (word64OfBytesLE bs24 8) :=
    (AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs24) (off := 8) (by omega)).symm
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

private theorem word64OfBytesLE_zero_truncate8 (b0 : BitVec 8) (rest : List (BitVec 8))
    (hlen : 7 ≤ rest.length) :
    (word64OfBytesLE (b0 :: rest) 0).truncate 8 = b0 := by
  have hleb := AtomSep.Pure.leBytes64_word64OfBytesLE (xs := b0 :: rest) (off := 0)
    (by simp; omega)
  have hhead : (leBytes64 (word64OfBytesLE (b0 :: rest) 0)).head? =
      ((b0 :: rest).drop 0 |>.take 8).head? := by rw [hleb]
  simp only [leBytes64, List.head?_cons, List.drop_zero, List.take_succ_cons] at hhead
  exact Option.some.inj hhead

private theorem sso22_word0_props {bs : List (BitVec 8)} (h22 : bs.length = 22) :
    let w0 := word64OfBytesLE ([44#8] ++ bs ++ [0#8]) 0
    w0.truncate 8 = 44#8 ∧
    (w0 &&& 1#64) = 0#64 ∧
    (BitVec.truncate 32 w0 &&& 1#32) = 0#32 := by
  intro w0
  have ht8 : w0.truncate 8 = 44#8 := by
    have hcons : [44#8] ++ bs ++ [0#8] = 44#8 :: (bs ++ [0#8]) := rfl
    dsimp only [w0]; rw [hcons]
    exact word64OfBytesLE_zero_truncate8 44#8 (bs ++ [0#8]) (by simp [h22])
  have hmod2 : w0.toNat % 2 = 0 := by
    have h8 : w0.toNat % 256 = 44 := by
      have := congrArg BitVec.toNat ht8
      simpa [BitVec.truncate, BitVec.toNat_setWidth] using this
    omega
  refine ⟨ht8, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
    rw [show (1 : Nat) % 2 ^ 64 = 1 by decide, Nat.and_one_is_mod]
    omega
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [show (1 : Nat) % 2 ^ 32 = 1 by decide, Nat.and_one_is_mod]
    omega

private theorem long_hdr0_props {cap : Nat} (heven : cap % 2 = 0) (h24 : 24 ≤ cap)
    (hlt : cap < 2 ^ 64) :
    let hdr0 := BitVec.ofNat 64 cap ||| 1#64
    (hdr0.truncate 8 &&& 1#8) = 1#8 ∧
    (BitVec.zeroExtend 64 (hdr0.truncate 8) &&& 1#64) = 1#64 ∧
    (hdr0 &&& 1#64) = 1#64 ∧
    (hdr0.truncate 32 &&& 1#32) = 1#32 ∧
    (hdr0 &&& 18446744073709551614#64) = BitVec.ofNat 64 cap ∧
    (hdr0 &&& 18446744073709551614#64) - 1#64 = BitVec.ofNat 64 (cap - 1) := by
  intro hdr0
  have hHdrToNat : hdr0.toNat = cap + 1 := by
    dsimp only [hdr0]
    have hMod : (BitVec.ofNat 64 cap).toNat = cap := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    have hOr : cap ||| 1 = cap + 1 := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_or]
      cases i with
      | zero =>
          simp only [Nat.testBit_zero]
          have h0 : cap % 2 = 0 := heven
          have h1 : (cap + 1) % 2 = 1 := by omega
          simp [h0, h1]
      | succ k =>
          simp only [Nat.testBit_succ]
          have hdiv : (cap + 1) / 2 = cap / 2 := by omega
          rw [hdiv]
          have h1z : (1 : Nat) / 2 = 0 := rfl
          simp [h1z]
    rw [BitVec.toNat_or, hMod, show (1#64 : BitVec 64).toNat = 1 by decide, hOr]
  have hAndMask : hdr0 &&& 18446744073709551614#64 = BitVec.ofNat 64 cap := by
    dsimp only [hdr0]
    have hBit1 : ∀ j : Fin 64, j.val ≠ 0 → (1#64 : BitVec 64).getLsbD j.val = false := by decide
    have hBitM : ∀ j : Fin 64, j.val ≠ 0 →
        (18446744073709551614#64 : BitVec 64).getLsbD j.val = true := by decide
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
    by_cases h0 : i = 0
    · subst h0
      have h0e : (BitVec.ofNat 64 cap).getLsbD 0 = false := by
        rw [BitVec.getLsbD_ofNat]
        simp [Nat.testBit_zero, heven]
      rw [h0e]; decide
    · rw [hBit1 ⟨i, hi⟩ h0, hBitM ⟨i, hi⟩ h0, Bool.or_false, Bool.and_true]
  refine ⟨?_, ?_, ?_, ?_, hAndMask, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [hHdrToNat, show (1 : Nat) % 2 ^ 8 = 1 by decide, Nat.and_one_is_mod]
    omega
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth,
      BitVec.toNat_ofNat]
    rw [hHdrToNat, show (1 : Nat) % 2 ^ 64 = 1 by decide, Nat.and_one_is_mod]
    omega
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
    rw [hHdrToNat, show (1 : Nat) % 2 ^ 64 = 1 by decide, Nat.and_one_is_mod]
    omega
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [hHdrToNat, show (1 : Nat) % 2 ^ 32 = 1 by decide, Nat.and_one_is_mod]
    omega
  · rw [hAndMask]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt hlt, show (1 : Nat) % 2 ^ 64 = 1 by decide,
      Nat.mod_eq_of_lt (by omega : cap - 1 < 2 ^ 64)]
    omega

private theorem pushBackGrowCap_bv_eq {len : Nat} (h22 : 22 ≤ len) (hlt : len < USER_VA_LIMIT) :
    ((BitVec.ofNat 64 len <<< 1#64) &&& 18446744073709551608#64) + 8#64 =
      BitVec.ofNat 64 (pushBackGrowCap len) := by
  have hlim : USER_VA_LIMIT = 2 ^ 48 := rfl
  have h2len : 2 * len < 2 ^ 64 := by omega
  have hShl : BitVec.ofNat 64 len <<< 1#64 = BitVec.ofNat 64 (2 * len) := by
    apply BitVec.eq_of_toNat_eq
    have hEq1 : BitVec.ofNat 64 len <<< (1#64 : BitVec 64) = BitVec.ofNat 64 len <<< (1 : Nat) := rfl
    rw [hEq1, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : len < 2 ^ 64), Nat.shiftLeft_eq, Nat.pow_one,
      Nat.mul_comm, Nat.mod_eq_of_lt h2len]
  rw [hShl]
  have hAnd : (BitVec.ofNat 64 (2 * len) &&& 18446744073709551608#64) =
      BitVec.ofNat 64 ((2 * len) / 8 * 8) := by
    apply BitVec.eq_of_toNat_eq
    have hmask : (18446744073709551608#64 : BitVec 64) = ~~~7#64 := by decide
    rw [hmask]
    have hBits : ∀ j : Fin 64,
        ((BitVec.ofNat 64 (2 * len) &&& ~~~7#64).getLsbD j.val) =
          (BitVec.ofNat 64 ((2 * len) / 8 * 8)).getLsbD j.val := by
      intro ⟨j, hj⟩
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ofNat, hj, decide_true,
        Bool.true_and]
      by_cases hlt3 : j < 3
      · have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
        rcases hj' with rfl | rfl | rfl
        · have h7 : Nat.testBit 7 0 = true := by decide
          have hr : ((2 * len) / 8 * 8).testBit 0 = false := by
            rw [Nat.testBit_zero]; simp [show (2 * len) / 8 * 8 % 2 = 0 by omega]
          simp [h7, hr]
        · have h7 : Nat.testBit 7 1 = true := by decide
          have hr : ((2 * len) / 8 * 8).testBit 1 = false := by
            rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.pow_one]
            have : ((2 * len) / 8 * 8) / 2 % 2 = 0 := by omega
            simp [this]
          simp [h7, hr]
        · have h7 : Nat.testBit 7 2 = true := by decide
          have hr : ((2 * len) / 8 * 8).testBit 2 = false := by
            rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
            have : ((2 * len) / 8 * 8) / 2 ^ 2 % 2 = 0 := by omega
            simp [this]
          simp [h7, hr]
      · have hnot7 : Nat.testBit 7 j = false := by
          have : 7 < 2 ^ j := by
            have : 2 ^ 3 ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
            omega
          exact Nat.testBit_lt_two_pow this
        rw [hnot7, Bool.not_false, Bool.and_true]
        have hmul8 : (2 * len) / 8 * 8 = ((2 * len) >>> 3) <<< 3 := by
          rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
        rw [hmul8, Nat.testBit_shiftLeft]
        have hge3 : 3 ≤ j := by omega
        simp [hge3, Nat.testBit_shiftRight, show 3 + (j - 3) = j by omega]
    exact congrArg BitVec.toNat (BitVec.eq_of_getLsbD_eq fun i hi => hBits ⟨i, hi⟩)
  rw [hAnd]
  apply BitVec.eq_of_toNat_eq
  unfold pushBackGrowCap
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), show (8 : Nat) % 2 ^ 64 = 8 by decide,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem bvInsertBits_char_nul (cVal : BitVec 64) :
    leBytes16
      (bvInsertBits 8 8
        (BitVec.zeroExtend 16 (BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 cVal))))
        0#16) = [cVal.truncate 8, 0#8] := by
  have hT : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 cVal)) = cVal.truncate 8 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth]
    omega
  rw [hT]
  generalize cVal.truncate 8 = c
  decide +revert

private theorem ptsToU8_uninit1_to_uninit2 (p q : BitVec 64) (haddr : p + 1#64 = q) (b : BitVec 8) :
    (ptsToU8 p .full b ∗ ptsToUninit q 1) ⊢ |==> ptsToUninit p 2 := by
  subst haddr
  refine Entails.trans (sepConj_mono (ptsTo_uninit_of_full p [b]) (Entails.refl _)) ?_
  refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
  have h := ptsToUninit_add (addr := p) (m := 1) (n := 1) (by omega)
  exact Entails.of_eq h.symm

private theorem wpOps_store_bupd {P Q : SepProp} {P_prog : MidProg} {ext : arm64V4Arch.EnvCtx}
    {cfg : arm64V4Arch.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {w : MemW} {addrVar valVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp}
    (hUpd : P ⊢ |==> Q)
    (hCont : Q ⊢ wpOps (progArch arm64V4Arch .erased P_prog ext cfg onExit) .erased
      ext cfg ab onExit (.store w addrVar valVar :: rest) env k) :
    P ⊢ wpOps (progArch arm64V4Arch .erased P_prog ext cfg onExit) .erased
      ext cfg ab onExit (.store w addrVar valVar :: rest) env k :=
  Entails.trans hUpd (Entails.trans (bupd_mono hCont)
    (instElimBupdWpOpsStore (A := progArch arm64V4Arch .erased P_prog ext cfg onExit)
      ext cfg ab onExit w addrVar valVar rest env k).elim_bupd)

private theorem wpOps_call_bupd {P Q : SepProp} {P_prog : MidProg} {ext : arm64V4Arch.EnvCtx}
    {cfg : arm64V4Arch.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {sym : SymId} {cc : CallConvId} {argVars : List VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp}
    (hUpd : P ⊢ |==> Q)
    (hCont : Q ⊢ wpOps (progArch arm64V4Arch .erased P_prog ext cfg onExit) .erased
      ext cfg ab onExit (.call sym cc argVars :: rest) env k) :
    P ⊢ wpOps (progArch arm64V4Arch .erased P_prog ext cfg onExit) .erased
      ext cfg ab onExit (.call sym cc argVars :: rest) env k :=
  Entails.trans hUpd (Entails.trans (bupd_mono hCont)
    (instElimBupdWpOpsProgCall arm64V4Arch P_prog ext cfg ab onExit sym cc argVars rest env k).elim_bupd)

private theorem long_hdr0_t32_zext64_and1 {cap : Nat} (hlt : cap < 2 ^ 64) :
    (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 8 (BitVec.ofNat 64 cap ||| 1#64))) &&&
      1#32 == 0#32) = false := by
  have hOr : (BitVec.ofNat 64 cap ||| 1#64).toNat % 2 = 1 := by
    rw [BitVec.toNat_or, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
      show (1#64 : BitVec 64).toNat = 1 by decide]
    have hbit : (cap ||| 1).testBit 0 = true := by
      rw [Nat.testBit_or, Nat.testBit_zero]; simp
    rw [Nat.testBit_zero] at hbit
    exact of_decide_eq_true hbit
  rw [beq_eq_false_iff_ne]
  intro h
  have hnat := congrArg BitVec.toNat h
  simp only [BitVec.toNat_and, BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat] at hnat
  rw [show (1 : Nat) % 2 ^ 32 = 1 by decide, show (0 : Nat) % 2 ^ 32 = 0 by decide,
    Nat.and_one_is_mod] at hnat
  omega

/-! ## 6. Private ProofLib V5 Tier 0 (`MidProg`) Path Proofs -/

private theorem pushBack_wp_sso_inplace
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (block : BitVec 64 → Nat → SepProp)
    (allocPre allocMid allocPost : SepProp)
    (bs : List (BitVec 8)) (oldCap : Nat) (oldBuf : BitVec 64)
    (strPtr cVal : BitVec 64)
    (hlt : bs.length < 22) :
    (LibcxxStringSsoAt strPtr bs ∗ allocPre) ⊢
      wpProgCall arm64V4Arch .erased pushBackProg
        (pushBackExt pl block allocPre allocMid allocPost bs false oldCap oldBuf)
        { tlsBase := 0#64 } (fun o _ => onExit o) 3 0
        [Val.int .w64 strPtr, Val.int .w64 cVal]
        (fun rets => matchGprList 0 rets fun _ =>
          LibcxxStringSsoAt strPtr (bs ++ [cVal.truncate 8]) ∗ allocPre) := by
  unfold LibcxxStringSsoAt
  simp only [sepConj_assoc]
  refine pure_sepConj_elim_left fun _ => ?_
  have hSlackSplit :
      ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length) =
      (ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 2)) 1 ∗
       ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 3)) (22 - (bs.length + 1))) := by
    have hEq : 22 - bs.length = 1 + (22 - (bs.length + 1)) := by omega
    rw [hEq, ptsToUninit_add (by omega)]
    have hAddr : strPtr + BitVec.ofNat 64 (bs.length + 2) + BitVec.ofNat 64 1 =
        strPtr + BitVec.ofNat 64 (bs.length + 3) := by bv_omega
    rw [hAddr]
  rw [hSlackSplit]
  prog_inline
  intro ab _
  prog_steps_block
  have hTagLsb : (BitVec.zeroExtend 64 (BitVec.ofNat 8 (bs.length * 2)) &&& 1#64 != 0#64) = false := by
    have hEq0 : BitVec.zeroExtend 64 (BitVec.ofNat 8 (bs.length * 2)) &&& 1#64 = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_and, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : bs.length * 2 < 2 ^ 8),
        Nat.mod_eq_of_lt (by omega : bs.length * 2 < 2 ^ 64),
        show (1 : Nat) % 2 ^ 64 = 1 by decide,
        show (0 : Nat) % 2 ^ 64 = 0 by decide,
        Nat.and_one_is_mod]
      omega
    rw [hEq0]; decide
  rw [hTagLsb]
  simp only [Bool.false_eq_true, ↓reduceIte]
  prog_steps_block
  have hTagNe44 :
      (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 8 (bs.length * 2))) != 44#32) = true := by
    rw [bne_iff_ne]
    intro h
    have hnat := congrArg BitVec.toNat h
    simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at hnat
    rw [Nat.mod_eq_of_lt (by omega : bs.length * 2 < 2 ^ 8),
      Nat.mod_eq_of_lt (by omega : bs.length * 2 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : bs.length * 2 < 2 ^ 32),
      show (44 : Nat) % 2 ^ 32 = 44 by decide] at hnat
    omega
  rw [hTagNe44]
  simp only [↓reduceIte]
  prog_steps_block
  have hShr :
      (BitVec.zeroExtend 64 (BitVec.ofNat 8 (bs.length * 2)) >>> 1) =
        BitVec.ofNat 64 bs.length := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : bs.length * 2 < 2 ^ 8),
      Nat.mod_eq_of_lt (by omega : bs.length * 2 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : bs.length < 2 ^ 64)]
    omega
  rw [hShr]
  prog_steps_block
  have hAddr1 : strPtr + 1#64 + BitVec.ofNat 64 bs.length =
      strPtr + BitVec.ofNat 64 (bs.length + 1) := by bv_omega
  have hAddr2 : strPtr + BitVec.ofNat 64 (bs.length + 1) + 1#64 =
      strPtr + BitVec.ofNat 64 (bs.length + 2) := by bv_omega
  rw [hAddr1]
  refine wpOps_store_bupd
    (Entails.trans (by sep_perm :
      _ ⊢ (ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
           ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 2)) 1) ∗ _)
      (Entails.trans (sepConj_mono_left _ (ptsToU8_uninit1_to_uninit2 _ _ hAddr2 0#8))
        (bupd_frame_r _ _))) ?_
  prog_steps_block
  change _ ⊢ _
  have hTagNew :
      (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 8 (bs.length * 2))) + 2#32).truncate 8 =
        BitVec.ofNat 8 ((bs.length + 1) * 2) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_add,
      BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : bs.length * 2 < 2 ^ 8),
      Nat.mod_eq_of_lt (by omega : bs.length * 2 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : bs.length * 2 < 2 ^ 32),
      show (2 : Nat) % 2 ^ 32 = 2 by decide,
      Nat.mod_eq_of_lt (by omega : bs.length * 2 + 2 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : bs.length * 2 + 2 < 2 ^ 8),
      Nat.mod_eq_of_lt (by omega : (bs.length + 1) * 2 < 2 ^ 8)]
    omega
  have hPair :
      ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full [cVal.truncate 8, 0#8] =
      (ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full (cVal.truncate 8) ∗
       ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full 0#8) := by
    have h := ptsTo_append (addr := strPtr + BitVec.ofNat 64 (bs.length + 1)) (dq := .full)
      (bs1 := [cVal.truncate 8]) (bs2 := [0#8]) (by simp)
    simpa [ptsToU8, hAddr2] using h
  have hBsApp :
      (ptsTo (strPtr + 1#64) .full bs ∗
       ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full (cVal.truncate 8)) =
      ptsTo (strPtr + 1#64) .full (bs ++ [cVal.truncate 8]) := by
    rw [ptsTo_append (by simp; omega)]
    simp only [ptsToU8, hAddr1]
  have hLenSucc : (bs ++ [cVal.truncate 8]).length = bs.length + 1 := by simp
  dsimp only [matchGprList, Val.encodeLE, Val.asInt, Val.as64]
  simp only [↓reduceDIte]
  rw [hTagNew, bvInsertBits_char_nul, hPair]
  simp only [hLenSucc]
  refine Entails.trans (by
    change _ ⊢
      ptsToU8 strPtr .full (BitVec.ofNat 8 ((bs.length + 1) * 2)) ∗
      (ptsTo (strPtr + 1#64) .full bs ∗
       ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full (cVal.truncate 8)) ∗
      ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1 + 1)) .full 0#8 ∗
      ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 1 + 2)) (22 - (bs.length + 1)) ∗
      allocPre
    sep_perm) ?_
  rw [hBsApp]
  exact pure_sepConj_intro_left (by omega) (by sep_perm)

private theorem pushBack_wp_sso_grow
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (block : BitVec 64 → Nat → SepProp)
    (allocPre allocMid allocPost : SepProp)
    (bs : List (BitVec 8)) (oldCap : Nat) (oldBuf : BitVec 64)
    (strPtr cVal : BitVec 64)
    (h22 : bs.length = 22) :
    (LibcxxStringSsoAt strPtr bs ∗ allocPre) ⊢
      wpProgCall arm64V4Arch .erased pushBackProg
        (pushBackExt pl block allocPre allocMid allocPost bs false oldCap oldBuf)
        { tlsBase := 0#64 } (fun o _ => onExit o) 3 0
        [Val.int .w64 strPtr, Val.int .w64 cVal]
        (fun rets => matchGprList 0 rets fun _ =>
          (∃ₛ newBuf : BitVec 64,
            LibcxxStringLongAt block strPtr (bs ++ [cVal.truncate 8])
              (pushBackGrowCap bs.length) newBuf) ∗
          allocMid) := by
  unfold LibcxxStringSsoAt
  simp only [sepConj_assoc]
  refine pure_sepConj_elim_left fun _ => ?_
  let ssoBytes : List (BitVec 8) := [44#8] ++ bs ++ [0#8]
  have hSso24 : ssoBytes.length = 24 := by simp [ssoBytes, h22]
  have hJoin24 :
      (ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
       ptsTo (strPtr + 1#64) .full bs ∗
       ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
       ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length)) =
      ptsTo strPtr .full ssoBytes := by
    rw [h22, show 22 - 22 = 0 by rfl, ptsToUninit_zero, sepConj_emp]
    dsimp only [ssoBytes]
    rw [ptsTo_append (by simp [h22]), ptsTo_append (by simp [h22])]
    simp only [List.length_append, List.length_singleton, h22, ptsToU8]
    simp only [sepConj_assoc]
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
         ptsTo (strPtr + 1#64) .full bs ∗
         ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
         ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length)) ∗ allocPre) ?_
  rw [hJoin24]
  have hVaSso : ptsTo strPtr .full ssoBytes ⊢
      ⌜strPtr.toNat + 24 ≤ USER_VA_LIMIT⌝ ∗ ptsTo strPtr .full ssoBytes := by
    rw [← pers_and_eq_sepConj]
    have hne : ssoBytes ≠ [] := by intro h; simp [h] at hSso24
    have hvb := ptsTo_va_bound (addr := strPtr) (dq := .full) (bs := ssoBytes) hne
    rw [hSso24] at hvb
    exact sepAnd_intro hvb (Entails.refl _)
  refine Entails.trans (sepConj_mono_left _ hVaSso) ?_
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜strPtr.toNat + 24 ≤ USER_VA_LIMIT⌝ ∗ (ptsTo strPtr .full ssoBytes ∗ allocPre)) ?_
  refine pure_sepConj_elim_left fun hSsoVa => ?_
  rw [ptsTo_24_eq_three_u64 strPtr ssoBytes hSso24]
  obtain ⟨hW0T8, hW0And1, hW0T32And1⟩ := sso22_word0_props h22
  prog_inline
  intro ab _
  prog_steps_block
  rw [hW0T8]
  simp only [show (BitVec.zeroExtend 64 44#8 &&& 1#64 != 0#64) = false by decide,
    Bool.false_eq_true, ↓reduceIte]
  prog_steps_block
  simp only [show (BitVec.truncate 32 (BitVec.zeroExtend 64 44#8) != 44#32) = false by decide,
    Bool.false_eq_true, ↓reduceIte]
  prog_steps_block
  prog_steps_block
  have hCallNew : arm64V4Arch.hasCall
      (pushBackExt pl block allocPre allocMid allocPost bs false oldCap oldBuf) 0 1
      (pushBackNewV4Spec allocPre allocMid block (pushBackGrowCap bs.length)) :=
    Or.inl ⟨rfl, rfl, by simp [pushBackUsableCap, h22], rfl⟩
  have hCap48 : pushBackGrowCap bs.length = 48 := by rw [h22]; decide
  prog_ext_call! hCallNew => newBuf
  · simp [hCap48]
  prog_steps_block
  rw [hW0And1]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  -- Split `ssoBytes` back out to expose `ptsTo (strPtr + 1#64) .full bs` for `memmove`,
  -- and split `ptsToUninit newBuf 48` into `22 + 2 + 24`.
  have hSplitSso :
      (ptsToU64 strPtr .full (word64OfBytesLE ssoBytes 0) ∗
       ptsToU64 (strPtr + 8#64) .full (word64OfBytesLE ssoBytes 8) ∗
       ptsToU64 (strPtr + 16#64) .full (word64OfBytesLE ssoBytes 16)) =
      (ptsToU8 strPtr .full 44#8 ∗
       ptsTo (strPtr + 1#64) .full bs ∗
       ptsToU8 (strPtr + 23#64) .full 0#8) := by
    rw [← ptsTo_24_eq_three_u64 strPtr ssoBytes hSso24]
    dsimp only [ssoBytes]
    rw [ptsTo_append (by simp [h22]), ptsTo_append (by simp [h22])]
    simp only [List.length_append, List.length_singleton, h22, ptsToU8, sepConj_assoc]
  simp only [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hNewNe, hNewVa⟩ => ?_
  have hSplitNew :
      ptsToUninit newBuf (pushBackGrowCap bs.length) =
      (ptsToUninit newBuf (22#64 : BitVec 64).toNat ∗
       ptsToUninit (newBuf + 22#64) 2 ∗
       ptsToUninit (newBuf + 24#64) 24) := by
    rw [hCap48, show (22#64 : BitVec 64).toNat = 22 by decide]
    have h1 := ptsToUninit_add (addr := newBuf) (m := 22) (n := 26) (by decide)
    have h2 := ptsToUninit_add (addr := newBuf + 22#64) (m := 2) (n := 24) (by decide)
    have ha1 : newBuf + 22#64 + 2#64 = newBuf + 24#64 := by rw [BitVec.add_assoc]; rfl
    rw [ha1] at h2
    rw [show (48 : Nat) = 22 + 26 by rfl, h1, show (26 : Nat) = 2 + 24 by rfl, h2]
  rw [hSplitNew]
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU64 strPtr .full (word64OfBytesLE ssoBytes 0) ∗
         ptsToU64 (strPtr + 8#64) .full (word64OfBytesLE ssoBytes 8) ∗
         ptsToU64 (strPtr + 16#64) .full (word64OfBytesLE ssoBytes 16)) ∗
        (ptsToUninit newBuf (22#64 : BitVec 64).toNat ∗
         ptsToUninit (newBuf + 22#64) 2 ∗ ptsToUninit (newBuf + 24#64) 24 ∗
         block newBuf (pushBackGrowCap bs.length) ∗ allocMid)) ?_
  rw [hSplitSso]
  have hCallMemmove : arm64V4Arch.hasCall
      (pushBackExt pl block allocPre allocMid allocPost bs false oldCap oldBuf) 1 2
      (pushBackMemmoveV4Spec bs) :=
    Or.inr (Or.inl ⟨rfl, rfl, by simp [pushBackUsableCap, h22], rfl⟩)
  have hMemmovePure :
      bs.length = (22#64 : BitVec 64).toNat ∧
      newBuf.toNat + (22#64 : BitVec 64).toNat ≤ 2 ^ 64 ∧
      (strPtr + 1#64).toNat + (22#64 : BitVec 64).toNat ≤ 2 ^ 64 := by
    have hlim : USER_VA_LIMIT = 2 ^ 48 := rfl
    have h22bv : (22#64 : BitVec 64).toNat = 22 := by decide
    rw [hCap48] at hNewVa
    rw [h22bv]
    refine ⟨by omega, by omega, ?_⟩
    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 by decide,
      Nat.mod_eq_of_lt (by omega)]
    omega
  prog_ext_call! hCallMemmove => _mmRet
  -- Rejoin SSO 24 bytes into three `ptsToU64` words before storing the new Long header.
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU8 strPtr .full 44#8 ∗ ptsTo (strPtr + 1#64) .full bs ∗
         ptsToU8 (strPtr + 23#64) .full 0#8) ∗
        (ptsTo newBuf .full bs ∗ ⌜_mmRet = newBuf⌝ ∗
         ptsToUninit (newBuf + 22#64) 2 ∗ ptsToUninit (newBuf + 24#64) 24 ∗
         block newBuf (pushBackGrowCap bs.length) ∗ allocMid)) ?_
  rw [← hSplitSso]
  have h44 : (BitVec.truncate 32 (BitVec.zeroExtend 64 44#8) &&& 1#32 == 0#32) = true := by decide
  rw [h44]
  simp only [↓reduceIte]
  prog_steps_block
  rw [hW0And1]
  simp only [beq_self_eq_true, ↓reduceIte]
  prog_steps_block
  prog_steps_block
  prog_steps_block
  change _ ⊢ _
  have hNewBufApp :
      (ptsTo newBuf .full bs ∗
       ptsTo (newBuf + 22#64) .full [cVal.truncate 8, 0#8]) =
      ptsTo newBuf .full ((bs ++ [cVal.truncate 8]) ++ [0#8]) := by
    have h := ptsTo_append (addr := newBuf) (dq := .full) (bs1 := bs)
      (bs2 := [cVal.truncate 8, 0#8]) (by simp [h22])
    simpa [h22, List.append_assoc] using h.symm
  dsimp only [matchGprList, Val.encodeLE, Val.asInt, Val.as64]
  simp only [↓reduceDIte]
  rw [bvInsertBits_char_nul]
  have hCap48Expr :
      ((if ((if (9223372036854775795#64).ult 22#64 = true then 18446744073709551608#64
             else ((if (22#64 <<< 1).ult 23#64 = true then 23#64 else 22#64 <<< 1) &&&
               18446744073709551608#64) + 8#64) == 24#64) = true then 26#64
        else if (9223372036854775795#64).ult 22#64 = true then 18446744073709551608#64
        else ((if (22#64 <<< 1).ult 23#64 = true then 23#64 else 22#64 <<< 1) &&&
          18446744073709551608#64) + 8#64) ||| 1#64) = (48#64 ||| 1#64) := by decide
  rw [hCap48Expr]
  refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ newBuf))
  unfold LibcxxStringLongAt
  have hLen23 : (bs ++ [cVal.truncate 8]).length = 23 := by simp [h22]
  simp only [hLen23, hCap48]
  change
    (ptsTo (newBuf + 22#64) .full [cVal.truncate 8, 0#8] ∗
     ptsToU64 (strPtr + 8#64) .full 23#64 ∗
     ptsToU64 strPtr .full (48#64 ||| 1#64) ∗
     ptsToU64 (strPtr + 16#64) .full newBuf ∗
     ptsTo newBuf .full bs ∗
     ⌜_mmRet = newBuf⌝ ∗ ptsToUninit (newBuf + 24#64) 24 ∗ block newBuf 48 ∗ allocMid) ⊢ _
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsTo newBuf .full bs ∗ ptsTo (newBuf + 22#64) .full [cVal.truncate 8, 0#8]) ∗
        (ptsToU64 strPtr .full (48#64 ||| 1#64) ∗
         ptsToU64 (strPtr + 8#64) .full 23#64 ∗
         ptsToU64 (strPtr + 16#64) .full newBuf ∗
         ptsToUninit (newBuf + 24#64) 24 ∗
         block newBuf 48 ∗ allocMid ∗ ⌜_mmRet = newBuf⌝)) ?_
  rw [hNewBufApp]
  refine Entails.trans (by sep_perm :
    _ ⊢ ⌜_mmRet = newBuf⌝ ∗
        (ptsToU64 strPtr .full (48#64 ||| 1#64) ∗
         ptsToU64 (strPtr + 8#64) .full 23#64 ∗
         ptsToU64 (strPtr + 16#64) .full newBuf ∗
         ptsTo newBuf .full (bs ++ [cVal.truncate 8] ++ [0#8]) ∗
         ptsToUninit (newBuf + 24#64) 24 ∗
         block newBuf 48 ∗ allocMid))
    (pure_sepConj_elim_left fun _ => by
      simp only [sepConj_assoc]
      refine pure_sepConj_intro_left ⟨trivial, by omega, by omega, hNewNe, by rw [hCap48] at hNewVa; exact hNewVa⟩ ?_
      change _ ⊢
        ptsToU64 strPtr .full (48#64 ||| 1#64) ∗
        ptsToU64 (strPtr + 8#64) .full 23#64 ∗
        ptsToU64 (strPtr + 16#64) .full newBuf ∗
        ptsTo newBuf .full (bs ++ [cVal.truncate 8] ++ [0#8]) ∗
        ptsToUninit (newBuf + 24#64) 24 ∗
        block newBuf 48 ∗ allocMid
      exact Entails.refl _)

private theorem pushBack_wp_long_inplace
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (block : BitVec 64 → Nat → SepProp)
    (allocPre allocMid allocPost : SepProp)
    (bs : List (BitVec 8)) (oldCap : Nat) (oldBuf : BitVec 64)
    (strPtr cVal : BitVec 64)
    (hlt : bs.length + 1 < oldCap) :
    (LibcxxStringLongAt block strPtr bs oldCap oldBuf ∗ allocPre) ⊢
      wpProgCall arm64V4Arch .erased pushBackProg
        (pushBackExt pl block allocPre allocMid allocPost bs true oldCap oldBuf)
        { tlsBase := 0#64 } (fun o _ => onExit o) 3 0
        [Val.int .w64 strPtr, Val.int .w64 cVal]
        (fun rets => matchGprList 0 rets fun _ =>
          LibcxxStringLongAt block strPtr (bs ++ [cVal.truncate 8]) oldCap oldBuf ∗ allocPre) := by
  unfold LibcxxStringLongAt
  simp only [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hEven, h24, hLenLt, hOldNe, hOldVa⟩ => ?_
  have hlim : USER_VA_LIMIT = 2 ^ 48 := rfl
  have hCapLt64 : oldCap < 2 ^ 64 := by omega
  obtain ⟨_, hZextAnd1, _, _, hAndMask, hSub1⟩ := long_hdr0_props hEven h24 hCapLt64
  have hBufSplit :
      ptsTo oldBuf .full (bs ++ [0#8]) =
      (ptsTo oldBuf .full bs ∗ ptsToU8 (oldBuf + BitVec.ofNat 64 bs.length) .full 0#8) := by
    rw [ptsTo_append (by simp; omega)]; rfl
  have hSlackSplit :
      ptsToUninit (oldBuf + BitVec.ofNat 64 (bs.length + 1)) (oldCap - (bs.length + 1)) =
      (ptsToUninit (oldBuf + BitVec.ofNat 64 (bs.length + 1)) 1 ∗
       ptsToUninit (oldBuf + BitVec.ofNat 64 (bs.length + 2)) (oldCap - (bs.length + 2))) := by
    have hEq : oldCap - (bs.length + 1) = 1 + (oldCap - (bs.length + 2)) := by omega
    rw [hEq, ptsToUninit_add (by omega)]
    have hAddr : oldBuf + BitVec.ofNat 64 (bs.length + 1) + BitVec.ofNat 64 1 =
        oldBuf + BitVec.ofNat 64 (bs.length + 2) := by bv_omega
    rw [hAddr]
  rw [hBufSplit, hSlackSplit]
  prog_inline
  intro ab _
  prog_steps_block
  rw [hZextAnd1]
  simp only [show (1#64 != 0#64) = true by decide, ↓reduceIte]
  prog_steps_block
  rw [hSub1]
  have hLenNe : (BitVec.ofNat 64 bs.length != BitVec.ofNat 64 (oldCap - 1)) = true := by
    rw [bne_iff_ne]
    intro h
    have hnat := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at hnat
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
    omega
  rw [hLenNe]
  simp only [↓reduceIte]
  prog_steps_block
  prog_steps_block
  prog_steps_block
  have hAddr1 : oldBuf + BitVec.ofNat 64 bs.length + 1#64 =
      oldBuf + BitVec.ofNat 64 (bs.length + 1) := by bv_omega
  refine wpOps_store_bupd
    (Entails.trans (by sep_perm :
      _ ⊢ (ptsToU8 (oldBuf + BitVec.ofNat 64 bs.length) .full 0#8 ∗
           ptsToUninit (oldBuf + BitVec.ofNat 64 (bs.length + 1)) 1) ∗ _)
      (Entails.trans (sepConj_mono_left _ (ptsToU8_uninit1_to_uninit2 _ _ hAddr1 0#8))
        (bupd_frame_r _ _))) ?_
  prog_steps_block
  change _ ⊢ _
  have hLenBv : BitVec.ofNat 64 bs.length + 1#64 = BitVec.ofNat 64 (bs.length + 1) := by bv_omega
  have hBufRejoin :
      (ptsTo oldBuf .full bs ∗
       ptsTo (oldBuf + BitVec.ofNat 64 bs.length) .full [cVal.truncate 8, 0#8]) =
      ptsTo oldBuf .full ((bs ++ [cVal.truncate 8]) ++ [0#8]) := by
    have h := ptsTo_append (addr := oldBuf) (dq := .full) (bs1 := bs)
      (bs2 := [cVal.truncate 8, 0#8]) (by simp; omega)
    simpa [List.append_assoc] using h.symm
  have hLenSucc : (bs ++ [cVal.truncate 8]).length = bs.length + 1 := by simp
  dsimp only [matchGprList, Val.encodeLE, Val.asInt, Val.as64]
  simp only [↓reduceDIte]
  rw [bvInsertBits_char_nul, hLenBv]
  simp only [hLenSucc]
  change
    (ptsTo (oldBuf + BitVec.ofNat 64 bs.length) .full [cVal.truncate 8, 0#8] ∗
     ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 (bs.length + 1)) ∗
     ptsToU64 strPtr .full (BitVec.ofNat 64 oldCap ||| 1#64) ∗
     ptsToU64 (strPtr + 16#64) .full oldBuf ∗
     ptsTo oldBuf .full bs ∗
     ptsToUninit (oldBuf + BitVec.ofNat 64 (bs.length + 2)) (oldCap - (bs.length + 2)) ∗
     block oldBuf oldCap ∗ allocPre) ⊢ _
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsTo oldBuf .full bs ∗
         ptsTo (oldBuf + BitVec.ofNat 64 bs.length) .full [cVal.truncate 8, 0#8]) ∗
        (ptsToU64 strPtr .full (BitVec.ofNat 64 oldCap ||| 1#64) ∗
         ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 (bs.length + 1)) ∗
         ptsToU64 (strPtr + 16#64) .full oldBuf ∗
         ptsToUninit (oldBuf + BitVec.ofNat 64 (bs.length + 2)) (oldCap - (bs.length + 2)) ∗
         block oldBuf oldCap ∗ allocPre)) ?_
  rw [hBufRejoin]
  exact pure_sepConj_intro_left ⟨hEven, h24, hlt, hOldNe, hOldVa⟩ (by sep_perm)

private theorem pushBack_wp_long_grow
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (block : BitVec 64 → Nat → SepProp)
    (allocPre allocMid allocPost : SepProp)
    (bs : List (BitVec 8)) (oldCap : Nat) (oldBuf : BitVec 64)
    (strPtr cVal : BitVec 64)
    (hFull : bs.length + 1 = oldCap) :
    (LibcxxStringLongAt block strPtr bs oldCap oldBuf ∗ allocPre) ⊢
      wpProgCall arm64V4Arch .erased pushBackProg
        (pushBackExt pl block allocPre allocMid allocPost bs true oldCap oldBuf)
        { tlsBase := 0#64 } (fun o _ => onExit o) 3 0
        [Val.int .w64 strPtr, Val.int .w64 cVal]
        (fun rets => matchGprList 0 rets fun _ =>
          (∃ₛ newBuf : BitVec 64,
            LibcxxStringLongAt block strPtr (bs ++ [cVal.truncate 8])
              (pushBackGrowCap bs.length) newBuf) ∗
          allocPost) := by
  unfold LibcxxStringLongAt
  simp only [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hEven, h24, hLenLt, hOldNe, hOldVa⟩ => ?_
  have hlim : USER_VA_LIMIT = 2 ^ 48 := rfl
  have hCapLt64 : oldCap < 2 ^ 64 := by omega
  have hLenGe22 : 22 ≤ bs.length := by omega
  have hLenLtVa : bs.length < USER_VA_LIMIT := by omega
  have hUsable : bs.length = pushBackUsableCap true oldCap := by
    simp [pushBackUsableCap]; omega
  obtain ⟨_, hZextAnd1, hHdrAnd1, hHdrT32And1, hAndMask, hSub1⟩ := long_hdr0_props hEven h24 hCapLt64
  have hSlack0 : oldCap - (bs.length + 1) = 0 := by omega
  rw [hSlack0, ptsToUninit_zero]
  have hBufSplit :
      ptsTo oldBuf .full (bs ++ [0#8]) =
      (ptsTo oldBuf .full bs ∗ ptsToU8 (oldBuf + BitVec.ofNat 64 bs.length) .full 0#8) := by
    rw [ptsTo_append (by simp; omega)]; rfl
  rw [hBufSplit]
  prog_inline
  intro ab _
  prog_steps_block
  rw [hZextAnd1]
  simp only [show (1#64 != 0#64) = true by decide, ↓reduceIte]
  prog_steps_block
  rw [hSub1, hAndMask]
  have hCapSub1 : BitVec.ofNat 64 (oldCap - 1) = BitVec.ofNat 64 bs.length := by
    congr 1; omega
  rw [hCapSub1]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  prog_steps_block
  have hNoOvf : evalOvfPred OvfPred.addU W.w64 (BitVec.ofNat 64 oldCap) 9#64 = false := by
    simp only [evalOvfPred, W.bits, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt hCapLt64, show (9 : Nat) % 2 ^ 64 = 9 by decide]
    exact decide_eq_false (by omega)
  rw [hNoOvf]
  simp only [Bool.false_eq_true, ↓reduceIte]
  prog_steps_block
  prog_steps_block
  have hT32 := long_hdr0_t32_zext64_and1 hCapLt64
  have hShlGt : (BitVec.ofNat 64 bs.length <<< (1 : Nat)).ult (BitVec.ofNat 64 oldCap) = false := by
    simp only [BitVec.ult, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : bs.length < 2 ^ 64), Nat.shiftLeft_eq, Nat.pow_one,
      Nat.mod_eq_of_lt (by omega : bs.length * 2 < 2 ^ 64),
      Nat.mod_eq_of_lt hCapLt64]
    exact decide_eq_false (by omega)
  have hMaxLt : (9223372036854775795#64 : BitVec 64).ult (BitVec.ofNat 64 bs.length) = false := by
    simp only [BitVec.ult, BitVec.toNat_ofNat]
    rw [show (9223372036854775795 : Nat) % 2 ^ 64 = 9223372036854775795 by decide,
      Nat.mod_eq_of_lt (by omega : bs.length < 2 ^ 64)]
    exact decide_eq_false (by omega)
  have hGrowBv :
      ((BitVec.ofNat 64 bs.length <<< (1 : Nat)) &&& 18446744073709551608#64) + 8#64 =
        BitVec.ofNat 64 (pushBackGrowCap bs.length) :=
    pushBackGrowCap_bv_eq hLenGe22 hLenLtVa
  have hGrowNe24 : (BitVec.ofNat 64 (pushBackGrowCap bs.length) == 24#64) = false := by
    have hge48 := pushBackGrowCap_ge_48 hLenGe22
    have hlt64 : pushBackGrowCap bs.length < 2 ^ 64 := by unfold pushBackGrowCap; omega
    rw [beq_eq_false_iff_ne]
    intro h
    have hnat := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at hnat
    rw [Nat.mod_eq_of_lt hlt64, show (24 : Nat) % 2 ^ 64 = 24 by decide] at hnat
    omega
  rw [hT32]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hSub1, hCapSub1, hShlGt]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hGrowBv, hMaxLt]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hGrowNe24]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hCallNew : arm64V4Arch.hasCall
      (pushBackExt pl block allocPre allocMid allocPost bs true oldCap oldBuf) 0 1
      (pushBackNewV4Spec allocPre allocMid block (pushBackGrowCap bs.length)) :=
    Or.inl ⟨rfl, rfl, hUsable, rfl⟩
  prog_ext_call! hCallNew => newBuf
  simp only [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hNewNe, hNewVa⟩ => ?_
  prog_steps_block
  rw [hHdrAnd1]
  simp only [show (1#64 != 0#64) = true by decide, ↓reduceIte]
  have hNewCapGt := pushBackGrowCap_gt_succ hLenGe22
  have hNewCapLt64 : pushBackGrowCap bs.length < 2 ^ 64 := by omega
  have hSplitNew :
      ptsToUninit newBuf (pushBackGrowCap bs.length) =
      (ptsToUninit newBuf (BitVec.ofNat 64 bs.length).toNat ∗
       ptsToUninit (newBuf + BitVec.ofNat 64 bs.length) 2 ∗
       ptsToUninit (newBuf + BitVec.ofNat 64 (bs.length + 2))
         (pushBackGrowCap bs.length - (bs.length + 2))) := by
    have hLenToNat : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : bs.length < 2 ^ 64)]
    rw [hLenToNat]
    have h1 := ptsToUninit_add (addr := newBuf) (m := bs.length)
      (n := pushBackGrowCap bs.length - bs.length) (by omega)
    have h2 := ptsToUninit_add (addr := newBuf + BitVec.ofNat 64 bs.length) (m := 2)
      (n := pushBackGrowCap bs.length - (bs.length + 2)) (by omega)
    have ha1 : newBuf + BitVec.ofNat 64 bs.length + BitVec.ofNat 64 2 =
        newBuf + BitVec.ofNat 64 (bs.length + 2) :=
      (ProofLib.Core.V5.bv64_add_ofNat_add newBuf bs.length 2).symm
    rw [ha1] at h2
    calc ptsToUninit newBuf (pushBackGrowCap bs.length)
        = ptsToUninit newBuf (bs.length + (pushBackGrowCap bs.length - bs.length)) := by
            congr 1; omega
      _ = ptsToUninit newBuf bs.length ∗
          ptsToUninit (newBuf + BitVec.ofNat 64 bs.length) (pushBackGrowCap bs.length - bs.length) := h1
      _ = ptsToUninit newBuf bs.length ∗
          ptsToUninit (newBuf + BitVec.ofNat 64 bs.length) (2 + (pushBackGrowCap bs.length - (bs.length + 2))) := by
            congr 2; omega
      _ = ptsToUninit newBuf bs.length ∗
          (ptsToUninit (newBuf + BitVec.ofNat 64 bs.length) 2 ∗
           ptsToUninit (newBuf + BitVec.ofNat 64 (bs.length + 2))
             (pushBackGrowCap bs.length - (bs.length + 2))) := by
            rw [h2]
  rw [hSplitNew]
  have hCallMemmove : arm64V4Arch.hasCall
      (pushBackExt pl block allocPre allocMid allocPost bs true oldCap oldBuf) 1 2
      (pushBackMemmoveV4Spec bs) :=
    Or.inr (Or.inl ⟨rfl, rfl, hUsable, rfl⟩)
  have hMemmovePure :
      bs.length = (BitVec.ofNat 64 bs.length).toNat ∧
      newBuf.toNat + (BitVec.ofNat 64 bs.length).toNat ≤ 2 ^ 64 ∧
      oldBuf.toNat + (BitVec.ofNat 64 bs.length).toNat ≤ 2 ^ 64 := by
    have hLenToNat : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : bs.length < 2 ^ 64)]
    rw [hLenToNat]
    exact ⟨rfl, by omega, by omega⟩
  have hOldCapSub1 : BitVec.ofNat 64 oldCap - 1#64 = BitVec.ofNat 64 bs.length := by
    rw [← hAndMask, hSub1, hCapSub1]
  rw [hOldCapSub1]
  prog_ext_call! hCallMemmove => _mmRet
  prog_steps_block
  rw [hHdrAnd1]
  simp only [show (1#64 == 0#64) = false by decide, Bool.false_eq_true, ↓reduceIte]
  prog_steps_block
  -- Convert old buffer `ptsTo oldBuf .full bs ∗ ptsToU8 (oldBuf + bs.length) .full 0#8`
  -- into `|==> ptsToUninit oldBuf oldCap` before calling `_ZdlPvm(oldBuf, oldCap)`.
  have hOldToUninit :
      (ptsTo oldBuf .full bs ∗ ptsToU8 (oldBuf + BitVec.ofNat 64 bs.length) .full 0#8) ⊢
        |==> ptsToUninit oldBuf oldCap := by
    refine Entails.trans (sepConj_mono (ptsTo_uninit_of_full oldBuf bs)
      (ptsTo_uninit_of_full (oldBuf + BitVec.ofNat 64 bs.length) [0#8])) ?_
    refine Entails.trans (bupd_sepConj _ _) (bupd_mono ?_)
    simp only [List.length_singleton]
    have hMerge := ptsToUninit_add (addr := oldBuf) (m := bs.length) (n := 1) (by omega)
    rw [hFull] at hMerge
    exact Entails.of_eq hMerge.symm
  refine wpOps_call_bupd
    (Entails.trans (by sep_perm :
      _ ⊢ (ptsTo oldBuf .full bs ∗ ptsToU8 (oldBuf + BitVec.ofNat 64 bs.length) .full 0#8) ∗
          (ptsTo newBuf .full bs ∗ ⌜_mmRet = newBuf⌝ ∗
           ptsToUninit (newBuf + BitVec.ofNat 64 bs.length) 2 ∗
           ptsToUninit (newBuf + BitVec.ofNat 64 (bs.length + 2))
             (pushBackGrowCap bs.length - (bs.length + 2)) ∗
           block newBuf (pushBackGrowCap bs.length) ∗ allocMid ∗
           ptsToU64 strPtr .full (BitVec.ofNat 64 oldCap ||| 1#64) ∗
           ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
           ptsToU64 (strPtr + 16#64) .full oldBuf ∗ block oldBuf oldCap))
      (Entails.trans (sepConj_mono_left _ hOldToUninit) (bupd_frame_r _ _))) ?_
  have hCallDel : arm64V4Arch.hasCall
      (pushBackExt pl block allocPre allocMid allocPost bs true oldCap oldBuf) 2 3
      (pushBackDeleteV4Spec allocMid allocPost block oldBuf oldCap) :=
    Or.inr (Or.inr ⟨rfl, rfl, rfl, hUsable, rfl⟩)
  prog_ext_call! hCallDel => _
  prog_steps_block
  prog_steps_block
  prog_steps_block
  change _ ⊢ _
  have hLenBv : BitVec.ofNat 64 bs.length + 1#64 = BitVec.ofNat 64 (bs.length + 1) := by bv_omega
  have hNewBufApp :
      (ptsTo newBuf .full bs ∗
       ptsTo (newBuf + BitVec.ofNat 64 bs.length) .full [cVal.truncate 8, 0#8]) =
      ptsTo newBuf .full ((bs ++ [cVal.truncate 8]) ++ [0#8]) := by
    have h := ptsTo_append (addr := newBuf) (dq := .full) (bs1 := bs)
      (bs2 := [cVal.truncate 8, 0#8]) (by simp; omega)
    simpa [List.append_assoc] using h.symm
  have hLenSucc : (bs ++ [cVal.truncate 8]).length = bs.length + 1 := by simp
  dsimp only [matchGprList, Val.encodeLE, Val.asInt, Val.as64]
  simp only [↓reduceDIte]
  rw [bvInsertBits_char_nul, hLenBv]
  refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ newBuf))
  simp only [hLenSucc]
  have hNewPure :
      pushBackGrowCap bs.length % 2 = 0 ∧
      24 ≤ pushBackGrowCap bs.length ∧
      bs.length + 1 < pushBackGrowCap bs.length ∧
      newBuf ≠ 0#64 ∧
      newBuf.toNat + pushBackGrowCap bs.length ≤ USER_VA_LIMIT :=
    ⟨pushBackGrowCap_mod2 bs.length,
     by have := pushBackGrowCap_ge_48 hLenGe22; omega,
     hNewCapGt, hNewNe, hNewVa⟩
  change
    (ptsTo (newBuf + BitVec.ofNat 64 bs.length) .full [cVal.truncate 8, 0#8] ∗
     ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 (bs.length + 1)) ∗
     ptsToU64 strPtr .full (BitVec.ofNat 64 (pushBackGrowCap bs.length) ||| 1#64) ∗
     ptsToU64 (strPtr + 16#64) .full newBuf ∗
     allocPost ∗
     ptsTo newBuf .full bs ∗
     ⌜_mmRet = newBuf⌝ ∗
     ptsToUninit (newBuf + BitVec.ofNat 64 (bs.length + 2))
       (pushBackGrowCap bs.length - (bs.length + 2)) ∗
     block newBuf (pushBackGrowCap bs.length)) ⊢ _
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsTo newBuf .full bs ∗
         ptsTo (newBuf + BitVec.ofNat 64 bs.length) .full [cVal.truncate 8, 0#8]) ∗
        (ptsToU64 strPtr .full (BitVec.ofNat 64 (pushBackGrowCap bs.length) ||| 1#64) ∗
         ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 (bs.length + 1)) ∗
         ptsToU64 (strPtr + 16#64) .full newBuf ∗
         ptsToUninit (newBuf + BitVec.ofNat 64 (bs.length + 2))
           (pushBackGrowCap bs.length - (bs.length + 2)) ∗
         block newBuf (pushBackGrowCap bs.length) ∗ allocPost ∗ ⌜_mmRet = newBuf⌝)) ?_
  rw [hNewBufApp]
  refine Entails.trans (by sep_perm :
    _ ⊢ ⌜_mmRet = newBuf⌝ ∗
        (ptsToU64 strPtr .full (BitVec.ofNat 64 (pushBackGrowCap bs.length) ||| 1#64) ∗
         ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 (bs.length + 1)) ∗
         ptsToU64 (strPtr + 16#64) .full newBuf ∗
         ptsTo newBuf .full (bs ++ [cVal.truncate 8] ++ [0#8]) ∗
         ptsToUninit (newBuf + BitVec.ofNat 64 (bs.length + 2))
           (pushBackGrowCap bs.length - (bs.length + 2)) ∗
         block newBuf (pushBackGrowCap bs.length) ∗ allocPost))
    (pure_sepConj_elim_left fun _ => by
      simp only [sepConj_assoc]
      exact pure_sepConj_intro_left hNewPure (Entails.refl _))

/-! ## 7. Public Raw V5 Tier 0 Theorems (`FnSpecAt` & `AbiCallOk`) -/

public section

/-- Placement-generic, allocator-parametric, exact-capacity `FnSpecAt` proof for
    `std_1_basic_string_push_backAtom` (76 insns), proved directly on ProofLib V5 Tier 0
    (`MidProg`) over `PushBackDecomp.pushBack_l2` with live-site veneers (`0xac`, `0xc4`, `0xd4`). -/
theorem libcxx_string_push_back_raw_liveVeneers_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (allocPre allocMid allocPost : SepProp)
    (bs : List (BitVec 8))
    (isLong : Bool) (oldCap : Nat) (oldBuf : BitVec 64)
    (newStack deleteStack : Nat := 0)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_push_backAtom pl)
    (hven : ctx ⊢ StringPushBackLiveVeneersLoaded pl)
    (hnew : bs.length = pushBackUsableCap isLong oldCap →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (stringPushBackNewSpec allocPre allocMid block (pushBackGrowCap bs.length) newStack))
    (hmemmove : bs.length = pushBackUsableCap isLong oldCap →
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveUninitSpec .full bs))
    (hdel : isLong = true → bs.length = pushBackUsableCap isLong oldCap →
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (stringPushBackDeleteSpec allocMid allocPost block oldBuf oldCap deleteStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr std_1_basic_string_push_backAtom.id)
      (libcxxStringPushBackRawCallSpec block allocPre allocMid allocPost bs
        isLong oldCap oldBuf newStack deleteStack) := by
  let ext := pushBackExt pl block allocPre allocMid allocPost bs isLong oldCap oldBuf
  let stackOf := pushBackStackOf newStack deleteStack
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    pushBackExtSound block allocPre allocMid allocPost bs isLong oldCap oldBuf
      newStack deleteStack hnew hmemmove hdel
  have hLiveVen : ctx ⊢ AtomLiveVeneersLoaded std_1_basic_string_push_backAtom pushBack_hints pl :=
    Entails.trans hven (stringPushBackLiveVeneersLoaded_to_atomLiveVeneers pl)
  have hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd →
      envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig' : CallSig)
          (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c →
        callConvToCallSig? c (stackOf s) .sysv = some sig' →
        envCtx.calls s cId sp →
        ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig' sp)) →
      Arm64AbiLowerSoundTermNoTpidr onExit (ext.symAddr 3) ctx envCtx
        (aapcs64CallConv 2 0 0 0 false) (stackOf 3) .sysv pushBack_l2 := by
    intro envCtx _ _ _ hEnvCalls
    have hStackLe : ∀ d ∈ pushBack_hints.callees,
        stackOf d.sym ≤ Nat.max newStack deleteStack := by
      intro d hd
      simp only [pushBack_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl
      · exact Nat.le_max_left _ _
      · exact Nat.zero_le _
      · exact Nat.le_max_right _ _
    have hLo := pushBack_lowerSoundWith_liveVeneers onExit pl ctx envCtx
      (Nat.max newStack deleteStack) (fun d => stackOf d.sym) hcode hLiveVen hStackLe
      (by
        intro desc calleeCc sig spec hMem hLk hSig hCall
        simp only [pushBack_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl | rfl | rfl
        · refine ⟨rfl, ?_⟩
          simpa [ext, pushBackExt, pushBackSymAddr, LinkPlacement.resolveTarget] using
            hEnvCalls 0 1 calleeCc sig spec hLk hSig hCall
        · refine ⟨rfl, ?_⟩
          simpa [ext, pushBackExt, pushBackSymAddr, LinkPlacement.resolveTarget] using
            hEnvCalls 1 2 calleeCc sig spec hLk hSig hCall
        · refine ⟨rfl, ?_⟩
          simpa [ext, pushBackExt, pushBackSymAddr, LinkPlacement.resolveTarget] using
            hEnvCalls 2 3 calleeCc sig spec hLk hSig hCall)
    have hEntryEq : pl.atomAddr std_1_basic_string_push_backAtom.id = ext.symAddr 3 := rfl
    have hCcEq : pushBack_cc = aapcs64CallConv 2 0 0 0 false := by decide
    have hSnEq : pushBack_hints.frameSize + Nat.max newStack deleteStack = stackOf 3 := by
      simp [pushBack_hints, stackOf, pushBackStackOf]
    simpa [hEntryEq, hCcEq, hSnEq] using hLo.forget
  refine fnSpecAt_of_callSpec_singleMidFn_noTpidr
    (sym := 3) (ccId := 0) (nArgs := 2) (nRets := 0)
    (sn := 80 + Nat.max newStack deleteStack)
    (fn := pushBack_l2)
    (spec := libcxxStringPushBackRawCallSpec block allocPre allocMid allocPost bs
      isLong oldCap oldBuf newStack deleteStack)
    hExt pushBack_cc0 rfl (by simp [stackOf, pushBackStackOf]) hLower ?_
  intro args
  dsimp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, libcxxStringPushBackRawCallSpec,
    CallSpec.ofAbiSpec, libcxxStringPushBackRawSpec]
  refine matchGprList_elim 2 args _
    (fun a => wpProgCall arm64V4Arch .erased pushBackProg ext { tlsBase := 0#64 }
      (fun o _ => onExit o) 3 0 a
      (fun rets => matchGprList 2 a fun xs => matchGprList 0 rets fun _ =>
        let rb := CallSig.regsOfVals
          (CallSig.c 2 0 (80 + Nat.max newStack deleteStack) .sysv).argLocs (xs.map AbiVal.gpr)
        let bs' := bs ++ [rb.x1.truncate 8]
        if bs.length < pushBackUsableCap isLong oldCap then
          (if isLong then LibcxxStringLongAt block rb.x0 bs' oldCap oldBuf
           else LibcxxStringSsoAt rb.x0 bs') ∗ allocPre
        else
          (∃ₛ newBuf : BitVec 64,
            LibcxxStringLongAt block rb.x0 bs' (pushBackGrowCap bs.length) newBuf) ∗
          (if isLong then allocPost else allocMid)))
    fun xs hxs => ?_
  rcases xs with _ | ⟨strPtr, _ | ⟨cVal, _ | _⟩⟩ <;> try simp at hxs
  dsimp only [matchGprList, CallSig.c, CallSig.regsOfVals, RegLoc.write, writeGpr8,
    AbiVal.as64, List.map]
  cases isLong with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, pushBackUsableCap]
      by_cases hlt : bs.length < 22
      · simp only [hlt, ↓reduceIte]
        exact pushBack_wp_sso_inplace block allocPre allocMid allocPost bs oldCap oldBuf
          strPtr cVal hlt
      · simp only [hlt, ↓reduceIte]
        have hSsoLe : (LibcxxStringSsoAt strPtr bs ∗ allocPre) ⊢
            ⌜bs.length ≤ 22⌝ ∗ (LibcxxStringSsoAt strPtr bs ∗ allocPre) := by
          unfold LibcxxStringSsoAt
          simp only [sepConj_assoc]
          refine pure_sepConj_elim_left fun hle => ?_
          exact pure_sepConj_intro_left hle (pure_sepConj_intro_left hle (Entails.refl _))
        refine Entails.trans hSsoLe (pure_sepConj_elim_left fun hle => ?_)
        exact pushBack_wp_sso_grow block allocPre allocMid allocPost bs oldCap oldBuf
          strPtr cVal (by omega)
  | true =>
      simp only [↓reduceIte, pushBackUsableCap]
      by_cases hlt : bs.length < oldCap - 1
      · simp only [hlt, ↓reduceIte]
        exact pushBack_wp_long_inplace block allocPre allocMid allocPost bs oldCap oldBuf
          strPtr cVal (by omega)
      · simp only [hlt, ↓reduceIte]
        have hLongLt : (LibcxxStringLongAt block strPtr bs oldCap oldBuf ∗ allocPre) ⊢
            ⌜bs.length < oldCap⌝ ∗ (LibcxxStringLongAt block strPtr bs oldCap oldBuf ∗ allocPre) := by
          unfold LibcxxStringLongAt
          simp only [sepConj_assoc]
          refine pure_sepConj_elim_left fun hf => ?_
          exact pure_sepConj_intro_left hf.2.2.1 (pure_sepConj_intro_left hf (Entails.refl _))
        refine Entails.trans hLongLt (pure_sepConj_elim_left fun hLenLt => ?_)
        exact pushBack_wp_long_grow block allocPre allocMid allocPost bs oldCap oldBuf
          strPtr cVal (by omega)

/-- Placement-generic, allocator-parametric, exact-capacity `AbiCallOk` proof for
    `std_1_basic_string_push_backAtom` (76 insns), derived directly from
    `libcxx_string_push_back_raw_liveVeneers_fnSpecAt`. -/
theorem libcxx_string_push_back_raw_liveVeneers_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (allocPre allocMid allocPost : SepProp)
    (bs : List (BitVec 8))
    (isLong : Bool) (oldCap : Nat) (oldBuf : BitVec 64)
    (newStack deleteStack : Nat := 0)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_push_backAtom pl)
    (hven : ctx ⊢ StringPushBackLiveVeneersLoaded pl)
    (hnew : bs.length = pushBackUsableCap isLong oldCap →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (stringPushBackNewSpec allocPre allocMid block (pushBackGrowCap bs.length) newStack))
    (hmemmove : bs.length = pushBackUsableCap isLong oldCap →
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveUninitSpec .full bs))
    (hdel : isLong = true → bs.length = pushBackUsableCap isLong oldCap →
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (stringPushBackDeleteSpec allocMid allocPost block oldBuf oldCap deleteStack)) :
    AbiCallOk onExit (pl.atomAddr std_1_basic_string_push_backAtom.id) ctx
      (libcxxStringPushBackRawSpec block allocPre allocMid allocPost bs
        isLong oldCap oldBuf newStack deleteStack) :=
  abiCallOk_of_fnSpecAt_c (nArgs := 2) (nRets := 0) (sn := 80 + Nat.max newStack deleteStack)
    rfl (Nat.le_refl _)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (libcxx_string_push_back_raw_liveVeneers_fnSpecAt block allocPre allocMid allocPost bs
      isLong oldCap oldBuf newStack deleteStack hcode hven hnew hmemmove hdel)

/-! ## 8. Public Existential & In-Place `AbiCallOk` Theorems -/

private theorem reaches_sepOr_left {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Q R : SepProp} {post : BitVec 64 → SepProp}
    (h1 : Reaches onExit pc (P ∗ R) post)
    (h2 : Reaches onExit pc (Q ∗ R) post) :
    Reaches onExit pc ((P ∨ₛ Q) ∗ R) post := by
  have hEx : ((P ∨ₛ Q) ∗ R) ⊢ ∃ₛ b : Bool, (if b then P else Q) ∗ R := by
    refine Entails.trans (sepConj_mono_left R ?_) (Entails.of_eq (sepExists_sepConj_left _ R))
    exact sepOr_elim
      (sepExists_intro (fun b : Bool => if b then P else Q) true)
      (sepExists_intro (fun b : Bool => if b then P else Q) false)
  refine Reaches.mono_pre hEx (Reaches.exists_left fun b => ?_)
  cases b with
  | false => exact h2
  | true => exact h1

/-- Zero-callee in-place `AbiCallOk` proof for `std_1_basic_string_push_backAtom`. -/
theorem libcxx_string_push_back_inplace_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (bs : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_push_backAtom pl) :
    AbiCallOk onExit (pl.atomAddr std_1_basic_string_push_backAtom.id) ctx
      (libcxxStringPushBackInplaceSpec block bs) := by
  let pl' := pushBackMaskAllPl pl
  have hCode' : ctx ⊢ CodeAtomLoaded std_1_basic_string_push_backAtom pl' :=
    Entails.trans hcode (pushBack_codeAtom_maskAll pl)
  have hVen' : ctx ⊢ StringPushBackLiveVeneersLoaded pl' :=
    Entails.trans (affine_elim ctx)
      (stringPushBackLiveVeneersLoaded_of_none
        (by simp [pl', pushBackMaskAllPl])
        (by simp [pl', pushBackMaskAllPl])
        (by simp [pl', pushBackMaskAllPl]))
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [libcxxStringPushBackInplaceSpec, LibcxxStringHasRoomAt]
  refine Reaches.mono_pre (by sep_perm :
      _ ⊢ ((⌜bs.length < 22⌝ ∗ LibcxxStringSsoAt rb.x0 bs) ∨ₛ
           (∃ₛ cap : Nat, ∃ₛ dataPtr : BitVec 64,
             ⌜bs.length + 1 < cap⌝ ∗ LibcxxStringLongAt block rb.x0 bs cap dataPtr)) ∗
          (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 80)) ?_
  refine reaches_sepOr_left ?_ ?_
  · refine Reaches.mono_pre (by sep_perm :
        _ ⊢ ⌜bs.length < 22⌝ ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 80 ∗
            (LibcxxStringSsoAt rb.x0 bs ∗ emp))) ?_
    refine Reaches.pure_left fun hlt => ?_
    have hRaw := libcxx_string_push_back_raw_liveVeneers_abi_ok (onExit := onExit) (pl := pl') (ctx := ctx)
      block emp emp emp bs false 0 0#64 0 0 hCode' hVen'
      (fun h => absurd h (by simp [pushBackUsableCap]; omega))
      (fun h => absurd h (by simp [pushBackUsableCap]; omega))
      (fun h _ => absurd h (by decide))
    have hReach := (AbiCallOk.def_iff.mp hRaw) rb 80 hsp (Nat.le_refl _)
    refine Reaches.mono_post ?_ (Reaches.mono_pre ?_ hReach)
    · intro pc'
      dsimp only [libcxxStringPushBackRawSpec, pushBackUsableCap]
      simp only [hlt, Bool.false_eq_true, ↓reduceIte, sepConj_emp]
      refine sepConj_mono_right _ (sepExists_mono fun rb' =>
        sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
      exact libcxxStringAt_of_sso block rb.x0 (bs ++ [rb.x1.truncate 8])
    · dsimp only [libcxxStringPushBackRawSpec]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact Entails.refl _
  · refine Reaches.mono_pre (Entails.of_eq (sepExists_sepConj_left _ _)) (Reaches.exists_left fun cap => ?_)
    refine Reaches.mono_pre (Entails.of_eq (sepExists_sepConj_left _ _)) (Reaches.exists_left fun dataPtr => ?_)
    refine Reaches.mono_pre (by sep_perm :
        _ ⊢ ⌜bs.length + 1 < cap⌝ ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 80 ∗
            (LibcxxStringLongAt block rb.x0 bs cap dataPtr ∗ emp))) ?_
    refine Reaches.pure_left fun hlt => ?_
    have hRaw := libcxx_string_push_back_raw_liveVeneers_abi_ok (onExit := onExit) (pl := pl') (ctx := ctx)
      block emp emp emp bs true cap dataPtr 0 0 hCode' hVen'
      (fun h => absurd h (by simp [pushBackUsableCap]; omega))
      (fun h => absurd h (by simp [pushBackUsableCap]; omega))
      (fun _ h => absurd h (by simp [pushBackUsableCap]; omega))
    have hReach := (AbiCallOk.def_iff.mp hRaw) rb 80 hsp (Nat.le_refl _)
    refine Reaches.mono_post ?_ (Reaches.mono_pre ?_ hReach)
    · intro pc'
      dsimp only [libcxxStringPushBackRawSpec, pushBackUsableCap]
      have hlt' : bs.length < cap - 1 := by omega
      simp only [hlt', ↓reduceIte, sepConj_emp]
      refine sepConj_mono_right _ (sepExists_mono fun rb' =>
        sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
      exact libcxxStringAt_of_long block rb.x0 (bs ++ [rb.x1.truncate 8]) cap dataPtr
    · dsimp only [libcxxStringPushBackRawSpec]; simp only [↓reduceIte]
      exact Entails.refl _

/-- Zero-callee in-place `AbiCallOk` proof for `_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE9push_backEc`. -/
theorem libcxx_string_push_back_inplace_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (bs : List (BitVec 8))
    (hsym : pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE9push_backEc" =
      pl.atomAddr std_1_basic_string_push_backAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_push_backAtom pl) :
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE9push_backEc")
      ctx (libcxxStringPushBackInplaceSpec block bs) :=
  hsym ▸ libcxx_string_push_back_inplace_atom_ok block bs hcode

/-- Full fast + growth `AbiCallOk` proof for `std_1_basic_string_push_backAtom` (76 insns),
    composing directly with `CxxAbi` `_Znwm` / `_ZdlPvm` and `MuslRust` `memmove`. -/
theorem libcxx_string_push_back_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (bs : List (BitVec 8)) (physAvail slotsAvail newStack deleteStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_push_backAtom pl)
    (hven_new : pl.veneerAt std_1_basic_string_push_backAtom.id 0xac = none)
    (hven_memmove : pl.veneerAt std_1_basic_string_push_backAtom.id 0xc4 = none)
    (hven_del : pl.veneerAt std_1_basic_string_push_backAtom.id 0xd4 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveUninitSpec .full bs))
    (hdel : ∀ ptr : BitVec 64,
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (freeBlockBudgetSpec heap block ptr (bs.length + 1)
          (physAvail - Mallocng.Pure.mallocPhysCost (pushBackGrowCap bs.length))
          (slotsAvail - Mallocng.Pure.mallocSlotsCost (pushBackGrowCap bs.length))
          deleteStack)) :
    AbiCallOk onExit (pl.atomAddr std_1_basic_string_push_backAtom.id) ctx
      (libcxxStringPushBackSpec heap block bs physAvail slotsAvail
        (80 + Nat.max newStack deleteStack)) := by
  have hVen : ctx ⊢ StringPushBackLiveVeneersLoaded pl :=
    Entails.trans (affine_elim ctx)
      (stringPushBackLiveVeneersLoaded_of_none hven_new hven_memmove hven_del)
  let newCap := pushBackGrowCap bs.length
  let physAfter := physAvail - Mallocng.Pure.mallocPhysCost newCap
  let slotsAfter := slotsAvail - Mallocng.Pure.mallocSlotsCost newCap
  let sn := 80 + Nat.max newStack deleteStack
  have hNewAdapt :
      (22 ≤ bs.length →
        newCap ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
        Mallocng.Pure.mallocPhysCost newCap ≤ physAvail ∧
        Mallocng.Pure.mallocSlotsCost newCap ≤ slotsAvail) →
      22 ≤ bs.length →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (stringPushBackNewSpec (heap physAvail slotsAvail) (heap physAfter slotsAfter)
          block newCap newStack) := by
    intro hBudget h22
    obtain ⟨hMax, hPhys, hSlots⟩ := hBudget h22
    have hGe48 := pushBackGrowCap_ge_48 h22
    have hCapLt64 : newCap < 2 ^ 64 := by
      have : Mallocng.Pure.MAX_MALLOC_REQ < 2 ^ 64 := by decide
      omega
    have hToNat : (BitVec.ofNat 64 newCap).toNat = newCap := by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hCapLt64]
    have hMax1 : max newCap 1 = newCap := by omega
    apply AbiCallOk.of_exact_stack
    intro rb hsp
    dsimp only [stringPushBackNewSpec]
    refine Reaches.mono_pre (by sep_perm :
        _ ⊢ ⌜rb.x0 = BitVec.ofNat 64 newCap⌝ ∗
          (ctx ∗ regsOwn rb ∗ StackBelow rb.sp newStack ∗ heap physAvail slotsAvail)) ?_
    refine Reaches.pure_left fun hEq => ?_
    have hReach := (AbiCallOk.def_iff.mp hnew) rb newStack hsp (Nat.le_refl _)
    refine Reaches.mono_post ?_ (Reaches.mono_pre ?_ hReach)
    · intro pc'
      dsimp only [cxxNewNonOomSpec]
      rw [hEq, hToNat, hMax1]
      refine sepConj_mono_right _ (sepExists_mono fun rb' =>
        sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
      refine pure_sepConj_elim_left fun ⟨hne, _, hva, _⟩ =>
        pure_sepConj_intro_left ⟨hne, hva⟩ (Entails.refl _)
    · dsimp only [cxxNewNonOomSpec]
      rw [hEq, hToNat, hMax1]
      exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (pure_sepConj_intro_left ⟨hMax, hPhys, hSlots⟩ (Entails.refl _))))
  have hDelAdapt : ∀ (ptr : BitVec 64) (oldCap : Nat),
      oldCap = bs.length + 1 →
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (stringPushBackDeleteSpec (heap physAfter slotsAfter)
          (heap (physAfter + Mallocng.Pure.freePhysRefund (bs.length + 1)) slotsAfter)
          block ptr oldCap deleteStack) := by
    intro ptr oldCap hCapEq
    subst hCapEq
    refine AbiCallOk.conseq
      (spec := freeBlockBudgetSpec heap block ptr (bs.length + 1) physAfter slotsAfter deleteStack)
      (Nat.le_refl deleteStack) (fun rb => ?_) (fun _ _ => Entails.refl _) (hdel ptr)
    dsimp only [stringPushBackDeleteSpec, freeBlockBudgetSpec]
    refine pure_sepConj_elim_left fun ⟨hp, _, hne⟩ =>
      pure_sepConj_intro_left ⟨hp, hne⟩ (Entails.refl _)
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [libcxxStringPushBackSpec]
  refine Reaches.mono_pre (by sep_perm :
      _ ⊢ ⌜22 ≤ bs.length →
            newCap ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
            Mallocng.Pure.mallocPhysCost newCap ≤ physAvail ∧
            Mallocng.Pure.mallocSlotsCost newCap ≤ slotsAvail⌝ ∗
          (LibcxxStringAt block rb.x0 bs ∗
            (ctx ∗ regsOwn rb ∗ StackBelow rb.sp sn ∗ heap physAvail slotsAvail))) ?_
  refine Reaches.pure_left fun hBudget => ?_
  unfold LibcxxStringAt
  refine reaches_sepOr_left ?_ ?_
  · -- SSO case
    by_cases hlt : bs.length < 22
    · have hNotGe : ¬ 22 ≤ bs.length := by omega
      have hRaw := libcxx_string_push_back_raw_liveVeneers_abi_ok (onExit := onExit) (pl := pl) (ctx := ctx)
        block (heap physAvail slotsAvail) emp emp bs false 0 0#64 newStack deleteStack
        hcode hVen
        (fun h => absurd h (by simp [pushBackUsableCap]; omega))
        (fun h => absurd h (by simp [pushBackUsableCap]; omega))
        (fun h _ => absurd h (by decide))
      have hReach := (AbiCallOk.def_iff.mp hRaw) rb sn hsp (Nat.le_refl _)
      refine Reaches.mono_post ?_ (Reaches.mono_pre ?_ hReach)
      · intro pc'
        dsimp only [libcxxStringPushBackRawSpec, pushBackUsableCap]
        simp only [hlt, hNotGe, Bool.false_eq_true, ↓reduceIte]
        refine sepConj_mono_right _ (sepExists_mono fun rb' =>
          sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
        refine sepConj_mono (libcxxStringAt_of_sso block rb.x0 (bs ++ [rb.x1.truncate 8])) ?_
        refine Entails.trans ?_ (sepExists_intro _ physAvail)
        refine Entails.trans ?_ (sepExists_intro _ slotsAvail)
        exact pure_sepConj_intro_left ⟨Nat.le_refl _, Nat.le_refl _⟩ (Entails.refl _)
      · dsimp only [libcxxStringPushBackRawSpec]
        simp only [Bool.false_eq_true, ↓reduceIte]
        sep_perm
    · have h22 : 22 ≤ bs.length := by omega
      have hRaw := libcxx_string_push_back_raw_liveVeneers_abi_ok (onExit := onExit) (pl := pl) (ctx := ctx)
        block (heap physAvail slotsAvail) (heap physAfter slotsAfter) emp
        bs false 0 0#64 newStack deleteStack hcode hVen
        (fun _ => hNewAdapt hBudget h22)
        (fun _ => hmemmove)
        (fun h _ => absurd h (by decide))
      have hReach := (AbiCallOk.def_iff.mp hRaw) rb sn hsp (Nat.le_refl _)
      refine Reaches.mono_post ?_ (Reaches.mono_pre ?_ hReach)
      · intro pc'
        dsimp only [libcxxStringPushBackRawSpec, pushBackUsableCap]
        simp only [hlt, h22, Bool.false_eq_true, ↓reduceIte]
        refine sepConj_mono_right _ (sepExists_mono fun rb' =>
          sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
        refine sepConj_mono ?_ ?_
        · refine sepExists_elim fun newBuf =>
            libcxxStringAt_of_long block rb.x0 (bs ++ [rb.x1.truncate 8]) newCap newBuf
        · refine Entails.trans ?_ (sepExists_intro _ physAfter)
          refine Entails.trans ?_ (sepExists_intro _ slotsAfter)
          exact pure_sepConj_intro_left ⟨Nat.le_refl _, Nat.le_refl _⟩ (Entails.refl _)
      · dsimp only [libcxxStringPushBackRawSpec]
        simp only [Bool.false_eq_true, ↓reduceIte]
        sep_perm
  · -- Long case
    refine Reaches.mono_pre (Entails.of_eq (sepExists_sepConj_left _ _)) (Reaches.exists_left fun cap => ?_)
    refine Reaches.mono_pre (Entails.of_eq (sepExists_sepConj_left _ _)) (Reaches.exists_left fun dataPtr => ?_)
    have hLongFacts : LibcxxStringLongAt block rb.x0 bs cap dataPtr ⊢
        ⌜24 ≤ cap ∧ bs.length < cap⌝ ∗ LibcxxStringLongAt block rb.x0 bs cap dataPtr := by
      unfold LibcxxStringLongAt
      refine pure_sepConj_elim_left fun hf =>
        pure_sepConj_intro_left ⟨hf.2.1, hf.2.2.1⟩ (pure_sepConj_intro_left hf (Entails.refl _))
    refine Reaches.mono_pre
      (Entails.trans (sepConj_mono_left _ hLongFacts) (by sep_perm)) ?_
    refine Reaches.pure_left fun ⟨h24, hLenLt⟩ => ?_
    by_cases hlt : bs.length < cap - 1
    · have hRaw := libcxx_string_push_back_raw_liveVeneers_abi_ok (onExit := onExit) (pl := pl) (ctx := ctx)
        block (heap physAvail slotsAvail) emp emp bs true cap dataPtr newStack deleteStack
        hcode hVen
        (fun h => absurd h (by simp [pushBackUsableCap]; omega))
        (fun h => absurd h (by simp [pushBackUsableCap]; omega))
        (fun _ h => absurd h (by simp [pushBackUsableCap]; omega))
      have hReach := (AbiCallOk.def_iff.mp hRaw) rb sn hsp (Nat.le_refl _)
      refine Reaches.mono_post ?_ (Reaches.mono_pre ?_ hReach)
      · intro pc'
        dsimp only [libcxxStringPushBackRawSpec, pushBackUsableCap]
        simp only [hlt, ↓reduceIte]
        refine sepConj_mono_right _ (sepExists_mono fun rb' =>
          sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
        refine sepConj_mono
          (libcxxStringAt_of_long block rb.x0 (bs ++ [rb.x1.truncate 8]) cap dataPtr) ?_
        refine Entails.trans ?_ (sepExists_intro _ physAvail)
        refine Entails.trans ?_ (sepExists_intro _ slotsAvail)
        refine pure_sepConj_intro_left ?_ (Entails.refl _)
        split <;> first | exact ⟨Nat.sub_le _ _, Nat.sub_le _ _⟩ | exact ⟨Nat.le_refl _, Nat.le_refl _⟩
      · dsimp only [libcxxStringPushBackRawSpec]
        simp only [↓reduceIte]
        sep_perm
    · have hCapEq : cap = bs.length + 1 := by omega
      have h22 : 22 ≤ bs.length := by omega
      have hRaw := libcxx_string_push_back_raw_liveVeneers_abi_ok (onExit := onExit) (pl := pl) (ctx := ctx)
        block (heap physAvail slotsAvail) (heap physAfter slotsAfter)
        (heap (physAfter + Mallocng.Pure.freePhysRefund (bs.length + 1)) slotsAfter)
        bs true cap dataPtr newStack deleteStack hcode hVen
        (fun _ => hNewAdapt hBudget h22)
        (fun _ => hmemmove)
        (fun _ _ => hDelAdapt dataPtr cap hCapEq)
      have hReach := (AbiCallOk.def_iff.mp hRaw) rb sn hsp (Nat.le_refl _)
      refine Reaches.mono_post ?_ (Reaches.mono_pre ?_ hReach)
      · intro pc'
        dsimp only [libcxxStringPushBackRawSpec, pushBackUsableCap]
        simp only [hlt, h22, ↓reduceIte]
        refine sepConj_mono_right _ (sepExists_mono fun rb' =>
          sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
        refine sepConj_mono ?_ ?_
        · refine sepExists_elim fun newBuf =>
            libcxxStringAt_of_long block rb.x0 (bs ++ [rb.x1.truncate 8]) newCap newBuf
        · refine Entails.trans ?_
            (sepExists_intro _ (physAfter + Mallocng.Pure.freePhysRefund (bs.length + 1)))
          refine Entails.trans ?_ (sepExists_intro _ slotsAfter)
          exact pure_sepConj_intro_left ⟨Nat.le_add_right _ _, Nat.le_refl _⟩ (Entails.refl _)
      · dsimp only [libcxxStringPushBackRawSpec]
        simp only [↓reduceIte]
        sep_perm

/-- Full fast + growth `AbiCallOk` proof for
    `_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE9push_backEc`. -/
@[fn_spec "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE9push_backEc"]
theorem libcxx_string_push_back_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (bs : List (BitVec 8)) (physAvail slotsAvail newStack deleteStack : Nat)
    (hsym : pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE9push_backEc" =
      pl.atomAddr std_1_basic_string_push_backAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_push_backAtom pl)
    (hven_new : pl.veneerAt std_1_basic_string_push_backAtom.id 0xac = none)
    (hven_memmove : pl.veneerAt std_1_basic_string_push_backAtom.id 0xc4 = none)
    (hven_del : pl.veneerAt std_1_basic_string_push_backAtom.id 0xd4 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveUninitSpec .full bs))
    (hdel : ∀ ptr : BitVec 64,
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (freeBlockBudgetSpec heap block ptr (bs.length + 1)
          (physAvail - Mallocng.Pure.mallocPhysCost (pushBackGrowCap bs.length))
          (slotsAvail - Mallocng.Pure.mallocSlotsCost (pushBackGrowCap bs.length))
          deleteStack)) :
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE9push_backEc")
      ctx (libcxxStringPushBackSpec heap block bs physAvail slotsAvail
        (80 + Nat.max newStack deleteStack)) :=
  hsym ▸ libcxx_string_push_back_atom_ok heap block bs physAvail slotsAvail newStack deleteStack
    hcode hven_new hven_memmove hven_del hnew hmemmove hdel

end -- public section

end VerifiedLibraries.Libcxx
